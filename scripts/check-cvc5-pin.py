#!/usr/bin/env python3
"""Check the cvc5 pin (`cvc5.toml`) against Hermeneia's Logos pin.

    scripts/check-cvc5-pin.py [--cvc5-src DIR] [--logos-src DIR] [--cvc5 BIN]

These must hold, or the check fails:

- Hermeneia's Logos pins are one commit: the `LogosVerification` requirement in
  `Instances/lakefile.toml`, and `LogosVerification` and `Cpc` in
  `Instances/lake-manifest.json`;
- the pinned cvc5 commit pins the Logos commit `cvc5.toml` names
  (`LOGOS_VERSION` in its `contrib/get-logos-checker`);
- Hermeneia's Logos pin is that commit, or a descendant of it with the same CPC
  signature (`install/defs/Cpc.cached.eo`);
- `cvc5Pin` in `Instances/HermeneiaKairos/Prover.lean`, which the tactic
  compares with `cvc5 --version`, is a prefix of the pinned commit.

cvc5's files are read from `--cvc5-src` (a cvc5 checkout with the pinned commit
fetched), or else from GitHub. Logos's history is read from `--logos-src`, or
the Logos package Lake fetched (`Instances/.lake/packages/LogosVerification`),
or else from GitHub.

It also reports, without failing: the cvc5 that Telos pins at Hermeneia's Telos
pin, if that Telos has a `cvc5.toml`; and whether `cvc5` on `PATH` (or
`--cvc5`) is the pinned commit.
"""

import argparse
import json
import re
import subprocess
import sys
import tomllib
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
PIN = ROOT / "cvc5.toml"
LAKEFILE = ROOT / "Instances" / "lakefile.toml"
MANIFEST = ROOT / "Instances" / "lake-manifest.json"
PROVER = ROOT / "Instances" / "HermeneiaKairos" / "Prover.lean"
LOGOS_PACKAGE = ROOT / "Instances" / ".lake" / "packages" / "LogosVerification"
TELOS_PACKAGE = ROOT / "Instances" / ".lake" / "packages" / "TelosVerification"
SIGNATURE = "install/defs/Cpc.cached.eo"


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], capture_output=True, text=True)


def fetch(url):
    try:
        with urllib.request.urlopen(url, timeout=30) as r:
            return r.read().decode()
    except OSError:
        return None


def file_at(src, owner_repo, rev, path):
    """`path` at `rev`: from the checkout `src` if given, else from GitHub."""
    if src:
        r = git(src, "show", f"{rev}:{path}")
        return r.stdout if r.returncode == 0 else None
    return fetch(f"https://raw.githubusercontent.com/{owner_repo}/{rev}/{path}")


def logos_version(text):
    m = re.search(r'^\s*LOGOS_VERSION="?([0-9a-f]{7,40})"?', text, re.M)
    return m.group(1) if m else None


def descends(logos_src, base, rev):
    """Is `rev` `base` or a descendant of it? None if it cannot be told."""
    if logos_src:
        if git(logos_src, "cat-file", "-e", f"{rev}^{{commit}}").returncode != 0:
            git(logos_src, "fetch", "-q", "origin")
        r = git(logos_src, "merge-base", "--is-ancestor", base, rev)
        return {0: True, 1: False}.get(r.returncode)
    text = fetch(f"https://api.github.com/repos/cvc5/logos/compare/{base}...{rev}")
    if text is None:
        return None
    return json.loads(text).get("status") in ("ahead", "identical")


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--cvc5-src", help="a cvc5 checkout (default: read cvc5's files from GitHub)")
    ap.add_argument("--logos-src", help="a Logos checkout (default: Lake's, else GitHub)")
    ap.add_argument("--cvc5", default="cvc5", help="the cvc5 binary to compare with the pin")
    a = ap.parse_args()

    pin = tomllib.loads(PIN.read_text())
    commit, logos = pin["commit"], pin["logos"]
    errors, notes = [], []
    print(f"cvc5 {commit[:12]}, which pins Logos {logos[:12]}")

    # Hermeneia's Logos pins
    lake = tomllib.loads(LAKEFILE.read_text())
    pins = {f"{LAKEFILE.relative_to(ROOT)} LogosVerification":
            next((r["rev"] for r in lake.get("require", []) if r["name"] == "LogosVerification"), None)}
    manifest = json.loads(MANIFEST.read_text())
    for p in manifest["packages"]:
        if p["name"] in ("LogosVerification", "Cpc"):
            pins[f"{MANIFEST.relative_to(ROOT)} {p['name']}"] = p.get("rev")
    revs = set(pins.values())
    if len(revs) != 1 or None in revs:
        errors.append("the Logos pins differ: " + ", ".join(f"{k} {v}" for k, v in pins.items()))
    ours = next(iter(sorted(r for r in revs if r)), None)

    # cvc5's Logos pin
    text = file_at(a.cvc5_src, "cvc5/cvc5", commit, "contrib/get-logos-checker")
    if text is None:
        errors.append(f"cannot read contrib/get-logos-checker of cvc5 at {commit[:12]}"
                      + (f" in {a.cvc5_src} (fetch it)" if a.cvc5_src else " from GitHub"))
    elif (v := logos_version(text)) != logos:
        errors.append(f"cvc5 at {commit[:12]} pins Logos {v}, not {logos} (cvc5.toml)")

    # Hermeneia's Logos pin against cvc5's
    logos_src = a.logos_src or (LOGOS_PACKAGE if (LOGOS_PACKAGE / ".git").exists() else None)
    if ours:
        d = descends(logos_src, logos, ours)
        if d is None:
            errors.append(f"cannot tell whether Logos {ours[:12]} descends from {logos[:12]}")
        elif not d:
            errors.append(f"Hermeneia's Logos pin {ours[:12]} is not {logos[:12]}, the Logos "
                          "commit cvc5 pins, nor a descendant of it")
        elif ours != logos:
            s0 = file_at(logos_src, "cvc5/logos", logos, SIGNATURE)
            s1 = file_at(logos_src, "cvc5/logos", ours, SIGNATURE)
            if s0 is None or s1 is None:
                errors.append(f"cannot read {SIGNATURE} at Logos {logos[:12]} and {ours[:12]}")
            elif s0 != s1:
                errors.append(f"Hermeneia's Logos pin {ours[:12]} has another CPC signature than "
                              f"{logos[:12]}, the Logos commit cvc5 pins ({SIGNATURE})")

    # the tactic's copy of the pin
    m = re.search(r'def cvc5Pin : String := "([0-9a-f]+)"', PROVER.read_text())
    if not m or not commit.startswith(m.group(1)) or len(m.group(1)) < 7:
        errors.append(f"cvc5Pin in {PROVER.relative_to(ROOT)} is "
                      f"{m.group(1) if m else 'missing'}, not a prefix of {commit}")

    # Telos's cvc5 pin, for information
    telos = next((p for p in manifest["packages"] if p["name"] == "TelosVerification"), None)
    if telos:
        src = TELOS_PACKAGE if (TELOS_PACKAGE / ".git").exists() else None
        t = file_at(src, "ajreynol/telos", telos["rev"], "cvc5.toml")
        if t is None:
            notes.append(f"Telos {telos['rev'][:12]} has no cvc5.toml")
        elif (tc := tomllib.loads(t)["commit"]) != commit:
            notes.append(f"Telos {telos['rev'][:12]} pins cvc5 {tc[:12]}, not {commit[:12]}")
        else:
            notes.append(f"Telos {telos['rev'][:12]} pins the same cvc5")

    # the cvc5 that would run
    try:
        out = subprocess.run([a.cvc5, "--version"], capture_output=True, text=True).stdout
        h = re.search(r"\[git ([0-9a-f]+)", out)
        if not h:
            notes.append(f"{a.cvc5} --version names no git commit: {out.splitlines()[:1]}")
        elif not commit.startswith(h.group(1)):
            notes.append(f"{a.cvc5} is cvc5 {h.group(1)}, not the pinned {commit[:12]}")
        else:
            notes.append(f"{a.cvc5} is the pinned cvc5")
    except OSError:
        notes.append(f"no {a.cvc5} to run")

    for e in errors:
        print(f"error: {e}")
    for n in notes:
        print(f"note: {n}")
    if errors:
        sys.exit(1)
    print("the cvc5 pin is consistent")


if __name__ == "__main__":
    main()
