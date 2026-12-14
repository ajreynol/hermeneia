#!/usr/bin/env python3
"""Run the Hermeneia tactics on lean-smt's own test goals (docs/tactics-roadmap.md C9).

Each test file of lean-smt (outside `Unit/` and `Playground/`) is copied into
an instance project with its imports replaced by the tactic's, and every `smt`
call (`smt`, `smt_show`, with options and hints) replaced by the tactic. Hints
(`smt [h, lemma]`) are passed to the Hermeneia tactics, which add them as
hypotheses (`smt [*]` is dropped: the tactics use every hypothesis anyway).
Then each call site is classified from Lean's errors: proved, failed in the
tactic (it names itself in the error), or the file did not elaborate around it
(lean-smt-specific syntax, attributes or notation).

    usage: transplant.py <telos|kairos|smt|smt-native> <lean-smt-tests> <out.json> [file-regex]
                         [--jobs N] [--timeout S]

`--jobs` files run at once (default 2: each `lean` takes about 5 GB);
`--timeout` seconds per file run (default 180). The reachability probe of a
file (the copy with every call replaced by `fail`) depends only on the test
file, so its result is cached under `.cache/`, keyed by the copy's text.
Each file's time is printed and recorded (`secs`).

On the Hermeneia routes `@[smt_normalize]` becomes `@[hermeneia_unfold]`, the
tactics' simp set of definitions to unfold.

A test file's own `notation "ℕ" => Nat` is dropped on the Hermeneia routes:
Mathlib, which they import, defines the same notation, and the two clash
("Ambiguous term"). With `file-regex`, only the matching test files are run.

Run from the repository root. Copies are written to
`Instances/HermeneiaTelos/LS/` or `Instances/HermeneiaKairos/LS/` and
removed afterwards.
"""

import argparse
import hashlib
import json
import os
import time
from concurrent.futures import ThreadPoolExecutor
import re
import signal
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ROUTES = {
    "telos": (ROOT / "Instances", "HermeneiaTelos/LS", "import HermeneiaTelos.Prover"),
    "kairos": (ROOT / "Instances", "HermeneiaKairos/LS", "import HermeneiaKairos.Prover"),
    # lean-smt itself, on the same call sites: the calls are left as they are
    "smt": (ROOT / "bench/lean-smt", "Bench/LS", None),
    # lean-smt's native mode: each call becomes `smt +native …`. Added 2026-12-11.
    "smt-native": (ROOT / "bench/lean-smt", "Bench/LS-native", None),
}
SKIP = {"Unit", "Playground", "Reconstruction", "Solver", "Concretize"}

CALL = re.compile(r"\bsmt(?:_show)?\b(?:\s*\+\w+)*(?:\s*\(\s*\w+\s*:=[^()]*(?:\([^()]*\))?[^()]*\))*"
                  r"(?:\s*\[[^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*\])?")


CACHE = Path(__file__).resolve().parent / ".cache"


def run(proj: Path, dst: Path, text: str, timeout: int) -> str:
    dst.write_text(text)
    # its own process group, so that a timeout stops `lean` too, not only `lake`
    p = subprocess.Popen(["lake", "lean", str(dst.relative_to(proj))], cwd=proj,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         start_new_session=True)
    try:
        out, err = p.communicate(timeout=timeout)
        return out + err
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        return "TIMEOUT"
    finally:
        dst.unlink()


def errors(log: str, dst: Path) -> list:
    return [(int(m.group(1)), m.group(3)) for m in re.finditer(
        r"^.*?" + re.escape(dst.name) + r":(\d+):(\d+): error(?:\([^)]*\))?: (.*)$", log, re.M)]


def one(route: str, tests: Path, p: Path, proj: Path, work: Path, imp, timeout: int) -> list:
    rel = p.relative_to(tests)
    src = p.read_text()
    lines = src.split("\n")
    body = [l for l in lines if not l.startswith("import ")
            and not (imp and re.fullmatch(r'notation\s+"ℕ"\s*=>\s*Nat\s*', l))]
    imps = [l for l in lines if l.startswith("import ")]
    text = (imp or "\n".join(imps)) + "\n" + "\n".join(body)
    # lean-smt's simp set of definitions to unfold is the Hermeneia tactics'
    # `@[hermeneia_unfold]`
    if imp:
        text = re.sub(r"\bsmt_normalize\b", "hermeneia_unfold", text)
    sites = []
    shows = set()
    def sub_call(m):
        line = text.count("\n", 0, m.start()) + 1
        sites.append(line)
        if m.group(0).startswith("smt_show") or "+showQuery" in m.group(0):
            shows.add(line)
        if route == "smt":
            return m.group(0)
        if route == "smt-native":
            call = m.group(0)
            if call.startswith("smt_show") or re.search(r"\+native\b", call):
                return call
            return "smt +native" + call[len("smt"):]
        # the hints, kept: the Hermeneia tactics take them too
        hints = re.search(r"\[.*\]\s*$", m.group(0), re.S)
        if hints:
            items = [h for h in re.split(r",\s*", hints.group(0)[1:-1].strip()) if h and h != "*"]
            return route + (" [" + ", ".join(items) + "]" if items else "")
        return route
    probe = CALL.sub('fail "hermeneia-probe"', text)
    text = CALL.sub(sub_call, text)
    dst = work / ("T_" + re.sub(r"[^A-Za-z0-9_]", "_", str(rel.with_suffix(""))) + ".lean")
    t0 = time.time()
    # every call site must be reached: with each call replaced by `fail`,
    # each must fail; one that does not is never elaborated (cached: this
    # depends on the test file and the imports only)
    # the two lean-smt routes probe the same text in the same project
    key = CACHE / (("smt" if route.startswith("smt") else route) + "-"
                   + hashlib.sha256(probe.encode()).hexdigest()[:20] + ".json")
    if key.exists():
        reached = set(json.loads(key.read_text()))
    else:
        log = run(proj, dst, probe, timeout)
        reached = {l for (l, e) in errors(log, dst) if "hermeneia-probe" in e}
        if log != "TIMEOUT":
            CACHE.mkdir(exist_ok=True)
            key.write_text(json.dumps(sorted(reached)))
    log = run(proj, dst, text, timeout)
    secs = round(time.time() - t0, 1)
    errs = errors(log, dst)
    results = []
    for line in sites:
        if not any(line - 2 <= l <= line for l in reached):
            results.append({"file": str(rel), "line": line, "verdict": "not-reached",
                            "show_only": line in shows, "errors": [], "secs": secs})
            continue
        # Lean reports a tactic's error at the call or at the declaration's
        # first lines, just above it
        mine = [e for (l, e) in errs if line - 2 <= l <= line]
        if log == "TIMEOUT":
            verdict = "timeout"
        elif not mine:
            verdict = "proved"
        elif route.startswith("smt") or any(e.startswith(route + ":") for e in mine):
            verdict = "tactic-failed"
        else:
            verdict = "other-error"
        results.append({"file": str(rel), "line": line, "verdict": verdict,
                        "show_only": line in shows,
                        "errors": [e[:200] for (l, e) in errs if line - 2 <= l <= line],
                        "secs": secs})
    ok = sum(1 for r in results if r["verdict"] == "proved")
    print(f"{rel}: {ok}/{len(results)} ({secs}s{', TIMEOUT' if log == 'TIMEOUT' else ''})",
          file=sys.stderr, flush=True)
    return results


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("route", choices=sorted(ROUTES))
    ap.add_argument("tests", type=Path)
    ap.add_argument("out", type=Path)
    ap.add_argument("only", nargs="?")
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--timeout", type=int, default=180)
    a = ap.parse_args()
    only = re.compile(a.only) if a.only else None
    proj, sub, imp = ROUTES[a.route]
    work = proj / sub
    work.mkdir(parents=True, exist_ok=True)
    files = []
    for p in sorted(a.tests.rglob("*.lean")):
        rel = p.relative_to(a.tests)
        if SKIP & set(rel.parts[:-1]):
            continue
        if only and not only.search(str(rel)):
            continue
        if not CALL.search(p.read_text()):
            continue
        files.append(p)
    with ThreadPoolExecutor(max_workers=a.jobs) as ex:
        parts = list(ex.map(lambda p: one(a.route, a.tests, p, proj, work, imp, a.timeout), files))
    results = [r for part in parts for r in part]
    a.out.write_text(json.dumps(results, indent=1))
    from collections import Counter
    print(Counter(r["verdict"] for r in results))


if __name__ == "__main__":
    main()
