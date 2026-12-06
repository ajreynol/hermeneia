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

    usage: transplant.py <telos|kairos|smt> <lean-smt-tests> <out.json> [file-regex]

A test file's own `notation "ℕ" => Nat` is dropped on the Hermeneia routes:
Mathlib, which they import, defines the same notation, and the two clash
("Ambiguous term"). With `file-regex`, only the matching test files are run.

Run from the repository root. Copies are written to
`Instances/HermeneiaTelos/LS/` or `Instances/Kairos/HermeneiaKairos/LS/` and
removed afterwards.
"""

import json
import os
import re
import signal
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
ROUTES = {
    "telos": (ROOT / "Instances", "HermeneiaTelos/LS", "import HermeneiaTelos.Prover"),
    "kairos": (ROOT / "Instances/Kairos", "HermeneiaKairos/LS", "import HermeneiaKairos.Prover"),
    # lean-smt itself, on the same call sites: the calls are left as they are
    "smt": (ROOT / "bench/lean-smt", "Bench/LS", None),
}
SKIP = {"Unit", "Playground", "Reconstruction", "Solver", "Concretize"}

CALL = re.compile(r"\bsmt(?:_show)?\b(?:\s*\+\w+)*(?:\s*\(\s*\w+\s*:=[^()]*(?:\([^()]*\))?[^()]*\))*"
                  r"(?:\s*\[[^\[\]]*(?:\[[^\[\]]*\][^\[\]]*)*\])?")


def run(proj: Path, dst: Path, text: str) -> str:
    dst.write_text(text)
    # its own process group, so that a timeout stops `lean` too, not only `lake`
    p = subprocess.Popen(["lake", "lean", str(dst.relative_to(proj))], cwd=proj,
                         stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                         start_new_session=True)
    try:
        out, err = p.communicate(timeout=900)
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


def main() -> None:
    route, tests, out = sys.argv[1], Path(sys.argv[2]), Path(sys.argv[3])
    only = re.compile(sys.argv[4]) if len(sys.argv) > 4 else None
    proj, sub, imp = ROUTES[route]
    work = proj / sub
    work.mkdir(parents=True, exist_ok=True)
    results = []
    for p in sorted(tests.rglob("*.lean")):
        rel = p.relative_to(tests)
        if SKIP & set(rel.parts[:-1]):
            continue
        if only and not only.search(str(rel)):
            continue
        src = p.read_text()
        if not CALL.search(src):
            continue
        lines = [l for l in src.split("\n")]
        body = [l for l in lines if not l.startswith("import ")
                and not (imp and re.fullmatch(r'notation\s+"ℕ"\s*=>\s*Nat\s*', l))]
        imps = [l for l in lines if l.startswith("import ")]
        text = (imp or "\n".join(imps)) + "\n" + "\n".join(body)
        sites = []
        shows = set()
        def sub_call(m):
            line = text.count("\n", 0, m.start()) + 1
            sites.append(line)
            if m.group(0).startswith("smt_show") or "+showQuery" in m.group(0):
                shows.add(line)
            if route == "smt":
                return m.group(0)
            # the hints, kept: the Hermeneia tactics take them too
            hints = re.search(r"\[.*\]\s*$", m.group(0), re.S)
            if hints:
                items = [h for h in re.split(r",\s*", hints.group(0)[1:-1].strip()) if h and h != "*"]
                return route + (" [" + ", ".join(items) + "]" if items else "")
            return route
        probe = CALL.sub('fail "hermeneia-probe"', text)
        text = CALL.sub(sub_call, text)
        dst = work / ("T_" + re.sub(r"[^A-Za-z0-9_]", "_", str(rel.with_suffix(""))) + ".lean")
        # every call site must be reached: with each call replaced by `fail`,
        # each must fail; one that does not is never elaborated
        log = run(proj, dst, probe)
        reached = {l for (l, e) in errors(log, dst) if "hermeneia-probe" in e}
        log = run(proj, dst, text)
        errs = errors(log, dst)
        for line in sites:
            if not any(line - 2 <= l <= line for l in reached):
                results.append({"file": str(rel), "line": line, "verdict": "not-reached",
                                "show_only": line in shows,
                                "errors": []})
                continue
            # Lean reports a tactic's error at the call or at the declaration's
            # first lines, just above it
            mine = [e for (l, e) in errs if line - 2 <= l <= line]
            if log == "TIMEOUT":
                verdict = "timeout"
            elif not mine:
                verdict = "proved"
            elif route == "smt" or any(e.startswith(route + ":") for e in mine):
                verdict = "tactic-failed"
            else:
                verdict = "other-error"
            results.append({"file": str(rel), "line": line, "verdict": verdict,
                            "show_only": line in shows,
                            "errors": [e[:200] for (l, e) in errs if line - 2 <= l <= line]})
        n = sum(1 for r in results if r["file"] == str(rel))
        ok = sum(1 for r in results if r["file"] == str(rel) and r["verdict"] == "proved")
        print(f"{rel}: {ok}/{n}", file=sys.stderr)
    out.write_text(json.dumps(results, indent=1))
    from collections import Counter
    print(Counter(r["verdict"] for r in results))


if __name__ == "__main__":
    main()
