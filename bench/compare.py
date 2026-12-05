#!/usr/bin/env python3
"""Three provers on the same Lean goals: `telos`, `kairos`, lean-smt's `smt`.

Every goal is one Lean theorem; the three files for it differ only in the
tactic. `telos` and `kairos` are Hermeneia's reflective tactics
(Instances/HermeneiaTelos/Prover.lean, Instances/Kairos/HermeneiaKairos/Prover.lean);
`smt` is lean-smt's, given every hypothesis by name.

What is timed is the whole `lake lean` of the file (reading the goal, solving,
checking, the kernel), the minimum of --repeat runs, less the same for a file
with the imports alone. Peak memory is the run's maximum resident set.

    bench/compare.py [--suites misc,chain,php,diamonds] [--repeat 3] [--timeout 300]
                     [--out bench/compare-results.json]
"""
from __future__ import annotations

import argparse
import itertools
import json
import re
import subprocess
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
PROJ = {
    "telos": (ROOT / "Instances", "import HermeneiaTelos.Prover", "telos"),
    "kairos": (ROOT / "Instances/Kairos", "import HermeneiaKairos.Prover", "kairos"),
    "smt": (HERE / "lean-smt", "import Smt", None),
}
ROUTES = list(PROJ)


class Goal:
    def __init__(self, name: str, binders: str, hyps: list[str], concl: str = "False",
                 expect: bool = True, note: str = ""):
        self.name, self.binders, self.hyps, self.concl = name, binders, hyps, concl
        self.expect, self.note = expect, note

    def file(self, route: str, raised: bool = False) -> str:
        _, imp, tac = PROJ[route]
        hs = " ".join(f"(h{i} : {h})" for i, h in enumerate(self.hyps))
        if tac is None:
            tac = "smt [" + ", ".join(f"h{i}" for i in range(len(self.hyps))) + "]"
        thm = "cmp_" + re.sub(r"\W", "_", self.name)
        if raised:
            imp += "\n\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0"
        return (f"{imp}\n\ntheorem {thm} {self.binders} {hs} : {self.concl} := by\n  {tac}\n\n"
                f"#print axioms {thm}\n")


# ---- the suites --------------------------------------------------------------

def misc() -> list[Goal]:
    return [
        Goal("lin_solve", "(x y : Int)", ["2 * x + 3 * y = 7", "x - y = 1"], "x = 2",
             note="linear equations, goal not False"),
        Goal("parity", "(x y : Int)", ["2 * x = 2 * y + 1"], note="needs integer reasoning (gcd)"),
        Goal("neg_lits", "(x : Int)", ["x ≥ -3", "x < -5"], note="negative literals"),
        Goal("ne_cases", "(x : Int)", ["0 ≤ x", "x ≤ 2", "x ≠ 0", "x ≠ 1", "x ≠ 2"],
             note="disequalities: case splits"),
        Goal("iff_chain", "(p q r : Prop)", ["p ↔ q", "q ↔ r", "p"], "r", note="propositional, ↔"),
        Goal("not_iff", "(p q : Prop)", ["¬ (p ↔ q)", "p", "q"], note="propositional"),
        Goal("imp_arith", "(p : Prop) (x : Int)", ["p → x ≥ 5", "¬ p → x ≥ 7"], "x ≥ 5",
             note="Boolean structure over arithmetic"),
        Goal("mod_atoms", "(x : Int)", ["x % 2 = 1", "x % 2 = 0"],
             note="`x % 2` is outside the fragment: an atom, and the goal still follows"),
        Goal("nonlin_sq", "(x : Int)", ["x * x < 0"], note="nonlinear"),
        Goal("nonlin_pos", "(x y : Int)", ["x > 0", "y > 0", "x * y ≤ 0"], note="nonlinear"),
        Goal("distrib", "(x y z : Int)", ["x * (y + z) ≠ x * y + x * z"],
             note="nonlinear identity: polynomial normalisation"),
        Goal("uf_congr", "(f : Int → Int) (x y : Int)", ["x = y", "f x ≠ f y"],
             note="uninterpreted function: outside the Hermeneia fragment"),
        Goal("not_a_theorem", "(x y : Int)", ["x < y"], "y < x + 1", expect=False,
             note="false (x = 0, y = 5): every route must fail"),
    ]


def chain(n: int) -> Goal:
    xs = [f"x{i}" for i in range(1, n + 1)]
    hs = [f"{xs[i]} < {xs[i + 1]}" for i in range(n - 1)] + [f"{xs[-1]} < {xs[0]} + {n - 1}"]
    return Goal(f"chain{n}", f"({' '.join(xs)} : Int)", hs)


def php(n: int) -> Goal:
    """n + 1 pigeons, n holes: propositional, exponential for resolution."""
    P = lambda i, j: f"p{i}_{j}"
    atoms = [P(i, j) for i in range(n + 1) for j in range(n)]
    hs = [" ∨ ".join(P(i, j) for j in range(n)) for i in range(n + 1)]
    hs += [f"¬ ({P(i, j)} ∧ {P(k, j)})" for j in range(n) for i, k in itertools.combinations(range(n + 1), 2)]
    return Goal(f"php{n}", f"({' '.join(atoms)} : Prop)", hs)


def diamonds(n: int) -> Goal:
    """x₀ = 0, each step +1 or +2, yet xₙ > 2n: case splits over arithmetic."""
    xs = [f"x{i}" for i in range(n + 1)]
    hs = ["x0 = 0"] + [f"x{i + 1} = x{i} + 1 ∨ x{i + 1} = x{i} + 2" for i in range(n)]
    hs.append(f"x{n} > {2 * n}")
    return Goal(f"diamonds{n}", f"({' '.join(xs)} : Int)", hs)


SUITES = {
    "misc": lambda: misc(),
    "chain": lambda: [chain(n) for n in (2, 8, 32, 64, 128, 256, 512)],
    "php": lambda: [php(n) for n in (2, 3, 4, 5, 6)],
    "large": lambda: [chain(256), chain(512), php(7), diamonds(10), diamonds(12)],
    "diamonds": lambda: [diamonds(n) for n in (2, 4, 6, 8, 10, 12)],
}

# ---- running -----------------------------------------------------------------

def run(proj: Path, rel: str, timeout: int) -> dict:
    t = time.monotonic()
    try:
        p = subprocess.run(["/usr/bin/time", "-f", "MAXRSS %M", "lake", "lean", rel], cwd=proj,
                           capture_output=True, text=True, timeout=timeout)
    except subprocess.TimeoutExpired:
        return {"ok": False, "time": float(timeout), "err": "timeout", "rss": None, "axioms": ""}
    dt = time.monotonic() - t
    out = p.stdout + p.stderr
    errs = [l for l in out.splitlines() if "error" in l]
    rss = re.search(r"MAXRSS (\d+)", out)
    ax = re.search(r"depends on axioms: \[([^\]]*)\]", out.replace("\n", " "))
    return {"ok": p.returncode == 0 and not errs, "time": dt,
            "err": errs[0].split("error:", 1)[-1].strip()[:200] if errs else "",
            "rss": int(rss.group(1)) // 1024 if rss else None,
            "axioms": re.sub(r"\s+", " ", ax.group(1)) if ax else ""}


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--suites", default="misc,chain,php,diamonds")
    ap.add_argument("--routes", default=",".join(ROUTES))
    ap.add_argument("--repeat", type=int, default=3)
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--raise-limits", action="store_true",
                    help="maxRecDepth 100000 and maxHeartbeats 0 in every file, every route")
    ap.add_argument("--out", default=str(HERE / "compare-results.json"))
    a = ap.parse_args()
    routes = a.routes.split(",")

    base = {}
    for r in routes:
        proj, imp, _ = PROJ[r]
        (proj / "Bench").mkdir(exist_ok=True)
        (proj / "Bench/CmpBase.lean").write_text(imp + "\n")
        run(proj, "Bench/CmpBase.lean", a.timeout)
        base[r] = min(run(proj, "Bench/CmpBase.lean", a.timeout)["time"] for _ in range(a.repeat))
    print("baseline (imports only): " + ", ".join(f"{r} {base[r]:.2f}s" for r in routes), flush=True)

    results = []
    for suite in a.suites.split(","):
        for g in SUITES[suite]():
            row = {"suite": suite, "goal": g.name, "hyps": len(g.hyps), "expect": g.expect,
                   "note": g.note}
            for r in routes:
                proj = PROJ[r][0]
                rel = f"Bench/Cmp_{g.name}.lean"
                (proj / rel).write_text(g.file(r, a.raise_limits))
                best = run(proj, rel, a.timeout)
                if best["ok"]:
                    for _ in range(a.repeat - 1):
                        again = run(proj, rel, a.timeout)
                        if again["ok"] and again["time"] < best["time"]:
                            best = again
                best["net"] = None if best["err"] == "timeout" else round(best["time"] - base[r], 2)
                row[r] = best
            results.append(row)
            cells = []
            for r in routes:
                c = row[r]
                cells.append(f"{r} " + (f"{c['net']:.2f}s" if c["ok"] else
                                        ("TIMEOUT" if c["err"] == "timeout" else "fail")))
            print(f"{suite:9} {g.name:15} " + "  ".join(cells), flush=True)
            for r in routes:
                if not row[r]["ok"] and row[r]["err"] != "timeout":
                    print(f"    {r}: {row[r]['err']}", flush=True)
            Path(a.out).write_text(json.dumps({"baseline": base, "results": results}, indent=1) + "\n")
    Path(a.out).write_text(json.dumps({"baseline": base, "results": results}, indent=1) + "\n")


if __name__ == "__main__":
    main()
