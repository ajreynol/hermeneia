#!/usr/bin/env python3
"""Three provers on the same Lean goals: `telos`, `kairos`, lean-smt's `smt`.

Every goal is one Lean theorem; the three files for it differ only in the
tactic. `telos` and `kairos` are Hermeneia's reflective tactics
(Instances/HermeneiaTelos/Prover.lean, Instances/HermeneiaKairos/Prover.lean);
`smt` is lean-smt's, given every hypothesis by name; `smt-native` is the same
with `smt +native`; `smt-pre` and `smt-pre-native` are those two with lean-smt
precompiled (the last three are not run unless named in --routes).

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
    "kairos": (ROOT / "Instances", "import HermeneiaKairos.Prover", "kairos"),
    # `Smt.Real` brings Mathlib's reals (and `|x|`); without it real goals do
    # not elaborate. Added 2026-12-05 for C8; earlier smt runs imported `Smt` only.
    "smt": (HERE / "lean-smt", "import Smt\nimport Smt.Real", None),
    # lean-smt's native mode: polynomial normalisation and a few evaluation steps
    # run as compiled code (`Lean.ofReduceBool`), the rest is still reconstructed.
    # Not in the default routes. Added 2026-12-07.
    "smt-native": (HERE / "lean-smt", "import Smt\nimport Smt.Real", "smt +native"),
    # The same two modes with lean-smt precompiled, as Telos and Kairos are: its
    # `Smt` library is built as a shared library and run as native code
    # (bench/lean-smt-pre/setup.sh). Added 2026-12-11.
    "smt-pre": (HERE / "lean-smt-pre", "import Smt\nimport Smt.Real", None),
    "smt-pre-native": (HERE / "lean-smt-pre", "import Smt\nimport Smt.Real", "smt +native"),
}
ROUTES = ["telos", "kairos", "smt"]


class Goal:
    def __init__(self, name: str, binders: str, hyps: list[str], concl: str = "False",
                 expect: bool = True, note: str = ""):
        self.name, self.binders, self.hyps, self.concl = name, binders, hyps, concl
        self.expect, self.note = expect, note

    def file(self, route: str, raised: bool = False) -> str:
        _, imp, tac = PROJ[route]
        hs = " ".join(f"(h{i} : {h})" for i, h in enumerate(self.hyps))
        if tac is None or tac.startswith("smt"):
            tac = (tac or "smt") + " [" + ", ".join(f"h{i}" for i in range(len(self.hyps))) + "]"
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


def coverage() -> list[Goal]:
    """C1–C4 and C7 of docs/tactics-roadmap.md: Nat, division by constants,
    if/max/min/abs, divisibility, Bool, uninterpreted functions and predicates."""
    G = Goal
    return [
        G("nat_between", "(x y : Nat)", ["x < y", "y < x + 1"], note="Nat"),
        G("nat_nonneg", "(n : Nat)", ["n + 1 ≤ 0"], note="Nat: needs 0 ≤ n"),
        G("nat_sub", "(a b : Nat)", ["a - b > 0"], "b < a", note="truncated subtraction"),
        G("nat_sub_zero", "(a b : Nat)", ["a ≤ b"], "a - b = 0", note="truncated subtraction"),
        G("nat_mod", "(x : Nat)", ["x % 2 = 1", "x % 2 = 0"], note="Nat %"),
        G("nat_div", "(x : Nat)", [], "x / 2 ≤ x", note="Nat / by a constant"),
        G("nat_parity", "(n : Nat)", ["2 * n = 7"], note="Nat, integer reasoning"),
        G("nat_succ", "(n : Nat)", ["n.succ = 0"], note="Nat.succ"),
        G("int_mod_range", "(x : Int)", ["x % 3 = 5"], note="% range"),
        G("int_divmod", "(x : Int)", ["2 * (x / 2) = x + 1", "x % 2 = 0"], note="/ and % together"),
        G("ite_abs", "(x : Int)", [], "(if x < 0 then -x else x) ≥ 0", note="if-then-else"),
        G("max_ge", "(x y : Int)", [], "max x y ≥ x", note="max"),
        G("min_le", "(x y : Int)", [], "min x y ≤ y", note="min"),
        G("bool_and", "(b c : Bool)", ["(b && c) = true", "b = false"], note="Bool"),
        G("bool_decide", "(x : Int)", ["decide (x < 3) = true", "x > 5"], note="decide"),
        G("bool_beq", "(x y : Nat)", ["(x == y) = true", "x < y"], note="== on Nat"),
        G("bool_not", "(b : Bool)", ["(!b) = true", "b = true"], note="Bool"),
        G("uf_congr1", "(f : Int → Int) (x y : Int)", ["x = y", "f x ≠ f y"], note="congruence"),
        G("uf_congr2", "(g : Int → Int → Int) (x y : Int)", ["x = y"], "g x y = g y x",
          note="binary function"),
        G("uf_pred", "(p : Int → Prop) (x : Int)", ["p (x + 1)", "¬ p (1 + x)"],
          note="predicate, arithmetic argument"),
        G("uf_nested", "(f : Int → Int) (a : Int)", ["f a = a", "f (f a) ≠ a"], note="nested"),
        G("uf_arith", "(f : Int → Int) (x : Int)", ["f x > 3", "f x < 2"], note="function value in arithmetic"),
        G("uf_antisym", "(f : Int → Int) (a b : Int)", ["a ≤ b", "b ≤ a", "f a < f b"],
          note="congruence from arithmetic"),
        G("uf_div", "(x y : Int)", ["y ≠ 0", "x = y", "x / y ≠ y / x"],
          note="division by a variable, as a function"),
        G("uf_pred3", "(q : Int → Int → Int → Prop) (a b c : Int)", ["q a b c", "a = 1", "¬ q 1 b c"],
          note="ternary predicate"),
        G("uf_nat", "(g : Int → Int → Int) (n : Nat)", ["g n 0 ≠ g (n + 0) 0"], note="Nat argument"),
        # C7: the rest of the integer fragment
        G("abs_nonneg", "(x : Int)", [], "|x| ≥ 0", note="abs"),
        G("abs_lt_one", "(x y : Int)", ["|x - y| < 1"], "x = y", note="abs"),
        G("dvd_int", "(x : Int)", ["2 ∣ x", "2 ∣ x + 1"], note="divisibility"),
        G("dvd_nat", "(n : Nat)", ["3 ∣ n", "n % 3 = 1"], note="Nat divisibility"),
        G("ite_prop", "(p : Prop) [Decidable p] (x : Int)", ["if p then x > 0 else x > 1"], "x > 0",
          note="Prop-valued if"),
        G("uf_arity4", "(f : Int → Int → Int → Int → Int) (a b c d : Int)", ["a = b", "f a b c d ≠ f b a c d"],
          note="four arguments"),
        G("uf_prop_arg", "(f : Prop → Int) (p q : Prop)", ["p ↔ q", "f p ≠ f q"], note="Prop argument"),
        G("uf_nat_arg", "(f : Nat → Int) (m n : Nat)", ["m = n", "f m ≠ f n"], note="Nat argument"),
        G("uf_nat_res", "(g : Int → Nat) (x : Int)", ["(g x : Int) < 0"], note="Nat result"),
        G("uf_nat_nat", "(g : Nat → Nat) (n : Nat)", ["g (n + 1) ≠ g (1 + n)"], note="Nat to Nat"),
        G("uf_bool_res", "(b : Int → Bool) (x y : Int)", ["x = y", "b x = true", "b y = false"],
          note="Bool result"),
        G("false_uf_inj", "(f : Int → Int) (x y : Int)", ["f x = f y"], "x = y", expect=False,
          note="false: functions need not be injective"),
        G("false_pred", "(p : Int → Prop) (x : Int)", ["p x"], "p (x + 1)", expect=False, note="false"),
        G("false_nat", "(a b : Nat)", [], "a - b + b = a", expect=False, note="false when a < b"),
    ]


def reals() -> list[Goal]:
    """C8 of docs/tactics-roadmap.md: linear real arithmetic, mixed Int/ℝ, real
    functions, numerals and division by constants."""
    G = Goal
    return [
        G("r_cycle", "(x y z : ℝ)", ["x < y", "y < z", "z < x"], note="strict cycle"),
        G("r_solve", "(x y : ℝ)", ["x + y = 2", "x - y = 1"], "x = 3 / 2", note="linear system, fraction"),
        G("r_decimal", "(x : ℝ)", ["2 * x = 1"], "x = 0.5", note="decimal numeral"),
        G("r_div_const", "(x : ℝ)", ["x / 3 > 1"], "x > 3", note="division by a constant"),
        G("r_dense", "(x y : ℝ)", ["x < y"], "x < (x + y) / 2", note="density"),
        G("r_convex", "(a b t : ℝ)", ["0 ≤ t", "t ≤ 1", "a ≤ b"], "a ≤ t * a + (1 - t) * b",
          note="nonlinear (t * a)"),
        G("r_ineq_sys", "(x y : ℝ)", ["x + 2 * y ≤ 4", "3 * x - y ≥ 7", "y > 0", "x < 2"],
          note="LRA, 2 variables"),
        G("r_abs", "(x : ℝ)", [], "|x| ≥ 0", note="abs"),
        G("r_max", "(x y : ℝ)", [], "max x y ≥ y", note="max"),
        G("r_uf", "(f : ℝ → ℝ) (x y : ℝ)", ["x = y", "f x ≠ f y"], note="real function"),
        G("r_uf_mixed", "(f : ℝ → Int → ℝ) (x : ℝ) (n : Int)", ["f x n > f x n"], note="mixed function"),
        G("r_div_var", "(x y z : ℝ)", ["y = z", "x / y ≠ x / z"], note="division by a variable"),
        G("mix_cast", "(n : Int) (x : ℝ)", ["(n : ℝ) = x", "x > 1", "n ≤ 1"], note="Int → ℝ"),
        G("mix_half", "(n : Int)", ["2 * (n : ℝ) = 1"], note="mixed: needs integrality"),
        G("mix_nat", "(n : Nat) (x : ℝ)", ["(n : ℝ) < 0"], note="Nat → ℝ"),
        G("false_r_int", "(x y : ℝ)", ["x < y"], "y ≥ x + 1", expect=False,
          note="false over ℝ, true over ℤ"),
        G("false_r_div0", "(x : ℝ)", [], "x / x = 1", expect=False, note="false at 0"),
    ]


def rchain(n: int) -> Goal:
    xs = [f"x{i}" for i in range(1, n + 1)]
    hs = [f"{xs[i]} + 1 ≤ {xs[i + 1]}" for i in range(n - 1)] + [f"{xs[-1]} < {xs[0]} + {n - 1}"]
    return Goal(f"rchain{n}", f"({' '.join(xs)} : ℝ)", hs)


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


def bvwidth() -> list[Goal]:
    """Bit-vectors at growing widths: rewriting-friendly identities and
    multiplication, which bit-level solving finds hard."""
    G = Goal
    out = []
    for w in (8, 16, 32, 64):
        b = f"(x y : BitVec {w})"
        out += [
            G(f"bv_addcomm{w}", b, [], "x + y = y + x", note="commutativity"),
            G(f"bv_absorb{w}", b, [], "(x &&& y) ||| (x &&& ~~~y) = x", note="bitwise identity"),
            G(f"bv_succ{w}", b, ["x < y"], "x + 1 ≤ y", note="unsigned order"),
            G(f"bv_mul3_{w}", b, [], "x * 3 = x + x + x", note="multiplication by a constant"),
            G(f"bv_mulcomm{w}", b, [], "x * y = y * x", note="multiplication: hard bit-level"),
        ]
    return out


def quant(n: int) -> Goal:
    """∀ x, p x → p (x + 1); p 0; ¬ p n: instantiation n deep."""
    return Goal(f"quant_step{n}", "(p : Int → Prop)", ["∀ x, p x → p (x + 1)", "p 0", f"¬ p {n}"])


def euf(n: int) -> Goal:
    """f applied n times along a chain of equalities: congruence closure."""
    fa = lambda k, v: "f (" * k + v + ")" * k
    hs = [f"a{i} = a{i + 1}" for i in range(n)]
    return Goal(f"euf_chain{n}", f"(f : Int → Int) ({' '.join(f'a{i}' for i in range(n + 1))} : Int)",
                hs, f"{fa(n, 'a0')} = {fa(n, f'a{n}')}")


def nonlin() -> list[Goal]:
    G = Goal
    return [
        G("nl_sq_pos", "(x : Int)", ["x > 1"], "x * x > x", note="nonlinear"),
        G("nl_cube", "(x : Int)", ["0 ≤ x"], "x * x * x ≥ 0", note="nonlinear, degree 3"),
        G("nl_prod_pos", "(x y : Int)", ["x > 0", "y > 0"], "x * y > 0", note="nonlinear"),
        G("nl_sumsq", "(x y : Int)", [], "x * x + y * y ≥ 0", note="sum of squares"),
        G("nl_real_amgm", "(x y : ℝ)", [], "2 * x * y ≤ x * x + y * y", note="needs (x-y)² ≥ 0"),
        G("nl_mono", "(x y z : Int)", ["0 < z", "x < y"], "x * z < y * z", note="monotonicity"),
    ]


def mixed(n: int) -> Goal:
    """UF over a linear chain: f monotone on a chain of n, f x0 ≥ f xn + 1."""
    xs = [f"x{i}" for i in range(n + 1)]
    hs = [f"x{i} ≤ x{i + 1}" for i in range(n)] + [f"x{n} ≤ x0"] + [f"f x{n} < f x0"]
    return Goal(f"mixed{n}", f"(f : Int → Int) ({' '.join(xs)} : Int)", hs)


def hard() -> list[Goal]:
    """Harder goals, to separate the producers: bit-level search, instantiation
    breadth, nonlinear reasoning."""
    G = Goal
    out = []
    for w in (8, 16, 32):
        b = f"(x y z : BitVec {w})"
        out += [G(f"bv_distrib{w}", b, [], "(x + y) * z = x * z + y * z", note="distributivity"),
                G(f"bv_nosqrt{w}", b, [], f"x * x ≠ 2#{w}", note="no square is 2: bit-level search")]
    out += [
        G("q_additive", "(f : Int → Int) (a : Int)", ["∀ x y, f (x + y) = f x + f y"], "f 0 = 0",
          note="instantiate at 0, 0"),
        G("q_additive2", "(f : Int → Int) (a : Int)", ["∀ x y, f (x + y) = f x + f y"], "f (2 * a) = 2 * f a",
          note="instantiate at a, a"),
        G("q_inj", "(f : Int → Int) (a b : Int)", ["∀ x, f (f x) = x", "f a = f b"], "a = b",
          note="involution is injective"),
    ]
    for n in (4, 8, 16):
        xs = " ".join(f"a{i}" for i in range(n + 1))
        hs = ["∀ x y z, r x y → r y z → r x z"] + [f"r a{i} a{i + 1}" for i in range(n)]
        out.append(G(f"q_trans{n}", f"(r : Int → Int → Prop) ({xs} : Int)", hs, f"r a0 a{n}",
                     note="transitivity, n instantiations"))
    out += [
        G("nl_amgm_int", "(x y : Int)", [], "2 * x * y ≤ x * x + y * y", note="needs (x-y)² ≥ 0"),
        G("nl_cancel", "(x y : Int)", ["x * y = 6", "x = 2"], "y = 3", note="nonlinear, solved by substitution"),
        G("nl_real_sq", "(x : ℝ)", ["x * x < 0"], note="nonlinear real"),
        G("nl_real_mono", "(x y : ℝ)", ["0 ≤ x", "x ≤ y"], "x * x ≤ y * y", note="nonlinear real"),
    ]
    return out


SUITES = {
    "hard": lambda: hard(),
    "bvwidth": lambda: bvwidth(),
    "quant": lambda: [quant(n) for n in (2, 4, 8, 16, 32)],
    "euf": lambda: [euf(n) for n in (4, 16, 64, 128)],
    "nonlin": lambda: nonlin(),
    "mixed": lambda: [mixed(n) for n in (8, 32, 64, 128)],
    "misc": lambda: misc(),
    "coverage": lambda: coverage(),
    "reals": lambda: reals(),
    "rchain": lambda: [rchain(n) for n in (2, 8, 32, 64, 128)],
    "chain": lambda: [chain(n) for n in (2, 8, 32, 64, 128, 256, 512)],
    "php": lambda: [php(n) for n in (2, 3, 4, 5, 6)],
    "large": lambda: [chain(256), chain(512), php(7), diamonds(10), diamonds(12)],
    # `large` without chain 512, whose lean-smt run peaks at 25 GB, and that one
    # alone, to run on the Hermeneia routes when memory is short
    "large-light": lambda: [chain(256), php(7), diamonds(10), diamonds(12)],
    "chain512": lambda: [chain(512)],
    "chain-light": lambda: [chain(n) for n in (2, 8, 32, 64, 128, 256)],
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
    axioms = [x.strip() for x in ax.group(1).split(",")] if ax else []
    # `smt +native` adds one axiom per native step (`<thm>._native.Smt.polynorm.ax_…`):
    # counted, not listed. A Hermeneia proof's one `native_decide` axiom is listed.
    native = [x for x in axioms if "._native.Smt." in x]
    res = {"ok": p.returncode == 0 and not errs, "time": dt,
           "err": errs[0].split("error:", 1)[-1].strip()[:200] if errs else "",
           "rss": int(rss.group(1)) // 1024 if rss else None,
           "axioms": ", ".join(x for x in axioms if x not in native)}
    if native:
        res["native_axioms"] = len(native)
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--suites", default="misc,coverage,chain,php,diamonds")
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
        # one directory per route: `telos` and `kairos` share a project
        (proj / "Bench" / r).mkdir(parents=True, exist_ok=True)
        (proj / f"Bench/{r}/CmpBase.lean").write_text(imp + "\n")
        run(proj, f"Bench/{r}/CmpBase.lean", a.timeout)
        base[r] = min(run(proj, f"Bench/{r}/CmpBase.lean", a.timeout)["time"] for _ in range(a.repeat))

    def rebase() -> None:
        """Measure the baseline again and keep the minimum: a baseline taken
        under load would make every net time too small, even negative."""
        for r in routes:
            base[r] = min(base[r], run(PROJ[r][0], f"Bench/{r}/CmpBase.lean", a.timeout)["time"])

    def save() -> None:
        for row in results:
            for r in routes:
                c = row[r]
                c["net"] = None if c["err"] == "timeout" else round(c["time"] - base[r], 2)
        Path(a.out).write_text(json.dumps({"baseline": base, "results": results}, indent=1) + "\n")

    print("baseline (imports only): " + ", ".join(f"{r} {base[r]:.2f}s" for r in routes), flush=True)

    results = []
    for suite in a.suites.split(","):
        for g in SUITES[suite]():
            row = {"suite": suite, "goal": g.name, "hyps": len(g.hyps), "expect": g.expect,
                   "note": g.note}
            for r in routes:
                proj = PROJ[r][0]
                rel = f"Bench/{r}/Cmp_{g.name}.lean"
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
            save()
        rebase()
    save()
    print("final baseline: " + ", ".join(f"{r} {base[r]:.2f}s" for r in routes), flush=True)
    for row in results:
        cells = [f"{r} " + (f"{row[r]['net']:.2f}s" if row[r]["ok"] else
                            ("TIMEOUT" if row[r]["err"] == "timeout" else "fail")) for r in routes]
        print(f"{row['suite']:9} {row['goal']:15} " + "  ".join(cells))


if __name__ == "__main__":
    main()
