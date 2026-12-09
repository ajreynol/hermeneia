#!/usr/bin/env python3
"""R5 (docs/replay.md): time the same goals through Telos, cvc5 + Kairos, and lean-smt.

The family `chain n`: x1 < x2, ..., x(n-1) < xn, and xn < x1 + (n-1). Unsat over
Int, sat over the rationals, so every route needs integer reasoning.

For each n this writes one Lean file per route, elaborates it with
`lake lean` in that route's project, and reports the minimum wall time of --repeat runs minus the time of a
file with the same imports and nothing else (loading the imports dominates).

  Telos   Instances/Bench/TelosChain<n>.lean      `Frontend.solve sc = .ok .unsat` by native_decide
  Kairos  Instances/Bench/Kairos/KairosChain<n>.lean  cvc5's proof, parsed and checked by Kairos, by native_decide
  lean-smt bench/lean-smt/Bench/SmtChain<n>.lean  `by smt [...]`

What is timed for Telos and Kairos is the producer step: the one computation
the kernel cannot do. The transfer into a Lean proposition (Fragment.transfer
plus nEval) is not included; R4's two Arith examples measure it at well under
a second. For lean-smt what is timed is the whole tactic: cvc5 plus
reconstruction.

    bench/run.py [--cvc5 PATH] [--sizes 2,4,8,16] [--timeout 600]
"""
import argparse
import re
import subprocess
import tomllib
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
TELOS_PROJ = ROOT / "Instances"
KAIROS_PROJ = ROOT / "Instances"
KB = "Bench/Kairos"  # Kairos's files, beside Telos's in the same project
SMT_PROJ = HERE / "lean-smt"

CVC5_OPTS = ["--dag-thresh=0", "--simplification=none", "--proof-elim-subtypes",
             "--proof-granularity=dsl-rewrite", "--no-proof-chain-m-res"]


def smt2(n: int) -> str:
    xs = [f"x{i}" for i in range(1, n + 1)]
    lines = ["(set-logic QF_LIA)"] + [f"(declare-const {x} Int)" for x in xs]
    lines += [f"(assert (< {xs[i]} {xs[i + 1]}))" for i in range(n - 1)]
    lines += [f"(assert (< {xs[-1]} (+ {xs[0]} {n - 1})))", "(check-sat)"]
    return "\n".join(lines) + "\n"


def telos_file(n: int) -> str:
    xs = [f"x{i}" for i in range(1, n + 1)]
    defs = [f'def {x} : Node := Node.mkVar "{x}" .integer' for x in xs]
    asserts = [f"Node.mkNode .LT #[{xs[i]}, {xs[i + 1]}]" for i in range(n - 1)]
    asserts.append(f"Node.mkNode .LT #[{xs[-1]}, Node.mkNode .ADD #[{xs[0]}, .const (.integer {n - 1})]]")
    items = ", ".join(f'⟨"a{i}", .ok ({a})⟩' for i, a in enumerate(asserts))
    return f"""import TelosFull.Main
open Telos
namespace Bench.TelosChain{n}
{chr(10).join(defs)}
def sc : Frontend.Script := {{ decls := [], names := {{}}, queries := [], assertions := [{items}] }}
theorem solved : Frontend.solve sc = .ok .unsat := by native_decide
end Bench.TelosChain{n}
"""


def kairos_file(n: int) -> str:
    return f"""import KairosVerification.Soundness
open Eo
namespace Bench.KairosChain{n}
def proofText : String := include_str "chain{n}.cpc"
theorem accepted :
    (match parseProof proofText with
      | .ok (as, cs) =>
          Kairos.Checker.kairos_checker_is_refutation (logos_assumption_arglist as) cs &&
          Kairos.Translate.kairos_check_translation as cs
      | .error _ => false) = true := by
  native_decide
end Bench.KairosChain{n}
"""


def kairos_full_file(n: int, proof: str) -> str:
    """The whole theorem, as HermeneiaKairos/Arith.lean does it: Kairos's check,
    then Fragment.transfer with nEval, then omega. Logos's parser numbers the
    constants in the order the proof declares them and lists the assumptions in
    the order it assumes them, so both are read from the proof text."""
    import re
    decls = re.findall(r"^\(declare-const (\S+) Int\)", proof, re.M)
    uid = {name: k + 1 for k, name in enumerate(decls)}
    X = lambda name: f"(Term.UConst {uid[name]} (Term.UOp UserOp.Int))"
    U = lambda name: f"(SmtTerm.UConst (native_string_lit \"@u.{uid[name]}\") SmtType.Int)"
    eo, smt, lean = [], [], []
    defs = dict(re.findall(r"^\(define (@\S+) \(\) (.*)\)$", proof, re.M))
    for f in re.findall(r"^\(assume \S+ (.*)\)$", proof, re.M):
        for name, body in defs.items():   # expand `define`d names (one level is all these use)
            f = re.sub(re.escape(name) + r"(?![0-9])", body, f)
        m = re.fullmatch(r"\(< (\S+) (\S+)\)", f)
        if m:
            a, b = m.groups()
            eo.append(f"(app2 .lt {X(a)} {X(b)})"); smt.append(f"(SmtTerm.lt {U(a)} {U(b)})")
            lean.append(f"decide ({a} < {b})")
            continue
        m = re.fullmatch(r"\(< (\S+) \(\+ (\S+) (\d+)\)\)", f)
        assert m, f
        a, b, k = m.groups()
        eo.append(f"(app2 .lt {X(a)} (app2 .plus {X(b)} (app2 .plus (Term.Numeral {k}) (Term.Numeral 0))))")
        smt.append(f"(SmtTerm.lt {U(a)} (SmtTerm.plus {U(b)} (SmtTerm.plus (SmtTerm.Numeral {k}) (SmtTerm.Numeral 0))))")
        lean.append(f"decide ({a} < {b} + ({k} + 0))")
    L = "[" + ", ".join(eo) + "]"
    B = "true"
    for t in lean:          # nEval's value of S, written out: the same nesting
        B = f"({t} && {B})"
    S = "(SmtTerm.Boolean true)"
    for t in smt:           # argListAssumes of the reversed list: last assumption outermost
        S = f"(SmtTerm.and {t} {S})"
    xs = [f"x{i}" for i in range(1, n + 1)]
    arms = "\n".join(f'    | {uid[x]} => {x}' for x in decls)
    goal = " ∧ ".join([f"x{i} < x{i + 1}" for i in range(1, n)] + [f"x{n} < x1 + {n - 1}"])
    return f"""import HermeneiaCpc.Fragment
import KairosVerification.Soundness
open Eo Smtm SmtEval Hermeneia.Cpc
namespace Bench.KairosFull{n}
def app2 (op : UserOp) (a b : Term) : Term := Term.Apply (Term.Apply (Term.UOp op) a) b
def proofText : String := include_str "chain{n}.cpc"
def L : List Term := {L}
def F : CArgList := logos_assumption_arglist L
theorem accepted :
    (match parseProof proofText with
      | .ok (as, cs) =>
          decide (as = L) &&
          Kairos.Checker.kairos_checker_is_refutation (logos_assumption_arglist as) cs &&
          Kairos.Translate.kairos_check_translation as cs
      | .error _ => false) = true := by
  native_decide
theorem unsat : eo_satisfiability (argListAssumes F) false := by
  have h := accepted
  revert h
  cases parseProof proofText with
  | error _ => simp
  | ok pr =>
    obtain ⟨as, cs⟩ := pr
    intro h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨has, hK⟩, hT⟩ := h
    subst has
    exact _root_.Kairos.Soundness.correct___kairos_check _ _ hK hT
theorem toSmt : __eo_to_smt (argListAssumes F) = {S} := by rfl
/-- `@u.k` is the k-th constant: read the number back. -/
def idx (s : native_String) : Nat := (s.drop 3).foldl (fun acc c => acc * 10 + (c - 48)) 0
theorem refutation ({' '.join(xs)} : Int) : ¬ ({goal}) := by
  intro h
  let v : Nat → Int := fun k => match k with
{arms}
    | _ => 0
  -- nEval's value, stated outright and checked by the kernel (`rfl` reduces the
  -- name lookup `v (idx s)` on each literal name): no simp over the term
  have hb := transfer unsat (Env.ofConsts (fun _ => false) (fun s => v (idx s))) (b := {B})
    (by rw [toSmt]; rfl)
  simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not, Bool.true_eq_false, or_false] at hb
  omega
end Bench.KairosFull{n}
"""


def smt_file(n: int) -> str:
    xs = [f"x{i}" for i in range(1, n + 1)]
    hs = [f"(h{i} : {xs[i]} < {xs[i + 1]})" for i in range(n - 1)]
    hs.append(f"(h{n - 1} : {xs[-1]} < {xs[0]} + {n - 1})")
    names = ", ".join(f"h{i}" for i in range(n))
    return f"""import Smt
namespace Bench.SmtChain{n}
theorem chain ({' '.join(xs)} : Int) {' '.join(hs)} : False := by
  smt [{names}]
end Bench.SmtChain{n}
"""


def elaborate(proj: Path, rel: str, timeout: int) -> tuple[float, bool, str]:
    t = time.monotonic()
    try:
        p = subprocess.run(["lake", "lean", rel], cwd=proj, capture_output=True, text=True,
                           timeout=timeout)
    except subprocess.TimeoutExpired:
        return timeout, False, "timeout"
    dt = time.monotonic() - t
    errs = [l for l in (p.stdout + p.stderr).splitlines() if "error" in l]
    return dt, p.returncode == 0 and not errs, (errs[0][:160] if errs else "")


def warn_cvc5_pin(cvc5: str) -> None:
    """Say which cvc5 runs, and warn if it is not the pinned one (cvc5.toml)."""
    pin = tomllib.loads((ROOT / "cvc5.toml").read_text())["commit"]
    out = subprocess.run([cvc5, "--version"], capture_output=True, text=True).stdout
    print(f"cvc5: {out.splitlines()[0] if out else '?'}")
    h = re.search(r"\[git ([0-9a-f]+)", out)
    if not h or not pin.startswith(h.group(1)):
        print(f"warning: {cvc5} is not the pinned cvc5 {pin[:12]} (cvc5.toml)")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--cvc5", default="cvc5")
    ap.add_argument("--sizes", default="2,4,8,16")
    ap.add_argument("--timeout", type=int, default=600)
    ap.add_argument("--routes", default="telos,kairos,smt")
    ap.add_argument("--repeat", type=int, default=3, help="runs per cell; the minimum is reported")
    ap.add_argument("--raise-limits", action="store_true",
                    help="maxRecDepth 100000 and maxHeartbeats 0 in every generated file")
    a = ap.parse_args()
    warn_cvc5_pin(a.cvc5)
    sizes = [int(s) for s in a.sizes.split(",")]
    routes = a.routes.split(",")

    (TELOS_PROJ / "Bench").mkdir(exist_ok=True)
    (KAIROS_PROJ / KB).mkdir(parents=True, exist_ok=True)
    (SMT_PROJ / "Bench").mkdir(exist_ok=True)
    (TELOS_PROJ / "Bench/Base.lean").write_text("import TelosFull.Main\n")
    (KAIROS_PROJ / KB / "Base.lean").write_text("import KairosVerification.Soundness\n")
    (KAIROS_PROJ / KB / "BaseFull.lean").write_text("import HermeneiaCpc.Fragment\nimport KairosVerification.Soundness\n")
    (SMT_PROJ / "Bench/Base.lean").write_text("import Smt\n")

    proj = {"telos": TELOS_PROJ, "kairos": KAIROS_PROJ, "kairos-full": KAIROS_PROJ, "smt": SMT_PROJ}
    base = {}
    for r in routes:
        b = (f"{KB}/BaseFull.lean" if r == "kairos-full" else
             f"{KB}/Base.lean" if r == "kairos" else "Bench/Base.lean")
        elaborate(proj[r], b, a.timeout)  # warm
        base[r] = min(elaborate(proj[r], b, a.timeout)[0] for _ in range(a.repeat))

    print(f"baseline (imports only): " + ", ".join(f"{r} {base[r]:.2f}s" for r in routes))
    print(f"{'n':>3}  {'steps':>5}  " + "  ".join(f"{r:>14}" for r in routes))
    for n in sizes:
        q = KAIROS_PROJ / KB / f"chain{n}.smt2"
        q.write_text(smt2(n))
        out = subprocess.run([a.cvc5, *CVC5_OPTS, "--dump-proofs", "--proof-format=cpc", str(q)],
                             capture_output=True, text=True).stdout.splitlines()
        assert out and out[0] == "unsat", out[:2]
        body = out[1:]
        if body and body[0] == "(":
            body = body[1:]
        if body and body[-1] == ")":
            body = body[:-1]
        (KAIROS_PROJ / KB / f"chain{n}.cpc").write_text("\n".join(body) + "\n")
        steps = sum(1 for l in body if l.startswith("(step"))

        files = {"telos": ("Bench/TelosChain%d.lean" % n, telos_file(n)),
                 "kairos": (f"{KB}/KairosChain{n}.lean", kairos_file(n)),
                 "kairos-full": (f"{KB}/KairosFull{n}.lean", kairos_full_file(n, "\n".join(body))),
                 "smt": ("Bench/SmtChain%d.lean" % n, smt_file(n))}
        cells = []
        for r in routes:
            rel, text = files[r]
            if a.raise_limits:
                head, _, rest = text.partition("\nnamespace ")
                text = head + "\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\nnamespace " + rest
            (proj[r] / rel).write_text(text)
            runs = [elaborate(proj[r], rel, a.timeout) for _ in range(a.repeat)]
            dt = min(x[0] for x in runs); ok = all(x[1] for x in runs); err = runs[0][2]
            cells.append(f"{dt - base[r]:>9.2f}s {'ok  ' if ok else 'FAIL'}")
            if not ok:
                print(f"   {r} n={n}: {err}")
        print(f"{n:>3}  {steps:>5}  " + "  ".join(f"{c:>14}" for c in cells), flush=True)


if __name__ == "__main__":
    main()
