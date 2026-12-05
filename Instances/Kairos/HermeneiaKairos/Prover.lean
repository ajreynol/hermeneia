import HermeneiaCpc.Reify
import KairosSoundness

/-!
# `kairos`: cvc5, checked by Kairos, as a decision procedure for Lean goals

The goal's hypotheses are read into `BForm`s (`HermeneiaCpc/Reify.lean`) and
printed as SMT-LIB; **cvc5 runs at elaboration time** and prints a CPC proof,
which is embedded in the proof term as a string. `checkK` — the proof parses,
Kairos accepts it as a refutation of its assumptions, its translation checks,
and those assumptions decode to conjuncts of the hypotheses — is evaluated once
by `native_decide`; `refuteK` turns a passing check into `False`. cvc5 is not
trusted: a wrong proof fails the check.
-/

open Eo Smtm SmtEval
open Hermeneia.Cpc.Reflect

namespace Hermeneia.Kairos.Prover

def decimal (s : List Nat) : Nat := s.foldl (fun acc c => acc * 10 + (c - 48)) 0

/-- Logos numbers constants `@u.1`, `@u.2`, … in the order the proof declares
them; `tbl` maps that number back to the atom. Not trusted. -/
def lkK (tbl : List Nat) (s : native_String) : Nat := tbl.getD (decimal (s.drop 3) - 1) 0

def checkK (tbl : List Nat) (txt : String) (hyps : List BForm) : Bool :=
  match parseProof txt with
  | .ok (as, cs) =>
    _root_.Kairos.Checker.kairos_checker_is_refutation (logos_assumption_arglist as) cs &&
    _root_.Kairos.Translate.kairos_check_translation as cs &&
    checkCore (lkK tbl) (__eo_to_smt (argListAssumes (logos_assumption_arglist as))) hyps
  | .error _ => false

theorem refuteK (tbl : List Nat) (txt : String) (hyps : List BForm) (hc : checkK tbl txt hyps = true) :
    ∀ (vp : Nat → Prop) (vz : Nat → Int), AllHold vp vz hyps → False := by
  intro vp vz hh
  unfold checkK at hc
  split at hc
  · simp only [Bool.and_eq_true] at hc
    obtain ⟨⟨hK, hT⟩, hc⟩ := hc
    exact refute (_root_.Kairos.Soundness.correct___kairos_check _ _ hK hT) (lkK tbl) hyps hc vp vz hh
  · simp at hc

/-! ## The SMT-LIB query -/

def smtI : IExpr → String
  | .atom i => s!"x{i}"
  | .num k => if k < 0 then s!"(- {-k})" else toString k
  | .add a b => s!"(+ {smtI a} {smtI b})"
  | .sub a b => s!"(- {smtI a} {smtI b})"
  | .mul a b => s!"(* {smtI a} {smtI b})"
  | .neg a => s!"(- {smtI a})"

def smtB : BForm → String
  | .atom i => s!"p{i}"
  | .tt => "true"
  | .ff => "false"
  | .not f => s!"(not {smtB f})"
  | .and f g => s!"(and {smtB f} {smtB g})"
  | .or f g => s!"(or {smtB f} {smtB g})"
  | .imp f g => s!"(=> {smtB f} {smtB g})"
  | .iff f g => s!"(= {smtB f} {smtB g})"
  | .eq a b => s!"(= {smtI a} {smtI b})"
  | .lt a b => s!"(< {smtI a} {smtI b})"
  | .le a b => s!"(<= {smtI a} {smtI b})"
  | .gt a b => s!"(> {smtI a} {smtI b})"
  | .ge a b => s!"(>= {smtI a} {smtI b})"

def cvc5Opts : Array String :=
  #["--dag-thresh=0", "--simplification=none", "--proof-elim-subtypes",
    "--proof-granularity=dsl-rewrite", "--no-proof-chain-m-res",
    "--dump-proofs", "--proof-format=cpc"]

/-- Run cvc5; return the proof text and the constant table. -/
def solve (isProp : Array Bool) (hyps : List BForm) : IO (String × List Nat) := do
  let decls := (List.range isProp.size).map fun i =>
    if isProp[i]! then s!"(declare-const p{i} Bool)" else s!"(declare-const x{i} Int)"
  let q := "\n".intercalate ("(set-logic ALL)" :: decls ++ hyps.map (s!"(assert {smtB ·})") ++ ["(check-sat)", ""])
  IO.FS.withTempFile fun h path => do
    h.putStr q; h.flush
    let out ← IO.Process.output { cmd := "cvc5", args := cvc5Opts.push path.toString }
    let lines := out.stdout.splitOn "\n" |>.filter (· ≠ "")
    match lines with
    | "unsat" :: body =>
      let body := if body.head? == some "(" then body.drop 1 else body
      let body := if body.getLast? == some ")" then body.dropLast else body
      let tbl := body.filterMap fun l =>
        if l.startsWith "(declare-const " then
          let name := ((l.drop 15).takeWhile (· ≠ ' ')).toString
          some ((name.drop 1).toString.toNat!)
        else none
      return ("\n".intercalate body ++ "\n", tbl)
    | ans :: _ => throw <| IO.userError s!"cvc5 answered {ans}{out.stderr}"
    | [] => throw <| IO.userError s!"cvc5 printed nothing: {out.stderr}"

open Lean Elab Tactic in
/-- Close the goal by a cvc5 proof, checked by Kairos inside Lean. -/
elab "kairos" : tactic => reflectWith fun g => do
  let (txt, tbl) ← solve g.atoms.isProp g.hyps
  let c := mkApp3 (mkConst ``checkK) (toExpr tbl) (mkStrLit txt) g.hypsE
  let ok ← try nativeDecide c catch e =>
    throwError "kairos: the proof was not accepted\n{e.toMessageData}"
  return mkApp4 (mkConst ``refuteK) (toExpr tbl) (mkStrLit txt) g.hypsE ok

end Hermeneia.Kairos.Prover

#print axioms Hermeneia.Kairos.Prover.refuteK
