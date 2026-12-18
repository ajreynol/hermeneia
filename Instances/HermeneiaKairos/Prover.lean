import HermeneiaCpc.Reify
import KairosVerification.Soundness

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

/-- The name Logos gives function `f`: `@u.k`, `k` its place among the proof's
declarations (`ftbl[f] = k`). Not trusted: `checkCore` confirms it reads back. -/
def nmK (ftbl : List Nat) (f : Nat) : native_String := native_string_lit s!"@u.{ftbl.getD f 0}"

def checkK (tbl ftbl : List Nat) (txt : String) (hyps : List BForm) : Bool :=
  match parseProof txt with
  | .ok (as, cs) =>
    decide (_root_.Kairos.Checker.kairos_checker_verdict (logos_assumption_arglist as) cs = some true) &&
    _root_.Kairos.Translate.kairos_check_translation as cs &&
    checkCore (lkK tbl) (lkK tbl) (nmK ftbl)
      (__eo_to_smt (argListAssumes (logos_assumption_arglist as))) hyps
  | .error _ => false

theorem refuteK (tbl ftbl : List Nat) (txt : String) (hyps : List BForm)
    (hc : checkK tbl ftbl txt hyps = true) : ∀ V : Val, AllHold V hyps → False := by
  intro V hh
  unfold checkK at hc
  split at hc
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨⟨hK, hT⟩, hc⟩ := hc
    exact refute (_root_.Kairos.Soundness.correct___kairos_check _ _ hK hT) (lkK tbl) (lkK tbl)
      (nmK ftbl) hyps hc V hh
  · simp at hc

/-! ## The SMT-LIB query -/

/-- A goal sort, as an SMT-LIB sort. -/
def sortOf : GS → String
  | .prop => "Bool"
  | .num .int => "Int"
  | .num .real => "Real"
  | .usort j => s!"U{j}"
  | .bv w => s!"(_ BitVec {w})"

def bvName : BvOp → String
  | .and => "bvand" | .or => "bvor" | .xor => "bvxor" | .add => "bvadd" | .sub => "bvsub"
  | .mul => "bvmul" | .urem => "bvurem" | .shl => "bvshl" | .lshr => "bvlshr" | .udiv => "bvudiv"

mutual
/-- A goal term in SMT-LIB, under `d` binders: binder `k` (outermost `0`)
binds `b{k}`. -/
def smtT (d : Nat) : {s : GS} → Tm s → String
  | _, .bvar _ i => s!"b{d - 1 - i}"
  | _, .all s f => s!"(forall ((b{d} {sortOf s})) {smtT (d + 1) f})"
  | _, .atom .prop i => s!"p{i}"
  | _, .atom (.num .int) i => s!"x{i}"
  | _, .atom (.num .real) i => s!"r{i}"
  | _, .atom (.usort _) i => s!"u{i}"
  | _, .tt => "true"
  | _, .ff => "false"
  | _, .not f => s!"(not {smtT d f})"
  | _, .and f g => s!"(and {smtT d f} {smtT d g})"
  | _, .or f g => s!"(or {smtT d f} {smtT d g})"
  | _, .imp f g => s!"(=> {smtT d f} {smtT d g})"
  | _, .iff f g => s!"(= {smtT d f} {smtT d g})"
  | _, .eq _ a b => s!"(= {smtT d a} {smtT d b})"
  | _, .ueq _ a b => s!"(= {smtT d a} {smtT d b})"
  | _, .lt _ a b => s!"(< {smtT d a} {smtT d b})"
  | _, .le _ a b => s!"(<= {smtT d a} {smtT d b})"
  | _, .num .int k => if k < 0 then s!"(- {-k})" else toString k
  | _, .num .real k => if k < 0 then s!"(- {-k}.0)" else s!"{k}.0"
  | _, .add _ a b => s!"(+ {smtT d a} {smtT d b})"
  | _, .sub _ a b => s!"(- {smtT d a} {smtT d b})"
  | _, .mul _ a b => s!"(* {smtT d a} {smtT d b})"
  | _, .neg _ a => s!"(- {smtT d a})"
  | _, .toReal a => s!"(to_real {smtT d a})"
  | _, .app f _ args => s!"(f{f}{smtArgs d args})"
  | _, .atom (.bv _) i => s!"v{i}"
  | _, .bvlit w k => s!"(_ bv{k} {w})"
  | _, .bveq _ a b => s!"(= {smtT d a} {smtT d b})"
  | _, .bvult _ a b => s!"(bvult {smtT d a} {smtT d b})"
  | _, .bvule _ a b => s!"(bvule {smtT d a} {smtT d b})"
  | _, .bvnot _ a => s!"(bvnot {smtT d a})"
  | _, .bvneg _ a => s!"(bvneg {smtT d a})"
  | _, .bvop op _ a b => s!"({bvName op} {smtT d a} {smtT d b})"
  | _, .concat _ _ _ _ a b => s!"(concat {smtT d a} {smtT d b})"
  | _, .extract _ hi lo _ _ a => s!"((_ extract {hi} {lo}) {smtT d a})"
  | _, .zext w v a => s!"((_ zero_extend {v - w}) {smtT d a})"
  | _, .sext w v a => s!"((_ sign_extend {v - w}) {smtT d a})"
  | _, .uaddo _ a b => s!"(bvuaddo {smtT d a} {smtT d b})"
  | _, .nego _ a => s!"(bvnego {smtT d a})"

def smtArgs (d : Nat) : Args → String
  | .nil => ""
  | .cons _ a rest => s!" {smtT d a}{smtArgs d rest}"
end

/-- cvc5's time limit, in seconds (`0`: none). Quantified queries can make it
run forever (instantiation over an infinite term universe); past the limit it
answers `unknown` and the tactic fails. -/
register_option kairos.timeout : Nat := {
  defValue := 30
  descr := "cvc5's time limit for `kairos`, in seconds (0: none)"
}

/-- The cvc5 commit Hermeneia pins: a prefix of `commit` in `cvc5.toml`
(`scripts/check-cvc5-pin.py` checks that they agree). -/
def cvc5Pin : String := "eb3d845132"

/-- The cvc5 binary `kairos` runs. -/
register_option kairos.cvc5 : String := {
  defValue := "cvc5"
  descr := "the cvc5 binary `kairos` runs (default: `cvc5` on PATH)"
}

/-- Warn when the cvc5 `kairos` runs is not the pinned commit. -/
register_option kairos.warnCvc5Pin : Bool := {
  defValue := true
  descr := "warn when the cvc5 `kairos` runs is not the pinned commit (`cvc5.toml`)"
}

/-- The commit `cvc5 --version` names (`[git <hash> …]`), if it runs and names one. -/
def cvc5Commit (cvc5 : String) : IO (Option String) := do
  try
    let out ← IO.Process.output { cmd := cvc5, args := #["--version"] }
    match out.stdout.splitOn "[git " with
    | _ :: rest :: _ =>
      let h := String.ofList (rest.toList.takeWhile fun c => c.isDigit || ('a' ≤ c && c ≤ 'f'))
      return if h.isEmpty then none else some h
    | _ => return none
  catch _ => return none

/-- Two abbreviated commit hashes name the same commit. -/
def sameCommit (a b : String) : Bool :=
  a.length ≥ 7 && b.length ≥ 7 && (a.startsWith b || b.startsWith a)

def cvc5Opts : Array String :=
  #["--dag-thresh=0", "--simplification=none", "--proof-elim-subtypes", "--enum-inst",
    "--proof-granularity=dsl-rewrite", "--no-proof-chain-m-res",
    "--dump-proofs", "--proof-format=cpc"]

/-- Run cvc5; return the proof text, the constant table (Logos number → atom
or function), the function table (function → Logos number), and the
uninterpreted sorts in the order the proof declares them. -/
def solve (nsorts : Nat) (sorts : Array GS) (funArgs : Array (Array ArgKind))
    (funRes : Array ResKind) (hyps : List BForm) (timeout : Nat := 0)
    (cvc5 : String := "cvc5") :
    IO (String × List Nat × List Nat × List Nat) := do
  let sdecls := (List.range nsorts).map fun j => s!"(declare-sort U{j} 0)"
  let decls := (List.range sorts.size).map fun i =>
    let pre := match sorts[i]! with
      | .prop => "p" | .num .int => "x" | .num .real => "r" | .usort _ => "u" | .bv _ => "v"
    s!"(declare-const {pre}{i} {sortOf sorts[i]!})"
  let fdecls := (List.range funArgs.size).map fun j =>
    let dom := funArgs[j]!.toList.map fun k => sortOf k.gs
    s!"(declare-fun f{j} ({" ".intercalate dom}) {sortOf funRes[j]!.gs})"
  let decls := sdecls ++ decls ++ fdecls
  let q := "\n".intercalate ("(set-logic ALL)" :: decls ++ hyps.map (s!"(assert {smtT 0 ·})") ++ ["(check-sat)", ""])
  IO.FS.withTempFile fun h path => do
    h.putStr q; h.flush
    let out ← IO.Process.output { cmd := cvc5, args := (cvc5Opts.push s!"--tlimit={timeout * 1000}").push path.toString }
    let lines := out.stdout.splitOn "\n" |>.filter (· ≠ "")
    match lines with
    | "unsat" :: body =>
      let body := if body.head? == some "(" then body.drop 1 else body
      let body := if body.getLast? == some ")" then body.dropLast else body
      let names := body.filterMap fun l =>
        if l.startsWith "(declare-const " then some ((l.drop 15).takeWhile (· ≠ ' ')).toString
        else none
      let tbl := names.map fun n => (n.drop 1).toString.toNat!
      let ftbl := (List.range funArgs.size).map fun j =>
        (names.findIdx? (· == s!"f{j}")).map (· + 1) |>.getD 0
      let usorts := body.filterMap fun l =>
        if l.startsWith "(declare-sort U" then
          ((l.drop 15).takeWhile (· ≠ ' ')).toString.toNat?
        else none
      return ("\n".intercalate body ++ "\n", tbl, ftbl, usorts)
    | ans :: _ => throw <| IO.userError s!"cvc5 answered {ans}{out.stderr}"
    | [] =>
      if (out.stderr.splitOn "timeout").length > 1 then
        throw <| IO.userError s!"cvc5 timed out (`kairos.timeout`: {timeout} s)"
      throw <| IO.userError s!"cvc5 printed nothing: {out.stderr}"

open Lean Elab Tactic in
/-- Close the goal by a cvc5 proof, checked by Kairos inside Lean.
`kairos [h₁, …]` adds the terms `h₁, …` as hypotheses first. -/
syntax (name := kairosTac) "kairos" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
@[tactic kairosTac] def evalKairos : Tactic := fun stx => do
  -- `[h₁, …]`, if given: the optional node holds `[`, the terms and `]`
  let hints : Array Lean.Term :=
    if stx[1].getNumArgs == 0 then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  let opts ← getOptions
  let cvc5 := kairos.cvc5.get opts
  if kairos.warnCvc5Pin.get opts then
    let found ← cvc5Commit cvc5
    unless found.any (sameCommit cvc5Pin) do
      logWarning m!"kairos: {cvc5} is {found.getD "of no known commit"}, not the pinned cvc5 \
        {cvc5Pin} (cvc5.toml); point `set_option kairos.cvc5` at a build of it, or \
        `set_option kairos.warnCvc5Pin false`"
  reflectWith (hints := hints) fun g => do
    let k := g.atoms.utys.size
    let (txt, tbl, ftbl, usorts) ←
      solve k g.atoms.sorts g.atoms.funArgs g.atoms.funRes g.hyps
        (kairos.timeout.get opts) cvc5
    -- Logos numbers the proof's sorts `1, 2, …` in the order it declares them:
    -- renumber the goal's to match (the rest after them; `0` is unused)
    let rest := (List.range k).filter (!usorts.contains ·)
    let order := usorts ++ rest
    let g := if k == 0 then g else
      g.renameSorts (fun j => (order.idxOf j) + 1) (k + 1)
    let c := mkApp4 (mkConst ``checkK) (toExpr tbl) (toExpr ftbl) (mkStrLit txt) g.hypsE
    let ok ← try nativeDecide c catch e =>
      throwError "kairos: the proof was not accepted\n{e.toMessageData}"
    return (mkApp5 (mkConst ``refuteK [g.lvl]) (toExpr tbl) (toExpr ftbl) (mkStrLit txt) g.hypsE ok, g)

end Hermeneia.Kairos.Prover

#print axioms Hermeneia.Kairos.Prover.refuteK
