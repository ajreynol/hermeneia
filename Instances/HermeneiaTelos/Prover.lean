import HermeneiaCpc.Reify
import TelosFull.Main

/-!
# `telos`: Telos as a decision procedure for Lean goals

The goal's hypotheses are read into `BForm`s (`HermeneiaCpc/Reify.lean`), built
as Telos nodes, and solved by Telos **inside Lean**. `checkT` — Telos answers
`unsat`, and the term Telos's soundness theorem speaks of decodes to conjuncts of
the hypotheses — is evaluated once by `native_decide`; `refuteT` turns a passing
check into `False` from the hypotheses. No external process is run.
-/

open Eo Smtm SmtEval Telos
open Hermeneia.Cpc.Reflect

namespace Hermeneia.Telos.Prover

/-- A goal sort, as a Telos type. -/
def tyOf : GS → TypeNode
  | .prop => .boolean
  | .num .int => .integer
  | .num .real => .real
  | .usort j => .sort j
  | .bv w => .bitVector w

/-- A bit-vector operator, as a Telos kind. -/
def bvKind : BvOp → Kind
  | .and => .BITVECTOR_AND
  | .or => .BITVECTOR_OR
  | .xor => .BITVECTOR_XOR
  | .add => .BITVECTOR_ADD
  | .sub => .BITVECTOR_SUB
  | .mul => .BITVECTOR_MULT
  | .urem => .BITVECTOR_UREM
  | .shl => .BITVECTOR_SHL
  | .lshr => .BITVECTOR_LSHR
  | .udiv => .BITVECTOR_UDIV

/-- The Telos type of a function with these arguments and range `r`. -/
def fnType : Args → TypeNode → TypeNode
  | .nil, r => r
  | .cons s _ rest, r => .function (tyOf s) (fnType rest r)

mutual
/-- A goal term as a Telos node, under `d` binders: binder `k` (outermost
`0`) is the bound variable `b{k}`. -/
def nodeT (d : Nat) : {s : GS} → Tm s → Node
  | _, .bvar s i => .boundVar s!"b{d - 1 - i}" (tyOf s)
  | _, .all s f =>
    Node.mkNode .FORALL #[Node.mkNode .BOUND_VAR_LIST #[.boundVar s!"b{d}" (tyOf s)], nodeT (d + 1) f]
  | _, .atom .prop i => Node.mkVar s!"p{i}" .boolean
  | _, .atom (.num .int) i => Node.mkVar s!"x{i}" .integer
  | _, .atom (.num .real) i => Node.mkVar s!"r{i}" .real
  | _, .atom (.usort j) i => Node.mkVar s!"u{i}" (.sort j)
  | _, .tt => Node.mkTrue
  | _, .ff => Node.mkFalse
  | _, .not f => Node.mkNode .NOT #[nodeT d f]
  | _, .and f g => Node.mkNode .AND #[nodeT d f, nodeT d g]
  | _, .or f g => Node.mkNode .OR #[nodeT d f, nodeT d g]
  | _, .imp f g => Node.mkNode .IMPLIES #[nodeT d f, nodeT d g]
  | _, .iff f g => Node.mkNode .EQUAL #[nodeT d f, nodeT d g]
  | _, .eq _ a b => Node.mkNode .EQUAL #[nodeT d a, nodeT d b]
  | _, .ueq _ a b => Node.mkNode .EQUAL #[nodeT d a, nodeT d b]
  | _, .lt _ a b => Node.mkNode .LT #[nodeT d a, nodeT d b]
  | _, .le _ a b => Node.mkNode .LEQ #[nodeT d a, nodeT d b]
  | _, .num .int k => .const (.integer k)
  | _, .num .real k => .const (.rational k)
  | _, .add _ a b => Node.mkNode .ADD #[nodeT d a, nodeT d b]
  | _, .sub _ a b => Node.mkNode .SUB #[nodeT d a, nodeT d b]
  | _, .mul _ a b => Node.mkNode .MULT #[nodeT d a, nodeT d b]
  | _, .neg _ a => Node.mkNode .NEG #[nodeT d a]
  | _, .toReal a => Node.mkNode .TO_REAL #[nodeT d a]
  | _, .app f s args =>
    Node.applyUF (Node.mkVar s!"f{f}" (fnType args (tyOf s))) (nodeArgs d args).toArray
  | _, .atom (.bv w) i => Node.mkVar s!"v{i}" (.bitVector w)
  | _, .bvlit w k => .const (.bitVector w k)
  | _, .bveq _ a b => Node.mkNode .EQUAL #[nodeT d a, nodeT d b]
  | _, .bvult _ a b => Node.mkNode .BITVECTOR_ULT #[nodeT d a, nodeT d b]
  | _, .bvule _ a b => Node.mkNode .BITVECTOR_ULE #[nodeT d a, nodeT d b]
  | _, .bvnot _ a => Node.mkNode .BITVECTOR_NOT #[nodeT d a]
  | _, .bvneg _ a => Node.mkNode .BITVECTOR_NEG #[nodeT d a]
  | _, .bvop op _ a b => Node.mkNode (bvKind op) #[nodeT d a, nodeT d b]
  | _, .concat _ _ _ _ a b => Node.mkNode .BITVECTOR_CONCAT #[nodeT d a, nodeT d b]
  | _, .extract _ hi lo _ _ a => Node.mkIndexedNode .BITVECTOR_EXTRACT #[hi, lo] #[nodeT d a]
  | _, .zext w v a => Node.mkIndexedNode .BITVECTOR_ZERO_EXTEND #[(v - w : Nat)] #[nodeT d a]
  | _, .sext w v a => Node.mkIndexedNode .BITVECTOR_SIGN_EXTEND #[(v - w : Nat)] #[nodeT d a]
  | _, .uaddo _ a b => Node.mkNode .BITVECTOR_UADDO #[nodeT d a, nodeT d b]
  | _, .nego _ a => Node.mkNode .BITVECTOR_NEGO #[nodeT d a]

def nodeArgs (d : Nat) : Args → List Node
  | .nil => []
  | .cons _ a rest => nodeT d a :: nodeArgs d rest
end

def script (hyps : List BForm) : Frontend.Script :=
  { decls := [], names := {}, queries := [],
    assertions := hyps.map fun f => ⟨"", .ok (nodeT 0 f)⟩ }

/-- Base-128 digits, most significant first. -/
def digits128 (m : Nat) : List Nat :=
  if h : m = 0 then [] else digits128 (m / 128) ++ [m % 128]
termination_by m
decreasing_by omega

/-- The atom of a Telos constant: `@u.N` with `N = constId name`, inverted, and
the digits after the `x`/`p` read. Not trusted. -/
def lkT (s : native_String) : Nat :=
  let n := (s.drop 3).foldl (fun acc c => acc * 10 + (c - 48)) 0
  let chars := (digits128 (n / 2)).map (· - 1)
  (chars.drop 1).foldl (fun acc c => acc * 10 + (c - 48)) 0

/-- The name Telos gives function `f`: `@u.N`, `N = constId "f{f}"`. -/
def nmT (f : Nat) : native_String := native_string_lit s!"@u.{constId s!"f{f}"}"

/-- Telos's options: enumerative instantiation, as a last resort for
quantifiers E-matching cannot instantiate, and a resource limit `rl` (SAT
iterations and theory rounds; `0`: none), past which Telos answers `unknown`.
Telos's soundness holds for any options. The limit is deterministic, so the
tactic's run and the kernel's evaluation of `checkT` agree. -/
def optsT (rl : Nat) : Preprocess.UserOptions := { enumInst := true, rlimit := rl }

/-- Telos's resource limit for `telos`, for every query (`0`: none). -/
register_option telos.rlimit : Nat := {
  defValue := 0
  descr := "Telos's resource limit for `telos`, in SAT iterations and theory rounds (0: none)"
}

/-- Telos's resource limit for a query with a quantifier, unless `telos.rlimit`
is set. Quantified queries can make Telos instantiate forever (over an infinite
term universe), each round dearer than the last; inside `native_decide`
nothing else could stop it. A query without quantifiers always ends. -/
register_option telos.rlimitQuant : Nat := {
  defValue := 200
  descr := "Telos's resource limit for `telos` on queries with quantifiers, unless telos.rlimit is set (0: none)"
}

/-- Why Telos did not answer `unsat`: run again outside the check, on failure
only, to say so. -/
def whyNotT (rl : Nat) (hyps : List BForm) : String :=
  match Frontend.solveScript (script hyps) (optsT rl) (events := false) (models := false) with
  | .ok (_, r) =>
    if r.why.any Solver.Unknown.isResourceOut then
      s!"Telos ran out of resources (limit {rl}: options `telos.rlimit`, or `telos.rlimitQuant` for a query with quantifiers)"
    else match r.answer with
      | .sat => "Telos found the hypotheses satisfiable (in its reading of them)"
      | .unsat => "Telos answered unsat, but its refutation does not match the hypotheses"
      | _ => "Telos answered unknown"
  | .error e => s!"Telos could not read the query: {e}"

def checkT (rl : Nat) (hyps : List BForm) : Bool :=
  decide (Frontend.solve (script hyps) (optsT rl) = .ok .unsat) &&
  match Frontend.inputAssertions (script hyps) with
  | .ok as => checkCore lkT lkT nmT (__eo_to_smt (Preprocess.inputNode as).toEo) hyps
  | .error _ => false

theorem refuteT (rl : Nat) (hyps : List BForm) (hc : checkT rl hyps = true) :
    ∀ V : Val, AllHold V hyps → False := by
  intro V hh
  unfold checkT at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨hs, hc⟩ := hc
  obtain ⟨as, has, hsat⟩ := solve_unsat_correct hs
  rw [has] at hc
  exact refute hsat lkT lkT nmT hyps hc V hh

open Lean Elab Tactic in
/-- Close the goal by Telos, run inside Lean. `telos [h₁, …]` adds the
terms `h₁, …` as hypotheses first. -/
syntax (name := telosTac) "telos" (" [" term,* "]")? : tactic

open Lean Elab Tactic in
@[tactic telosTac] def evalTelos : Tactic := fun stx => do
  -- `[h₁, …]`, if given: the optional node holds `[`, the terms and `]`
  let hints : Array Lean.Term :=
    if stx[1].getNumArgs == 0 then #[] else stx[1][1].getSepArgs.map (⟨·⟩)
  reflectWith (hints := hints) fun g => do
    let o ← getOptions
    let rl := if telos.rlimit.get o != 0 then telos.rlimit.get o
      else if g.hyps.any (·.hasAll) then telos.rlimitQuant.get o else 0
    let c := mkApp2 (mkConst ``checkT) (mkNatLit rl) g.hypsE
    let ok ← try nativeDecide c catch _ =>
      throwError "telos: {whyNotT rl g.hyps}"
    return (mkApp3 (mkConst ``refuteT [g.lvl]) (mkNatLit rl) g.hypsE ok, g)

end Hermeneia.Telos.Prover

#print axioms Hermeneia.Telos.Prover.refuteT
