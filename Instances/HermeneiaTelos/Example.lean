import HermeneiaCpc.Bridge
import TelosFull.Main

/-!
# The Telos path: a solver's refutation, carried into Lean

[`docs/replay.md`](../../docs/replay.md) §4, step R2. The same query as
[`HermeneiaCpc/Example.lean`](../HermeneiaCpc/Example.lean) — a Boolean
constant and its negation — but with no proof and no external solver: the
assertions are Telos `Node`s, built here rather than parsed, Telos's solver
runs on them, and `Telos.solve_unsat_correct` turns its `unsat` into Logos's
`eo_satisfiability ... false`. The bridge then carries that into Lean
exactly as it does for a checked CPC proof. **Nothing in the bridge changed
for the second producer.**

Telos trusts its own translation `Node.toEo` (its `TRUSTED.md`). Here it is
not trusted: `toSmt` below states what the conjunction of the assertions
*is* as an SMT term, and the kernel checks it, so the Lean proposition at the
end is tied to the nodes by a checked equation rather than by Telos's
specification.
-/

open Eo Smtm SmtEval
open Hermeneia.Cpc
open Telos

namespace Hermeneia.Telos.Example

/-! ## The query, as nodes -/

/-- A Boolean constant, as Telos's front end would declare it. -/
def p : Node := Node.mkVar "p" .boolean

/-- Its negation. -/
def np : Node := Node.mkNode .NOT #[p]

/-- A script holding the two assertions, built directly: no SMT-LIB text, so
no parser on the path. -/
def sc : Frontend.Script :=
  { decls := [], names := {}, queries := [],
    assertions := [⟨"p", .ok p⟩, ⟨"(not p)", .ok np⟩] }

/-! ## The solver's answer, and Telos's theorem -/

/-- Telos answers `unsat`. Like the checker run of the CPC path, this is a fact
about a computation that the kernel cannot reduce (a whole solver, with a SAT
core), and the one `native_decide` here. -/
theorem solved : Frontend.solve sc = .ok .unsat := by native_decide

/-- Telos's conclusion, in Logos's semantics. -/
theorem unsat : sc.satisfiability false := solve_unsat_correct solved

/-! ## The translation, checked rather than trusted

Telos's `TRUSTED.md` lists `Node.toEo` as specification. Here its output for
these nodes is *proved* by unfolding its definition, in the kernel, and
`__eo_to_smt` of that by `rfl`: so what the final theorem is about is fixed by
checked equations, not by Telos's say-so. -/

/-- The assertions the front end reads are the two nodes. This step goes
through `castMixedArith` (`Node.rebuild`) and a computed type field, which the
kernel does not reduce, so it is a second `native_decide` — the same kind of
trust as `solved`, not a new one. -/
theorem assertions : Frontend.inputAssertions sc = .ok [p, np] := by native_decide

/-- `p`'s Logos term: the constant numbered by its name (`constId "p" = 226`). -/
def eoP : Term := Term.UConst 226 Term.Bool

def andT (a b : Term) : Term := Term.Apply (Term.Apply (Term.UOp UserOp.and) a) b

theorem p_toEo : p.toEo = eoP := by
  simp [p, Node.mkVar, Node.toEo, constId, TypeNode.toEo, eoP]

theorem np_toEo : np.toEo = Term.Apply (Term.UOp UserOp.not) eoP := by
  simp [np, Node.mkNode, Node.toEo, p_toEo, Kind.eoShape, AppShape.toEo, Arity.accepts]

/-- The conjunction Telos solves: the two assertions and the two `true`s
`inputNode` appends, right-associated with `true` as nil. -/
theorem input_toEo : (Preprocess.inputNode [p, np]).toEo
    = andT eoP (andT (Term.Apply (Term.UOp UserOp.not) eoP)
        (andT (Term.Boolean true) (andT (Term.Boolean true) (Term.Boolean true)))) := by
  simp [Preprocess.inputNode, Node.mkNode, Node.mkTrue, Node.toEo, p_toEo, np_toEo,
    Kind.eoShape, AppShape.toEo, Nil.eval, eoRightAssocNil, eoApp2, andT, Const.toEo]

/-- The SMT term it denotes. -/
theorem toSmt :
    __eo_to_smt (Preprocess.inputNode [p, np]).toEo
      = SmtTerm.and (SmtTerm.UConst (native_string_lit "@u.226") SmtType.Bool)
          (SmtTerm.and (SmtTerm.not (SmtTerm.UConst (native_string_lit "@u.226") SmtType.Bool))
            (SmtTerm.and (SmtTerm.Boolean true)
              (SmtTerm.and (SmtTerm.Boolean true) (SmtTerm.Boolean true)))) := by
  rw [input_toEo]; rfl

/-! ## The native theorem -/

/-- The key `p` translates to. -/
def kp : SmtModelKey := model_key (native_string_lit "@u.226") SmtType.Bool

noncomputable def M (b : Bool) : SmtModel :=
  overrideMany default_typed_model [(kp, boolSort.encode b)]

theorem M_wf (b : Bool) : model_wf (M b) := by
  refine model_wf_overrideMany _ default_typed_model_total_typed _ ?_
  intro kv hkv _
  simp at hkv
  subst hkv
  exact ⟨boolSort.typed b, boolSort.canonical _ b⟩

theorem M_lookup (b : Bool) :
    (M b).values (model_key (native_string_lit "@u.226") SmtType.Bool) = SmtValue.Boolean b := by
  simp [M, overrideMany, override, kp, boolSort]

/-- What the conjunction Telos refuted evaluates to under the assignment `b`:
layer 3's laws applied to the checked translation, for every `b`. -/
theorem eval_input (b : Bool) :
    __smtx_model_eval (M b) (__eo_to_smt (Preprocess.inputNode [p, np]).toEo)
      = SmtValue.Boolean (b && !b) := by
  rw [toSmt, Hermeneia.Cpc.eval_and, Hermeneia.Cpc.eval_and, Hermeneia.Cpc.eval_and,
    Hermeneia.Cpc.eval_and, Hermeneia.Cpc.eval_not, Hermeneia.Cpc.eval_uconst, M_lookup,
    Hermeneia.Cpc.eval_bool]
  cases b <;> rfl

/-- **The refutation Telos found, as a proposition in Lean's own terms.** No
hypothesis remains: the only non-standard axioms are the `native_decide`s that
ran the solver and its front end's assertion check. -/
theorem refutation : ∀ b : Bool, ¬ (b = true ∧ (!b) = true) := by
  rintro b ⟨h1, h2⟩
  obtain ⟨as, has, hsat⟩ := unsat
  rw [assertions] at has
  cases has
  apply no_true_model_term hsat (M b) (M_wf b)
  rw [eval_input, h1]
  simp_all

end Hermeneia.Telos.Example

#print axioms Hermeneia.Telos.Example.toSmt
#print axioms Hermeneia.Telos.Example.assertions
#print axioms Hermeneia.Telos.Example.unsat
#print axioms Hermeneia.Telos.Example.refutation
