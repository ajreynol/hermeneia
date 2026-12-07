/-! # `kernel_refute`: checking a CPC proof with Lean's kernel only

Appended to `Reducible.lean` by `run.sh` (both are one file there, so the
copies are elaborated once for all proofs). `kernel_refute n "f.cpc"` parses
`f.cpc` with Logos's parser, turns the result into a maximally shared `Expr`
(`ToExpr`, then `ShareCommon`), adds it as `n.as` and `n.cs` without printing
or re-parsing it, and proves

    n.unsat : eo_satisfiability (argListAssumes (logos_assumption_arglist n.as)) false

through Logos's `correct___eo_is_refutation`, deciding its three checks with
`decide +kernel`. It logs the time of each stage. -/
deriving instance Lean.ToExpr for UserOp
deriving instance Lean.ToExpr for UserOp1
deriving instance Lean.ToExpr for UserOp2
deriving instance Lean.ToExpr for UserOp3
instance : Lean.ToExpr Rat where
  toExpr q := Lean.mkApp2 (Lean.mkConst ``Rat.divInt) (Lean.toExpr q.num) (Lean.toExpr (Int.ofNat q.den))
  toTypeExpr := Lean.mkConst ``Rat
deriving instance Lean.ToExpr for Eo.Term, DatatypeDecl, Datatype
deriving instance Lean.ToExpr for CIndexList
deriving instance Lean.ToExpr for CArgList
deriving instance Lean.ToExpr for CRule
deriving instance Lean.ToExpr for CCmd
deriving instance Lean.ToExpr for CCmdList

open Lean Elab Command Meta in
/-- `kernel_refute n "f.cpc"`: parse `f.cpc` with Logos's parser, add its assumptions
and commands as `n.as`/`n.cs` (maximally shared Exprs), and prove `n.unsat` by the kernel. -/
elab "kernel_refute " n:ident f:str : command => do
  let t0 ← IO.monoMsNow
  let txt ← IO.FS.readFile f.getString
  let (asL, csL) ← match Eo.parseProof txt with
    | .ok r => pure r
    | .error e => throwError e
  let asE := ShareCommon.shareCommon' (toExpr asL)
  let csE := ShareCommon.shareCommon' (toExpr csL)
  let asN := n.getId ++ `as; let csN := n.getId ++ `cs
  liftCoreM do
    addDecl (.defnDecl (mkDefinitionValEx asN [] (toTypeExpr (List Eo.Term)) asE .abbrev .safe []))
    addDecl (.defnDecl (mkDefinitionValEx csN [] (toTypeExpr CCmdList) csE .abbrev .safe []))
    enableRealizationsForConst asN; enableRealizationsForConst csN
  let t1 ← IO.monoMsNow
  let asI := mkIdent asN; let csI := mkIdent csN
  let ref := mkIdent (n.getId ++ `ref); let tr := mkIdent (n.getId ++ `tr)
  let ok := mkIdent (n.getId ++ `ok); let un := mkIdent (n.getId ++ `unsat)
  elabCommand (← `(theorem $ref : logos_check_refutation $asI $csI = true := by
      rw [KD.check_eqD]; simp only [$asI:ident, List.foldl, logos_invoke_input_assume, is_closed_eq]
      decide +kernel))
  let t2 ← IO.monoMsNow
  elabCommand (← `(theorem $tr : logos_check_translatableAssumptionList $asI = true := by decide +kernel))
  elabCommand (← `(theorem $ok : logos_check_cmdListTranslationOk $csI = true := by decide +kernel))
  elabCommand (← `(theorem $un : eo_satisfiability (argListAssumes (logos_assumption_arglist $asI)) false :=
    correct___eo_is_refutation _ _ (translatableAssumptionList_of_check _ $tr)
      (cmdListTranslationOk_of_check _ $ok) (eo_is_refutation_of_check _ _ $ref)))
  let t3 ← IO.monoMsNow
  logInfo m!"{n.getId}: build+add {t1-t0} ms, refutation {t2-t1} ms, side conditions {t3-t2} ms, total {t3-t0} ms"

set_option Elab.async false
set_option linter.unusedVariables false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
