import HermeneiaKairos.Prover
open Eo
-- Writes Bench/kr/K_<name>.lean for each CPC proof named in `K2_FILES`: the parsed
-- proof as Lean terms, Logos's three checks decided by the kernel, and the refutation.
#eval show IO Unit from do
  let pre ← IO.FS.readFile "Bench/kr/Closed.lean"
  for f in ((← IO.getEnv "K2_FILES").getD "").splitOn " " do
    if f.isEmpty then continue
    let name := ((f.splitOn "/").getLast!.replace ".cpc" "").replace "-" "_"
    let txt ← IO.FS.readFile f
    match Eo.parseProof txt with
    | .error e => IO.println s!"{f}: {e}"
    | .ok (as, cs) =>
      let body := s!"{pre}
set_option trace.profiler true
set_option trace.profiler.threshold 1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem warm : (1:Nat) + 1 = 2 := by decide

def as1 : List Term := {repr as}
def cs1 : CCmdList := {repr cs}

theorem k_ref : logos_check_refutation as1 cs1 = true := by
  simp only [logos_check_refutation, as1, List.foldl, logos_invoke_input_assume, is_closed_eq]
  decide +kernel
theorem k_tr : logos_check_translatableAssumptionList as1 = true := by decide +kernel
theorem k_ok : logos_check_cmdListTranslationOk cs1 = true := by decide +kernel
theorem k_unsat : eo_satisfiability (argListAssumes (logos_assumption_arglist as1)) false :=
  correct___eo_is_refutation _ _ (translatableAssumptionList_of_check _ k_tr)
    (cmdListTranslationOk_of_check _ k_ok) (eo_is_refutation_of_check _ _ k_ref)
#print axioms k_unsat
"
      IO.FS.writeFile s!"Bench/kr/K_{name}.lean" body
      IO.println s!"wrote Bench/kr/K_{name}.lean ({as.length} assumptions, {body.length} chars)"
