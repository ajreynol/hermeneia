/-! # `t2_profile`: the kernel work T2 would do, step by step (K6)

Appended after `Check.lean` by `run.sh` when `T2=1`. For each step it builds a state
holding only that step's premises and times the kernel alone (`addDecl` of a `decide`
proof) on three obligations: the rule's result, that result's type is `Bool`, and the
step's translation side condition. A fourth, trivial check measures the fixed cost. -/
deriving instance Lean.ToExpr for CStateObj
deriving instance Lean.ToExpr for CState

open Lean Elab Command Meta in
/-- T2's kernel obligations, per step: from a state holding only the step's premises,
(1) the rule's result, (2) its type is `Bool`, (3) the step's translation side condition.
Times only the kernel (`addDecl` of a `decide` proof), summed by rule. -/
elab "t2_profile " f:str : command => do
  let txt ← IO.FS.readFile f.getString
  let (asL, csL) ← match Eo.parseProof txt with
    | .ok r => pure r
    | .error e => throwError e
  let mut S := asL.foldl logos_invoke_input_assume logos_checker_init_state
  let mut cs := csL
  let mut i := 0
  let mut tab : Std.HashMap String (Nat × Nat × Nat × Nat) := {}
  let mut tot := (0, 0, 0)
  let mut base := 0
  let mut pops := 0
  repeat
    match cs with
    | .nil => break
    | .cons c rest =>
      cs := rest
      let step? : Option (CRule × CArgList × CIndexList) := match c with
        | CCmd.step r a p => some (r, a, p)
        | _ => none
      if step?.isNone then
        if c matches CCmd.step_pop .. then pops := pops + 1
        S := __eo_invoke_cmd S c
        continue
      let (r, args, prem) := step?.get!
      -- premises only, renumbered 0, 1, …
      let rec toL : CIndexList → List Int | .nil => [] | .cons n p => n :: toL p
      let ps := (toL prem).map (__eo_state_proven_nth S)
      let sI := ps.foldr (fun P s => CState.cons (CStateObj.proven P) s) CState.nil
      let premI := (List.range ps.length).foldr (fun k p => CIndexList.cons (Int.ofNat k) p) CIndexList.nil
      let F := __eo_cmd_step_proven sI r args premI
      unless decide (F = __eo_cmd_step_proven S r args prem) do throwError "step {i}: renumbering changed the result"
      let sh {α} [ToExpr α] (x : α) := ShareCommon.shareCommon' (toExpr x)
      let props : List Expr := [
        mkApp3 (mkConst ``Eq [1]) (mkConst ``Eo.Term)
          (mkApp4 (mkConst `KD.stepD) (sh sI) (sh r) (sh args) (sh premI)) (sh F),
        mkApp3 (mkConst ``Eq [1]) (mkConst ``Eo.Term) (mkApp (mkConst ``Eo.__eo_typeof) (sh F)) (mkConst ``Eo.Term.Bool),
        mkApp (mkConst ``cmdTranslationOk) (sh (CCmd.step r args premI)),
        mkApp3 (mkConst ``Eq [1]) (mkConst ``Eo.Term) (mkConst ``Eo.Term.Bool) (mkConst ``Eo.Term.Bool)]
      let mut ts := #[]
      for (p, k) in props.zip [0, 1, 2, 3] do
        let inst ← liftTermElabM <| synthInstance (mkApp (mkConst ``Decidable) p)
        let pf := mkApp3 (mkConst ``of_decide_eq_true) p inst
          (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true))
        let t0 ← IO.monoNanosNow
        liftCoreM <| addDecl (.thmDecl { name := Name.mkSimple s!"t2_{i}_{k}", levelParams := [], type := p, value := pf })
        ts := ts.push ((← IO.monoNanosNow) - t0)
      let key := (toString (repr r)).replace "Eo.CRule." ""
      let (n, a, b, d) := tab.getD key (0, 0, 0, 0)
      tab := tab.insert key (n + 1, a + ts[0]!, b + ts[1]!, d + ts[2]!)
      tot := (tot.1 + ts[0]!, tot.2.1 + ts[1]!, tot.2.2 + ts[2]!)
      base := base + ts[3]!
      S := __eo_invoke_cmd S c
      i := i + 1
  let ms (x : Nat) := s!"{x / 1000000}.{(x / 100000) % 10}"
  let rows := tab.toList.toArray.qsort (fun a b => a.2.2.1 + a.2.2.2.1 > b.2.2.1 + b.2.2.2.1)
  let lines := rows.toList.take 8 |>.map fun (k, n, a, b, d) => s!"  {k}: {n} steps, rule {ms a} ms, type {ms b} ms, translation {ms d} ms"
  logInfo m!"{f.getString}: {i} steps ({pops} scope pops not included): rule {ms tot.1} ms, type {ms tot.2.1} ms, translation {ms tot.2.2} ms, per step {ms ((tot.1 + tot.2.1 + tot.2.2) / max i 1)} ms; trivial check {ms (base / max i 1)} ms each\n{String.intercalate "\n" lines}"
