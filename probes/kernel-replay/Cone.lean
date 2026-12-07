import HermeneiaKairos.Prover
open Lean
-- Which rules' side conditions reach a function defined by well-founded recursion,
-- and which other functions lie between (the ones a kernel-reducible copy would need).
#eval show CoreM Unit from do
  let env ← getEnv
  let isWF (c : Name) := env.contains (c ++ `_unary) || env.contains (c ++ `_mutual) || env.contains (c ++ `_binary)
  let rec root (n : Name) : Option Name :=
    if n.getPrefix == `Eo then some n else if n.isAnonymous then none else root n.getPrefix
  let fns := env.constants.toList.filterMap fun (c, ci) => match ci with
    | .defnInfo d => if c.getPrefix == `Eo then some (c, (d.value.getUsedConstants.filterMap root).filter (· != c)) else none
    | _ => none
  let isRule (c : Name) := c.getString!.startsWith "__eo_prog_"
  -- reach c = WF functions reachable from c (fixpoint)
  let mut reach : Std.HashMap Name (Std.HashSet Name) := {}
  let mut changed := true
  while changed do
    changed := false
    for (c, ds) in fns do
      let old := reach.getD c {}
      let mut s := old
      for d in ds do
        if isWF d then s := s.insert d
        for w in reach.getD d {} do s := s.insert w
      if s.size != old.size then
        reach := reach.insert c s; changed := true
  let rules := fns.filter (isRule ·.1)
  let blocked := rules.filter (fun (r, _) => !(reach.getD r {}).isEmpty)
  let cone := fns.filter (fun (c, _) => !isRule c && !isWF c && !(reach.getD c {}).isEmpty)
  let wfs := fns.filter (fun (c, _) => isWF c)
  IO.println s!"rules: {rules.length}; reaching a WF function: {blocked.length}"
  IO.println s!"WF functions: {wfs.length}; others between rules and them: {cone.length}"
  for (r, _) in blocked do IO.println s!"  {r.getString!}: {(reach.getD r {}).toList.map (·.getString!)}"
