import HermeneiaKairos.Prover
-- Lists the functions of Logos's generated code defined by well-founded recursion,
-- which the kernel cannot evaluate.
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut n := 0
  for (c, _) in env.constants.toList do
    if c.getPrefix == `Eo || c.getPrefix == `SmtEval || c.getPrefix == `Smtm then
      n := n + 1
      if env.contains (c ++ `_unary) || env.contains (c ++ `_mutual) || env.contains (c ++ `_binary) then
        IO.println s!"WF: {c}"
  IO.println s!"{n} functions"
