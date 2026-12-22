import LatticeDisk

/-!
Fails if any theorem of the project depends on an axiom other than `propext`, `Classical.choice`
and `Quot.sound`. After `lake build`, run `lake env lean AxiomCheck.lean`.
-/

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut n := 0
  for (c, i) in env.constants.toList do
    let some m := env.getModuleIdxFor? c | continue
    unless (`LatticeDisk).isPrefixOf env.header.moduleNames[m.toNat]! do continue
    unless i matches .thmInfo _ do continue
    n := n + 1
    for a in ← liftCoreM (collectAxioms c) do
      unless a == ``propext || a == ``Classical.choice || a == ``Quot.sound do
        logError m!"{c} depends on {a}"
  logInfo m!"checked {n} theorems"
