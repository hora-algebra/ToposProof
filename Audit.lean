import GR
import Lean

/-! Check all imported GR modules, including private proof helpers.
Use `python3 check.py` to recompile the sources in isolation first. -/
open Lean

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut mods : Nat := 0
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if (`GR).isPrefixOf m then
      mods := mods + 1
      for info in data.constants do
        let name := info.name
        if seen.contains name then
          -- Lean may emit the same equation or congruence lemma lazily in two sibling modules.
          unless info.isTheorem && (name.toString.endsWith ".eq_1" || name.toString.endsWith ".congr_simp") &&
            (env.find? name).any (fun c => c.type == info.type && c.value? == info.value?) do
            throwError "duplicate declaration {name}"
          continue
        seen := seen.insert name
        if info.isUnsafe then throwError "unsafe declaration {name}"
        if let .axiomInfo _ := info then throwError "added axiom {name}"
        let deps ← collectAxioms name
        for ax in deps do
          unless allowed.contains ax do throwError "{name} uses {ax}"
          axioms := axioms.insert ax
        n := n + 1
        if info.isTheorem && !name.isInternal && !isPrivateName name then thms := thms + 1
  if n == 0 then throwError "No GR declarations found"
  logInfo m!"GR AUDIT PASS modules={mods} declarations={n} public_theorem_declarations={thms}"
  for ax in axioms do logInfo m!"permitted axiom {ax}"
