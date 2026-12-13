import Lean

/-! verify_lean.py imports the selected track before this audit.
Lean emits a runtime constructor tag reader for ordinary inductive types.
Recognize its implementation link and body and still audit its axioms. -/
open Lean

private def isTagReader (env : Environment) (info : ConstantInfo) : Bool := Id.run do
  let .str parent "_impl" := info.name | return false
  unless (isCtorIdxCore? env parent).isSome do return false
  unless Compiler.getImplementedBy? env parent == some info.name do return false
  let some safe := env.find? parent | return false
  if safe.isUnsafe || safe.type != info.type then return false
  let some value := info.value? | return false
  let body := value.getLambdaBody
  return body.isAppOfArity ``getObjTagNat 2 && body.appArg! == mkBVar 0

run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let roots := #[`GR, `metatheory, `representation, `gravity, `comparison]
  let mut mods : Nat := 0
  let mut n : Nat := 0
  let mut thms : Nat := 0
  let mut tags : Nat := 0
  let mut seen : NameSet := {}
  let mut axioms : NameSet := {}
  for m in env.header.moduleNames, data in env.header.moduleData do
    if roots.any (·.isPrefixOf m) then
      mods := mods + 1
      for info in data.constants do
        let name := info.name
        if seen.contains name then
          unless info.isTheorem && (name.toString.endsWith ".eq_1" || name.toString.endsWith ".congr_simp") &&
            (env.find? name).any (fun c => c.type == info.type && c.value? == info.value?) do
            throwError "duplicate declaration {name}"
          continue
        seen := seen.insert name
        if info.isUnsafe then
          unless isTagReader env info do throwError "unsafe declaration {name}"
          logInfo m!"compiler tag reader {name}"
          tags := tags + 1
        if let .axiomInfo _ := info then throwError "added axiom {name}"
        for ax in ← collectAxioms name do
          unless allowed.contains ax do throwError "{name} uses {ax}"
          axioms := axioms.insert ax
        n := n + 1
        if info.isTheorem && !name.isInternal && !isPrivateName name then thms := thms + 1
  if n == 0 then throwError "No project declarations found"
  logInfo m!"TOPOSPROOF AUDIT PASS modules={mods} declarations={n} public_theorems={thms} runtime_tags={tags}"
  for ax in axioms do logInfo m!"permitted axiom {ax}"
