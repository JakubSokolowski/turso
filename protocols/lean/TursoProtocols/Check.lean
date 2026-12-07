import TursoProtocols.Proofs.Top

/-! # The check of the top theorems

`lake build` runs this file, and the build fails unless:
- each constant in the namespace `TursoProtocols.Props` is a definition of
  type `Prop` (a closed property), apart from names that Lean generates;
- each property has a theorem whose type is exactly that property, and
- that theorem depends only on the axioms `propext`, `Classical.choice` and
  `Quot.sound`. This refuses `sorryAx` and the axioms of `Trusted/External.lean`. -/

namespace TursoProtocols.Check
open Lean Elab Command

/-- The axioms that a top theorem can use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

run_cmd do
  let env ← getEnv
  let consts := env.constants.fold (init := #[]) fun acc n ci =>
    if (`TursoProtocols.Props).isPrefixOf n then acc.push (n, ci) else acc
  let mut props := #[]
  for (n, ci) in consts do
    match ci with
    | .defnInfo d =>
      if d.type == .sort .zero then props := props.push n
      else throwError "Check: {n} in TursoProtocols.Props is not a closed `def : Prop`"
    | _ =>
      -- Lean generates internal names and equation theorems for definitions.
      unless n.isInternalDetail || (← liftCoreM (Meta.isEqnThm n)) do
        throwError "Check: {n} in TursoProtocols.Props is not a closed `def : Prop`"
  if props.isEmpty then
    throwError "Check: the namespace TursoProtocols.Props has no Prop definitions"
  for p in props do
    let proof := env.constants.fold (init := none) fun acc n ci =>
      match acc, ci with
      | none, .thmInfo t => if t.type == .const p [] then some n else none
      | acc, _ => acc
    let some thm := proof
      | throwError "Check: the property {p} has no theorem of type {p}"
    let bad := (← collectAxioms thm).filter (fun a => !allowedAxioms.contains a)
    unless bad.isEmpty do
      throwError "Check: {thm} depends on the axioms {bad.toList}"
    logInfo m!"{p} is proved by {thm}"
  logInfo m!"Check: {props.size} properties, each proved with only {allowedAxioms}"

end TursoProtocols.Check
