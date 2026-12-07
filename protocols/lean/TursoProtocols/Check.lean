import TursoProtocols.Proofs.Top
import TursoProtocols.Proofs.Theorems

/-! # The check of the top theorems

`lake build` runs this file, and the build fails unless:
- each `Prop` definition in the namespace `TursoProtocols.Props` has a theorem
  whose type is exactly that definition, and
- each such theorem, and each theorem in `extraTheorems`, depends only on the
  axioms `propext`, `Classical.choice` and `Quot.sound`. This refuses `sorryAx`
  and the axioms of `Trusted/External.lean`. -/

namespace TursoProtocols.Check
open Lean Elab Command

/-- The axioms that a top theorem can use. -/
def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Top theorems that do not prove a `Props` definition. -/
def extraTheorems : List Name :=
  [`TursoProtocols.Proofs.durability_order, `TursoProtocols.Proofs.sync_failed_no_sync,
   `TursoProtocols.Proofs.err_fails, `TursoProtocols.Proofs.append_no_commit,
   `TursoProtocols.Proofs.release_on_done, `TursoProtocols.Proofs.effect_bound]

/-- Fails unless theorem `thm` exists and uses only `allowedAxioms`. -/
def checkAxioms (thm : Name) : CommandElabM Unit := do
  unless (← getEnv).contains thm do
    throwError "Check: theorem {thm} does not exist"
  let axs ← collectAxioms thm
  let bad := axs.filter (fun a => !allowedAxioms.contains a)
  unless bad.isEmpty do
    throwError "Check: {thm} depends on the axioms {bad.toList}"

run_cmd do
  let env ← getEnv
  let props := env.constants.fold (init := #[]) fun acc n ci =>
    match ci with
    | .defnInfo d =>
      if (`TursoProtocols.Props).isPrefixOf n && d.type == .sort .zero then acc.push n else acc
    | _ => acc
  if props.isEmpty then
    throwError "Check: the namespace TursoProtocols.Props has no Prop definitions"
  for p in props do
    let proof := env.constants.fold (init := none) fun acc n ci =>
      match acc, ci with
      | none, .thmInfo t => if t.type == .const p [] then some n else none
      | acc, _ => acc
    match proof with
    | none => throwError "Check: the property {p} has no theorem of type {p}"
    | some thm =>
      checkAxioms thm
      logInfo m!"{p} is proved by {thm}"
  for thm in extraTheorems do
    checkAxioms thm
  logInfo m!"Check: {props.size} properties and {extraTheorems.length} other theorems use only {allowedAxioms}"

end TursoProtocols.Check
