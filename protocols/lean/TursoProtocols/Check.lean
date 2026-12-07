import TursoProtocols.Proofs.Top
import TursoProtocols.Proofs.Theorems

/-! # The axioms of the top theorems

`lake build` prints the axioms of each top theorem. Each list must be
`[propext, Classical.choice, Quot.sound]`, with no axiom of
`Trusted/External.lean`. -/

#print axioms TursoProtocols.Proofs.durable_reach_holds
#print axioms TursoProtocols.Proofs.fsync_ok_durable_holds
#print axioms TursoProtocols.Proofs.restart_safe_holds
#print axioms TursoProtocols.Proofs.reader_safe_holds
#print axioms TursoProtocols.Proofs.reader0_safe_holds
#print axioms TursoProtocols.Proofs.reader_pinned_holds
#print axioms TursoProtocols.Proofs.view_stable_holds
#print axioms TursoProtocols.Proofs.view0_stable_holds
#print axioms TursoProtocols.Proofs.durability_order
#print axioms TursoProtocols.Proofs.sync_failed_no_sync
#print axioms TursoProtocols.Proofs.err_fails
#print axioms TursoProtocols.Proofs.append_no_commit
#print axioms TursoProtocols.Proofs.release_on_done
#print axioms TursoProtocols.Proofs.effect_bound
