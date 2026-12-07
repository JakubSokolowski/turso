import TursoProtocols.Trusted.Props
import TursoProtocols.Proofs.System.EndToEnd.View

/-! # The proofs of the properties in `Trusted/Props.lean`

Each theorem here proves one `Props` definition with the theorem of the same
name in `Proofs/System/`. -/

namespace TursoProtocols.Proofs
open TursoProtocols.System TursoProtocols.System.Durability TursoProtocols.System.EndToEnd

theorem durable_reach_holds : Props.DurableReach :=
  fun _ _ _ _ _ _ hgd h hb => durable_reach hgd h hb

theorem fsync_ok_durable_holds : Props.FsyncOkDurable :=
  fun _ _ _ _ _ _ _ _ hr hx hok => fsync_ok_durable hr hx hok

theorem restart_safe_holds : Props.RestartSafe :=
  fun _ _ _ _ _ _ _ hgd h hx => restart_safe hgd h hx

theorem reader_safe_holds : Props.ReaderSafe :=
  fun _ _ _ _ _ _ _ _ _ _ hgd h hst hk => reader_safe hgd h hst hk

theorem reader0_safe_holds : Props.Reader0Safe :=
  fun _ _ _ _ _ _ _ _ _ hgd h hst => reader0_safe hgd h hst

theorem reader_pinned_holds : Props.ReaderPinned :=
  fun _ _ _ _ _ _ _ _ _ _ _ hgd h hx hst hst' => reader_pinned hgd h hx hst hst'

theorem view_stable_holds : Props.ViewStable :=
  fun _ _ _ _ _ _ _ _ _ _ _ hgd h hst hk hseg => view_stable hgd h hst hk hseg

theorem view0_stable_holds : Props.View0Stable :=
  fun _ _ _ _ _ _ _ _ _ _ hgd h hst hseg => view0_stable hgd h hst hseg

end TursoProtocols.Proofs
