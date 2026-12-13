/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalScore
import AdaptiveNativeThinPorts
import AdaptiveNativeThinAxes
import AdaptiveNativeThinExit
import AdaptiveNativeThinCommands

namespace AdaptiveTape.NativeFourier.ThinRun
open NativeSite.AstraMint NativeLiveFrame Filter
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

theorem axes : Spatial.Axes := Axes.rulers_axes Mask.ctx_fits

theorem enter : Fast Case.R Case.N Case.source (fun v => v.beginLoop false) := form_fast axes

theorem leave : Fast Case.R Case.N (fun v => v.endLoop true) Case.target := by
  have h : Fast Case.R Case.N (fun v => v.endLoop true)
      (fun v => (Mask.ctx v,Spatial.together Exit.z Exit.fz v)) :=
    expose_fast.eq (fun v => congrArg (Prod.mk (Mask.ctx v)) (Exit.deposit_records v))
  exact (Spatial.output axes Exit.z Exit.fz h).eq (fun v => (Exit.target_eq v).symm)

theorem locals : Locals := localParts enter leave

/-- On the real physical clock the entire repair has a uniform command,
including both lists of recursively exchanged cells and all terminal work. -/
theorem complete : ∀ᶠ parameter : ℕ in atTop, ∀ᶠ cutoff : ℕ in atTop,
    ∀ H : Ready cutoff parameter, Plan.RunsRepair (physicalPlan H) :=
  repair locals Event.execute

#print axioms enter
#print axioms leave
#print axioms complete
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
