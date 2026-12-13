/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeDenseProduce
import AdaptiveNativeDenseBlock
import AdaptiveNativeDenseAtlas
import AdaptiveNativeDenseRealize

namespace AdaptiveTape.NativePoly
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

/-- No cyclotomic coefficients or operator tables are supplied to this tape. -/
def phaseAtlas := atlasT (denseRow makeTensor)

theorem phaseAtlas_poly : Poly phaseAtlas :=
  atlasT_poly (denseRow_poly makeTensor_poly)

theorem phaseAtlas_exact (p g : ℕ) (hp : p.Prime) :
    phaseAtlas (tally p,tally g) = atlas hp g := by
  letI : Fact p.Prime := ⟨hp⟩
  apply atlasT_readback (F := fun _ hb => phaseRow hp hb)
  intro b hb
  letI : NeZero b := ⟨hb.ne'⟩
  exact (denseRow_tally hp hb (makeTensor_tally hb)).symm

theorem phaseAtlas_live {I : Type} {r : Regime I} {p g : I → ℕ} (hp : ∀ i, (p i).Prime)
    (h₁ : Realizes r p) (h₂ : Realizes r g) :
    r.Has (fun i => atlas (hp i) (g i)) :=
  realizeAtlas phaseAtlas_poly phaseAtlas_exact h₁ h₂

#print axioms phaseAtlas_poly
#print axioms phaseAtlas_exact
#print axioms phaseAtlas_live
end
end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
