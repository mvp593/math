/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGathers
import AdaptiveNativeStrokeMask

namespace AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AstraPivot OAI.Computability.NearSquareRoot.Interchange
noncomputable section
open scoped Classical
variable {p k n m : ℕ} {hp : 0 < p} {r : Key k hp}

def masked (P : Axis p k → Prop) [DecidablePred P] :
    Script (Compiles.twin (n := n) (m := m) (Both.partialSwap P)) (width p k) (width p k) :=
  ⟨StrokeMask.maskGates P (axes p k),StrokeMask.run_maskGates P _ (unique p k) full,
    StrokeMask.trace_length_maskGates_le_card P _ (unique p k),
    StrokeMask.length_maskGates_le_card P _ (unique p k)⟩

/-- Conjugate a masked exchange by the two explicit gathers.  The late
bank receives the same correction as the early bank; no blank slot. -/
def cross (b : Pin r) :
    Script (Compiles.twin (m := m) (n := n) (Relative.exchange b.project b.idem))
      (9*width p k) (13*width p k) := by
  by_cases he : b.alt.side = b.ref.side
  · exact (masked (n := n) (m := m) (Pt.live r)).retarget
      (congrArg (Compiles.twin (m := m)) (b.absent he).symm) (by omega) (by omega)
  have h : b.adjust (spike (R := ZMod n) b.z) = 0 := b.annihilate he
  have h' : (-b.adjust) (spike (R := ZMod n) b.z) = 0 := by rw [LinearMap.neg_apply,h,neg_zero]
  let front := both (m := m) b.z b.adjust h
  let mid := masked (m := m) (n := n) (fun a => Pt.live r a ∧ a ≠ b.z)
  let last := both (m := m) b.z (-b.adjust) h'
  refine ((front.join mid).join last).retarget ?_ (by omega) (by omega)
  exact congrArg (Compiles.twin (m := m)) (b.formula he).symm

#print axioms masked
#print axioms cross
end
end AdaptiveTape.NativeSite.AstraMint.StrokeScript
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
