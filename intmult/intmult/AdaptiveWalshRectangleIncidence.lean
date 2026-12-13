/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleSystem
import Mathlib.Data.List.FinRange

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier

private def walshCutIndex (L b : ℕ) : Fin ((b + 1) ^ L) ≃ BitCuts L b :=
  (walshTupleIndex (b + 1) L).symm.trans (Equiv.piCongrRight fun _ => finSuccEquiv b)

private def walshIncidenceRectangle {L b : ℕ} (target : Bool) (v : BitLabel L b)
    (c : BitCuts L b) : BitRectangle L b :=
  ⟨c, fun i => if target then rightBitRecord (c i) (v i) else leftBitRecord (c i) (v i)⟩

private theorem walshIncidenceRectangle_eq_iff {L b : ℕ}
    (target : Bool) (v : BitLabel L b) (R : BitRectangle L b) :
    walshIncidenceRectangle target v R.1 = R ↔
      if target then v ∈ bitTargets R else v ∈ bitSources R := by
  constructor
  · intro h
    rw [← h]
    cases target <;> exact fun _ => rfl
  · intro h
    obtain ⟨c, data⟩ := R
    cases target <;> exact congrArg (Sigma.mk c) (funext fun i => (h i).symm)

private def walshFreeRectangleFromCut {L b : ℕ} (target : Bool) (v : BitLabel L b)
    (c : BitCuts L b) : Option (FreeBitRectangle 2 L b) :=
  if h : ¬2 ∣ bitCutDistance c then some ⟨walshIncidenceRectangle target v c, h⟩ else none

/-- Enumerate the free rectangles incident to a label on the specified
side, by iterating its cut patterns exactly once. -/
def walshFreeRectangleIncidence {L b : ℕ} (target : Bool) (v : BitLabel L b) :
    List (FreeBitRectangle 2 L b) :=
  (List.ofFn (walshCutIndex L b)).filterMap (walshFreeRectangleFromCut target v)

private theorem walshFreeRectangleFromCut_eq_some {L b : ℕ}
    (target : Bool) (v : BitLabel L b) (c : BitCuts L b) (R : FreeBitRectangle 2 L b) :
    walshFreeRectangleFromCut target v c = some R ↔ walshIncidenceRectangle target v c = R.val := by
  constructor
  · intro h
    unfold walshFreeRectangleFromCut at h
    split at h
    · exact congrArg Subtype.val (Option.some.inj h)
    · cases h
  · intro h
    have hc : ¬2 ∣ bitCutDistance c := by
      have he := congrArg Sigma.fst h
      change c = R.val.1 at he
      rw [he]
      exact R.property
    rw [walshFreeRectangleFromCut, dite_eq_left hc]
    exact congrArg some (Subtype.ext h)

theorem walshFreeRectangleIncidence_mem {L b : ℕ} (target : Bool) (v : BitLabel L b)
    (R : FreeBitRectangle 2 L b) :
    R ∈ walshFreeRectangleIncidence target v ↔
      if target then v ∈ bitTargets R.val else v ∈ bitSources R.val := by
  simp only [walshFreeRectangleIncidence, List.mem_filterMap, List.mem_ofFn,
    walshFreeRectangleFromCut_eq_some]
  constructor
  · rintro ⟨c, _, hc⟩
    have he := congrArg Sigma.fst hc
    change c = R.val.1 at he
    subst c
    exact (walshIncidenceRectangle_eq_iff target v R.val).mp hc
  · intro h
    refine ⟨R.val.1, ⟨(walshCutIndex L b).symm R.val.1, ?_⟩, ?_⟩
    · exact (walshCutIndex L b).apply_symm_apply _
    · exact (walshIncidenceRectangle_eq_iff target v R.val).mpr h

theorem walshFreeRectangleIncidence_nodup {L b : ℕ} (target : Bool) (v : BitLabel L b) :
    (walshFreeRectangleIncidence target v).Nodup := by
  apply (List.nodup_ofFn_ofInjective (walshCutIndex L b).injective).filterMap
  intro c c' R hc hc'
  rw [Option.mem_def, walshFreeRectangleFromCut_eq_some] at hc hc'
  exact congrArg Sigma.fst (hc.trans hc'.symm)

theorem walshFreeRectangleIncidence_length_le {L b : ℕ} (target : Bool) (v : BitLabel L b) :
    (walshFreeRectangleIncidence target v).length ≤ (1 + b) ^ L := by
  simpa [walshFreeRectangleIncidence, Nat.add_comm] using List.length_filterMap_le
    (walshFreeRectangleFromCut target v) (List.ofFn (walshCutIndex L b))

#print axioms walshFreeRectangleIncidence_mem
#print axioms walshFreeRectangleIncidence_nodup
#print axioms walshFreeRectangleIncidence_length_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
