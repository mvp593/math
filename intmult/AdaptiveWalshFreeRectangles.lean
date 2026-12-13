/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleIncidence

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier

def walshLabelIndex (L b : ℕ) : BitLabel L b ≃ Fin ((2 ^ b) ^ L) :=
  (Equiv.piCongrRight fun _ : Fin L => walshLetterIndex b).trans (walshTupleIndex (2 ^ b) L)

private def walshCutTargetReference {b : ℕ} :
    (c : Option (Fin b)) → BitRecord b c → BitLetter b
  | none, record => record
  | some i, (pre, bit) => fun j =>
    if h : j.val < i.val then pre ⟨j.val, h⟩
    else if j = i then !bit else false

private theorem walshCutTargetReference_correct {b : ℕ} (c : Option (Fin b)) (r : BitRecord b c) :
    rightBitRecord c (walshCutTargetReference c r) = r := by
  cases c with
  | none => rfl
  | some i =>
    obtain ⟨pre, bit⟩ := r
    apply Prod.ext
    · funext j
      simp only [rightBitRecord, walshCutTargetReference, Fin.val_castLE, dite_eq_left j.isLt]
    · simp [rightBitRecord, walshCutTargetReference]

/-- A representative of the target set is obtained by setting each free
suffix to zero and complementing its marked bit. -/
def walshFreeTargetReference {L b : ℕ} (r : BitRectangle L b) : BitLabel L b :=
  fun i => walshCutTargetReference (r.1 i) (r.2 i)

theorem walshFreeTargetReference_mem {L b : ℕ} (r : BitRectangle L b) :
    walshFreeTargetReference r ∈ bitTargets r :=
  fun i => (walshCutTargetReference_correct (r.1 i) (r.2 i)).symm

private def walshOwnedFreeRectangles {L b : ℕ} (v : BitLabel L b) : List (FreeBitRectangle 2 L b) :=
  (walshFreeRectangleIncidence true v).filter fun r => decide (walshFreeTargetReference r.val = v)

/-- Generate each free rectangle at its canonical target. The search is
over one label and one cut pattern per candidate. -/
def walshFreeRectangles (L b : ℕ) : List (FreeBitRectangle 2 L b) :=
  (List.ofFn (walshLabelIndex L b).symm).flatMap walshOwnedFreeRectangles

theorem walshFreeRectangles_mem {L b : ℕ} (r : FreeBitRectangle 2 L b) :
    r ∈ walshFreeRectangles L b := by
  let v := walshFreeTargetReference r.val
  apply List.mem_flatMap.mpr
  refine ⟨v, List.mem_ofFn.mpr ⟨walshLabelIndex L b v, (walshLabelIndex L b).symm_apply_apply v⟩, ?_⟩
  simp [walshOwnedFreeRectangles, walshFreeRectangleIncidence_mem, v, walshFreeTargetReference_mem]

theorem walshFreeRectangles_nodup (L b : ℕ) : (walshFreeRectangles L b).Nodup := by
  apply List.nodup_flatMap.mpr
  refine ⟨fun v _ => (walshFreeRectangleIncidence_nodup true v).filter _,
    (List.nodup_ofFn_ofInjective (walshLabelIndex L b).symm.injective).imp ?_⟩
  intro v w hne r hv hw
  simp only [walshOwnedFreeRectangles, List.mem_filter, decide_eq_true_eq] at hv hw
  exact hne (hv.2.symm.trans hw.2)

theorem walshFreeRectangles_length_le (L b : ℕ) :
    (walshFreeRectangles L b).length ≤ (2 ^ b) ^ L * (1 + b) ^ L := by
  have h (vs : List (BitLabel L b)) :
      (vs.flatMap walshOwnedFreeRectangles).length ≤ vs.length * (1 + b) ^ L := by
    induction vs with
    | nil => simp
    | cons v vs ih =>
      have hv : (walshOwnedFreeRectangles v).length ≤ (1 + b) ^ L :=
        (List.length_filter_le _ _).trans (walshFreeRectangleIncidence_length_le true v)
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      rw [Nat.add_comm (vs.length * (1 + b) ^ L)]
      exact Nat.add_le_add hv ih
  simpa only [walshFreeRectangles, List.length_ofFn] using h (List.ofFn (walshLabelIndex L b).symm)

#print axioms walshFreeRectangles_mem
#print axioms walshFreeRectangles_nodup
#print axioms walshFreeRectangles_length_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
