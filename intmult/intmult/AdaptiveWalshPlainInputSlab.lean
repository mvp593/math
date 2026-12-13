/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshLiveCheckVector

/-! The plain forward branch can run its generated sweep on just the original
shift samples at the requested ordinals. This is before the physical conversion;
a contiguous output slab need not be closed under the conversion's reads. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext
open private asRecord record_roundtrip from AdaptiveWalshMomentPacket
open private packedBank momentRow from AdaptiveWalshMomentSweep
open private markSlice from AdaptiveWalshMomentFold

/-- Gather original shift records at absolute ordinals, not a reheadered child
shape and not a slice of any computed degree row. -/
def walshPlainSlabSamples {s : Shape} {k : ℕ} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (base len : ℕ) :
    Fin (walshShiftCount k) → Fin len → FixedPoint.Record k :=
  fun j i => asRecord width (x j (base+i.val))

private theorem trajectory_gather {k m n : ℕ} (f : Fin n → Fin m)
    (rows : List (HermiteFraction × (Fin m → FixedPoint.Record k)))
    (z : Fin m → FixedPoint.Record k) (i : Fin n) :
    walshMomentTrajectory (rows.map (fun t => (t.1,t.2 ∘ f))) (z ∘ f) i =
      walshMomentTrajectory rows z (f i) := by
  induction rows generalizing z with
  | nil => rfl
  | cons t ts ih => exact ih (fun j => walshGrainMulAdd t.1 (t.2 j) (z j))

/-- Exact record equality, including the rounding trajectory and arbitrary
nonzero offsets, against the pre-conversion stage of the plain branch. -/
theorem walshPlainSlab_record {a W k : ℕ} {s : Shape}
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (base len : ℕ) (fit : base+len ≤ walshMomentLaneLength a W s)
    (l : Fin (walshRepairChecks k)) (i : Fin len) :
    momentRow (fun j => walshEmittedScaledCoeff (walshScaledScale k l.val) l j)
        (walshPlainSlabSamples width x base len) (fun _ => 0) i =
      asRecord width (walshForwardPerDegreePacketData (a := a) (W := W) s width x l (base+i.val)) := by
  let f (j : Fin len) : Fin (walshMomentLaneLength a W s) := ⟨base+j.val, by omega⟩
  rw [show base+i.val = (f i).val from rfl, walshPerDegreePacketData_readback]
  unfold momentRow
  have h := trajectory_gather f
    (List.ofFn fun j => (walshEmittedScaledCoeff (walshScaledScale k l.val) l j,
      fun c : Fin (walshMomentLaneLength a W s) => asRecord width (x j c.val))) (fun _ => 0) i
  rw [List.map_ofFn] at h
  exact h

/-- The encoded input has no dependency on the full lane or check packet. -/
theorem walshPlainSlab_samples_size {s : Shape} {k : ℕ} (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (base len : ℕ) :
    size (packedBank (walshPlainSlabSamples width x base len)) =
      walshShiftCount k*(len*(384*k+24)+2)+1 :=
  walshMomentPackedBank_size _

/-- One uniform tape sweep produces the degree slabs from a bank of original
sample slabs. The supplied bank is already in shift-major layout. The internal
coefficient generation, zero seed and sweep are all charged, with only the slab
length entering the volume factor. -/
theorem walshPlainSlab_runs {I : Type} {a W : ℕ} (k len base : I → ℕ) (s : I → Shape)
    (fit : ∀ i, base i + len i ≤ walshMomentLaneLength a W (s i))
    (hcrit : ∀ i, 6 * walshShiftDegree (k i) ^ 2 * walshRepairChecks (k i) + 1 +
      6 * walshShiftDegree (k i) ^ 2 ≤ k i)
    (width : ∀ i, (s i).w = FixedPoint.componentBits (k i))
    (x : (i : I) → Fin (walshShiftCount (k i)) → Data (s i)) :
    ∃ C d D e : ℕ,
      let cap (i : I) := (len i+1)*walshSeededSweepRate (k i) (D*(walshWireScale (k i)+1)^e)
        (walshShiftCount (k i)) (walshRepairChecks (k i)) (C*(walshWireScale (k i)+1)^d)
        (size (walshPerDegreeGenerated (k i)))
      BoundedTask cap cap
        (fun i => send ((tally (len i),tally (FixedPoint.componentBits (k i)+1)),
          (tally (k i),packedBank (walshPlainSlabSamples (width i) (x i) (base i) (len i)))))
        (fun i => send (List.ofFn fun l : Fin (walshRepairChecks (k i)) =>
          markSlice (fun j : Fin (len i) => asRecord (width i)
            (walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i) l
              (base i+j.val))))) := by
  let z (i : I) := walshPlainSlabSamples (width i) (x i) (base i) (len i)
  obtain ⟨C,d,D,e,run⟩ := walshPerDegreeForwardMoments_zero_bounded k len hcrit z
  refine ⟨C,d,D,e,(run.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  · intro i
    exact (walshSeededSweepBudget_le _ _ _ _ _ _ _ _ (walshMomentPackedBank_size (z i)).le).1
  · intro i
    exact (walshSeededSweepBudget_le _ _ _ _ _ _ _ _ (walshMomentPackedBank_size (z i)).le).2
  · intro i
    congr 1
    apply congrArg List.ofFn
    funext l
    apply congrArg markSlice
    funext j
    exact walshPlainSlab_record (width i) (x i) (base i) (len i) (fit i) l j

#print axioms walshPlainSlab_record
#print axioms walshPlainSlab_samples_size
#print axioms walshPlainSlab_runs
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
