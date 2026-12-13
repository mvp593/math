/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeWidth
import AdaptiveWalshPerDegreeGenerated
import AdaptiveWalshMomentSeed

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
open private markSlice short marked_size from AdaptiveWalshMomentFold
open private momentRow packedBank shTime shRoom shState from AdaptiveWalshMomentSweep
open NativeSite.AstraMint.WalshStrokeWidth
noncomputable section
set_option maxHeartbeats 600000

/-- A uniform width for the coefficients the generator actually writes.
Unlike the setup clock, this is paid once per shift and record. -/
def strokeBits (k : ℕ) := 2 * (6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1) + 2

theorem strokeBits_covers {k : ℕ} (l : Fin (walshRepairChecks k)) (j : Fin (walshShiftCount k)) :
    short (walshEmittedScaledCoeff (walshScaledScale k l.val) l j) ≤ strokeBits k := by
  refine (emittedCellWidth_perDegree_le l j).trans ?_
  exact Nat.add_le_add (Nat.mul_le_mul_left 2
    (Nat.add_le_add (Nat.mul_le_mul_left _ (show l.val+1 ≤ walshRepairChecks k from l.isLt)) le_rfl)) le_rfl

/-- Generate the per-degree weights on tape and seed every output row
with zero. No supplied coefficient bank or uniform scale substitution. -/
theorem strokeSeeded {I : Type} (k m : I → ℕ)
    (x : (i : I) → Fin (walshShiftCount (k i)) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C d : ℕ,
      let B (i : I) := walshSeededSweepBudget (k i) (m i) (strokeBits (k i))
        (walshShiftCount (k i)) (walshRepairChecks (k i)) (C*(walshWireScale (k i)+1)^d)
        (size (walshPerDegreeGenerated (k i))) (size (packedBank (x i)))
      BoundedTask (fun i => (B i).1) (fun i => (B i).2)
        (fun i => send ((tally (m i),tally (FixedPoint.componentBits (k i)+1)),(tally (k i),packedBank (x i))))
        (fun i => send (List.ofFn fun l : Fin (walshRepairChecks (k i)) => markSlice (momentRow
          (fun j => walshEmittedScaledCoeff (walshScaledScale (k i) l.val) l j) (x i) (fun _ => 0)))) := by
  let src (i : I) := (packedBank (x i),markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
  obtain ⟨C,d,gen⟩ := walshPerDegreeScale_bounded k (fun i => send (src i))
  let q (i : I) (l : Fin (walshRepairChecks (k i))) (j : Fin (walshShiftCount (k i))) :=
    walshEmittedScaledCoeff (walshScaledScale (k i) l.val) l j
  have eq (i : I) : walshPerDegreeGenerated (k i) = List.ofFn (fun l => List.ofFn (q i l)) :=
    walshPerDegreeGenerated_eq (k i)
  have sweep := walshMomentSweep_bounded k m (fun i => strokeBits (k i))
    (fun i => walshShiftCount (k i)) (fun i => walshRepairChecks (k i)) q x
    (fun i => (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i))))
    (fun _ l j => strokeBits_covers l j)
  have seed := walshMomentSeed_bounded k m (tally ∘ k) (fun i => packedBank (x i))
  refine ⟨C,d,(seed.compose (gen.compose (sweep.conform (fun _ => rfl) (fun _ => rfl) ?_ (fun _ => rfl)))).conform
    ?_ ?_ (fun _ => rfl) (fun _ => rfl)⟩
  all_goals
    intro i
    have zero : size (markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i)))) =
        m i*(384*k i+24)+1 := marked_size ⟨fun _ => 0,rfl⟩
    have sz : (send (src i)).count = size (src i) := rfl
    first | (dsimp only; rw [eq i]; exact send_prod _) |
      (simp only [walshSeededSweepBudget,sz,src,size_prod,Function.comp_apply,size_tally,tally_length,zero,eq i])

#print axioms strokeBits_covers
#print axioms strokeSeeded
end
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
