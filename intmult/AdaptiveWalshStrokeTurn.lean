/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedColumn
import AdaptiveWalshAstraWeightedTranspose

/-! Transpose any site-major grid (in particular a shifted bank) into its packed representation
in `R+1` passes via `grid_turn false`; entries identified by `physical_slot`.
No scatter, no header generation. All parameters vary. -/
namespace AdaptiveTape.NativeSite.AstraMint
namespace StrokeTurn
open AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open AdaptiveTape.SharedExecution.VisitSplice
open private packedBank from AdaptiveWalshMomentSweep
noncomputable section
set_option maxHeartbeats 1200000
variable {I : Type} (P : I → AdaptiveTape.SharedExecution.VisitSplice.Parent) (x : (i : I) → (P i).Bank)
variable {p : AdaptiveTape.SharedExecution.VisitSplice.Parent}

def legGrid (x : p.Bank) (j : Fin (sites p)) (b : Shift p.k) : Dusk.Pair :=
  Dusk.mark (x (slot ((placeRank p).symm j) b))

theorem legGrid_eq (x : p.Bank) (j : Fin (sites p)) (b : Shift p.k) :
    legGrid x j b = Dusk.mark (AdaptiveTape.SharedExecution.AstraWeighted.gather p x b j) := by
  unfold legGrid AdaptiveTape.SharedExecution.AstraWeighted.gather
  rw [← physical_slot, Equiv.apply_symm_apply]

theorem legGrid_flip (x : p.Bank) :
    grid (flip (legGrid x)) = packedBank (AdaptiveTape.SharedExecution.AstraWeighted.gather p x) := by
  unfold packedBank
  apply congrArg List.ofFn
  funext b
  unfold grid flip at *
  apply congrArg List.ofFn
  funext j
  exact legGrid_eq x j b

theorem legGrid_size (x : p.Bank) : size (grid (legGrid x)) ≤ 3 * p.volume := by
  have h := grid_size_le (fun j b => x (slot ((placeRank p).symm j) b))
  have hv := site_volume p
  have hs : sites p ≤ p.volume := (vol_dims p).2.2.1
  change size (grid (legGrid x)) = _ at h
  rw [h]
  have e : sites p * (walshShiftCount p.k * (384 * p.k + 24)) + 1 = p.volume := by
    rw [← hv]; ring
  have h2 : sites p * (walshShiftCount p.k * (384 * p.k + 24) + 2) =
      sites p * (walshShiftCount p.k * (384 * p.k + 24)) + 2 * sites p := by ring
  rw [h2]; omega

theorem legFlip_size (x : p.Bank) : size (grid (flip (legGrid x))) ≤ 3 * p.volume := by
  have h := grid_size_le (fun b j => x (slot ((placeRank p).symm j) b))
  have hv := site_volume p
  have hr : walshShiftCount p.k ≤ p.volume := (vol_dims p).2.2.2.1
  change size (grid (flip (legGrid x))) = _ at h
  rw [h]
  have e : walshShiftCount p.k * (sites p * (384 * p.k + 24)) + 1 = p.volume := hv
  have h2 : walshShiftCount p.k * (sites p * (384 * p.k + 24) + 2) =
      walshShiftCount p.k * (sites p * (384 * p.k + 24)) + 2 * walshShiftCount p.k := by ring
  rw [h2]; omega

theorem leg_turn :
    BoundedTask (fun i => (walshShiftCount (P i).k + 1) * (P i).volume) (fun i => (P i).volume)
      (fun i => send (tally (walshShiftCount (P i).k), grid (legGrid (x i))))
      (fun i => send (packedBank (AdaptiveTape.SharedExecution.AstraWeighted.gather (P i) (x i)))) := by
  have h := grid_turn false (fun i => legGrid (x i))
  refine (h.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (legGrid_flip (x i)))).bound 40 40 ?_ ?_
  · intro i
    have hg := legGrid_size (x i)
    obtain ⟨_, hv, hm, hr, _, _⟩ := vol_dims (P i)
    have hsz : size (tally (walshShiftCount (P i).k), grid (legGrid (x i))) + 1 ≤ 8 * (P i).volume := by
      simp only [size_prod, size_tally, tally_length]; omega
    have hmul := Nat.mul_le_mul_left (4 * (walshShiftCount (P i).k + 1)) hsz
    rw [show 4 * (walshShiftCount (P i).k + 1) * (8 * (P i).volume) =
        32 * ((walshShiftCount (P i).k + 1) * (P i).volume) by ring] at hmul
    change 4 * (walshShiftCount (P i).k + 1) *
        (size (tally (walshShiftCount (P i).k), grid (legGrid (x i))) + 1) + 1 ≤
      40 * ((walshShiftCount (P i).k + 1) * (P i).volume + 1)
    omega
  · intro i
    have hg := legGrid_size (x i)
    obtain ⟨_, hv, _, _, _, _⟩ := vol_dims (P i)
    change 4 * (size (tally (walshShiftCount (P i).k), grid (legGrid (x i))) + 3) + 1 ≤
      40 * ((P i).volume + 1)
    have ht : size (tally (walshShiftCount (P i).k)) ≤ 3 * (P i).volume := by
      simp only [size_tally, tally_length]; omega
    simp only [size_prod]; omega

#print axioms legGrid_eq
#print axioms legGrid_flip
#print axioms legGrid_size
#print axioms leg_turn
end
end StrokeTurn
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
