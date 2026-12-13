/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingLedger
import AdaptiveWalshAstraWeightedColumn

/-! Stroke columns from a converted bank: `Lift.physical_columns`
specialized to the genuine site volume, fed by the metered
`columns_task` that reads the input column marks off the bank (the
header pair of tallies is parked untouched beside the column read),
with the output identified pointwise (via `leg_slot`, whose
Horner/restore body is definitionally `realLeg`) as the site-major
grid of all shifted `leg` results over the places of the parent.
No transpose is used. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeCols
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.SharedExecution.AstraWeighted
open AdaptiveTape.SharedExecution.AstraWeighted.Lift
open AdaptiveTape.SharedExecution.VisitSplice
noncomputable section
set_option maxHeartbeats 900000

variable {I : Type} {P : I → Parent}

/-- Pointwise identification of the `physical_columns` output with the
site-major grid of `leg x`: at site `j` and shift `b`, the entry is the
mark of `leg x` at `slot ((placeRank (P i)).symm j) b`, by `leg_slot`
whose `horner`/`restore` body is definitionally `realLeg`
(`VisitSplice.encFraction` and the private `exactFraction` agree). -/
def shifted {p : Parent} (x : p.Bank) : p.Bank := fun t =>
  let j := (physical p).symm t
  realLeg j.1.val (fun l => x (checkSlot ((placeRank p).symm j.2) l))

theorem output_grid (i : I) (x : (P i).Bank) :
    (List.ofFn fun j : Fin (sites (P i)) => List.ofFn fun b : Fin (walshShiftCount (P i).k) =>
      Dusk.mark (realLeg b.val (fun l => x (checkSlot ((placeRank (P i)).symm j) l)))) =
    List.ofFn fun j : Fin (sites (P i)) => List.ofFn fun b : Fin (walshShiftCount (P i).k) =>
      Dusk.mark (shifted x (slot ((placeRank (P i)).symm j) b)) := by
  apply congrArg List.ofFn; funext j
  apply congrArg List.ofFn; funext b
  rw [← physical_slot]; simp only [shifted,Equiv.symm_apply_apply]

/-- The `columns` read off the bank are definitionally the site-major
marks of the check slots, matching the input list of
`physical_columns` at `f i j l = x i (checkSlot ((placeRank ..).symm j) l)`. -/
theorem columns_eq (i : I) (x : (P i).Bank) :
    columns x =
      List.ofFn fun j : Fin (sites (P i)) => List.ofFn fun l : Fin (walshRepairChecks (P i).k) =>
        Dusk.mark (x (checkSlot ((placeRank (P i)).symm j) l)) := rfl

theorem header_le_volume (i : I) (small : walshShiftCount (P i).k ≤ (P i).k) :
    size (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)) ≤ (P i).volume := by
  have hb : bits (P i).k ≤ (P i).k :=
    Nat.clog_le_of_le_pow (small.trans Nat.lt_two_pow_self.le)
  have hvol := site_volume (P i)
  obtain ⟨hm, hv, hmv, _, _, _⟩ := vol_dims (P i)
  have hR : 0 < walshShiftCount (P i).k := by unfold walshShiftCount; positivity
  have h1 : (P i).k ≤ sites (P i) * (384 * (P i).k + 24) := by
    have h := Nat.le_mul_of_pos_left (384 * (P i).k + 24) hm
    omega
  have h2 : sites (P i) * (384 * (P i).k + 24) ≤
      walshShiftCount (P i).k * (sites (P i) * (384 * (P i).k + 24)) :=
    Nat.le_mul_of_pos_left _ hR
  have e1 : size (tally (bits (P i).k)) = 2 * bits (P i).k + 1 := by
    rw [size_tally, tally_length]
  have e2 : size (tally (P i).k) = 2 * (P i).k + 1 := by
    rw [size_tally, tally_length]
  have e : size (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)) =
      size (tally (bits (P i).k)) + size (tally (P i).k) + 1 := by
    rw [show size (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)) =
      size (tally (bits (P i).k), tally (P i).k) from rfl, size_prod]
  have hj : 384 * (P i).k + 24 ≤ sites (P i) * (384 * (P i).k + 24) :=
    Nat.le_mul_of_pos_left _ hm
  have hj2 : sites (P i) * (384 * (P i).k + 24) ≤
      walshShiftCount (P i).k * (sites (P i) * (384 * (P i).k + 24)) :=
    Nat.le_mul_of_pos_left _ hR
  rw [e, e1, e2]; omega

/-- Stroke columns: from the header pair parked beside `columnInput`
(`columns_task` reads the mark columns off the converted bank, then
`Lift.physical_columns` at the genuine `site_volume` lifts them) to
the marked site-major grid of all shifted `leg` results. All
parameters vary with `i`; the only hypothesis is the eventual
`walshShiftCount ≤ k` that `physical_columns` itself consumes. -/
theorem stroke_columns (x : (i : I) → (P i).Bank)
    (small : ∀ i, walshShiftCount (P i).k ≤ (P i).k) :
    BoundedTask
      (fun i => (walshShiftCount (P i).k + 1) * (P i).volume)
      (fun i => (P i).volume)
      (fun i => send ((tally (bits (P i).k), tally (P i).k), columnInput (x i)))
      (fun i => send (List.ofFn fun j : Fin (sites (P i)) =>
        List.ofFn fun b : Fin (walshShiftCount (P i).k) =>
          Dusk.mark (shifted (x i) (slot ((placeRank (P i)).symm j) b)))) := by
  -- Step 1: metered columns off the bank, header parked on the left.
  have read := (columns_task P x).right
    (fun i => send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally))
  -- Step 2: the physical-columns lift at the genuine site volume.
  have lift := Lift.physical_columns (fun i => (P i).k) (fun i => sites (P i))
    (fun i => (P i).volume) small (fun i => (vol_dims (P i)).1)
    (fun i => site_volume (P i))
    (fun i j l => x i (checkSlot ((placeRank (P i)).symm j) l))
  have lift' : BoundedTask (fun i => (walshShiftCount (P i).k + 1) * (P i).volume)
      (fun i => (P i).volume)
      (fun i => (send (tally (bits (P i).k), tally (P i).k)).fork (send (columns (x i))))
      (fun i => send (List.ofFn fun j : Fin (sites (P i)) =>
        List.ofFn fun b : Fin (walshShiftCount (P i).k) =>
          Dusk.mark (shifted (x i) (slot ((placeRank (P i)).symm j) b)))) :=
    lift.conform (fun _ => rfl) (fun _ => rfl)
      (fun i => by rw [send_prod, columns_eq i (x i)])
      (fun i => congrArg send (output_grid i (x i)))
  have run := read.compose lift'
  refine (run.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => (send_prod ((tally (bits (P i).k), tally (P i).k), columnInput (x i))).symm) (fun _ => rfl)).bound 3 4 ?_ ?_
  · intro i
    have hh := header_le_volume (P := P) i (small i)
    have hhead : (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)).count ≤
        (walshShiftCount (P i).k + 1) * (P i).volume := by
      show size (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)) ≤ _
      exact hh.trans (Nat.le_mul_of_pos_left _ (by omega))
    show (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)).count +
        (walshShiftCount (P i).k + 1) * (P i).volume +
        (walshShiftCount (P i).k + 1) * (P i).volume + 1 ≤
      3 * ((walshShiftCount (P i).k + 1) * (P i).volume + 1)
    omega
  · intro i
    have hh := header_le_volume (P := P) i (small i)
    show max ((P i).volume + (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)).count)
        ((P i).volume) + 1 ≤ 4 * ((P i).volume + 1)
    have hcount : (send ((tally (bits (P i).k), tally (P i).k) : Tally × Tally)).count ≤ (P i).volume :=
      hh
    omega

#print axioms output_grid
#print axioms columns_eq
#print axioms header_le_volume
#print axioms stroke_columns
end
end AdaptiveTape.NativeSite.AstraMint.StrokeCols
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
