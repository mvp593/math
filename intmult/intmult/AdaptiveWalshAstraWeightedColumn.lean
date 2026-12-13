/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedRoute

/-! Actual solve columns, without injecting a copy of either input bank
or addressing a supplied row table. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice
open private degree from AdaptiveWalshScheduledChecks
open private packedBank from AdaptiveWalshMomentSweep
noncomputable section
set_option maxHeartbeats 1100000
variable {p : Parent}

theorem site_volume (p : Parent) :
    walshShiftCount p.k * (sites p*(384*p.k+24))+1 = p.volume := by
  rw [← vol_tiles, sites]; ring

theorem vol_dims (p : Parent) :
    0 < sites p ∧ 0 < p.volume ∧ sites p ≤ p.volume ∧ walshShiftCount p.k ≤ p.volume ∧
    walshRepairChecks p.k ≤ p.volume ∧ walshShiftCount p.k * (sites p*(384*p.k+24)+2)+1 ≤ 3*p.volume := by
  obtain ⟨hg,hr,hi⟩ := physical_positive p
  have hm : 0 < sites p := Nat.mul_pos hg hi
  have hv := site_volume p
  have h := Nat.le_mul_of_pos_right (sites p) (by omega : 0 < 384*p.k+24)
  have h₁ := Nat.le_mul_of_pos_left (sites p*(384*p.k+24)) hr
  have h₂ := Nat.le_mul_of_pos_right (walshShiftCount p.k) (hm.trans_le h)
  have h₃ : walshRepairChecks p.k ≤ walshShiftCount p.k := Nat.div_le_self ..
  rw [Nat.mul_add (walshShiftCount p.k)]
  omega

def checkGrid (x : p.Bank) (l : Check p.k) (j : Fin (sites p)) :=
  Dusk.mark (gather p x (degree l) j)

def columns (x : p.Bank) := List.ofFn fun j => column x ((placeRank p).symm j)

theorem take_checks (x : p.Bank) :
    (packedBank (gather p x)).take (walshRepairChecks p.k) = grid (checkGrid x) := by
  apply List.ext_getElem
  · simp only [List.length_take,packedBank,List.length_ofFn,grid]
    exact min_eq_left (Nat.div_le_self ..)
  · intro i hi hj
    simp only [List.getElem_take,packedBank,grid,List.getElem_ofFn]
    rfl

theorem check_columns (x : p.Bank) : grid (flip (checkGrid x)) = columns x := by
  apply congrArg List.ofFn
  funext j
  apply congrArg List.ofFn
  funext l
  change Dusk.mark (x (physical p (degree l,j))) =
    Dusk.mark (x (slot ((placeRank p).symm j) (degree l)))
  rw [← physical_slot,Equiv.apply_symm_apply]

theorem grid_size_le {m n k : ℕ} (x : Fin m → Fin n → Record k) :
    size (grid fun i j => Dusk.mark (x i j)) = m*(n*(384*k+24)+2)+1 :=
  walshMomentPackedBank_size x

theorem check_grid_size (x : p.Bank) : size (grid (checkGrid x)) ≤ 3*p.volume := by
  have hc : walshRepairChecks p.k ≤ walshShiftCount p.k := Nat.div_le_self ..
  exact (grid_size_le (fun i => gather p x (degree i))) ▸
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ hc) 1).trans (vol_dims p).2.2.2.2.2

theorem columns_size (x : p.Bank) : size (columns x) ≤ 3*p.volume := by
  have hc : walshRepairChecks p.k ≤ walshShiftCount p.k := Nat.div_le_self ..
  rw [← check_columns]
  have e := grid_size_le (fun j i => gather p x (degree i) j)
  have h := Nat.mul_le_mul_right (sites p*(384*p.k+24)) hc
  have hv := site_volume p
  have hm := (vol_dims p).2.2.1
  change size (grid (flip (checkGrid x))) = _ at e
  rw [e,show sites p*(walshRepairChecks p.k*(384*p.k+24)+2) =
    walshRepairChecks p.k*(sites p*(384*p.k+24)) + 2*sites p by ring]
  omega

abbrev columnInput (x : p.Bank) := (tally (sites p),tally (walshRepairChecks p.k),gatherInput x)

theorem columns_task {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank) :
    BoundedTask (fun i => (walshShiftCount (P i).k + 1) * (P i).volume) (fun i => (P i).volume)
      (fun i => send (columnInput (x i))) (fun i => send (columns (x i))) := by
  let T i := (walshShiftCount (P i).k + 1) * (P i).volume
  let V i := (P i).volume
  have cut : Easy (fun q : Tally × List WalshMomentSlice => (cutLists q).1) :=
    (easy_cut Easy.identity).fstCompose
  let q i := (tally (walshRepairChecks (P i).k),packedBank (gather (P i) (x i)))
  have prep : BoundedTask T V (fun i => send (columnInput (x i)))
      (fun i => send (tally (sites (P i)),grid (checkGrid (x i)))) := by
    have a := (gather_task P x).right (fun i => send (tally (walshRepairChecks (P i).k)))
    have b := (a.compose ((BoundedTask.of_time cut).on q)).right (fun i => send (tally (sites (P i))))
    refine (b.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_).bound 18 24 ?_ ?_
    · intro i; simp only [q,cutLists,tally_length,take_checks,send_prod]
    all_goals
      intro i
      obtain ⟨_,hv,hm,_,hc,hp⟩ := vol_dims (P i)
      have ht : V i ≤ T i := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have hq : size (q i) ≤ 7*V i := by
        simp only [q,size_prod,size_tally,tally_length,walshMomentPackedBank_size,V]; omega
      have h₁ : size (tally (sites (P i))) ≤ 3*V i := by simp only [size_tally,tally_length,V]; omega
      have h₂ : size (tally (walshRepairChecks (P i).k)) ≤ 3*V i := by simp only [size_tally,tally_length,V]; omega
    · change size (tally (sites (P i))) + (size (tally (walshRepairChecks (P i).k)) + T i + size (q i))+1 ≤ _
      omega
    · change max (V i + size (tally (walshRepairChecks (P i).k))) (size (q i)+size (q i)) + size (tally (sites (P i)))+1 ≤ _
      omega
  have final := prep.compose (grid_turn true (fun i => checkGrid (x i)))
  refine (final.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (check_columns (x i)))).bound 40 40 ?_ ?_
  all_goals
    intro i
    have hg := check_grid_size (x i)
    obtain ⟨_,hv,hm,_⟩ := vol_dims (P i)
    have hsz : size (tally (sites (P i)),grid (checkGrid (x i)))+1 ≤ 8*V i := by
      simp only [size_prod,size_tally,tally_length,V]; omega
  · have hc : walshRepairChecks (P i).k ≤ walshShiftCount (P i).k := Nat.div_le_self ..
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hc 1)) hsz
    rw [show 4*(walshShiftCount (P i).k+1)*(8*V i) = 32*T i by unfold T V; ring] at h
    change T i + 4*(walshRepairChecks (P i).k+1)*(size (tally (sites (P i)),grid (checkGrid (x i)))+1)+1 ≤ 40*(T i+1)
    omega
  · change max (V i) (4*(size (tally (sites (P i)),grid (checkGrid (x i)))+3))+1 ≤ 40*(V i+1)
    omega

#print axioms check_columns
#print axioms columns_size
#print axioms columns_task
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
