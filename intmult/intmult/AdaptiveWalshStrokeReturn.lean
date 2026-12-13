/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedMiddle

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice
open private packedBank from AdaptiveWalshMomentSweep
open private markSlice from AdaptiveWalshMomentFold
noncomputable section
set_option maxHeartbeats 630000
variable {p : Parent}

def padded (x : p.Bank) := grid (checkGrid x) ++ zeroRows p

theorem inverse_padded (rr : Answers) (r : Bool) :
    padded (inverseInput p rr r) = packedBank (gather p (inverseInput p rr r)) := by
  have h : (packedBank (gather p (inverseInput p rr r))).drop (walshRepairChecks p.k) = zeroRows p := by
    apply List.ext_getElem
    · simp [packedBank,zeroRows,padding]
    · intro i h₁ h₂
      simp only [packedBank,zeroRows,List.getElem_drop,List.getElem_ofFn,List.getElem_replicate]
      apply congrArg markSlice
      funext j
      exact empty_tail _ _ (Nat.le_add_right _ _) j
  rw [padded,← take_checks,← h,List.take_append_drop]

abbrev turnIn (x : p.Bank) := (tally (walshRepairChecks p.k),columns x)
abbrev backIn (x : p.Bank) := (ctrl₁ p,ctrl₂ p,ctrl₃ p,turnIn x,padCtl p)

def toBack (q : Rulers × List WalshMomentSlice) :=
  let r := q.1
  (r.2.1.2.1,(r.2.1.1,r.2.1.2.1),(r.2.1.2.2.1,r.2.1.2.2.2),(r.1.2.2.1,q.2),r.1.2.2.2,r.1.1)

theorem toBack_eq (x : p.Bank) : toBack (rulers p,columns x) = backIn x := by
  unfold backIn ctrl₃
  rw [Nat.mul_comm (walshShiftCount p.k)]; rfl

variable {I : Type} (P : I → Parent) (x : (i : I) → (P i).Bank)

theorem turn_task : BoundedTask (fun i => routePrice (P i)) (fun i => (P i).volume)
    (fun i => send (turnIn (x i))) (fun i => send (grid (checkGrid (x i)))) := by
  have run := grid_turn false (fun i => flip (checkGrid (x i)))
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun i => congrArg send
    (congrArg (fun q => (tally (walshRepairChecks (P i).k),q)) (check_columns (x i))))
      (fun _ => rfl)).bound 40 40 ?_ ?_ <;> intro i
  all_goals
    have hc : walshRepairChecks (P i).k ≤ walshShiftCount (P i).k := Nat.div_le_self ..
    have he : size (tally (walshRepairChecks (P i).k),grid (flip (checkGrid (x i))))+1 ≤ 8*(P i).volume := by
      have hg := columns_size (x i)
      obtain ⟨_,hv,_,_,hs,_⟩ := vol_dims (P i)
      rw [check_columns]; simp only [size_prod,size_tally,tally_length]; omega
  · have h := Nat.mul_le_mul (Nat.mul_le_mul_left 4 (Nat.add_le_add_right hc 1)) he
    rw [show 4*(walshShiftCount (P i).k+1)*(8*(P i).volume) = 32*routePrice (P i) by unfold routePrice; ring] at h
    change 4*(walshRepairChecks (P i).k+1)*(size (tally (walshRepairChecks (P i).k),grid (flip (checkGrid (x i))))+1)+1 ≤ _
    omega
  · change 4*(size (tally (walshRepairChecks (P i).k),grid (flip (checkGrid (x i))))+3)+1 ≤ _; omega

variable (ok : ∀ i, padded (x i) = packedBank (gather (P i) (x i)))
include ok in
theorem return_pack : BoundedTask (fun i => routePrice (P i)) (fun i => (P i).volume)
    (fun i => send (turnIn (x i),padCtl (P i))) (fun i => send (packedBank (gather (P i) (x i)))) := by
  let q i := (grid (checkGrid (x i)),zeroRows (P i))
  have a := (turn_task P x).left (fun i => send (padCtl (P i)))
  have b := (zero_task P).right (fun i => send (grid (checkGrid (x i))))
  have c := (BoundedTask.of_time (show Easy (fun q : List WalshMomentSlice × List WalshMomentSlice => q.1 ++ q.2)
    from Easy.append)).on q
  refine (((a.compose b).compose c).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (ok i))).bound 20 20 ?_ ?_ <;> intro i
  all_goals
    have hq : size (q i) ≤ 3*(P i).volume+2 := by
      have h := size_append_right (grid (checkGrid (x i))) (zeroRows (P i))
      have ho := ok i
      unfold padded at ho
      rw [ho,walshMomentPackedBank_size] at h
      have := (vol_dims (P i)).2.2.2.2.2
      simp only [q,size_prod]; omega
    have hg := check_grid_size (x i)
    obtain ⟨_,_,hp,hv⟩ := seed_controls (P i)
  · change routePrice (P i)+(size (grid (checkGrid (x i)))+(P i).volume)+size (q i)+1 ≤ _; omega
  · change max (max ((P i).volume+size (padCtl (P i))) ((P i).volume+size (grid (checkGrid (x i)))))
      (size (q i)+size (q i))+1 ≤ _; omega

include ok in
theorem return_words {n : ℕ} (m : Minted n) (ready : ∀ i, WireReady n (P i)) :
    BoundedTask (fun i => routePrice (P i)) (fun i => (P i).volume)
      (fun i => send (wire (P i),columns (x i))) (fun i => send ((P i).words (x i))) := by
  have init := m.apply P ready (fun i => columns (x i)) (fun i => (columns_size _).trans (by omega))
    toBack (by unfold toBack; fun_prop)
  have a := init.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg send (toBack_eq (x i)))
  have b := (((return_pack P x ok).right (fun i => send (ctrl₃ (P i)))).right
    (fun i => send (ctrl₂ (P i)))).right (fun i => send (ctrl₁ (P i)))
  refine ((a.compose b).compose (scatter_task P x)).bound 30 30 ?_ ?_ <;> intro i
  all_goals
    have hc := scatter_controls (P i)
    have hv := (seed_controls (P i)).2.2.2
  · change (P i).volume+(size (ctrl₁ (P i))+(size (ctrl₂ (P i))+(size (ctrl₃ (P i))+routePrice (P i))))+routePrice (P i)+1 ≤ _
    omega
  · change max (max (P i).volume ((P i).volume+size (ctrl₃ (P i))+size (ctrl₂ (P i))+size (ctrl₁ (P i)))) (P i).volume+1 ≤ _
    omega

#print axioms inverse_padded
#print axioms return_words
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
