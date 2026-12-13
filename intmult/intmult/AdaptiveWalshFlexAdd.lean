/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexShuffle
import AdaptiveWalshStrokeFrame

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitSpace
open private plus from AdaptiveWalshChargedRectangleExecution
noncomputable section
set_option maxHeartbeats 420000
set_option synthInstance.maxSize 1024

theorem merge_add {p : Parent} (x a : p.Bank) :
    mergeRows (fun u w => u+w) x a = x+a := by
  apply Film.ext
  intro g t
  rw [mergeRows,read_write]
  rfl

private theorem area (p : Parent) : (count (A p.k) p.s+1)*(768*p.k+58) ≤ 6*p.volume := by
  let m := count (A p.k) p.s
  have hm : 0 < m := by
    unfold m count PhysicalWalshNode.inner
    exact Nat.mul_pos p.s.pref_pos (Nat.mul_pos (by positivity) p.s.suff_pos)
  refine (Nat.mul_le_mul (show m+1 ≤ 2*m by omega)
    (show 768*p.k+58 ≤ 3*(384*p.k+24) by omega)).trans ?_
  change 2*m*_ ≤ 6*(m*(384*p.k+24)+1)
  ring_nf; omega

/-- Termwise addition on the actual physical bank, using the already
compiled short-coefficient scan with the exact multiplier one. -/
theorem addTask {I : Type} (P : I → Parent) (x a : (i : I) → (P i).Bank) :
    BoundedTask (fun i => (P i).volume) (fun i => (P i).volume)
      (fun i => .fork (bank (x i)) (bank (a i))) (fun i => bank (x i + a i)) := by
  have e : Easy (fun w : Tree × Tree => (plus,w)) := (Easy.const plus).pair Easy.identity
  let v i := (bank (x i),bank (a i))
  have scan := walshMomentScan_volume (fun i => (P i).k) (fun i => count (A (P i).k) (P i).s)
    (fun _ => plus) x a
  have eq (i : I) : walshMomentScan (plus,(P i).words (x i),(P i).words (a i)) =
      (P i).words (x i + a i) := by
    simp only [Parent.words,Function.comp_def,walshMomentScan_records,Gather.mac_add,Pi.add_apply]
  obtain ⟨cmd,K,t⟩ := (BoundedTask.of_time (e.on v)).compose scan
  refine ⟨cmd,K*300000,fun i env r b hr => ?_⟩
  let m := (count (A (P i).k) (P i).s+1)*(768*(P i).k+58)
  have z := t i env r b hr
  change BoundedFits env cmd (pile 0 (send (v i)) r)
    (pile 0 (send (walshMomentScan (plus,(P i).words (x i),(P i).words (a i)))) r)
    (K*(size (v i) + 49160*m + 1)) (b+K*(max (size (v i)+size (v i)) (16392*m) + 1))
    (K*(max (size (v i)+size (v i)) (16392*m) + 1)) at z
  rw [eq] at z
  have h : m ≤ 6*(P i).volume := area _
  have sx : size (v i) ≤ 2*(P i).volume+1 := by
    rw [show size (v i) = size ((P i).words (x i),(P i).words (a i)) from rfl,size_prod]
    dsimp only
    have := (P i).words_le (x i); have := (P i).words_le (a i); omega
  dsimp only
  rw [Nat.mul_assoc K]
  exact z.mono (Nat.mul_le_mul_left _ (by omega))
    (Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) b) (Nat.mul_le_mul_left _ (by omega))

#print axioms merge_add
#print axioms addTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
