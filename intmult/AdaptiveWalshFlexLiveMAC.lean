/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRationalBank

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 370000

theorem scanArea (p : Parent) {n b : ℕ} (hn : n ≤ count (A p.k) p.s) (hb : b ≤ p.k+1) :
    (n+1) * (768*p.k + 2*b + 52) ≤ 6*p.volume := by
  let m := count (A p.k) p.s
  have hm : 0 < m := Nat.mul_pos p.s.pref_pos (Nat.mul_pos (by positivity) p.s.suff_pos)
  refine (Nat.mul_le_mul (show n+1 ≤ 2*m by omega)
    (show 768*p.k + 2*b + 52 ≤ 3*(384*p.k+24) by omega)).trans ?_
  change 2*m*_ ≤ 6*(m*(384*p.k+24)+1)
  ring_nf; omega

/-- Multiplication cost is paid only in time, even for a variable weight.
Space is charged to the parent once, not once per coefficient bit. -/
theorem scanSlice {I : Type} (P : I → Parent) (n : I → ℕ) (q : I → HermiteFraction)
    (hn : ∀ i, n i ≤ count (A (P i).k) (P i).s) (hb : ∀ i, coeffWidth (q i) ≤ (P i).k+1)
    (x a : (i : I) → Fin (n i) → Record (P i).k) :
    BoundedTask (fun i => (coeffWidth (q i)+1)*(P i).volume) (fun i => (P i).volume)
      (fun i => send (q i,List.ofFn (Dusk.mark ∘ x i),List.ofFn (Dusk.mark ∘ a i)))
      (fun i => send (List.ofFn fun j => Dusk.mark (walshGrainMulAdd (q i) (x i j) (a i j)))) := by
  have h := walshMomentScan_volume (fun i => (P i).k) n q x a
  simp only [walshMomentScan_records] at h
  apply h.bound 100000 100000
  · intro i
    let b := coeffWidth (q i)
    have step := Nat.mul_le_mul (show 16384*b+8 ≤ 16392*(b+1) by omega) (scanArea _ (hn i) (hb i))
    rw [show 16392*(b+1)*(6*(P i).volume) = 98352*((b+1)*(P i).volume) by ring] at step
    change (16384*b+8)*((n i+1)*(768*(P i).k+2*b+52))+1 ≤ 100000*((b+1)*(P i).volume+1)
    unfold b at step ⊢
    omega
  · intro i
    have step := scanArea _ (hn i) (hb i)
    change 16392*((n i+1)*(768*(P i).k+2*coeffWidth (q i)+52))+1 ≤ 100000*((P i).volume+1)
    omega

#print axioms scanSlice
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
