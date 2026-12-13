/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeOffset
import AdaptiveNativeStrokeModTable
import AdaptiveNativeStrokeSpread
import AdaptiveNativeStrokeRepeat

namespace AdaptiveTape.NativeSite.AstraMint.StrokeGrid
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
noncomputable section
set_option maxHeartbeats 600000

private theorem bound {L n : ℕ} (hn : 0 < n) (hL : 0 < L) (v : Fin L → ℕ)
    (hv : ∀ j, v j < n) : size (List.ofFn fun j => tally (v j)) ≤ 5*(L*n) := by
  have h := sizeTab (fun j => tally (v j)) (B := 2*n+1) (fun j => by
    rw [size_tally,tally_length]; have := hv j; omega)
  exact h.trans (by nlinarith [Nat.le_mul_of_pos_right L hn])

variable {I X : Type} [Codec X] {R N A B n c L : I → ℕ} {x : I → X}

/-- Compile all digit-dependent unary shifts from four scalar fields.  The large
prefix and suffix repetition counts are charged only linearly. -/
theorem grid (ha : ∀ i, 0 < A i) (hb : ∀ i, 0 < B i) (hn : ∀ i, 0 < n i)
    (hc : ∀ i, c i < n i) (dim : ∀ i, A i*n i*B i = L i)
    (cap : ∀ i, L i*n i ≤ N i) (small : Cost R N (fun i => n i ^ 4))
    (a : Fast R N x (fun i => tally (A i))) (b : Fast R N x (fun i => tally (B i)))
    (key : Fast R N x (fun i => (tally (n i), tally (c i)))) :
    Fast R N x (fun i => List.ofFn (fun u : Fin (L i) =>
      tally ((c i * ((u.val / B i) % n i)) % n i))) := by
  let tab := fun i => List.ofFn (fun j : Fin (n i) => tally ((c i * j.val) % n i))
  have t : Fast R N x tab := key.thenDo (StrokeModTable.modTable small hn hc)
  have space : ∀ i, n i * B i * n i ≤ N i := by
    intro i
    apply le_trans _ (cap i)
    rw [← dim, Nat.mul_assoc (A i)]
    exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (ha i))
  have price : Cost R N (fun i => B i * size (tab i)) := by
    apply (Cost.times 5 (Cost.vol R N)).mono
    intro i
    have h := bound (hn i) (hn i) (fun j => c i * j.val % n i) (fun _ => Nat.mod_lt _ (hn i))
    exact (Nat.mul_le_mul_left (B i) h).trans ((le_of_eq (by ring :
      B i * (5*(n i*n i)) = 5*(n i*B i*n i))).trans (Nat.mul_le_mul_left 5 (space i)))
  let block := fun i => ((tab i).map (List.replicate (B i))).flatten
  have s : Fast R N x block := StrokeSpread.spread b t price
  have blocks (i : I) (q : ℕ) {l : ℕ} (e : q * n i * B i = l) :
      (List.replicate q (block i)).flatten = List.ofFn (fun u : Fin l =>
        tally ((c i * ((u.val / B i) % n i)) % n i)) := by
    rw [StrokeOffset.offset_list (hn i) e]
    simp only [block,tab,List.map_ofFn,Function.comp_def]
  have total : Cost R N (fun i => (A i + 1) * size (block i)) := by
    apply (Cost.times 10 (Cost.vol R N)).mono
    intro i
    have eq := blocks i 1 (l := n i * B i) (by simp)
    simp only [List.replicate_one,List.flatten_singleton] at eq
    rw [eq]
    have h := bound (hn i) (Nat.mul_pos (hn i) (hb i))
      (fun u => c i * (u.val / B i % n i) % n i) (fun _ => Nat.mod_lt _ (hn i))
    apply (Nat.mul_le_mul (show A i + 1 ≤ 2 * A i by have := ha i; omega) h).trans
    apply le_trans _ (Nat.mul_le_mul_left 10 (cap i))
    rw [← dim]; exact le_of_eq (by ring)
  have start := a.pair s
  exact (start.thenDo (StrokeRepeat.strokeRepeat_flatten start.finish total)).eq
    (fun i => blocks i _ (dim i))

#print axioms grid
end
end AdaptiveTape.NativeSite.AstraMint.StrokeGrid
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
