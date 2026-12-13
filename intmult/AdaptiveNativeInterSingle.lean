/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchProd

namespace AdaptiveTape.NativeMatch

open NativeCycle

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- Embedding a single digit gives the corresponding single column. -/
private theorem embed_single {P b S n : ℕ} (hn : P * b * S = n) (u : Fin P) (v : Fin S)
    (i : Fin b) (z : ZMod p) :
    embed hn u v (Pi.single i z) = column hn u i v z := by
  unfold embed
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [column, Pi.single_apply, hji]
  · simp

theorem smul_single_a {ι : Type*} [DecidableEq ι] (a z : ZMod p) (k : ι) :
    a • (Pi.single k z : ι → ZMod p) = (Pi.single k (a * z) : ι → ZMod p) := by
  ext j
  by_cases hj : j = k <;> simp [Pi.single_apply, hj, Pi.smul_apply, smul_eq_mul]

/-- If an endomorphism acts as scalar `a` on every embedded digit block,
then it is the scalar endomorphism `a • 1`.  Proved by decomposition into
`Pi.single` basis vectors, each of which is one embedded column. -/
theorem end_eq_smul_one_of_embed {P b S N : ℕ} (hn : P * b * S = N)
    {a : ZMod p} {F : Module.End (ZMod p) (Vec p N)}
    (h : ∀ (u : Fin P) (v : Fin S) (y : Vec p b),
      F (embed hn u v y) = embed hn u v (a • y)) :
    F = a • 1 := by
  have hsurj : Function.Surjective
      (fun q : (Fin P × Fin b) × Fin S =>
        Fin.cast hn (AdaptiveNativeDigitOrdinal.idx q.1.1 q.1.2 q.2)) := by
    intro k
    obtain ⟨q, hq⟩ := AdaptiveNativeDigitOrdinal.idx_surjective (Fin.cast hn.symm k)
    have hq' : AdaptiveNativeDigitOrdinal.idx q.1.1 q.1.2 q.2 = Fin.cast hn.symm k := hq
    exact ⟨q, by dsimp only; rw [hq']; simp⟩
  have hpoint : ∀ (k : Fin N) (z : ZMod p), F (Pi.single k z) = a • Pi.single k z := by
    intro k z
    obtain ⟨q, hk0⟩ := hsurj k
    obtain ⟨⟨u, i⟩, v⟩ := q
    have hk : Fin.cast hn (AdaptiveNativeDigitOrdinal.idx u i v) = k := hk0
    have h1 : (Pi.single k z : Vec p N) = embed hn u v (Pi.single i z : Vec p b) := by
      rw [embed_single]
      unfold column
      rw [hk]
    have h2 : a • (Pi.single k z : Vec p N) =
        embed hn u v (a • (Pi.single i z : Vec p b)) := by
      rw [smul_single_a, smul_single_a, embed_single]
      unfold column
      rw [hk]
    rw [h1, h u v (Pi.single i z : Vec p b), ← h2, h1]
  apply LinearMap.ext
  intro x
  have hxsum : (∑ k, Pi.single k (x k)) = x := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hx : x = ∑ k, Pi.single k (x k) := hxsum.symm
  calc F x = ∑ k, F (Pi.single k (x k)) := by rw [hx]; simp [map_sum]
    _ = ∑ k, a • Pi.single k (x k) := Finset.sum_congr rfl fun k _ => hpoint k (x k)
    _ = a • ∑ k, Pi.single k (x k) := (Finset.smul_sum).symm
    _ = a • x := by rw [← hx]
    _ = (a • 1 : Module.End (ZMod p) (Vec p N)) x := by simp

#print axioms embed_single
#print axioms end_eq_smul_one_of_embed

end
end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
