/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotCompile
namespace AdaptiveTape.NativeSite.AstraMint.StrokeOpCount
open NativeSite.AstraMint
open OAI.Computability.NearSquareRoot Interchange
open AdaptiveTape
open OAI.Computability.NearSquareRoot.Interchange.StageScript
open OAI.Computability.NearSquareRoot.Interchange.StageLedger
open OAI.Computability.NearSquareRoot.Interchange.StageRoute
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {p k : ℕ}
/-- Letter-rectangle keys: `card ≤ k·2^k` (each key is a differing
position, a prefix, and a bit; charged crudely). -/
theorem card_letterKey_le : Fintype.card (LetterRectangles.Key k) ≤ k * 2 ^ k := by
  have h : Fintype.card (LetterRectangles.Key k) = ∑ i : Fin k, 2 ^ (i.val + 1) := by
    simp only [LetterRectangles.Key, Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
    congr 1
    funext i
    simp [Finset.prod_const, Finset.card_univ, pow_succ]
  rw [h]
  calc ∑ i : Fin k, 2 ^ (i.val + 1) ≤ ∑ _i : Fin k, 2 ^ k := by
        apply Finset.sum_le_sum
        intro i _
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
    _ = k * 2 ^ k := by simp

/-- Inner Hamming rectangle-key cardinality, by sigma/pi counting. -/
theorem card_innerKey_le (hp : 0 < p) :
    Fintype.card (FarRectangles.Key (2 * p - 1) p k hp)
      ≤ (2 * p - 1).choose p * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p)) := by
  have hcard : Fintype.card (FarRectangles.Key (2 * p - 1) p k hp)
      = ∑ s : FarRectangles.Support (2 * p - 1) p,
          (2 ^ k) ^ 2 * (Fintype.card (LetterRectangles.Key k)) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p) := by
    have h1 : Fintype.card (FarRectangles.Key (2 * p - 1) p k hp)
        = ∑ s : FarRectangles.Support (2 * p - 1) p,
            (2 ^ k) ^ 2 * (∏ _i : s.val.erase (FarRectangles.anchor hp s), Fintype.card (LetterRectangles.Key k))
              * ∏ _i : {i : Fin (2 * p - 1) // i ∉ s.val}, Fintype.card (LetterRectangles.Letter k) := by
      simp only [FarRectangles.Key, LetterRectangles.Letter, Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
      congr 1
      funext s
      have herase : Fintype.card (s.val.erase (FarRectangles.anchor hp s)) = p - 1 := by
        rw [Fintype.card_coe, Finset.card_erase_of_mem (FarRectangles.anchor hp s).property, s.property]
      have hcompl : Fintype.card {i : Fin (2 * p - 1) // i ∉ s.val} = 2 * p - 1 - p := by
        rw [Fintype.card_subtype_compl, Fintype.card_coe, s.property, Fintype.card_fin]
      have hL : Fintype.card (LetterRectangles.Letter k) = 2 ^ k := by
        simp [LetterRectangles.Letter, Fintype.card_pi, Fintype.card_fin]
      simp only [Finset.prod_const, Finset.card_univ, herase, hcompl, Fintype.card_fin]
      ring
    rw [h1]
    congr 1
    funext s
    have herase : Fintype.card (s.val.erase (FarRectangles.anchor hp s)) = p - 1 := by
      rw [Fintype.card_coe, Finset.card_erase_of_mem (FarRectangles.anchor hp s).property, s.property]
    have hcompl : Fintype.card {i : Fin (2 * p - 1) // i ∉ s.val} = 2 * p - 1 - p := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, s.property, Fintype.card_fin]
    have hL : Fintype.card (LetterRectangles.Letter k) = 2 ^ k := by
      simp [LetterRectangles.Letter, Fintype.card_pi, Fintype.card_fin]
    rw [Finset.prod_const, Finset.card_univ, herase, Finset.prod_const, Finset.card_univ, hcompl, hL]
  rw [hcard]
  calc ∑ _s : FarRectangles.Support (2 * p - 1) p,
          (2 ^ k) ^ 2 * (Fintype.card (LetterRectangles.Key k)) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p)
      ≤ ∑ _s : FarRectangles.Support (2 * p - 1) p,
          (2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p) := by
        apply Finset.sum_le_sum
        intro s _
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left card_letterKey_le _))
    _ = ((2 * p - 1).choose p) * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p)) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [FarRectangles.Support, Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul]

/-- **Rectangle-key cardinality bound.**  Every Hamming rectangle key is
counted directly from its sigma/pi structure: a support of size `p`, an
inner key on each active coordinate, and a common word off the support.
No nonemptiness of rectangle sides is assumed. -/
theorem card_key_le (hp : 0 < p) :
    Fintype.card (HammingRectangleKey p k hp)
      ≤ (2 * p - 1).choose p * ((2 * p - 1).choose p * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))) ^ p
          * ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p) := by
  have h1 : Fintype.card (HammingRectangleKey p k hp)
      = ∑ s : {s : Finset (Fin (2 * p - 1)) // s.card = p},
          (∏ _i : s.val, Fintype.card (FarRectangles.Key (2 * p - 1) p k hp))
            * ∏ _i : {i : Fin (2 * p - 1) // i ∉ s.val}, Fintype.card (FarRectangles.Word (2 * p - 1) k) := by
    simp only [HammingRectangleKey, FarRectangles.LabelKey, OuterRectangles.Key, Fintype.card_sigma, Fintype.card_prod, Fintype.card_pi]
  rw [h1]
  have hterm : ∀ s : {s : Finset (Fin (2 * p - 1)) // s.card = p},
      (∏ _i : s.val, Fintype.card (FarRectangles.Key (2 * p - 1) p k hp))
        * ∏ _i : {i : Fin (2 * p - 1) // i ∉ s.val}, Fintype.card (FarRectangles.Word (2 * p - 1) k)
      ≤ ((2 * p - 1).choose p * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))) ^ p
          * ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p) := by
    intro s
    have hcompl : Fintype.card {i : Fin (2 * p - 1) // i ∉ s.val} = 2 * p - 1 - p := by
      rw [Fintype.card_subtype_compl, Fintype.card_coe, s.property, Fintype.card_fin]
    have hW : Fintype.card (FarRectangles.Word (2 * p - 1) k) = (2 ^ k) ^ (2 * p - 1) := by
      simp [FarRectangles.Word, LetterRectangles.Letter, Fintype.card_pi, Fintype.card_fin]
    calc (∏ _i : s.val, Fintype.card (FarRectangles.Key (2 * p - 1) p k hp))
          * ∏ _i : {i : Fin (2 * p - 1) // i ∉ s.val}, Fintype.card (FarRectangles.Word (2 * p - 1) k)
        ≤ (∏ _i : s.val, (2 * p - 1).choose p * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p)))
          * ∏ _i : {i : Fin (2 * p - 1) // i ∉ s.val}, (2 ^ k) ^ (2 * p - 1) := by
          apply Nat.mul_le_mul
          · exact Finset.prod_le_prod (fun i _ => card_innerKey_le hp)
          · rw [hW]
      _ = ((2 * p - 1).choose p * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))) ^ p
          * ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, s.property, Finset.prod_const, Finset.card_univ, hcompl]
  calc ∑ s, _ ≤ ∑ _s : {s : Finset (Fin (2 * p - 1)) // s.card = p},
          ((2 * p - 1).choose p * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))) ^ p
          * ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p) := Finset.sum_le_sum (fun s _ => hterm s)
    _ = (2 * p - 1).choose p * ((2 * p - 1).choose p * ((2 ^ k) ^ 2 * (k * 2 ^ k) ^ (p - 1) * (2 ^ k) ^ (2 * p - 1 - p))) ^ p
          * ((2 ^ k) ^ (2 * p - 1)) ^ (2 * p - 1 - p) := by
        rw [Finset.sum_const, Finset.card_univ]
        simp [Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul, mul_assoc]

#print axioms card_key_le
end
end AdaptiveTape.NativeSite.AstraMint.StrokeOpCount
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
