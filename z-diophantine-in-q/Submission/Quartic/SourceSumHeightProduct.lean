/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceSumHeightFinite

/-! One integer absorbs the local loss factors at every finite place. -/
namespace Quartic

open ZInQ.Mult
open scoped BigOperators

def sourceSumHeightLoss {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (n : ι → ℤ) (i : ι) : ℤ :=
  ∏ J ∈ s.powerset.filter (i ∈ ·), sourceSumIndexNumerator J n

lemma sourceSumHeightLoss_pos {ι : Type*} [DecidableEq ι]
    {s : Finset ι} {n : ι → ℤ} (i : ι) (hn : ∀ j ∈ s, n j ≠ 0) :
    0 < sourceSumHeightLoss s n i := by
  apply Finset.prod_pos
  intro J hJ
  obtain ⟨hsub, hi⟩ := Finset.mem_filter.mp hJ
  exact sourceSumIndexNumerator_pos ⟨i, hi⟩ fun j hj => hn j (Finset.mem_powerset.mp hsub hj)

lemma sourceSumIndexNumerator_dvd_loss {ι : Type*} [DecidableEq ι]
    {s J : Finset ι} (n : ι → ℤ) {i : ι} (hJ : J ⊆ s) (hi : i ∈ J) :
    sourceSumIndexNumerator J n ∣ sourceSumHeightLoss s n i :=
  Finset.dvd_prod_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hJ, hi⟩)

lemma sourceSumIndexNumerator_le_loss_order {ι K : Type*} [DecidableEq ι]
    [Field K] [CharZero K] (v : AddValuation K (WithTop ℤ))
    {s J : Finset ι} {n : ι → ℤ} {i : ι} (hJ : J ⊆ s) (hi : i ∈ J)
    (hn : ∀ j ∈ s, n j ≠ 0) :
    (v (sourceSumIndexNumerator J n : K)).untopD 0 ≤
      sourceFiniteHeightOrder v ((sourceSumHeightLoss s n i : K)⁻¹) := by
  let C := sourceSumHeightLoss s n i
  let c := sourceSumIndexNumerator J n
  have hc : (c : K) ≠ 0 := Int.cast_ne_zero.mpr
    (sourceSumIndexNumerator_pos ⟨i, hi⟩ (fun j hj => hn j (hJ hj))).ne'
  have hC : (C : K) ≠ 0 := Int.cast_ne_zero.mpr (sourceSumHeightLoss_pos i hn).ne'
  obtain ⟨a, ha⟩ := val_eq_coe (v := v) hc
  obtain ⟨d, hd⟩ : c ∣ C := sourceSumIndexNumerator_dvd_loss n hJ hi
  have hd₀ : (d : K) ≠ 0 := by
    intro h
    apply hC
    rw [hd, Int.cast_mul, h, mul_zero]
  obtain ⟨b, hb⟩ := val_eq_coe (v := v) hd₀
  have hCb : v (C : K) = (a+b : ℤ) := by
    rw [hd, Int.cast_mul, val_mul_coe ha hb]
  have hb₀ := (vge_iff_of_eq hb).mp (vge_intCast d)
  change (v (c : K)).untopD 0 ≤ sourceFiniteHeightOrder v ((C : K)⁻¹)
  have hInv : v ((C : K)⁻¹) = (-(a+b) : ℤ) := by
    have h1 : v (1 : K) = (0 : ℤ) := v.map_one
    simpa only [one_div, zero_sub] using val_div_coe h1 hCb
  simp only [sourceFiniteHeightOrder, ha, hInv, WithTop.untopD_coe, neg_neg]
  omega

lemma sourceSumIndexNumerator_le {ι : Type*} [DecidableEq ι]
    (J : Finset ι) (n : ι → ℤ) {B : ℤ} (_hB : 0 ≤ B)
    (hn : ∀ j ∈ J, |n j| ≤ B) :
    sourceSumIndexNumerator J n ≤ (J.card : ℤ) * B^(2*(J.card-1)) := by
  unfold sourceSumIndexNumerator
  calc
    _ ≤ ∑ _j ∈ J, B^(2*(J.card-1)) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [pow_mul, ← Finset.card_erase_of_mem hj, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun k _ => sq_nonneg _) fun k hk => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hn k (Finset.mem_of_mem_erase hk)) _
    _ = _ := by simp

/-- For four summands the subset product is at most `864 B^24`.
Only the counts and cardinalities of subsets are evaluated by `decide`. -/
theorem sourceSumHeightLoss_fin4_le (n : Fin 4 → ℤ) (i : Fin 4) {B : ℤ}
    (hB : 0 ≤ B) (hn : ∀ j, |n j| ≤ B) :
    sourceSumHeightLoss Finset.univ n i ≤ 864 * B^24 := by
  let S := (Finset.univ : Finset (Fin 4)).powerset.filter (i ∈ ·)
  have hp : (∏ J ∈ S, J.card) = 864 := by fin_cases i <;> decide
  have hs : (∑ J ∈ S, 2*(J.card-1)) = 24 := by fin_cases i <;> decide
  calc
    sourceSumHeightLoss Finset.univ n i ≤ ∏ J ∈ S, (J.card : ℤ) * B^(2*(J.card-1)) :=
      Finset.prod_le_prod₀ (fun _ _ => Finset.sum_nonneg fun _ _ =>
          Finset.prod_nonneg fun k _ => sq_nonneg (n k))
        (fun J _ => sourceSumIndexNumerator_le J n hB fun j _ => hn j)
    _ = 864 * B^24 := by
      rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hs, ← Nat.cast_prod, hp]
      rfl

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
