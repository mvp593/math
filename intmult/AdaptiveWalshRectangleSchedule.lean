/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectanglePieceUpdate
import AdaptiveWalshFreeCharts

/-! # Formula schedule for the generated Walsh rectangles -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open Filter
open scoped Classical

private theorem walsh_schedule_listSum_eq_filter {α A : Type*} [Fintype α]
    [AddCommMonoid A] (l : List α) (hn : l.Nodup) (p : α → Prop)
    [DecidablePred p] (hm : ∀ x, x ∈ l ↔ p x) (f : α → A) :
    (l.map f).sum = ∑ x, if p x then f x else 0 := by
  let s : Finset α := ⟨l, Multiset.coe_nodup.mpr hn⟩
  have hs : s = Finset.univ.filter p := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hm x
  calc
    _ = ∑ x ∈ s, f x := by
      dsimp only [s]
      rw [Finset.sum_mk, Multiset.map_coe, Multiset.sum_coe]
    _ = _ := by rw [hs, Finset.sum_filter]

/-- Sum of stored numerator/denominator bit widths for the complete
descriptor table. -/
def walshRectangleDescriptorCoefficientBits (k : ℕ) : ℕ :=
  ((walshRectangleDescriptorFilm k).map fun d =>
    d.2.1.2.length + d.2.2.length + 1).sum

theorem walshRectangleDescriptorCoefficientBits_eq (k : ℕ) :
    walshRectangleDescriptorCoefficientBits k =
      (walshRectangleSchedule k).length *
        (2 * walshRectangleWordWidth (walshHalfLabels k) + 1) := by
  unfold walshRectangleDescriptorCoefficientBits
  rw [walshRectangleDescriptorFilm, List.map_map]
  simp only [Function.comp_def]
  rw [show (walshRectangleSchedule k).map
      (fun r => (walshRectangleAtCoefficientWord k r).1.2.length +
        (walshRectangleAtCoefficientWord k r).2.length + 1) =
      (walshRectangleSchedule k).map
        (fun _ => 2 * walshRectangleWordWidth (walshHalfLabels k) + 1) by
      apply List.map_congr_left
      intro r hr
      exact walshRectangleAtCoefficientWord_width k r]
  simp

theorem walshRectangleDescriptorCoefficientBits_eventual (k : ℕ) :
    ∀ᶠ k : ℕ in atTop,
      walshRectangleDescriptorCoefficientBits k ≤
        (walshRectangleSchedule k).length * (k+1) := by
  filter_upwards [walshRectangleCoefficientWidth_fits] with k hk
  rw [walshRectangleDescriptorCoefficientBits_eq]
  exact Nat.mul_le_mul_left _ hk

/-- Endpoint filtering turns the global descriptor table into the actual
pairwise formula. Its weights sum to the identity kernel. -/
def walshRectangleRouteSchedule (k : ℕ)
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    List (WalshRectangleAt k) :=
  (walshChargedRoutes v w).map Sum.inl ++ (walshFreeRoutes v w).map Sum.inr

theorem walshRectangleRouteSchedule_cover {k : ℕ}
    (v w : BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    ((walshRectangleRouteSchedule k v w).map (walshRectangleAtWeight k)).sum =
      if v = w then 1 else 0 := by
  let m := walshHalfLabels k
  rw [walshRectangleRouteSchedule, List.map_append, List.map_map,
    List.map_map, List.sum_append]
  change ((walshChargedRoutes v w).map (fun c => walshRectangleWeight m c.1)).sum +
    ((walshFreeRoutes v w).map (fun f =>
      walshFreeRectangleWeight m (bitCutDistance f.val.1))).sum = _
  change walshGeneratedRoutingEntry v w = _
  exact walshGeneratedRoutingEntry_eq v w

theorem walshRectangleSchedule_length_le (k : ℕ) :
    (walshRectangleSchedule k).length ≤
      2 ^ (2 * walshHalfLabels k) * (2 ^ walshAlphabetExponent k) ^
          walshHalfLabels k +
        (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) *
          (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
  rw [walshRectangleSchedule, List.length_append, List.length_map, List.length_map]
  exact Nat.add_le_add (walshChargedRectangles_length_le _ _ _)
    (walshFreeRectangles_length_le _ _)

/-- The full descriptor table is smaller than twice the selected Walsh
batch. Its storage overhead is therefore subpower in the address width. -/
theorem walshRectangleSchedule_length_le_twiceBatch (k : ℕ) :
    (walshRectangleSchedule k).length ≤ 2 * walshBatchWidth k := by
  let e := walshQueryExponent k
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  have he : 1 ≤ e := Nat.two_pow_pos _
  have hm : 1 ≤ m ∧ m ≤ e := by
    constructor
    · exact le_max_left _ _
    · exact (walshHalfLabels_bounds k).1
  have hb : b ≤ e + 4 := by
    have h := (walshLabelAlphabet_bounds k).2
    change 2 * walshHalfLabels k * walshAlphabetExponent k ≤
      6 * walshHalfLabels k + 2 * (walshQueryExponent k + 1) at h
    by_contra hnot
    have hbe : walshQueryExponent k + 5 ≤ walshAlphabetExponent k := by omega
    have hprod := Nat.mul_le_mul_left (walshHalfLabels k) hbe
    nlinarith [h, hprod, hm.1, he]
  have hbpow : b + 1 ≤ 2^(e+2) := by
    have hs : ∀ z, 1 ≤ z → z + 5 ≤ 2^(z+2) := by
      intro z
      induction z with
      | zero => intro hz; omega
      | succ z ih =>
        intro hz
        by_cases hz0 : z = 0
        · subst z
          norm_num
        · have hp := ih (by omega)
          rw [pow_succ]
          omega
    have hs := hs e he
    omega
  have shiftEq : walshShiftCount k = 2^(6*(e+1)^2) := by
    dsimp [walshShiftCount, walshShiftMoment, walshShiftDegree, e]
    rw [walshQueryCount_clog, ← pow_mul]
    congr 1
    ring
  have freeFactor : (b+1)^(2*m) ≤ walshShiftCount k := by
    rw [shiftEq]
    calc
      _ ≤ (2^(e+2))^(2*e) := by
        exact (Nat.pow_le_pow_left hbpow _).trans
          (Nat.pow_le_pow_right (by positivity : 0 < 2^(e+2))
            (Nat.mul_le_mul_left 2 hm.2))
      _ = 2^((e+2)*(2*e)) := by rw [← pow_mul]
      _ ≤ 2^(6*(e+1)^2) := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith
  have chargedFactor : 2^(2*m) * (2^b)^m ≤ (2^b)^(2*m) := by
    have hb2 : 2 ≤ b := by
      dsimp only [b, walshAlphabetExponent]
      exact Nat.le_add_right _ _
    have hbase : 2^2 ≤ 2^b := Nat.pow_le_pow_right (by decide) hb2
    have hpow := Nat.pow_le_pow_left hbase m
    have hpow' : 2^(2*m) ≤ (2^b)^m := by
      simpa only [← pow_mul] using hpow
    calc
      _ ≤ (2^b)^m * (2^b)^m := Nat.mul_le_mul_right _ hpow'
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hbch : 2^(2*m) * (2^b)^m ≤ walshBatchWidth k := by
    calc
      _ ≤ (2^b)^(2*m) := chargedFactor
      _ ≤ walshBatchWidth k := by
        dsimp [walshBatchWidth, walshShiftCount]
        exact Nat.le_mul_of_pos_left _ (by positivity)
  have hfree : (2^b)^(2*m) * (1+b)^(2*m) ≤ walshBatchWidth k := by
    have hfactor : (1+b)^(2*m) ≤ walshShiftCount k := by
      simpa [Nat.add_comm] using freeFactor
    calc
      _ ≤ (2^b)^(2*m) * walshShiftCount k := Nat.mul_le_mul_left _ hfactor
      _ = walshBatchWidth k := by
        rw [walshBatchWidth, Nat.mul_comm]
  have hlen := walshRectangleSchedule_length_le k
  have hsum :
      2^(2*m) * (2^b)^m + (2^b)^(2*m) * (1+b)^(2*m) ≤
        2 * walshBatchWidth k := by omega
  dsimp [e, m, b] at hlen hsum ⊢
  exact hlen.trans hsum

theorem walshRectangleSchedule_length_le_batch_sq (k : ℕ) :
    (walshRectangleSchedule k).length ≤ walshBatchWidth k ^ 2 := by
  have hd : 1 ≤ walshShiftDegree k := by
    dsimp [walshShiftDegree]
    rw [walshQueryCount_clog]
    omega
  have hb : 2 ≤ walshShiftCount k := by
    unfold walshShiftCount
    have hbase := Nat.pow_le_pow_right (show 0 < 2 by decide) hd
    have hbase' : 2 ≤ 2 ^ walshShiftDegree k := by
      simpa only [pow_one] using hbase
    have hpow := Nat.pow_le_pow_right
      (by positivity : 0 < 2 ^ walshShiftDegree k)
      (show 1 ≤ walshShiftMoment k by
        simp [walshShiftMoment]
        omega)
    have hpow' : 2 ^ walshShiftDegree k ≤
        (2 ^ walshShiftDegree k) ^ walshShiftMoment k := by
      simpa only [pow_one] using hpow
    exact hbase'.trans hpow'
  have hB : 2 ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    have halpha : 1 ≤ (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
      have hpos : 0 < (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by positivity
      omega
    have hmul := Nat.mul_le_mul_left (walshShiftCount k) halpha
    have hmul' : walshShiftCount k ≤ walshShiftCount k *
        (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
      simpa only [Nat.mul_one] using hmul
    exact hb.trans hmul'
  have hlen := walshRectangleSchedule_length_le_twiceBatch k
  have h2B : 2 * walshBatchWidth k ≤ walshBatchWidth k ^ 2 := by
    have hmul := Nat.mul_le_mul_left (walshBatchWidth k) hB
    nlinarith [hmul]
  exact hlen.trans h2B

theorem walshRectangleSchedule_length_subpower (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop,
      ((walshRectangleSchedule k).length ^ d : ℝ) ≤ (k : ℝ)^ε := by
  filter_upwards [walshBatchWidth_pow_subpower (2*d) hε] with k hk
  have hpow : (walshRectangleSchedule k).length ^ d ≤ walshBatchWidth k ^ (2*d) := by
    calc
      _ ≤ (walshBatchWidth k ^ 2) ^ d :=
        Nat.pow_le_pow_left (walshRectangleSchedule_length_le_batch_sq k) _
      _ = _ := by rw [pow_mul]
  calc
    _ ≤ ((walshBatchWidth k ^ (2*d) : ℕ) : ℝ) := by exact_mod_cast hpow
    _ ≤ (k : ℝ)^ε := hk

#print axioms walshRectangleRouteSchedule_cover
#print axioms walshRectangleDescriptorFilm_correct
#print axioms walshRectangleSchedule_length_subpower

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
