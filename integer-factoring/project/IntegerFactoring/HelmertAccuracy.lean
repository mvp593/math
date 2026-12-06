/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicLogAccuracy
import IntegerFactoring.HelmertProjection
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace IntegerFactoring

open scoped BigOperators

theorem dyadic_mul_recip_pow_add (bits extra : Nat) :
    (2 : ℝ) ^ bits * (1 / (2 : ℝ) ^ (bits + extra)) = 1 / (2 : ℝ) ^ extra := by
  calc
    _ = ((2 : ℝ) ^ bits * 1) / ((2 : ℝ) ^ bits * (2 : ℝ) ^ extra) := by
      rw [pow_add, mul_one_div, mul_one]
    _ = _ := mul_div_mul_left _ _ (by positivity)

noncomputable def realHelmertCoordinate (logs : Nat → ℝ) (k : Nat) : ℝ :=
  ((∑ j ∈ Finset.range k, logs j) - (k : ℝ) * logs k) /
    Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))

theorem realHelmertCoordinate_translate (logs : Nat → ℝ) (k : Nat) (shift : ℝ) :
    realHelmertCoordinate (fun j => logs j + shift) k = realHelmertCoordinate logs k := by
  unfold realHelmertCoordinate
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  ring

/-- Passing from normalized to physical distances adds the same log-width
to each of the logarithms, and the Helmert coordinate cancels that term. -/
theorem realHelmertCoordinate_log_scale (width : ℝ) (hw : 0 < width) (mark : ℝ)
    (roots : Nat → ℝ) (k : Nat) (hne : ∀ j ≤ k, mark / width - roots j ≠ 0) :
    realHelmertCoordinate (fun j => Real.log |mark - width * roots j|) k =
      realHelmertCoordinate (fun j => Real.log |mark / width - roots j|) k := by
  let normalized (j : Nat) := Real.log |mark / width - roots j|
  have he (j : Nat) (hj : j ≤ k) :
      Real.log |mark - width * roots j| = normalized j + Real.log width := by
    have hscale : mark - width * roots j = width * (mark / width - roots j) := by
      rw [mul_sub, mul_comm width (mark / width), div_mul_cancel₀ _ hw.ne']
    rw [hscale, abs_mul, abs_of_pos hw, Real.log_mul hw.ne' (abs_pos.mpr (hne j hj)).ne']
    exact add_comm _ _
  have hsum : (∑ j ∈ Finset.range k, Real.log |mark - width * roots j|) =
      ∑ j ∈ Finset.range k, (normalized j + Real.log width) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact he j (Finset.mem_range.mp hj).le
  calc
    _ = realHelmertCoordinate (fun j => normalized j + Real.log width) k := by
      simp only [realHelmertCoordinate, hsum, he k le_rfl]
    _ = _ := realHelmertCoordinate_translate normalized k (Real.log width)

/-- Each unweighted contrast uses the first `k` coordinates and the
coordinate at index `k`, with total absolute coefficient mass `2*k`. -/
theorem helmertContrast_error (k : Nat) (rounded exactLogs : Nat → ℝ) (ε : ℝ)
    (hclose : ∀ j ≤ k, |rounded j - exactLogs j| ≤ ε) :
    |((∑ j ∈ Finset.range k, rounded j) - (k : ℝ) * rounded k) -
      ((∑ j ∈ Finset.range k, exactLogs j) - (k : ℝ) * exactLogs k)| ≤ 2 * (k : ℝ) * ε := by
  have hsum : |∑ j ∈ Finset.range k, (rounded j - exactLogs j)| ≤ (k : ℝ) * ε := by
    calc
      _ ≤ ∑ j ∈ Finset.range k, |rounded j - exactLogs j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range k, ε :=
        Finset.sum_le_sum fun j hj => hclose j (Finset.mem_range.mp hj).le
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
  have hlast : |(k : ℝ) * (rounded k - exactLogs k)| ≤ (k : ℝ) * ε := by
    rw [abs_mul, abs_of_nonneg hk]
    exact mul_le_mul_of_nonneg_left (hclose k le_rfl) hk
  have hsplit :
      ((∑ j ∈ Finset.range k, rounded j) - (k : ℝ) * rounded k) -
        ((∑ j ∈ Finset.range k, exactLogs j) - (k : ℝ) * exactLogs k) =
      (∑ j ∈ Finset.range k, (rounded j - exactLogs j)) - (k : ℝ) * (rounded k - exactLogs k) := by
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsplit]
  rw [sub_eq_add_neg (∑ j ∈ Finset.range k, (rounded j - exactLogs j))]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg]
  linarith only [hsum, hlast]

theorem realHelmertCoordinate_abs_le (logs : Nat → ℝ) (k : Nat) (hk : 0 < k) {B : ℝ}
    (hB : 0 ≤ B) (hlogs : ∀ j ≤ k, |logs j| ≤ B) :
    |realHelmertCoordinate logs k| ≤ 2 * B := by
  let u := (∑ j ∈ Finset.range k, logs j) - (k : ℝ) * logs k
  have hu : |u| ≤ 2 * (k : ℝ) * B := by
    have h := helmertContrast_error k (fun _ => 0) logs B (fun j hj => by
      simpa only [zero_sub, abs_neg] using hlogs j hj)
    dsimp only [u]
    rw [abs_sub_comm]
    simpa using h
  let d := Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hd : 0 < d := Real.sqrt_pos.mpr (by positivity)
  have hkd : (k : ℝ) ≤ d := Real.le_sqrt_of_sq_le (by nlinarith only [hk'])
  change |u / d| ≤ 2 * B
  rw [abs_div, abs_of_pos hd]
  apply (div_le_iff₀ hd).mpr
  calc
    _ ≤ 2 * (k : ℝ) * B := hu
    _ = (2 * B) * (k : ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hkd (by positivity)

/-- The computed coefficient lies less than one dyadic unit below
the real Helmert coefficient. -/
theorem helmertWeight_error (k bits : ℕ) (hk : 0 < k) :
    let w := (helmertWeight k bits : ℝ) / (2 : ℝ) ^ bits
    let c := 1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
    w ≤ c ∧ c - w < 1 / (2 : ℝ) ^ bits := by
  let m := (helmertWeight k bits : ℝ)
  let s := (2 : ℝ) ^ bits
  let A := (k : ℝ) * ((k : ℝ) + 1)
  let d := Real.sqrt A
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hs : 0 < s := by positivity
  have hm : 0 ≤ m := by positivity
  have hA : 0 < A := by dsimp [A]; positivity
  have hd : 0 < d := Real.sqrt_pos.mpr hA
  have hsquare : d ^ 2 = A := Real.sq_sqrt hA.le
  obtain ⟨hfloor, hceil⟩ := helmertWeight_spec k bits hk
  change k * (k + 1) * (helmertWeight k bits * helmertWeight k bits) ≤ (2 ^ bits) * (2 ^ bits) at hfloor
  change (2 ^ bits) * (2 ^ bits) <
    k * (k + 1) * ((helmertWeight k bits + 1) * (helmertWeight k bits + 1)) at hceil
  have hfloor' : A * (m * m) ≤ s * s := by dsimp [A, m, s]; exact_mod_cast hfloor
  have hceil' : s * s < A * ((m + 1) * (m + 1)) := by dsimp [A, m, s]; exact_mod_cast hceil
  have hlo : m * d ≤ s := by
    apply (sq_le_sq₀ (mul_nonneg hm hd.le) hs.le).mp
    rw [mul_pow, hsquare]
    nlinarith only [hfloor']
  have hhi : s < (m + 1) * d := by
    apply (sq_lt_sq₀ hs.le (mul_nonneg (by linarith) hd.le)).mp
    rw [mul_pow, hsquare]
    nlinarith only [hceil']
  change m / s ≤ 1 / d ∧ 1 / d - m / s < 1 / s
  refine ⟨(div_le_div_iff₀ hs hd).mpr (by simpa using hlo), ?_⟩
  apply sub_lt_iff_lt_add.mpr
  rw [← add_div, add_comm (1 : ℝ)]
  exact (div_lt_div_iff₀ hd hs).mpr (by simpa using hhi)

/-- Bound the errors from the input contrast, the coefficient, and rounding
the product to the input scale. -/
theorem helmertProjectEntry_error (k logBits coefficientBits : Nat) (hk : 0 < k)
    (value : Int) (u ε B : ℝ)
    (hcontrast : |(value : ℝ) / (2 : ℝ) ^ logBits - u| ≤ ε) (hbound : |u| ≤ B) :
    let c := 1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
    |(helmertProjectEntry value (helmertWeight k coefficientBits) coefficientBits : ℝ) /
        (2 : ℝ) ^ logBits - u * c| ≤
      1 / (2 * (2 : ℝ) ^ logBits) + ε * c + B / (2 : ℝ) ^ coefficientBits := by
  dsimp only
  let P := (2 : ℝ) ^ logBits
  let S := (2 : ℝ) ^ coefficientBits
  let w := (helmertWeight k coefficientBits : ℝ) / S
  let c := 1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
  let z := (value : ℝ) / P
  let t := (helmertProjectEntry value (helmertWeight k coefficientBits) coefficientBits : ℝ)
  have hP : 0 < P := by dsimp [P]; positivity
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hε : 0 ≤ ε := (abs_nonneg _).trans hcontrast
  have ⟨hwc, hc⟩ : w ≤ c ∧ c - w < 1 / S := helmertWeight_error k coefficientBits hk
  have hr : |(value : ℝ) * w - t| ≤ 1 / 2 := by
    have h := roundDyadic_error (value * Int.ofNat (helmertWeight k coefficientBits))
      (2 ^ coefficientBits) 0 (Nat.two_pow_pos _)
    simpa only [Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, Nat.cast_pow, Nat.cast_ofNat, pow_zero,
      div_one, mul_one, w, S, t, helmertProjectEntry, mul_div_assoc] using h
  have hr' : |t / P - z * w| ≤ 1 / (2 * P) := by
    have hdiff : t / P - z * w = (t - (value : ℝ) * w) / P := by
      dsimp [z]
      rw [sub_div]
      ring
    rw [hdiff, abs_div, abs_of_pos hP, abs_sub_comm]
    refine (div_le_div_of_nonneg_right hr hP.le).trans_eq ?_
    rw [div_div]
  have ha : |z * w - u * c| ≤ ε * c + B / S := by
    calc
      |z * w - u * c| = |(z - u) * w + u * (w - c)| := by congr 1; ring
      _ ≤ |(z - u) * w| + |u * (w - c)| := abs_add_le _ _
      _ = |z - u| * w + |u| * (c - w) := by
        rw [abs_mul, abs_mul, abs_of_nonneg hw, abs_sub_comm w c, abs_of_nonneg (sub_nonneg.mpr hwc)]
      _ ≤ ε * c + B / S := by
        have hproduct : B * (1 / S) = B / S := by ring
        rw [← hproduct]
        exact add_le_add
          ((mul_le_mul_of_nonneg_right hcontrast hw).trans (mul_le_mul_of_nonneg_left hwc hε))
          (mul_le_mul hbound hc.le (sub_nonneg.mpr hwc) ((abs_nonneg _).trans hbound))
  change |t / P - u * c| ≤ 1 / (2 * P) + ε * c + B / S
  calc
    |t / P - u * c| = |(t / P - z * w) + (z * w - u * c)| := by congr 1; ring
    _ ≤ _ := (abs_add_le _ _).trans (by linarith only [hr', ha])

private theorem intPrefix_div_eq_sum (xs : List Int) (k : Nat) (scale : ℝ) :
    ((xs.take k).sum : ℝ) / scale =
      ∑ j ∈ Finset.range k, (xs[j]?.getD 0 : ℝ) / scale := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    cases xs with
    | nil => simp
    | cons x xs =>
      rw [List.take_succ_cons, List.sum_cons, Int.cast_add, add_div, Finset.sum_range_succ', ih]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some]
      exact add_comm _ _

/-- The actual projected list entry approximates the exact Helmert
coordinate with the combined input, coefficient, and rounding error. -/
theorem projectHelmert_getElem?_error (cts : List Int) (logBits coefficientBits j : Nat)
    (hj : j + 1 < cts.length) (logs : Nat → ℝ) (ε B : ℝ)
    (hclose : ∀ l ≤ j + 1, |(cts[l]?.getD 0 : ℝ) / (2 : ℝ) ^ logBits - logs l| ≤ ε)
    (hbound : ∀ l ≤ j + 1, |logs l| ≤ B) :
    let k := j + 1
    let c := 1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
    ∃ y : Int,
      (projectHelmert (helmertWeightsFrom 1 coefficientBits (cts.length - 1)) cts coefficientBits)[j]? = some y ∧
      |(y : ℝ) / (2 : ℝ) ^ logBits - realHelmertCoordinate logs k| ≤
        1 / (2 * (2 : ℝ) ^ logBits) + (2 * (k : ℝ) * ε) * c +
          (2 * (k : ℝ) * B) / (2 : ℝ) ^ coefficientBits := by
  intro k c
  let P := (2 : ℝ) ^ logBits
  let rounded (l : Nat) := (cts[l]?.getD 0 : ℝ) / P
  let value := (cts.take k).sum - Int.ofNat k * cts[k]
  let u := (∑ l ∈ Finset.range k, logs l) - (k : ℝ) * logs k
  have hentry : cts[k]? = some cts[k] := List.getElem?_eq_getElem (by exact hj)
  have hv : (value : ℝ) / P =
      (∑ l ∈ Finset.range k, rounded l) - (k : ℝ) * rounded k := by
    unfold value rounded
    rw [Int.cast_sub, Int.cast_mul, Int.ofNat_eq_natCast, Int.cast_natCast, sub_div,
      intPrefix_div_eq_sum, hentry, Option.getD_some, mul_div_assoc]
  have hc : |(value : ℝ) / P - u| ≤ 2 * (k : ℝ) * ε := by
    rw [hv]
    exact helmertContrast_error k rounded logs ε hclose
  have hu : |u| ≤ 2 * (k : ℝ) * B := by
    have h := helmertContrast_error k (fun _ => 0) logs B (fun l hl => by
      simpa only [zero_sub, abs_neg] using hbound l hl)
    dsimp only [u]
    rw [abs_sub_comm]
    simpa using h
  refine ⟨helmertProjectEntry value (helmertWeight k coefficientBits) coefficientBits,
    projectHelmert_getElem? cts coefficientBits j hj, ?_⟩
  have he := helmertProjectEntry_error k logBits coefficientBits (Nat.succ_pos j)
    value u (2 * (k : ℝ) * ε) (2 * (k : ℝ) * B) hc hu
  have hreal : realHelmertCoordinate logs k = u * c := by
    change u / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)) = u * (1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1)))
    rw [mul_one_div]
  rw [hreal]
  exact he

/-- Each term in the projection error fits in one quarter of the requested
tolerance with these log and weight precisions. -/
theorem helmertProjection_dyadic_budget (p degreeBits heightBits k : Nat) (hk : 0 < k)
    {ε B : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / (2 : ℝ) ^ (p + 3))
    (hB0 : 0 ≤ B) (hB : B ≤ (2 : ℝ) ^ heightBits)
    (hdegree : (k : ℝ) ≤ (2 : ℝ) ^ degreeBits) :
    let c := 1 / Real.sqrt ((k : ℝ) * ((k : ℝ) + 1))
    1 / (2 * (2 : ℝ) ^ (p + 4)) + (2 * (k : ℝ) * ε) * c +
      (2 * (k : ℝ) * B) / (2 : ℝ) ^ (p + 3 + degreeBits + heightBits) ≤
        1 / (2 : ℝ) ^ p := by
  intro c
  let δ := 1 / (2 : ℝ) ^ p
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hquarter : 1 / (2 : ℝ) ^ (p + 2) = δ / 4 := by
    rw [pow_add, div_mul_eq_div_div]
    norm_num [δ]
  have hround : 1 / (2 * (2 : ℝ) ^ (p + 4)) ≤ δ / 4 := by
    rw [← hquarter, ← pow_succ' (a := (2 : ℝ))]
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)
  let a : ℝ := k
  let root := Real.sqrt (a * (a + 1))
  have ha : 0 < a := by
    change (0 : ℝ) < (k : ℝ)
    exact_mod_cast hk
  have hr : 0 < root := Real.sqrt_pos.mpr (by positivity)
  have har : a ≤ root := Real.le_sqrt_of_sq_le (by nlinarith only [ha])
  have hcoord : (2 * (k : ℝ)) * c ≤ 2 := by
    change (2 * a) * (1 / root) ≤ 2
    rw [mul_one_div]
    exact (div_le_iff₀ hr).mpr (by linarith only [har])
  have hlog : (2 * (k : ℝ) * ε) * c ≤ δ / 4 := by
    calc
      _ = ((2 * (k : ℝ)) * c) * ε := by ring
      _ ≤ 2 * ε := mul_le_mul_of_nonneg_right hcoord hε0
      _ ≤ 2 * (1 / (2 : ℝ) ^ (p + 3)) := mul_le_mul_of_nonneg_left hε (by norm_num)
      _ = δ / 4 := by
        have he : 1 + (p + 2) = p + 3 := by omega
        simpa only [pow_one, he] using (dyadic_mul_recip_pow_add 1 (p + 2)).trans hquarter
  have hweight : (2 * (k : ℝ) * B) / (2 : ℝ) ^ (p + 3 + degreeBits + heightBits) ≤ δ / 4 := by
    have hmass : 2 * (k : ℝ) * B ≤ (2 : ℝ) ^ (1 + degreeBits + heightBits) := by
      simpa only [pow_add, pow_one] using
        mul_le_mul (mul_le_mul_of_nonneg_left hdegree (by norm_num : (0 : ℝ) ≤ 2)) hB hB0 (by positivity)
    refine (div_le_div_of_nonneg_right hmass (by positivity)).trans_eq ?_
    rw [show p + 3 + degreeBits + heightBits = (1 + degreeBits + heightBits) + (p + 2) by omega,
      ← mul_one_div, dyadic_mul_recip_pow_add, hquarter]
  change _ ≤ δ
  linarith only [hround, hlog, hweight, hδ]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
