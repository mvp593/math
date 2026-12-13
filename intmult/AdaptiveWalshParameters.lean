/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeROMRepairLowerSizes

/-! Integer query and label parameters for the Walsh template. -/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open InterchangeROMRepair.Sizes (primrec_clog2)
open KernelComputableAddress (primrec_pow)

/-- Dyadic rounding of the two-fifths power of the bit length of the
address width. This uses only integer logarithms and a shift. -/
def walshQueryExponent (k : ℕ) : ℕ := 2 ^ (2 * Nat.clog 2 (Nat.clog 2 (2 + k)) / 5)

/-- The odd number of template queries. -/
def walshQueryCount (k : ℕ) : ℕ := 1 + 2 ^ walshQueryExponent k

/-- Half the even label length. -/
def walshHalfLabels (k : ℕ) : ℕ :=
  let e := walshQueryExponent k
  max 1 (Nat.sqrt (e / Nat.clog 2 (2 + e)))

/-- The logarithm of the least dyadic alphabet meeting the label budget. -/
def walshAlphabetExponent (k : ℕ) : ℕ :=
  let d := walshHalfLabels k
  2 + (Nat.clog 2 (walshQueryCount k) + (d - 1)) / d

/-- Extension degree of the binary field used to generate the compact shifts. -/
def walshShiftDegree (k : ℕ) : ℕ := Nat.clog 2 (walshQueryCount k)

/-- An even moment sufficient for a bad fraction of at most `m⁻⁶`. -/
def walshShiftMoment (k : ℕ) : ℕ := 6 * walshShiftDegree k

/-- One indexed shift for each polynomial coefficient vector over the shift field. -/
def walshShiftCount (k : ℕ) : ℕ := (2 ^ walshShiftDegree k) ^ walshShiftMoment k

/-- Each label has a full copy of the compact predictor's shift rows. -/
def walshBatchWidth (k : ℕ) : ℕ :=
  walshShiftCount k * (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k)

private theorem pow_clog_two_le {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases one : x = 1
  · subst x
    decide
  · have more : 1 < x := by omega
    have pos := Nat.clog_pos (by decide : 1 < 2) more
    have lower := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) more
    calc
      2 ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x - 1 + 1) := by congr 1; omega
      _ ≤ 2 * x := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ lower.le

theorem walshQueryExponent_fifthPower (k : ℕ) :
    let x := Nat.clog 2 (2 + k)
    x ^ 2 ≤ 32 * walshQueryExponent k ^ 5 ∧ walshQueryExponent k ^ 5 ≤ 4 * x ^ 2 := by
  intro x
  let v := Nat.clog 2 x
  let f := 2 * v / 5
  have hx : 0 < x := Nat.clog_pos (by decide) (by omega)
  have ex : walshQueryExponent k ^ 5 = 2 ^ (f * 5) := by rw [show walshQueryExponent k = 2 ^ f from rfl, ← pow_mul]
  have low : x ≤ 2 ^ v := Nat.le_pow_clog (by decide) _
  have high : 2 ^ v ≤ 2 * x := pow_clog_two_le hx
  have fLower : f * 5 ≤ 2 * v := Nat.div_mul_le_self ..
  have fUpper : 2 * v ≤ f * 5 + 5 := by dsimp only [f]; omega
  rw [ex]
  constructor
  · calc
      x ^ 2 ≤ (2 ^ v) ^ 2 := Nat.pow_le_pow_left low _
      _ = 2 ^ (2 * v) := by rw [← pow_mul, Nat.mul_comm v]
      _ ≤ 2 ^ (f * 5 + 5) := Nat.pow_le_pow_right (by decide) fUpper
      _ = 32 * 2 ^ (f * 5) := by rw [pow_add, Nat.mul_comm]; rfl
  · calc
      2 ^ (f * 5) ≤ 2 ^ (2 * v) := Nat.pow_le_pow_right (by decide) fLower
      _ = (2 ^ v) ^ 2 := by rw [← pow_mul, Nat.mul_comm v]
      _ ≤ (2 * x) ^ 2 := Nat.pow_le_pow_left high _
      _ = 4 * x ^ 2 := by ring

theorem walshQueryCount_mod_two (k : ℕ) : walshQueryCount k % 2 = 1 := by
  have pos : 0 < walshQueryExponent k := Nat.two_pow_pos _
  obtain ⟨e, eq⟩ := Nat.exists_eq_succ_of_ne_zero pos.ne'
  rw [walshQueryCount, eq, pow_succ]
  omega

theorem walshQueryCount_clog (k : ℕ) : Nat.clog 2 (walshQueryCount k) = walshQueryExponent k + 1 := by
  let e := walshQueryExponent k
  have hsmall : 2 ^ e < walshQueryCount k := by
    change 2 ^ e < 1 + 2 ^ e
    omega
  have hlarge : walshQueryCount k ≤ 2 ^ (e + 1) := by
    change 1 + 2 ^ e ≤ 2 ^ (e + 1)
    rw [pow_succ]
    have := Nat.two_pow_pos e
    omega
  have hlo := (Nat.lt_clog_iff_pow_lt (by decide)).2 hsmall
  have hhi := Nat.clog_le_of_le_pow hlarge
  omega

/-- The even label length uses the square-root scale of the query exponent
divided by its bit length, with the minimum label length built in. -/
theorem walshHalfLabels_bounds (k : ℕ) :
    let e := walshQueryExponent k
    let d := walshHalfLabels k
    let bits := Nat.clog 2 (2 + e)
    d ≤ e ∧ d ^ 2 * bits ≤ max e bits ∧ e < (d + 1) ^ 2 * bits := by
  intro e d bits
  let q := e / bits
  have he : 1 ≤ e := Nat.two_pow_pos _
  have hb : 0 < bits := Nat.clog_pos (by decide) (by omega)
  have dEq : d = max 1 q.sqrt := rfl
  have dLe : d ≤ e := dEq ▸ max_le he ((Nat.sqrt_le_self q).trans (Nat.div_le_self ..))
  have qFits : q * bits ≤ e := Nat.div_mul_le_self ..
  have qNext : e < (q + 1) * bits := (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self q)
  have next : q < (d + 1) ^ 2 := Nat.sqrt_lt'.mp (dEq ▸ Nat.lt_succ_of_le (le_max_right ..))
  refine ⟨dLe, ?_, qNext.trans_le (Nat.mul_le_mul_right _ (Nat.succ_le_of_lt next))⟩
  by_cases small : q.sqrt ≤ 1
  · rw [dEq, max_eq_left small, one_pow, one_mul]
    exact le_max_right ..
  · rw [dEq, max_eq_right (by omega : 1 ≤ q.sqrt)]
    have sq : q.sqrt ^ 2 ≤ q := Nat.le_sqrt'.mp le_rfl
    exact ((Nat.mul_le_mul_right _ sq).trans qFits).trans (le_max_left ..)

theorem walshLabelAlphabet_bounds (k : ℕ) :
    let d := walshHalfLabels k
    let b := walshAlphabetExponent k
    walshQueryCount k * 2 ^ (2 * d) ≤ (2 ^ b) ^ d ∧
      (2 * d) * b ≤ 6 * d + 2 * (walshQueryExponent k + 1) := by
  intro d b
  have hd : 0 < d := show 1 ≤ d from le_max_left ..
  have hbase : 1 < (2 : ℕ) ^ d := by
    exact (Nat.pow_lt_pow_right (by decide : 1 < (2 : ℕ)) hd)
  have hb : b = 2 + Nat.clog (2 ^ d) (walshQueryCount k) := by
    dsimp only [b, walshAlphabetExponent, d]
    rw [Nat.clog_pow_left]
  constructor
  · have hm := Nat.le_pow_clog hbase (walshQueryCount k)
    rw [hb, ← pow_mul, Nat.add_mul, pow_add, Nat.mul_comm (Nat.clog (2 ^ d) (walshQueryCount k)) d,
      pow_mul (2 : ℕ) d]
    simpa only [Nat.mul_comm] using Nat.mul_le_mul_left (2 ^ (2 * d)) hm
  · let j := Nat.clog 2 (walshQueryCount k)
    have h := Nat.div_mul_le_self (j + (d - 1)) d
    have p : ((j + (d - 1)) / d) * d ≤ j + d := h.trans (Nat.add_le_add_left (Nat.sub_le ..) _)
    change (2 * d) * (2 + (j + (d - 1)) / d) ≤ _
    have count : (2 * d) * (2 + (j + (d - 1)) / d) = 4 * d + 2 * (((j + (d - 1)) / d) * d) := by ring
    rw [count]
    have hj : j = walshQueryExponent k + 1 := walshQueryCount_clog k
    have rest := Nat.mul_le_mul_left 2 p
    omega

theorem walshQueryCount_pow_six_le (k : ℕ) :
    walshQueryCount k ^ 6 ≤ 2 ^ walshShiftMoment k := by
  unfold walshShiftMoment walshShiftDegree
  rw [Nat.mul_comm 6, pow_mul]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

theorem walshBatchWidth_dyadic (k : ℕ) :
    ∃ b : ℕ, walshBatchWidth k = 2 ^ b ∧ b ≤ 14 * walshShiftDegree k ^ 2 := by
  let t := walshShiftDegree k
  let d := walshHalfLabels k
  let a := walshAlphabetExponent k
  refine ⟨t * (6 * t) + (2 * d) * a, ?_, ?_⟩
  · unfold walshBatchWidth walshShiftCount walshShiftMoment
    rw [← pow_mul, ← pow_mul, ← pow_add, Nat.mul_comm a]
  · have ht : t = walshQueryExponent k + 1 := walshQueryCount_clog k
    have hd : d ≤ walshQueryExponent k := (walshHalfLabels_bounds k).1
    have h₁ : (2 * d) * a ≤ 6 * d + 2 * t := by
      simpa only [ht] using (walshLabelAlphabet_bounds k).2
    have h₂ : 1 ≤ t := by omega
    have h₃ : t ≤ t ^ 2 := by simpa [pow_two] using Nat.mul_le_mul_right t h₂
    nlinarith only [h₁, h₂, h₃, hd, ht]

theorem walshQueryExponent_primrec : Primrec walshQueryExponent := by
  have x := primrec_clog2.comp (Primrec.nat_add.comp (Primrec.const 2) Primrec.id)
  exact primrec_pow (Primrec.const 2)
    (Primrec.nat_div.comp (Primrec.nat_mul.comp (Primrec.const 2) (primrec_clog2.comp x)) (Primrec.const 5))

theorem walshQueryCount_primrec : Primrec walshQueryCount :=
  Primrec.nat_add.comp (Primrec.const 1) (primrec_pow (Primrec.const 2) walshQueryExponent_primrec)

theorem walshHalfLabels_primrec : Primrec walshHalfLabels := by
  let e := walshQueryExponent_primrec
  exact Primrec.nat_max.comp (Primrec.const 1) (Primrec.nat_sqrt.comp
    (Primrec.nat_div.comp e (primrec_clog2.comp (Primrec.nat_add.comp (Primrec.const 2) e))))

theorem walshAlphabetExponent_primrec : Primrec walshAlphabetExponent := by
  let d := walshHalfLabels_primrec
  exact Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_div.comp
    (Primrec.nat_add.comp (primrec_clog2.comp walshQueryCount_primrec) (Primrec.nat_sub.comp d (Primrec.const 1))) d)

theorem walshBatchWidth_primrec : Primrec walshBatchWidth := by
  let t := primrec_clog2.comp walshQueryCount_primrec
  let d := Primrec.nat_mul.comp (Primrec.const 2) walshHalfLabels_primrec
  exact Primrec.nat_mul.comp
    (primrec_pow (primrec_pow (Primrec.const 2) t) (Primrec.nat_mul.comp (Primrec.const 6) t))
    (primrec_pow (primrec_pow (Primrec.const 2) walshAlphabetExponent_primrec) d)

end AdaptiveTape

#print axioms AdaptiveTape.walshQueryExponent_fifthPower
#print axioms AdaptiveTape.walshHalfLabels_bounds
#print axioms AdaptiveTape.walshLabelAlphabet_bounds
#print axioms AdaptiveTape.walshAlphabetExponent_primrec
#print axioms AdaptiveTape.walshQueryCount_pow_six_le
#print axioms AdaptiveTape.walshBatchWidth_dyadic
#print axioms AdaptiveTape.walshBatchWidth_primrec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
