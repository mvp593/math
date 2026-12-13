/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeShapeRead

/-! Three numeric dimensions (`values` components 3,4,5: pre, post, stride)
of every native stroke scan are bounded by the packet capacity `N`, for
arbitrary `p k f m G S` with `2 ≤ m`, `0 < G`, `0 < S` and
`Capacity p k f m G S = N`.

Each case factors as `pre * 2^f * post = N` (AstraTriLoc `shape` for
sign/feed/post, direct exponent re-association for the two pulls), and
each stride divides its pre by an explicit positive head quotient
(`StrokeFirst.stridePull_head`, `StrokeSecond.strideSecond_head`,
`StrokePostRight.strideRight_head`, and the two Dose strides, whose
heads are `front b f` resp. `radix * (2^f)^j`).  Hence every dimension
is at most `N`.  No parameter is specialised. -/
namespace AdaptiveTape.StrokeMinor.ShapeLimitsBlock
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraTri NativeSite.AstraMint NativeSite.AstraMint.StrokeMicro ScanRaw
open StrokeFirst StrokeSecond SignRecipe AdaptiveNativeStrokePostRecipe
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

variable {p k f m G S N : ℕ}

/-- All three factors positive and `a * b * c = N` give `a ≤ N`, `c ≤ N`. -/
private theorem factor_le {a b c N : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (h : a * b * c = N) : a ≤ N ∧ c ≤ N := by
  have hbc : 1 ≤ b * c := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hab : 1 ≤ a * b := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  constructor
  · calc a = a * 1 := (mul_one a).symm
      _ ≤ a * (b * c) := Nat.mul_le_mul_left a hbc
      _ = a * b * c := by ring
      _ = N := h
  · calc c = 1 * c := (one_mul c).symm
      _ ≤ (a * b) * c := Nat.mul_le_mul_right c hab
      _ = N := h

private theorem pow_two_pos (n : ℕ) : 0 < 2 ^ f * (2 ^ f) ^ n :=
  Nat.mul_pos (pow_pos (by norm_num) f) (pow_pos (pow_pos (by norm_num) f) n)

/-- Exponent split at digit `j`: `(2^f)^j * 2^f * (2^f)^(m-1-j) = (2^f)^m`. -/
private theorem pow_split (j : Fin m) :
    (2 ^ f) ^ j.val * 2 ^ f * (2 ^ f) ^ (m - 1 - j.val) = (2 ^ f) ^ m := by
  have hj := j.isLt
  rw [← pow_succ, ← pow_add]
  congr 1
  omega

/-- Pull-false factorisation: `prePull * 2^f * postPull = Capacity`. -/
private theorem pull_first_eq (hm : 2 ≤ m) (j : Fin m) :
    prePull p k f j * 2 ^ f * postPull p k f m G S j = Capacity p k f m G S := by
  have hsp := pow_split (f := f) (m := m) j
  show radix p k f * (2 ^ f) ^ j.val * 2 ^ f *
      ((2 ^ f) ^ (m - 1 - j.val) * G * ((2 ^ f) ^ m * (radix p k f * S)))
    = radix p k f * ((2 ^ f) ^ m * (G * ((2 ^ f) ^ m * (radix p k f * S))))
  calc radix p k f * (2 ^ f) ^ j.val * 2 ^ f *
        ((2 ^ f) ^ (m - 1 - j.val) * G * ((2 ^ f) ^ m * (radix p k f * S)))
      = ((2 ^ f) ^ j.val * 2 ^ f * (2 ^ f) ^ (m - 1 - j.val)) *
          (radix p k f * ((2 ^ f) ^ m * (G * (radix p k f * S)))) := by ring
    _ = (2 ^ f) ^ m * (radix p k f * ((2 ^ f) ^ m * (G * (radix p k f * S)))) := by
          rw [hsp]
    _ = radix p k f * ((2 ^ f) ^ m * (G * ((2 ^ f) ^ m * (radix p k f * S)))) := by ring

/-- Pull-true factorisation: `preCountSecond * 2^f * postCountSecond = Capacity`. -/
private theorem pull_second_eq (hm : 2 ≤ m) (j : Fin m) :
    preCountSecond p k f m G j * 2 ^ f * postCountSecond p k f m S j
      = Capacity p k f m G S := by
  have hsp := pow_split (f := f) (m := m) j
  show ((2 ^ f) ^ hammingReserve p k * (2 ^ f) ^ m * G * (2 ^ f) ^ j.val) * 2 ^ f *
      ((2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ hammingReserve p k * S))
    = radix p k f * ((2 ^ f) ^ m * (G * ((2 ^ f) ^ m * (radix p k f * S))))
  calc ((2 ^ f) ^ hammingReserve p k * (2 ^ f) ^ m * G * (2 ^ f) ^ j.val) * 2 ^ f *
        ((2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ hammingReserve p k * S))
      = ((2 ^ f) ^ j.val * 2 ^ f * (2 ^ f) ^ (m - 1 - j.val)) *
          ((2 ^ f) ^ hammingReserve p k * ((2 ^ f) ^ m *
            (G * ((2 ^ f) ^ hammingReserve p k * S)))) := by ring
    _ = (2 ^ f) ^ m * ((2 ^ f) ^ hammingReserve p k * ((2 ^ f) ^ m *
          (G * ((2 ^ f) ^ hammingReserve p k * S)))) := by rw [hsp]
    _ = radix p k f * ((2 ^ f) ^ m * (G * ((2 ^ f) ^ m * (radix p k f * S)))) := by ring

/-- Dose stride, `.inl b` source: head `front b f` over `pre true`. -/
private theorem dose_inl_head (b a : AstraPivot.Axis p k) :
    0 < front b f ∧ front b f * 2 ^ f * StrokeDose.stride (m := m) (.inl b) a f G
      = pre true a f m G := by
  refine ⟨pow_pos (pow_pos (by norm_num) f) _, ?_⟩
  have hw := width b f
  show front b f * 2 ^ f * (rest b f * middle f m G * front a f)
    = radix p k f * middle f m G * front a f
  calc front b f * 2 ^ f * (rest b f * middle f m G * front a f)
      = (front b f * 2 ^ f * rest b f) * (middle f m G * front a f) := by ring
    _ = radix p k f * (middle f m G * front a f) := by rw [hw]
    _ = radix p k f * middle f m G * front a f := by ring

/-- Dose stride, `.inr j` source: head `radix * (2^f)^j` over `pre true`. -/
private theorem dose_inr_head (j : Fin m) (a : AstraPivot.Axis p k) :
    0 < radix p k f * (2 ^ f) ^ j.val ∧
      (radix p k f * (2 ^ f) ^ j.val) * 2 ^ f * StrokeDose.stride (.inr j) a f G
        = pre true a f m G := by
  refine ⟨Nat.mul_pos (pow_pos (pow_pos (by norm_num) f) _) (pow_pos (pow_pos (by norm_num) f) _), ?_⟩
  have hsp := pow_split (f := f) (m := m) j
  show (radix p k f * (2 ^ f) ^ j.val) * 2 ^ f *
      ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f)
    = radix p k f * middle f m G * front a f
  calc (radix p k f * (2 ^ f) ^ j.val) * 2 ^ f *
        ((2 ^ f) ^ (m - 1 - j.val) * G * (2 ^ f) ^ m * front a f)
      = radix p k f * ((2 ^ f) ^ j.val * 2 ^ f * (2 ^ f) ^ (m - 1 - j.val)) *
          ((2 ^ f) ^ m * G * front a f) := by ring
    _ = radix p k f * (2 ^ f) ^ m * ((2 ^ f) ^ m * G * front a f) := by rw [hsp]
    _ = radix p k f * middle f m G * front a f := by ring

/-- Sign/feed/pre-post positivity for the `AstraTri.pre/post` pair. -/
private theorem pre_post_pos (b : Bool) (a : AstraPivot.Axis p k) (hG : 0 < G) (hS : 0 < S) :
    0 < pre b a f m G ∧ 0 < post b a f m G S := by
  have h2 : 0 < 2 ^ f := pow_pos (by norm_num) f
  cases b <;> simp only [pre, post, Bool.false_eq_true, ite_false, ite_true]
  · exact ⟨pow_pos h2 _, Nat.mul_pos (Nat.mul_pos (pow_pos h2 _)
      (Nat.mul_pos (Nat.mul_pos (pow_pos h2 m) hG) (pow_pos h2 m)))
      (Nat.mul_pos (pow_pos h2 _) hS)⟩
  · exact ⟨Nat.mul_pos (Nat.mul_pos (pow_pos h2 _)
      (Nat.mul_pos (Nat.mul_pos (pow_pos h2 m) hG) (pow_pos h2 m))) (pow_pos h2 _),
      Nat.mul_pos (pow_pos h2 _) hS⟩

/-- The three numeric dimensions of `values` on an arbitrary scan are
each at most `N = Capacity p k f m G S`, for `2 ≤ m`, `0 < G`, `0 < S`. -/
theorem values_dims_le (hm : 2 ≤ m) (hG : 0 < G) (hS : 0 < S)
    (hcap : Capacity p k f m G S = N) (s : Scan p k f m) :
    (Shape.values G S s).2.2.1 ≤ N ∧ (Shape.values G S s).2.2.2.1 ≤ N ∧
      (Shape.values G S s).2.2.2.2 ≤ N := by
  have h2 : 0 < 2 ^ f := pow_pos (by norm_num) f
  cases s with
  | sign b a =>
      have hEq : pre b a f m G * 2 ^ f * post b a f m G S = N := by
        rw [shape b a f m G S]; exact hcap
      obtain ⟨hpre, hpost⟩ := pre_post_pos (f := f) (m := m) (G := G) (S := S) b a hG hS
      obtain ⟨h1, h3⟩ := factor_le hpre h2 hpost hEq
      have hN : 0 < N := Nat.lt_of_lt_of_le hpre h1
      exact ⟨h1, h3, hN⟩
  | feed src a c =>
      have hEq : pre true a f m G * 2 ^ f * post true a f m G S = N := by
        rw [shape true a f m G S]; exact hcap
      obtain ⟨hpre, hpost⟩ := pre_post_pos (f := f) (m := m) (G := G) (S := S) true a hG hS
      obtain ⟨h1, h3⟩ := factor_le hpre h2 hpost hEq
      have hstride : StrokeDose.stride src a f G ≤ pre true a f m G := by
        cases src with
        | inl b =>
            obtain ⟨hhead, hheadEq⟩ := dose_inl_head (p := p) (k := k) (f := f) (m := m) (G := G) b a
            exact (factor_le hhead h2 (by
              show 0 < StrokeDose.stride (.inl b) a f G
              unfold StrokeDose.stride
              exact Nat.mul_pos (Nat.mul_pos (pow_pos h2 _) (Nat.mul_pos (Nat.mul_pos (pow_pos h2 m) hG) (pow_pos h2 m))) (pow_pos h2 _)) hheadEq).2
        | inr j =>
            obtain ⟨hhead, hheadEq⟩ := dose_inr_head (p := p) (k := k) (f := f) (m := m) (G := G) j a
            exact (factor_le hhead h2 (by
              show 0 < StrokeDose.stride (.inr j) a f G
              unfold StrokeDose.stride
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos h2 _) hG)
                (pow_pos h2 m)) (pow_pos h2 _)) hheadEq).2
      exact ⟨h1, h3, le_trans hstride h1⟩
  | pull b j a c =>
      cases b with
      | false =>
          have hEq : prePull p k f j * 2 ^ f * postPull p k f m G S j = N := by
            rw [pull_first_eq (p := p) (k := k) (f := f) (m := m) (G := G) (S := S) hm j]; exact hcap
          have hr : 0 < radix p k f := pow_pos h2 _
          have hpre : 0 < prePull p k f j := Nat.mul_pos hr (pow_pos h2 _)
          have hpost : 0 < postPull p k f m G S j := by
            show 0 < (2 ^ f) ^ (m - 1 - j.val) * G * ((2 ^ f) ^ m * (radix p k f * S))
            exact Nat.mul_pos (Nat.mul_pos (pow_pos h2 _) hG)
              (Nat.mul_pos (pow_pos h2 m) (Nat.mul_pos hr hS))
          obtain ⟨h1, h3⟩ := factor_le hpre h2 hpost hEq
          obtain ⟨hsp, -, hheadEq⟩ := stridePull_head (p := p) (k := k) (f := f) (m := m) j a
          have hstride : stridePull (f := f) j a ≤ prePull p k f j :=
            (factor_le (pow_pos h2 _) h2 hsp hheadEq).2
          exact ⟨h1, h3, le_trans hstride h1⟩
      | true =>
          have hEq : preCountSecond p k f m G j * 2 ^ f * postCountSecond p k f m S j = N := by
            rw [pull_second_eq (p := p) (k := k) (f := f) (m := m) (G := G) (S := S) hm j]; exact hcap
          have hpre : 0 < preCountSecond p k f m G j := by
            show 0 < (2 ^ f) ^ hammingReserve p k * (2 ^ f) ^ m * G * (2 ^ f) ^ j.val
            exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos h2 _) (pow_pos h2 m)) hG) (pow_pos h2 _)
          have hpost : 0 < postCountSecond p k f m S j := by
            show 0 < (2 ^ f) ^ (m - 1 - j.val) * ((2 ^ f) ^ hammingReserve p k * S)
            exact Nat.mul_pos (pow_pos h2 _) (Nat.mul_pos (pow_pos h2 _) hS)
          obtain ⟨h1, h3⟩ := factor_le hpre h2 hpost hEq
          obtain ⟨hss, -, hheadEq⟩ := strideSecond_head (p := p) (k := k) (f := f) (m := m) (G := G) hG j a
          have hstride : strideSecond (f := f) (G := G) j a ≤ preCountSecond p k f m G j :=
            (factor_le (pow_pos h2 _) h2 hss hheadEq).2
          exact ⟨h1, h3, le_trans hstride h1⟩
  | post b j a c =>
      cases b with
      | false =>
          have hEq : pre true a f m G * 2 ^ f * post true a f m G S = N := by
            rw [shape true a f m G S]; exact hcap
          obtain ⟨hpre, hpost⟩ := pre_post_pos (f := f) (m := m) (G := G) (S := S) true a hG hS
          obtain ⟨h1, h3⟩ := factor_le hpre h2 hpost hEq
          obtain ⟨hhead, hheadEq⟩ := dose_inr_head (p := p) (k := k) (f := f) (m := m) (G := G) j a
          have hstride : StrokeDose.stride (.inr j) a f G ≤ pre true a f m G :=
            (factor_le hhead h2 (by
              show 0 < StrokeDose.stride (.inr j) a f G
              unfold StrokeDose.stride
              exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (pow_pos h2 _) hG)
                (pow_pos h2 m)) (pow_pos h2 _)) hheadEq).2
          exact ⟨h1, h3, le_trans hstride h1⟩
      | true =>
          have hEq : pre true a f m G * 2 ^ f * post true a f m G S = N := by
            rw [shape true a f m G S]; exact hcap
          obtain ⟨hpre, hpost⟩ := pre_post_pos (f := f) (m := m) (G := G) (S := S) true a hG hS
          obtain ⟨h1, h3⟩ := factor_le hpre h2 hpost hEq
          obtain ⟨hsr, hhr, hheadEq⟩ := StrokePostRight.strideRight_head (p := p) (k := k) (f := f) (m := m) (G := G) hG j a
          have hstride : StrokePostRight.strideRight (f := f) j a ≤ pre true a f m G :=
            (factor_le hhr h2 hsr hheadEq).2
          exact ⟨h1, h3, le_trans hstride h1⟩

#print axioms values_dims_le
end
end AdaptiveTape.StrokeMinor.ShapeLimitsBlock
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
