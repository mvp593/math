/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part40
section Src_LowBand_MertensAux3
noncomputable section
open scoped BigOperators
open MeasureTheory
namespace LowBand.MertensAux
def CW : ℝ := 2 * KM + 2 * KU + 1
theorem CW_nonneg : 0 ≤ CW := by
  have := KM_pos; have := KU_nonneg; unfold CW; linarith
theorem rpow_log_div {T : ℝ} (hT : 1 < T) {q : ℝ} (hq : 0 < q) : T ^ (Real.log q / Real.log T) = q := by
  rw [Real.rpow_def_of_pos (by linarith)]
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have : Real.log T * (Real.log q / Real.log T) = Real.log q := by field_simp
  rw [this, Real.exp_log hq]
theorem pairs {T a : ℝ} (hT : 2 ≤ T) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {g g' : ℝ → ℝ} {A : ℝ}
    (hg : ∀ x ∈ Set.Icc 0 a, HasDerivAt g (g' x) x) (hg' : ContinuousOn g' (Set.Icc 0 a))
    (hb : ∀ x ∈ Set.Icc 0 a, |g x| ≤ A ∧ |g' x| ≤ A) (excl : ℕ) :
    |∑ q₁ ∈ (PU (T ^ a)).erase excl, ∑ q₂ ∈ ((PU (T ^ a / q₁)).erase excl).erase q₁,
        Real.log q₁ * Real.log q₂ / (((q₁:ℝ) - 1) * ((q₂:ℝ) - 1)) * g ((Real.log q₁ + Real.log q₂) / Real.log T)
      - Real.log T ^ 2 * ∫ s in (0:ℝ)..a, s * g s|
      ≤ (2 * CW + 2 * CW * (KM + 2 * KU) + 2 * KU) * A * Real.log T := by
  set L := Real.log T with hLdef
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hL : 0 < L := Real.log_pos hT1
  have hL2 : 1 ≤ 2 * L := by
    have := Real.log_two_gt_d9
    have : Real.log 2 ≤ L := Real.log_le_log (by norm_num) hT
    linarith
  have hA : 0 ≤ A := (abs_nonneg _).trans (hb 0 ⟨le_rfl, ha0⟩).1
  set x := T ^ a with hxdef
  have hx1 : 1 ≤ x := Real.one_le_rpow (by linarith) ha0
  have hlogx : Real.log x = a * L := Real.log_rpow hT0 a
  have hgcont : ContinuousOn g (Set.Icc 0 a) := continuousOn_of_hasDerivAt hg
  set gc : ℝ → ℝ := fun t => g (clamp a t) with hgcdef
  have hgc : Continuous gc := continuous_clampExt ha0 hgcont
  have hgceq : ∀ s ∈ Set.Icc 0 a, gc s = g s := fun s hs => by simp only [hgcdef, clamp_of_mem hs]
  have hgcb : ∀ t, |gc t| ≤ A := fun t => (hb _ (clamp_mem ha0 t)).1
  set Ψ : ℝ → ℝ := fun y => ∫ t in y..a, gc t with hΨdef
  have hΨd : ∀ y, HasDerivAt Ψ (-gc y) y := by
    intro y
    have h := ((hgc.integral_hasStrictDerivAt a y).hasDerivAt).neg
    have e : Ψ = fun y => -∫ t in a..y, gc t := by
      funext y; simp only [hΨdef]; rw [intervalIntegral.integral_symm]
    rw [e]; exact h
  have hΨc : Continuous Ψ := continuous_iff_continuousAt.mpr fun y => (hΨd y).continuousAt
  have hΨb : ∀ y ∈ Set.Icc 0 a, |Ψ y| ≤ A ∧ |(fun y => -gc y) y| ≤ A := by
    intro y hy
    refine ⟨?_, by simp only [abs_neg]; exact hgcb y⟩
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := a) (C := A) (f := gc)
      (fun t _ => by rw [Real.norm_eq_abs]; exact hgcb t)
    rw [Real.norm_eq_abs] at this
    calc |Ψ y| ≤ A * |a - y| := this
      _ ≤ A * 1 := by
          apply mul_le_mul_of_nonneg_left _ hA
          rw [abs_of_nonneg (by linarith [hy.2])]; linarith [hy.1]
      _ = A := mul_one A
  have hIBP : ∫ y in (0:ℝ)..a, Ψ y = ∫ s in (0:ℝ)..a, s * g s := by
    have hderiv : ∀ y ∈ Set.uIcc 0 a, HasDerivAt (fun y => y * Ψ y) (1 * Ψ y + y * (-gc y)) y :=
      fun y _ => (hasDerivAt_id' y).mul (hΨd y)
    have hcont : Continuous (fun y => 1 * Ψ y + y * (-gc y)) :=
      (continuous_const.mul hΨc).add (continuous_id.mul hgc.neg)
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 a)
    have hΨa : Ψ a = 0 := intervalIntegral.integral_same
    simp only [hΨa, mul_zero, zero_mul, sub_zero] at h
    have h2 : ∫ y in (0:ℝ)..a, (1 * Ψ y + y * (-gc y))
        = (∫ y in (0:ℝ)..a, Ψ y) - ∫ y in (0:ℝ)..a, y * gc y := by
      have hc2 : Continuous (fun y => y * gc y) := continuous_id.mul hgc
      rw [← intervalIntegral.integral_sub (hΨc.intervalIntegrable 0 a) (hc2.intervalIntegrable 0 a)]
      apply intervalIntegral.integral_congr; intro y _; ring
    have h3 : ∫ y in (0:ℝ)..a, y * gc y = ∫ s in (0:ℝ)..a, s * g s := by
      apply intervalIntegral.integral_congr
      intro y hy
      rw [Set.uIcc_of_le ha0] at hy
      simp only [hgceq y hy]
    linarith
  have hout := weight hT ha0 ha1 (G := Ψ) (G' := fun y => -gc y) (fun y _ => hΨd y)
    hgc.neg.continuousOn hΨb excl
  rw [← hLdef, ← hxdef] at hout
  have hinner : ∀ q₁ ∈ (PU x).erase excl,
      |∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
          Real.log q₂ / ((q₂:ℝ) - 1) * g (Real.log q₁ / L + Real.log q₂ / L)
        - L * Ψ (Real.log q₁ / L)| ≤ CW * A + Real.log q₁ / ((q₁:ℝ) - 1) * A := by
    intro q₁ hq₁
    have hq₁P := Finset.mem_of_mem_erase hq₁
    obtain ⟨hp₁, hq₁x⟩ := (mem_PU (by linarith)).mp hq₁P
    have hq₁pos : (0:ℝ) < q₁ := by exact_mod_cast hp₁.pos
    have hq₁1 : (1:ℝ) ≤ q₁ := by exact_mod_cast hp₁.one_le
    set y₁ := Real.log q₁ / L with hy₁def
    have hy₁0 : 0 ≤ y₁ := div_nonneg (Real.log_nonneg hq₁1) hL.le
    have hy₁a : y₁ ≤ a := by
      rw [hy₁def, div_le_iff₀ hL, ← hlogx]; exact Real.log_le_log hq₁pos hq₁x
    set a₁ := a - y₁ with ha₁def
    have ha₁0 : 0 ≤ a₁ := by linarith
    have ha₁1 : a₁ ≤ 1 := by linarith
    have hxa₁ : T ^ a₁ = x / q₁ := by
      rw [ha₁def, Real.rpow_sub hT0, hy₁def, hLdef, rpow_log_div hT1 hq₁pos]
    have hmap : ∀ t ∈ Set.Icc 0 a₁, y₁ + t ∈ Set.Icc 0 a :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := weight hT ha₁0 ha₁1 (G := fun t => g (y₁ + t)) (G' := fun t => g' (y₁ + t))
      (fun t ht => HasDerivAt.comp_const_add y₁ t (hg _ (hmap t ht)))
      (hg'.comp (continuousOn_const.add continuousOn_id) hmap)
      (fun t ht => hb _ (hmap t ht)) excl
    rw [hxa₁, ← hLdef] at h
    have hint : ∫ t in (0:ℝ)..a₁, g (y₁ + t) = Ψ y₁ := by
      rw [intervalIntegral.integral_comp_add_left g y₁]
      have e2 : y₁ + a₁ = a := by rw [ha₁def]; ring
      rw [add_zero, e2]
      apply intervalIntegral.integral_congr
      intro t ht
      rw [Set.uIcc_of_le hy₁a] at ht
      exact (hgceq t ⟨by linarith [ht.1], ht.2⟩).symm
    rw [hint] at h
    have hwA : 0 ≤ Real.log q₁ / ((q₁:ℝ) - 1) * A := mul_nonneg (prime_w_nonneg q₁) hA
    by_cases hmem : q₁ ∈ (PU (x / q₁)).erase excl
    · rw [Finset.sum_erase_eq_sub hmem]
      have hrem : |Real.log q₁ / ((q₁:ℝ) - 1) * g (y₁ + Real.log q₁ / L)|
          ≤ Real.log q₁ / ((q₁:ℝ) - 1) * A := by
        rw [abs_mul, abs_of_nonneg (prime_w_nonneg q₁)]
        apply mul_le_mul_of_nonneg_left _ (prime_w_nonneg q₁)
        have hq : (q₁:ℝ) ≤ x / q₁ :=
          ((mem_PU (div_nonneg (by linarith) hq₁pos.le)).mp (Finset.mem_of_mem_erase hmem)).2
        have hl : Real.log q₁ ≤ Real.log (T ^ a₁) := Real.log_le_log hq₁pos (by rw [hxa₁]; exact hq)
        rw [Real.log_rpow hT0, ← hLdef] at hl
        have hy₁a₁ : y₁ ≤ a₁ := by rw [hy₁def, div_le_iff₀ hL]; exact hl
        rw [← hy₁def]
        exact (hb _ ⟨by linarith, by linarith⟩).1
      have e : ∑ q₂ ∈ (PU (x / q₁)).erase excl, Real.log q₂ / ((q₂:ℝ) - 1) * g (y₁ + Real.log q₂ / L)
            - Real.log q₁ / ((q₁:ℝ) - 1) * g (y₁ + Real.log q₁ / L) - L * Ψ y₁
          = (∑ q₂ ∈ (PU (x / q₁)).erase excl, Real.log q₂ / ((q₂:ℝ) - 1) * g (y₁ + Real.log q₂ / L)
            - L * Ψ y₁) - Real.log q₁ / ((q₁:ℝ) - 1) * g (y₁ + Real.log q₁ / L) := by ring
      rw [e]
      exact (abs_sub _ _).trans (add_le_add h hrem)
    · rw [Finset.erase_eq_of_notMem hmem]
      exact h.trans (le_add_of_nonneg_right hwA)
  have hsum : (∑ q₁ ∈ (PU x).erase excl, ∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
        Real.log q₁ * Real.log q₂ / (((q₁:ℝ) - 1) * ((q₂:ℝ) - 1)) * g ((Real.log q₁ + Real.log q₂) / L))
      = ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) *
          (∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
            Real.log q₂ / ((q₂:ℝ) - 1) * g (Real.log q₁ / L + Real.log q₂ / L)) := by
    apply Finset.sum_congr rfl; intro q₁ _; rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro q₂ _; rw [add_div, ← div_mul_div_comm]; ring
  rw [hsum, ← hIBP]
  set I : ℕ → ℝ := fun q₁ => ∑ q₂ ∈ ((PU (x / q₁)).erase excl).erase q₁,
    Real.log q₂ / ((q₂:ℝ) - 1) * g (Real.log q₁ / L + Real.log q₂ / L) with hIdef
  have hd1 : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * I q₁
      = ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))
        + L * ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * Ψ (Real.log q₁ / L) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro q _; ring
  have hdecomp : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * I q₁
        - L ^ 2 * ∫ y in (0:ℝ)..a, Ψ y
      = ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))
        + L * (∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * Ψ (Real.log q₁ / L)
          - L * ∫ y in (0:ℝ)..a, Ψ y) := by
    rw [hd1]; ring
  rw [hdecomp]
  have hB1 : |∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))|
      ≤ CW * A * (L + KM + 2 * KU) + A * KU := by
    calc _ ≤ ∑ q₁ ∈ (PU x).erase excl, |Real.log q₁ / ((q₁:ℝ) - 1) * (I q₁ - L * Ψ (Real.log q₁ / L))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ q₁ ∈ (PU x).erase excl,
            (CW * A * (Real.log q₁ / ((q₁:ℝ) - 1)) + A * (Real.log q₁ / ((q₁:ℝ) - 1)) ^ 2) := by
          apply Finset.sum_le_sum; intro q hq
          rw [abs_mul, abs_of_nonneg (prime_w_nonneg q)]
          calc Real.log q / ((q:ℝ) - 1) * |I q - L * Ψ (Real.log q / L)|
              ≤ Real.log q / ((q:ℝ) - 1) * (CW * A + Real.log q / ((q:ℝ) - 1) * A) :=
                mul_le_mul_of_nonneg_left (hinner q hq) (prime_w_nonneg q)
            _ = _ := by ring
      _ = CW * A * ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1)
            + A * ∑ q₁ ∈ (PU x).erase excl, (Real.log q₁ / ((q₁:ℝ) - 1)) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ CW * A * (L + KM + 2 * KU) + A * KU := by
          have h1 : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1)
              ≤ ∑ q₁ ∈ PU x, Real.log q₁ / ((q₁:ℝ) - 1) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun q _ _ => prime_w_nonneg q)
          have h2 := sum_w_le hx1
          have h3 := sum_w_sq_le ((PU x).erase excl)
          have h4 : Real.log x ≤ L := by rw [hlogx]; nlinarith
          have hCWA : 0 ≤ CW * A := mul_nonneg CW_nonneg hA
          have h5 : ∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) ≤ L + KM + 2 * KU := by linarith
          nlinarith [mul_le_mul_of_nonneg_left h5 hCWA, mul_le_mul_of_nonneg_left h3 hA]
  have hB2 : |L * (∑ q₁ ∈ (PU x).erase excl, Real.log q₁ / ((q₁:ℝ) - 1) * Ψ (Real.log q₁ / L)
          - L * ∫ y in (0:ℝ)..a, Ψ y)| ≤ L * (CW * A) := by
    rw [abs_mul, abs_of_pos hL]
    exact mul_le_mul_of_nonneg_left hout hL.le
  have k1 := mul_le_mul_of_nonneg_left hL2
    (mul_nonneg (mul_nonneg CW_nonneg hA) (by linarith [KM_pos, KU_nonneg] : 0 ≤ KM + 2 * KU))
  have k2 := mul_le_mul_of_nonneg_left hL2 (mul_nonneg hA KU_nonneg)
  calc _ ≤ _ := abs_add_le _ _
    _ ≤ (CW * A * (L + KM + 2 * KU) + A * KU) + L * (CW * A) := add_le_add hB1 hB2
    _ ≤ (2 * CW + 2 * CW * (KM + 2 * KU) + 2 * KU) * A * L := by linarith
end LowBand.MertensAux
end
end Src_LowBand_MertensAux3
section Src_LowBand_Mertens
noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real
namespace LowBand
def primesUpTo (z : ℝ) : Finset ℕ := (Finset.Icc 1 ⌊z⌋₊).filter Nat.Prime
end LowBand
end
end Src_LowBand_Mertens
section Src_LowBand_ClassesAux1
noncomputable section
open scoped BigOperators
namespace LowBand.ClassesAux
open LowBand
end LowBand.ClassesAux
end
end Src_LowBand_ClassesAux1
section Src_LowBand_ClassesAux2
noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real
namespace LowBand.ClassesAux
open LowBand
theorem log_Y {n p : ℕ} (hn : 0 < n) (hp : 0 < p) {T : ℝ} (hT : 0 < T) :
    Real.log ((n : ℝ) * T / (2 * π * p)) = Real.log n + Real.log T - Real.log (2 * π) - Real.log p := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  have h2 : (2 * π : ℝ) ≠ 0 := by positivity
  rw [Real.log_div (mul_ne_zero hn' hT.ne') (mul_ne_zero h2 hp'), Real.log_mul hn' hT.ne',
    Real.log_mul h2 hp']
  ring
end LowBand.ClassesAux
end
end Src_LowBand_ClassesAux2
section Src_LowBand_ClassesAux3
noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real
namespace LowBand.ClassesAux
open LowBand
end LowBand.ClassesAux
end
end Src_LowBand_ClassesAux3
section Src_LowBand_Classes
noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real
namespace LowBand
end LowBand
end
end Src_LowBand_Classes
section Src_LowBand_Main
noncomputable section
open Complex Filter BHB BHB.Red
open scoped BigOperators ArithmeticFunction Real
namespace LowBand
namespace MainAux
def gfun (P : ℝ → ℝ) (θ x : ℝ) : ℝ := ptaper P θ x / 2 + ∫ t in x..θ, ptaper P θ t
end MainAux
theorem one_le_log_of_three_le {T : ℝ} (hT : 3 ≤ T) : 1 ≤ Real.log T := by
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact (Real.exp_one_lt_d9.le.trans (by norm_num)).trans hT
def taper78 (v : ℝ) : ℝ := 1.78 * v - 0.78 * v ^ 2
namespace MainAux
end MainAux
end LowBand
end
end Src_LowBand_Main
section Src_ReflectedInput
noncomputable section
open LowBand ShortProbe.RealResidual
namespace ReflectedInput
end ReflectedInput
end
end Src_ReflectedInput
section Src_ReflectedSmallGlobal
noncomputable section
open BHB BHB.Arith ReflectedSmall ReflectedConvolution PrincipalBand
open scoped BigOperators Real
namespace ReflectedSmallGlobal
def block (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) (a b j : ℕ) : ℂ :=
  (rd BHB.MT.kap2 g r j:ℂ)*χ (j:ZMod q)*
    ∑ p ∈ Finset.Ioc a b, ((1-Real.log p/D)*H ((j:ℝ)/S*p)) • primeTwist χ p
lemma add_block (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (j : ℕ) :
    block H χ g r D S a c j=block H χ g r D S a b j+block H χ g r D S b c j := by
  unfold block
  rw [← Finset.Ioc_union_Ioc_eq_Ioc hab hbc,Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl),mul_add]
lemma blocks (H : ℝ → ℝ) {q : ℕ} (χ : DirichletCharacter ℂ q) (g r : ℕ)
    (D S : ℝ) {b U : ℕ} (hb : 0 < b) {E : ℝ} (hE : 0 ≤ E)
    (he : ∀ a u : ℕ, b ≤ a → a < u → u ≤ U → u ≤ 2*a →
      Summable (block H χ g r D S a u) ∧ ‖∑' j, block H χ g r D S a u j‖ ≤ E) :
    Summable (block H χ g r D S b U) ∧ ‖∑' j, block H χ g r D S b U j‖ ≤ (Nat.log 2 U+1:ℕ)*E := by
  have empty {x : ℕ} (hx : x ≤ b) : block H χ g r D S b x=0 := by
    funext j; simp [block,Finset.Ioc_eq_empty_of_le hx]
  have hi (n x : ℕ) (hx : x ≤ U) (hn : x ≤ 2^n*b) :
      Summable (block H χ g r D S b x) ∧ ‖∑' j, block H χ g r D S b x j‖ ≤ (n:ℝ)*E := by
    induction n generalizing x with
    | zero =>
      rw [empty (by simpa using hn)]
      exact ⟨summable_zero,by simp⟩
    | succ n ih =>
      let a := 2^n*b
      by_cases hh : x ≤ a
      · obtain ⟨hs,hh'⟩ := ih x hx hh
        exact ⟨hs,hh'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) hE)⟩
      have hax := lt_of_not_ge hh
      have hba : b ≤ a := by
        dsimp [a]; exact Nat.le_mul_of_pos_left b (by positivity)
      have hxn : x ≤ 2*a := by simpa only [a,pow_succ,mul_assoc,mul_left_comm,mul_comm] using hn
      obtain ⟨ha,ha'⟩ := ih a (hax.le.trans hx) le_rfl
      obtain ⟨hc,hc'⟩ := he a x hba hax hx hxn
      have hf := (ha.hasSum.add hc.hasSum).congr_fun (fun j => add_block H χ g r D S hba hax.le j)
      exact ⟨hf.summable,hf.tsum_eq ▸ (norm_add_le ..).trans ((add_le_add ha' hc').trans_eq (by push_cast; ring))⟩
  exact hi (Nat.log 2 U+1) U le_rfl ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) U).le.trans
    (Nat.le_mul_of_pos_right _ hb))
theorem twisted_window {H : ℝ → ℝ} (hH : Adm H) {T h S : ℝ} (hT : 1 < T) (hh : 0 < h)
    (hS : 0 < S) {g r q : ℕ} (hg : 0 < g) (χ : DirichletCharacter ℂ q) :
    TW0 H (dconv (HighPrime.reflectedBand h T) (rd BHB.MT.kap2 g r)) (1/S) χ =
      ((1/(h*Real.log T):ℝ):ℂ)*
      ∑' j : ℕ, block H χ g r (h*Real.log T) S ⌊Real.sqrt T⌋₊ ⌊T^h⌋₊ j := by
  let a := rd BHB.MT.kap2 g r
  let z := HighPrime.reflectedBand h T
  let D := h*Real.log T
  let I := Finset.Ioc ⌊Real.sqrt T⌋₊ ⌊T^h⌋₊
  have hz := HighPrime.reflectedBand_DB hh hT
  have ha := HighPrime.reduced_kap2_DB hg r
  have hD := mul_pos hh (Real.log_pos hT)
  have hc : 0 < 1/S := by positivity
  rw [dconv_comm]
  obtain ⟨hs,he⟩ := TW0_dconv hH ha hz hc χ
  rw [he]
  let f := fun (v : ℕ × ℕ) => (a v.1:ℂ)*(z v.2:ℂ)*χ (v.1:ZMod q)*χ (v.2:ZMod q)*(H ((1/S)*v.1*v.2):ℂ)
  have hf : Summable f := by
    apply Summable.of_norm_bounded hs
    intro v
    simp only [f,norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have h := mul_le_mul (χ.norm_le_one (v.1:ZMod q)) (χ.norm_le_one (v.2:ZMod q))
      (norm_nonneg _) zero_le_one
    calc
      _ = (|a v.1| *|z v.2| *|H ((1/S)*v.1*v.2)|)*(‖χ (v.1:ZMod q)‖*‖χ (v.2:ZMod q)‖) := by ring
      _ ≤ _ := by apply mul_le_of_le_one_right (by positivity); simpa using h
  change (∑' v, f v)=_
  rw [hf.tsum_prod,← tsum_mul_left]
  apply tsum_congr
  intro j
  have hi (p : ℕ) : p ∈ I ↔ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h := by
    simp only [I,Finset.mem_Ioc,lt_iff_not_ge,Nat.le_floor_iff (Real.sqrt_nonneg T),
      Nat.le_floor_iff (Real.rpow_pos_of_pos (zero_lt_one.trans hT) h).le]
  have hzero (p : ℕ) (hp : p ∉ I) : f (j,p)=0 := by
    have hnp : ¬(p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h) := fun he => hp ((hi p).mpr he.2)
    simp [f,z,HighPrime.reflectedBand,hnp]
  rw [tsum_eq_sum hzero]
  unfold block
  rw [← mul_assoc,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  have hmem := (hi p).mp hp
  by_cases hpr : p.Prime
  · simp only [f,z,HighPrime.reflectedBand,if_pos (show p.Prime ∧ Real.sqrt T < (p:ℝ) ∧ (p:ℝ) ≤ T^h from ⟨hpr,hmem⟩),primeTwist,if_pos hpr,Complex.real_smul,
      Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_one,a]
    rw [show (1/S)*(j:ℝ)*p=(j:ℝ)/S*p by ring]; ring
  · simp [f,z,HighPrime.reflectedBand,primeTwist,hpr]
theorem small_conductors {y h : ℝ} (hy : y < 1/2) (hh : 0 < h) (hh₁ : h < 1)
    {H : ℝ → ℝ} (hH : Adm H) (A B : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ T : ℝ in Filter.atTop,
      SCU y H T A (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) (C/(Real.log T)^B) := by
  let P := A+B+8
  have hP : 0 < P := by dsimp [P]; omega
  obtain ⟨C,X₀,hC,hX₀,hdy⟩ := small_conductor_series P hP H hH
  let K := 324*4^P*C
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨3*K,by positivity,?_⟩
  filter_upwards [ReflectedLogBand.scales hh₁,Real.tendsto_log_atTop.eventually_ge_atTop (max (4^P) (1/h)),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).eventually_ge_atTop X₀] with T hsc hbig hx
  obtain ⟨hL,hX,hXT,hT₀⟩ := hsc
  let L := Real.log T
  let D := h*L
  let b := ⌊Real.sqrt T⌋₊
  let U := ⌊T^h⌋₊
  have hL₀ : 0 < L := by dsimp [L]; linarith
  have hT := (Real.log_nonneg_iff hT₀).mp hL₀.le
  have hT₁ : 1 < T := (Real.log_pos_iff hT₀.le).mp hL₀
  have h4L : (4:ℝ)^P ≤ L := (le_max_left ..).trans hbig
  have hD : 1 ≤ D := (div_le_iff₀ hh).mp ((le_max_right ..).trans hbig) |>.trans_eq (mul_comm ..)
  have hX' : T^h ≤ T/(2*Real.pi) := by simpa [heightScale,Real.exp_log hT₀] using hX
  have hU : (U:ℝ) ≤ T^h := Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le
  have hUT := hU.trans (hX.trans hXT)
  have hbs : T^(1/4:ℝ) ≤ (b:ℝ) := by
    have he : T^(1/4:ℝ)*T^(1/4:ℝ)=Real.sqrt T := by
      rw [← Real.rpow_add hT₀,Real.sqrt_eq_rpow]; norm_num
    have h₁ : 2 ≤ T^(1/4:ℝ) := by linarith
    have hf := Nat.lt_floor_add_one (Real.sqrt T)
    change T^(1/4:ℝ) ≤ (⌊Real.sqrt T⌋₊:ℝ)
    nlinarith only [he,h₁,hf,mul_nonneg (by linarith : 0 ≤ T^(1/4:ℝ)-1) (by linarith : 0 ≤ T^(1/4:ℝ)-2)]
  have hb : 0 < b := by exact_mod_cast (Real.rpow_pos_of_pos hT₀ (1/4:ℝ)).trans_le hbs
  have hJ : ((Nat.log 2 U+1:ℕ):ℝ) ≤ 3*L := by
    rcases Nat.eq_zero_or_pos U with hu|hu
    · rw [hu]; simp; dsimp [L]; linarith
    · have hv : (2:ℝ)^(Nat.log 2 U) ≤ T := (show (2:ℝ)^(Nat.log 2 U) ≤ U by exact_mod_cast Nat.pow_log_le_self 2 hu.ne').trans hUT
      have hl := Real.log_le_log (by positivity) hv
      rw [Real.log_pow] at hl
      have ht := mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 U))
      push_cast; dsimp [L]; linarith
  intro g r q χ hg hr hq hqL hcap hχ
  have hR : ((g*r*q:ℕ):ℝ) ≤ T := hcap.trans ((Real.rpow_le_rpow_of_exponent_le hT (by linarith : y ≤ 1)).trans_eq (Real.rpow_one T))
  have hgr : ((g*r:ℕ):ℝ) ≤ Real.sqrt T := by
    apply (show ((g*r:ℕ):ℝ) ≤ (g*r*q:ℕ) by exact_mod_cast Nat.le_mul_of_pos_right (g*r) (by omega : 0 < q)).trans
    rw [Real.sqrt_eq_rpow]; exact hcap.trans (Real.rpow_le_rpow_of_exponent_le hT hy.le)
  have hgT : (g:ℝ) ≤ T := (show (g:ℝ) ≤ (g*r*q:ℕ) by exact_mod_cast
    ((Nat.le_mul_of_pos_right g hr).trans (Nat.le_mul_of_pos_right (g*r) (by omega : 0 < q)))).trans hR
  have hqr : (q:ℝ)*r ≤ T := by
    have hn : q*r ≤ g*r*q := by simpa [Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using Nat.le_mul_of_pos_left (q*r) hg
    exact (show (q:ℝ)*r ≤ (g*r*q:ℕ) by exact_mod_cast hn).trans hR
  let S := (q:ℝ)*r*T/(2*Real.pi)
  have hq₀ : 0 < (q:ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast hr
  have hS : 0 < S := by dsimp [S]; positivity
  have hS₁ : S ≤ (q:ℝ)*r*T := div_le_self (by positivity) (by linarith [Real.pi_gt_three])
  have hS₂ : S ≤ T^2 := hS₁.trans (by nlinarith only [mul_le_mul_of_nonneg_right hqr hT₀.le])
  have hUS : (U:ℝ) ≤ S := by
    have hqr₁ : (1:ℝ) ≤ (q:ℝ)*r := by exact_mod_cast Nat.mul_pos (by omega : 0 < q) hr
    exact hU.trans (hX'.trans (div_le_div_of_nonneg_right (le_mul_of_one_le_left hT₀.le hqr₁) (by positivity)))
  let E := K*((q:ℝ)*r*T)/L^(B+1)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have hlocal (a u : ℕ) (hba : b ≤ a) (hau : a < u) (hu : u ≤ U) (hua : u ≤ 2*a) :
      Summable (block H χ g r D S a u) ∧ ‖∑' j, block H χ g r D S a u j‖ ≤ E := by
    have hax : T^(1/4:ℝ) ≤ (a:ℝ) := hbs.trans (by exact_mod_cast hba)
    have ha₀ : (0:ℝ) < a := (Real.rpow_pos_of_pos hT₀ _).trans_le hax
    have ha₁ : (1:ℝ) ≤ a := by linarith
    have hla := Real.log_le_log (Real.rpow_pos_of_pos hT₀ _) hax
    rw [Real.log_rpow hT₀] at hla
    have hl : L ≤ 4*Real.log a := by dsimp [L]; linarith
    have hla₀ : 0 < Real.log a := by linarith
    have hq' : (q:ℝ) ≤ Real.log a^P := by
      rw [Real.rpow_natCast] at hqL
      have he : L^A*4^P ≤ L^P := (mul_le_mul_of_nonneg_left h4L (pow_nonneg hL₀.le A)).trans
        (by rw [← pow_succ]; exact pow_le_pow_right₀ hL (by dsimp [P]; omega))
      have hpow := pow_le_pow_left₀ hL₀.le hl P
      rw [mul_pow] at hpow
      apply hqL.trans
      exact (le_of_mul_le_mul_right (he.trans (hpow.trans_eq (mul_comm ..))) (by positivity : 0 < (4:ℝ)^P))
    have hYu : 1 ≤ S/a := (one_le_div ha₀).mpr ((show (a:ℝ) ≤ U by exact_mod_cast hau.le.trans hu).trans hUS)
    have hlogu : Real.log u ≤ D := by
      have hu' : (u:ℝ) ≤ T^h := (show (u:ℝ) ≤ U by exact_mod_cast hu).trans hU
      have hz := Real.log_le_log (by exact_mod_cast (hb.trans_le (hba.trans hau.le))) hu'
      simpa only [D,L,Real.log_rpow hT₀] using hz
    have hd := hdy a (hx.trans hax) q (by omega) hq' χ (SC9.primitive_ne_one hq hχ) g r a u D (S/a) hg
      le_rfl hau (by exact_mod_cast hua) hD hlogu hYu
    have hcancel : (a:ℝ)*(S/a)=S := by field_simp
    rw [hcancel] at hd
    refine ⟨hd.1,(norm_tsum_le_tsum_norm hd.1.norm).trans (hd.2.trans ?_)⟩
    have hglog : 1+Real.log g ≤ 2*L := by
      have := Real.log_le_log (by exact_mod_cast hg) hgT; dsimp [L]; linarith
    have hylog : 1+Real.log (S/a) ≤ 3*L := by
      have hz := Real.log_le_log (div_pos hS ha₀) ((div_le_self hS.le ha₁).trans hS₂)
      rw [Real.log_pow] at hz; dsimp [L]; push_cast at hz; linarith
    have hden : L^(B+7) ≤ (4:ℝ)^P * (Real.log a)^P := by
      rw [← mul_pow]
      exact (pow_le_pow_right₀ hL (by dsimp [P]; omega)).trans (pow_le_pow_left₀ hL₀.le hl P)
    have hratio : S/Real.log a^P ≤ (4:ℝ)^P*((q:ℝ)*r*T)/L^(B+7) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hh := mul_le_mul hS₁ hden (by positivity) (by positivity)
      nlinarith only [hh]
    calc
      _ ≤ C*(2*L)^2*((4:ℝ)^P*((q:ℝ)*r*T)/L^(B+7))*(3*L)^4 := by
        rw [mul_div_assoc]
        apply mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity [Real.log_natCast_nonneg g]) hglog 2) hC.le)
          hratio (by positivity) (by positivity)) (pow_le_pow_left₀ (by positivity [Real.log_nonneg hYu]) hylog 4)
          (by positivity) (by positivity)
      _ = E := by dsimp only [E,K]; rw [pow_add,pow_succ]; field_simp; ring
  obtain ⟨_,hwin⟩ := blocks H χ g r D S hb hE hlocal
  rw [reduce_coeff T h hg hr hgr]
  have hsc : 2*Real.pi/((q:ℝ)*r*T)=1/S := by dsimp [S]; field_simp
  rw [hsc,twisted_window hH hT₁ hh hS hg,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by dsimp [D] at hD; positivity)]
  have hw : 1 ≤ wt g r := one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hg))) (one_le_pow₀ (one_le_dtau (by norm_num : 1 ≤ 2) (Nat.ne_of_gt hr)))
  apply (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one (by positivity)).mpr hD)).trans
  apply hwin.trans
  apply (mul_le_mul_of_nonneg_right hJ hE).trans
  calc
    _ = (3*K/L^B)*((q:ℝ)*r*T) := by dsimp [E]; rw [pow_succ]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hw) (by positivity)
end ReflectedSmallGlobal
end
end Src_ReflectedSmallGlobal
section Src_ReflectedHighBand
noncomputable section
open BHB BHB.Arith PrincipalBand ReflectedExplicit ReflectedArithmetic ReflectedConvolution
open scoped BigOperators Real
namespace ReflectedHighBand
lemma dev_bound (w : Weight) {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2) (hh : 0 < h)
    (hh₁ : h < 1) (hband : h ≤ 1-3*eps y) {s : ℤ} (hs : s=1 ∨ s= -1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in Filter.atTop,
      DevSum w.h y T (dconv (HighPrime.reflectedBand h T) BHB.MT.kap2) s ≤ C*T := by
  have hH := adm_hside w hs
  obtain ⟨M,T₀,j,hM,hdev⟩ := DevSum_le_of_SCU_LCU w hy hy' hs
  obtain ⟨V,c,hV,hlarge⟩ := large_conductors hy hy' hh hband hH
  let n := j+c+1
  let A := 2*n
  let B := 2*A+j
  obtain ⟨U,hU,hsmall⟩ := ReflectedSmallGlobal.small_conductors hy' hh hh₁ hH A B
  have hε : 0 < eps y := by unfold eps; linarith
  obtain ⟨T₁,_,hpow⟩ := eventually_rpow_neg_mul_log_pow_le hε n
  refine ⟨M*(U+2*V),by positivity,?_⟩
  filter_upwards [ReflectedLogBand.scales hh₁,Filter.eventually_ge_atTop T₀,Filter.eventually_ge_atTop T₁,
    hlarge,hsmall] with T hsc ht hT₁ hl hs'
  obtain ⟨hL,_,_,hT₀⟩ := hsc
  let L := Real.log T
  have hL₀ : 0 < L := by dsimp only [L]; linarith
  have ht' : 1 < T := (Real.log_pos_iff hT₀.le).mp hL₀
  have hG : DB 2 1 BHB.MT.kap2 := by
    have hr : rd BHB.MT.kap2 1 1=BHB.MT.kap2 := by funext m; simp [rd]
    simpa [hr] using HighPrime.reduced_kap2_DB (g:=1) (by decide) 1
  have hdb := (HighPrime.reflectedBand_DB hh ht').dconv hG (by norm_num) (by norm_num)
  have hA : 1 ≤ (A:ℝ) := by exact_mod_cast (show 1 ≤ A by dsimp [A,n]; omega)
  have he := hdev T ht _ _ _ A (U/L^B) (V*L^c) hdb hA (by positivity) (by positivity) hs' hl
  apply he.trans
  have hxp : L^(2*(A:ℝ))=L^(2*A) := by rw [← Real.rpow_natCast]; congr 1; push_cast; ring
  have hxn : L^(-((A:ℝ)/2))=(L^n)⁻¹ := by
    rw [Real.rpow_neg hL₀.le,show (A:ℝ)/2=n by dsimp [A]; push_cast; ring,Real.rpow_natCast]
  have he₁ : L^j*(U/L^B*L^(2*A))=U := by dsimp only [B]; rw [pow_add]; field_simp
  have he₂ : L^j*(V*L^c*(L^n)⁻¹)=V/L := by dsimp only [n]; rw [pow_succ,pow_add]; field_simp
  have he₃ : L^j*(V*L^c*(T^(-eps y)*L))=V*(T^(-eps y)*L^n) := by dsimp only [n]; rw [pow_succ,pow_add]; ring
  change M*T*L^j*(U/L^B*L^(2*(A:ℝ))+V*L^c*(L^(-((A:ℝ)/2))+T^(-eps y)*L)) ≤ _
  rw [hxp,hxn]
  calc
    _ = M*T*(L^j*(U/L^B*L^(2*A))+L^j*(V*L^c*(L^n)⁻¹)+L^j*(V*L^c*(T^(-eps y)*L))) := by ring
    _ = M*T*(U+V/L+V*(T^(-eps y)*L^n)) := by rw [he₁,he₂,he₃]
    _ ≤ M*T*(U+V+V) := mul_le_mul_of_nonneg_left
      (add_le_add (add_le_add (le_refl U) (div_le_self hV.le hL)) (mul_le_of_le_one_right hV.le (hpow T hT₁))) (by positivity)
    _ = _ := by ring
theorem nonprincipal_bound (w : Weight) (F : ℝ → ℝ) {y h : ℝ} (hy : 0 < y) (hy' : y < 1/2)
    (hh : 0 < h) (hh₁ : h < 1) (hband : h ≤ 1-3*eps y) (hFb : ∀ u ∈ Set.Icc 0 y, |F u| ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ T : ℝ in Filter.atTop, ‖nonprincipal w F T y (1/2) h‖ ≤ C*T := by
  obtain ⟨A,hA,ha⟩ := dev_bound w hy hy' hh hh₁ hband (Or.inl rfl)
  obtain ⟨B,hB,hb⟩ := dev_bound w hy hy' hh hh₁ hband (Or.inr rfl)
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb,Filter.eventually_gt_atTop (1:ℝ)] with T h₁ h₂ hT
  exact (norm_nonprincipal_le w F hT y h hFb).trans ((add_le_add h₁ h₂).trans_eq (by ring))
end ReflectedHighBand
end
end Src_ReflectedHighBand
section Src_ReflectedCovered
noncomputable section
open LowBand ShortProbe.RealResidual PrincipalBand ReflectedExplicit ReflectedInput
namespace ReflectedCovered
end ReflectedCovered
end
end Src_ReflectedCovered
section Src_ReflectedDerivative
noncomputable section
open BHB BHB.Red PrincipalBand ReflectedExplicit
open scoped BigOperators
namespace ReflectedDerivative
theorem perturbation (hRH : RiemannHypothesis) (w : Weight) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {T M : ℝ}, 2 ≤ T → 0 ≤ M → ∀ V : ℂ → ℂ,
      (∀ ρ : Zeta23.zetaZeroConfig.carrier, ‖V ρ‖ ≤ M) →
      ‖zsum w.h T (fun s => (deriv riemannZeta s+Dtr (Xtr T) s)*V s)‖ ≤ C*M := by
  obtain ⟨P,hP,hp⟩ := S2DAux.ptr_bounds
  obtain ⟨E,hE,he⟩ := S2DAux.Etr_bounds
  obtain ⟨Z,hz⟩ := S2DAux.zero_sum_Dfn w
  refine ⟨(P+E)*|Z|,by positivity,fun {T M} hT hM V hV => ?_⟩
  let K := (P+E)*M
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hT₀ : 0 < T := by linarith
  have hpoint (ρ : Zeta23.zetaZeroConfig.carrier) :
      ‖(deriv riemannZeta ρ+Dtr (Xtr T) ρ)*V ρ‖ ≤ K*S2DAux.Dfn T (ρ:ℂ).im := by
    let t := (ρ:ℂ).im
    have h₁ := (hp T hT t).1
    have h₂ := (he T hT t).1
    rw [show (1/2+(t:ℂ)*Complex.I)=(ρ:ℂ) from (zero_eq hRH ρ).symm] at h₁ h₂
    let A := T^2/(1+|t|)^4
    let B := (1+|t|)/T^3+(1+|t|)^4*(if T^(5/4:ℝ) < |t| then 1 else 0)
    have ha : 0 ≤ A := by dsimp [A]; positivity
    have hb : 0 ≤ B := by dsimp [B]; have := S2DAux.ind_nonneg T t; positivity
    have hu : 1 ≤ 1+|t| := le_add_of_nonneg_right (abs_nonneg _)
    have hv (q : ℂ) : ‖q‖ ≤ (1+|t|)*‖q‖ := le_mul_of_one_le_left (norm_nonneg _) hu
    rw [deriv_zeta_eq,show -Dtr (Xtr T) ρ+ptr (Xtr T) ρ+Etr (Xtr T) ρ+Dtr (Xtr T) ρ=
      ptr (Xtr T) ρ+Etr (Xtr T) ρ by ring,norm_mul]
    apply (mul_le_mul ((norm_add_le ..).trans (add_le_add ((hv _).trans h₁) ((hv _).trans h₂))) (hV ρ)
      (norm_nonneg _) (add_nonneg (mul_nonneg hP ha) (mul_nonneg hE hb))).trans
    have hmain : P*A+E*B ≤ (P+E)*(A+B) := by nlinarith only [mul_nonneg hE ha,mul_nonneg hP hb]
    have hid : S2DAux.Dfn T (ρ:ℂ).im=A+B := by dsimp [S2DAux.Dfn,A,B,t]; ring
    rw [hid]
    exact (mul_le_mul_of_nonneg_right hmain hM).trans_eq (by unfold K; ring)
  have hs := (hz T hT).1
  have hscale (ρ : Zeta23.zetaZeroConfig.carrier) : (Zeta23.zeroMult ρ:ℝ)*
      (K*S2DAux.Dfn T (ρ:ℂ).im)*w.h ((ρ:ℂ).im/T)=
      K*((Zeta23.zeroMult ρ:ℝ)*S2DAux.Dfn T (ρ:ℂ).im*w.h ((ρ:ℂ).im/T)) := by ring
  have hsum := (norm_zsum_le w (F:=fun s => (deriv riemannZeta s+Dtr (Xtr T) s)*V s)
    (g:=fun s => K*S2DAux.Dfn T s.im) hpoint ((hs.mul_left K).congr (fun ρ => (hscale ρ).symm))).2
  rw [tsum_congr hscale,tsum_mul_left] at hsum
  exact hsum.trans ((mul_le_mul_of_nonneg_left ((hz T hT).2.trans (le_abs_self _)) hK).trans_eq (by unfold K; ring))
def poly (r : Finset ℕ) (c : ℕ → ℝ) (s : ℂ) := ∑ n ∈ r, (c n:ℂ)*(n:ℂ)^(-s)
def twist (z T : ℝ) (s : ℂ) :=
  poly (Krange theta T) (mollifier (taper z) (Real.log T)) s*
    (starRingEnd ℂ) (poly (band (Real.log T) (1/2) topExponent) (label topExponent (Real.log T)) s)
def highPrimes (T : ℝ) := poly (band (Real.log T) (1/2) topExponent) (label topExponent (Real.log T))
end ReflectedDerivative
end
end Src_ReflectedDerivative
section Src_ReflectedStrip
noncomputable section
open LowBand ReflectedDerivative ReflectedCovered ShortProbe.RealResidual PrincipalBand
namespace ReflectedStrip
def profile (x : ℝ) := (1-x/0.999)/0.999
end ReflectedStrip
end
end Src_ReflectedStrip
section Src_ReflectedTail
noncomputable section
open Filter Topology Complex FejerPrimeMoments PrincipalBand ReflectedStrip
open scoped BigOperators ArithmeticFunction Real
namespace ReflectedTail
def primes (r T : ℝ) := (indices (T^r)).filter Nat.Prime
def powers (T : ℝ) := (indices (T^topExponent)).filter (fun n => ¬n.Prime)
def residualSet (r T : ℝ) := powers T ∪ (primes (1/2) T \ primes r T)
lemma sub_indices {a b T : ℝ} (hab : a ≤ b) (hT : 1 ≤ T) :
    indices (T^a) ⊆ indices (T^b) :=
  Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hT hab))
lemma support (r : ℝ) {T : ℝ} (hT : 1 ≤ T) :
    residualSet r T ⊆ indices (T^topExponent) := by
  intro n hn
  rcases Finset.mem_union.mp hn with h|h
  · exact (Finset.mem_filter.mp h).1
  · exact sub_indices (by norm_num [topExponent] : (1/2:ℝ)≤topExponent) hT
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h).1).1
def mass (r T : ℝ) := (∑ n ∈ primes r T, Λ n^2/n)/Real.log T^2
open BHB LowBand ReflectedDerivative
def term (T : ℝ) (s : ℂ) (n : ℕ) :=
  ((Λ n/Real.log T*profile (Real.log n/Real.log T):ℝ):ℂ)*(n:ℂ)^(-s)
lemma primes_eq (r T : ℝ) : primeSet r T=primes r T := by
  ext n
  simp only [primeSet,primes,indices,Krange,ymol,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨⟨_,hn⟩,hp⟩; exact ⟨⟨hp.two_le,hn⟩,hp⟩
  · rintro ⟨⟨_,hn⟩,hp⟩; exact ⟨⟨hp.pos,hn⟩,hp⟩
lemma primeAt_eq {T : ℝ} (hT : 0 < T) (r : ℝ) :
    PrimeLabelPrefix.primesAt (Real.log T) r=primes r T := by
  rw [← primes_eq,PrimeLabelPrefix.primesAt,primeSet,ReflectedPrincipal.below,← Real.rpow_def_of_pos hT]
  exact congrArg (Finset.filter Nat.Prime) (Finset.Icc_succ_left_eq_Ioc ..).symm
end ReflectedTail
end
end Src_ReflectedTail
section Src_ReflectedPrimeSquare
noncomputable section
open Filter Topology MeasureTheory FejerPrimeMoments ShortProbe.RealResidual
open scoped BigOperators Real ArithmeticFunction
namespace ReflectedPrimeSquare
abbrev h : ℝ := PrincipalBand.topExponent
def pairing : ℝ :=
  let t := lengthExponent
  (t^2/2-t^3/15-9*t^4/80)/h-(t^3/3-t^4/20-9*t^5/100)/h^2
lemma subset {T : ℝ} (hT : 1 ≤ T) : shortSet T ⊆ indices (T^h) := by
  rw [short_indices]
  exact (Finset.filter_subset ..).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hT (by norm_num [lengthExponent,h,PrincipalBand.topExponent]))))
end ReflectedPrimeSquare
end
end Src_ReflectedPrimeSquare
section Src_Kernel_PsiKernel
noncomputable section
open PrincipalBand
namespace Kernel
def psi (s : ℝ) : ℝ := 1 - 4/5*s^2
def Kpsi (y : ℝ) : ℝ := ∫ s in (y-1/2)..(1/2), psi s * psi (s-y)
def wpsi (x : ℝ) : ℝ :=
  40000/39837 - 40000000000/54443355561*x - 2000000000000000/2333263334033331*x^2 + 1000000000000000000000/1633268000979993466683*x^3
    - 400000000000000000000000000000/16332353357833006669116656866683*x^5
def wpsi' (x : ℝ) : ℝ :=
  -40000000000/54443355561 - 4000000000000000/2333263334033331*x + 1000000000000000000000/544422666993331155561*x^2
    - 2000000000000000000000000000000/16332353357833006669116656866683*x^4
theorem hasDerivAt_wpsi (x : ℝ) : HasDerivAt wpsi (wpsi' x) x := by
  have h := (((((hasDerivAt_const x (40000/39837:ℝ)).sub ((hasDerivAt_id x).const_mul (40000000000/54443355561:ℝ))).sub
    ((hasDerivAt_pow 2 x).const_mul (2000000000000000/2333263334033331:ℝ))).add
    ((hasDerivAt_pow 3 x).const_mul (1000000000000000000000/1633268000979993466683:ℝ))).sub
    ((hasDerivAt_pow 5 x).const_mul (400000000000000000000000000000/16332353357833006669116656866683:ℝ)))
  refine h.congr_deriv ?_
  unfold wpsi'
  simp only [Nat.cast_ofNat]
  ring
theorem abs_wpsi_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |wpsi x| ≤ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x^2 ≤ 1 := by nlinarith
  have h3 : x^3 ≤ 1 := by nlinarith [pow_nonneg h0 2]
  have h5 : x^5 ≤ 1 := by nlinarith [pow_nonneg h0 4, pow_le_one₀ h0 h1 (n := 4)]
  rw [abs_le]; unfold wpsi
  constructor <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 5]
theorem abs_wpsi'_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |wpsi' x| ≤ 2 := by
  obtain ⟨h0, h1⟩ := hx
  have h2 : x^2 ≤ 1 := by nlinarith
  have h4 : x^4 ≤ 1 := pow_le_one₀ h0 h1
  rw [abs_le]; unfold wpsi'
  constructor <;> nlinarith [pow_nonneg h0 2, pow_nonneg h0 4, sq_nonneg (x - 1/2)]
theorem abs_mul_wpsi_le {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) : |x * wpsi x| ≤ 1 := by
  obtain ⟨h0, h1⟩ := hx
  have hw := abs_le.mp (abs_wpsi_le ⟨h0, h1⟩)
  have hup : wpsi x ≤ 40000/39837 - 40000000000/54443355561*x := by
    have h3 : x^3 ≤ x^2 := by nlinarith [pow_nonneg h0 2]
    unfold wpsi; nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 5]
  have hlo : -1 ≤ wpsi x := by
    have h2 : x^2 ≤ 1 := by nlinarith
    have h5 : x^5 ≤ 1 := pow_le_one₀ h0 h1
    unfold wpsi; nlinarith [pow_nonneg h0 2, pow_nonneg h0 3, pow_nonneg h0 5]
  rw [abs_le]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hlo h0]
  · nlinarith [sq_nonneg (x - 1/2)]
def probePsi (T : ℝ) (ρ : ℂ) : ℂ :=
  ∑ n ∈ BHB.Krange topExponent T,
    (((ArithmeticFunction.vonMangoldt n / Real.log T) * wpsi (Real.log n/Real.log T) : ℝ) : ℂ) * (n : ℂ)^(-ρ)
end Kernel
end
end Src_Kernel_PsiKernel
section Src_Kernel_PsiPrimeSquare
noncomputable section
open Filter Topology MeasureTheory FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators Real ArithmeticFunction
namespace Kernel
lemma subset {T : ℝ} (hT : 1 ≤ T) : shortSet T ⊆ indices (T^topExponent) := by
  rw [short_indices]
  exact (Finset.filter_subset ..).trans (Finset.Icc_subset_Icc_right (Nat.floor_mono
    (Real.rpow_le_rpow_of_exponent_le hT (by norm_num [lengthExponent,topExponent]))))
end Kernel
end
end Src_Kernel_PsiPrimeSquare
section Src_PairMoments_Short
noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators ArithmeticFunction
namespace PairMoments
abbrev pairExp : ℝ := lengthExponent+lengthExponent
theorem pairExp_pos : 0 < pairExp := by norm_num [pairExp,lengthExponent]
theorem pairExp_lt : pairExp < 1 := by norm_num [pairExp,lengthExponent]
theorem short_mem {T : ℝ} (hT : 0 < T) {p : ℕ} (hp : p ∈ shortSet T) :
    p.Prime ∧ (p:ℝ) ≤ T^lengthExponent := by
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hp
  exact ⟨h₂,(Nat.le_floor_iff (Real.rpow_nonneg hT.le _)).mp (Finset.mem_Icc.mp h₁).2⟩
theorem pair_sub {T : ℝ} (hT : 0 < T) : pairSet (shortSet T) ⊆ BHB.Krange pairExp T := by
  intro n hn
  obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hn
  obtain ⟨hp,hq⟩ := Finset.mem_product.mp hpq
  obtain ⟨hpp,hpl⟩ := short_mem hT hp
  obtain ⟨hqp,hql⟩ := short_mem hT hq
  apply Finset.mem_Icc.mpr
  refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero hpp.ne_zero hqp.ne_zero),?_⟩
  apply (Nat.le_floor_iff (Real.rpow_nonneg hT.le _)).mpr
  rw [Nat.cast_mul,show T^pairExp=T^lengthExponent*T^lengthExponent from Real.rpow_add hT ..]
  exact mul_le_mul hpl hql (Nat.cast_nonneg _) (Real.rpow_nonneg hT.le _)
theorem log_le_two_sqrt {x : ℝ} (hx : 0 ≤ x) : Real.log x ≤ 2*Real.sqrt x := by
  rcases hx.eq_or_lt with rfl | hx
  · simp
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hx)
  rw [Real.log_sqrt hx.le] at h
  linarith
theorem lamCoeff_nonneg (n : ℕ) : 0 ≤ TMA.lamCoeff n :=
  div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _)
theorem lamCoeff_le_log (n : ℕ) : TMA.lamCoeff n ≤ Real.log n/Real.sqrt n :=
  div_le_div_of_nonneg_right ArithmeticFunction.vonMangoldt_le_log (Real.sqrt_nonneg _)
theorem lamCoeff_le_two (n : ℕ) : TMA.lamCoeff n ≤ 2 := by
  apply (lamCoeff_le_log n).trans
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hs : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn)
  rw [div_le_iff₀ hs]
  exact log_le_two_sqrt (Nat.cast_nonneg n)
theorem short_coeff_bound {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ shortSet T) :
    0 ≤ shortCoeff T p ∧ shortCoeff T p ≤ TMA.lamCoeff p/Real.log T := by
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  obtain ⟨hpp,hpl⟩ := short_mem hT₀ hp
  have hp₁ : 1 ≤ (p:ℝ) := by exact_mod_cast hpp.one_le
  let x := Real.log p/Real.log T
  have hx₀ : 0 ≤ x := div_nonneg (Real.log_nonneg hp₁) hL.le
  have hxl : x ≤ lengthExponent := by
    have hh := Real.log_le_log (by linarith) hpl
    rw [Real.log_rpow hT₀] at hh
    exact (div_le_iff₀ hL).mpr hh
  have hf := profile_bounds ⟨hx₀,hxl⟩
  have he : shortCoeff T p = TMA.lamCoeff p*profile x/Real.log T := by
    simp only [shortCoeff,shortWeight,profile,TMA.lamCoeff,ArithmeticFunction.vonMangoldt_apply_prime hpp,x]
    ring
  rw [he]
  have hl := lamCoeff_nonneg p
  exact ⟨div_nonneg (mul_nonneg hl hf.1) hL.le,
    div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hf.2 hl).trans_eq (mul_one _)) hL.le⟩
theorem short_coeff_le {T : ℝ} (hT : 1 < T) {p : ℕ} (hp : p ∈ shortSet T) :
    |shortCoeff T p| ≤ 2/Real.log T := by
  obtain ⟨h₀,h₁⟩ := short_coeff_bound hT hp
  rw [abs_of_nonneg h₀]
  exact h₁.trans (div_le_div_of_nonneg_right (lamCoeff_le_two p) (Real.log_pos hT).le)
theorem energy_limit :
    Tendsto (fun T => ∑ p ∈ shortSet T, shortCoeff T p^2) atTop (𝓝 energyU) :=
  short_coeff_limits.2
theorem log_sq_le (n : ℕ) : Real.log n^2/(n:ℝ)^2 ≤ 16*((n:ℝ)^(3/2:ℝ))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have h1 := Real.log_le_rpow_div hx.le (show (0:ℝ) < 1/4 by norm_num)
  have h0 : 0 ≤ Real.log n := Real.log_natCast_nonneg n
  have hq : ((n:ℝ)^(1/4:ℝ))^2 = (n:ℝ)^(1/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul hx.le]; norm_num
  have h2 : Real.log n^2 ≤ 16*(n:ℝ)^(1/2:ℝ) := by
    have h1' : Real.log n ≤ 4*(n:ℝ)^(1/4:ℝ) := by linarith [show (n:ℝ)^(1/4:ℝ)/(1/4) = 4*(n:ℝ)^(1/4:ℝ) by ring]
    nlinarith [mul_self_le_mul_self h0 h1']
  have h3 : (n:ℝ)^(1/2:ℝ)*(n:ℝ)^(3/2:ℝ) = (n:ℝ)^2 := by
    rw [← Real.rpow_add hx,show (1/2:ℝ)+3/2 = (2:ℕ) by norm_num,Real.rpow_natCast]
  have h4 : 0 < (n:ℝ)^(3/2:ℝ) := Real.rpow_pos_of_pos hx _
  rw [div_le_iff₀ (by positivity),← h3]
  have h5 : 16*((n:ℝ)^(3/2:ℝ))⁻¹*((n:ℝ)^(1/2:ℝ)*(n:ℝ)^(3/2:ℝ)) = 16*(n:ℝ)^(1/2:ℝ) := by
    field_simp
  rw [h5]
  exact h2
theorem dsc_nonneg {T : ℝ} (hT : 1 < T) : 0 ≤ TMA.Dsc T :=
  div_nonneg (mul_nonneg (by linarith) (Real.log_pos hT).le) (by positivity)
theorem err_form {T : ℝ} (hT : 1 < T) (X Y : ℝ) :
    T*X + Y/Real.log T*TMA.Dsc T = (2*π*X + Y)/Real.log T*TMA.Dsc T := by
  have hL := (Real.log_pos hT).ne'
  unfold TMA.Dsc
  field_simp
theorem diag_weight {T : ℝ} (hT : 0 < T) (w : TMA.HeightWeight) :
    T*(w.kap1/(2*π))*Real.log (T/(2*π)) = w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T := by
  rw [Real.log_div hT.ne' (by positivity)]
  unfold TMA.Dsc
  ring
theorem assemble (w : TMA.HeightWeight) {F : ℝ → Zeta23.zetaZeroConfig.carrier → ℝ} {g : ℝ → ℝ}
    {c M : ℝ} (hg : Tendsto g atTop (𝓝 c))
    (h : ∀ᶠ T : ℝ in atTop, ∃ v : ℝ, HasSum (F T) v ∧
      |v - w.kap1*g T*TMA.Dsc T| ≤ M/Real.log T*TMA.Dsc T) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ, HasSum (F T) v ∧
      |v - w.kap1*c*TMA.Dsc T| ≤ ε*TMA.Dsc T := by
  intro ε hε
  have hk := TMA.T12.kap1_nonneg w
  have h₁ : Tendsto (fun T => M/Real.log T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
  have h₂ := (Metric.tendsto_nhds.mp hg) (ε/(2*(w.kap1+1))) (by positivity)
  filter_upwards [h,h₁.eventually_le_const (show (0:ℝ) < ε/2 by positivity),h₂,
    eventually_gt_atTop (1:ℝ)] with T ⟨v,hv,hv'⟩ he hgT hT
  refine ⟨v,hv,?_⟩
  have hD := dsc_nonneg hT
  rw [Real.dist_eq] at hgT
  have hkg : w.kap1*|g T - c| ≤ ε/2 := by
    have h₃ : w.kap1*|g T - c| ≤ w.kap1*(ε/(2*(w.kap1+1))) := mul_le_mul_of_nonneg_left hgT.le hk
    have h₄ : w.kap1*(ε/(2*(w.kap1+1))) ≤ ε/2 := by
      rw [mul_div_assoc',div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  have hsplit : v - w.kap1*c*TMA.Dsc T = (v - w.kap1*g T*TMA.Dsc T) + w.kap1*(g T - c)*TMA.Dsc T := by ring
  rw [hsplit]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul,abs_of_nonneg hk,abs_of_nonneg hD]
  have := mul_le_mul_of_nonneg_right he hD
  have := mul_le_mul_of_nonneg_right hkg hD
  nlinarith
end PairMoments
end
end Src_PairMoments_Short
section Src_PairMoments_Fourth
noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators ArithmeticFunction
namespace PairMoments
theorem divisor_semi (K : ℕ) {p q r t : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (ht : t.Prime) :
    divisorMass K (p*q) (r*t) = 0 := by
  apply Finset.sum_eq_zero
  intro k hk
  have hk₂ := (Finset.mem_Icc.mp hk).1
  rw [if_neg (semi_ne_mul hp hq hr ht hk₂),if_neg (semi_ne_mul hr ht hp hq hk₂),add_zero,mul_zero]
theorem semi_row {S : Finset ℕ} (c : ℕ → ℝ) {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpS : p ∈ S) (hqS : q ∈ S) :
    ∑ t ∈ S, c t*(if p*q = r*t then (1:ℝ) else 0) = if r = p then c q else if r = q then c p else 0 := by
  by_cases hrp : r = p
  · subst hrp
    rw [if_pos rfl]
    have he (t : ℕ) : (r*q = r*t) ↔ t = q := ⟨fun h => (Nat.eq_of_mul_eq_mul_left hr.pos h).symm,fun h => h ▸ rfl⟩
    simp only [he,mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq',if_pos hqS]
  · rw [if_neg hrp]
    by_cases hrq : r = q
    · subst hrq
      rw [if_pos rfl]
      have he (t : ℕ) : (p*r = r*t) ↔ t = p :=
        ⟨fun h => (Nat.eq_of_mul_eq_mul_left hr.pos (by rw [← h,mul_comm])).symm,fun h => h ▸ mul_comm _ _⟩
      simp only [he,mul_ite,mul_one,mul_zero]
      rw [Finset.sum_ite_eq',if_pos hpS]
    · rw [if_neg hrq]
      apply Finset.sum_eq_zero
      intro t _
      rw [if_neg,mul_zero]
      intro h
      rcases (semi_eq_iff hp hq hr).mp h with ⟨h₁,_⟩ | ⟨h₁,_⟩
      · exact hrp h₁
      · exact hrq h₁
theorem ite_row (S : Finset ℕ) (c : ℕ → ℝ) {p q : ℕ} (hpS : p ∈ S) (hqS : q ∈ S) (x y : ℝ) :
    ∑ m ∈ S, c m*(if m = p then x else if m = q then y else 0) =
      c p*x + c q*y - (if p = q then c q*y else 0) := by
  by_cases hpq : p = q
  · subst hpq
    have hs (m : ℕ) : c m*(if m = p then x else if m = p then y else 0) = if m = p then c m*x else 0 := by
      split_ifs <;> simp
    simp only [hs,if_true]
    rw [Finset.sum_ite_eq',if_pos hpS]
    ring
  · have hs (m : ℕ) : c m*(if m = p then x else if m = q then y else 0) =
        (if m = p then c m*x else 0) + (if m = q then c m*y else 0) := by
      by_cases h₁ : m = p
      · subst h₁; simp [hpq]
      · simp [h₁]
    simp only [hs,Finset.sum_add_distrib]
    rw [Finset.sum_ite_eq',Finset.sum_ite_eq',if_pos hpS,if_pos hqS,if_neg hpq]
    ring
theorem double_aux (S : Finset ℕ) (f₁ g₁ f₂ g₂ h : ℕ → ℝ) :
    ∑ p ∈ S, ∑ q ∈ S, (f₁ p*g₁ q + f₂ p*g₂ q - if p = q then h p else 0) =
      (∑ p ∈ S, f₁ p)*(∑ q ∈ S, g₁ q) + (∑ p ∈ S, f₂ p)*(∑ q ∈ S, g₂ q) - ∑ p ∈ S, h p := by
  rw [Finset.sum_mul_sum,Finset.sum_mul_sum,← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,if_pos hp]
theorem quad_diag {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℝ) {p q : ℕ} (hp : p ∈ S) (hq : q ∈ S) :
    ∑ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) =
      2*(a p*a q) - (if p = q then a q*a p else 0) := by
  have h₁ : ∀ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) =
      a r*(if r = p then a q else if r = q then a p else 0) := by
    intro r hr
    rw [← semi_row a (hS p hp) (hS q hq) (hS r hr) hp hq,Finset.mul_sum]
    exact Finset.sum_congr rfl fun t _ => by ring
  rw [Finset.sum_congr rfl h₁,ite_row S a hp hq]
  ring
theorem pair_energy {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℝ) :
    ∑ n ∈ pairSet S, pairCoeff S a n^2 = 2*(∑ p ∈ S, a p^2)^2 - ∑ p ∈ S, a p^4 := by
  have h₀ : ∑ n ∈ pairSet S, pairCoeff S a n^2 = ∑ n ∈ pairSet S, ∑ m ∈ pairSet S,
      pairCoeff S a n*pairCoeff S a m*(if n = m then (1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq,if_pos hn,sq]
  rw [h₀,pair_quad]
  have h₁ : ∀ p ∈ S, ∑ q ∈ S, a p*a q*∑ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) =
      ∑ q ∈ S, (a p^2*a q^2 + a p^2*a q^2 - if p = q then a p^4 else 0) := by
    intro p hp
    apply Finset.sum_congr rfl
    intro q hq
    rw [quad_diag hS a hp hq]
    split_ifs with h
    · subst h; ring
    · ring
  rw [Finset.sum_congr rfl h₁,double_aux]
  ring
theorem pair_kzero (w : TMA.HeightWeight) (T : ℝ) {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (a : ℕ → ℝ) :
    ∑ n ∈ pairSet S, ∑ m ∈ pairSet S, pairCoeff S a n*pairCoeff S a m*kzero w T n m =
      T*(w.kap1/(2*π))*Real.log (T/(2*π))*∑ n ∈ pairSet S, pairCoeff S a n^2 := by
  have h₀ : ∑ n ∈ pairSet S, pairCoeff S a n^2 = ∑ n ∈ pairSet S, ∑ m ∈ pairSet S,
      pairCoeff S a n*pairCoeff S a m*(if n = m then (1:ℝ) else 0) := by
    apply Finset.sum_congr rfl
    intro n hn
    simp only [mul_ite,mul_one,mul_zero]
    rw [Finset.sum_ite_eq,if_pos hn,sq]
  rw [h₀,pair_quad,pair_quad,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p hp
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  have hin : ∑ r ∈ S, ∑ t ∈ S, a r*a t*kzero w T (p*q) (r*t) =
      T*(w.kap1/(2*π))*Real.log (T/(2*π))*∑ r ∈ S, ∑ t ∈ S, a r*a t*(if p*q = r*t then (1:ℝ) else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r hr
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t ht
    rw [kzero,divisor_semi _ (hS p hp) (hS q hq) (hS r hr) (hS t ht)]
    split_ifs <;> ring
  rw [hin]
  ring
theorem fourth (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z*‖shortPrimes T z‖^4) v ∧
      |v - w.kap1*(2*energyU^2)*TMA.Dsc T| ≤ ε*TMA.Dsc T := by
  obtain ⟨D,hD,h⟩ := hermitian_two hRH w pairExp_pos pairExp_lt
  have hk := TMA.T12.kap1_nonneg w
  let ME := energyU+1
  apply assemble w (g := fun T => 2*(∑ p ∈ shortSet T, shortCoeff T p^2)^2)
    (M := 2*π*((2*D+w.kap1*Real.log (2*π)/(2*π))*(2*ME^2)) + w.kap1*(4*ME))
    ((energy_limit.pow 2).const_mul 2)
  filter_upwards [h,energy_limit.eventually_le_const (show energyU < ME by dsimp [ME]; linarith),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,eventually_gt_atTop (1:ℝ)] with T h hEb hlog hT
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  let S := shortSet T
  let a := shortCoeff T
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (short_mem hT₀ hp).1
  obtain ⟨v,hv,hv'⟩ := h (pairSet S) (pairSet S) (pair_sub hT₀) (pair_sub hT₀) (pairCoeff S a) (pairCoeff S a)
  refine ⟨v,hv.congr_fun (fun z => ?_),?_⟩
  · have hz := short_on_line hT (Zeta23.RH_implies_on_line hRH z.2)
    rw [pair_polynomial S (fun p hp => (hSp p hp).pos) a T z,← hz,Complex.mul_conj,
      Complex.normSq_eq_norm_sq,Complex.ofReal_re,norm_pow,Complex.norm_conj]
    ring
  · let E := ∑ p ∈ S, a p^2
    let F := ∑ p ∈ S, a p^4
    let B := ∑ n ∈ pairSet S, pairCoeff S a n^2
    have hE0 : 0 ≤ E := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF0 : 0 ≤ F := Finset.sum_nonneg fun _ _ => by positivity
    have hB : B = 2*E^2 - F := pair_energy hSp a
    have hB0 : 0 ≤ B := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hF : F*Real.log T ≤ 4*E := by
      have hpt (p : ℕ) (hp : p ∈ S) : a p^4 ≤ 4/Real.log T^2*a p^2 := by
        have h₁ := short_coeff_le hT hp
        have h₂ : a p^2 ≤ (2/Real.log T)^2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h₁ 2
        have h₃ : a p^4 = a p^2*a p^2 := by ring
        rw [h₃,div_pow] at *
        nlinarith [sq_nonneg (a p)]
      have hs := Finset.sum_le_sum hpt
      rw [← Finset.mul_sum] at hs
      change F ≤ 4/Real.log T^2*E at hs
      have h₄ : 4/Real.log T^2*E*Real.log T = 4*E/Real.log T := by field_simp
      have h₅ : 4*E/Real.log T ≤ 4*E := div_le_self (by positivity) hlog
      have h₆ := mul_le_mul_of_nonneg_right hs hL.le
      linarith
    rw [pair_kzero w T hSp a] at hv'
    change |v - T*(w.kap1/(2*π))*Real.log (T/(2*π))*B| ≤ D*T*(B+B) at hv'
    rw [diag_weight hT₀] at hv'
    have hDs := dsc_nonneg hT
    have hmain : |v - w.kap1*(2*E^2)*TMA.Dsc T| ≤
        T*(2*D*B + w.kap1*Real.log (2*π)/(2*π)*B) + w.kap1*(F*Real.log T)/Real.log T*TMA.Dsc T := by
      have he : v - w.kap1*(2*E^2)*TMA.Dsc T =
          (v - (w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T)*B) -
          w.kap1*Real.log (2*π)/(2*π)*T*B - w.kap1*TMA.Dsc T*F := by rw [hB]; ring
      have hlp : 0 ≤ Real.log (2*π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      have hc : 0 ≤ w.kap1*Real.log (2*π)/(2*π)*T*B := by positivity
      rw [he,show w.kap1*(F*Real.log T)/Real.log T = w.kap1*F by field_simp]
      have hF' : 0 ≤ w.kap1*TMA.Dsc T*F := by positivity
      obtain ⟨h₁,h₂⟩ := abs_le.mp hv'
      rw [abs_le]
      constructor <;> nlinarith
    apply hmain.trans
    rw [err_form hT]
    apply mul_le_mul_of_nonneg_right _ hDs
    apply div_le_div_of_nonneg_right _ hL.le
    have hBM : B ≤ 2*ME^2 := by
      rw [hB]; nlinarith
    have hlp : 0 ≤ Real.log (2*π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hX : 2*D*B + w.kap1*Real.log (2*π)/(2*π)*B ≤ (2*D+w.kap1*Real.log (2*π)/(2*π))*(2*ME^2) := by
      have : 0 ≤ 2*D+w.kap1*Real.log (2*π)/(2*π) := by positivity
      nlinarith
    have hY : w.kap1*(F*Real.log T) ≤ w.kap1*(4*ME) :=
      mul_le_mul_of_nonneg_left (hF.trans (by linarith)) hk
    nlinarith [Real.pi_pos]
end PairMoments
end
end Src_PairMoments_Fourth
section Src_PairMoments_Third
noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand
open scoped BigOperators ArithmeticFunction
namespace PairMoments
end PairMoments
end
end Src_PairMoments_Third
section Src_PairMoments_Results
noncomputable section
open Filter ComplexConjugate
namespace PairMoments
theorem fourth_moment (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
        TMA.cw w.h T z*‖ShortProbe.RealResidual.shortPrimes T z‖^4) v ∧
      |v - w.kap1*(2*ShortProbe.RealResidual.energyU^2)*TMA.Dsc T| ≤ ε*TMA.Dsc T :=
  fourth hRH w
end PairMoments
end
end Src_PairMoments_Results
section Src_Distinct855_Hermitian
noncomputable section
open Complex Real Filter Topology FejerPrimeMoments ShortProbe.RealResidual PrincipalBand PairMoments
open scoped BigOperators ArithmeticFunction
namespace Distinct855
theorem one_sub_Krange {s T : ℝ} (hs : 0 ≤ s) (hT : 1 ≤ T) : ({1} : Finset ℕ) ⊆ BHB.Krange s T := by
  intro n hn
  rw [Finset.mem_singleton] at hn
  subst hn
  refine Finset.mem_Icc.mpr ⟨le_rfl, ?_⟩
  apply (Nat.le_floor_iff (by unfold BHB.ymol; positivity)).mpr
  unfold BHB.ymol
  push_cast
  exact Real.one_le_rpow hT hs
theorem poly_one (T : ℝ) (z : ℂ) : polynomial {1} (fun _ => 1) T 1 z = 1 := by
  simp [polynomial, TMA.lamOf, TMA.Kernel.phase_zero]
theorem divisorMass_one_one (K : ℕ) : divisorMass K 1 1 = 0 := by
  unfold divisorMass
  apply Finset.sum_eq_zero
  intro k hk
  have h : ¬ (1 = 1*k) := by have := (Finset.mem_Icc.mp hk).1; omega
  rw [if_neg h]
  ring
theorem mass (hRH : RiemannHypothesis) (w : TMA.HeightWeight) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℝ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z) v ∧
      |v - w.kap1*1*TMA.Dsc T| ≤ ε*TMA.Dsc T := by
  obtain ⟨D,hD,h⟩ := hermitian_two hRH w pairExp_pos pairExp_lt
  apply assemble w (tendsto_const_nhds (x := (1:ℝ)))
    (M := 2*π*(2*D + w.kap1*Real.log (2*π)/(2*π)))
  filter_upwards [h, eventually_gt_atTop (1:ℝ)] with T h hT
  have hT₀ : 0 < T := by linarith
  have hS := one_sub_Krange pairExp_pos.le hT.le
  obtain ⟨v,hv,hv'⟩ := h {1} {1} hS hS (fun _ => 1) (fun _ => 1)
  refine ⟨v, hv.congr_fun (fun z => ?_), ?_⟩
  · simp [poly_one]
  · simp only [Finset.sum_singleton, kzero, if_true, divisorMass_one_one, mul_zero, sub_zero, one_mul,
      one_pow] at hv'
    rw [diag_weight hT₀ w] at hv'
    have hk := TMA.T12.kap1_nonneg w
    have hl : 0 ≤ Real.log (2*π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
    have hb : |v - w.kap1*(fun _ : ℝ => (1:ℝ)) T*TMA.Dsc T| ≤
        T*(2*D + w.kap1*Real.log (2*π)/(2*π)) + 0/Real.log T*TMA.Dsc T := by
      have e : v - w.kap1*(fun _ : ℝ => (1:ℝ)) T*TMA.Dsc T =
          (v - (w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T)) - w.kap1*Real.log (2*π)/(2*π)*T := by
        simp only; ring
      rw [e]
      have h2 : 0 ≤ w.kap1*Real.log (2*π)/(2*π)*T := by positivity
      calc _ ≤ |v - (w.kap1*TMA.Dsc T - w.kap1*Real.log (2*π)/(2*π)*T)| +
            |w.kap1*Real.log (2*π)/(2*π)*T| := abs_sub _ _
        _ ≤ D*T*(1+1) + w.kap1*Real.log (2*π)/(2*π)*T := by
            rw [abs_of_nonneg h2]; linarith
        _ = _ := by ring
    rw [err_form hT] at hb
    simpa using hb
end Distinct855
end
end Src_Distinct855_Hermitian
section Src_RetaperProof
open Lean Elab Command
namespace MollifierTransport
def replaceConstants (rename : Name → Name) (env : Environment) (e : Expr) : Expr :=
  e.replace fun
    | .const n ls => if env.contains (rename n) then some (.const (rename n) ls) else none
    | _ => none
partial def transport (rename : Name → Name) (selected : NameSet) (n : Name) : CoreM Unit := do
  let name := rename n
  unless selected.contains n do return
  if (← getEnv).contains name then return
  let src ← getConstInfo n
  for k in src.getUsedConstantsAsSet do
    if k != n then transport rename selected k
  let env ← getEnv
  let subst := replaceConstants rename env
  let decl ← match src with
    | .thmInfo t => pure <| Declaration.thmDecl { t with name, type := subst t.type, value := subst t.value, all := [name] }
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      pure <| Declaration.defnDecl { d with name, type := subst d.type, value := subst d.value, all := [name] }
    | _ => throwError "expected a definition or theorem at {n}"
  addDecl decl
def transportNames (rename : Name → Name) (ns : Array Name) : CommandElabM Unit := do
  let selected := ns.foldl (init:={}) (fun s n => s.insert n)
  liftCoreM <| ns.forM (transport rename selected)
elab "#retaper " ns:ident+ : command =>
  transportNames (fun n => `Taper78 ++ n) (ns.map Syntax.getId)
elab "#retaper_to " prefixName:ident ns:ident+ : command =>
  transportNames (fun n => prefixName.getId ++ n) (ns.map Syntax.getId)
def linearName (n : Name) : Name := Id.run do
  if (`Taper78).isPrefixOf n then return n.replacePrefix `Taper78 `LinearTaper
  if (`BHB.M2.Reflected78).isPrefixOf n then
    return n.replacePrefix `BHB.M2.Reflected78 `BHB.M2.LinearShape
  if n == `LowBand.taper78 then return `LinearTaper.taper
  return n
elab "#linear_from_quadratic " ns:ident+ : command =>
  transportNames linearName (ns.map Syntax.getId)
end MollifierTransport
end Src_RetaperProof
section Src_Taper78Reduction
noncomputable section
set_option Elab.async false
def Taper78.BHB.Ppoly := LowBand.taper78
theorem Taper78.BHB.Red.BD.Ppoly_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Taper78.BHB.Ppoly x ∧ Taper78.BHB.Ppoly x ≤ 1 := by
  unfold Taper78.BHB.Ppoly LowBand.taper78
  constructor
  · nlinarith only [mul_nonneg h0 (sub_nonneg.mpr h1),h0]
  · nlinarith only [sq_nonneg (1-x),h1]
theorem Taper78.BHB.Arith.Asm.Ppoly_mem_Icc {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) :
    0 ≤ Taper78.BHB.Ppoly x ∧ Taper78.BHB.Ppoly x ≤ 1 :=
  Taper78.BHB.Red.BD.Ppoly_mem_Icc h0 h1
#retaper
  BHB.Arith.DB_bT
  BHB.Arith.DB_bTlog
  BHB.Arith.SuppLe_bT
  BHB.Arith.SuppLe_bTlog
  BHB.Arith.norm_Lin1_sub_Main1_le
  BHB.Arith.norm_PrimeLin_sub_MainP_le
  BHB.Arith.Asm.DB_bT_aux
  BHB.Arith.Asm.DB_bTlog_aux
  BHB.Arith.Asm.Ppoly_mem_Icc
  BHB.Arith.Asm.abs_bT_le_one
  BHB.Arith.Asm.abs_bcoef_div_le
  BHB.Arith.Asm.abs_bcoef_le_one
  BHB.Arith.Asm.bT_zero
  BHB.Arith.Asm.norm_inner_Lin1_le
  BHB.Arith.Asm.norm_inner_PrimeLin_le
  BHB.Arith.Asm.sum_Krange_shift
  BHB.Arith.Asm.sum_Krange_shift_log
  BHB.Arith.Asm.sum_Krange_shift_one
  BHB.Arith.bT
  BHB.Arith.bTlog
  BHB.Lin1_sub_Main1
  BHB.PrimeLin_sub_MainP
  BHB.Bmol
  BHB.Lin1
  BHB.M2inf
  BHB.Main1
  BHB.MainP
  BHB.Ppoly
  BHB.PrimeLin
  BHB.S1
  BHB.S2
  BHB.bcoef
  BHB.Red.Err1
  BHB.Red.G1
  BHB.Red.J01
  BHB.Red.J02
  BHB.Red.Jne1
  BHB.Red.Jne2
  BHB.Red.Lsum1
  BHB.Red.Lsum2
  BHB.Red.M2tr
  BHB.Red.P1
  BHB.Red.P2
  BHB.Red.S1D
  BHB.Red.S1main
  BHB.Red.S2D
  BHB.Red.S2main
  BHB.Red.Trunc1
  BHB.Red.Ztr
  BHB.Red.cco
  BHB.Red.BD.Ppoly_mem_Icc
  BHB.Red.abs_bcoef_le_one
  BHB.Red.norm_Bmol_le
  BHB.Red.sum_abs_bcoef_div_le
  BHB.Red.sum_abs_bcoef_div_sqrt_le
  BHB.Red.sum_abs_bcoef_le
  BHB.Red.Lin1_eq_Lsum1
  BHB.Red.norm_J01_le
  BHB.Red.norm_Jne1_sub_Lsum1_le
  BHB.Red.PrimeLin_eq
  BHB.Red.PrimeLin_re
  BHB.Red.norm_J02_le
  BHB.Red.norm_Jne2_sub_Lsum2_le
  BHB.Red.Lin2Aux.norm_ksum_le
  BHB.Red.S1_sub_Lin1_eq
  BHB.S1_reduction
  BHB.S2_reduction
  BHB.Red.S1main_eq
  BHB.Red.S2main_eq
  BHB.Red.S1Aux.Ztr_eq_sum
  BHB.Red.S1D_eq
  BHB.Red.S1D_eq_sum_Kx
  BHB.Red.S1_split
  BHB.Red.norm_Err1_le
  BHB.Red.norm_G1_le
  BHB.Red.norm_P1_le
  BHB.Red.norm_Trunc1_le
  BHB.Red.summable_S1_pieces
  BHB.Red.M2inf_sub_M2tr_le
  BHB.Red.S2D_eq
  BHB.Red.S2D_eq_qsum
  BHB.Red.S2_sub_S2D_le
  BHB.Red.continuous_Ztr_line
  BHB.Red.integrable_M2tr
  BHB.Red.norm_P2_le
  BHB.Red.qsum
  BHB.Red.qsum_Gam
  BHB.Red.qsum_Pside
  BHB.Red.qsum_add
  BHB.Red.qsum_congr_pos
  BHB.Red.qsum_pole
  BHB.Red.qsum_sub
  BHB.Red.S2DAux.Gam_sum
  BHB.Red.S2DAux.M2tr_integrand_eq
  BHB.Red.S2DAux.Pside_sum
  BHB.Red.S2DAux.S2D_eq_sum
  BHB.Red.S2DAux.S2main_eq_sum_S2term
  BHB.Red.S2DAux.S2term
  BHB.Red.S2DAux.Ztr_eq_sum
  BHB.Red.S2DAux.Ztr_one
  BHB.Red.S2DAux.Ztr_zero
  BHB.Red.S2DAux.conj_S2term
  BHB.Red.S2DAux.normSq_Ztr_eq
  BHB.Red.S2DAux.pole_sum
  BHB.Red.S2DAux.S2_sub_S2D_le'
  BHB.Red.S2DAux.continuous_Bmol_line
  BHB.Red.S2DAux.continuous_Ztr_line'
  BHB.Red.S2DAux.norm_Bmol_le_sum
  BHB.Red.S2DAux.norm_Ztr_le_const
  BHB.Red.S2DAux.summable_S2D'
  BHB.Red.S2DAux.M2inf_sub_M2tr_le'
  BHB.Red.S2DAux.integrable_M2inf'
  BHB.Red.S2DAux.integrable_M2tr'
  BHB.Red.S2DAux.norm_Bmol_one_le
  BHB.Red.S2DAux.norm_Bmol_zero_le
  BHB.Red.S2DAux.norm_P2_le'
end
end Src_Taper78Reduction
section Src_Taper78FirstBasic
noncomputable section
set_option Elab.async false
namespace Taper78.BHB
def c1 (θ : ℝ) : ℝ := 1/2+63*θ/100
namespace MT
def dPpoly (x : ℝ) : ℝ := 1.78-1.56*x
def PPpoly (x : ℝ) : ℝ := 0.89*x^2-0.26*x^3
theorem Ppoly_zero : Ppoly 0 = 0 := by norm_num [Ppoly,LowBand.taper78]
theorem Ppoly_one : Ppoly 1 = 1 := by norm_num [Ppoly,LowBand.taper78]
theorem PPpoly_zero : PPpoly 0 = 0 := by norm_num [PPpoly]
theorem PPpoly_one : PPpoly 1 = 63/100 := by norm_num [PPpoly]
theorem hasDerivAt_Ppoly (x : ℝ) : HasDerivAt Ppoly (dPpoly x) x := by
  have h := ((hasDerivAt_id' x).const_mul (1.78:ℝ)).sub ((hasDerivAt_pow 2 x).const_mul (0.78:ℝ))
  exact h.congr_deriv (by norm_num [dPpoly]; ring)
theorem hasDerivAt_dPpoly (x : ℝ) : HasDerivAt dPpoly (-1.56) x := by
  have h := (hasDerivAt_const x (1.78:ℝ)).sub ((hasDerivAt_id' x).const_mul (1.56:ℝ))
  exact h.congr_deriv (by norm_num)
theorem hasDerivAt_PPpoly (x : ℝ) : HasDerivAt PPpoly (Ppoly x) x := by
  have h := ((hasDerivAt_pow 2 x).const_mul (0.89:ℝ)).sub ((hasDerivAt_pow 3 x).const_mul (0.26:ℝ))
  exact h.congr_deriv (by norm_num [Ppoly,LowBand.taper78]; ring)
theorem deriv_Ppoly : deriv Ppoly = dPpoly := funext fun x => (hasDerivAt_Ppoly x).deriv
theorem deriv_dPpoly : deriv dPpoly = fun _ => (-1.56 : ℝ) := funext fun x => (hasDerivAt_dPpoly x).deriv
theorem contDiff_Ppoly : ContDiff ℝ 2 Ppoly := by unfold Ppoly LowBand.taper78; fun_prop
theorem Ppoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ Ppoly x ∧ Ppoly x ≤ 1 :=
  Red.BD.Ppoly_mem_Icc h0 h1
theorem dPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ dPpoly x ∧ dPpoly x ≤ 2 := by
  unfold dPpoly
  constructor <;> linarith
theorem PPpoly_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : 0 ≤ PPpoly x ∧ PPpoly x ≤ 1 := by
  unfold PPpoly
  constructor <;> nlinarith [mul_nonneg (sq_nonneg x) (sub_nonneg.mpr h1),
    mul_nonneg h0 (sub_nonneg.mpr h1),pow_nonneg h0 3,sq_nonneg x]
end MT
end Taper78.BHB
#retaper BHB.MT.Ik BHB.MT.T4 BHB.MT.Wmain BHB.MT.Wprim
  BHB.MT.Ik_eq BHB.MT.Main1_eq BHB.MT.Main1_eq_ofReal BHB.MT.sum_l_dvd_prime
end
end Src_Taper78FirstBasic
section Src_Taper78FirstPerK
noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
namespace BHB.MT.PK
theorem _root_.Taper78.BHB.MT.PK.term2_alg {θ L ly X kR n N F s1 r ρ : ℝ} (W : Wt θ L ly X kR n N F s1 r ρ)
    {κ Hm Lam v dP P S1 LL0 LL1 C1 A A' : ℝ} (hC1 : 0 ≤ C1) (hA : 0 ≤ A) (hA' : 0 ≤ A')
    (hLam : |Lam| ≤ 2 * L) (hv0 : 0 ≤ v) (hv1 : v ≤ ly)
    (hdP : |dP| ≤ 2) (hP : |P| ≤ 1)
    (h1 : |S1 - n * X * (κ * Lam + Hm)| ≤ C1 * kR)
    (h0 : |LL0 - N * dP / ly| ≤ A * F * (r / ly + 1 / ly ^ 2))
    (h0' : |LL1 + N * P| ≤ A * F * (r + 1 / ly))
    (hb0 : |LL0| ≤ A' * N * F / ly) (hb1 : |LL1| ≤ A' * N * F) :
    |S1 * (v * LL0 + LL1) - κ * X * (Lam * (v * dP / ly - P))|
      ≤ (2 * C1 * A' + 3 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by
  have hρ1 := W.rho_ge_NF
  have hρ2 := W.rho_ge_F
  have hρ3 := W.one_le_rho
  obtain ⟨hθ, hθ1, hL, hly, hly1, hX, hk0, hkX, hkLX, hn0, hn1, hnN, hN, hF, hs, hr0, hr1, hρ⟩ := W
  have hL0 : 0 < L := by linarith
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hly0 : 0 < ly := by linarith
  have hκ : 0 ≤ |κ| := abs_nonneg κ
  have hHm : 0 ≤ |Hm| := abs_nonneg Hm
  have hvly : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  have hvly0 : 0 ≤ v / ly := div_nonneg hv0 hly0.le
  have hinv : 1 / ly ≤ 1 := by
    rw [div_le_one hly0]
    exact hly1
  have hinv0 : 0 ≤ 1 / ly := by positivity
  have e : S1 * (v * LL0 + LL1) - κ * X * (Lam * (v * dP / ly - P))
      = (S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)
        + X * Hm * (v * dP / ly - P)
        + n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P)) := by
    linear_combination (X * (κ * Lam + Hm) * (v * dP / ly - P)) * hnN
  rw [e]
  have hB : |v * LL0 + LL1| ≤ 2 * A' * N * F := by
    have h3 : |v * LL0| ≤ A' * N * F := by
      rw [abs_mul, abs_of_nonneg hv0]
      calc v * |LL0| ≤ v * (A' * N * F / ly) := mul_le_mul_of_nonneg_left hb0 hv0
        _ = (v / ly) * (A' * N * F) := by ring
        _ ≤ 1 * (A' * N * F) := mul_le_mul_of_nonneg_right hvly (by positivity)
        _ = A' * N * F := one_mul _
    have := abs_add_le (v * LL0) LL1
    linarith
  have p1 : |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)| ≤ 2 * C1 * A' * X * ρ := by
    calc |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)|
        ≤ (C1 * kR) * (2 * A' * N * F) := abs_mul_le_mul h1 hB
      _ ≤ (C1 * X) * (2 * A' * N * F) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hkX hC1) (by positivity)
      _ = 2 * C1 * A' * X * (N * F) := by ring
      _ ≤ 2 * C1 * A' * X * ρ := mul_le_mul_of_nonneg_left hρ1 (by positivity)
  have hm : |v * dP / ly - P| ≤ 3 := by
    have h3 : |v * dP / ly| ≤ 2 := by
      have e3 : v * dP / ly = (v / ly) * dP := by ring
      rw [e3, abs_mul, abs_of_nonneg hvly0]
      calc v / ly * |dP| ≤ 1 * (2) := mul_le_mul hvly hdP (abs_nonneg _) zero_le_one
        _ = 2 := one_mul _
    have := abs_sub (v * dP / ly) P
    linarith
  have p2 : |X * Hm * (v * dP / ly - P)| ≤ 3 * |Hm| * X * ρ := by
    have h3 : |X * Hm| ≤ X * |Hm| := by
      rw [abs_mul, abs_of_nonneg hX]
    calc |X * Hm * (v * dP / ly - P)| ≤ (X * |Hm|) * (3) := abs_mul_le_mul h3 hm
      _ = 3 * |Hm| * X * 1 := by ring
      _ ≤ 3 * |Hm| * X * ρ := mul_le_mul_of_nonneg_left hρ3 (by positivity)
  have hεB : |v * (LL0 - N * dP / ly) + (LL1 + N * P)| ≤ 2 * A * F * (r + 1 / ly) := by
    have h3 : |v * (LL0 - N * dP / ly)| ≤ A * F * (r + 1 / ly) := by
      rw [abs_mul, abs_of_nonneg hv0]
      calc v * |LL0 - N * dP / ly| ≤ v * (A * F * (r / ly + 1 / ly ^ 2)) :=
            mul_le_mul_of_nonneg_left h0 hv0
        _ = (v / ly) * (A * F * (r + 1 / ly)) := by
            field_simp
        _ ≤ 1 * (A * F * (r + 1 / ly)) := mul_le_mul_of_nonneg_right hvly (by positivity)
        _ = A * F * (r + 1 / ly) := one_mul _
    have := abs_add_le (v * (LL0 - N * dP / ly)) (LL1 + N * P)
    linarith
  have hS : |n * X * (κ * Lam + Hm)| ≤ X * (2 * |κ| * L + |Hm|) := by
    have h3 : |κ * Lam + Hm| ≤ 2 * |κ| * L + |Hm| := by
      have h4 := abs_add_le (κ * Lam) Hm
      have h5 : |κ * Lam| ≤ |κ| * (2 * L) := by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hLam hκ
      linarith
    rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hX]
    calc n * X * |κ * Lam + Hm| ≤ 1 * X * (2 * |κ| * L + |Hm|) :=
          mul_le_mul (mul_le_mul_of_nonneg_right hn1 hX) h3 (abs_nonneg _) (by positivity)
      _ = X * (2 * |κ| * L + |Hm|) := by ring
  have hθinv : 1 ≤ 1 / θ := by
    rw [le_div_iff₀ hθ]
    linarith
  have hLly : L / ly = 1 / θ := by
    rw [hly]
    field_simp
  have hkey : (2 * |κ| * L + |Hm|) * (r + 1 / ly) ≤ 2 * (|κ| / θ + |Hm|) * (1 + L * r) := by
    have hLr : 0 ≤ L * r := mul_nonneg hL0.le hr0
    have t3 : |κ| * (L * r) ≤ |κ| / θ * (L * r) := by
      have : |κ| * 1 ≤ |κ| * (1 / θ) := mul_le_mul_of_nonneg_left hθinv hκ
      have h9 : |κ| / θ = |κ| * (1 / θ) := by ring
      rw [h9]
      exact mul_le_mul_of_nonneg_right (by linarith) hLr
    have t4 : |Hm| * r ≤ |Hm| * 1 := mul_le_mul_of_nonneg_left hr1 hHm
    have t5 : |Hm| * (1 / ly) ≤ |Hm| * 1 := mul_le_mul_of_nonneg_left hinv hHm
    have t6 : 0 ≤ |Hm| * (L * r) := mul_nonneg hHm hLr
    have e1 : (2 * |κ| * L + |Hm|) * (r + 1 / ly)
        = 2 * (|κ| * (L * r)) + 2 * |κ| * (L / ly) + |Hm| * r + |Hm| * (1 / ly) := by ring
    have e2 : 2 * (|κ| / θ + |Hm|) * (1 + L * r)
        = 2 * (|κ| / θ * (L * r)) + 2 * |κ| * (1 / θ) + 2 * |Hm| + 2 * (|Hm| * (L * r)) := by ring
    rw [e1, e2, hLly]
    linarith
  have p3 : |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
      ≤ 4 * A * (|κ| / θ + |Hm|) * X * ρ := by
    calc |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
        ≤ (X * (2 * |κ| * L + |Hm|)) * (2 * A * F * (r + 1 / ly)) := abs_mul_le_mul hS hεB
      _ = 2 * A * X * F * ((2 * |κ| * L + |Hm|) * (r + 1 / ly)) := by ring
      _ ≤ 2 * A * X * F * (2 * (|κ| / θ + |Hm|) * (1 + L * r)) :=
          mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = 4 * A * (|κ| / θ + |Hm|) * X * (F * (1 + L * r)) := by ring
      _ ≤ 4 * A * (|κ| / θ + |Hm|) * X * ρ := mul_le_mul_of_nonneg_left hρ2 (by positivity)
  calc |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1) + X * Hm * (v * dP / ly - P)
        + n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))|
      ≤ |(S1 - n * X * (κ * Lam + Hm)) * (v * LL0 + LL1)| + |X * Hm * (v * dP / ly - P)|
        + |n * X * (κ * Lam + Hm) * (v * (LL0 - N * dP / ly) + (LL1 + N * P))| :=
        abs_add_three _ _ _
    _ ≤ 2 * C1 * A' * X * ρ + 3 * |Hm| * X * ρ + 4 * A * (|κ| / θ + |Hm|) * X * ρ :=
        add_le_add (add_le_add p1 p2) p3
    _ = (2 * C1 * A' + 3 * |Hm| + 4 * A * (|κ| / θ + |Hm|)) * X * ρ := by ring
end BHB.MT.PK
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.LL_Ppoly {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ,
    1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Taper78.BHB.Ppoly y kk d 0
          - (d : ℝ) / φ d * Taper78.BHB.MT.dPpoly (1 - Real.log kk / Real.log y) / Real.log y|
        ≤ A * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) ∧
      |LLsum Taper78.BHB.Ppoly y kk d 1 + (d : ℝ) / φ d * Taper78.BHB.Ppoly (1 - Real.log kk / Real.log y)|
        ≤ A * mobiusF (1 / 32) d * ((kk / y) ^ (1 / 32 : ℝ) + 1 / Real.log y) ∧
      |LLsum Taper78.BHB.Ppoly y kk d 2| ≤ A * mobiusF (1 / 32) d := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  have hB : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |Taper78.BHB.Ppoly x| + |deriv Taper78.BHB.Ppoly x| + |deriv (deriv Taper78.BHB.Ppoly) x| ≤ 5 := by
    intro x hx
    rw [Taper78.BHB.MT.deriv_Ppoly, Taper78.BHB.MT.deriv_dPpoly]
    obtain ⟨h1, h2⟩ := Taper78.BHB.MT.Ppoly_mem hx.1 hx.2
    obtain ⟨h3, h4⟩ := Taper78.BHB.MT.dPpoly_mem hx.1 hx.2
    rw [abs_of_nonneg h1, abs_of_nonneg h3]
    norm_num
    linarith
  refine ⟨|A| * (5), by positivity, fun y hy kk hk1 hky d hd => ?_⟩
  obtain ⟨a0, a1, a2⟩ := hA Taper78.BHB.Ppoly (5) Taper78.BHB.MT.contDiff_Ppoly Taper78.BHB.MT.Ppoly_zero hB y hy kk hk1 hky d hd
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < kk := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hx : Real.log (y / kk) / Real.log y = 1 - Real.log kk / Real.log y := by
    rw [Real.log_div hy0.ne' hk0.ne']
    field_simp
  rw [hx, Taper78.BHB.MT.deriv_Ppoly] at a0
  rw [hx] at a1
  have hF : 0 ≤ mobiusF (1 / 32) d := (mobiusF_pos (by norm_num) d).le
  have hr : 0 ≤ (kk / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hmono : ∀ t : ℝ, 0 ≤ t → A * (5) * mobiusF (1 / 32) d * t
      ≤ |A| * (5) * mobiusF (1 / 32) d * t := by
    intro t ht
    have : A ≤ |A| := le_abs_self A
    have h2 : 0 ≤ 5 * mobiusF (1 / 32) d * t := by positivity
    nlinarith
  refine ⟨le_trans a0 (hmono _ (by positivity)), le_trans a1 (hmono _ (by positivity)), ?_⟩
  have := hmono 1 zero_le_one
  simp only [mul_one] at this
  exact le_trans a2 this
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.LL_Ppoly_bound {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y → ∀ kk : ℝ,
    1 ≤ kk → kk ≤ y → ∀ d : ℕ, 1 ≤ d →
      |LLsum Taper78.BHB.Ppoly y kk d 0| ≤ A * ((d : ℝ) / φ d) * mobiusF (1 / 32) d / Real.log y ∧
      |LLsum Taper78.BHB.Ppoly y kk d 1| ≤ A * ((d : ℝ) / φ d) * mobiusF (1 / 32) d ∧
      |LLsum Taper78.BHB.Ppoly y kk d 2| ≤ A * mobiusF (1 / 32) d := by
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 1 / Real.log 2 := ⟨_, rfl⟩
  have hc0 : 0 < c := by
    rw [hc]
    positivity
  refine ⟨2 + A * (1 + c), by positivity, fun y hy kk hk1 hky d hd => ?_⟩
  obtain ⟨a0, a1, a2⟩ := hA y hy kk hk1 hky d hd
  have hy0 : 0 < y := by linarith
  have hk0 : 0 < kk := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have hlyc : 1 / Real.log y ≤ c := by
    rw [hc]
    exact one_div_le_one_div_of_le hlog2 (Real.log_le_log (by norm_num) hy)
  have hN1 : 1 ≤ (d : ℝ) / φ d := one_le_div_totient hd
  have hF1 : 1 ≤ mobiusF (1 / 32) d := one_le_mobiusF (by norm_num) d
  have hlk0 : 0 ≤ Real.log kk := Real.log_nonneg hk1
  have hlk1 : Real.log kk ≤ Real.log y := Real.log_le_log hk0 hky
  have hx0 : 0 ≤ 1 - Real.log kk / Real.log y := by
    rw [sub_nonneg, div_le_one hly]
    exact hlk1
  have hx1 : 1 - Real.log kk / Real.log y ≤ 1 := by
    have : 0 ≤ Real.log kk / Real.log y := div_nonneg hlk0 hly.le
    linarith
  obtain ⟨hd0, hd1⟩ := Taper78.BHB.MT.dPpoly_mem hx0 hx1
  obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem hx0 hx1
  have hr0 : 0 ≤ (kk / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
  have hr1 : (kk / y) ^ (1 / 32 : ℝ) ≤ 1 :=
    Real.rpow_le_one (by positivity) ((div_le_one hy0).mpr hky) (by norm_num)
  generalize (d : ℝ) / φ d = N at *
  generalize mobiusF (1 / 32) d = F at *
  generalize 1 - Real.log kk / Real.log y = x at *
  generalize (kk / y) ^ (1 / 32 : ℝ) = r at *
  generalize Real.log y = ly at *
  have hN0 : 0 < N := by linarith
  have hF0 : 0 < F := by linarith
  have hNF : F ≤ N * F := by
    have := mul_le_mul_of_nonneg_right hN1 hF0.le
    linarith
  have hAF : A * F ≤ A * (N * F) := mul_le_mul_of_nonneg_left hNF hA0
  have hc1 : 0 ≤ A * (1 + c) := by positivity
  refine ⟨?_, ?_, ?_⟩
  · have h1 : |LLsum Taper78.BHB.Ppoly y kk d 0| ≤ |LLsum Taper78.BHB.Ppoly y kk d 0 - N * Taper78.BHB.MT.dPpoly x / ly|
        + |N * Taper78.BHB.MT.dPpoly x / ly| := by
      have := abs_add_le (LLsum Taper78.BHB.Ppoly y kk d 0 - N * Taper78.BHB.MT.dPpoly x / ly) (N * Taper78.BHB.MT.dPpoly x / ly)
      rwa [sub_add_cancel] at this
    have h2 : |N * Taper78.BHB.MT.dPpoly x / ly| ≤ 2 * (N * F / ly) := by
      rw [abs_of_nonneg (by positivity)]
      have h4 : Taper78.BHB.MT.dPpoly x ≤ 2 * F := by nlinarith
      calc N * Taper78.BHB.MT.dPpoly x / ly = N / ly * Taper78.BHB.MT.dPpoly x := by ring
        _ ≤ N / ly * (2 * F) := mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 2 * (N * F / ly) := by ring
    have h3 : A * F * (r / ly + 1 / ly ^ 2) ≤ A * (1 + c) * (N * F / ly) := by
      have e1 : r / ly + 1 / ly ^ 2 = (r + 1 / ly) * (1 / ly) := by
        field_simp
      have e2 : (r + 1 / ly) * (1 / ly) ≤ (1 + c) * (1 / ly) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      calc A * F * (r / ly + 1 / ly ^ 2) = A * F * ((r + 1 / ly) * (1 / ly)) := by rw [e1]
        _ ≤ A * F * ((1 + c) * (1 / ly)) := mul_le_mul_of_nonneg_left e2 (by positivity)
        _ = A * (1 + c) * (1 / ly) * F := by ring
        _ ≤ A * (1 + c) * (1 / ly) * (N * F) := mul_le_mul_of_nonneg_left hNF (by positivity)
        _ = A * (1 + c) * (N * F / ly) := by ring
    calc |LLsum Taper78.BHB.Ppoly y kk d 0| ≤ A * F * (r / ly + 1 / ly ^ 2) + 2 * (N * F / ly) := by
          linarith
      _ ≤ A * (1 + c) * (N * F / ly) + 2 * (N * F / ly) := by linarith
      _ = (2 + A * (1 + c)) * N * F / ly := by ring
  · have h1 : |LLsum Taper78.BHB.Ppoly y kk d 1| ≤ |LLsum Taper78.BHB.Ppoly y kk d 1 + N * Taper78.BHB.Ppoly x|
        + |N * Taper78.BHB.Ppoly x| := by
      have := abs_sub (LLsum Taper78.BHB.Ppoly y kk d 1 + N * Taper78.BHB.Ppoly x) (N * Taper78.BHB.Ppoly x)
      rwa [add_sub_cancel_right] at this
    have h2 : |N * Taper78.BHB.Ppoly x| ≤ 2 * (N * F) := by
      rw [abs_of_nonneg (by positivity)]
      have h4 : Taper78.BHB.Ppoly x ≤ 2 * F := by nlinarith
      calc N * Taper78.BHB.Ppoly x ≤ N * (2 * F) := mul_le_mul_of_nonneg_left h4 hN0.le
        _ = 2 * (N * F) := by ring
    have h3 : A * F * (r + 1 / ly) ≤ A * (1 + c) * (N * F) := by
      calc A * F * (r + 1 / ly) ≤ A * F * (1 + c) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = A * (1 + c) * F := by ring
        _ ≤ A * (1 + c) * (N * F) := mul_le_mul_of_nonneg_left hNF hc1
    calc |LLsum Taper78.BHB.Ppoly y kk d 1| ≤ A * F * (r + 1 / ly) + 2 * (N * F) := by linarith
      _ ≤ A * (1 + c) * (N * F) + 2 * (N * F) := by linarith
      _ = (2 + A * (1 + c)) * N * F := by ring
  · refine le_trans a2 ?_
    have h5 : A * 1 ≤ A * (1 + c) := mul_le_mul_of_nonneg_left (by linarith) hA0
    have h6 : A * F ≤ (2 + A * (1 + c)) * F :=
      mul_le_mul_of_nonneg_right (by linarith) hF0.le
    exact h6
end BHB.MT
namespace BHB.MT.PK
theorem _root_.Taper78.BHB.MT.PK.abs_dPpoly_le {θ T : ℝ} {k : ℕ} (st : Setup θ T k) : |Taper78.BHB.MT.dPpoly (xk θ T k)| ≤ 2 := by
  obtain ⟨h0, h1⟩ := Taper78.BHB.MT.dPpoly_mem st.hx0 st.hx1
  rw [abs_of_nonneg h0]
  exact h1
end BHB.MT.PK
namespace BHB.MT.PK
theorem _root_.Taper78.BHB.MT.PK.abs_Ppoly_le {θ T : ℝ} {k : ℕ} (st : Setup θ T k) : |Taper78.BHB.Ppoly (xk θ T k)| ≤ 1 := by
  obtain ⟨h0, h1⟩ := Taper78.BHB.MT.Ppoly_mem st.hx0 st.hx1
  rw [abs_of_nonneg h0]
  exact h1
end BHB.MT.PK
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term1 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S2 w T k * LLsum Taper78.BHB.Ppoly (ymol θ T) k k 0
          - w.kap1 * Xk T k
            * ((L0 T + Real.log k) ^ 2 / 2 * Taper78.BHB.MT.dPpoly (xk θ T k) / Real.log (ymol θ T))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₂, T₂, h2⟩ := S2_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
  refine ⟨|C₂| * A' / θ + 2 * |w.kap1| * A / θ ^ 2, max T₂ (PK.T0 θ), fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 (le_trans (le_max_right _ _) hT) hk
  have W := st.wt hθ hθ1
  have a2 := h2 T (le_trans (le_max_left _ _) hT) k st.hk1 st.hkT
  rw [log_Xk st.hT0 st.hk1] at a2
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨b0, -, -⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨c0, -, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a2' : |S2 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k * (L0 T + Real.log k) ^ 2 / 2|
      ≤ |C₂| * Xk T k * Real.log T * s1 k := by
    refine le_trans a2 ?_
    have h0 : 0 ≤ Xk T k * Real.log T * s1 k :=
      mul_nonneg (mul_nonneg st.hX.le (by linarith [st.hL1])) (by linarith [st.hs])
    have := PK.le_abs_mul C₂ h0
    calc C₂ * Xk T k * Real.log T * s1 k = C₂ * (Xk T k * Real.log T * s1 k) := by ring
      _ ≤ |C₂| * (Xk T k * Real.log T * s1 k) := this
      _ = |C₂| * Xk T k * Real.log T * s1 k := by ring
  exact PK.term1_alg W (abs_nonneg _) hA0 hA'0 (PK.abs_Lam_le st) a2' b0 c0
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term2 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S1 w T k * (Real.log k * LLsum Taper78.BHB.Ppoly (ymol θ T) k k 0 + LLsum Taper78.BHB.Ppoly (ymol θ T) k k 1)
          - w.kap1 * Xk T k
            * ((L0 T + Real.log k)
                * (Real.log k * Taper78.BHB.MT.dPpoly (xk θ T k) / Real.log (ymol θ T) - Taper78.BHB.Ppoly (xk θ T k)))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := S1_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
  refine ⟨2 * |C₁| * A' + 3 * |mom1 (Hsym w.h)|
      + 4 * A * (|w.kap1| / θ + |mom1 (Hsym w.h)|), max T₁ (PK.T0 θ), fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 (le_trans (le_max_right _ _) hT) hk
  have W := st.wt hθ hθ1
  have a1 := h1 T (le_trans (le_max_left _ _) hT) k st.hk1 st.hkT
  rw [log_Xk st.hT0 st.hk1] at a1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨b0, b1, -⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨c0, Taper78.BHB.c1, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a1' : |S1 w T k - (φ k : ℝ) / k * Xk T k
        * (w.kap1 * (L0 T + Real.log k) + mom1 (Hsym w.h))| ≤ |C₁| * k :=
    le_trans a1 (PK.le_abs_mul C₁ (Nat.cast_nonneg k))
  exact Taper78.BHB.MT.PK.term2_alg W (abs_nonneg _) hA0 hA'0 (PK.abs_Lam_le st) st.hv0 st.hv1
    (Taper78.BHB.MT.PK.abs_dPpoly_le st) (Taper78.BHB.MT.PK.abs_Ppoly_le st) a1' b0 b1 c0 Taper78.BHB.c1
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term3 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |S0 w T k * (Real.log k * LLsum Taper78.BHB.Ppoly (ymol θ T) k k 1 + LLsum Taper78.BHB.Ppoly (ymol θ T) k k 2)
          + w.kap1 * Xk T k * (Real.log k * Taper78.BHB.Ppoly (xk θ T k))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₀', h0⟩ := S0_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
  refine ⟨7 * |C₀'| * (A' + A) + 2 * |w.kap1| * A, PK.T0 θ, fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 hT hk
  have W := st.wt hθ hθ1
  have a0 := h0 T st.hT0 k st.hk1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast st.hk1
  obtain ⟨-, b1, b2⟩ := hA (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  obtain ⟨-, Taper78.BHB.c1, -⟩ := hA' (ymol θ T) st.hy2 k hk1R st.hky k st.hk1
  have a0' : |S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k| ≤ |C₀'| * k :=
    le_trans a0 (PK.le_abs_mul C₀' (Nat.cast_nonneg k))
  exact PK.term3_alg W (abs_nonneg _) hA0 hA'0 st.hv0 st.hv1 a0' b1 b2 Taper78.BHB.c1
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term4a (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / Real.log (ymol θ T)
          * ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
              vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C0, h0⟩ := S0_asymp w
  obtain ⟨Cp, hCp⟩ := Sp_asymp w
  obtain ⟨A, hA0, hA⟩ := Taper78.BHB.MT.LL_Ppoly hM
  obtain ⟨A', hA'0, hA'⟩ := Taper78.BHB.MT.LL_Ppoly_bound hM
  obtain ⟨As, hAs⟩ := sum_primes_log_sq_div_le
  refine ⟨168 * (|C0| + |Cp|) * A' * |As| + 36 * |w.kap1| * A * |As|, PK.T0 θ,
    fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 hT hk
  have W := st.wt hθ hθ1
  have hk1 := st.hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hk1R : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hy0 : 0 < ymol θ T := by linarith [st.hy2]
  have hly0 : 0 < Real.log (ymol θ T) := by linarith [st.hly1]
  have hCs : 0 ≤ |C0| + |Cp| := by positivity
  have hF0 : 0 < mobiusF (1 / 32) k := mobiusF_pos (by norm_num) k
  have hz1 : 1 ≤ ymol θ T / k := by
    rw [le_div_iff₀ hk0]
    linarith [st.hky]
  have hterm : ∀ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
      |Real.log p ^ 2 * (S0 w T k + Sp w T k p)
          * (-(1 / (p : ℝ)) * LLsum Taper78.BHB.Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0)
        + w.kap1 * Xk T k / Real.log (ymol θ T)
          * (vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)))|
      ≤ Real.log p ^ 2 / p
          * (6 * (|C0| + |Cp|) * A' * ((k : ℝ) / φ k) * mobiusF (1 / 32) k * k
            / Real.log (ymol θ T))
        + (Real.log p ^ 2 / p * ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ))
          * (6 * |w.kap1| * A * Xk T k * mobiusF (1 / 32) k / Real.log (ymol θ T))
        + Real.log p ^ 2 / p
          * (6 * |w.kap1| * A * Xk T k * mobiusF (1 / 32) k / Real.log (ymol θ T) ^ 2) := by
    intro p hpP
    obtain ⟨hpI, hpp, hpk⟩ := Finset.mem_filter.mp hpP
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hpz : (p : ℝ) ≤ ymol θ T / k :=
      le_trans (Nat.cast_le.mpr (Finset.mem_Icc.mp hpI).2) (Nat.floor_le (by positivity))
    have hkpy : (k : ℝ) * p ≤ ymol θ T := by
      rw [le_div_iff₀ hk0] at hpz
      linarith
    have hkp1 : (1 : ℝ) ≤ (k : ℝ) * p := by nlinarith
    have hkpn : 1 ≤ k * p :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) hpp.ne_zero)
    obtain ⟨b0, -, -⟩ := hA (ymol θ T) st.hy2 ((k : ℝ) * p) hkp1 hkpy (k * p) hkpn
    obtain ⟨c0, -, -⟩ := hA' (ymol θ T) st.hy2 ((k : ℝ) * p) hkp1 hkpy (k * p) hkpn
    rw [div_totient_mul_prime hk1 hpp hpk] at b0 c0
    have hxp : 1 - Real.log ((k : ℝ) * p) / Real.log (ymol θ T)
        = xk θ T k - Real.log p / Real.log (ymol θ T) := by
      unfold xk
      rw [Real.log_mul hk0.ne' hp0.ne']
      ring
    have hrp : (k : ℝ) * p / ymol θ T = (p : ℝ) / (ymol θ T / k) := by
      field_simp
    rw [hxp, hrp] at b0
    have hFp := mobiusF_mul_prime_le hk1 hpp hpk
    have hrp0 : 0 ≤ ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ) :=
      Real.rpow_nonneg (by positivity) _
    have hNq : 0 ≤ (k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1)) := by positivity
    have b0' : |LLsum Taper78.BHB.Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0
          - (k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1))
            * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)) / Real.log (ymol θ T)|
        ≤ A * (3 * mobiusF (1 / 32) k)
          * (((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ) / Real.log (ymol θ T)
            + 1 / Real.log (ymol θ T) ^ 2) := by
      refine le_trans b0 ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFp hA0) (by positivity)
    have c0' : |LLsum Taper78.BHB.Ppoly (ymol θ T) ((k : ℝ) * p) (k * p) 0|
        ≤ A' * ((k : ℝ) / φ k * ((p : ℝ) / ((p : ℝ) - 1))) * (3 * mobiusF (1 / 32) k)
          / Real.log (ymol θ T) := by
      refine le_trans c0 ?_
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hFp (mul_nonneg hA'0 hNq)) hly0.le
    have hq1 : 1 ≤ (p : ℝ) / ((p : ℝ) - 1) := by
      rw [le_div_iff₀ hp1]
      linarith
    have hq2 : (p : ℝ) / ((p : ℝ) - 1) ≤ 2 := by
      rw [div_le_iff₀ hp1]
      linarith
    have hS : |S0 w T k + Sp w T k p
          - (φ k : ℝ) / k * w.kap1 * Xk T k * ((p : ℝ) / ((p : ℝ) - 1))|
        ≤ (|C0| + |Cp|) * k := by
      have e : S0 w T k + Sp w T k p
            - (φ k : ℝ) / k * w.kap1 * Xk T k * ((p : ℝ) / ((p : ℝ) - 1))
          = (S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k)
            + (Sp w T k p - (φ k : ℝ) / k * w.kap1 * Xk T k / ((p : ℝ) - 1)) := by
        field_simp
        ring
      rw [e]
      have a0 := le_trans (h0 T st.hT0 k hk1) (PK.le_abs_mul C0 hk0.le)
      have ap := le_trans (hCp T st.hT0 k hk1 p hpp hpk) (PK.le_abs_mul Cp hk0.le)
      have := abs_add_le (S0 w T k - (φ k : ℝ) / k * w.kap1 * Xk T k)
        (Sp w T k p - (φ k : ℝ) / k * w.kap1 * Xk T k / ((p : ℝ) - 1))
      linarith
    have hvp : vp p = Real.log p ^ 2 * ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 / p := by
      unfold vp
      field_simp
    exact PK.term4a_alg W hCs hA0 hA'0 hp0 hq1 hq2 (sq_nonneg _) hrp0 hvp hS b0' c0'
  unfold Taper78.BHB.MT.T4
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_mul]
  have hsub : (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k)
      ⊆ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter Nat.Prime := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    exact ⟨hp.1, hp.2.1⟩
  obtain ⟨s1', s2'⟩ := hAs (ymol θ T / k) hz1
  have hlz0 : 0 ≤ Real.log (ymol θ T / k) := Real.log_nonneg hz1
  have hlz : Real.log (ymol θ T / k) ≤ Real.log (ymol θ T) := by
    apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ hk0]
    nlinarith
  have hSa : ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
        Real.log p ^ 2 / p ≤ |As| * (1 + Real.log (ymol θ T / k)) ^ 2 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      (le_trans s1' (PK.le_abs_mul As (sq_nonneg _)))
    intro p _ _
    positivity
  have hSb : ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
        Real.log p ^ 2 / p * ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ)
      ≤ |As| * (1 + Real.log (ymol θ T / k)) := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub ?_)
      (le_trans s2' (PK.le_abs_mul As (by linarith)))
    intro p _ _
    have : 0 ≤ ((p : ℝ) / (ymol θ T / k)) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (by positivity) _
    positivity
  exact PK.term4a_sum_alg W hCs hA0 hA'0 (abs_nonneg As) hlz0 hlz hSa hSb
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term4b {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
            vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T))
          - Real.log (ymol θ T) ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)|
        ≤ C * Real.log (ymol θ T) := by
  obtain ⟨A, hA⟩ := sum_prime_weight
  refine ⟨6 * |A|, PK.T0 θ, fun T hT k hk => ?_⟩
  have st := PK.setup hθ hθ1 hT hk
  have hk1 := st.hk1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hy0 : 0 < ymol θ T := by linarith [st.hy2]
  have hly1 := st.hly1
  have hv0 := st.hv0
  have hv1 := st.hv1
  set ly := Real.log (ymol θ T) with hly
  set v := Real.log (k : ℝ) with hv
  set x := xk θ T k with hx
  have hxdef : x = 1 - v / ly := rfl
  set V := Real.log (ymol θ T / k) with hV
  have hVdef : V = ly - v := Real.log_div hy0.ne' hk0.ne'
  have hly0 : 0 < ly := by linarith
  have hVx : V = x * ly := by
    rw [hVdef, hxdef]
    field_simp
  have hV0 : 0 ≤ V := by
    rw [hVdef]
    linarith
  have hexp : Real.exp V = ymol θ T / k := Real.exp_log (by positivity)
  have hGc : ContDiff ℝ 1 (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) := by
    unfold Taper78.BHB.MT.dPpoly
    fun_prop
  have hGd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) (1.56 / ly) s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => x - s / ly) (-(1 / ly)) s :=
      ((hasDerivAt_id' s).div_const ly).const_sub x
    have h2 := (Taper78.BHB.MT.hasDerivAt_dPpoly (x - s / ly)).comp s h1
    have h3 : HasDerivAt (Taper78.BHB.MT.dPpoly ∘ fun s : ℝ => x - s / ly) (1.56 / ly) s :=
      h2.congr_deriv (by ring)
    exact h3
  have hM : ∀ s ∈ Set.Icc 0 V, |Taper78.BHB.MT.dPpoly (x - s / ly)| ≤ 2 := by
    intro s hs
    have h1 : 0 ≤ x - s / ly := by
      rw [sub_nonneg, div_le_iff₀ hly0, ← hVx]
      exact hs.2
    have h2 : x - s / ly ≤ 1 := by
      have h3 : 0 ≤ s / ly := div_nonneg hs.1 hly0.le
      have h4 : x ≤ 1 := st.hx1
      linarith
    obtain ⟨h3, h4⟩ := Taper78.BHB.MT.dPpoly_mem h1 h2
    rw [abs_of_nonneg h3]
    exact h4
  have hM1 : ∀ s ∈ Set.Icc 0 V, |deriv (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) s| ≤ 1.56 / ly := by
    intro s _
    rw [(hGd s).deriv, abs_of_nonneg (by positivity)]
  have h := hA k hk1 (fun s : ℝ => Taper78.BHB.MT.dPpoly (x - s / ly)) hGc V (2) (1.56 / ly) hV0 hM hM1
  rw [hexp] at h
  have hint : ∫ s in (0 : ℝ)..V, s * Taper78.BHB.MT.dPpoly (x - s / ly) = ly ^ 2 * Taper78.BHB.MT.PPpoly x := by
    have hΦ : ∀ s ∈ Set.uIcc 0 V,
        HasDerivAt (fun s : ℝ => (1.78 - 1.56*x) / 2 * s ^ 2 + s ^ 3 / (3 * ly / 1.56))
          (s * Taper78.BHB.MT.dPpoly (x - s / ly)) s := by
      intro s _
      have h1 := ((hasDerivAt_pow 2 s).const_mul ((1.78 - 1.56*x) / 2)).fun_add
        ((hasDerivAt_pow 3 s).div_const (3 * ly / 1.56))
      refine h1.congr_deriv ?_
      unfold Taper78.BHB.MT.dPpoly
      norm_num
      field_simp
      ring
    have hcont : Continuous (fun s : ℝ => s * Taper78.BHB.MT.dPpoly (x - s / ly)) := by
      unfold Taper78.BHB.MT.dPpoly
      fun_prop
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ (hcont.intervalIntegrable _ _)]
    rw [hVx]
    unfold Taper78.BHB.MT.PPpoly
    field_simp
    ring
  rw [hint] at h
  have hbound : A * (2 * (1 + V + v) + 1.56 / ly * V ^ 2) ≤ 6 * |A| * ly := by
    have h2 : V ≤ ly := by
      rw [hVdef]
      linarith
    have h3 : 1.56 / ly * V ^ 2 ≤ 1.56*ly := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hly0]
      nlinarith
    have h4 : V + v = ly := by
      rw [hVdef]
      ring
    have h1 : 2 * (1 + V + v) + 1.56 / ly * V ^ 2 ≤ 6 * ly := by linarith
    have h0 : 0 ≤ 2 * (1 + V + v) + 1.56 / ly * V ^ 2 := by positivity
    calc A * (2 * (1 + V + v) + 1.56 / ly * V ^ 2)
        ≤ |A| * (2 * (1 + V + v) + 1.56 / ly * V ^ 2) := PK.le_abs_mul A h0
      _ ≤ |A| * (6 * ly) := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = 6 * |A| * ly := by ring
  exact le_trans h hbound
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.term4 (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k * (Real.log (ymol θ T) * Taper78.BHB.MT.PPpoly (xk θ T k))|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := Taper78.BHB.MT.term4a w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := Taper78.BHB.MT.term4b hθ hθ1
  refine ⟨C₁ + |w.kap1| * |C₂|, max (max T₁ T₂) (Real.exp (1 / θ)), fun T hT k hk => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hTone : 1 ≤ T := le_trans (Real.one_le_exp (by positivity)) hTe
  have hly : 1 ≤ Real.log (ymol θ T) := by
    rw [log_ymol hT0]
    have h : 1 / θ ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]
      exact hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h hθ.le
  have hly0 : Real.log (ymol θ T) ≠ 0 := by linarith
  have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
  have hX : 0 ≤ Xk T k := (Xk_pos hT0 hk1).le
  have hρ : 1 ≤ rho θ T k := one_le_rho hTone hk1
  have a := h1 T hT1 k hk
  have b := h2 T hT2 k hk
  set Sg := ∑ p ∈ (Finset.Icc 1 ⌊ymol θ T / k⌋₊).filter (fun p => p.Prime ∧ ¬ p ∣ k),
    vp p * Taper78.BHB.MT.dPpoly (xk θ T k - Real.log p / Real.log (ymol θ T)) with hSg
  set ly := Real.log (ymol θ T) with hlydef
  have e : Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k * (ly * Taper78.BHB.MT.PPpoly (xk θ T k))
      = (Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / ly * Sg)
        - w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)) := by
    field_simp
    ring
  rw [e]
  have hb' : |w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k))|
      ≤ |w.kap1| * |C₂| * Xk T k := by
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hX, abs_of_pos (by linarith : (0 : ℝ) < ly)]
    have hb2 : |Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)| ≤ |C₂| * ly :=
      le_trans b (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    calc |w.kap1| * Xk T k / ly * |Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k)|
        ≤ |w.kap1| * Xk T k / ly * (|C₂| * ly) :=
          mul_le_mul_of_nonneg_left hb2 (by positivity)
      _ = |w.kap1| * |C₂| * Xk T k := by
          field_simp
  have hC₂ : 0 ≤ |w.kap1| * |C₂| * Xk T k := by positivity
  calc |(Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / ly * Sg)
        - w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k))|
      ≤ |Taper78.BHB.MT.T4 w θ T k + w.kap1 * Xk T k / ly * Sg|
        + |w.kap1 * Xk T k / ly * (Sg - ly ^ 2 * Taper78.BHB.MT.PPpoly (xk θ T k))| := abs_sub _ _
    _ ≤ C₁ * Xk T k * rho θ T k + |w.kap1| * |C₂| * Xk T k := add_le_add a hb'
    _ ≤ C₁ * Xk T k * rho θ T k + |w.kap1| * |C₂| * Xk T k * rho θ T k := by
        have := mul_le_mul_of_nonneg_left hρ hC₂
        rw [mul_one] at this
        linarith
    _ = (C₁ + |w.kap1| * |C₂|) * Xk T k * rho θ T k := by ring
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Ik_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ} (hM : MobiusHyp C₀) :
    ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T → ∀ k ∈ Krange θ T,
      |Taper78.BHB.MT.Ik w θ T k
          - w.kap1 * Xk T k * Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) (Real.log k)|
        ≤ C * Xk T k * rho θ T k := by
  obtain ⟨C₁, T₁, h1⟩ := Taper78.BHB.MT.term1 w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := Taper78.BHB.MT.term2 w hθ hθ1 hM
  obtain ⟨C₃, T₃, h3⟩ := Taper78.BHB.MT.term3 w hθ hθ1 hM
  obtain ⟨C₄, T₄, h4⟩ := Taper78.BHB.MT.term4 w hθ hθ1 hM
  refine ⟨C₁ + C₂ + C₃ + C₄, max (max (max T₁ T₂) (max T₃ T₄)) 1, fun T hT k hk => ?_⟩
  have hT1 : T₁ ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T :=
    le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_left _ _)) hT
  have hT4 : T₄ ≤ T :=
    le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_left _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le one_pos (le_trans (le_max_right _ _) hT)
  have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
  have a1 := h1 T hT1 k hk
  have a2 := h2 T hT2 k hk
  have a3 := h3 T hT3 k hk
  have a4 := h4 T hT4 k hk
  rw [Taper78.BHB.MT.Ik_eq w θ hT0 hk1]
  set y := ymol θ T with hy
  set ly := Real.log y with hly
  set v := Real.log (k : ℝ) with hv
  set X := Xk T k with hXdef
  set κ := w.kap1 with hκ
  set t1 := S2 w T k * LLsum Taper78.BHB.Ppoly y k k 0 with ht1
  set t2 := S1 w T k * (v * LLsum Taper78.BHB.Ppoly y k k 0 + LLsum Taper78.BHB.Ppoly y k k 1) with ht2
  set t3 := S0 w T k * (v * LLsum Taper78.BHB.Ppoly y k k 1 + LLsum Taper78.BHB.Ppoly y k k 2) with ht3
  set t4 := Taper78.BHB.MT.T4 w θ T k with ht4
  have hx : xk θ T k = 1 - v / ly := rfl
  rw [hx] at a1 a2 a3 a4
  have e : t1 - t2 - t3 + t4 - κ * X * Taper78.BHB.MT.Wmain (L0 T) ly v
      = (t1 - κ * X * ((L0 T + v) ^ 2 / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly))
        - (t2 - κ * X * ((L0 T + v) * (v * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly - Taper78.BHB.Ppoly (1 - v / ly))))
        - (t3 + κ * X * (v * Taper78.BHB.Ppoly (1 - v / ly)))
        + (t4 + κ * X * (ly * Taper78.BHB.MT.PPpoly (1 - v / ly))) := by
    unfold Taper78.BHB.MT.Wmain
    ring
  rw [e]
  have tri : ∀ a b c d : ℝ, |a - b - c + d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    calc |a - b - c + d| ≤ |a - b - c| + |d| := abs_add_le _ _
      _ ≤ |a - b| + |c| + |d| := by
          have := abs_sub (a - b) c
          linarith
      _ ≤ |a| + |b| + |c| + |d| := by
          have := abs_sub a b
          linarith
  refine le_trans (tri _ _ _ _) ?_
  have : (C₁ + C₂ + C₃ + C₄) * X * rho θ T k
      = C₁ * X * rho θ T k + C₂ * X * rho θ T k + C₃ * X * rho θ T k + C₄ * X * rho θ T k := by
    ring
  rw [this]
  exact add_le_add (add_le_add (add_le_add a1 a2) a3) a4
end BHB.MT
end
end Src_Taper78FirstPerK
section Src_Taper78FirstSumK
noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
namespace BHB.MT.SK
def _root_.Taper78.BHB.MT.SK.Wder (L₀ ly v : ℝ) : ℝ :=
  -v * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly + 1.56 * ((L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2) + 3 * Taper78.BHB.Ppoly (1 - v / ly)
    - (L₀ + 2 * v) * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly
end BHB.MT.SK
namespace BHB.MT.SK
theorem _root_.Taper78.BHB.MT.SK.hasDerivAt_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Taper78.BHB.MT.Wmain L₀ ly) (Taper78.BHB.MT.SK.Wder L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hdP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.dPpoly (1 - v / ly)) (-1.56 * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_dPpoly (1 - v / ly)).comp v hx
    exact this
  have hP : HasDerivAt (fun v : ℝ => Taper78.BHB.Ppoly (1 - v / ly)) (Taper78.BHB.MT.dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.PPpoly (1 - v / ly)) (Taper78.BHB.Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2))
      ((1 / (2 * ly) : ℝ) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => L₀ + 2 * v) (2 * 1) v :=
    ((hasDerivAt_id' v).const_mul 2).const_add L₀
  have h := ((hA.fun_mul hdP).fun_add (hB.fun_mul hP)).fun_sub (hPP.const_mul ly)
  have e : Taper78.BHB.MT.Wmain L₀ ly = fun v : ℝ =>
      (1 / (2 * ly) : ℝ) * (L₀ ^ 2 - v ^ 2) * Taper78.BHB.MT.dPpoly (1 - v / ly)
        + (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) - ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
    funext v
    unfold Taper78.BHB.MT.Wmain
    field_simp
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MT.SK.Wder
  field_simp
  ring
end BHB.MT.SK
namespace BHB.MT.SK
theorem _root_.Taper78.BHB.MT.SK.Wmain_Wder_abs_le {θ L L₀ v : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hL : 1 / θ ≤ L)
    (hL0 : 0 ≤ L₀) (hL0L : L₀ ≤ L) (hv0 : 0 ≤ v) (hv1 : v ≤ θ * L) :
    |Taper78.BHB.MT.Wmain L₀ (θ * L) v| ≤ (10 + 10 / θ + 1 / θ ^ 2) * L ∧
      |Taper78.BHB.MT.SK.Wder L₀ (θ * L) v| ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
  have hr0 : 0 < 1 / θ := by positivity
  have hLpos : 0 < L := lt_of_lt_of_le hr0 hL
  obtain ⟨ly, hly⟩ : ∃ ly : ℝ, ly = θ * L := ⟨_, rfl⟩
  rw [← hly] at hv1 ⊢
  have hly0 : 0 < ly := by rw [hly]; positivity
  have hlyL : ly ≤ L := by rw [hly]; nlinarith
  have hvL : v ≤ L := le_trans hv1 hlyL
  have hq0 : 0 ≤ v / ly := div_nonneg hv0 hly0.le
  have hq1 : v / ly ≤ 1 := (div_le_one hly0).mpr hv1
  obtain ⟨hP0, hP1⟩ := Taper78.BHB.MT.Ppoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hD0, hD1⟩ := Taper78.BHB.MT.dPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  obtain ⟨hQ0, hQ1⟩ := Taper78.BHB.MT.PPpoly_mem (sub_nonneg.mpr hq1) (by linarith : 1 - v / ly ≤ 1)
  have hLly : L / ly = 1 / θ := by
    rw [hly]
    field_simp
  have hLly2 : L ^ 2 / ly ^ 2 = 1 / θ ^ 2 := by
    rw [hly]
    field_simp
  have hL0ly : L₀ / ly ≤ 1 / θ := by
    rw [← hLly]
    exact div_le_div_of_nonneg_right hL0L hly0.le
  have hL0ly0 : 0 ≤ L₀ / ly := div_nonneg hL0 hly0.le
  have ha : |(L₀ ^ 2 - v ^ 2) / 2| ≤ L ^ 2 / 2 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hD : |Taper78.BHB.MT.dPpoly (1 - v / ly)| ≤ 2 := by
    rw [abs_of_nonneg hD0]
    exact hD1
  constructor
  ·
    have e : Taper78.BHB.MT.Wmain L₀ ly v = (L₀ ^ 2 - v ^ 2) / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly
        + (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) - ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
      unfold Taper78.BHB.MT.Wmain
      ring
    have t1 : |(L₀ ^ 2 - v ^ 2) / 2 * Taper78.BHB.MT.dPpoly (1 - v / ly) / ly| ≤ 1 * (1 / θ) * L := by
      rw [abs_div, abs_mul, abs_of_pos hly0]
      calc |(L₀ ^ 2 - v ^ 2) / 2| * |Taper78.BHB.MT.dPpoly (1 - v / ly)| / ly
          ≤ L ^ 2 / 2 * (2) / ly := by
            apply div_le_div_of_nonneg_right _ hly0.le
            exact mul_le_mul ha hD (abs_nonneg _) (by positivity)
        _ = 1 * (L / ly) * L := by ring
        _ = 1 * (1 / θ) * L := by rw [hLly]
    have t2a : 0 ≤ (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) := mul_nonneg (by linarith) hP0
    have t2b : (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) ≤ 3 * L := by
      calc (L₀ + 2 * v) * Taper78.BHB.Ppoly (1 - v / ly) ≤ (3 * L) * 1 :=
            mul_le_mul (by linarith) hP1 hP0 (by linarith)
        _ = 3 * L := by ring
    have t3a : 0 ≤ ly * Taper78.BHB.MT.PPpoly (1 - v / ly) := mul_nonneg hly0.le hQ0
    have t3b : ly * Taper78.BHB.MT.PPpoly (1 - v / ly) ≤ L := by
      calc ly * Taper78.BHB.MT.PPpoly (1 - v / ly) ≤ L * 1 := mul_le_mul hlyL hQ1 hQ0 hLpos.le
        _ = L := by ring
    have hC : 1 * (1 / θ) * L + 3 * L + L ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := by
      have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
      have h2 : 1 * (1 / θ) + 3 + 1 ≤ 10 + 10 / θ + 1 / θ ^ 2 := by
        have : 10 / θ = 10 * (1 / θ) := by ring
        rw [this]
        linarith
      calc 1 * (1 / θ) * L + 3 * L + L = (1 * (1 / θ) + 3 + 1) * L := by ring
        _ ≤ (10 + 10 / θ + 1 / θ ^ 2) * L := mul_le_mul_of_nonneg_right h2 hLpos.le
    rw [e]
    have t1' := abs_le.mp t1
    rw [abs_le]
    constructor <;> linarith [t1'.1, t1'.2]
  ·
    have e : Taper78.BHB.MT.SK.Wder L₀ ly v = -(v / ly) * Taper78.BHB.MT.dPpoly (1 - v / ly) + 1.56 * ((L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2)
        + 3 * Taper78.BHB.Ppoly (1 - v / ly) - (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) := by
      unfold Taper78.BHB.MT.SK.Wder
      ring
    have t1a : 0 ≤ v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) := mul_nonneg hq0 hD0
    have t1b : v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ 2 := by
      calc v / ly * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ 1 * (2) := mul_le_mul hq1 hD1 hD0 zero_le_one
        _ = 2 := by ring
    have t2 : |(L₀ ^ 2 - v ^ 2) / 2 / ly ^ 2| ≤ 1 / 2 * (1 / θ ^ 2) := by
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < ly ^ 2)]
      calc |(L₀ ^ 2 - v ^ 2) / 2| / ly ^ 2 ≤ L ^ 2 / 2 / ly ^ 2 :=
            div_le_div_of_nonneg_right ha (by positivity)
        _ = 1 / 2 * (L ^ 2 / ly ^ 2) := by ring
        _ = 1 / 2 * (1 / θ ^ 2) := by rw [hLly2]
    have t4a : 0 ≤ (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) :=
      mul_nonneg (by linarith) hD0
    have t4b : (L₀ / ly + 2 * (v / ly)) * Taper78.BHB.MT.dPpoly (1 - v / ly) ≤ (1 / θ + 2) * (2) :=
      mul_le_mul (by linarith) hD1 hD0 (by linarith)
    have h1 : 0 ≤ 1 / θ ^ 2 := by positivity
    have h10 : 10 / θ = 10 * (1 / θ) := by ring
    rw [e, h10]
    have t2' := abs_le.mp t2
    rw [abs_le]
    constructor <;> linarith [t2'.1, t2'.2]
end BHB.MT.SK
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.hasDerivAt_Wprim (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) (v : ℝ) :
    HasDerivAt (Taper78.BHB.MT.Wprim L₀ ly) (Taper78.BHB.MT.Wmain L₀ ly v) v := by
  have hx : HasDerivAt (fun v : ℝ => 1 - v / ly) (-(1 / ly)) v := by
    have h := ((hasDerivAt_id' v).div_const ly).const_sub 1
    exact h.congr_deriv (by ring)
  have hP : HasDerivAt (fun v : ℝ => Taper78.BHB.Ppoly (1 - v / ly)) (Taper78.BHB.MT.dPpoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_Ppoly (1 - v / ly)).comp v hx
    exact this
  have hPP : HasDerivAt (fun v : ℝ => Taper78.BHB.MT.PPpoly (1 - v / ly)) (Taper78.BHB.Ppoly (1 - v / ly) * -(1 / ly)) v := by
    have := (Taper78.BHB.MT.hasDerivAt_PPpoly (1 - v / ly)).comp v hx
    exact this
  have hsq : HasDerivAt (fun v : ℝ => v ^ 2) ((2 : ℕ) * v ^ (2 - 1) * 1) v :=
    (hasDerivAt_id' v).pow 2
  have hA : HasDerivAt (fun v : ℝ => (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2))
      ((-(1 / 2 : ℝ)) * (0 - (2 : ℕ) * v ^ (2 - 1) * 1)) v :=
    ((hasDerivAt_const v (L₀ ^ 2)).fun_sub hsq).const_mul _
  have hB : HasDerivAt (fun v : ℝ => ly * (L₀ + v)) (ly * 1) v :=
    ((hasDerivAt_id' v).const_add L₀).const_mul ly
  have h := (hA.fun_mul hP).fun_sub (hB.fun_mul hPP)
  have e : Taper78.BHB.MT.Wprim L₀ ly = fun v : ℝ =>
      (-(1 / 2 : ℝ)) * (L₀ ^ 2 - v ^ 2) * Taper78.BHB.Ppoly (1 - v / ly)
        - ly * (L₀ + v) * Taper78.BHB.MT.PPpoly (1 - v / ly) := by
    funext v
    unfold Taper78.BHB.MT.Wprim
    ring
  rw [e]
  refine h.congr_deriv ?_
  unfold Taper78.BHB.MT.Wmain
  field_simp
  ring
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.continuous_Wmain (L₀ ly : ℝ) : Continuous (Taper78.BHB.MT.Wmain L₀ ly) := by
  unfold Taper78.BHB.MT.Wmain Taper78.BHB.MT.dPpoly Taper78.BHB.Ppoly LowBand.taper78 Taper78.BHB.MT.PPpoly
  fun_prop
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.integral_Wmain (L₀ : ℝ) {ly : ℝ} (hly : ly ≠ 0) :
    ∫ v in (0 : ℝ)..ly, Taper78.BHB.MT.Wmain L₀ ly v = L₀ ^ 2 / 2 + ly * L₀ * (63 / 100) := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun v _ => Taper78.BHB.MT.hasDerivAt_Wprim L₀ hly v)
    ((Taper78.BHB.MT.continuous_Wmain L₀ ly).intervalIntegrable _ _)]
  unfold Taper78.BHB.MT.Wprim
  rw [div_self hly, sub_self, zero_div, sub_zero, Taper78.BHB.MT.Ppoly_zero, Taper78.BHB.MT.PPpoly_zero, Taper78.BHB.MT.Ppoly_one, Taper78.BHB.MT.PPpoly_one]
  ring
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.contDiff_Wmain (L₀ ly : ℝ) : ContDiff ℝ 1 (Taper78.BHB.MT.Wmain L₀ ly) := by
  unfold Taper78.BHB.MT.Wmain Taper78.BHB.MT.dPpoly Taper78.BHB.Ppoly Taper78.BHB.MT.PPpoly LowBand.taper78
  fun_prop
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Wmain_bound {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    ∀ v ∈ Set.Icc 0 (Real.log (ymol θ T)),
      |Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) v| ≤ C * Real.log T ∧
      |deriv (Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T))) v| ≤ C := by
  refine ⟨10 + 10 / θ + 1 / θ ^ 2, max (2 * π) (Real.exp (1 / θ)), fun T hT v hv => ?_⟩
  have hT2 : 2 * π ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hLpos : 0 < Real.log T := lt_of_lt_of_le (by positivity) hL
  have h2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have hL0 : 0 ≤ L0 T := by
    unfold L0
    apply Real.log_nonneg
    rw [le_div_iff₀ (by positivity)]
    linarith
  have hL0L : L0 T ≤ Real.log T := by
    rw [L0_eq hT0]
    linarith
  have hly : Real.log (ymol θ T) = θ * Real.log T := log_ymol hT0 θ
  rw [hly] at hv ⊢
  have hne : θ * Real.log T ≠ 0 := (mul_pos hθ hLpos).ne'
  rw [(Taper78.BHB.MT.SK.hasDerivAt_Wmain (L0 T) hne v).deriv]
  exact Taper78.BHB.MT.SK.Wmain_Wder_abs_le hθ hθ1 hL hL0 hL0L hv.1 hv.2
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.sum_Wmain {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
    |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) (Real.log (ymol θ T)) (Real.log k)
        - (L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (63 / 100))| ≤ C * Real.log T := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨C, T₁, hC⟩ := Taper78.BHB.MT.Wmain_bound hθ hθ1
  refine ⟨A * (|C| + |C|), max T₁ (Real.exp (1 / θ)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hL : 1 / θ ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hL0 : 0 < Real.log T := lt_of_lt_of_le (by positivity) hL
  have hb := hC T hT1
  have hK : Krange θ T = Finset.Icc 1 ⌊Real.exp (Real.log (ymol θ T))⌋₊ := by
    unfold Krange
    rw [exp_log_ymol hT0]
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [log_ymol hT0]
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left hL hθ.le
  have hlyL : Real.log (ymol θ T) ≤ Real.log T := by
    rw [log_ymol hT0]
    nlinarith
  set ly := Real.log (ymol θ T) with hly
  have key := hA (Taper78.BHB.MT.Wmain (L0 T) ly) (Taper78.BHB.MT.contDiff_Wmain _ _) ly (by linarith)
  rw [Taper78.BHB.MT.integral_Wmain (L0 T) (by linarith : ly ≠ 0)] at key
  rw [hK]
  refine le_trans key ?_
  have h1 : |Taper78.BHB.MT.Wmain (L0 T) ly ly| ≤ |C| * Real.log T :=
    le_trans (hb ly ⟨by linarith, le_rfl⟩).1
      (mul_le_mul_of_nonneg_right (le_abs_self C) hL0.le)
  have h2 : ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ |C| * Real.log T := by
    have hmono : ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ ∫ _s in (0 : ℝ)..ly, |C| := by
      apply intervalIntegral.integral_mono_on (by linarith)
      · exact (((Taper78.BHB.MT.contDiff_Wmain (L0 T) ly).continuous_deriv le_rfl).abs).intervalIntegrable _ _
      · exact intervalIntegrable_const
      · intro s hs
        exact le_trans (hb s hs).2 (le_abs_self C)
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    calc ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s| ≤ ly * |C| := hmono
      _ ≤ Real.log T * |C| := mul_le_mul_of_nonneg_right hlyL (abs_nonneg _)
      _ = |C| * Real.log T := mul_comm _ _
  calc A * (|Taper78.BHB.MT.Wmain (L0 T) ly ly| + ∫ s in (0 : ℝ)..ly, |deriv (Taper78.BHB.MT.Wmain (L0 T) ly) s|)
      ≤ A * (|C| * Real.log T + |C| * Real.log T) :=
        mul_le_mul_of_nonneg_left (add_le_add h1 h2) hA0
    _ = A * (|C| + |C|) * Real.log T := by ring
end BHB.MT
end
end Src_Taper78FirstSumK
section Src_Taper78FirstMain
noncomputable section
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.lead_diff {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {T : ℝ} (hT : Real.exp 1 ≤ T) :
    |(L0 T ^ 2 / 2 + Real.log (ymol θ T) * L0 T * (63 / 100)) - Taper78.BHB.c1 θ * Real.log T ^ 2|
      ≤ 8 * Real.log T := by
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hT
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hT
  obtain ⟨hc0, hc2⟩ := log_two_pi_mem
  rw [log_ymol hT0, L0_eq hT0]
  set L := Real.log T with hLdef
  set c := Real.log (2 * π) with hcdef
  unfold Taper78.BHB.c1
  have e : (L - c) ^ 2 / 2 + θ * L * (L - c) * (63 / 100) - (1 / 2 + 63 * θ / 100) * L ^ 2
      = c ^ 2 / 2 - c * L * (1 + 63 * θ / 100) := by ring
  rw [e, abs_le]
  have h1 : 0 ≤ c * L := mul_nonneg hc0 (by linarith)
  have h2 : c * L ≤ 2 * L := mul_le_mul_of_nonneg_right hc2 (by linarith)
  have h3 : c ^ 2 ≤ 4 := by nlinarith
  have h4 : 0 ≤ c ^ 2 := sq_nonneg c
  have h5 : c * L * (1 + 63 * θ / 100) ≤ 2 * L * 2 := by
    apply mul_le_mul h2 (by linarith) (by positivity) (by linarith)
  have h6 : 0 ≤ c * L * (1 + 63 * θ / 100) := mul_nonneg h1 (by positivity)
  constructor <;> nlinarith
end BHB.MT
namespace BHB.MT
theorem _root_.Taper78.BHB.MT.Main1_asymp_O (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      ‖Taper78.BHB.Main1 w.h θ T - ((Taper78.BHB.c1 θ * w.kap1 * T * Real.log T ^ 2 / (2 * π) : ℝ) : ℂ)‖
        ≤ C * T * Real.log T := by
  obtain ⟨C₁, T₁, h1⟩ := Taper78.BHB.MT.Ik_asymp w hθ hθ1 hM
  obtain ⟨C₂, T₂, h2⟩ := sum_rho_le hθ hθ1
  obtain ⟨C₃, T₃, h3⟩ := Taper78.BHB.MT.sum_Wmain hθ hθ1
  refine ⟨(|C₁| * |C₂| + |w.kap1| * |C₃| + |w.kap1| * 8) / (2 * π),
    max (max T₁ T₂) (max T₃ (Real.exp 1)), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hTe : Real.exp 1 ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hTone : 1 ≤ T := le_trans (Real.one_le_exp zero_le_one) hTe
  have hL : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]
    exact hTe
  have hπ : (0 : ℝ) < 2 * π := by positivity
  have hTπ : 0 ≤ T / (2 * π) := by positivity
  rw [Taper78.BHB.MT.Main1_eq w θ hT0, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  set κ := w.kap1 with hκ
  set ly := Real.log (ymol θ T) with hly
  set L := Real.log T with hLdef
  set I0 := L0 T ^ 2 / 2 + ly * L0 T * (63 / 100) with hI0
  have hA : ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
    have hw := weight_mul_Xk T hk1
    have e1 : (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k
        = (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
          + κ * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by
      ring
    rw [e1, hw]
    ring
  have hsplit : (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Taper78.BHB.MT.Ik w θ T k)
        - Taper78.BHB.c1 θ * κ * T * L ^ 2 / (2 * π)
      = ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))
        + κ * (T / (2 * π))
            * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0)
        + κ * (T / (2 * π)) * (I0 - Taper78.BHB.c1 θ * L ^ 2) := by
    rw [hA]
    ring
  rw [hsplit]
  have hB1 : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
        * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
      ≤ |C₁| * |C₂| * (T / (2 * π)) * L := by
    have hterm : ∀ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
          * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
        ≤ |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
      intro k hk
      have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
      have hw := weight_mul_Xk T hk1
      have ha0 : 0 ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) := by positivity
      have hX : 0 ≤ Xk T k := (Xk_pos hT0 hk1).le
      have hρ : 0 ≤ rho θ T k := le_trans zero_le_one (one_le_rho hTone hk1)
      have hb := h1 T hT1 k hk
      have hb' : |Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k)|
          ≤ |C₁| * Xk T k * rho θ T k :=
        le_trans hb (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self _) hX) hρ)
      rw [abs_mul, abs_of_nonneg ha0]
      calc (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * |Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k)|
          ≤ (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * (|C₁| * Xk T k * rho θ T k) :=
            mul_le_mul_of_nonneg_left hb' ha0
        _ = |C₁| * rho θ T k * ((μ k : ℝ) ^ 2 / ((k : ℝ) * φ k) * Xk T k) := by ring
        _ = |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) := by
            rw [hw]
            ring
    have hsum := h2 T hT2
    have hC₁ : 0 ≤ |C₁| * (T / (2 * π)) := by positivity
    calc |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))|
        ≤ ∑ k ∈ Krange θ T, |(μ k : ℝ) ^ 2 / ((k : ℝ) * φ k)
            * (Taper78.BHB.MT.Ik w θ T k - κ * Xk T k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ Krange θ T, |C₁| * (T / (2 * π)) * ((μ k : ℝ) ^ 2 / φ k * rho θ T k) :=
          Finset.sum_le_sum hterm
      _ = |C₁| * (T / (2 * π)) * ∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * rho θ T k := by
          rw [Finset.mul_sum]
      _ ≤ |C₁| * (T / (2 * π)) * (C₂ * L) := mul_le_mul_of_nonneg_left hsum hC₁
      _ ≤ |C₁| * (T / (2 * π)) * (|C₂| * L) := by
          apply mul_le_mul_of_nonneg_left _ hC₁
          exact mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith)
      _ = |C₁| * |C₂| * (T / (2 * π)) * L := by ring
  have hB2 : |κ * (T / (2 * π))
        * (∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0)|
      ≤ |κ| * |C₃| * (T / (2 * π)) * L := by
    have hb := h3 T hT3
    have hb' : |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |C₃| * L := le_trans hb (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π))
          * |∑ k ∈ Krange θ T, (μ k : ℝ) ^ 2 / φ k * Taper78.BHB.MT.Wmain (L0 T) ly (Real.log k) - I0|
        ≤ |κ| * (T / (2 * π)) * (|C₃| * L) :=
          mul_le_mul_of_nonneg_left hb' (by positivity)
      _ = |κ| * |C₃| * (T / (2 * π)) * L := by ring
  have hB3 : |κ * (T / (2 * π)) * (I0 - Taper78.BHB.c1 θ * L ^ 2)| ≤ |κ| * 8 * (T / (2 * π)) * L := by
    have hb := Taper78.BHB.MT.lead_diff hθ hθ1 hTe
    rw [abs_mul, abs_mul, abs_of_nonneg hTπ]
    calc |κ| * (T / (2 * π)) * |I0 - Taper78.BHB.c1 θ * L ^ 2|
        ≤ |κ| * (T / (2 * π)) * (8 * L) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = |κ| * 8 * (T / (2 * π)) * L := by ring
  have tri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := by
    intro a b c
    calc |a + b + c| ≤ |a + b| + |c| := abs_add_le _ _
      _ ≤ |a| + |b| + |c| := by
          have := abs_add_le a b
          linarith
  refine le_trans (tri _ _ _) ?_
  have hfin : (|C₁| * |C₂| + |κ| * |C₃| + |κ| * 8) / (2 * π) * T * L
      = |C₁| * |C₂| * (T / (2 * π)) * L + |κ| * |C₃| * (T / (2 * π)) * L
        + |κ| * 8 * (T / (2 * π)) * L := by
    field_simp
  rw [hfin]
  exact add_le_add (add_le_add hB1 hB2) hB3
end BHB.MT
#retaper BHB.Main1_asymp
end
end Src_Taper78FirstMain
section Src_ReflectedMoments
noncomputable section
open Filter ShortProbe ShortProbe.RealResidual ReflectedPrimeSquare
namespace ReflectedMoments
def shift : ℝ := 8*0.44238-centerU-0.59*centerY
theorem expand (a w u : ℂ) :
    MultiplicityProbe.sq (value a w+(u-(centerU:ℂ)-(0.59*centerY:ℝ))/8)=
      (1/64)*‖(106/25:ℂ)*w-u-(shift:ℂ)‖^2+0.398^2*‖a‖^2-
      (2*0.398*shift/8)*a.re+(2*0.398/8)*(a*(starRingEnd ℂ) ((106/25:ℂ)*w-u)).re := by
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq]
  simp only [MultiplicityProbe.sq,value,shift,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.sub_re,Complex.sub_im,Complex.ofReal_re,Complex.ofReal_im,Complex.mul_re,Complex.mul_im,
    Complex.div_ofNat_re,Complex.div_ofNat_im,Complex.re_ofNat,Complex.im_ofNat,Complex.conj_re,
    Complex.conj_im,sub_zero]
  ring
end ReflectedMoments
end
end Src_ReflectedMoments
section Src_Taper78FirstMoment
noncomputable section
open Filter ShortProbe ShortProbe.RealResidual
#retaper BHB.Red.norm_deriv_mul_Bmol_le BHB.Red.summable_S1 BHB.Red.summable_S2
namespace ReflectedMoments
end ReflectedMoments
end
end Src_Taper78FirstMoment
section Src_GeneralDiagonal
noncomputable section
open MeasureTheory
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
namespace BHB.M2.GeneralDiagonal
open BHB.MT
structure Taper where
  val : ℝ → ℝ
  smooth : ContDiff ℝ 2 val
  atZero : val 0 = 0
variable (P : Taper)
def Q (r : ℕ) (x : ℝ) := P.val x*(1-x)^r
def differential (r : ℕ) (u : ℝ) :=
  -(deriv P.val (1-u))*u^r+P.val (1-u)*(r*u^(r-1))
def monomial (θ T : ℝ) (r₁ r₂ r₃ : ℕ) : ℝ :=
  ∑ k₁ ∈ Krange θ T, ∑ k₂ ∈ Krange θ T,
    LowBand.bcoefP P.val θ T k₁ * LowBand.bcoefP P.val θ T k₂ * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
      * (Real.log k₁ / Real.log (ymol θ T)) ^ r₁ * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
      * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃
theorem c1_differential (r : ℕ) : ContDiff ℝ 1 (differential P r) := by
  have h1 : ContDiff ℝ 1 P.val := P.smooth.of_le (by norm_num)
  have hd : ContDiff ℝ 1 (deriv P.val) := P.smooth.deriv'
  unfold differential
  fun_prop
theorem derivative_Q (r : ℕ) (x : ℝ) : HasDerivAt (Q P r) (-differential P r (1-x)) x := by
  have h := (P.smooth.differentiable (by norm_num) x).hasDerivAt.mul
    (((hasDerivAt_const x (1:ℝ)).sub (hasDerivAt_id' x)).pow r)
  apply h.congr_deriv
  simp only [differential,sub_sub_cancel,Pi.pow_apply,Pi.sub_apply]
  ring
theorem Q_zero (r : ℕ) : Q P r 0=0 := by simp [Q,P.atZero]
theorem c2_Q (r : ℕ) : ContDiff ℝ 2 (Q P r) := by
  have h := P.smooth
  unfold Q
  fun_prop
theorem derivative (r : ℕ) (x : ℝ) : deriv (Q P r) x = -differential P r (1-x) :=
  (derivative_Q P r x).deriv
theorem Qr_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ r : ℕ, r ≤ 3 → ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Q P r x| + |deriv (Q P r) x| + |deriv (deriv (Q P r)) x| ≤ B := by
  obtain ⟨B, hB0, hB⟩ := DG.exists_bound_Icc (Finset.range 4)
    (fun r x => |Q P r x| + |deriv (Q P r) x| + |deriv (deriv (Q P r)) x|) (fun r _ => by
      have h2 := c2_Q P r
      have h1 : ContDiff ℝ 1 (deriv (Q P r)) := h2.deriv'
      have c0 : Continuous (Q P r) := h2.continuous
      have c1 : Continuous (deriv (Q P r)) := h1.continuous
      have c2 : Continuous (deriv (deriv (Q P r))) := h1.continuous_deriv_one
      exact ((continuous_abs.comp c0).add (continuous_abs.comp c1)).add (continuous_abs.comp c2))
  refine ⟨B, hB0, fun r hr x hx => ?_⟩
  exact (le_abs_self _).trans (hB r (Finset.mem_range.mpr (by omega)) x hx)
theorem dF_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
    ContDiff ℝ 1 (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) ∧
    ∀ u ∈ Set.Icc (0 : ℝ) 1, |differential P r₁ u| ≤ B ∧
      |deriv (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) u| ≤ B := by
  have hcd : ∀ r₁ r₂ r₃ : ℕ, ContDiff ℝ 1 (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) :=
    fun r₁ r₂ r₃ => ((c1_differential P r₁).mul (c1_differential P r₂)).mul (contDiff_id.pow r₃)
  obtain ⟨B, hB0, hB⟩ := DG.exists_bound_Icc
    (Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4)
    (fun i u => |differential P i.1 u| + |deriv (fun u : ℝ => differential P i.1 u * differential P i.2.1 u * u ^ i.2.2) u|)
    (fun i _ => (continuous_abs.comp (c1_differential P i.1).continuous).add
      (continuous_abs.comp (hcd i.1 i.2.1 i.2.2).continuous_deriv_one))
  refine ⟨B, hB0, fun r₁ r₂ r₃ h1 h2 h3 => ⟨hcd r₁ r₂ r₃, fun u hu => ?_⟩⟩
  have hmem : (r₁, r₂, r₃) ∈ Finset.range 4 ×ˢ Finset.range 4 ×ˢ Finset.range 4 := by
    simp only [Finset.mem_product, Finset.mem_range]
    omega
  have h := (le_abs_self _).trans (hB (r₁, r₂, r₃) hmem u hu)
  have ha := abs_nonneg (differential P r₁ u)
  have hb := abs_nonneg (deriv (fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃) u)
  exact ⟨by linarith, by linarith⟩
theorem bcoef_mul_pow {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange θ T) (r : ℕ) :
    LowBand.bcoefP P.val θ T k * (Real.log k / Real.log (ymol θ T)) ^ r
      = (μ k : ℝ) * Q P r (Real.log (ymol θ T / k) / Real.log (ymol θ T)) := by
  have hk1 : 1 ≤ k := (mem_Krange.mp hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have hly : 0 < Real.log (ymol θ T) := by
    rw [log_ymol (by linarith) θ]
    exact mul_pos hθ (Real.log_pos hT)
  have e : 1 - Real.log (ymol θ T / k) / Real.log (ymol θ T)
      = Real.log k / Real.log (ymol θ T) := by
    rw [Real.log_div hy.ne' hk0.ne', sub_div, div_self hly.ne']
    ring
  unfold LowBand.bcoefP Q
  rw [e]
  ring
theorem Smono_eq {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (r₁ r₂ r₃ : ℕ) :
    monomial P θ T r₁ r₂ r₃ = ∑ n ∈ Krange θ T,
      (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log d / Real.log (ymol θ T)) ^ r₃) n / (n : ℝ) ^ 2
        * LLsum (Q P r₁) (ymol θ T) n n 0 * LLsum (Q P r₂) (ymol θ T) n n 0 := by
  have hy : 0 < ymol θ T := ymol_pos (by linarith) θ
  have h := gcd_sum_eq ⌊ymol θ T⌋₊
    (fun k => Q P r₁ (Real.log (ymol θ T / k) / Real.log (ymol θ T)))
    (fun k => Q P r₂ (Real.log (ymol θ T / k) / Real.log (ymol θ T)))
    (fun d => (Real.log d / Real.log (ymol θ T)) ^ r₃)
  have h1 : monomial P θ T r₁ r₂ r₃ = ∑ k₁ ∈ Finset.Icc 1 ⌊ymol θ T⌋₊, ∑ k₂ ∈ Finset.Icc 1 ⌊ymol θ T⌋₊,
      (μ k₁ : ℝ) * (μ k₂ : ℝ) * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
        * Q P r₁ (Real.log (ymol θ T / k₁) / Real.log (ymol θ T))
        * Q P r₂ (Real.log (ymol θ T / k₂) / Real.log (ymol θ T))
        * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃ := by
    unfold monomial
    refine Finset.sum_congr rfl fun k₁ hk₁ => Finset.sum_congr rfl fun k₂ hk₂ => ?_
    have e1 := bcoef_mul_pow P hθ hT hk₁ r₁
    have e2 := bcoef_mul_pow P hθ hT hk₂ r₂
    linear_combination
      (LowBand.bcoefP P.val θ T k₂ * (Real.log k₂ / Real.log (ymol θ T)) ^ r₂
          * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃) * e1
      + ((μ k₁ : ℝ) * Q P r₁ (Real.log (ymol θ T / k₁) / Real.log (ymol θ T))
          * ((Nat.gcd k₁ k₂ : ℝ) / ((k₁ : ℝ) * k₂))
          * (Real.log (Nat.gcd k₁ k₂) / Real.log (ymol θ T)) ^ r₃) * e2
  rw [h1, h]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
  rw [Tsum_eq_LLsum (Q P r₁) hy.le hn1, Tsum_eq_LLsum (Q P r₂) hy.le hn1]
theorem LLsum_Qr {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ A : ℝ, 0 ≤ A ∧ ∀ y : ℝ, 2 ≤ y →
    ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y → ∀ r : ℕ, r ≤ 3 →
      |LLsum (Q P r) y n n 0 + (n : ℝ) / φ n * differential P r (Real.log n / Real.log y) / Real.log y|
        ≤ A * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨B, hB0, hB⟩ := Qr_bound P
  refine ⟨|A| * B, by positivity, fun y hy n hn hny r hr => ?_⟩
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  have h := (hA (Q P r) B (c2_Q P r) (Q_zero P r) (hB r hr) y hy n hn1 hny n hn).1
  have e : 1 - Real.log (y / n) / Real.log y = Real.log n / Real.log y := by
    rw [Real.log_div hy0.ne' hn0.ne', sub_div, div_self hly.ne']
    ring
  rw [derivative P, e] at h
  have hF : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hE : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2 :=
    add_nonneg (div_nonneg (Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _) hly.le) (by positivity)
  have e2 : LLsum (Q P r) y n n 0 + n / φ n * differential P r (Real.log n / Real.log y) / Real.log y
      = LLsum (Q P r) y n n 0 - n / φ n * (-differential P r (Real.log n / Real.log y)) / Real.log y := by
    ring
  rw [e2]
  refine h.trans ?_
  have hAB : A * B ≤ |A| * B := mul_le_mul_of_nonneg_right (le_abs_self A) hB0
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAB hF.le) hE
theorem main_sum : ∃ C : ℝ, ∀ y : ℝ, 2 ≤ y → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
    |∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n
          * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
            * (Real.log n / Real.log y) ^ r₃)
        - Real.log y * ∫ u in (0 : ℝ)..1, differential P r₁ u * differential P r₂ u * u ^ r₃| ≤ C := by
  obtain ⟨A, hA0, hA⟩ := sum_sqfree_C1
  obtain ⟨B, hB0, hB⟩ := dF_bound P
  refine ⟨A * (B * B + B), fun y hy r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hy0 : 0 < y := by linarith
  have hly : 0 < Real.log y := Real.log_pos (by linarith)
  obtain ⟨hcd, hbd⟩ := hB r₁ r₂ r₃ h1 h2 h3
  obtain ⟨-, hbd2⟩ := hB r₂ r₁ r₃ h2 h1 h3
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℝ → ℝ, Ψ = fun u : ℝ => differential P r₁ u * differential P r₂ u * u ^ r₃ := ⟨_, rfl⟩
  rw [← hΨ] at hcd hbd
  have hΨa : ∀ u : ℝ, differential P r₁ u * differential P r₂ u * u ^ r₃ = Ψ u := fun u => by rw [hΨ]
  simp only [hΨa]
  have hGc : ContDiff ℝ 1 (fun v : ℝ => Ψ (v / Real.log y)) :=
    hcd.comp (contDiff_id.div_const _)
  have h := hA (fun v : ℝ => Ψ (v / Real.log y)) hGc (Real.log y) hly.le
  rw [Real.exp_log hy0] at h
  have hint : ∫ s in (0 : ℝ)..Real.log y, Ψ (s / Real.log y)
      = Real.log y * ∫ u in (0 : ℝ)..1, Ψ u := by
    have := intervalIntegral.integral_comp_div (a := 0) (b := Real.log y) (f := Ψ) hly.ne'
    rw [zero_div, div_self hly.ne', smul_eq_mul] at this
    exact this
  have h1m : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hG1 : |Ψ (Real.log y / Real.log y)| ≤ B * B := by
    rw [div_self hly.ne', hΨ]
    show |differential P r₁ 1 * differential P r₂ 1 * 1 ^ r₃| ≤ B * B
    rw [one_pow, mul_one, abs_mul]
    exact mul_le_mul (hbd 1 h1m).1 (hbd2 1 h1m).1 (abs_nonneg _) hB0
  have hdG : ∀ s : ℝ, deriv (fun v : ℝ => Ψ (v / Real.log y)) s
      = deriv Ψ (s / Real.log y) / Real.log y := by
    intro s
    have hΨd : HasDerivAt Ψ (deriv Ψ (s / Real.log y)) (s / Real.log y) :=
      (hcd.differentiable one_ne_zero _).hasDerivAt
    have hin : HasDerivAt (fun v : ℝ => v / Real.log y) (1 / Real.log y) s :=
      (hasDerivAt_id' s).div_const _
    have hc := hΨd.comp s hin
    have e : (fun v : ℝ => Ψ (v / Real.log y)) = Ψ ∘ fun v : ℝ => v / Real.log y := rfl
    rw [e, hc.deriv]
    ring
  have hint2 : ∫ s in (0 : ℝ)..Real.log y, |deriv (fun v : ℝ => Ψ (v / Real.log y)) s| ≤ B := by
    have hb : ∀ s ∈ Set.uIoc (0 : ℝ) (Real.log y),
        ‖|deriv (fun v : ℝ => Ψ (v / Real.log y)) s|‖ ≤ B / Real.log y := by
      intro s hs
      rw [Set.uIoc_of_le hly.le] at hs
      rw [Real.norm_eq_abs, abs_abs, hdG, abs_div, abs_of_pos hly]
      have hmem : s / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hs.1.le hly.le, (div_le_one hly).mpr hs.2⟩
      exact div_le_div_of_nonneg_right (hbd _ hmem).2 hly.le
    have hn := intervalIntegral.norm_integral_le_of_norm_le_const hb
    rw [sub_zero, abs_of_pos hly, div_mul_cancel₀ _ hly.ne', Real.norm_eq_abs] at hn
    exact (le_abs_self _).trans hn
  rw [hint] at h
  calc _ ≤ A * (|Ψ (Real.log y / Real.log y)|
          + ∫ s in (0 : ℝ)..Real.log y, |deriv (fun v : ℝ => Ψ (v / Real.log y)) s|) := h
    _ ≤ A * (B * B + B) := mul_le_mul_of_nonneg_left (add_le_add hG1 hint2) hA0
theorem term_sub_main_le {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C : ℝ, ∀ y : ℝ, 3 ≤ y →
    ∀ n : ℕ, Squarefree n → (n : ℝ) ≤ y → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
      |psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2|
        ≤ C * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
          + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p) := by
  obtain ⟨A, hA0, hA⟩ := LLsum_Qr P hM
  obtain ⟨B, hB0, hB⟩ := dF_bound P
  refine ⟨3 * B ^ 2 + 2 * A * B + 2 * A ^ 2, fun y hy n hn hny r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hn1 : 1 ≤ n := Nat.pos_of_ne_zero hn.ne_zero
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := one_le_log hy
  have hφ : (0 : ℝ) < φ n := by exact_mod_cast Nat.totient_pos.mpr hn1
  have hw : Real.log n / Real.log y ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (Real.log_nonneg (by exact_mod_cast hn1)) (by linarith),
      (div_le_one (by linarith)).mpr (Real.log_le_log hn0 hny)⟩
  have ht₁ := ((hB r₁ r₂ r₃ h1 h2 h3).2 _ hw).1
  have ht₂ := ((hB r₂ r₁ r₃ h2 h1 h3).2 _ hw).1
  have hT₁ := hA y (by linarith) n hn1 hny r₁ h1
  have hT₂ := hA y (by linarith) n hn1 hny r₂ h2
  obtain ⟨hρ, hψ⟩ := psi_approx (by linarith : (2 : ℝ) ≤ y) hn hny h3
  have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hx1 : ((n : ℝ) / y) ^ (1 / 32 : ℝ) ≤ 1 :=
    Real.rpow_le_one (div_nonneg hn0.le hy0.le) ((div_le_one hy0).mpr hny) (by norm_num)
  have hσ : 0 ≤ ∑ d ∈ n.divisors, (d : ℝ) := Finset.sum_nonneg fun d _ => Nat.cast_nonneg d
  have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log p / p := Finset.sum_nonneg fun p _ =>
    div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
  have hT₁' : |LLsum (Q P r₁) y n n 0
      + (n : ℝ) / φ n * differential P r₁ (Real.log n / Real.log y) / Real.log y|
      ≤ A * mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2) := hT₁
  have core := DG.term_core (ψ := psiG (fun d => (Real.log d / Real.log y) ^ r₃) n)
    (w := (Real.log n / Real.log y) ^ r₃) (T₁ := LLsum (Q P r₁) y n n 0)
    (T₂ := LLsum (Q P r₂) y n n 0) hn0 hφ rfl (one_le_div_totient hn1)
    (one_le_mobiusF (by norm_num) n) hσ hly hA0 hB0 ht₁ ht₂ hx0 hx1 rfl hT₁ hT₂ hSp hρ hψ
  have etw : tw n / n = (∑ d ∈ n.divisors, (d : ℝ)) / n * ((n : ℝ) / φ n) ^ 2
      * mobiusF (1 / 32) n ^ 2 / n := by
    unfold tw
    rw [DG.sum_divisors_inv hn1]
  rw [etw]
  exact core
theorem Smono_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ r₁ r₂ r₃ : ℕ, r₁ ≤ 3 → r₂ ≤ 3 → r₃ ≤ 3 →
      |monomial P θ T r₁ r₂ r₃
          - 1 / Real.log (ymol θ T) * ∫ u in (0 : ℝ)..1, differential P r₁ u * differential P r₂ u * u ^ r₃|
        ≤ C / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, hC⟩ := term_sub_main_le P hM
  obtain ⟨C₁, hC₁⟩ := sum_tw_rpow_le
  obtain ⟨C₂, hC₂⟩ := sum_tw_le
  obtain ⟨C₃, hC₃⟩ := sum_tw_additive_le
  obtain ⟨C₄, hC₄⟩ := main_sum P
  refine ⟨|C| * (|C₁| + 2 * |C₂| + 2 * |C₃|) + |C₄|, max 3 ((3 : ℝ) ^ (1 / θ)),
    fun T hT r₁ r₂ r₃ h1 h2 h3 => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_left _ _) hT
  have hT1 : 1 < T := by linarith
  have hy3 : 3 ≤ ymol θ T := by
    unfold ymol
    calc (3 : ℝ) = ((3 : ℝ) ^ (1 / θ)) ^ θ := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hθ.ne', Real.rpow_one]
      _ ≤ T ^ θ := Real.rpow_le_rpow (by positivity) (le_trans (le_max_right _ _) hT) hθ.le
  rw [Smono_eq P hθ hT1]
  unfold Krange
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = ymol θ T := ⟨_, rfl⟩
  rw [← hy] at hy3 ⊢
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hy0 : 0 < y := by linarith
  have hly : 1 ≤ Real.log y := one_le_log hy3
  have hly0 : 0 < Real.log y := by linarith
  obtain ⟨I, hI⟩ : ∃ I : ℝ, I = ∫ u in (0 : ℝ)..1, differential P r₁ u * differential P r₂ u * u ^ r₃ := ⟨_, rfl⟩
  rw [← hI]
  have hmain := hC₄ y hy2 r₁ r₂ r₃ h1 h2 h3
  rw [← hI] at hmain
  have hS₁ := hC₁ y hy2
  have hS₂ := hC₂ y hy2
  have hS₃ := hC₃ y hy2
  obtain ⟨S₁, hS₁d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) := ⟨_, rfl⟩
  obtain ⟨S₂, hS₂d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 * tw n / n := ⟨_, rfl⟩
  obtain ⟨S₃, hS₃d⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
      (μ n : ℝ) ^ 2 * tw n / n * ∑ p ∈ n.primeFactors, Real.log p / p := ⟨_, rfl⟩
  rw [← hS₁d] at hS₁
  rw [← hS₂d] at hS₂
  rw [← hS₃d] at hS₃
  obtain ⟨Sm, hSmd⟩ : ∃ S : ℝ, S = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, (μ n : ℝ) ^ 2 / φ n
      * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
        * (Real.log n / Real.log y) ^ r₃) := ⟨_, rfl⟩
  rw [← hSmd] at hmain
  have hterm : ∀ n ∈ Finset.Icc 1 ⌊y⌋₊,
      |(μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)|
        ≤ |C| * ((μ n : ℝ) ^ 2 * tw n / n * ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
          + (μ n : ℝ) ^ 2 * tw n / n / Real.log y ^ 3
          + (μ n : ℝ) ^ 2 * tw n / n * (∑ p ∈ n.primeFactors, Real.log p / p)
            / Real.log y ^ 3) := by
    intro n hn
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have hny : (n : ℝ) ≤ y := (Nat.le_floor_iff hy0.le).mp (Finset.mem_Icc.mp hn).2
    by_cases hsq : Squarefree n
    · rw [TA.moebius_sq_of_squarefree hsq, one_mul]
      refine (hC y hy3 n hsq hny r₁ r₂ r₃ h1 h2 h3).trans ?_
      have htw0 : 0 ≤ tw n / n := div_nonneg (DG.tw_nonneg n) hn0.le
      have hSp : 0 ≤ ∑ p ∈ n.primeFactors, Real.log p / p := Finset.sum_nonneg fun p _ =>
        div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
      have hx0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) :=
        Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
      have hE : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
          + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p := by positivity
      calc C * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2 + 1 / Real.log y ^ 3
            + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p)
          ≤ |C| * (tw n / n) * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y ^ 2
            + 1 / Real.log y ^ 3
            + 1 / Real.log y ^ 3 * ∑ p ∈ n.primeFactors, Real.log p / p) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) htw0) hE
        _ = _ := by ring
    · rw [TA.moebius_sq_of_not_squarefree hsq]
      simp
  have hsum : |∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)|
      ≤ |C| * (S₁ / Real.log y ^ 2 + S₂ / Real.log y ^ 3 + S₃ / Real.log y ^ 3) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hterm).trans (le_of_eq ?_))
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_div,
      ← Finset.sum_div, ← Finset.sum_div, ← hS₁d, ← hS₂d, ← hS₃d]
  have hdecomp : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
          * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
      = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2)
        + Sm / Real.log y ^ 2 := by
    rw [hSmd, Finset.sum_div, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hdecomp]
  have hl2 : 0 < Real.log y ^ 2 := by positivity
  have hl3 : 0 < Real.log y ^ 3 := by positivity
  have hb₁ : S₁ / Real.log y ^ 2 ≤ |C₁| / Real.log y ^ 2 :=
    div_le_div_of_nonneg_right (hS₁.trans (le_abs_self _)) hl2.le
  have h1ly : (1 + Real.log y) / Real.log y ^ 3 ≤ 2 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hl3 hl2]
    nlinarith [mul_pos hl2 hly0, mul_nonneg hl2.le (by linarith : (0 : ℝ) ≤ Real.log y - 1)]
  have hb₂ : S₂ / Real.log y ^ 3 ≤ 2 * |C₂| / Real.log y ^ 2 := by
    calc S₂ / Real.log y ^ 3 ≤ |C₂| * (1 + Real.log y) / Real.log y ^ 3 :=
          div_le_div_of_nonneg_right (hS₂.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
      _ = |C₂| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
      _ ≤ |C₂| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
      _ = 2 * |C₂| / Real.log y ^ 2 := by ring
  have hb₃ : S₃ / Real.log y ^ 3 ≤ 2 * |C₃| / Real.log y ^ 2 := by
    calc S₃ / Real.log y ^ 3 ≤ |C₃| * (1 + Real.log y) / Real.log y ^ 3 :=
          div_le_div_of_nonneg_right (hS₃.trans
            (mul_le_mul_of_nonneg_right (le_abs_self _) (by linarith))) hl3.le
      _ = |C₃| * ((1 + Real.log y) / Real.log y ^ 3) := by ring
      _ ≤ |C₃| * (2 / Real.log y ^ 2) := mul_le_mul_of_nonneg_left h1ly (abs_nonneg _)
      _ = 2 * |C₃| / Real.log y ^ 2 := by ring
  have hbm : |Sm / Real.log y ^ 2 - 1 / Real.log y * I| ≤ |C₄| / Real.log y ^ 2 := by
    have e : Sm / Real.log y ^ 2 - 1 / Real.log y * I = (Sm - Real.log y * I) / Real.log y ^ 2 := by
      field_simp
    rw [e, abs_div, abs_of_pos hl2]
    exact div_le_div_of_nonneg_right (hmain.trans (le_abs_self _)) hl2.le
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = ∑ n ∈ Finset.Icc 1 ⌊y⌋₊,
        (μ n : ℝ) ^ 2 * (psiG (fun d => (Real.log d / Real.log y) ^ r₃) n / (n : ℝ) ^ 2
            * LLsum (Q P r₁) y n n 0 * LLsum (Q P r₂) y n n 0
          - 1 / (φ n : ℝ) * (differential P r₁ (Real.log n / Real.log y) * differential P r₂ (Real.log n / Real.log y)
              * (Real.log n / Real.log y) ^ r₃) / Real.log y ^ 2) := ⟨_, rfl⟩
  rw [← hD] at hsum ⊢
  have hfin : |C| * (S₁ / Real.log y ^ 2 + S₂ / Real.log y ^ 3 + S₃ / Real.log y ^ 3)
      ≤ |C| * ((|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2) := by
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    have e : (|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2
        = |C₁| / Real.log y ^ 2 + 2 * |C₂| / Real.log y ^ 2 + 2 * |C₃| / Real.log y ^ 2 := by
      ring
    linarith
  have e1 : D + Sm / Real.log y ^ 2 - 1 / Real.log y * I
      = D + (Sm / Real.log y ^ 2 - 1 / Real.log y * I) := by ring
  have e2 : (|C| * (|C₁| + 2 * |C₂| + 2 * |C₃|) + |C₄|) / Real.log y ^ 2
      = |C| * ((|C₁| + 2 * |C₂| + 2 * |C₃|) / Real.log y ^ 2) + |C₄| / Real.log y ^ 2 := by
    ring
  rw [e1, e2]
  exact (abs_add_le _ _).trans (add_le_add (hsum.trans hfin) hbm)
end BHB.M2.GeneralDiagonal
end
end Src_GeneralDiagonal
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
