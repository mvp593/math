import EulerProductBridge
import PrimeNumberTheoremAnd.IEANTN.Mertens

open Filter
open scoped Topology

namespace PrimitiveRootPrimes

private theorem archived_primesLE_eq_prime_Ioc (N : ℕ) :
    Nat.primesLE N = (Finset.Ioc 0 N).filter Nat.Prime := by
  ext p
  simp only [Nat.mem_primesLE, Finset.mem_filter, Finset.mem_Ioc]
  exact ⟨fun h => ⟨⟨h.2.pos, h.1⟩, h.2⟩, fun h => ⟨h.1.2, h.2⟩⟩

/-- Exact ordinary Euler-product limit required by the manuscript. -/
theorem classicalEulerMertens : Artin.ClassicalSieveNormalization.ClassicalEulerMertens := by
  let c : ℝ := Real.exp (-Real.eulerMascheroniConstant)
  have hE : Tendsto Mertens.E₃ atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₃.bound'
  have hexp : Tendsto (fun y => Real.exp (Mertens.E₃ y)) atTop (𝓝 1) := by
    change Tendsto (Real.exp ∘ Mertens.E₃) atTop (𝓝 1)
    simpa using Real.continuous_exp.continuousAt.tendsto.comp hE
  have hc : Tendsto (fun y => c * Real.exp (Mertens.E₃ y)) atTop (𝓝 c) := by
    simpa only [mul_one] using Tendsto.const_mul c hexp
  apply Tendsto.congr' _ hc
  filter_upwards [eventually_ge_atTop (3 : ℝ)] with y hy
  have hy1 : 1 < y := by linarith
  rw [Artin.MarkedSource.eulerV, archived_primesLE_eq_prime_Ioc]
  simp only [← one_div]
  rw [Mertens.prod_one_minus_div_prime_eq hy1]
  dsimp only [c]
  field_simp [ne_of_gt (Real.log_pos hy1)]

theorem classicalMertensUpper : Artin.RoughPairNormalization.ClassicalMertensUpper :=
  (archived_mertensBounds_of_limit classicalEulerMertens).1

theorem classicalMertensLower : Artin.RoughCompanion.ClassicalMertensLower :=
  (archived_mertensBounds_of_limit classicalEulerMertens).2

theorem classicalReciprocalPrimeMertens :
    Tendsto (fun y : ℝ => (∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / (p : ℝ)) -
      Real.log (Real.log y)) atTop (𝓝 Mertens.M) := by
  have hE : Tendsto Mertens.E₂p atTop (𝓝 0) :=
    (Asymptotics.isLittleO_one_iff ℝ).mp Mertens.E₂p.bound'
  have ht : Tendsto (fun y => Mertens.M + Mertens.E₂p y) atTop
      (𝓝 Mertens.M) := by
    simpa only [add_zero] using Tendsto.const_add Mertens.M hE
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with y hy
  rw [archived_primesLE_eq_prime_Ioc, Mertens.sum_prime_div_eq]
  ring

theorem classicalShiftedPrimeMertens :
    Artin.ClassicalSieveNormalization.ClassicalShiftedPrimeMertens := by
  let f : ℕ → ℝ := fun p => if p.Prime then 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) else 0
  have hsum : Summable f := by
    apply Summable.of_nonneg_of_le (f := fun p : ℕ => 2 * (1 / (p : ℝ)^2))
    · intro p
      by_cases hp : p.Prime
      · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        simp only [f, ite_eq_left hp, sub_nonneg]
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      · simp [f, hp]
    · intro p
      by_cases hp : p.Prime
      · have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
        simp only [f, ite_eq_left hp]
        have h1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
        have h0 : (0 : ℝ) < p := by linarith
        have hEq : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
          field_simp [h0.ne', h1.ne']
          ring
        rw [hEq]
        rw [mul_one_div]
        exact (div_le_div_iff₀ (mul_pos h0 h1) (pow_pos h0 2)).mpr (by nlinarith)
      · rw [show f p = 0 by simp [f, hp]]
        positivity
    · exact (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ))).mul_left 2
  have hs : Tendsto (fun y : ℝ => ∑ p ∈ Finset.range (⌊y⌋₊ + 1), f p) atTop
      (𝓝 (∑' p, f p)) :=
    hsum.tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1 |>.comp tendsto_nat_floor_atTop)
  refine ⟨_, (classicalReciprocalPrimeMertens.add hs).congr' (Eventually.of_forall ?_)⟩
  intro y
  have hF : (∑ p ∈ Finset.range (⌊y⌋₊ + 1), f p) =
      ∑ p ∈ Nat.primesLE ⌊y⌋₊, (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) := by
    rw [archived_primesLE_eq, ArtinPrimitiveRoots.TypeII.primesUpTo, Finset.sum_filter]
  dsimp only [Artin.ClassicalSieveNormalization.shiftedPrimeHarmonic]
  rw [hF, Finset.sum_sub_distrib]
  ring

theorem classicalPrimeBlockBound : Artin.RoughPairNormalization.ClassicalPrimeBlockBound := by
  let S : ℝ → ℝ := fun y => ∑ p ∈ Nat.primesLE ⌊y⌋₊, 1 / (p : ℝ)
  have hS : Monotone S := by
    intro u v huv
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun p _ _ => by positivity)
    intro p hp
    obtain ⟨h, hpP⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨h.trans (Nat.floor_mono huv), hpP⟩
  obtain ⟨Y, hY⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp classicalReciprocalPrimeMertens)
    (1 : ℝ) zero_lt_one)
  let T := max Y 2
  have hT : (2 : ℝ) ≤ T := le_max_right _ _
  have hvT : ∀ v ≥ T, |S v - Real.log (Real.log v) - Mertens.M| < 1 := by
    intro v hv
    have h := hY v ((le_max_left Y 2).trans hv)
    rwa [Real.dist_eq] at h
  refine ⟨S (T^2) + (Real.log 2 + 2), by
    have : 0 ≤ S (T^2) := Finset.sum_nonneg (fun p _ => by positivity)
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)], ?_⟩
  intro v hv
  have hvsq : v ≤ v^2 := by nlinarith
  have hsplit : (∑ p ∈ (Nat.primesLE ⌊v ^ 2⌋₊).filter (fun p : ℕ => v < (p : ℝ)),
      1 / (p : ℝ)) = S (v^2) - S v := by
    have hs : (Nat.primesLE ⌊v^2⌋₊).filter (fun p : ℕ => ¬ v < (p : ℝ)) = Nat.primesLE ⌊v⌋₊ := by
      ext p
      simp only [Finset.mem_filter, Nat.mem_primesLE, not_lt, Nat.le_floor_iff (by linarith : 0 ≤ v)]
      have hb : (p : ℝ) ≤ v → p ≤ ⌊v^2⌋₊ := fun h => Nat.le_floor (h.trans hvsq)
      tauto
    have hh := Finset.sum_filter_add_sum_filter_not (Nat.primesLE ⌊v^2⌋₊)
      (fun p : ℕ => v < (p : ℝ)) (fun p => 1 / (p : ℝ))
    rw [hs] at hh
    change _ + S v = S (v^2) at hh
    linarith
  by_cases h : T ≤ v
  · rw [hsplit]
    have ha := abs_lt.mp (hvT v h)
    have hb := abs_lt.mp (hvT (v^2) (h.trans hvsq))
    have hlog : 0 < Real.log v := Real.log_pos hv
    rw [Real.log_pow, Nat.cast_ofNat, Real.log_mul (by norm_num) hlog.ne'] at hb
    have h0 : 0 ≤ S (T^2) := Finset.sum_nonneg (fun p _ => by positivity)
    linarith [ha.1, hb.2]
  · have h0 : 0 ≤ S v := Finset.sum_nonneg (fun p _ => by positivity)
    have hh : v^2 ≤ T^2 := by gcongr; linarith
    rw [hsplit]
    linarith [hS hh, Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

#print axioms classicalPrimeBlockBound
#print axioms classicalShiftedPrimeMertens
#print axioms classicalReciprocalPrimeMertens
#print axioms classicalEulerMertens
#print axioms classicalMertensUpper
#print axioms classicalMertensLower

end PrimitiveRootPrimes
