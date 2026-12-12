/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47a
section Src_Distinct67_WPA_Localiser
open MeasureTheory Filter Complex
open scoped BigOperators Real
noncomputable section
namespace Distinct67
namespace WPA
theorem norm_cpow_neg_half' {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(n : ℂ) ^ (-s)‖ = 1 / Real.sqrt n := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg _), one_div, one_div]
theorem primeTuples_prod_injOn (d : ℕ) (X : ℝ) :
    Set.InjOn (fun p : Fin d → ℕ => ∏ i, p i) (primeTuples d X : Set (Fin d → ℕ)) := by
  classical
  intro p hp q hq hpq
  simp only at hpq
  simp only [Finset.mem_coe, primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp hq
  have hpr : ∀ i, (p i).Prime := fun i => (hp.1 i).2
  have hqr : ∀ i, (q i).Prime := fun i => (hq.1 i).2
  have key : ∀ (a b : Fin d → ℕ), (∀ i, (a i).Prime) → (∀ i, (b i).Prime) → ∏ i, a i = ∏ i, b i →
      ∀ i, ∃ j, b j = a i := by
    intro a b ha hb hab i
    have h1 : a i ∣ ∏ j, b j := hab ▸ Finset.dvd_prod_of_mem a (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := ((Nat.prime_iff.mp (ha i)).dvd_finsetProd_iff b).mp h1
    exact ⟨j, ((Nat.prime_dvd_prime_iff_eq (ha i) (hb j)).mp hj).symm⟩
  have himg : Finset.univ.image p = Finset.univ.image q := by
    ext r
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩; exact key p q hpr hqr hpq i
    · rintro ⟨i, rfl⟩; exact key q p hqr hpr hpq.symm i
  have hcard : (Finset.univ.image p).card = d := by
    rw [Finset.card_image_of_injective _ hp.2.1.injective]; simp
  have e1 := Finset.orderEmbOfFin_unique hcard (fun x => Finset.mem_image_of_mem p (Finset.mem_univ x)) hp.2.1
  have e2 := Finset.orderEmbOfFin_unique hcard
    (fun x => himg ▸ Finset.mem_image_of_mem q (Finset.mem_univ x)) hq.2.1
  exact e1.trans e2.symm
theorem letter_bound {ℓ : Letter} (hℓ : ℓ.Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T ≥ 3, ∀ s : ℂ, s.re = 1 / 2 → ‖ℓ.eval ψ T s‖ ≤ C * T ^ (ψ * ℓ.len / 2) := by
  cases ℓ with
  | J σ h =>
    obtain ⟨h0, h1, hreg, -⟩ := hℓ
    obtain ⟨Cσ, hCσ⟩ := hreg.bdd
    refine ⟨ψ⁻¹ * max Cσ 0 * (2 * Real.log 4 + 16), by positivity, fun T hT s hs => ?_⟩
    have hT0 : 0 < T := by linarith
    have hL1 : 1 ≤ Real.log T := by
      rw [Real.le_log_iff_exp_le hT0]; have := Real.exp_one_lt_d9; linarith
    simp only [Letter.eval, Letter.len]
    refine (norm_sum_le _ _).trans ?_
    have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊,
        ‖((ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * σ (un T n / ψ)) / Real.log T : ℝ) : ℂ) * (n : ℂ) ^ (-s)‖ ≤
          ψ⁻¹ * max Cσ 0 * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) := by
      intro n hn
      have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
      rw [norm_mul, norm_cpow_neg_half' hn0 hs, Complex.norm_real, Real.norm_eq_abs]
      have hσ : |σ (un T n / ψ)| ≤ max Cσ 0 := (hCσ (fun _ => un T n / ψ)).trans (le_max_left _ _)
      have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
      rw [abs_div, abs_mul, abs_mul, abs_of_nonneg hΛ, abs_of_pos (inv_pos.mpr hψ),
        abs_of_pos (by linarith : (0 : ℝ) < Real.log T)]
      have hs0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr (by exact_mod_cast hn0)
      calc ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * |σ (un T n / ψ)|) / Real.log T * (1 / Real.sqrt n)
          ≤ ArithmeticFunction.vonMangoldt n * (ψ⁻¹ * max Cσ 0) / 1 * (1 / Real.sqrt n) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have hset : Finset.Icc 1 ⌊T ^ (ψ * h)⌋₊ = Finset.Ioc 0 ⌊T ^ (ψ * h)⌋₊ := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    rw [hset]
    have hx : 1 ≤ T ^ (ψ * h) := Real.one_le_rpow (by linarith) (by positivity)
    have hch := Zeta23.Cheb.sum_vonMangoldt_div_sqrt_le hx
    have hsq : Real.sqrt (T ^ (ψ * h)) = T ^ (ψ * h / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf
    rw [hsq] at hch
    calc ψ⁻¹ * max Cσ 0 * ∑ n ∈ Finset.Ioc 0 ⌊T ^ (ψ * h)⌋₊, ArithmeticFunction.vonMangoldt n / Real.sqrt n
        ≤ ψ⁻¹ * max Cσ 0 * ((2 * Real.log 4 + 16) * T ^ (ψ * h / 2)) :=
          mul_le_mul_of_nonneg_left hch (by positivity)
      _ = _ := by ring
  | A d K h =>
    obtain ⟨hd, h0, h1, hreg, -, -⟩ := hℓ
    obtain ⟨CK, hCK⟩ := hreg.bdd
    refine ⟨ψ⁻¹ ^ d * max CK 0 * 2, by positivity, fun T hT s hs => ?_⟩
    have hT0 : 0 < T := by linarith
    have hL : 0 < Real.log T := Real.log_pos (by linarith)
    simp only [Letter.eval, Letter.len]
    refine (norm_sum_le _ _).trans ?_
    set X := T ^ (ψ * h)
    have hX1 : 1 ≤ X := Real.one_le_rpow (by linarith) (by positivity)
    have hpt : ∀ p ∈ primeTuples d X, ‖(((∏ i, un T (p i)) * (ψ⁻¹ ^ d * K (fun i => un T (p i) / ψ)) : ℝ) : ℂ) *
        ((∏ i, p i : ℕ) : ℂ) ^ (-s)‖ ≤ ψ⁻¹ ^ d * max CK 0 * (1 / Real.sqrt (∏ i, p i : ℕ)) := by
      intro p hp
      simp only [primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
      have hpi : ∀ i, 1 ≤ p i ∧ (p i : ℝ) ≤ X := fun i => by
        have h := Finset.mem_Icc.mp (hp.1 i).1
        exact ⟨h.1, (Nat.cast_le.mpr h.2).trans (Nat.floor_le (by linarith))⟩
      have hprod0 : 0 < ∏ i, p i := Finset.prod_pos fun i _ => (hpi i).1
      rw [norm_mul, norm_cpow_neg_half' hprod0 hs, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul]
      have hu : |∏ i, un T (p i)| ≤ 1 := by
        rw [Finset.abs_prod]
        refine Finset.prod_le_one₀ (fun i _ => abs_nonneg _) fun i _ => ?_
        have hp1 : (1 : ℝ) ≤ p i := by exact_mod_cast (hpi i).1
        have hlog := Real.log_le_log (by linarith) (hpi i).2
        rw [Real.log_rpow hT0] at hlog
        unfold un
        rw [abs_div, abs_of_nonneg (Real.log_nonneg hp1), abs_of_pos hL, div_le_one hL]
        have hψh : ψ * h ≤ 1 := by nlinarith
        have := mul_le_mul_of_nonneg_right hψh hL.le
        linarith
      have hK : |ψ⁻¹ ^ d| * |K (fun i => un T (p i) / ψ)| ≤ ψ⁻¹ ^ d * max CK 0 := by
        rw [abs_of_pos (by positivity)]
        exact mul_le_mul_of_nonneg_left ((hCK _).trans (le_max_left _ _)) (by positivity)
      calc |∏ i, un T (p i)| * (|ψ⁻¹ ^ d| * |K (fun i => un T (p i) / ψ)|) * (1 / Real.sqrt (∏ i, p i : ℕ))
          ≤ 1 * (ψ⁻¹ ^ d * max CK 0) * (1 / Real.sqrt (∏ i, p i : ℕ)) := by
            gcongr
        _ = _ := by ring
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    have himg : ∑ p ∈ primeTuples d X, 1 / Real.sqrt ((∏ i, p i : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.Ioc 0 ⌊X⌋₊, 1 / Real.sqrt n := by
      rw [← Finset.sum_image (f := fun n : ℕ => 1 / Real.sqrt n) (primeTuples_prod_injOn d X)]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro n hn
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hn
      simp only [primeTuples, Finset.mem_filter, Fintype.mem_piFinset] at hp
      rw [Finset.mem_Ioc]
      refine ⟨Finset.prod_pos fun i _ => (Finset.mem_Icc.mp (hp.1 i).1).1, ?_⟩
      exact Nat.le_floor hp.2.2
    have h2 := Zeta23.Cheb.sum_one_div_sqrt_le ⌊X⌋₊
    have h3 : Real.sqrt (⌊X⌋₊ : ℝ) ≤ T ^ (ψ * h / 2) := by
      rw [show T ^ (ψ * h / 2) = Real.sqrt X by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hT0.le]; ring_nf]
      exact Real.sqrt_le_sqrt (Nat.floor_le (by linarith))
    calc ψ⁻¹ ^ d * max CK 0 * ∑ p ∈ primeTuples d X, 1 / Real.sqrt ((∏ i, p i : ℕ) : ℝ)
        ≤ ψ⁻¹ ^ d * max CK 0 * (2 * T ^ (ψ * h / 2)) := by
          refine mul_le_mul_of_nonneg_left (himg.trans (h2.trans ?_)) (by positivity)
          linarith
      _ = _ := by ring
end WPA
theorem loc_sup {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ)
    (hψ1 : ψ < 1) (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ s : ℂ, s.re = 1 / 2 → ‖lpEval L ψ T s p‖ ≤ C * T ^ (ψ / 2) := by
  classical
  choose C hC0 hC using fun i => WPA.letter_bound (hL i) hψ hψ1.le
  have hCm : ∀ m : Fin nL →₀ ℕ, 0 ≤ ∏ i, C i ^ m i := fun m =>
    Finset.prod_nonneg fun i _ => pow_nonneg (hC0 i) _
  refine ⟨∑ m ∈ p.support, |p.coeff m| * ∏ i, C i ^ m i, 3,
    Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hCm m), fun T hT s hs => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hev : lpEval L ψ T s p = ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) *
      ∏ i, (L i).eval ψ T s ^ m i := by
    rw [lpEval, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  rw [hev, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_prod, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hlen : ∑ i, (m i : ℝ) * (L i).len ≤ 1 := hp m hm
  calc ∏ i, ‖(L i).eval ψ T s ^ m i‖ ≤ ∏ i, (C i * T ^ (ψ * (L i).len / 2)) ^ m i := by
        refine Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => ?_
        rw [norm_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) (hC i T hT s hs) _
    _ = (∏ i, C i ^ m i) * T ^ (ψ / 2 * ∑ i, (m i : ℝ) * (L i).len) := by
        rw [Finset.mul_sum, Real.rpow_sum_of_pos hT0, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [mul_pow, ← Real.rpow_natCast (T ^ _), ← Real.rpow_mul hT0.le]
        congr 2; ring
    _ ≤ (∏ i, C i ^ m i) * T ^ (ψ / 2) := by
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hT1 ?_) (hCm m)
        have : 0 < ψ / 2 := by positivity
        nlinarith
namespace WPA
variable {nL : ℕ} (L : Fin nL → Letter)
theorem multiset_map_prod_toMultiset' {M : Type*} [CommMonoid M] (g : Fin nL → M) (m : Fin nL →₀ ℕ) :
    (m.toMultiset.map g).prod = m.prod fun i k => g i ^ k := by
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    have hdisj : Disjoint (Finsupp.single i k).support f.support := by
      rw [Finsupp.support_single_ne_zero _ hk]
      simpa [Finset.disjoint_singleton_left] using hi
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.prod_add, ih,
      Finsupp.prod_add_index_of_disjoint hdisj]
    congr 1
    rw [Finsupp.prod_single_index (by simp)]
    simp [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.prod_nsmul]
theorem monoWord_eval' (ψ T : ℝ) (s : ℂ) (m : Fin nL →₀ ℕ) :
    (monoWord L m).eval ψ T s = m.prod fun i k => (L i).eval ψ T s ^ k := by
  unfold Word.eval monoWord
  rw [Multiset.map_map]
  exact multiset_map_prod_toMultiset' (fun i => (L i).eval ψ T s) m
theorem monoWord_len' (m : Fin nL →₀ ℕ) : (monoWord L m).len = monoLen L m := by
  unfold Word.len monoWord monoLen
  rw [Multiset.map_map]
  induction m using Finsupp.induction with
  | zero => simp
  | single_add i k f hi hk ih =>
    rw [Finsupp.toMultiset_add, Multiset.map_add, Multiset.sum_add, ih]
    simp only [Finsupp.toMultiset_single, Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_singleton,
      Multiset.sum_singleton, Finsupp.coe_add, Pi.add_apply, Nat.cast_add, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single i]
    · simp [nsmul_eq_mul]
    · intro j _ hj; simp [Ne.symm hj]
    · intro h; exact absurd (Finset.mem_univ i) h
theorem lpEval_eq_sum' (ψ T : ℝ) (s : ℂ) (p : MvPolynomial (Fin nL) ℝ) :
    lpEval L ψ T s p = ∑ m ∈ p.support, ((p.coeff m : ℝ) : ℂ) * (monoWord L m).eval ψ T s := by
  conv_lhs => rw [p.as_sum]
  rw [lpEval, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, monoWord_eval']
  rfl
def locCoef (ψ T : ℝ) (p : MvPolynomial (Fin nL) ℝ) (n : ℕ) : ℝ :=
  ∑ m ∈ p.support, p.coeff m * WPB.wordAF ψ T (monoWord L m) n
theorem lpEval_eq_dsum {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1)
    (s : ℂ) : lpEval L ψ T s p = ∑ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ((locCoef L ψ T p n : ℝ) : ℂ) * (n : ℂ) ^ (-s) := by
  rw [lpEval_eq_sum']
  simp only [locCoef]
  push_cast
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m hm => ?_
  rw [WPB.word_eval_eq ψ T hT, Finset.mul_sum]
  have hlen : (monoWord L m).len ≤ 1 := by rw [monoWord_len']; exact hp m hm
  have hsub : Finset.Icc 1 ⌊T ^ (ψ * (monoWord L m).len)⌋₊ ⊆ Finset.Icc 1 ⌊T ^ ψ⌋₊ := by
    have hle : T ^ (ψ * (monoWord L m).len) ≤ T ^ ψ := by
      calc T ^ (ψ * (monoWord L m).len) ≤ T ^ (ψ * 1) := by
            apply Real.rpow_le_rpow_of_exponent_le hT.le
            exact mul_le_mul_of_nonneg_left hlen hψ.le
        _ = T ^ ψ := by rw [mul_one]
    exact Finset.Icc_subset_Icc_right (Nat.floor_mono hle)
  refine (Finset.sum_subset hsub fun n hn hn' => ?_).trans (Finset.sum_congr rfl fun n _ => by ring)
  have h0 : WPB.wordAF ψ T (monoWord L m) n = 0 := by
    by_contra h
    have hs := WPB.wordAF_support ψ T hT _ n h
    exact hn' (Finset.mem_Icc.mpr ⟨hs.1, Nat.le_floor hs.2⟩)
  simp [h0]
theorem locCoef_bound (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1)
    (p : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 1 < T → ∀ n : ℕ, |locCoef L ψ T p n| ≤ C * ∏ q ∈ n.primeFactors, un T q := by
  have hb : ∀ m ∈ p.support, ∃ C : ℝ, ∀ T : ℝ, 1 < T → ∀ n : ℕ,
      |WPB.wordAF ψ T (monoWord L m) n| ≤ C * ∏ q ∈ n.primeFactors, un T q := fun m hm =>
    WPB.wordAF_bound ψ hψ hψ1 _ (fun x hx => by
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hx; exact hL i) (by rw [monoWord_len']; exact hp m hm)
  choose! C hC using hb
  refine ⟨∑ m ∈ p.support, |p.coeff m| * max (C m) 0,
    Finset.sum_nonneg fun m _ => by positivity, fun T hT n => ?_⟩
  have hB : 0 ≤ ∏ q ∈ n.primeFactors, un T q := Finset.prod_nonneg fun q _ => WPB.WE.un_nonneg hT q
  unfold locCoef
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun m hm => ?_
  rw [abs_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((hC m hm T hT n).trans ?_) (abs_nonneg _)
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) hB
theorem prod_un_le_one {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : (n : ℝ) ≤ T) :
    ∏ q ∈ n.primeFactors, un T q ≤ 1 := by
  refine Finset.prod_le_one₀ (fun q _ => WPB.WE.un_nonneg hT q) fun q hq => ?_
  have hq0 := Nat.pos_of_mem_primeFactors hq
  have hle : (q : ℝ) ≤ T := (Nat.cast_le.mpr (Nat.le_of_mem_primeFactors hq)).trans hn
  unfold un
  rw [div_le_one (Real.log_pos hT)]
  exact Real.log_le_log (by exact_mod_cast hq0) hle
end WPA
namespace WPA
theorem lpEval_eq_star_poly {ψ T U : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (hU : 1 < U) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) {z : ℂ} (hz : z.re = 1 / 2) :
    lpEval L ψ T z p = star (FejerPrimeMoments.polynomial (Finset.Icc 1 ⌊T ^ ψ⌋₊)
      (fun n => locCoef L ψ T p n / Real.sqrt n) U 1 z) := by
  have hLU := Real.log_pos hU
  rw [lpEval_eq_dsum L hψ hT p hp, FejerPrimeMoments.polynomial, star_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
  rw [FejerMultiplicity.on_line_power hz hn0, TMA.phase, TMA.lamOf]
  have e : (1 * Real.log U * z.im * (Real.log n / (1 * Real.log U)) : ℝ) = z.im * Real.log n := by
    field_simp
  rw [e]
  simp only [star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I]
  push_cast
  ring_nf
theorem poly_conj (S : Finset ℕ) (a : ℕ → ℝ) (U : ℝ) (z : ℂ) :
    FejerPrimeMoments.polynomial S a U 1 (star z) = star (FejerPrimeMoments.polynomial S a U 1 z) := by
  rw [FejerPrimeMoments.polynomial, FejerPrimeMoments.polynomial, star_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [TMA.phase, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj, map_mul,
    Complex.conj_I, Complex.conj_im]
  congr 2
  push_cast
  ring
theorem conj_mem {z : ℂ} (hz : z ∈ Zeta23.zetaZeroConfig.carrier) :
    star z ∈ Zeta23.zetaZeroConfig.carrier ∧ Zeta23.zeroMult (star z) = Zeta23.zeroMult z := by
  have hz' : Zeta23.IsNontrivialZero z := hz
  obtain ⟨h0, h1, h2⟩ := hz'
  have hne : z ≠ 1 := fun h => by rw [h] at h2; simp at h2
  refine ⟨⟨?_, by simpa using h1, by simpa using h2⟩, ?_⟩
  · rw [Complex.star_def, Zeta23.riemannZeta_conj hne, h0, map_zero]
  · unfold Zeta23.zeroMult
    rw [Complex.star_def, Zeta23.analyticOrderAt_zeta_conj hne]
theorem div_sum_le (S : Finset ℕ) (K : ℕ) (a B : ℕ → ℝ) {C : ℝ} (hC : 0 ≤ C) (hB0 : ∀ n, 0 ≤ B n)
    (hS : ∀ n ∈ S, 1 ≤ n) (hB1 : ∀ n ∈ S, B n ≤ 1) (ha : ∀ n ∈ S, |a n| ≤ C * B n / Real.sqrt n) :
    ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
      2 * C ^ 2 * (∑ m ∈ S, B m / m) *
        ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k := by
  classical
  have hone : ∀ k ∈ Finset.Icc 2 K, ∀ n m : ℕ, n ∈ S → m ∈ S → n = m * k →
      |a n| * |a m| * TMA.lamCoeff k ≤ C ^ 2 * (B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
    intro k hk n m hn hm hnm
    have hk2 : 2 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 := hS m hm
    have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm1
    have han : |a n| ≤ C / (Real.sqrt m * Real.sqrt k) := by
      refine (ha n hn).trans ?_
      rw [hnm, Nat.cast_mul, Real.sqrt_mul hmR.le]
      gcongr
      calc C * B (m * k) ≤ C * 1 := mul_le_mul_of_nonneg_left (hB1 _ (hnm ▸ hn)) hC
        _ = C := mul_one C
    have ham := ha m hm
    have hΛ : 0 ≤ ArithmeticFunction.vonMangoldt k := ArithmeticFunction.vonMangoldt_nonneg
    have hsk : 0 < Real.sqrt k := Real.sqrt_pos.mpr hkR
    have hsm : 0 < Real.sqrt m := Real.sqrt_pos.mpr hmR
    unfold TMA.lamCoeff
    calc |a n| * |a m| * (ArithmeticFunction.vonMangoldt k / Real.sqrt k)
        ≤ (C / (Real.sqrt m * Real.sqrt k)) * (C * B m / Real.sqrt m) *
            (ArithmeticFunction.vonMangoldt k / Real.sqrt k) := by
          gcongr
      _ = C ^ 2 * (B m / (Real.sqrt m * Real.sqrt m)) *
            (ArithmeticFunction.vonMangoldt k / (Real.sqrt k * Real.sqrt k)) := by
          field_simp
      _ = _ := by rw [Real.mul_self_sqrt hmR.le, Real.mul_self_sqrt hkR.le]
  have hterm : ∀ k ∈ Finset.Icc 2 K, ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| *
      (TMA.lamCoeff k * ((if n = m * k then (1 : ℝ) else 0) + (if m = n * k then 1 else 0))) ≤
        2 * C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
    intro k hk
    have h1 : ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * (TMA.lamCoeff k * (if n = m * k then (1 : ℝ) else 0)) ≤
        C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
      rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' S (m * k)]
      split_ifs with hmk
      · exact hone k hk _ m hmk hm rfl
      · have : 0 ≤ B m / m := div_nonneg (hB0 m) (Nat.cast_nonneg m)
        have : 0 ≤ ArithmeticFunction.vonMangoldt k / k :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
        positivity
    have h2 : ∑ n ∈ S, ∑ m ∈ S, |a n| * |a m| * (TMA.lamCoeff k * (if m = n * k then (1 : ℝ) else 0)) ≤
        C ^ 2 * (∑ m ∈ S, B m / m) * (ArithmeticFunction.vonMangoldt k / k) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_le_sum fun n hn => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' S (n * k)]
      split_ifs with hnk
      · rw [mul_comm |a n|]; exact hone k hk _ n hnk hn rfl
      · have : 0 ≤ B n / n := div_nonneg (hB0 n) (Nat.cast_nonneg n)
        have : 0 ≤ ArithmeticFunction.vonMangoldt k / k :=
          div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
        positivity
    have e : ∀ n m, |a n| * |a m| * (TMA.lamCoeff k * ((if n = m * k then (1 : ℝ) else 0) +
        (if m = n * k then 1 else 0))) = |a n| * |a m| * (TMA.lamCoeff k * (if n = m * k then (1 : ℝ) else 0)) +
        |a n| * |a m| * (TMA.lamCoeff k * (if m = n * k then (1 : ℝ) else 0)) := fun n m => by ring
    simp only [e, Finset.sum_add_distrib]
    linarith
  rw [Finset.mul_sum (Finset.Icc 2 K)]
  unfold FejerPrimeMoments.divisorMass
  simp only [Finset.mul_sum (s := Finset.Icc 2 K)]
  calc ∑ x ∈ S, ∑ y ∈ S, ∑ i ∈ Finset.Icc 2 K, |a x| * |a y| *
        (TMA.lamCoeff i * ((if x = y * i then (1 : ℝ) else 0) + (if y = x * i then 1 else 0)))
      = ∑ i ∈ Finset.Icc 2 K, ∑ x ∈ S, ∑ y ∈ S, |a x| * |a y| *
        (TMA.lamCoeff i * ((if x = y * i then (1 : ℝ) else 0) + (if y = x * i then 1 else 0))) :=
        (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum hterm
end WPA
theorem loc_mean_square (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {nL : ℕ} (L : Fin nL → Letter)
    (hL : ∀ i, (L i).Regular) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) (p : MvPolynomial (Fin nL) ℝ)
    (hp : lpLenLE L p 1) :
    ∃ C T₀ : ℝ, 0 ≤ C ∧ ∀ T ≥ T₀, ∀ U ≥ T, ∀ S : Finset Zeta23.zetaZeroConfig.carrier,
      (∀ z ∈ S, U ≤ |(z : ℂ).im| ∧ |(z : ℂ).im| ≤ 2 * U) →
        ∑ z ∈ S, (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C * U * Real.log U := by
  classical
  obtain ⟨Cc, hCc, hcb⟩ := WPA.locCoef_bound L hL hψ hψ1.le p hp
  obtain ⟨Bf, hBf⟩ := WPB.flat_sum
  obtain ⟨D, hD, hev⟩ := PairMoments.hermitian_two hRH w hψ hψ1
  obtain ⟨U₁, hU₁⟩ := Filter.eventually_atTop.mp hev
  set κ := |w.kap1| / (2 * π) with hκ
  have hκ0 : 0 ≤ κ := by positivity
  set Q := Cc ^ 2 * max Bf 0 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set C₀ := Q * (19 * κ + 2 * D)
  have hC₀ : 0 ≤ C₀ := by positivity
  refine ⟨2 * C₀, max U₁ 3, by positivity, fun T hT U hU S hS => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT1 : 1 < T := by linarith
  have hT0 : 0 < T := by linarith
  have hU3 : 3 ≤ U := by linarith
  have hU1 : 1 < U := by linarith
  have hU0 : 0 < U := by linarith
  have hUU₁ : U₁ ≤ U := le_trans (le_max_left _ _) (le_trans hT hU)
  have hlogU : 1 ≤ Real.log U := by
    rw [Real.le_log_iff_exp_le hU0]; have := Real.exp_one_lt_d9; linarith
  set N := ⌊T ^ ψ⌋₊
  set SN := Finset.Icc 1 N
  set c : ℕ → ℝ := fun n => WPA.locCoef L ψ T p n
  set a : ℕ → ℝ := fun n => c n / Real.sqrt n
  set Bn : ℕ → ℝ := fun n => ∏ q ∈ n.primeFactors, un T q
  have hBn0 : ∀ n, 0 ≤ Bn n := fun n => Finset.prod_nonneg fun q _ => WPB.WE.un_nonneg hT1 q
  have hNT : (N : ℝ) ≤ T := (Nat.floor_le (by positivity)).trans (by
    calc T ^ ψ ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le hψ1.le
      _ = T := Real.rpow_one T)
  have hSN : ∀ n ∈ SN, 1 ≤ n ∧ (n : ℝ) ≤ T := fun n hn => by
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
    exact ⟨h1, (Nat.cast_le.mpr h2).trans hNT⟩
  have hBn1 : ∀ n ∈ SN, Bn n ≤ 1 := fun n hn => WPA.prod_un_le_one hT1 (hSN n hn).2
  have ha : ∀ n ∈ SN, |a n| ≤ Cc * Bn n / Real.sqrt n := fun n hn => by
    simp only [a, abs_div, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact div_le_div_of_nonneg_right (hcb T hT1 n) (Real.sqrt_nonneg _)
  have hsq : ∑ n ∈ SN, a n ^ 2 ≤ Q := by
    have hpt : ∀ n ∈ SN, a n ^ 2 ≤ Cc ^ 2 * (Bn n / n) := fun n hn => by
      have h1 := ha n hn
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (hSN n hn).1
      have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by linarith)
      have hB := hBn1 n hn
      have hB0 := hBn0 n
      calc a n ^ 2 = |a n| ^ 2 := (sq_abs _).symm
        _ ≤ (Cc * Bn n / Real.sqrt n) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
        _ = Cc ^ 2 * (Bn n ^ 2 / n) := by rw [div_pow, hs]; ring
        _ ≤ Cc ^ 2 * (Bn n / n) := by
            gcongr
            nlinarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left ((hBf T (by linarith) N hNT).trans (le_max_left _ _)) (by positivity)
  set K := TMA.Nmax U 1
  have hK1 : 1 ≤ K := by
    simp only [K, TMA.Nmax, Real.rpow_one]
    exact Nat.le_floor (by push_cast; linarith)
  have hKU : (K : ℝ) ≤ 2 * U := by
    simp only [K, TMA.Nmax, Real.rpow_one]; exact Nat.floor_le (by linarith)
  have hmert : ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k ≤ Real.log U + 7 := by
    have h1 : ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k ≤
        ∑ k ∈ Finset.Ioc 0 K, ArithmeticFunction.vonMangoldt k / k :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => by
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ioc]; omega)
        fun k _ _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
    have h2 := Zeta23.Cheb.mertensFirst (x := (K : ℝ)) (by exact_mod_cast hK1)
    rw [Nat.floor_natCast] at h2
    have h3 : Real.log K ≤ Real.log 2 + Real.log U := by
      rw [← Real.log_mul (by norm_num) hU0.ne']
      exact Real.log_le_log (by exact_mod_cast hK1) hKU
    have h4 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have h5 : Real.log 4 ≤ 2 := by
      rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]; linarith
    linarith [(abs_le.mp h2).2]
  have hdiv : ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
      2 * Q * (Real.log U + 7) := by
    have h := WPA.div_sum_le SN K a Bn hCc hBn0 (fun n hn => (hSN n hn).1) hBn1 ha
    have hfl : ∑ m ∈ SN, Bn m / m ≤ max Bf 0 := (hBf T (by linarith) N hNT).trans (le_max_left _ _)
    have hm0 : 0 ≤ ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k :=
      Finset.sum_nonneg fun k _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg k)
    refine h.trans ?_
    calc 2 * Cc ^ 2 * (∑ m ∈ SN, Bn m / m) * ∑ k ∈ Finset.Icc 2 K, ArithmeticFunction.vonMangoldt k / k
        ≤ 2 * Cc ^ 2 * max Bf 0 * (Real.log U + 7) := by gcongr
      _ = 2 * Q * (Real.log U + 7) := by simp only [hQ]; ring
  have hpos : ∀ S' : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ S', U ≤ (z : ℂ).im ∧ (z : ℂ).im ≤ 2 * U) →
      ∑ z ∈ S', (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U := by
    intro S' hS'
    have hKr : SN ⊆ BHB.Krange ψ U :=
      Finset.Icc_subset_Icc_right (Nat.floor_mono (Real.rpow_le_rpow hT0.le hU hψ.le))
    obtain ⟨v, hv, hvb⟩ := hU₁ U hUU₁ SN SN hKr hKr a a
    have hx : ∀ z : Zeta23.zetaZeroConfig.carrier,
        ‖lpEval L ψ T (z : ℂ) p‖ = ‖FejerPrimeMoments.polynomial SN a U 1 z‖ := fun z => by
      rw [WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp (Zeta23.RH_implies_on_line hRH z.2), norm_star]
    have hPP : ∀ z : ℂ, (FejerPrimeMoments.polynomial SN a U 1 z *
        (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re =
          ‖FejerPrimeMoments.polynomial SN a U 1 z‖ ^ 2 := fun z => by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h U z := fun z =>
      mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
    have h1 : ∑ z ∈ S', (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤
        ∑ z ∈ S', TMA.cw w.h U z * (FejerPrimeMoments.polynomial SN a U 1 z *
          (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re := by
      refine Finset.sum_le_sum fun z hz => ?_
      rw [hx, hPP]
      have hh : 1 ≤ w.h ((z : ℂ).im / U) := w.h_ge_one _
        (by rw [le_div_iff₀ hU0]; linarith [(hS' z hz).1]) (by rw [div_le_iff₀ hU0]; linarith [(hS' z hz).2])
      unfold TMA.cw
      have hm : (0 : ℝ) ≤ Zeta23.zeroMult (z : ℂ) := Nat.cast_nonneg _
      have := sq_nonneg ‖FejerPrimeMoments.polynomial SN a U 1 z‖
      nlinarith [mul_le_mul_of_nonneg_left hh hm]
    have h2 : ∑ z ∈ S', TMA.cw w.h U z * (FejerPrimeMoments.polynomial SN a U 1 z *
        (starRingEnd ℂ) (FejerPrimeMoments.polynomial SN a U 1 z)).re ≤ v :=
      sum_le_hasSum S' (fun z _ => by rw [hPP]; exact mul_nonneg (hcw0 z) (sq_nonneg _)) hv
    have hlog2π : |Real.log (U / (2 * π))| ≤ Real.log U + 2 := by
      have h2π : 0 < 2 * π := by positivity
      rw [Real.log_div hU0.ne' h2π.ne']
      have a1 : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by linarith [Real.pi_gt_three])
      have a2 : Real.log (2 * π) ≤ 2 := by
        rw [Real.log_le_iff_le_exp h2π]
        have he : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        have := Real.exp_one_gt_d9
        rw [he]; nlinarith [Real.pi_lt_d2]
      rw [abs_le]; constructor <;> linarith
    have hk : ∀ n m, |PairMoments.kzero w U n m| ≤
        (if n = m then U * κ * |Real.log (U / (2 * π))| else 0) +
          U * κ * FejerPrimeMoments.divisorMass K n m := by
      intro n m
      unfold PairMoments.kzero
      refine (abs_sub _ _).trans (add_le_add ?_ (le_of_eq ?_))
      · split_ifs
        · rw [abs_mul, abs_mul, abs_div, abs_of_pos hU0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
        · simp
      · rw [abs_mul, abs_mul, abs_div, abs_of_pos hU0, abs_of_pos (by positivity : (0 : ℝ) < 2 * π),
          abs_of_nonneg (FejerPrimeMoments.divisorMass_nonneg _ _ _)]
    have hX : ∑ n ∈ SN, ∑ m ∈ SN, a n * a m * PairMoments.kzero w U n m ≤
        U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 +
          U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m := by
      calc ∑ n ∈ SN, ∑ m ∈ SN, a n * a m * PairMoments.kzero w U n m
          ≤ ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * ((if n = m then U * κ * |Real.log (U / (2 * π))| else 0) +
              U * κ * FejerPrimeMoments.divisorMass K n m) := by
            refine Finset.sum_le_sum fun n _ => Finset.sum_le_sum fun m _ => ?_
            refine (le_abs_self _).trans ?_
            rw [abs_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hk n m) (by positivity)
        _ = U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 +
              U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m := by
            simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
            congr 1
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n hn => ?_
              rw [Finset.sum_ite_eq SN n (fun m => |a n| * |a m| * (U * κ * |Real.log (U / (2 * π))|)),
                if_pos hn, ← sq_abs (a n)]
              ring
            · rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => ?_
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun m _ => by ring
    have hv' : v ≤ C₀ * U * Real.log U := by
      have hvb' := (abs_le.mp hvb).2
      have hsum2 : ∑ n ∈ SN, a n ^ 2 + ∑ m ∈ SN, a m ^ 2 ≤ 2 * Q := by linarith
      have e1 : U * κ * |Real.log (U / (2 * π))| * ∑ n ∈ SN, a n ^ 2 ≤ U * κ * (3 * Real.log U) * Q := by
        have : |Real.log (U / (2 * π))| ≤ 3 * Real.log U := by linarith
        have hs0 : 0 ≤ ∑ n ∈ SN, a n ^ 2 := Finset.sum_nonneg fun n _ => sq_nonneg _
        gcongr
      have e2 : U * κ * ∑ n ∈ SN, ∑ m ∈ SN, |a n| * |a m| * FejerPrimeMoments.divisorMass K n m ≤
          U * κ * (16 * Q * Real.log U) := by
        refine mul_le_mul_of_nonneg_left (hdiv.trans ?_) (by positivity)
        nlinarith
      have e3 : D * U * (∑ n ∈ SN, a n ^ 2 + ∑ m ∈ SN, a m ^ 2) ≤ 2 * D * Q * U * Real.log U := by
        have := mul_le_mul_of_nonneg_left hsum2 (by positivity : 0 ≤ D * U)
        have : D * U * (2 * Q) ≤ D * U * (2 * Q) * Real.log U := le_mul_of_one_le_right (by positivity) hlogU
        nlinarith
      have e4 : C₀ * U * Real.log U =
          U * κ * (3 * Real.log U) * Q + U * κ * (16 * Q * Real.log U) + 2 * D * Q * U * Real.log U := by
        simp only [C₀]
        ring
      linarith
    linarith
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z : Zeta23.zetaZeroConfig.carrier => 0 < (z : ℂ).im)]
  have hP : ∑ z ∈ S.filter (fun z : Zeta23.zetaZeroConfig.carrier => 0 < (z : ℂ).im),
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U :=
    hpos _ fun z hz => by
      obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz
      have h := hS z hzS
      rw [abs_of_pos hz0] at h
      exact h
  set cc : Zeta23.zetaZeroConfig.carrier → Zeta23.zetaZeroConfig.carrier :=
    fun z => ⟨star (z : ℂ), (WPA.conj_mem z.2).1⟩
  have hcc_inj : Set.InjOn cc (S.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 0 < (z : ℂ).im) : Set _) :=
    fun z _ z' _ h => by
      have : star (z : ℂ) = star (z' : ℂ) := congrArg Subtype.val h
      exact Subtype.ext (star_injective this)
  have hN : ∑ z ∈ S.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ 0 < (z : ℂ).im),
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 ≤ C₀ * U * Real.log U := by
    have hfun : ∀ z : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2 =
          (Zeta23.zeroMult ((cc z : ℂ)) : ℝ) * ‖lpEval L ψ T ((cc z : ℂ)) p‖ ^ 2 := fun z => by
      have hre : (z : ℂ).re = 1 / 2 := Zeta23.RH_implies_on_line hRH z.2
      have hre' : (star (z : ℂ)).re = 1 / 2 := by simpa using hre
      simp only [cc]
      rw [(WPA.conj_mem z.2).2, WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp hre',
        WPA.lpEval_eq_star_poly hψ hT1 hU1 p hp hre, WPA.poly_conj, norm_star, norm_star, norm_star]
    rw [Finset.sum_congr rfl fun z _ => hfun z, ← Finset.sum_image (f := fun z : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult (z : ℂ) : ℝ) * ‖lpEval L ψ T (z : ℂ) p‖ ^ 2) hcc_inj]
    refine hpos _ fun z hz => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨hzS, hz0⟩ := Finset.mem_filter.mp hz₀
    have h := hS z₀ hzS
    have hneg : (z₀ : ℂ).im < 0 := by
      rcases lt_or_eq_of_le (not_lt.mp hz0) with h' | h'
      · exact h'
      · rw [h', abs_zero] at h; linarith [h.1]
    rw [abs_of_neg hneg] at h
    simp only [cc, Complex.star_def, Complex.conj_im]
    exact ⟨h.1, h.2⟩
  linarith
end Distinct67
end
end Src_Distinct67_WPA_Localiser
section Src_Distinct67_WPA_LocSmooth
open MeasureTheory Filter Complex Matrix
open scoped BigOperators Real ComplexOrder
noncomputable section
namespace Distinct67
namespace WPA
variable {ν : ℕ}
theorem norm_cpow_neg_half {n : ℕ} (hn : 0 < n) {s : ℂ} (hs : s.re = 1 / 2) :
    ‖(n : ℂ) ^ (-s)‖ = 1 / Real.sqrt n := by
  rw [Complex.norm_natCast_cpow_of_pos hn, Complex.neg_re, hs, Real.sqrt_eq_rpow,
    Real.rpow_neg (Nat.cast_nonneg _), one_div, one_div]
theorem norm_Jwin_le (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (j k : Fin ν) {s : ℂ}
    (hs : s.re = 1 / 2) :
    ‖Jwin W ψ T j k s‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T *
      ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) := by
  have hL := Real.log_pos hT
  set Φ := 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm
  unfold Jwin
  refine (norm_sum_le _ _).trans ?_
  have hpt : ∀ n ∈ Finset.Icc 1 ⌊T ^ ψ⌋₊, ‖((ArithmeticFunction.vonMangoldt n / Real.log T : ℝ) : ℂ) *
      phiW W ψ j k (un T n) * (n : ℂ) ^ (-s)‖ ≤ Φ / Real.log T * (ArithmeticFunction.vonMangoldt n / Real.sqrt n) := by
    intro n hn
    have hn0 : 0 < n := (Finset.mem_Icc.mp hn).1
    rw [norm_mul, norm_mul, norm_cpow_neg_half hn0 hs, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg hL.le)]
    have := phiW_norm_le W hψ j k (un T n)
    have hΛ := (ArithmeticFunction.vonMangoldt_nonneg (n := n))
    calc ArithmeticFunction.vonMangoldt n / Real.log T * ‖phiW W ψ j k (un T n)‖ * (1 / Real.sqrt n)
        ≤ ArithmeticFunction.vonMangoldt n / Real.log T * Φ * (1 / Real.sqrt n) := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum hpt).trans ?_
  rw [← Finset.mul_sum]
  have hset : Finset.Icc 1 ⌊T ^ ψ⌋₊ = Finset.Ioc 0 ⌊T ^ ψ⌋₊ := by
    ext n; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
  rw [hset]
  have hx : 1 ≤ T ^ ψ := Real.one_le_rpow hT.le hψ.le
  have hΦ : 0 ≤ Φ / Real.log T := by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg
    have : 0 < ψ⁻¹ := inv_pos.mpr hψ
    positivity
  exact mul_le_mul_of_nonneg_left (Zeta23.Cheb.sum_vonMangoldt_div_sqrt_le hx) hΦ
theorem abs_locForm_le (W : Fin ν → Window) (ψ T : ℝ) (μ : ℕ) {ι : Type*} [Fintype ι]
    (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (xv : ι → ℂ) (s : ℂ) {Mb : ℝ}
    (hMb : ∀ j k, ‖(Mo W ψ T s - (μ : ℂ) • ccStar W) j k‖ ≤ Mb) :
    |locForm W ψ T μ H xv s| ≤ (∑ p, ∑ q, |H p q|) * Mb * ∑ i, ‖xv i‖ ^ 2 := by
  set X := ∑ i, ‖xv i‖ ^ 2
  have hX : ∀ i, ‖xv i‖ ^ 2 ≤ X := fun i =>
    Finset.single_le_sum (f := fun i => ‖xv i‖ ^ 2) (fun i _ => by positivity) (Finset.mem_univ i)
  unfold locForm
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun p _ => (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun q _ => ?_
  have hM := hMb p.1 q.1
  have hM0 : 0 ≤ Mb := (norm_nonneg _).trans hM
  have hxx : ‖xv p.2‖ * ‖xv q.2‖ ≤ X := by
    have h1 := hX p.2; have h2 := hX q.2
    nlinarith [sq_nonneg (‖xv p.2‖ - ‖xv q.2‖), norm_nonneg (xv p.2), norm_nonneg (xv q.2)]
  rw [abs_mul]
  calc |H p q| * |((Mo W ψ T s - (μ : ℂ) • ccStar W) p.1 q.1 * xv p.2 * star (xv q.2)).re|
      ≤ |H p q| * (Mb * X) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg (H p q))
        refine (Complex.abs_re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_star, mul_assoc]
        exact mul_le_mul hM hxx (by positivity) hM0
    _ = |H p q| * Mb * X := by ring
theorem norm_Mo_sub_le (W : Fin ν → Window) {ψ T : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (μ : ℕ) {s : ℂ}
    (hs : s.re = 1 / 2) (j k : Fin ν) :
    ‖(Mo W ψ T s - (μ : ℂ) • ccStar W) j k‖ ≤
      2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 / Real.log T * ((2 * Real.log 4 + 16) *
        Real.sqrt (T ^ ψ))) + μ * (W j).bvNorm * (W k).bvNorm := by
  have hG : ‖Gmat W ψ j k‖ ≤ 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := phiW_norm_le W hψ j k 0
  have hJ1 := norm_Jwin_le W hψ hT j k hs
  have hJ2 := norm_Jwin_le W hψ hT k j hs
  have hc : ∀ i, ‖cvec W i‖ ≤ (W i).bvNorm := fun i =>
    (norm_integral_le_integral_norm _).trans (W i).l1_le_bvNorm
  simp only [Mo, Matrix.sub_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, ccStar,
    Matrix.vecMulVec_apply, Pi.star_apply]
  have e1 : ∀ a b c d : ℂ, ‖a - b - c - d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := fun a b c d => by
    calc ‖a - b - c - d‖ ≤ ‖a - b - c‖ + ‖d‖ := norm_sub_le _ _
      _ ≤ ‖a - b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by gcongr; exact norm_sub_le _ _
  refine (e1 _ _ _ _).trans ?_
  rw [norm_star, norm_mul, norm_mul, norm_star, Complex.norm_natCast]
  have h4 : (μ : ℝ) * (‖cvec W j‖ * ‖cvec W k‖) ≤ μ * ((W j).bvNorm * (W k).bvNorm) := by
    have := hc j; have := hc k
    have := norm_nonneg (cvec W j); have := norm_nonneg (cvec W k)
    have := (W j).bvNorm_nonneg
    gcongr
  have e2 : 2 * π * ψ⁻¹ * (W k).bvNorm * (W j).bvNorm = 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm := by ring
  rw [e2] at hJ2
  have e3 : 2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm * (1 + 2 / Real.log T * ((2 * Real.log 4 + 16) *
        Real.sqrt (T ^ ψ))) + μ * (W j).bvNorm * (W k).bvNorm =
      2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm +
        2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T * ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) +
        2 * π * ψ⁻¹ * (W j).bvNorm * (W k).bvNorm / Real.log T * ((2 * Real.log 4 + 16) * Real.sqrt (T ^ ψ)) +
        μ * ((W j).bvNorm * (W k).bvNorm) := by ring
  rw [e3]
  linarith
theorem errProf_nonneg {K ψ T γ : ℝ} (hK : 0 ≤ K) (hψ : 0 < ψ) (hT : 1 < T) (hγ : 2 ≤ |γ|) :
    0 ≤ errProf K ψ T γ := by
  have hL := Real.log_pos hT
  have hγ0 : 0 < |γ| := by linarith
  have h1 : 0 ≤ Real.log (1 + |γ|) := Real.log_nonneg (by linarith)
  have h2 : 0 ≤ Real.log (1 + ψ * Real.log T / (2 * π)) := Real.log_nonneg (by
    have : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
    linarith)
  unfold errProf
  positivity
theorem pointwise_lower (W : Fin ν → Window) {ψ T K : ℝ} (hψ : 0 < ψ) (hT : 1 < T) (hK : 0 ≤ K)
    (μ : ℕ) (χ : ℕ → ℝ) (hχ : ∀ m, 0 ≤ χ m ∧ χ m ≤ 1) (hχμ : ∀ m, m < μ → χ m = 0)
    {ι : Type*} [Fintype ι] (H : Matrix (Fin ν × ι) (Fin ν × ι) ℝ) (hH : H.PosSemidef) (xv : ι → ℂ)
    (ρ : Zeta23.zetaZeroConfig.carrier) (hγ : 2 ≤ |(ρ : ℂ).im|)
    (hE : ∀ j k, ‖Emat W ψ T (lambdaGamma T (ρ : ℂ).im) ρ j k‖ ≤
      (π * (W j).bvNorm) * (π * (W k).bvNorm) * errProf K ψ T (ρ : ℂ).im) :
    -(H.trace * (∑ i, ‖xv i‖ ^ 2) * ((∑ j, ∑ k, ‖Gmat W ψ j k‖) * max (lambdaGamma T (ρ : ℂ).im - 1) 0 +
        (∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)) * errProf K ψ T (ρ : ℂ).im)) ≤
      χ (Zeta23.zeroMult ρ) * locForm W ψ T μ H xv ρ := by
  classical
  set cG := ∑ j, ∑ k, ‖Gmat W ψ j k‖
  set A := ∑ j, ∑ k, (π * (W j).bvNorm) * (π * (W k).bvNorm)
  set e := errProf K ψ T (ρ : ℂ).im
  have he : 0 ≤ e := errProf_nonneg hK hψ hT hγ
  have hcG : 0 ≤ cG := by positivity
  have hA : 0 ≤ A := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun k _ => by
    have := (W j).bvNorm_nonneg; have := (W k).bvNorm_nonneg; positivity
  set δ := cG * max (lambdaGamma T (ρ : ℂ).im - 1) 0 + A * e
  have hδ : 0 ≤ δ := by positivity
  have htr : 0 ≤ H.trace := hH.trace_nonneg
  have hX : 0 ≤ ∑ i, ‖xv i‖ ^ 2 := by positivity
  have hRHS : -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ 0 := by
    have := mul_nonneg (mul_nonneg htr hX) hδ; linarith
  obtain ⟨hχ0, hχ1⟩ := hχ (Zeta23.zeroMult ρ)
  by_cases hμ : μ ≤ Zeta23.zeroMult ρ
  · have hpsd := Mo_psd_of W hψ hT ρ hμ (lambdaGamma T (ρ : ℂ).im) δ (by
      have : ∑ j, ∑ k, ‖Emat W ψ T (lambdaGamma T (ρ : ℂ).im) ρ j k‖ ≤ A * e := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun j _ => by
          rw [Finset.sum_mul]; exact Finset.sum_le_sum fun k _ => hE j k
      have : max (lambdaGamma T (ρ : ℂ).im - 1) 0 * cG = cG * max (lambdaGamma T (ρ : ℂ).im - 1) 0 := mul_comm _ _
      linarith)
    have hlf := loc_trace_bound_gen (Mo W ψ T ρ - (μ : ℂ) • ccStar W) hδ hpsd H hH xv
    change -(δ * H.trace * ∑ i, ‖xv i‖ ^ 2) ≤ locForm W ψ T μ H xv ρ at hlf
    have hlf' : -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ locForm W ψ T μ H xv ρ := by linarith
    rcases le_total 0 (locForm W ψ T μ H xv ρ) with h | h
    · exact hRHS.trans (mul_nonneg hχ0 h)
    · calc -(H.trace * (∑ i, ‖xv i‖ ^ 2) * δ) ≤ locForm W ψ T μ H xv ρ := hlf'
        _ ≤ χ (Zeta23.zeroMult ρ) * locForm W ψ T μ H xv ρ := by nlinarith
  · rw [hχμ _ (not_le.mp hμ), zero_mul]
    exact hRHS
theorem errProf_split {K ψ T γ δ : ℝ} (hK : 0 ≤ K) (hψ : 0 < ψ) (hT : 1 < T) (hγ : 2 ≤ |γ|) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) :
    errProf K ψ T γ ≤ (2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 +
        K * (2 * π / (ψ * Real.log T))) / γ ^ 2 +
      K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π))) *
        |γ| ^ (δ - 1) := by
  have hL := Real.log_pos hT
  set ϱ := 2 * π / (ψ * Real.log T)
  have hϱ : 0 < ϱ := by positivity
  set ℓ := Real.log (1 + ψ * Real.log T / (2 * π))
  have hℓ0 : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
  have hℓ : 0 ≤ ℓ := Real.log_nonneg (by linarith)
  have hγ0 : 0 < |γ| := by linarith
  have hγ2 : γ ^ 2 = |γ| ^ 2 := (sq_abs γ).symm
  unfold errProf
  rw [← sq_abs γ] at *
  have hp : Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2 ≤ Real.exp (ψ * Real.log T / 2) * ϱ ^ 2 / |γ| ^ 2 := by
    have hm : (|γ| / ϱ) ^ 2 ≤ max 1 (|γ| / ϱ) ^ 2 := pow_le_pow_left₀ (by positivity) (le_max_right _ _) 2
    calc Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2 ≤ Real.exp (ψ * Real.log T / 2) / (|γ| / ϱ) ^ 2 :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) hm
      _ = _ := by field_simp
  have hpow : |γ| ^ (δ - 1) = |γ| ^ δ / |γ| := by
    rw [Real.rpow_sub hγ0, Real.rpow_one]
  have hγδ : 1 ≤ |γ| ^ δ := Real.one_le_rpow (by linarith) hδ.le
  have hlog : Real.log (1 + |γ|) ≤ 2 / δ * |γ| ^ δ := by
    have h1 := Real.log_le_rpow_div (by linarith : (0 : ℝ) ≤ 1 + |γ|) hδ
    have h2 : (1 + |γ|) ^ δ ≤ (2 * |γ|) ^ δ := Real.rpow_le_rpow (by linarith) (by linarith) hδ.le
    have h3 : (2 * |γ|) ^ δ = 2 ^ δ * |γ| ^ δ := Real.mul_rpow (by norm_num) hγ0.le
    have h4 : (2 : ℝ) ^ δ ≤ 2 := by
      calc (2 : ℝ) ^ δ ≤ 2 ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hδ1
        _ = 2 := Real.rpow_one 2
    have : (1 + |γ|) ^ δ / δ ≤ 2 * |γ| ^ δ / δ := by
      apply div_le_div_of_nonneg_right _ hδ.le
      rw [h3] at h2; nlinarith [Real.rpow_nonneg hγ0.le δ]
    calc Real.log (1 + |γ|) ≤ 2 * |γ| ^ δ / δ := h1.trans this
      _ = 2 / δ * |γ| ^ δ := by ring
  have hbr : 1 + Real.log (1 + |γ|) + ℓ ≤ (1 + 2 / δ + ℓ) * |γ| ^ δ := by nlinarith
  have hl : ϱ ^ 2 * (1 + Real.log (1 + |γ|) + ℓ) / |γ| ≤ ϱ ^ 2 * (1 + 2 / δ + ℓ) * |γ| ^ (δ - 1) := by
    rw [hpow, mul_div_assoc', div_le_div_iff_of_pos_right hγ0, mul_assoc]
    exact mul_le_mul_of_nonneg_left hbr (by positivity)
  have hK' := mul_le_mul_of_nonneg_left hl hK
  calc 2 * (Real.exp (ψ * Real.log T / 2) / max 1 (|γ| / ϱ) ^ 2) +
        K * (ϱ / |γ| ^ 2 + ϱ ^ 2 * (1 + Real.log (1 + |γ|) + ℓ) / |γ|)
      ≤ 2 * (Real.exp (ψ * Real.log T / 2) * ϱ ^ 2 / |γ| ^ 2) +
        K * (ϱ / |γ| ^ 2) + K * (ϱ ^ 2 * (1 + 2 / δ + ℓ) * |γ| ^ (δ - 1)) := by nlinarith
    _ = _ := by ring
theorem sum_errProf_le (w : TMA.HeightWeight) {B Nc Cw T δ E₁ E₂ : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ x, |x| ≤ 1 → w.h x ≤ B * x ^ 2) (hT : 2 ≤ T) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂)
    (hcount : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, (∀ z ∈ s, |(z : ℂ).im| ≤ T) →
      ∑ z ∈ s, (Zeta23.zeroMult (z : ℂ) : ℝ) ≤ Nc)
    (hcw : ∀ s : Finset Zeta23.zetaZeroConfig.carrier, ∑ z ∈ s, TMA.cw w.h T z ≤ Cw)
    (s : Finset Zeta23.zetaZeroConfig.carrier) (hs : ∀ z ∈ s, 2 ≤ |(z : ℂ).im|) :
    ∑ z ∈ s, TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤
      (E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * (B * Nc + Cw) := by
  classical
  have hT0 : 0 < T := by linarith
  set g : ℝ := E₁ / T ^ 2 + E₂ * T ^ (δ - 1)
  have hg : 0 ≤ g := by positivity
  rw [← Finset.sum_filter_add_sum_filter_not s (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T)]
  have hcw0 : ∀ z : Zeta23.zetaZeroConfig.carrier, 0 ≤ TMA.cw w.h T z := fun z =>
    mul_nonneg (Nat.cast_nonneg _) (w.h_nonneg _)
  have hlow : ∑ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T),
      TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * B * Nc := by
    have hpt : ∀ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => |(z : ℂ).im| ≤ T),
        TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤
          g * B * (Zeta23.zeroMult (z : ℂ) : ℝ) := by
      intro z hz
      simp only [Finset.mem_filter] at hz
      obtain ⟨hzs, hzT⟩ := hz
      have hγ := hs z hzs
      have hγ0 : 0 < |(z : ℂ).im| := by linarith
      have hx : |(z : ℂ).im / T| ≤ 1 := by rw [abs_div, abs_of_pos hT0, div_le_one hT0]; exact hzT
      have hcwz : TMA.cw w.h T z ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (B * ((z : ℂ).im / T) ^ 2) :=
        mul_le_mul_of_nonneg_left (hB _ hx) (Nat.cast_nonneg _)
      have hsq : ((z : ℂ).im) ^ 2 = |(z : ℂ).im| ^ 2 := (sq_abs _).symm
      have hm := (Nat.cast_nonneg (Zeta23.zeroMult (z : ℂ)) : (0 : ℝ) ≤ _)
      have hr : |(z : ℂ).im| ^ 2 * |(z : ℂ).im| ^ (δ - 1) ≤ T ^ 2 * T ^ (δ - 1) := by
        rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_add hγ0, ← Real.rpow_add hT0]
        exact Real.rpow_le_rpow (abs_nonneg _) hzT (by push_cast; linarith)
      calc TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1))
          ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * (B * ((z : ℂ).im / T) ^ 2) *
              (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) :=
            mul_le_mul_of_nonneg_right hcwz (by positivity)
        _ = (Zeta23.zeroMult (z : ℂ) : ℝ) * B * (E₁ / T ^ 2 +
              E₂ * (|(z : ℂ).im| ^ 2 * |(z : ℂ).im| ^ (δ - 1)) / T ^ 2) := by
            rw [div_pow, hsq]; field_simp
        _ ≤ (Zeta23.zeroMult (z : ℂ) : ℝ) * B * (E₁ / T ^ 2 + E₂ * (T ^ 2 * T ^ (δ - 1)) / T ^ 2) := by
            gcongr
        _ = g * B * (Zeta23.zeroMult (z : ℂ) : ℝ) := by simp only [g]; field_simp
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcount _ fun z hz => (Finset.mem_filter.mp hz).2) (by positivity)
  have hhigh : ∑ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| ≤ T),
      TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * Cw := by
    have hpt : ∀ z ∈ s.filter (fun z : Zeta23.zetaZeroConfig.carrier => ¬ |(z : ℂ).im| ≤ T),
        TMA.cw w.h T z * (E₁ / ((z : ℂ).im) ^ 2 + E₂ * |(z : ℂ).im| ^ (δ - 1)) ≤ g * TMA.cw w.h T z := by
      intro z hz
      simp only [Finset.mem_filter, not_le] at hz
      have hTz := hz.2
      have hγ0 : 0 < |(z : ℂ).im| := by linarith
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_right ?_ (hcw0 z)
      have h1 : E₁ / ((z : ℂ).im) ^ 2 ≤ E₁ / T ^ 2 := by
        rw [← sq_abs]
        exact div_le_div_of_nonneg_left hE₁ (by positivity) (pow_le_pow_left₀ hT0.le hTz.le 2)
      have h2 : |(z : ℂ).im| ^ (δ - 1) ≤ T ^ (δ - 1) :=
        Real.rpow_le_rpow_of_nonpos hT0 hTz.le (by linarith)
      have := mul_le_mul_of_nonneg_left h2 hE₂
      simp only [g]; linarith
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hcw _) hg
  calc _ ≤ g * B * Nc + g * Cw := add_le_add hlow hhigh
    _ = g * (B * Nc + Cw) := by ring
theorem eventually_small {a : ℝ} (ha : a < 1) (C : ℝ) (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, C * T ^ a * Real.log T ^ b ≤ ε * T := by
  have ho := (isLittleO_log_rpow_rpow_atTop (b : ℝ) (by linarith : 0 < 1 - a)).def
    (by positivity : 0 < ε / (|C| + 1))
  filter_upwards [ho, eventually_ge_atTop (1 : ℝ)] with T hT hT1
  have hT0 : 0 < T := by linarith
  have hlog : 0 ≤ Real.log T := Real.log_nonneg hT1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_natCast, abs_of_nonneg (pow_nonneg hlog b),
    abs_of_nonneg (Real.rpow_nonneg hT0.le _)] at hT
  have hTa : 0 < T ^ a := Real.rpow_pos_of_pos hT0 a
  have hprod : T ^ a * T ^ (1 - a) = T := by rw [← Real.rpow_add hT0]; simp
  calc C * T ^ a * Real.log T ^ b ≤ |C| * T ^ a * Real.log T ^ b := by
        gcongr; exact le_abs_self C
    _ ≤ |C| * T ^ a * (ε / (|C| + 1) * T ^ (1 - a)) := by gcongr
    _ = |C| / (|C| + 1) * ε * (T ^ a * T ^ (1 - a)) := by ring
    _ ≤ 1 * ε * T := by
        rw [hprod]
        gcongr
        rw [div_le_one (by positivity)]; linarith
    _ = ε * T := by ring
theorem crude_T {ψ T : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 5 ≤ T) :
    1 ≤ Real.log T ∧ 2 * π / (ψ * Real.log T) ≤ 2 * π / ψ ∧ Real.exp (ψ * Real.log T / 2) ≤ T ^ (1 / 2 : ℝ) ∧
      Real.log (1 + ψ * Real.log T / (2 * π)) ≤ Real.log T ∧ (2 * T + 5) * Real.log (T + 5) ≤ 6 * T * Real.log T := by
  have hT0 : 0 < T := by linarith
  have hL1 : 1 ≤ Real.log T := by
    rw [Real.le_log_iff_exp_le hT0]; have := Real.exp_one_lt_d9; linarith
  have hL : 0 < Real.log T := by linarith
  refine ⟨hL1, ?_, ?_, ?_, ?_⟩
  · apply div_le_div_of_nonneg_left (by positivity) hψ
    nlinarith
  · rw [Real.rpow_def_of_pos hT0]
    apply Real.exp_le_exp.mpr; nlinarith
  · have h1 := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + ψ * Real.log T / (2 * π))
    have h2 : ψ * Real.log T / (2 * π) ≤ Real.log T := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    linarith
  · have h1 : Real.log (T + 5) ≤ 2 * Real.log T := by
      have : Real.log (T + 5) ≤ Real.log (2 * T) := Real.log_le_log (by linarith) (by linarith)
      rw [Real.log_mul (by norm_num) hT0.ne'] at this
      have : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by linarith)
      linarith
    have h2 : 2 * T + 5 ≤ 3 * T := by linarith
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ T + 5)
    nlinarith
theorem pow_id1 {T ψ : ℝ} (hT0 : 0 < T) : T ^ (1 / 2 : ℝ) / T ^ 2 * T ^ ψ * T = T ^ (ψ - 1 / 2) := by
  have h : T ^ (ψ - 1 / 2) = T ^ ((1 / 2 : ℝ) + ψ + 1 - 2) := by congr 1; ring
  rw [h, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one, Real.rpow_two]
  ring
theorem pow_id2 {T ψ δ : ℝ} (hT0 : 0 < T) : T ^ (δ - 1) * T ^ ψ * T = T ^ (ψ + δ) := by
  have h : T ^ (ψ + δ) = T ^ ((δ - 1) + ψ + 1) := by congr 1; ring
  rw [h, Real.rpow_add hT0, Real.rpow_add hT0, Real.rpow_one]
theorem E_bounds {ψ T K δ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (hT : 5 ≤ T) (hK : 0 ≤ K) (hδ : 0 < δ) :
    2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 + K * (2 * π / (ψ * Real.log T)) ≤
        (2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)) * T ^ (1 / 2 : ℝ) ∧
      K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π))) ≤
        K * (2 * π / ψ) ^ 2 * (2 + 2 / δ) * Real.log T := by
  obtain ⟨hL1, hϱ, hexp, hℓ, -⟩ := crude_T hψ hψ1 hT
  have hT1 : 1 ≤ T := by linarith
  have hL : 0 < Real.log T := by linarith
  have hϱ0 : 0 < 2 * π / (ψ * Real.log T) := by positivity
  have hϱ2 : (2 * π / (ψ * Real.log T)) ^ 2 ≤ (2 * π / ψ) ^ 2 := pow_le_pow_left₀ hϱ0.le hϱ 2
  have hs : 1 ≤ T ^ (1 / 2 : ℝ) := Real.one_le_rpow hT1 (by norm_num)
  have hℓ0 : 0 ≤ Real.log (1 + ψ * Real.log T / (2 * π)) := Real.log_nonneg (by
    have : 0 ≤ ψ * Real.log T / (2 * π) := by positivity
    linarith)
  constructor
  · have a1 : 2 * Real.exp (ψ * Real.log T / 2) * (2 * π / (ψ * Real.log T)) ^ 2 ≤
        2 * T ^ (1 / 2 : ℝ) * (2 * π / ψ) ^ 2 :=
      mul_le_mul (by linarith) hϱ2 (by positivity) (by positivity)
    have a2 : K * (2 * π / (ψ * Real.log T)) ≤ K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := by
      calc K * (2 * π / (ψ * Real.log T)) ≤ K * (2 * π / ψ) := mul_le_mul_of_nonneg_left hϱ hK
        _ ≤ K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := le_mul_of_one_le_right (by positivity) hs
    have : (2 * (2 * π / ψ) ^ 2 + K * (2 * π / ψ)) * T ^ (1 / 2 : ℝ) =
        2 * T ^ (1 / 2 : ℝ) * (2 * π / ψ) ^ 2 + K * (2 * π / ψ) * T ^ (1 / 2 : ℝ) := by ring
    linarith
  · have hbr : 1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π)) ≤ (2 + 2 / δ) * Real.log T := by
      have : 0 ≤ 2 / δ := by positivity
      nlinarith
    calc K * (2 * π / (ψ * Real.log T)) ^ 2 * (1 + 2 / δ + Real.log (1 + ψ * Real.log T / (2 * π)))
        ≤ K * (2 * π / ψ) ^ 2 * ((2 + 2 / δ) * Real.log T) := by gcongr
      _ = _ := by ring
theorem err_alg {T ψ δ Cx E₁ E₂ N c₁ c₂ c₃ Lg : ℝ} (hT0 : 0 < T) (hCx : 0 ≤ Cx) (hE₁ : 0 ≤ E₁)
    (hE₂ : 0 ≤ E₂) (hN : 0 ≤ N) (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) (hLg : 0 ≤ Lg)
    (hE₁' : E₁ ≤ c₁ * T ^ (1 / 2 : ℝ)) (hE₂' : E₂ ≤ c₂ * Lg) (hN' : N ≤ c₃ * T * Lg) :
    Cx * T ^ ψ * ((E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * N) ≤
      Cx * (c₁ * c₃ * T ^ (ψ - 1 / 2) * Lg + c₂ * c₃ * T ^ (ψ + δ) * Lg ^ 2) := by
  have hTψ : 0 ≤ T ^ ψ := Real.rpow_nonneg hT0.le ψ
  have hTd : 0 ≤ T ^ (δ - 1) := Real.rpow_nonneg hT0.le _
  have h1 : E₁ / T ^ 2 + E₂ * T ^ (δ - 1) ≤ c₁ * T ^ (1 / 2 : ℝ) / T ^ 2 + c₂ * Lg * T ^ (δ - 1) :=
    add_le_add (div_le_div_of_nonneg_right hE₁' (by positivity)) (mul_le_mul_of_nonneg_right hE₂' hTd)
  have h0 : 0 ≤ E₁ / T ^ 2 + E₂ * T ^ (δ - 1) := by positivity
  calc Cx * T ^ ψ * ((E₁ / T ^ 2 + E₂ * T ^ (δ - 1)) * N)
      ≤ Cx * T ^ ψ * ((c₁ * T ^ (1 / 2 : ℝ) / T ^ 2 + c₂ * Lg * T ^ (δ - 1)) * (c₃ * T * Lg)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul h1 hN' hN (le_trans h0 h1)
    _ = Cx * (c₁ * c₃ * (T ^ (1 / 2 : ℝ) / T ^ 2 * T ^ ψ * T) * Lg +
          c₂ * c₃ * (T ^ (δ - 1) * T ^ ψ * T) * Lg ^ 2) := by ring
    _ = _ := by rw [pow_id1 hT0, pow_id2 hT0]
theorem final_arith {ε T Lg c₀ G1 c₄ : ℝ} (hε : 0 < ε) (hT0 : 0 < T) (hL1 : 1 ≤ Lg)
    (h0 : c₀ ≤ ε / (12 * π) * T) (hG1 : G1 ≤ 2 * (ε / (12 * π) * T * Lg))
    (hc4 : c₄ ≤ ε / (12 * π) * Lg) :
    -(ε * (T * Lg / (2 * π))) ≤ -(c₀ + G1 + c₄ * T) := by
  set ε' := ε / (12 * π)
  have hε' : 0 < ε' := by positivity
  have a0 : c₀ ≤ ε' * T * Lg := le_trans h0 (le_mul_of_one_le_right (by positivity) hL1)
  have a4 : c₄ * T ≤ ε' * T * Lg := by
    have := mul_le_mul_of_nonneg_right hc4 hT0.le; linarith
  have hfin : ε' * T * Lg * 4 ≤ ε * (T * Lg / (2 * π)) := by
    have hTL : 0 ≤ T * Lg := by positivity
    have e : ε' * T * Lg * 4 = ε * (T * Lg) / (3 * π) := by simp only [ε']; field_simp; ring
    rw [e, show ε * (T * Lg / (2 * π)) = ε * (T * Lg) / (2 * π) by ring]
    apply div_le_div_of_nonneg_left (by positivity) (by positivity)
    nlinarith [Real.pi_pos]
  linarith
end WPA
end Distinct67
end
end Src_Distinct67_WPA_LocSmooth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
