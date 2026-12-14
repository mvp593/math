/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Mol
set_option maxHeartbeats 4000000
section Src_MarkedMM

open MeasureTheory Filter Topology
open scoped BigOperators Real
noncomputable section
namespace Distinct67.MarkedMixed
open Distinct67 Distinct67.WPD Distinct67.WPD.MMAux Distinct67.WPB.MB
def HrG (P κ : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) (v : Fin r → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (-(∑ i ∈ S, κ.eval (u i) + ∑ j : Fin r, κ.eval (v j)) *
      Pc P θ (∑ i ∈ S, u i + ∑ j : Fin r, v j) * psi r S u (∑ j : Fin r, v j))
def GrG (P κ : Polynomial ℝ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ) (x : Fin (d + r) → ℝ) : ℝ :=
  K (fun i => x (Fin.castAdd r i)) * (∏ j : Fin r, ind (x (Fin.natAdd d j))) *
    HrG P κ θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j))
def JrG (P κ : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} (u : Fin d → ℝ) : ℝ :=
  ∫ v : Fin r → ℝ, (∏ j, ind (v j)) * HrG P κ θ r u v
theorem markedMolCoef_supp {P κ : Polynomial ℝ} {θ T R : ℝ} (hT : 1 < T) (hθR : θ ≤ R) {k : ℕ}
    (hk : markedMolCoef P κ θ T k ≠ 0) : 1 ≤ k ∧ k ≤ ⌊T ^ R⌋₊ ∧ Squarefree k := by
  have h1 : -(ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k) ≠ 0 := left_ne_zero_of_mul hk
  have hμ : ArithmeticFunction.moebius k ≠ 0 := by
    intro h; apply h1; simp [h]
  have hsq := ArithmeticFunction.moebius_ne_zero_iff_squarefree.mp hμ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hsq.ne_zero
  have hPt : Ptilde P θ (un T k) ≠ 0 := right_ne_zero_of_mul h1
  have hu : un T k ≤ θ := by
    by_contra h
    apply hPt
    simp only [Ptilde]
    exact ite_eq_right_iff.mpr fun h' => absurd h'.2 h
  exact ⟨hk1, le_floor_of_un_le hT hk1 hu hθR, hsq⟩
theorem sum_kappa_prod_tuple (κ : Polynomial ℝ) (T : ℝ) {d r : ℕ}
    {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime) (hpq : ∀ i j, p i ≠ q j)
    (S : Finset (Fin d)) :
    ∑ ℓ ∈ ((∏ i ∈ S, p i) * ∏ j, q j).primeFactors, κ.eval (un T ℓ) =
      ∑ i ∈ S, κ.eval (un T (p i)) + ∑ j : Fin r, κ.eval (un T (q j)) := by
  classical
  have hS0 : ∏ i ∈ S, p i ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => (hpr i).ne_zero
  have hq0 : ∏ j, q j ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => (hqr j).ne_zero
  have hpf1 : (∏ i ∈ S, p i).primeFactors = S.image p := by
    ext ℓ
    simp only [Nat.mem_primeFactors, Finset.mem_image]
    constructor
    · rintro ⟨hℓ, hdvd, _⟩
      obtain ⟨i, hi, hidvd⟩ := (hℓ.prime.dvd_finsetProd_iff _).mp hdvd
      exact ⟨i, hi, ((Nat.prime_dvd_prime_iff_eq hℓ (hpr i)).mp hidvd).symm⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨hpr i, Finset.dvd_prod_of_mem p hi, hS0⟩
  have hpf2 : (∏ j, q j).primeFactors = Finset.univ.image q := primeFactors_prod_tuple hq hqr
  have hdisj : Disjoint (S.image p) (Finset.univ.image q) := by
    rw [Finset.disjoint_left]
    intro ℓ h1 h2
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp h2
    exact hpq i j hj.symm
  rw [Nat.primeFactors_mul hS0 hq0, hpf1, hpf2, Finset.sum_union hdisj,
    Finset.sum_image (fun a _ b _ h => hp h), Finset.sum_image (fun a _ b _ h => hq h)]
theorem term_eval_marked {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {T : ℝ} (hT : 1 < T) {r : ℕ} (hr : r < 3)
    {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    {q : Fin r → ℕ} (hq : Function.Injective q) (hqr : ∀ j, (q j).Prime) (hpq : ∀ i j, p i ≠ q j)
    (S : Finset (Fin d)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ((Real.log T)⁻¹ ^ 2 * (markedMolCoef P κ θ T ((∏ i ∈ S, p i) * ∏ j, q j) *
        ckn T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i))) =
    (Real.log T)⁻¹ ^ (d + r) * ((∏ i, lam (p i)) * ∏ j, c2 (q j)) *
      (K (fun i => un T (p i)) * ((-1 : ℝ) ^ S.card *
        (-(∑ i ∈ S, κ.eval (un T (p i)) + ∑ j : Fin r, κ.eval (un T (q j))) *
          Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
          psi r S (fun i => un T (p i)) (∑ j, un T (q j))))) := by
  have h1 : kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) =
      (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) := by
    have hL : 0 < Real.log T := Real.log_pos hT
    have hP0 : ∏ i, (p i : ℝ) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hpr i).ne_zero
    rw [kernCoef_tuple K hKs T hp hpr, prod_un_eq, Nat.cast_prod]
    simp only [lam, Finset.prod_div_distrib]
    field_simp
  have hqp : Nat.Coprime (∏ j, q j) (∏ i, p i) := (coprime_tuple_iff hpr hqr).mpr hpq
  have hcopS : Nat.Coprime (∏ i ∈ S, p i) (∏ j, q j) :=
    (hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ S))).symm
  have hS0 : ∀ i ∈ S, p i ≠ 0 := fun i _ => (hpr i).ne_zero
  have hq0 : ∀ j ∈ (Finset.univ : Finset (Fin r)), q j ≠ 0 := fun j _ => (hqr j).ne_zero
  have hun : un T ((∏ i ∈ S, p i) * ∏ j, q j) = ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) := by
    rw [un_mul (Finset.prod_ne_zero_iff.mpr hS0) (Finset.prod_ne_zero_iff.mpr hq0), un_prod S hS0,
      un_prod Finset.univ hq0]
  have hnn : 0 ≤ ∑ i ∈ S, un T (p i) + ∑ j, un T (q j) :=
    add_nonneg (Finset.sum_nonneg fun i _ => un_nonneg hT (hpr i).one_lt.le)
      (Finset.sum_nonneg fun j _ => un_nonneg hT (hqr j).one_lt.le)
  have h2 : markedMolCoef P κ θ T ((∏ i ∈ S, p i) * ∏ j, q j) =
      -((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ r) * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
        (∑ i ∈ S, κ.eval (un T (p i)) + ∑ j : Fin r, κ.eval (un T (q j))) := by
    rw [markedMolCoef, ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcopS, hun,
      Pc_eq hP hθ hnn, sum_kappa_prod_tuple κ T hp hpr hq hqr hpq S]
    push_cast
    rw [moebius_prod_tuple hp hpr S]
    have := moebius_prod_tuple hq hqr Finset.univ
    rw [Finset.card_univ, Fintype.card_fin] at this
    rw [this]
  have hcop' : Nat.Coprime (∏ j, q j) (∏ i ∈ Sᶜ, p i) :=
    hqp.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ))
  have h3 : ckn T ((∏ i ∈ S, p i) * ∏ j, q j) (∏ i, p i) = cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) := by
    rw [← Finset.prod_mul_prod_compl S p]
    exact ckn_mul T (Finset.prod_pos fun i _ => (hpr i).pos) hcop'
  have h4 := cexp_eval hT hr hp hpr hq hqr S
  rw [h1, h2, h3]
  calc (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) *
        ((Real.log T)⁻¹ ^ 2 *
          (-((-1 : ℝ) ^ S.card * (-1 : ℝ) ^ r) * Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j)) *
            (∑ i ∈ S, κ.eval (un T (p i)) + ∑ j : Fin r, κ.eval (un T (q j))) *
            cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i)))
      = (Real.log T)⁻¹ ^ d * (∏ i, lam (p i)) * K (fun i => un T (p i)) *
        ((-1 : ℝ) ^ S.card *
          (-(∑ i ∈ S, κ.eval (un T (p i)) + ∑ j : Fin r, κ.eval (un T (q j))) *
            Pc P θ (∑ i ∈ S, un T (p i) + ∑ j, un T (q j))) *
          ((-1 : ℝ) ^ r * cexp T (∏ j, q j) (∏ i ∈ Sᶜ, p i) * (Real.log T)⁻¹ ^ 2)) := by ring
    _ = _ := by rw [h4, pow_add]; ring
theorem GrG_append {P κ : Polynomial ℝ} {θ : ℝ} {d : ℕ} (K : (Fin d → ℝ) → ℝ) {r : ℕ} {T : ℝ} (hT : 1 < T)
    (p : Fin d → ℕ) {q : Fin r → ℕ} (hqr : ∀ j, (q j).Prime) :
    GrG P κ θ K r (fun i => un T (Fin.append p q i)) =
      K (fun i => un T (p i)) * HrG P κ θ r (fun i => un T (p i)) (fun j => un T (q j)) := by
  simp only [GrG, Fin.append_left, Fin.append_right]
  rw [Finset.prod_eq_one (fun j _ => ind_of_nonneg (un_nonneg hT (hqr j).one_lt.le)), mul_one]
theorem inner_eq_marked {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R : ℝ} (hθR : θ ≤ R) {T : ℝ} (hT : 1 < T)
    {p : Fin d → ℕ} (hpd : p ∈ distinctPrimeTuples d (T ^ R)) :
    kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
      ∑ k ∈ Finset.Icc 1 ⌊T ^ R⌋₊, (Real.log T)⁻¹ ^ 2 * (markedMolCoef P κ θ T k * ckn T k (∏ i, p i)) =
    ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
      ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          GrG P κ θ K r (fun i => un T (Fin.append p q i))) := by
  classical
  have hp : Function.Injective p := (mem_dpt.mp hpd).2
  have hpr : ∀ i, (p i).Prime := fun i => ((mem_dpt.mp hpd).1 i).2
  set N := ⌊T ^ R⌋₊
  set f : ℕ → ℝ := fun k => (Real.log T)⁻¹ ^ 2 * (markedMolCoef P κ θ T k * ckn T k (∏ i, p i)) with hfdef
  have hfmol : ∀ k, f k ≠ 0 → markedMolCoef P κ θ T k ≠ 0 := fun k hk h => hk (by simp [hfdef, h])
  have hf : ∀ k, f k ≠ 0 → 1 ≤ k ∧ k ≤ N ∧ Squarefree k := fun k hk => markedMolCoef_supp hT hθR (hfmol k hk)
  have hfS : ∀ S : Finset (Fin d), ∀ k', Nat.Coprime k' (∏ i, p i) → f ((∏ i ∈ S, p i) * k') ≠ 0 →
      k' ≤ N ∧ Squarefree k' ∧ k'.primeFactors.card < 3 := by
    intro S k' hk' hne
    obtain ⟨_, h2, h3⟩ := hf _ hne
    have hg : 0 < ∏ i ∈ S, p i := Finset.prod_pos fun i _ => (hpr i).pos
    have hc : ckn T ((∏ i ∈ S, p i) * k') (∏ i, p i) ≠ 0 := fun h => hne (by simp [hfdef, h])
    rw [← Finset.prod_mul_prod_compl S p,
      ckn_mul T hg (hk'.coprime_dvd_right (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ Sᶜ)))]
      at hc
    exact ⟨(Nat.le_mul_of_pos_left k' hg).trans h2, h3.squarefree_of_dvd (Dvd.intro_left _ rfl),
      (cexp_support hc).2⟩
  have key : ∀ r ∈ Finset.range 3, ∀ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
      ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * f ((∏ i ∈ S, p i) * ∏ j, q j) =
        (Real.log T)⁻¹ ^ (d + r) * ((∏ i, (lam (Fin.append p q i) + dl d i (Fin.append p q i))) *
          GrG P κ θ K r (fun i => un T (Fin.append p q i))) := by
    intro r hr q hq
    obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
    have hqi : Function.Injective q := (mem_dpt.mp hq1).2
    have hqr : ∀ j, (q j).Prime := fun j => ((mem_dpt.mp hq1).1 j).2
    have hr3 : r < 3 := Finset.mem_range.mp hr
    simp only [hfdef]
    rw [Finset.sum_congr rfl fun S _ => term_eval_marked hP hθ hKs hT hr3 hp hpr hqi hqr hq2 S,
      ← Finset.mul_sum, GrG_append K hT p hqr, weight_append p hqr]
    simp only [← Finset.mul_sum, HrG]
    ring
  calc kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ k ∈ Finset.Icc 1 N, f k
      = kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) * ∑ S : Finset (Fin d),
          ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
            ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        rw [sum_gcd_split p hp hpr N f hf]
        congr 1
        exact Finset.sum_congr rfl fun S _ =>
          sum_coprime_split hpr N (T ^ R) le_rfl (fun k' => f ((∏ i ∈ S, p i) * k')) (hfS S)
    _ = ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
          ∑ q ∈ (distinctPrimeTuples r (T ^ R)).filter (fun q => ∀ i j, p i ≠ q j),
            ∑ S : Finset (Fin d), kernCoef d K T (∏ i, p i) / ((∏ i, p i : ℕ) : ℝ) *
              f ((∏ i ∈ S, p i) * ∏ j, q j) := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun S _ => by ring
    _ = _ := by
        refine Finset.sum_congr rfl fun r hr => ?_
        congr 1
        exact Finset.sum_congr rfl fun q hq => key r hr q hq
theorem MM_eq_marked {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hKs : FnSymm K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, u i ≤ R₀)
    (hθR : θ ≤ R) (hdR : (d : ℝ) * R₀ ≤ R) {T : ℝ} (hT : 1 < T) :
    MM T (markedMolCoef P κ θ T) (kernCoef d K T) =
      (d.factorial : ℝ)⁻¹ * ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ *
        ((Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
          (∏ i, (lam (w i) + dl d i (w i))) * GrG P κ θ K r (fun i => un T (w i))) := by
  classical
  set N := ⌊T ^ R⌋₊
  set x := markedMolCoef P κ θ T
  set a := kernCoef d K T
  have hxs : ∀ k, x k ≠ 0 → k ∈ Finset.Icc 1 N := fun k hk => by
    obtain ⟨h1, h2, -⟩ := markedMolCoef_supp hT hθR hk
    exact Finset.mem_Icc.mpr ⟨h1, h2⟩
  have has : ∀ n, a n ≠ 0 → (1 ≤ n ∧ n ≤ N) ∧ Squarefree n ∧ n.primeFactors.card = d :=
    fun n hn => kernCoef_supp hR₀ hdR hT hn
  have h1 : MM T x a = ∑ n ∈ Finset.Icc 1 N, a n / n *
      ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) := by
    have hin : ∀ k, ∑' n : ℕ, x k * a n / n * ckn T k n =
        ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      intro k
      refine tsum_eq_sum fun n hn => ?_
      have : a n = 0 := by
        by_contra h
        exact hn (Finset.mem_Icc.mpr (has n h).1)
      simp [this]
    have hout : ∑' k : ℕ, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n =
        ∑ k ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, x k * a n / n * ckn T k n := by
      refine tsum_eq_sum fun k hk => ?_
      have : x k = 0 := by
        by_contra h
        exact hk (hxs k h)
      simp [this]
    rw [MM]
    simp_rw [hin]
    rw [hout]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => by ring
  set Φ : ℕ → ℝ := fun n => a n / n * ∑ k ∈ Finset.Icc 1 N, (Real.log T)⁻¹ ^ 2 * (x k * ckn T k n) with hΦ
  have hΦa : ∀ n, Φ n ≠ 0 → a n ≠ 0 := fun n hn h => hn (by simp [hΦ, h])
  have h2 : ∑ n ∈ Finset.Icc 1 N, Φ n =
      ∑ n ∈ (Finset.Icc 1 N).filter (fun n => Squarefree n ∧ n.primeFactors.card = d), Φ n :=
    (Finset.sum_filter_of_ne fun n _ hn => (has n (hΦa n hn)).2).symm
  have h3 := sum_dpt_prod d N (T ^ R) le_rfl Φ (fun p _ hne => (has _ (hΦa _ hne)).1.2)
  have hfac : (d.factorial : ℝ) ≠ 0 := by positivity
  have h4 : MM T x a = (d.factorial : ℝ)⁻¹ * ∑ p ∈ distinctPrimeTuples d (T ^ R), Φ (∏ i, p i) := by
    rw [h1, h3, ← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
    exact h2
  rw [h4]
  congr 1
  rw [Finset.sum_congr rfl fun p hp => inner_eq_marked hP hθ hKs hθR hT hp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_dpt_append d r (T ^ R)]
  simp only [Finset.mul_sum]
theorem HrG_continuous (P κ : Polynomial ℝ) (θ : ℝ) (r : ℕ) {d : ℕ} :
    Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => HrG P κ θ r y.1 y.2) := by
  unfold HrG
  have hκc : Continuous (fun t : ℝ => κ.eval t) := κ.continuous
  have hPc0 : Continuous (Pc P θ) := Pc_continuous P θ
  refine continuous_finsetSum _ fun S _ => ?_
  have hκ1 : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ i ∈ S, κ.eval (y.1 i)) :=
    continuous_finsetSum _ fun i _ => hκc.comp ((continuous_apply i).comp continuous_fst)
  have hκ2 : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ j : Fin r, κ.eval (y.2 j)) :=
    continuous_finsetSum _ fun j _ => hκc.comp ((continuous_apply j).comp continuous_snd)
  have hsumu : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ i ∈ S, y.1 i) :=
    continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_fst
  have hsumv : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => ∑ j : Fin r, y.2 j) :=
    continuous_finsetSum _ fun j _ => (continuous_apply j).comp continuous_snd
  have hPc : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) =>
      Pc P θ (∑ i ∈ S, y.1 i + ∑ j : Fin r, y.2 j)) :=
    hPc0.comp (hsumu.add hsumv)
  have hpsi : Continuous (fun y : (Fin d → ℝ) × (Fin r → ℝ) => psi r S y.1 (∑ j : Fin r, y.2 j)) := by
    rcases r with _ | _ | r <;> simp only [psi] <;> fun_prop
  exact continuous_const.mul ((((hκ1.add hκ2).neg).mul hPc).mul hpsi)
theorem HrG_eq_zero {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (r : ℕ) {d : ℕ}
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) {v : Fin r → ℝ} (hs : θ ≤ ∑ j, v j) : HrG P κ θ r u v = 0 := by
  unfold HrG
  refine Finset.sum_eq_zero fun S _ => ?_
  have h0 : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  rw [Pc_eq_zero hP hθ (by linarith), mul_zero, zero_mul, mul_zero]
theorem GrG_supp {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} {R₀ : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀) (r : ℕ)
    (x : Fin (d + r) → ℝ) (hx : GrG P κ θ K r x ≠ 0) : ∀ i, 0 ≤ x i ∧ x i ≤ max R₀ θ := by
  unfold GrG at hx
  have hK : K (fun i => x (Fin.castAdd r i)) ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hI : ∏ j : Fin r, ind (x (Fin.natAdd d j)) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hx)
  have hH : HrG P κ θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j)) ≠ 0 :=
    right_ne_zero_of_mul hx
  have hu := hR₀ _ hK
  have hv : ∀ j, 0 ≤ x (Fin.natAdd d j) := by
    intro j
    by_contra h
    exact hI (Finset.prod_eq_zero (Finset.mem_univ j) (ind_of_neg (not_le.mp h)))
  have hs : ∑ j : Fin r, x (Fin.natAdd d j) < θ := by
    by_contra h
    exact hH (HrG_eq_zero hP hθ r (fun i => (hu i).1) (not_lt.mp h))
  intro i
  induction i using Fin.addCases with
  | left i => exact ⟨(hu i).1, (hu i).2.trans (le_max_left _ _)⟩
  | right j =>
    refine ⟨hv j, ?_⟩
    have := Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ j)
    exact (this.trans hs.le).trans (le_max_right _ _)
theorem GrG_regular {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) : FnRegular (GrG P κ θ K r) := by
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨R₀, hR₀⟩ := hK.supp
  have hproj1 : Continuous (fun x : Fin (d + r) → ℝ => fun i => x (Fin.castAdd r i)) :=
    continuous_pi fun i => continuous_apply _
  have hproj2 : Continuous (fun x : Fin (d + r) → ℝ => fun j => x (Fin.natAdd d j)) :=
    continuous_pi fun j => continuous_apply _
  have hAm : Measurable (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) :=
    (hK.meas.comp hproj1.measurable).mul
      (Finset.measurable_prod _ fun j _ => ind_measurable.comp (measurable_pi_apply _))
  have hA : ∀ x : Fin (d + r) → ℝ,
      |K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))| ≤ CK := by
    intro x
    rw [abs_mul, Finset.abs_prod]
    have h1 : ∏ j : Fin r, |ind (x (Fin.natAdd d j))| ≤ 1 :=
      Finset.prod_le_one₀ (fun j _ => abs_nonneg _) fun j _ => by
        rw [abs_of_nonneg (ind_nonneg _)]; exact ind_le_one _
    calc |K (fun i => x (Fin.castAdd r i))| * ∏ j : Fin r, |ind (x (Fin.natAdd d j))|
        ≤ CK * 1 := mul_le_mul (hCK _) h1 (Finset.prod_nonneg fun j _ => abs_nonneg _)
          ((abs_nonneg _).trans (hCK 0))
      _ = CK := mul_one _
  have hAc : ∀ᵐ x ∂(volume : Measure (Fin (d + r) → ℝ)), ContinuousAt (fun x : Fin (d + r) → ℝ =>
      K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) x := by
    filter_upwards [ae_castAdd_of_ae (r := r) hK.ae_cont,
      ae_all_iff.mpr (fun j : Fin r => ae_coord_ne_zero (Fin.natAdd d j))] with x hx1 hx2
    refine (hx1.comp hproj1.continuousAt).mul ?_
    exact tendsto_finsetProd (f := fun j (y : Fin (d + r) → ℝ) => ind (y (Fin.natAdd d j)))
      (a := fun j => ind (x (Fin.natAdd d j))) Finset.univ fun j _ =>
      ContinuousAt.comp (f := fun y : Fin (d + r) → ℝ => y (Fin.natAdd d j)) (g := ind)
        (ind_continuousAt (hx2 j)) (continuous_apply _).continuousAt
  have hB : Continuous (fun x : Fin (d + r) → ℝ =>
      HrG P κ θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j))) :=
    (HrG_continuous P κ θ r).comp (hproj1.prodMk hproj2)
  have hGr : GrG P κ θ K r = fun x => (K (fun i => x (Fin.castAdd r i)) * ∏ j : Fin r, ind (x (Fin.natAdd d j))) *
      HrG P κ θ r (fun i => x (Fin.castAdd r i)) (fun j => x (Fin.natAdd d j)) := rfl
  have hs := GrG_supp (κ := κ) hP hθ hR₀ r
  rw [hGr] at hs ⊢
  exact fnRegular_of_mul hAm hA hAc hB hs
theorem part_tendsto_marked {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) {R₀ R : ℝ} (hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀)
    (hθR : θ ≤ R) (hR₀R : R₀ ≤ R) (r : ℕ) :
    Tendsto (fun T => (Real.log T)⁻¹ ^ (d + r) * ∑ w ∈ distinctPrimeTuples (d + r) (T ^ R),
        (∏ i, (lam (w i) + dl d i (w i))) * GrG P κ θ K r (fun i => un T (w i))) atTop
      (nhds (∫ x in Set.Ici (0 : Fin (d + r) → ℝ), GrG P κ θ K r x)) := by
  have hG := GrG_regular (κ := κ) hP hθ hK r
  have hM := mertens_all (d + r) (GrG P κ θ K r) hG R
    (fun x hx i => (GrG_supp hP hθ hR₀ r x hx i).2.trans (max_le hR₀R hθR))
  obtain ⟨C, hC⟩ := hG.bdd
  have hE := err_tendsto (d + r) (fun i q => dl d i q) (fun i N => sum_dl_le d i N) (GrG P κ θ K r) hC
    (R := R) (by linarith)
  have := hM.add hE
  rw [add_zero] at this
  refine this.congr fun T => ?_
  simp only [msum]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [lam]
  ring
theorem f1G_eq_interval {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 ≤ x) :
    f1G P κ θ x = ∫ v in (0 : ℝ)..θ, κ.eval v * Pc P θ (x + v) := by
  unfold f1G
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 θ) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self ?_]
  · rw [← intervalIntegral.integral_of_le hθ.le]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hθ.le] at hv
    rw [Pc_eq hP hθ (by linarith [hv.1])]
  · rintro v ⟨hv1, hv2⟩
    simp only [Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hv1 hv2
    have hgt : θ < v := hv2 hv1
    have hneg : ¬ (0 ≤ x + v ∧ x + v ≤ θ) := fun h => by linarith [h.2]
    simp only [Ptilde, hneg, ↓reduceIte, mul_zero]
theorem f2G_eq_interval {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 ≤ x) :
    f2G P κ θ x = ∫ v in (0 : ℝ)..θ, v * κ.eval v * Pc P θ (x + v) := by
  unfold f2G
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc 0 θ) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self ?_]
  · rw [← intervalIntegral.integral_of_le hθ.le]
    refine intervalIntegral.integral_congr fun v hv => ?_
    rw [Set.uIcc_of_le hθ.le] at hv
    rw [Pc_eq hP hθ (by linarith [hv.1])]
  · rintro v ⟨hv1, hv2⟩
    simp only [Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at hv1 hv2
    have hgt : θ < v := hv2 hv1
    have hneg : ¬ (0 ≤ x + v ∧ x + v ≤ θ) := fun h => by linarith [h.2]
    simp only [Ptilde, hneg, ↓reduceIte, mul_zero]
theorem f1G_eq_zero_of_ge {P κ : Polynomial ℝ} {θ x : ℝ} (hx : θ ≤ x) : f1G P κ θ x = 0 := by
  unfold f1G
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have hv0 : 0 < v := Set.mem_Ioi.mp hv
  have hneg : ¬ (0 ≤ x + v ∧ x + v ≤ θ) := fun h => by linarith [h.2]
  simp only [Ptilde, hneg, ↓reduceIte, mul_zero]
theorem If1G_eq_interval {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {x : ℝ} (hx : 0 ≤ x) :
    If1G P κ θ x = ∫ t in (0 : ℝ)..θ, ∫ v in (0 : ℝ)..θ, κ.eval v * Pc P θ (x + t + v) := by
  unfold If1G
  rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Set.Ioc x (x + θ)) measurableSet_Ioi
    Set.Ioc_subset_Ioi_self ?_]
  · have hshift := intervalIntegral.integral_comp_add_left (fun t => f1G P κ θ t) x (a := 0) (b := θ)
    rw [add_zero] at hshift
    rw [← intervalIntegral.integral_of_le (by linarith), ← hshift]
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hθ.le] at ht
    exact f1G_eq_interval hP hθ (by linarith [ht.1])
  · rintro t ⟨ht1, ht2⟩
    simp only [Set.mem_Ioi, Set.mem_Ioc, not_and, not_le] at ht1 ht2
    have hgt : x + θ < t := ht2 ht1
    exact f1G_eq_zero_of_ge (by linarith)
theorem integrable_ind2_kappa {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ s : ℝ} (hθ : 0 < θ) (hs : 0 ≤ s) :
    Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * (κ.eval z.2 * Pc P θ (s + (z.1 + z.2)))) := by
  obtain ⟨M, -, hM⟩ := Pc_bdd P hθ
  obtain ⟨MK, hMK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := θ)).exists_bound_of_continuousOn
    κ.continuous.continuousOn
  set B : Set (ℝ × ℝ) := Set.Icc (0, 0) (θ, θ) with hB
  set C : ℝ := max MK 0 * M
  have hgi : Integrable (B.indicator fun _ => C) :=
    (integrableOn_const (μ := volume) (s := B) (C := C) measure_Icc_lt_top.ne).integrable_indicator
      measurableSet_Icc
  have hmeas : Measurable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * (κ.eval z.2 * Pc P θ (s + (z.1 + z.2)))) :=
    ((ind_measurable.comp measurable_fst).mul (ind_measurable.comp measurable_snd)).mul
      ((κ.continuous.measurable.comp measurable_snd).mul
        ((Pc_continuous P θ).measurable.comp (measurable_const.add (measurable_fst.add measurable_snd))))
  refine Integrable.mono' hgi hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs]
  have hmem : z ∈ B ↔ (0 ≤ z.1 ∧ 0 ≤ z.2) ∧ (z.1 ≤ θ ∧ z.2 ≤ θ) := by
    simp only [hB, Set.mem_Icc, Prod.le_def]
  by_cases hz : z ∈ B
  · rw [Set.indicator_of_mem hz, abs_mul, abs_mul, abs_mul, abs_of_nonneg (ind_nonneg _),
      abs_of_nonneg (ind_nonneg _)]
    have hz' := hmem.mp hz
    have hK : |κ.eval z.2| ≤ max MK 0 :=
      (Real.norm_eq_abs _ ▸ hMK z.2 ⟨hz'.1.2, hz'.2.2⟩).trans (le_max_left _ _)
    have h12 : ind z.1 * ind z.2 ≤ 1 := by
      calc ind z.1 * ind z.2 ≤ 1 * 1 := mul_le_mul (ind_le_one _) (ind_le_one _) (ind_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ind z.1 * ind z.2 * (|κ.eval z.2| * |Pc P θ (s + (z.1 + z.2))|)
        ≤ 1 * (max MK 0 * M) :=
          mul_le_mul h12 (mul_le_mul hK (hM _) (abs_nonneg _) (le_max_right _ _))
            (by positivity) zero_le_one
      _ = C := one_mul _
  · rw [Set.indicator_of_notMem hz]
    have h0 : ind z.1 * ind z.2 * (κ.eval z.2 * Pc P θ (s + (z.1 + z.2))) = 0 := by
      by_cases h1 : 0 ≤ z.1
      · by_cases h2 : 0 ≤ z.2
        · have h3 : θ ≤ z.1 + z.2 := by
            by_contra h
            replace h := not_le.mp h
            exact hz (hmem.mpr ⟨⟨h1, h2⟩, by linarith, by linarith⟩)
          rw [Pc_eq_zero hP hθ (by linarith), mul_zero, mul_zero]
        · rw [ind_of_neg (not_le.mp h2), mul_zero, zero_mul]
      · rw [ind_of_neg (not_le.mp h1), zero_mul, zero_mul]
    rw [h0, abs_zero]
theorem integral_term2_kappa {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s) :
    ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * ((κ.eval z.1 + κ.eval z.2) * Pc P θ (s + (z.1 + z.2))) =
      2 * If1G P κ θ s := by
  have hint2 := integrable_ind2_kappa (κ := κ) hP hθ hs
  have hint1 : Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * (κ.eval z.1 * Pc P θ (s + (z.1 + z.2)))) := by
    have hswap : MeasurePreserving MeasurableEquiv.prodComm
        ((volume : Measure ℝ).prod (volume : Measure ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
      Measure.measurePreserving_swap
    have h := (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr hint2
    refine h.congr (Eventually.of_forall fun z => ?_)
    change ind z.2 * ind z.1 * (κ.eval z.1 * Pc P θ (s + (z.2 + z.1))) = _
    rw [add_comm z.2 z.1]; ring
  have hsplit : (fun z : ℝ × ℝ => ind z.1 * ind z.2 * ((κ.eval z.1 + κ.eval z.2) * Pc P θ (s + (z.1 + z.2)))) =
      fun z => ind z.1 * ind z.2 * (κ.eval z.1 * Pc P θ (s + (z.1 + z.2))) +
        ind z.1 * ind z.2 * (κ.eval z.2 * Pc P θ (s + (z.1 + z.2))) := by
    funext z; ring
  rw [hsplit, integral_add hint1 hint2]
  have hsymm : ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (κ.eval z.1 * Pc P θ (s + (z.1 + z.2))) =
      ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (κ.eval z.2 * Pc P θ (s + (z.1 + z.2))) := by
    have hswap : MeasurePreserving MeasurableEquiv.prodComm
        (volume : Measure (ℝ × ℝ)) (volume : Measure (ℝ × ℝ)) :=
      Measure.measurePreserving_swap
    rw [← hswap.integral_comp' (g := fun z : ℝ × ℝ => ind z.1 * ind z.2 * (κ.eval z.2 * Pc P θ (s + (z.1 + z.2))))]
    congr 1; funext z
    change ind z.1 * ind z.2 * (κ.eval z.1 * Pc P θ (s + (z.1 + z.2))) =
      ind z.2 * ind z.1 * (κ.eval z.1 * Pc P θ (s + (z.2 + z.1)))
    rw [add_comm z.2 z.1]; ring
  rw [hsymm, ← two_mul]
  congr 1
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl, integral_prod _ hint2]
  have hinner : ∀ a : ℝ, ∫ b, ind a * ind b * (κ.eval b * Pc P θ (s + (a + b))) =
      ind a * ∫ b in (0 : ℝ)..θ, κ.eval b * Pc P θ (s + a + b) := by
    intro a
    have e1 : (fun b => ind a * ind b * (κ.eval b * Pc P θ (s + (a + b)))) =
        fun b => ind a * (ind b * (κ.eval b * Pc P θ (s + a + b))) := by
      funext b; rw [add_assoc]; ring
    rw [e1, integral_const_mul]
    by_cases ha : 0 ≤ a
    · rw [integral_ind_mul hθ.le (fun b hb => by rw [Pc_eq_zero hP hθ (by linarith), mul_zero])]
    · rw [ind_of_neg (not_le.mp ha), zero_mul, zero_mul]
  simp_rw [hinner]
  rw [integral_ind_mul hθ.le (fun a ha => by
    rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) (fun b hb => ?_), intervalIntegral.integral_zero]
    rw [Set.uIcc_of_le hθ.le] at hb
    rw [Pc_eq_zero hP hθ (by linarith [hb.1]), mul_zero]),
    If1G_eq_interval hP hθ hs]
theorem integral_term1_kappa {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {s : ℝ} (hs : 0 ≤ s)
    (ub : ℝ) :
    ∫ t, ind t * (κ.eval t * Pc P θ (s + t) * (1 - ub - t / 2)) =
      (1 - ub) * f1G P κ θ s - 1 / 2 * f2G P κ θ s := by
  rw [integral_ind_mul hθ.le (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith), mul_zero, zero_mul])]
  have hc : Continuous (fun t => κ.eval t * Pc P θ (s + t)) := κ.continuous.mul (Pc_shift_continuous P θ s)
  have e : (fun t => κ.eval t * Pc P θ (s + t) * (1 - ub - t / 2)) =
      fun t => (1 - ub) * (κ.eval t * Pc P θ (s + t)) - 1 / 2 * (t * κ.eval t * Pc P θ (s + t)) := by
    funext t; ring
  rw [e, intervalIntegral.integral_sub, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    ← f1G_eq_interval hP hθ hs, ← f2G_eq_interval hP hθ hs]
  · exact (continuous_const.mul hc).intervalIntegrable 0 θ
  · exact (continuous_const.mul ((continuous_id.mul κ.continuous).mul (Pc_shift_continuous P θ s))).intervalIntegrable 0 θ
theorem JrG_zero (P κ : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    JrG P κ θ 0 u = HrG P κ θ 0 u 0 := by
  rw [JrG, integral_fin0]
  simp
theorem JrG_one (P κ : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    JrG P κ θ 1 u = ∫ t, ind t * HrG P κ θ 1 u (fun _ => t) := by
  rw [JrG, integral_fin1]
  simp
theorem JrG_two (P κ : Polynomial ℝ) (θ : ℝ) {d : ℕ} (u : Fin d → ℝ) :
    JrG P κ θ 2 u = ∫ z : ℝ × ℝ, ind z.1 * ind z.2 * HrG P κ θ 2 u (Fin.cons z.1 (Fin.cons z.2 finZeroElim)) := by
  rw [JrG, integral_fin2]
  simp [Fin.prod_univ_two]
theorem JrG_one_eq {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    JrG P κ θ 1 u = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      (-(∑ i ∈ S, κ.eval (u i)) *
          (∫ t, ind t * (Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2))) -
        (∫ t, ind t * (κ.eval t * Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2)))) := by
  rw [JrG_one]
  unfold HrG
  simp only [psi, Fin.sum_univ_one, Finset.mul_sum]
  have hintA : ∀ S : Finset (Fin d), Integrable (fun t => ind t *
      (Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2))) := fun S => by
    have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    exact integrable_ind_mul ((Pc_shift_continuous P θ _).mul (by fun_prop)) (θ := θ)
      fun t ht => by rw [Pc_eq_zero hP hθ (by linarith), zero_mul]
  have hintB : ∀ S : Finset (Fin d), Integrable (fun t => ind t *
      (κ.eval t * Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2))) := fun S => by
    have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    exact integrable_ind_mul ((κ.continuous.mul (Pc_shift_continuous P θ _)).mul (by fun_prop)) (θ := θ)
      fun t ht => by rw [Pc_eq_zero hP hθ (by linarith), mul_zero, zero_mul]
  have heq : ∀ S : Finset (Fin d),
      (fun t => ind t * ((-1 : ℝ) ^ S.card *
        (-(∑ i ∈ S, κ.eval (u i) + κ.eval t) * Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2)))) =
      fun t => (-1 : ℝ) ^ S.card *
        (-(∑ i ∈ S, κ.eval (u i)) * (ind t * (Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2))) -
          ind t * (κ.eval t * Pc P θ (∑ i ∈ S, u i + t) * (1 - ∑ i ∈ Sᶜ, u i - t / 2))) := fun S => by
    funext t; ring
  rw [integral_finsetSum _ fun S _ => by
    rw [heq S]
    exact (((hintA S).const_mul _).sub (hintB S)).const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [heq S, integral_const_mul, integral_sub ((hintA S).const_mul _) (hintB S), integral_const_mul]
theorem JrG_two_eq {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ} {u : Fin d → ℝ}
    (hu : ∀ i, 0 ≤ u i) :
    JrG P κ θ 2 u = ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      (-(∑ i ∈ S, κ.eval (u i)) *
          (∫ z : ℝ × ℝ, ind z.1 * ind z.2 * (Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)) * 1)) -
        (∫ z : ℝ × ℝ, ind z.1 * ind z.2 * ((κ.eval z.1 + κ.eval z.2) * Pc P θ (∑ i ∈ S, u i + (z.1 + z.2))))) := by
  rw [JrG_two]
  unfold HrG
  simp only [psi, Fin.sum_univ_two, Fin.cons_zero, Fin.cons_one, Finset.mul_sum]
  obtain ⟨M, -, hM⟩ := Pc_bdd P hθ
  have hintA : ∀ S : Finset (Fin d), Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 *
      (Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)) * 1)) := fun S => by
    have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    have hc : Continuous (fun t => Pc P θ (∑ i ∈ S, u i + t) * 1) :=
      (Pc_shift_continuous P θ _).mul continuous_const
    refine integrable_ind2 hc (θ := θ) (M := M)
      (fun t ht => by rw [Pc_eq_zero hP hθ (by linarith), zero_mul]) (fun t => by rw [mul_one]; exact hM _)
  have hintB : ∀ S : Finset (Fin d), Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 *
      ((κ.eval z.1 + κ.eval z.2) * Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)))) := fun S => by
    have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
    have h2 := integrable_ind2_kappa (κ := κ) hP hθ hs
    have h1 : Integrable (fun z : ℝ × ℝ => ind z.1 * ind z.2 * (κ.eval z.1 * Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)))) := by
      have hswap : MeasurePreserving MeasurableEquiv.prodComm
          ((volume : Measure ℝ).prod (volume : Measure ℝ)) ((volume : Measure ℝ).prod (volume : Measure ℝ)) :=
        Measure.measurePreserving_swap
      have h := (hswap.integrable_comp_emb MeasurableEquiv.prodComm.measurableEmbedding).mpr h2
      refine h.congr (Eventually.of_forall fun z => ?_)
      change ind z.2 * ind z.1 * (κ.eval z.1 * Pc P θ (∑ i ∈ S, u i + (z.2 + z.1))) = _
      rw [add_comm z.2 z.1]; ring
    exact (h1.add h2).congr (Eventually.of_forall fun z => by
      show ind z.1 * ind z.2 * (κ.eval z.1 * Pc P θ (∑ i ∈ S, u i + (z.1 + z.2))) +
          ind z.1 * ind z.2 * (κ.eval z.2 * Pc P θ (∑ i ∈ S, u i + (z.1 + z.2))) = _
      ring)
  have heq : ∀ S : Finset (Fin d),
      (fun z : ℝ × ℝ => ind z.1 * ind z.2 * ((-1 : ℝ) ^ S.card *
        (-(∑ i ∈ S, κ.eval (u i) + (κ.eval z.1 + κ.eval z.2)) * Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)) * 1))) =
      fun z => (-1 : ℝ) ^ S.card *
        (-(∑ i ∈ S, κ.eval (u i)) * (ind z.1 * ind z.2 * (Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)) * 1)) -
          ind z.1 * ind z.2 * ((κ.eval z.1 + κ.eval z.2) * Pc P θ (∑ i ∈ S, u i + (z.1 + z.2)))) := fun S => by
    funext z; ring
  rw [integral_finsetSum _ fun S _ => by
    rw [heq S]
    exact (((hintA S).const_mul _).sub (hintB S)).const_mul _]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [heq S, integral_const_mul, integral_sub ((hintA S).const_mul _) (hintB S), integral_const_mul]
theorem J_identity_marked {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {u : Fin d → ℝ} (hu : ∀ i, 0 ≤ u i) :
    JrG P κ θ 0 u + JrG P κ θ 1 u + 1 / 2 * JrG P κ θ 2 u = DdG P κ θ d u := by
  rw [JrG_zero, JrG_one_eq hP hθ hu, JrG_two_eq hP hθ hu, DdG, HrG, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu i
  simp only [psi, Fin.sum_univ_zero, add_zero, XS]
  rw [integral_term1 hP hθ hs, integral_term1_kappa hP hθ hs, integral_term2 hP hθ hs,
    integral_term2_kappa hP hθ hs, integral_Pc_shift hP hθ hs, ← Pc_eq hP hθ hs]
  ring
theorem GrG_append_eq (P κ : Polynomial ℝ) (θ : ℝ) {d : ℕ} (K : (Fin d → ℝ) → ℝ) (r : ℕ)
    (u : Fin d → ℝ) (v : Fin r → ℝ) :
    GrG P κ θ K r (Fin.append u v) = K u * ((∏ j, ind (v j)) * HrG P κ θ r u v) := by
  simp only [GrG, Fin.append_left, Fin.append_right]
  ring
theorem integral_GrG {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) (r : ℕ) :
    Integrable (fun u : Fin d → ℝ => K u * JrG P κ θ r u) ∧
      ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), GrG P κ θ K r x = ∫ u : Fin d → ℝ, K u * JrG P κ θ r u := by
  have hG := GrG_regular (κ := κ) hP hθ hK r
  obtain ⟨h1, h2⟩ := integral_append (integrable_of_fnRegular hG)
  have he : (fun u : Fin d → ℝ => ∫ v : Fin r → ℝ, GrG P κ θ K r (Fin.append u v)) =
      fun u => K u * JrG P κ θ r u := by
    funext u
    simp only [GrG_append_eq]
    rw [integral_const_mul]
    rfl
  rw [he] at h1 h2
  exact ⟨h1, (setIntegral_Ici_of_fnRegular hG).trans h2⟩
theorem integral_identity_marked {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {K : (Fin d → ℝ) → ℝ} (hK : FnRegular K) :
    ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), GrG P κ θ K r x =
      ∫ u in Set.Ici (0 : Fin d → ℝ), K u * DdG P κ θ d u := by
  have hI := fun r => integral_GrG (κ := κ) hP hθ hK r
  obtain ⟨R₀, hR₀⟩ := hK.supp
  calc ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * ∫ x in Set.Ici (0 : Fin (d + r) → ℝ), GrG P κ θ K r x
      = ∑ r ∈ Finset.range 3, ∫ u : Fin d → ℝ, (r.factorial : ℝ)⁻¹ * (K u * JrG P κ θ r u) :=
        Finset.sum_congr rfl fun r _ => by rw [(hI r).2, integral_const_mul]
    _ = ∫ u : Fin d → ℝ, ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * (K u * JrG P κ θ r u) :=
        (integral_finsetSum _ fun r _ => (hI r).1.const_mul _).symm
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), ∑ r ∈ Finset.range 3, (r.factorial : ℝ)⁻¹ * (K u * JrG P κ θ r u) := by
        refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun u hu => ?_).symm
        have hK0 : K u = 0 := by
          by_contra h
          exact hu (Set.mem_Ici.mpr fun i => (hR₀ u h i).1)
        simp [hK0]
    _ = ∫ u in Set.Ici (0 : Fin d → ℝ), K u * DdG P κ θ d u := by
        refine setIntegral_congr_fun measurableSet_Ici fun u hu => ?_
        have hu' : ∀ i, 0 ≤ u i := fun i => Set.mem_Ici.mp hu i
        rw [← J_identity_marked hP hθ hu']
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial]
        norm_num
        ring
theorem DdG_continuousOn {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ) :
    ContinuousOn (DdG P κ θ d) (Set.Ici 0) := by
  have hc_f1 : Continuous (fun x : ℝ => ∫ v in (0 : ℝ)..θ, κ.eval v * Pc P θ (x + v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      ((κ.continuous.comp continuous_snd).mul
        ((Pc_continuous P θ).comp (continuous_fst.add continuous_snd))) 0 θ
  have hc_f2 : Continuous (fun x : ℝ => ∫ v in (0 : ℝ)..θ, v * κ.eval v * Pc P θ (x + v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (((continuous_snd.mul (κ.continuous.comp continuous_snd)).mul
        ((Pc_continuous P θ).comp (continuous_fst.add continuous_snd)))) 0 θ
  have hc_If1 : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..θ, ∫ v in (0 : ℝ)..θ, κ.eval v * Pc P θ (x + t + v)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => ∫ v in (0 : ℝ)..θ, κ.eval v * Pc P θ (x + t + v))
      (hc_f1.comp (continuous_fst.add continuous_snd)) 0 θ
  have hc_If : Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..θ, Pc P θ (x + t)) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t => Pc P θ (x + t))
      ((Pc_continuous P θ).comp (continuous_fst.add continuous_snd)) 0 θ
  let DdGC : (Fin d → ℝ) → ℝ := fun u =>
    ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
      (-(∑ i ∈ S, κ.eval (u i)) *
          (Pc P θ (∑ i ∈ S, u i) *
              (1 / 2 - ∑ i ∈ Sᶜ, u i + (∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2) +
            (1 - ∑ i ∈ Sᶜ, u i) * ∫ t in (0 : ℝ)..θ, Pc P θ (∑ i ∈ S, u i + t)) +
        (∑ i ∈ Sᶜ, u i - 1) * (∫ v in (0 : ℝ)..θ, κ.eval v * Pc P θ (∑ i ∈ S, u i + v)) +
        (1 / 2) * (∫ v in (0 : ℝ)..θ, v * κ.eval v * Pc P θ (∑ i ∈ S, u i + v)) -
        ∫ t in (0 : ℝ)..θ, ∫ v in (0 : ℝ)..θ, κ.eval v * Pc P θ (∑ i ∈ S, u i + t + v))
  have hcC : Continuous DdGC := by
    refine continuous_finsetSum _ fun S _ => ?_
    have hs : Continuous fun u : Fin d → ℝ => ∑ i ∈ S, u i := continuous_finsetSum _ fun i _ => continuous_apply i
    have hc : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i := continuous_finsetSum _ fun i _ => continuous_apply i
    have hc2 : Continuous fun u : Fin d → ℝ => ∑ i ∈ Sᶜ, u i ^ 2 :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
    have hκS : Continuous fun u : Fin d → ℝ => ∑ i ∈ S, κ.eval (u i) :=
      continuous_finsetSum _ fun i _ => κ.continuous.comp (continuous_apply i)
    exact continuous_const.mul
      ((((hκS.neg.mul ((((Pc_continuous P θ).comp hs).mul
        (((continuous_const.sub hc).add ((hc.pow 2).div_const 2)).sub hc2)).add
        ((continuous_const.sub hc).mul (hc_If.comp hs)))).add
        ((hc.sub continuous_const).mul (hc_f1.comp hs))).add
        (continuous_const.mul (hc_f2.comp hs))).sub (hc_If1.comp hs))
  refine hcC.continuousOn.congr fun u hu => ?_
  have hu' : ∀ i, 0 ≤ u i := fun i => Set.mem_Ici.mp hu i
  unfold DdG
  refine Finset.sum_congr rfl fun S _ => ?_
  have hs : 0 ≤ ∑ i ∈ S, u i := Finset.sum_nonneg fun i _ => hu' i
  simp only [XS, Pc_eq hP hθ hs, integral_Pc_shift hP hθ hs, f1G_eq_interval hP hθ hs,
    f2G_eq_interval hP hθ hs, If1G_eq_interval hP hθ hs]
theorem marked_mm_mertens (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (d : ℕ)
    (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K) :
    Tendsto (fun T => MM T (markedMolCoef P κ θ T) (kernCoef d K T)) atTop
      (nhds ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * DdG P κ θ d u)) := by
  obtain ⟨R₀', hR₀'⟩ := hK.supp
  set R₀ : ℝ := max R₀' 0 with hR₀def
  have hR₀ : ∀ u, K u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ R₀ := fun u hu i =>
    ⟨(hR₀' u hu i).1, (hR₀' u hu i).2.trans (le_max_left _ _)⟩
  have hR₀0 : 0 ≤ R₀ := le_max_right _ _
  set R : ℝ := ((d : ℝ) + 1) * max R₀ θ with hRdef
  have hm0 : 0 ≤ max R₀ θ := hR₀0.trans (le_max_left _ _)
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have hle : max R₀ θ ≤ R := by rw [hRdef]; nlinarith
  have hθR : θ ≤ R := (le_max_right _ _).trans hle
  have hR₀R : R₀ ≤ R := (le_max_left _ _).trans hle
  have hdR : (d : ℝ) * R₀ ≤ R := by
    rw [hRdef]
    have : (d : ℝ) * R₀ ≤ (d : ℝ) * max R₀ θ := mul_le_mul_of_nonneg_left (le_max_left _ _) hd0
    nlinarith
  have hlim := ((tendsto_finsetSum (Finset.range 3) fun r _ =>
    (part_tendsto_marked (κ := κ) hP hθ hK hR₀ hθR hR₀R r).const_mul ((r.factorial : ℝ)⁻¹)).const_mul
      ((d.factorial : ℝ)⁻¹))
  rw [← integral_identity_marked (κ := κ) hP hθ hK]
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with T hT
  exact (MM_eq_marked hP hθ hKs (fun u hu i => (hR₀ u hu i).2) hθR hdR hT).symm
end Distinct67.MarkedMixed
end
end Src_MarkedMM
section Src_MarkedXu

open MeasureTheory Filter
open scoped BigOperators Real
noncomputable section
namespace Distinct67.MarkedMixed
open Distinct67 Distinct67.WPD Distinct67.WPD.XuAux
theorem marked_momentLimit_of_condN (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) (hκ : κ.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1)
    (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (ha : ∀ᶠ T : ℝ in atTop, CondN h R M T (a T))
    {c : ℝ} (hc : Tendsto (fun T => MM T (markedMolCoef P κ θ T) (a T)) atTop (nhds c)) :
    MomentLimit w.toHeightWeight (fun T z => (markedDetector P κ θ T z * star (Xpoly (a T) z)).re) c := by
  intro ε hε
  have hk0 : 0 < |w.kap1| + 1 := by positivity
  have hball : ∀ᶠ T in atTop, |MM T (markedMolCoef P κ θ T) (a T) - c| < ε / 2 / (|w.kap1| + 1) := by
    have := (Metric.tendsto_nhds.mp hc) (ε / 2 / (|w.kap1| + 1)) (by positivity)
    simpa [Real.dist_eq] using this
  filter_upwards [marked_general_c hRH w P κ hP hκ hθ hθ' hh hh' R M a ha (ε / 2) (half_pos hε),
    hball, eventually_ge_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hMM hT
  refine ⟨v.re, ?_, ?_⟩
  · refine (Complex.hasSum_re hv).congr_fun fun z => ?_
    rw [Complex.re_ofReal_mul]
  · have hD := dsc_nonneg_of_one_le hT
    set m := MM T (markedMolCoef P κ θ T) (a T)
    have h1 : |v.re - w.kap1 * m * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have := Complex.abs_re_le_norm (v - ((w.kap1 * m * TMA.Dsc T : ℝ) : ℂ))
      rw [Complex.sub_re, Complex.ofReal_re] at this
      exact this.trans hb
    have h2 : |w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T| ≤ ε / 2 * TMA.Dsc T := by
      have e : w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T = w.kap1 * (m - c) * TMA.Dsc T := by ring
      rw [e, abs_mul, abs_mul, abs_of_nonneg hD]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc |w.kap1| * |m - c| ≤ (|w.kap1| + 1) * (ε / 2 / (|w.kap1| + 1)) :=
            mul_le_mul (by linarith) hMM.le (abs_nonneg _) hk0.le
        _ = ε / 2 := by field_simp
    have e : v.re - w.kap1 * c * TMA.Dsc T =
        (v.re - w.kap1 * m * TMA.Dsc T) + (w.kap1 * m * TMA.Dsc T - w.kap1 * c * TMA.Dsc T) := by ring
    show |v.re - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e]
    refine (abs_add_le _ _).trans ?_
    linarith
theorem integrableOn_mul_DdG {P κ : Polynomial ℝ} (hP : P.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) {d : ℕ}
    {F : (Fin d → ℝ) → ℝ} (hF : FnRegular F) {MD : ℝ}
    (hMD : ∀ u ∈ Set.Icc (0 : Fin d → ℝ) (fun _ => 1), |DdG P κ θ d u| ≤ MD)
    (hF1 : ∀ u, F u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1) :
    IntegrableOn (fun u => F u * DdG P κ θ d u) (Set.Ici 0) := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  refine integrableOn_Ici_of_bdd (C := CF * MD) (R := 1)
    (hF.meas.aestronglyMeasurable.mul ((DdG_continuousOn hP hθ d).aestronglyMeasurable measurableSet_Ici))
    (fun x hx => ?_) (fun x hx => hF1 x (left_ne_zero_of_mul hx))
  rw [abs_mul]
  exact mul_le_mul (hCF x) (hMD x ⟨fun i => (hx i).1, fun i => (hx i).2⟩) (abs_nonneg _) hCF0
theorem momentLimit_re_mul_star_iff_normSq {w : TMA.HeightWeight} {f : ℝ → ℂ → ℂ} {D : ℝ} :
    MomentLimit w (fun T z => (f T z * star (f T z)).re) D ↔
      MomentLimit w (fun T z => ‖f T z‖ ^ 2) D := by
  have heq : (fun T z => (f T z * star (f T z)).re) = (fun T z => ‖f T z‖ ^ 2) := by
    funext T z; exact re_mul_star_self (f T z)
  rw [heq]
theorem marked_xu_mixed (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) (hκ : κ.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight
      (fun T z => (markedDetector P κ θ T z * star (markedDetector P κ θ T z)).re) D_GG)
    (d : ℕ) (hd : 1 ≤ d) (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K)
    (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) :
    MomentLimit w.toHeightWeight
      (fun T z => (markedDetector P κ θ T z * star (Xpoly (kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * DdG P κ θ d u) := by
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  intro ε hε
  obtain ⟨C, hC⟩ := hK.bdd
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  set ψ' : ℝ := (ψ + 1) / 2 with hψ'def
  have hψψ' : ψ < ψ' := by rw [hψ'def]; linarith
  have hψ'1 : ψ' < 1 := by rw [hψ'def]; linarith
  have hψ'0 : 0 < ψ' := by linarith
  set κ₁ := w.kap1 with hκ₁
  have hκ₁0 : 0 ≤ κ₁ := kap1_nonneg w
  obtain ⟨MD, hMD⟩ : ∃ MD : ℝ, ∀ u ∈ Set.Icc (0 : Fin (e + 1) → ℝ) (fun _ => 1), |DdG P κ θ (e + 1) u| ≤ MD := by
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : Fin (e + 1) → ℝ)) (b := fun _ => 1)).exists_bound_of_continuousOn
      ((DdG_continuousOn (κ := κ) hP hθ (e + 1)).mono Set.Icc_subset_Ici_self)
    exact ⟨M, fun u hu => by simpa [Real.norm_eq_abs] using hM u hu⟩
  have hMD0 : 0 ≤ MD := (abs_nonneg _).trans (hMD 0 ⟨le_rfl, fun _ => zero_le_one⟩)
  set CA : ℝ := |κ₁ * D_GG| + 1 with hCA
  have hCA0 : 0 < CA := by positivity
  set η : ℝ := ε / (4 * CA) with hη
  have hη0 : 0 < η := by positivity
  have hηCA : η * CA = ε / 4 := by rw [hη]; field_simp
  set δ : ℝ := min (ε / 4 / (κ₁ * MD + 1)) (ε * η / 2 / (κ₁ * (2 * C) + 1)) with hδ
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : κ₁ * MD * δ ≤ ε / 4 := le_of_min (mul_nonneg hκ₁0 hMD0) (min_le_left _ _) (by positivity)
  have hδ2 : κ₁ * (2 * C) * δ ≤ ε * η / 2 :=
    le_of_min (mul_nonneg hκ₁0 (by positivity)) (min_le_right _ _) (by positivity)
  obtain ⟨K₁, hK₁, hK₁s, hK₁C, hK₁ψ, ⟨L, hL, hlip⟩, hint⟩ := exists_approx hψψ' K hK hKs hKψ hC hδ0
  set K₂ : (Fin (e + 1) → ℝ) → ℝ := fun u => K u - K₁ u with hK₂def
  have hK₂ : FnRegular K₂ := by
    have e2 : K₂ = fun u => K u + -1 * K₁ u := funext fun u => by simp only [hK₂def]; ring
    rw [e2]
    exact hK.add (hK₁.const_mul (-1))
  have hK₂s : FnSymm K₂ := fun σ u => by
    show K (u ∘ σ) - K₁ (u ∘ σ) = K u - K₁ u
    rw [hKs σ u, hK₁s σ u]
  have hK₂ψ : ∀ u, K₂ u ≠ 0 → ∑ i, u i ≤ ψ' := by
    intro u hu
    by_cases h1 : K u = 0
    · have h2 : K₁ u ≠ 0 := fun h2 => hu (by simp only [hK₂def, h1, h2, sub_zero])
      exact hK₁ψ u h2
    · exact (hKψ u h1).trans hψψ'.le
  have hK₂C : ∀ u, |K₂ u| ≤ 2 * C := fun u => by
    have := abs_sub (K u) (K₁ u)
    have h1 := hC u
    have h2 := hK₁C u
    show |K u - K₁ u| ≤ 2 * C
    linarith
  have hsplit : ∀ u, K u = K₁ u + K₂ u := fun u => by simp only [hK₂def]; ring
  have hreg₂ := Kern.regular_single (e + 1) hK₂ hK₂s
  have hker₂ := hasKernel hK₂ hK₂s hK₂ψ
  have hmv := mean_value_b hRH w.toHeightWeight (polyOf (e + 1) K₂ ψ') (polyOf (e + 1) K₂ ψ')
    _ _ _ _ hker₂ hker₂ hreg₂ hreg₂ hψ'1 hψ'1
  have hPk : pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂) ≤ 2 * C * δ :=
    (pairing_single_le hK₂ hK₂s hK₂C (fun u hu => (hK₂ψ u hu).trans hψ'1.le)).trans
      (mul_le_mul_of_nonneg_left hint (by positivity))
  set Pk₂ := pairing (Kern.single (e + 1) K₂) (Kern.single (e + 1) K₂)
  have hcond : ∀ᶠ T : ℝ in atTop, CondN ψ' (e + 1) (C + L) T (kernCoef (e + 1) K₁ T) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT
    exact condN_of hK₁ hK₁s hψ'1 hK₁ψ hK₁C hL hlip hT
  have hpart1 := marked_momentLimit_of_condN hRH w P κ hP hκ hθ hθ' hψ'0 hψ'1 (e + 1) (C + L)
    (fun T => kernCoef (e + 1) K₁ T) hcond (marked_mm_mertens P κ hP hθ (e + 1) K₁ hK₁ hK₁s)
  set c := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * DdG P κ θ (e + 1) u with hc
  set c₁ := ((e + 1).factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * DdG P κ θ (e + 1) u
    with hc₁
  have hcc : |c - c₁| ≤ MD * δ := by
    have hI₁ := integrableOn_mul_DdG hP hθ hK₁ hMD (supp_unit hK₁ hψ'1.le hK₁ψ)
    have hI₂ := integrableOn_mul_DdG hP hθ hK₂ hMD (supp_unit hK₂ hψ'1.le hK₂ψ)
    have hsum : ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K u * DdG P κ θ (e + 1) u =
        (∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₁ u * DdG P κ θ (e + 1) u) +
          ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * DdG P κ θ (e + 1) u := by
      rw [← integral_add hI₁ hI₂]
      congr 1; funext u; rw [hsplit u]; ring
    have hdiff : c - c₁ = ((e + 1).factorial : ℝ)⁻¹ *
        ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * DdG P κ θ (e + 1) u := by
      rw [hc, hc₁, hsum]; ring
    have hK₂i : Integrable K₂ := FnRegular.integrable hK₂
    have hpt : ∀ u, |K₂ u * DdG P κ θ (e + 1) u| ≤ MD * |K₂ u| := by
      intro u
      by_cases h0 : K₂ u = 0
      · rw [h0]; simp
      · have hu := supp_unit hK₂ hψ'1.le hK₂ψ u h0
        rw [abs_mul, mul_comm MD]
        exact mul_le_mul_of_nonneg_left (hMD u ⟨fun i => (hu i).1, fun i => (hu i).2⟩) (abs_nonneg _)
    have hbound : |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * DdG P κ θ (e + 1) u| ≤ MD * δ := by
      calc |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * DdG P κ θ (e + 1) u|
          ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), |K₂ u * DdG P κ θ (e + 1) u| := by
            have := norm_integral_le_integral_norm (μ := volume.restrict (Set.Ici (0 : Fin (e + 1) → ℝ)))
              (fun u => K₂ u * DdG P κ θ (e + 1) u)
            simpa only [Real.norm_eq_abs] using this
        _ ≤ ∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), MD * |K₂ u| :=
            setIntegral_mono_on hI₂.abs (hK₂i.abs.const_mul MD).integrableOn measurableSet_Ici
              fun u _ => hpt u
        _ ≤ ∫ u, MD * |K₂ u| :=
            setIntegral_le_integral (hK₂i.abs.const_mul MD)
              (Eventually.of_forall fun u => mul_nonneg hMD0 (abs_nonneg _))
        _ = MD * ∫ u, |K₂ u| := integral_const_mul MD _
        _ ≤ MD * δ := mul_le_mul_of_nonneg_left hint hMD0
    have hf : (0 : ℝ) < (e + 1).factorial := by exact_mod_cast Nat.factorial_pos (e + 1)
    have hf1 : ((e + 1).factorial : ℝ)⁻¹ ≤ 1 :=
      inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos (e + 1))
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hf)]
    calc ((e + 1).factorial : ℝ)⁻¹ * |∫ u in Set.Ici (0 : Fin (e + 1) → ℝ), K₂ u * DdG P κ θ (e + 1) u|
        ≤ 1 * (MD * δ) := mul_le_mul hf1 hbound (abs_nonneg _) zero_le_one
      _ = MD * δ := one_mul _
  filter_upwards [hpart1 (ε / 4) (by positivity), hGram 1 one_pos, hmv (ε * η / 2) (by positivity),
    eventually_gt_atTop (1 : ℝ)] with T ⟨v₁, hv₁, hb₁⟩ ⟨a, ha, hba⟩ ⟨b, hb, hbb⟩ hT
  have hD : 0 ≤ TMA.Dsc T := dsc_nonneg_of_one_le hT.le
  have ha' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖markedDetector P κ θ T z‖ ^ 2) a :=
    ha.congr_fun fun z => by rw [re_mul_star_self]
  have hb' : HasSum (fun z : Zeta23.zetaZeroConfig.carrier =>
      TMA.cw w.h T z * ‖Xpoly (kernCoef (e + 1) K₂ T) z‖ ^ 2) b :=
    hb.congr_fun fun z => by rw [re_mul_star_self, eval_eq_Xpoly hK₂ψ hT]
  obtain ⟨v₂, hv₂, hv₂b⟩ := D9.cross_amgm (wt := fun z => TMA.cw w.h T z)
    (f := fun z => markedDetector P κ θ T z) (g := fun z => Xpoly (kernCoef (e + 1) K₂ T) z)
    (fun z => cw_nonneg w T z) hη0 ha' hb'
  refine ⟨v₁ + v₂, ?_, ?_⟩
  · refine (hv₁.add hv₂).congr_fun fun z => ?_
    rw [Xpoly_add hsplit hK₁ψ hK₂ψ hT]
    simp only [starRingEnd_apply, star_add, mul_add, Complex.add_re]
  · have haU : a ≤ CA * TMA.Dsc T := by
      have h1 := (abs_le.mp hba).2
      have h2 : κ₁ * D_GG * TMA.Dsc T ≤ |κ₁ * D_GG| * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (le_abs_self _) hD
      rw [hCA]; linarith
    have hbU : b ≤ ε * η * TMA.Dsc T := by
      have h1 := (abs_le.mp hbb).2
      have h2 : κ₁ * Pk₂ * TMA.Dsc T ≤ κ₁ * (2 * C * δ) * TMA.Dsc T :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPk hκ₁0) hD
      have h3 : κ₁ * (2 * C * δ) * TMA.Dsc T ≤ ε * η / 2 * TMA.Dsc T := by
        refine mul_le_mul_of_nonneg_right ?_ hD
        have : κ₁ * (2 * C * δ) = κ₁ * (2 * C) * δ := by ring
        rw [this]; exact hδ2
      linarith
    have hv₂U : |v₂| ≤ ε / 2 * TMA.Dsc T := by
      have h1 : η * a ≤ ε / 4 * TMA.Dsc T := by
        have := mul_le_mul_of_nonneg_left haU hη0.le
        rw [← mul_assoc, hηCA] at this; exact this
      have h2 : b / (4 * η) ≤ ε / 4 * TMA.Dsc T := by
        rw [div_le_iff₀ (by positivity)]
        have : ε / 4 * TMA.Dsc T * (4 * η) = ε * η * TMA.Dsc T := by ring
        rw [this]; exact hbU
      linarith
    have hcU : |κ₁ * (c₁ - c) * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := by
      rw [abs_mul, abs_mul, abs_of_nonneg hκ₁0, abs_of_nonneg hD, abs_sub_comm]
      refine mul_le_mul_of_nonneg_right ?_ hD
      calc κ₁ * |c - c₁| ≤ κ₁ * (MD * δ) := mul_le_mul_of_nonneg_left hcc hκ₁0
        _ = κ₁ * MD * δ := by ring
        _ ≤ ε / 4 := hδ1
    have e1 : v₁ + v₂ - w.kap1 * c * TMA.Dsc T =
        (v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂ + κ₁ * (c₁ - c) * TMA.Dsc T := by
      rw [hκ₁]; ring
    show |v₁ + v₂ - w.kap1 * c * TMA.Dsc T| ≤ ε * TMA.Dsc T
    rw [e1]
    have := abs_add_le ((v₁ - w.kap1 * c₁ * TMA.Dsc T) + v₂) (κ₁ * (c₁ - c) * TMA.Dsc T)
    have := abs_add_le (v₁ - w.kap1 * c₁ * TMA.Dsc T) v₂
    have hb₁' : |v₁ - w.kap1 * c₁ * TMA.Dsc T| ≤ ε / 4 * TMA.Dsc T := hb₁
    linarith
theorem marked_xu_mixed_of_normSq (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) (hκ : κ.eval 0 = 0)
    {θ ψ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (D_GG : ℝ) (hGram : MomentLimit w.toHeightWeight (fun T z => ‖markedDetector P κ θ T z‖ ^ 2) D_GG)
    (d : ℕ) (hd : 1 ≤ d) (K : (Fin d → ℝ) → ℝ) (hK : FnRegular K) (hKs : FnSymm K)
    (hKψ : ∀ u, K u ≠ 0 → ∑ i, u i ≤ ψ) :
    MomentLimit w.toHeightWeight
      (fun T z => (markedDetector P κ θ T z * star (Xpoly (kernCoef d K T) z)).re)
      ((d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K u * DdG P κ θ d u) :=
  marked_xu_mixed hRH w P κ hP hκ hθ hθ' hψ hψ1 D_GG
    (momentLimit_re_mul_star_iff_normSq.mpr hGram) d hd K hK hKs hKψ
end Distinct67.MarkedMixed
end
end Src_MarkedXu
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
