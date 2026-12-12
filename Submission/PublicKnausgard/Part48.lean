/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part47
section Src_Distinct67_WPB_MeanB
open MeasureTheory Filter
open scoped BigOperators
noncomputable section
namespace Distinct67.WPB.MB
open Distinct67
theorem mem_dpt {d : ℕ} {Y : ℝ} {p : Fin d → ℕ} :
    p ∈ distinctPrimeTuples d Y ↔ (∀ i, (1 ≤ p i ∧ p i ≤ ⌊Y⌋₊) ∧ (p i).Prime) ∧ Function.Injective p := by
  simp only [distinctPrimeTuples, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
theorem prod_eq_prod_image {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) :
    ∏ i, p i = ∏ q ∈ Finset.univ.image p, q := by
  classical
  rw [Finset.prod_image (fun i _ j _ h => hp h)]
theorem primeFactors_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    (∏ i, p i).primeFactors = Finset.univ.image p := by
  classical
  rw [prod_eq_prod_image hp, Nat.primeFactors_prod]
  intro q hq
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
  exact hpr i
theorem card_primeFactors_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p)
    (hpr : ∀ i, (p i).Prime) : (∏ i, p i).primeFactors.card = d := by
  classical
  rw [primeFactors_prod_tuple hp hpr, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
theorem squarefree_prod_tuple {d : ℕ} {p : Fin d → ℕ} (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    Squarefree (∏ i, p i) := by
  classical
  rw [prod_eq_prod_image hp]
  refine Finset.squarefree_prod_of_pairwise_isCoprime (f := fun q => q) (fun a ha b hb hab => ?_) (fun q hq => ?_)
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hb
    show IsRelPrime (p i) (p j)
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hpr i) (hpr j)).mpr hab
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact (hpr i).prime.squarefree
theorem prod_tuple_pos {d : ℕ} {p : Fin d → ℕ} (hpr : ∀ i, (p i).Prime) : 0 < ∏ i, p i :=
  Finset.prod_pos fun i _ => (hpr i).pos
theorem dpt_comp_perm {d : ℕ} {Y : ℝ} {p : Fin d → ℕ} (hp : p ∈ distinctPrimeTuples d Y) (σ : Equiv.Perm (Fin d)) :
    p ∘ σ ∈ distinctPrimeTuples d Y := by
  rw [mem_dpt] at hp ⊢
  exact ⟨fun i => hp.1 (σ i), hp.2.comp σ.injective⟩
theorem card_fiber_dpt {r X : ℕ} {Y : ℝ} (hXY : X ≤ ⌊Y⌋₊) {n : ℕ} (hnX : n ≤ X) (hsq : Squarefree n)
    (hcard : n.primeFactors.card = r) :
    ((distinctPrimeTuples r Y).filter (fun p => ∏ i, p i = n)).card = r.factorial := by
  classical
  have hn0 : n ≠ 0 := hsq.ne_zero
  have key : ((distinctPrimeTuples r Y).filter (fun p => ∏ i, p i = n)).card =
      (Finset.univ : Finset (Fin r ↪ n.primeFactors)).card := by
    refine Finset.card_bij' (fun p hp => ⟨fun k => ⟨p k, ?_⟩, ?_⟩) (fun e _ => fun k => (e k : ℕ))
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · obtain ⟨hp1, hp2⟩ := Finset.mem_filter.mp hp
      rw [mem_dpt] at hp1
      rw [Nat.mem_primeFactors]
      exact ⟨(hp1.1 k).2, hp2 ▸ Finset.dvd_prod_of_mem p (Finset.mem_univ k), hn0⟩
    · intro a b h
      exact (mem_dpt.mp (Finset.mem_filter.mp hp).1).2 (congrArg Subtype.val h)
    · intro e _
      have hmem : ∀ k, (e k : ℕ) ∈ n.primeFactors := fun k => (e k).2
      have hinj : Function.Injective (fun k => (e k : ℕ)) := Subtype.val_injective.comp e.injective
      have himg : Finset.univ.image (fun k => (e k : ℕ)) = n.primeFactors := by
        apply Finset.eq_of_subset_of_card_le
        · intro q hq
          obtain ⟨k, -, rfl⟩ := Finset.mem_image.mp hq
          exact hmem k
        · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin, hcard]
      rw [Finset.mem_filter, mem_dpt]
      refine ⟨⟨fun k => ⟨⟨(Nat.prime_of_mem_primeFactors (hmem k)).one_lt.le, ?_⟩,
        Nat.prime_of_mem_primeFactors (hmem k)⟩, hinj⟩, ?_⟩
      · exact (Nat.le_of_mem_primeFactors (hmem k)).trans (hnX.trans hXY)
      · rw [prod_eq_prod_image hinj, himg, Nat.prod_primeFactors_of_squarefree hsq]
    · intro p _
      rfl
    · intro e _
      rfl
  rw [key, Finset.card_univ, Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_coe, hcard,
    Nat.descFactorial_self]
theorem sum_dpt_prod (r X : ℕ) (Y : ℝ) (hXY : X ≤ ⌊Y⌋₊) (F : ℕ → ℝ)
    (hF : ∀ p ∈ distinctPrimeTuples r Y, F (∏ i, p i) ≠ 0 → ∏ i, p i ≤ X) :
    ∑ p ∈ distinctPrimeTuples r Y, F (∏ i, p i) =
      (r.factorial : ℝ) *
        ∑ n ∈ (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ n.primeFactors.card = r), F n := by
  classical
  set t := (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ n.primeFactors.card = r) with ht
  have h1 : ∑ p ∈ distinctPrimeTuples r Y, F (∏ i, p i) =
      ∑ p ∈ (distinctPrimeTuples r Y).filter (fun p => ∏ i, p i ∈ t), F (∏ i, p i) := by
    rw [Finset.sum_filter_of_ne]
    intro p hp hne
    have hmem := mem_dpt.mp hp
    have hpr : ∀ i, (p i).Prime := fun i => (hmem.1 i).2
    rw [ht, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨prod_tuple_pos hpr, hF p hp hne⟩, squarefree_prod_tuple hmem.2 hpr,
      card_primeFactors_prod_tuple hmem.2 hpr⟩
  have h2 := Finset.sum_fiberwise_of_maps_to (s := (distinctPrimeTuples r Y).filter (fun p => ∏ i, p i ∈ t))
    (t := t) (g := fun p => ∏ i, p i) (fun p hp => (Finset.mem_filter.mp hp).2) (fun p => F (∏ i, p i))
  rw [h1, ← h2, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  have hn' := hn
  rw [ht, Finset.mem_filter, Finset.mem_Icc] at hn'
  have hfil : ((distinctPrimeTuples r Y).filter (fun p => ∏ i, p i ∈ t)).filter (fun p => ∏ i, p i = n) =
      (distinctPrimeTuples r Y).filter (fun p => ∏ i, p i = n) := by
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun p _ => ⟨fun h => h.2, fun h => ⟨h ▸ hn, h⟩⟩
  rw [hfil, Finset.sum_congr rfl (fun p hp => by rw [(Finset.mem_filter.mp hp).2]), Finset.sum_const,
    card_fiber_dpt hXY hn'.1.2 hn'.2.1 hn'.2.2, nsmul_eq_mul]
theorem sum_split_card (S : Finset ℕ) (F : ℕ → ℝ) (M : ℕ)
    (h : ∀ n ∈ S, F n ≠ 0 → n.primeFactors.card < M) :
    ∑ n ∈ S, F n = ∑ r ∈ Finset.range M, ∑ n ∈ S.filter (fun n => n.primeFactors.card = r), F n := by
  classical
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.sum_ite_eq]
  split_ifs with hc
  · rfl
  · by_contra hne
    exact hc (Finset.mem_range.mpr (h n hn hne))
theorem sum_dpt_swap (r : ℕ) (Y : ℝ) (f : ℕ → ℕ → ℝ) :
    ∑ w ∈ distinctPrimeTuples (r + 1) Y, ∑ q ∈ (∏ i, w i).primeFactors, f q (∏ i, w i) =
      ((r : ℝ) + 1) * ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w (Fin.last r)) (∏ i, w i) := by
  classical
  have h1 : ∀ w ∈ distinctPrimeTuples (r + 1) Y,
      ∑ q ∈ (∏ i, w i).primeFactors, f q (∏ i, w i) = ∑ j, f (w j) (∏ i, w i) := by
    intro w hw
    have hmem := mem_dpt.mp hw
    rw [primeFactors_prod_tuple hmem.2 (fun i => (hmem.1 i).2), Finset.sum_image (fun i _ j _ h => hmem.2 h)]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ j : Fin (r + 1), ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w j) (∏ i, w i) =
      ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w (Fin.last r)) (∏ i, w i) := by
    intro j
    refine Finset.sum_nbij' (fun w => w ∘ Equiv.swap j (Fin.last r)) (fun w => w ∘ Equiv.swap j (Fin.last r))
      (fun w hw => dpt_comp_perm hw _) (fun w hw => dpt_comp_perm hw _) ?_ ?_ ?_
    · intro w _
      funext i
      simp
    · intro w _
      funext i
      simp
    · intro w _
      simp only [Function.comp_apply, Equiv.swap_apply_right]
      congr 1
      exact (Equiv.prod_comp (Equiv.swap j (Fin.last r)) (fun i => w i)).symm
  rw [Finset.sum_congr rfl (fun j _ => h2 j), Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring
def fib (X N : ℕ) : Finset (ℕ × ℕ) := (Finset.Icc 2 X ×ˢ Finset.Icc 1 X).filter (fun x => x.1 * x.2 = N)
theorem mem_fib {X N : ℕ} {x : ℕ × ℕ} :
    x ∈ fib X N ↔ ((2 ≤ x.1 ∧ x.1 ≤ X) ∧ (1 ≤ x.2 ∧ x.2 ≤ X)) ∧ x.1 * x.2 = N := by
  simp only [fib, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc]
theorem sum_regroup (X : ℕ) (φ : ℕ → ℕ → ℝ) (hφ : ∀ l n, φ l n ≠ 0 → 1 ≤ l * n ∧ l * n ≤ X) :
    ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X, φ l n =
      ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ fib X N, φ x.1 x.2 := by
  classical
  set S := Finset.Icc 2 X ×ˢ Finset.Icc 1 X with hS
  calc ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X, φ l n = ∑ x ∈ S, φ x.1 x.2 :=
        (Finset.sum_product' _ _ _).symm
    _ = ∑ x ∈ S.filter (fun x => x.1 * x.2 ∈ Finset.Icc 1 X), φ x.1 x.2 := by
        rw [Finset.sum_filter_of_ne]
        intro x _ hx
        exact Finset.mem_Icc.mpr (hφ _ _ hx)
    _ = ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ (S.filter (fun x => x.1 * x.2 ∈ Finset.Icc 1 X)).filter
          (fun x => x.1 * x.2 = N), φ x.1 x.2 :=
        (Finset.sum_fiberwise_of_maps_to (s := S.filter (fun x => x.1 * x.2 ∈ Finset.Icc 1 X))
          (t := Finset.Icc 1 X) (g := fun x : ℕ × ℕ => x.1 * x.2) (fun x hx => (Finset.mem_filter.mp hx).2)
          (fun x => φ x.1 x.2)).symm
    _ = ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ fib X N, φ x.1 x.2 := by
        refine Finset.sum_congr rfl fun N hN => ?_
        rw [Finset.filter_filter, fib]
        congr 1
        exact Finset.filter_congr fun x _ => ⟨fun h => h.2, fun h => ⟨h ▸ hN, h⟩⟩
theorem fib_sqfree_sum (X N : ℕ) (hN1 : 1 ≤ N) (hNX : N ≤ X) (hsq : Squarefree N) (g : ℕ → ℝ) :
    ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * g x.2 =
      ∑ q ∈ N.primeFactors, Real.log q * g (N / q) := by
  classical
  have h1 : ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * g x.2 =
      ∑ x ∈ (fib X N).filter (fun x => x.1.Prime), ArithmeticFunction.vonMangoldt x.1 * g x.2 := by
    rw [Finset.sum_filter_of_ne]
    intro x hx hne
    have hΛ : ArithmeticFunction.vonMangoldt x.1 ≠ 0 := left_ne_zero_of_mul hne
    rw [ArithmeticFunction.vonMangoldt_ne_zero_iff] at hΛ
    have hx' := (mem_fib.mp hx).2
    have hsq1 : Squarefree x.1 := hsq.squarefree_of_dvd (Dvd.intro _ hx')
    exact Nat.squarefree_and_prime_pow_iff_prime.mp ⟨hsq1, hΛ⟩
  rw [h1]
  refine Finset.sum_nbij' Prod.fst (fun q => (q, N / q)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hx1' := mem_fib.mp hx1
    rw [Nat.mem_primeFactors]
    exact ⟨hx2, Dvd.intro _ hx1'.2, by omega⟩
  · intro q hq
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hqd := Nat.dvd_of_mem_primeFactors hq
    have hqN := Nat.le_of_dvd hN1 hqd
    rw [Finset.mem_filter, mem_fib]
    exact ⟨⟨⟨⟨hqp.two_le, hqN.trans hNX⟩, Nat.div_pos hqN hqp.pos, (Nat.div_le_self N q).trans hNX⟩,
      Nat.mul_div_cancel' hqd⟩, hqp⟩
  · intro x hx
    have hx1' := mem_fib.mp (Finset.mem_filter.mp hx).1
    refine Prod.ext rfl ?_
    show N / x.1 = x.2
    rw [← hx1'.2]
    exact Nat.mul_div_cancel_left _ (by omega)
  · intro q _
    rfl
  · intro x hx
    obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
    have hx1' := mem_fib.mp hx1
    have h2 : x.2 = N / x.1 := by
      rw [← hx1'.2]
      exact (Nat.mul_div_cancel_left _ (by omega)).symm
    rw [ArithmeticFunction.vonMangoldt_apply_prime hx2, h2]
theorem fib_vonMangoldt_le (X N : ℕ) (hN : 1 ≤ N) :
    ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 ≤ Real.log N := by
  classical
  rw [← ArithmeticFunction.vonMangoldt_sum]
  have hinj : ∀ x ∈ fib X N, ∀ y ∈ fib X N, x.1 = y.1 → x = y := by
    intro x hx y hy hxy
    have hx' := mem_fib.mp hx
    have hy' := mem_fib.mp hy
    refine Prod.ext hxy (Nat.eq_of_mul_eq_mul_left (show 0 < x.1 by omega) ?_)
    rw [hx'.2, hxy, hy'.2]
  rw [← Finset.sum_image (f := fun l => ArithmeticFunction.vonMangoldt l) hinj]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
  intro l hl
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hl
  rw [Nat.mem_divisors]
  exact ⟨Dvd.intro _ (mem_fib.mp hx).2, by omega⟩
theorem integral_fin_zero (G : (Fin 0 → ℝ) → ℝ) : ∫ u in Set.Ici (0 : Fin 0 → ℝ), G u = G 0 := by
  have h1 : Set.Ici (0 : Fin 0 → ℝ) = Set.univ :=
    Set.eq_univ_of_forall fun x => by rw [Set.mem_Ici]; exact le_of_eq (Subsingleton.elim _ _)
  rw [h1, Measure.restrict_univ, MeasureTheory.volume_pi, Measure.pi_of_empty _ 0, integral_dirac]
def msum (d : ℕ) (G : (Fin d → ℝ) → ℝ) (Y T : ℝ) : ℝ :=
  ∑ p ∈ distinctPrimeTuples d Y, (∏ i, Real.log (p i) / p i) * G (fun i => un T (p i))
theorem mertens_all (d : ℕ) (G : (Fin d → ℝ) → ℝ) (hG : FnRegular G) (R : ℝ)
    (hR : ∀ u, G u ≠ 0 → ∀ i, u i ≤ R) :
    Tendsto (fun T : ℝ => (Real.log T)⁻¹ ^ d * msum d G (T ^ R) T) atTop
      (nhds (∫ u in Set.Ici (0 : Fin d → ℝ), G u)) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h : ∀ T : ℝ, (Real.log T)⁻¹ ^ 0 * msum 0 G (T ^ R) T = G 0 := by
      intro T
      rw [pow_zero, one_mul, msum, Finset.sum_eq_single_of_mem (fun i => i.elim0) ?_ ?_]
      · rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul]
        congr 1
        funext i
        exact i.elim0
      · rw [mem_dpt]
        exact ⟨fun i => i.elim0, fun i => i.elim0⟩
      · intro b _ hb
        exact absurd (Subsingleton.elim b _) hb
    simp only [h, integral_fin_zero]
    exact tendsto_const_nhds
  · exact mertens_dim d hd G hG R hR
theorem fnRegular_mul_of {r : ℕ} {F G : (Fin r → ℝ) → ℝ} (hF : FnRegular F) (hGm : Measurable G)
    (hGb : ∃ C, ∀ u, |G u| ≤ C) (hGc : ∀ᵐ u ∂(volume : Measure (Fin r → ℝ)), ContinuousAt G u) :
    FnRegular (fun u => F u * G u) where
  meas := hF.meas.mul hGm
  bdd := by
    obtain ⟨C, hC⟩ := hF.bdd
    obtain ⟨D, hD⟩ := hGb
    exact ⟨C * D, fun u => by
      rw [abs_mul]
      exact mul_le_mul (hC u) (hD u) (abs_nonneg _) ((abs_nonneg _).trans (hC u))⟩
  supp := by
    obtain ⟨R, hR⟩ := hF.supp
    exact ⟨R, fun u hu => hR u (left_ne_zero_of_mul hu)⟩
  ae_cont := (hF.ae_cont.and hGc).mono fun _ h => h.1.mul h.2
theorem fnRegular_prod_mul {r : ℕ} {H : (Fin r → ℝ) → ℝ} (hH : FnRegular H) :
    FnRegular (fun u => (∏ i, u i) * H u) where
  meas := (Finset.measurable_prod _ fun i _ => measurable_pi_apply i).mul hH.meas
  bdd := by
    obtain ⟨C, hC⟩ := hH.bdd
    obtain ⟨R, hR⟩ := hH.supp
    have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
    refine ⟨|R| ^ r * C, fun u => ?_⟩
    by_cases h : H u = 0
    · rw [h, mul_zero, abs_zero]
      positivity
    · rw [abs_mul, Finset.abs_prod]
      have h1 : ∏ i, |u i| ≤ |R| ^ r := by
        calc ∏ i, |u i| ≤ ∏ _i : Fin r, |R| :=
              Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => by
                rw [abs_of_nonneg (hR u h i).1]
                exact (hR u h i).2.trans (le_abs_self R)
          _ = |R| ^ r := by simp [Finset.prod_const]
      exact mul_le_mul h1 (hC u) (abs_nonneg _) (by positivity)
  supp := by
    obtain ⟨R, hR⟩ := hH.supp
    exact ⟨R, fun u hu => hR u (right_ne_zero_of_mul hu)⟩
  ae_cont := hH.ae_cont.mono fun _ h =>
    (continuous_finsetProd _ fun i _ => continuous_apply i).continuousAt.mul h
theorem ae_init_of_ae {r : ℕ} {p : (Fin r → ℝ) → Prop}
    (hp : ∀ᵐ v ∂(volume : Measure (Fin r → ℝ)), p v) :
    ∀ᵐ w ∂(volume : Measure (Fin (r + 1) → ℝ)), p (Fin.init w) := by
  let L : (Fin (r + 1) → ℝ) →ₗ[ℝ] (Fin r → ℝ) := LinearMap.funLeft ℝ ℝ Fin.castSucc
  have hsurj : Function.Surjective L :=
    LinearMap.funLeft_surjective_of_injective _ _ _ (Fin.castSucc_injective r)
  obtain ⟨c, -, hc⟩ := L.exists_map_addHaar_eq_smul_addHaar
    (volume : Measure (Fin (r + 1) → ℝ)) (volume : Measure (Fin r → ℝ)) hsurj
  have hq : QuasiMeasurePreserving L (volume : Measure (Fin (r + 1) → ℝ))
      (volume : Measure (Fin r → ℝ)) :=
    ⟨L.continuous_of_finiteDimensional.measurable, by
      rw [hc]; exact Measure.smul_absolutelyContinuous⟩
  exact hq.ae hp
theorem fnRegular_comp_init {r : ℕ} {F : (Fin r → ℝ) → ℝ} (hF : FnRegular F) :
    Measurable (fun w : Fin (r + 1) → ℝ => F (Fin.init w)) ∧ (∃ C, ∀ w : Fin (r + 1) → ℝ, |F (Fin.init w)| ≤ C) ∧
      ∀ᵐ w ∂(volume : Measure (Fin (r + 1) → ℝ)), ContinuousAt (fun w : Fin (r + 1) → ℝ => F (Fin.init w)) w := by
  refine ⟨hF.meas.comp (measurable_init r), ?_, ?_⟩
  · obtain ⟨C, hC⟩ := hF.bdd
    exact ⟨C, fun w => hC _⟩
  · filter_upwards [ae_init_of_ae hF.ae_cont] with w hw
    exact hw.comp (continuous_pi fun i => continuous_apply _).continuousAt
theorem fnRegular_pairT1 {KA KC : Kern} (hA : KA.Regular) (hC : KC.Regular) (r : ℕ) :
    FnRegular (pairT1 KA KC r) :=
  fnRegular_prod_mul (fnRegular_mul_of (hA.reg r) (hC.reg r).meas (hC.reg r).bdd (hC.reg r).ae_cont)
theorem fnRegular_pairT2 {KA KC : Kern} (hA : KA.Regular) (hC : KC.Regular) (r : ℕ) :
    FnRegular (pairT2 KA KC r) := by
  obtain ⟨mC, bC, cC⟩ := fnRegular_comp_init (hC.reg r)
  obtain ⟨mA, bA, cA⟩ := fnRegular_comp_init (hA.reg r)
  have h1 := fnRegular_mul_of (hA.reg (r + 1)) mC bC cC
  have h2 := fnRegular_mul_of (hC.reg (r + 1)) mA bA cA
  have h := fnRegular_prod_mul (h1.add h2)
  have he : pairT2 KA KC r = fun w => (∏ i, w i) *
      (KA.f (r + 1) w * KC.f r (Fin.init w) + KC.f (r + 1) w * KA.f r (Fin.init w)) := by
    funext w
    simp only [pairT2]
    ring
  rw [he]
  exact h
theorem le_of_kern_ne_zero {K : Kern} (hK : K.Regular) {s : ℝ} (hl : K.LenLE s) {r : ℕ} {u : Fin r → ℝ}
    (h : K.f r u ≠ 0) (i : Fin r) : u i ≤ s := by
  obtain ⟨R, hR⟩ := (hK.reg r).supp
  exact (Finset.single_le_sum (fun j _ => (hR u h j).1) (Finset.mem_univ i)).trans (hl r u h)
theorem pairT1_supp {KA KC : Kern} (hA : KA.Regular) {s : ℝ} (hlA : KA.LenLE s) (r : ℕ) :
    ∀ u, pairT1 KA KC r u ≠ 0 → ∀ i, u i ≤ s := fun _ hu i =>
  le_of_kern_ne_zero hA hlA (left_ne_zero_of_mul (right_ne_zero_of_mul hu)) i
theorem pairT2_supp {KA KC : Kern} (hA : KA.Regular) (hC : KC.Regular) {s : ℝ} (hlA : KA.LenLE s)
    (hlC : KC.LenLE s) (r : ℕ) : ∀ w, pairT2 KA KC r w ≠ 0 → ∀ i, w i ≤ s := by
  intro w hw i
  have h := right_ne_zero_of_mul hw
  by_cases hA0 : KA.f (r + 1) w = 0
  · have hC0 : KC.f (r + 1) w ≠ 0 := by
      intro hC0
      apply h
      rw [hA0, hC0]
      ring
    exact le_of_kern_ne_zero hC hlC hC0 i
  · exact le_of_kern_ne_zero hA hlA hA0 i
theorem prod_un_eq (T : ℝ) {d : ℕ} (p : Fin d → ℕ) :
    ∏ i, un T (p i) = (∏ i, Real.log (p i)) * (Real.log T)⁻¹ ^ d := by
  simp only [un, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
theorem term1_eq (T : ℝ) {r : ℕ} (p : Fin r → ℕ) (hp : ∀ i, (p i).Prime) (x y : ℝ) :
    (∏ i, un T (p i)) * x * ((∏ i, un T (p i)) * y) / ((∏ i, p i : ℕ) : ℝ) =
      (Real.log T)⁻¹ ^ r * ((∏ i, Real.log (p i) / p i) * ((∏ i, un T (p i)) * (x * y))) := by
  have hP0 : ∏ i, (p i : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hp i).ne_zero
  rw [Nat.cast_prod, Finset.prod_div_distrib]
  rw [show (Real.log T)⁻¹ ^ r * ((∏ i, Real.log (p i)) / (∏ i, (p i : ℝ)) * ((∏ i, un T (p i)) * (x * y))) =
      ((∏ i, Real.log (p i)) * (Real.log T)⁻¹ ^ r) / (∏ i, (p i : ℝ)) * ((∏ i, un T (p i)) * (x * y)) by ring,
    ← prod_un_eq]
  ring
theorem term2_eq (T : ℝ) (hT : 1 < T) {r : ℕ} (w : Fin (r + 1) → ℕ) (hw : ∀ i, (w i).Prime) (x y x' y' : ℝ) :
    Real.log (w (Fin.last r)) *
      (((∏ i, un T (w i)) * x * ((∏ i : Fin r, un T (w (Fin.castSucc i))) * y) +
        (∏ i : Fin r, un T (w (Fin.castSucc i))) * x' * ((∏ i, un T (w i)) * y')) / ((∏ i, w i : ℕ) : ℝ)) =
      Real.log T * ((Real.log T)⁻¹ ^ (r + 1) *
        ((∏ i, Real.log (w i) / w i) * ((∏ i, un T (w i)) * (x * y + x' * y')))) := by
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hP0 : ∏ i, (w i : ℝ) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => by exact_mod_cast (hw i).ne_zero
  have h0 : ∏ i : Fin r, un T (w (Fin.castSucc i)) =
      (∏ i : Fin r, Real.log (w (Fin.castSucc i))) * (Real.log T)⁻¹ ^ r :=
    prod_un_eq T (fun i : Fin r => w (Fin.castSucc i))
  have h1 : ∏ i, Real.log (w i) = (∏ i : Fin r, Real.log (w (Fin.castSucc i))) * Real.log (w (Fin.last r)) :=
    Fin.prod_univ_castSucc (fun i => Real.log (w i))
  rw [Nat.cast_prod, Finset.prod_div_distrib, h0, h1, pow_succ]
  field_simp
structure CoefHyp (K : Kern) (s : ℝ) (M : ℕ) (C T : ℝ) (a : ℕ → ℝ) : Prop where
  supp : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ ⌊T ^ s⌋₊
  k1 : ∀ n, a n ≠ 0 → n.primeFactors.card < M
  k2 : ∀ n, |a n| ≤ C * ∏ p ∈ n.primeFactors, un T p
  k3 : ∀ (r : ℕ) (p : Fin r → ℕ), Function.Injective p → (∀ i, (p i).Prime) →
    a (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i))
theorem prod_un_nonneg {T : ℝ} (hT : 1 < T) (n : ℕ) : 0 ≤ ∏ p ∈ n.primeFactors, un T p :=
  Finset.prod_nonneg fun p hp => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)) (Real.log_pos hT).le
theorem prod_un_le_one {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : (n : ℝ) ≤ T) : ∏ p ∈ n.primeFactors, un T p ≤ 1 := by
  refine Finset.prod_le_one₀ (fun p hp => div_nonneg
    (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)) (Real.log_pos hT).le)
    (fun p hp => ?_)
  rw [un, div_le_one (Real.log_pos hT)]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le
  have hpn : (p : ℝ) ≤ n := by exact_mod_cast Nat.le_of_mem_primeFactors hp
  exact Real.log_le_log (by linarith) (hpn.trans hn)
theorem floor_rpow_le {T s : ℝ} (hT : 1 ≤ T) (hs : s ≤ 1) : (⌊T ^ s⌋₊ : ℝ) ≤ T :=
  (Nat.floor_le (Real.rpow_nonneg (by linarith) s)).trans
    ((Real.rpow_le_rpow_of_exponent_le hT hs).trans_eq (Real.rpow_one T))
namespace CoefHyp
variable {K : Kern} {s : ℝ} {M : ℕ} {C T : ℝ} {a : ℕ → ℝ}
theorem C_nonneg (h : CoefHyp K s M C T a) : 0 ≤ C := by
  have h1 := h.k2 1
  rw [Nat.primeFactors_one, Finset.prod_empty, mul_one] at h1
  exact (abs_nonneg _).trans h1
theorem abs_le (h : CoefHyp K s M C T a) (hT : 1 < T) (hs : s ≤ 1) (n : ℕ) : |a n| ≤ C := by
  by_cases hn : a n = 0
  · rw [hn, abs_zero]
    exact h.C_nonneg
  · have hsupp := h.supp n hn
    have hnT : (n : ℝ) ≤ T := (Nat.cast_le.mpr hsupp.2).trans (floor_rpow_le hT.le hs)
    calc |a n| ≤ C * ∏ p ∈ n.primeFactors, un T p := h.k2 n
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (prod_un_le_one hT hnT) h.C_nonneg
      _ = C := mul_one C
theorem supp_real (h : CoefHyp K s M C T a) (hT : 1 ≤ T) :
    ∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s := fun n hn =>
  ⟨(h.supp n hn).1, (Nat.cast_le.mpr (h.supp n hn).2).trans (Nat.floor_le (Real.rpow_nonneg (by linarith) s))⟩
theorem sq_sum_le (h : CoefHyp K s M C T a) (hT : 1 < T) (hs : s ≤ 1) {B : ℝ}
    (hB : ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (∏ p ∈ n.primeFactors, un T p) / n ≤ B) :
    ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a n ^ 2 / n ≤ C * (C * B) := by
  calc ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, a n ^ 2 / n ≤
        ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, C * (C * ((∏ p ∈ n.primeFactors, un T p) / n)) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← mul_div_assoc, ← mul_div_assoc, sq, ← abs_mul_abs_self]
        exact div_le_div_of_nonneg_right (mul_le_mul (h.abs_le hT hs n) (h.k2 n) (abs_nonneg _) h.C_nonneg)
          (Nat.cast_nonneg n)
    _ = C * (C * ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (∏ p ∈ n.primeFactors, un T p) / n) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ ≤ C * (C * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hB h.C_nonneg) h.C_nonneg
theorem nonsq_le (h : CoefHyp K s M C T a) {B : ℝ}
    (hB : ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T) :
    ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n| / n ≤ C * (B / Real.log T) := by
  calc ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n| / n ≤
        ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
          C * ((∏ p ∈ n.primeFactors, un T p) / n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (h.k2 n) (Nat.cast_nonneg n)
    _ = C * ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
          (∏ p ∈ n.primeFactors, un T p) / n := by rw [Finset.mul_sum]
    _ ≤ C * (B / Real.log T) := mul_le_mul_of_nonneg_left hB h.C_nonneg
end CoefHyp
theorem sigma1_sqfree {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) :
    ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter Squarefree, a n * c n / n =
      ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ((Real.log T)⁻¹ ^ r * msum r (pairT1 KA KC r) (T ^ s) T) := by
  rw [sum_split_card _ _ M (fun n _ h => hA.k1 n (left_ne_zero_of_mul (div_ne_zero_iff.mp h).1))]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.filter_filter]
  have h := sum_dpt_prod r ⌊T ^ s⌋₊ (T ^ s) le_rfl (fun n => a n * c n / n) (fun p _ hp =>
    (hA.supp _ (left_ne_zero_of_mul (div_ne_zero_iff.mp hp).1)).2)
  beta_reduce at h
  have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  rw [eq_inv_mul_iff_mul_eq₀ hr, ← h, msum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hmem := mem_dpt.mp hp
  have hpr : ∀ i, (p i).Prime := fun i => (hmem.1 i).2
  rw [hA.k3 r p hmem.2 hpr, hC.k3 r p hmem.2 hpr]
  exact term1_eq T p hpr _ _
theorem sum_sqfree_marked (r X : ℕ) (Y : ℝ) (hXY : X ≤ ⌊Y⌋₊) (f : ℕ → ℕ → ℝ)
    (hf : ∀ w ∈ distinctPrimeTuples (r + 1) Y,
      ∑ q ∈ (∏ i, w i).primeFactors, f q (∏ i, w i) ≠ 0 → ∏ i, w i ≤ X) :
    ∑ N ∈ (Finset.Icc 1 X).filter (fun n => Squarefree n ∧ n.primeFactors.card = r + 1),
        ∑ q ∈ N.primeFactors, f q N =
      (r.factorial : ℝ)⁻¹ * ∑ w ∈ distinctPrimeTuples (r + 1) Y, f (w (Fin.last r)) (∏ i, w i) := by
  have h := sum_dpt_prod (r + 1) X Y hXY (fun N => ∑ q ∈ N.primeFactors, f q N) hf
  beta_reduce at h
  rw [sum_dpt_swap, Nat.factorial_succ] at h
  push_cast at h
  have hr : (r.factorial : ℝ) ≠ 0 := by exact_mod_cast r.factorial_ne_zero
  have hr1 : (r : ℝ) + 1 ≠ 0 := by positivity
  rw [eq_inv_mul_iff_mul_eq₀ hr]
  apply mul_left_cancel₀ hr1
  rw [h]
  ring
theorem sigma2_sqfree {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} (hT : 1 < T) {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) :
    ∑ N ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter Squarefree, ∑ x ∈ fib ⌊T ^ s⌋₊ N,
        ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N) =
      Real.log T * ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
        ((Real.log T)⁻¹ ^ (r + 1) * msum (r + 1) (pairT2 KA KC r) (T ^ s) T) := by
  set X := ⌊T ^ s⌋₊ with hX
  set f : ℕ → ℕ → ℝ := fun q N => Real.log q * ((a N * c (N / q) + a (N / q) * c N) / N) with hf
  have hne : ∀ N, ∑ q ∈ N.primeFactors, f q N ≠ 0 → a N ≠ 0 ∨ c N ≠ 0 := by
    intro N hN
    obtain ⟨q, -, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hN
    have h1 := (div_ne_zero_iff.mp (right_ne_zero_of_mul hq)).1
    by_contra h
    simp only [not_or, not_not] at h
    apply h1
    rw [h.1, h.2]
    ring
  have h1 : ∑ N ∈ (Finset.Icc 1 X).filter Squarefree, ∑ x ∈ fib X N,
        ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N) =
      ∑ N ∈ (Finset.Icc 1 X).filter Squarefree, ∑ q ∈ N.primeFactors, f q N := by
    refine Finset.sum_congr rfl fun N hN => ?_
    obtain ⟨hN1, hN2⟩ := Finset.mem_filter.mp hN
    rw [Finset.mem_Icc] at hN1
    exact fib_sqfree_sum X N hN1.1 hN1.2 hN2 (fun m => (a N * c m + a m * c N) / N)
  rw [h1, sum_split_card _ (fun N => ∑ q ∈ N.primeFactors, f q N) (M + 1) (fun N _ hN => (hne N hN).elim
    (fun h => Nat.lt_succ_of_lt (hA.k1 N h)) (fun h => Nat.lt_succ_of_lt (hC.k1 N h))),
    Finset.sum_range_succ', Finset.mul_sum]
  have h0 : ∑ N ∈ ((Finset.Icc 1 X).filter Squarefree).filter (fun n => n.primeFactors.card = 0),
      ∑ q ∈ N.primeFactors, f q N = 0 := by
    refine Finset.sum_eq_zero fun N hN => ?_
    have h2 := (Finset.mem_filter.mp hN).2
    rw [Finset.card_eq_zero] at h2
    rw [h2, Finset.sum_empty]
  rw [h0, add_zero]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.filter_filter, sum_sqfree_marked r X (T ^ s) le_rfl f (fun w _ hw => (hne _ hw).elim
    (fun h => (hA.supp _ h).2) (fun h => (hC.supp _ h).2)), msum]
  have key : ∑ w ∈ distinctPrimeTuples (r + 1) (T ^ s), f (w (Fin.last r)) (∏ i, w i) =
      Real.log T * ((Real.log T)⁻¹ ^ (r + 1) * ∑ w ∈ distinctPrimeTuples (r + 1) (T ^ s),
        (∏ i, Real.log (w i) / w i) * pairT2 KA KC r (fun i => un T (w i))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w hw => ?_
    have hmem := mem_dpt.mp hw
    have hpr : ∀ i, (w i).Prime := fun i => (hmem.1 i).2
    have hinj0 : Function.Injective (fun i : Fin r => w (Fin.castSucc i)) :=
      hmem.2.comp (Fin.castSucc_injective r)
    have hpr0 : ∀ i : Fin r, (w (Fin.castSucc i)).Prime := fun i => hpr _
    have hdiv : (∏ i, w i) / w (Fin.last r) = ∏ i : Fin r, w (Fin.castSucc i) := by
      rw [Fin.prod_univ_castSucc]
      exact Nat.mul_div_cancel _ (hpr _).pos
    have eA1 := hA.k3 (r + 1) w hmem.2 hpr
    have eC1 := hC.k3 (r + 1) w hmem.2 hpr
    have eA0 : a (∏ i : Fin r, w (Fin.castSucc i)) = (∏ i : Fin r, un T (w (Fin.castSucc i))) *
        KA.f r (fun i => un T (w (Fin.castSucc i))) := hA.k3 r _ hinj0 hpr0
    have eC0 : c (∏ i : Fin r, w (Fin.castSucc i)) = (∏ i : Fin r, un T (w (Fin.castSucc i))) *
        KC.f r (fun i => un T (w (Fin.castSucc i))) := hC.k3 r _ hinj0 hpr0
    simp only [hf]
    rw [hdiv, eA1, eC1, eA0, eC0, term2_eq T hT w hpr]
    rfl
  rw [key]
  ring
theorem sigma1_nonsq {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} (hT : 1 < T) (hs : s ≤ 1) {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) {B : ℝ}
    (hB : ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T) :
    |∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), a n * c n / n| ≤
      CC * (CA * (B / Real.log T)) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n * c n / n| ≤
        ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), CC * (|a n| / n) := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [abs_div, abs_mul, Nat.abs_cast]
        calc |a n| * |c n| / n ≤ |a n| * CC / n :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hC.abs_le hT hs n) (abs_nonneg _))
                (Nat.cast_nonneg n)
          _ = CC * (|a n| / n) := by ring
    _ = CC * ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), |a n| / n := by
        rw [Finset.mul_sum]
    _ ≤ CC * (CA * (B / Real.log T)) := mul_le_mul_of_nonneg_left (hA.nonsq_le hB) hC.C_nonneg
theorem sigma2_nonsq {KA KC : Kern} {s : ℝ} {M : ℕ} {CA CC T : ℝ} (hT : 1 < T) (hs : s ≤ 1) {a c : ℕ → ℝ}
    (hA : CoefHyp KA s M CA T a) (hC : CoefHyp KC s M CC T c) {B : ℝ}
    (hB : ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T) :
    |∑ N ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n), ∑ x ∈ fib ⌊T ^ s⌋₊ N,
        ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)| ≤
      Real.log T * (CC * (CA * (B / Real.log T)) + CA * (CC * (B / Real.log T))) := by
  set X := ⌊T ^ s⌋₊ with hX
  have hL : 0 ≤ Real.log T := (Real.log_pos hT).le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hN : ∀ N ∈ (Finset.Icc 1 X).filter (fun n => ¬ Squarefree n),
      |∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)| ≤
        Real.log T * (CC * (|a N| / N) + CA * (|c N| / N)) := by
    intro N hN
    have hN1 := Finset.mem_Icc.mp (Finset.mem_filter.mp hN).1
    have hNT : (N : ℝ) ≤ T := (Nat.cast_le.mpr hN1.2).trans (floor_rpow_le hT.le hs)
    have hG0 : 0 ≤ CC * (|a N| / N) + CA * (|c N| / N) := by
      have := hA.C_nonneg
      have := hC.C_nonneg
      positivity
    calc |∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)|
        ≤ ∑ x ∈ fib X N, |ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1 * (CC * (|a N| / N) + CA * (|c N| / N)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul, abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
          refine mul_le_mul_of_nonneg_left ?_ ArithmeticFunction.vonMangoldt_nonneg
          rw [abs_div, Nat.abs_cast]
          have h1 : |a N * c x.2 + a x.2 * c N| ≤ CC * |a N| + CA * |c N| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul]
            have := hC.abs_le hT hs x.2
            have := hA.abs_le hT hs x.2
            nlinarith [abs_nonneg (a N), abs_nonneg (c N), abs_nonneg (c x.2), abs_nonneg (a x.2)]
          calc |a N * c x.2 + a x.2 * c N| / N ≤ (CC * |a N| + CA * |c N|) / N :=
                div_le_div_of_nonneg_right h1 (Nat.cast_nonneg N)
            _ = CC * (|a N| / N) + CA * (|c N| / N) := by ring
      _ = (∑ x ∈ fib X N, ArithmeticFunction.vonMangoldt x.1) * (CC * (|a N| / N) + CA * (|c N| / N)) := by
          rw [Finset.sum_mul]
      _ ≤ Real.log N * (CC * (|a N| / N) + CA * (|c N| / N)) :=
          mul_le_mul_of_nonneg_right (fib_vonMangoldt_le X N hN1.1) hG0
      _ ≤ Real.log T * (CC * (|a N| / N) + CA * (|c N| / N)) := by
          refine mul_le_mul_of_nonneg_right (Real.log_le_log (by exact_mod_cast hN1.1) hNT) hG0
  refine (Finset.sum_le_sum hN).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hL
  · exact mul_le_mul_of_nonneg_left (hA.nonsq_le hB) hC.C_nonneg
  · exact mul_le_mul_of_nonneg_left (hC.nonsq_le hB) hA.C_nonneg
def S1 (a c : ℕ → ℝ) (X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X, a n * c n / n
def S2 (a c : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X,
    ArithmeticFunction.vonMangoldt l / (l * n) * (a (l * n) * c n + a n * c (l * n))
theorem S2_regroup {X : ℕ} {a c : ℕ → ℝ} (ha : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X)
    (hc : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    S2 a c X = ∑ N ∈ Finset.Icc 1 X, ∑ x ∈ fib X N,
      ArithmeticFunction.vonMangoldt x.1 * ((a N * c x.2 + a x.2 * c N) / N) := by
  rw [S2, sum_regroup]
  · refine Finset.sum_congr rfl fun N _ => Finset.sum_congr rfl fun x hx => ?_
    have hx' := (mem_fib.mp hx).2
    rw [← hx']
    push_cast
    ring
  · intro l n h
    have h1 := right_ne_zero_of_mul h
    by_cases hal : a (l * n) = 0
    · have hcl : c (l * n) ≠ 0 := by
        intro hcl
        apply h1
        rw [hal, hcl]
        ring
      exact hc _ hcl
    · exact ha _ hal
theorem tendsto_B_div_log (B : ℝ) : Tendsto (fun T => B / Real.log T) atTop (nhds 0) :=
  tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
theorem sigma_limits {KA KC : Kern} (hKA : KA.Regular) (hKC : KC.Regular) {s : ℝ} (hs1 : s ≤ 1)
    (hlA : KA.LenLE s) (hlC : KC.LenLE s) (M : ℕ) (a c : ℝ → ℕ → ℝ) (CA CC : ℝ)
    (hA : ∀ᶠ T in atTop, CoefHyp KA s M CA T (a T)) (hC : ∀ᶠ T in atTop, CoefHyp KC s M CC T (c T)) :
    Tendsto (fun T => S1 (a T) (c T) ⌊T ^ s⌋₊) atTop
        (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 KA KC r u)) ∧
      Tendsto (fun T => S2 (a T) (c T) ⌊T ^ s⌋₊ / Real.log T) atTop
        (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
          ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 KA KC r w)) := by
  obtain ⟨B, hB⟩ := flat_sum_nonsq
  have hBT : ∀ᶠ T : ℝ in atTop, ∑ n ∈ (Finset.Icc 1 ⌊T ^ s⌋₊).filter (fun n => ¬ Squarefree n),
      (∏ p ∈ n.primeFactors, un T p) / n ≤ B / Real.log T := by
    filter_upwards [eventually_ge_atTop 2] with T hT
    exact hB T hT _ (floor_rpow_le (by linarith) hs1)
  have hK := tendsto_B_div_log B
  constructor
  · set main : ℝ → ℝ := fun T => ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
      ((Real.log T)⁻¹ ^ r * msum r (pairT1 KA KC r) (T ^ s) T) with hmain
    have h1 : Tendsto main atTop (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
        ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 KA KC r u)) :=
      tendsto_finsetSum _ fun r _ => (mertens_all r _ (fnRegular_pairT1 hKA hKC r) s
        (pairT1_supp hKA hlA r)).const_mul _
    have h2 : Tendsto (fun T => S1 (a T) (c T) ⌊T ^ s⌋₊ - main T) atTop (nhds 0) := by
      refine squeeze_zero_norm' ?_ (by simpa using (hK.const_mul CA).const_mul CC)
      filter_upwards [hA, hC, hBT, eventually_gt_atTop 1] with T hAT hCT hBT hT
      rw [Real.norm_eq_abs, S1, ← Finset.sum_filter_add_sum_filter_not _ Squarefree, sigma1_sqfree hAT hCT,
        add_sub_cancel_left]
      exact sigma1_nonsq hT hs1 hAT hCT hBT
    simpa using h1.add h2
  · set main : ℝ → ℝ := fun T => ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
      ((Real.log T)⁻¹ ^ (r + 1) * msum (r + 1) (pairT2 KA KC r) (T ^ s) T) with hmain
    have h1 : Tendsto main atTop (nhds (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ *
        ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 KA KC r w)) :=
      tendsto_finsetSum _ fun r _ => (mertens_all (r + 1) _ (fnRegular_pairT2 hKA hKC r) s
        (pairT2_supp hKA hKC hlA hlC r)).const_mul _
    have h2 : Tendsto (fun T => S2 (a T) (c T) ⌊T ^ s⌋₊ / Real.log T - main T) atTop (nhds 0) := by
      have hbd : Tendsto (fun T => CC * (CA * (B / Real.log T)) + CA * (CC * (B / Real.log T))) atTop
          (nhds 0) := by
        simpa using ((hK.const_mul CA).const_mul CC).add ((hK.const_mul CC).const_mul CA)
      refine squeeze_zero_norm' ?_ hbd
      filter_upwards [hA, hC, hBT, eventually_gt_atTop 1] with T hAT hCT hBT hT
      have hL : 0 < Real.log T := Real.log_pos hT
      rw [S2_regroup hAT.supp hCT.supp, ← Finset.sum_filter_add_sum_filter_not _ Squarefree,
        sigma2_sqfree hT hAT hCT, add_div, mul_div_cancel_left₀ _ hL.ne', add_sub_cancel_left, Real.norm_eq_abs,
        abs_div, abs_of_pos hL, div_le_iff₀ hL, mul_comm _ (Real.log T)]
      exact sigma2_nonsq hT hs1 hAT hCT hBT
    simpa using h1.add h2
theorem pairing_eq_sum {KA : Kern} (KC : Kern) {R M : ℕ} (hRM : R < M) (hdeg : ∀ r, R < r → ∀ u, KA.f r u = 0) :
    pairing KA KC =
      (∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 KA KC r u) -
        ∑ r ∈ Finset.range M, (r.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 KA KC r w := by
  rw [pairing, tsum_eq_sum (s := Finset.range M) (fun r hr => pairTerm_eq_zero_of_deg KC hdeg
    (by rw [Finset.mem_range] at hr; omega)), ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [pairTerm, mul_sub]
open scoped Real in
theorem assemble (kap P1 P2 K : ℝ) (S1' S2' : ℝ → ℝ) (h1 : Tendsto S1' atTop (nhds P1))
    (h2 : Tendsto (fun T => S2' T / Real.log T) atTop (nhds P2)) :
    ∀ ε > 0, ∀ᶠ T in atTop, ∀ v : ℝ,
      |v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)| ≤ K * T →
      |v - kap * (P1 - P2) * TMA.Dsc T| ≤ ε * TMA.Dsc T := by
  intro ε hε
  have hq : Tendsto (fun T => Real.log (T / (2 * π)) / Real.log T) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_B_div_log (Real.log (2 * π)))
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_gt_atTop 1] with T hT
    rw [Real.log_div (by linarith) (by positivity), sub_div, div_self (Real.log_pos hT).ne']
  have he : Tendsto (fun T => Real.log (T / (2 * π)) / Real.log T * S1' T - S2' T / Real.log T) atTop
      (nhds (P1 - P2)) := by
    simpa using (hq.mul h1).sub h2
  have hε1 : 0 < ε / (2 * (|kap| + 1)) := by positivity
  have hε2 : 0 < ε / (4 * π) := by positivity
  filter_upwards [(Metric.tendsto_nhds.mp he) _ hε1, (Metric.tendsto_nhds.mp (tendsto_B_div_log K)) _ hε2,
    eventually_gt_atTop 1] with T hT1 hT2 hT v hv
  have hL : 0 < Real.log T := Real.log_pos hT
  have hT0 : 0 < T := by linarith
  have hDsc : TMA.Dsc T = T * Real.log T / (2 * π) := rfl
  have hDpos : 0 < TMA.Dsc T := by rw [hDsc]; positivity
  set e := Real.log (T / (2 * π)) / Real.log T * S1' T - S2' T / Real.log T with he_def
  have hsplit : v - kap * (P1 - P2) * TMA.Dsc T =
      (v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)) +
        kap * TMA.Dsc T * (e - (P1 - P2)) := by
    rw [hDsc, he_def]
    field_simp
    ring
  rw [Real.dist_eq] at hT1 hT2
  rw [sub_zero] at hT2
  have hb1 : K * T ≤ ε / 2 * TMA.Dsc T := by
    have h3 : K / Real.log T < ε / (4 * π) := (abs_lt.mp hT2).2
    rw [div_lt_iff₀ hL] at h3
    calc K * T ≤ ε / (4 * π) * Real.log T * T := mul_le_mul_of_nonneg_right h3.le hT0.le
      _ = ε / 2 * TMA.Dsc T := by rw [hDsc]; field_simp; ring
  have hb2 : |kap * TMA.Dsc T * (e - (P1 - P2))| ≤ ε / 2 * TMA.Dsc T := by
    rw [abs_mul, abs_mul, abs_of_pos hDpos]
    calc |kap| * TMA.Dsc T * |e - (P1 - P2)| ≤ |kap| * TMA.Dsc T * (ε / (2 * (|kap| + 1))) :=
          mul_le_mul_of_nonneg_left hT1.le (by positivity)
      _ = (|kap| / (|kap| + 1)) * (ε / 2 * TMA.Dsc T) := by field_simp
      _ ≤ 1 * (ε / 2 * TMA.Dsc T) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          rw [div_le_one (by positivity)]
          linarith
      _ = ε / 2 * TMA.Dsc T := one_mul _
  rw [hsplit]
  calc |(v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)) +
        kap * TMA.Dsc T * (e - (P1 - P2))|
      ≤ |v - kap * (T / (2 * π)) * (Real.log (T / (2 * π)) * S1' T - S2' T)| +
        |kap * TMA.Dsc T * (e - (P1 - P2))| := abs_add_le _ _
    _ ≤ ε / 2 * TMA.Dsc T + ε / 2 * TMA.Dsc T := add_le_add (hv.trans hb1) hb2
    _ = ε * TMA.Dsc T := by ring
theorem momentLimit_congr_ev {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {c : ℝ} (hf : MomentLimit w f c)
    (h : ∀ᶠ T in atTop, ∀ z, f T z = g T z) : MomentLimit w g c := by
  intro ε hε
  filter_upwards [hf ε hε, h] with T ⟨v, hv, hb⟩ hT
  exact ⟨v, by simpa only [hT] using hv, hb⟩
theorem momentLimit_of_coef (w : TMA.HeightWeight) {KA KC : Kern} (hKA : KA.Regular) (hKC : KC.Regular)
    {s : ℝ} (hs1 : s ≤ 1) (hlA : KA.LenLE s) (hlC : KC.LenLE s) {R M : ℕ} (hRM : R < M)
    (hdeg : ∀ r, R < r → ∀ u, KA.f r u = 0) (a c : ℝ → ℕ → ℝ) (CA CC : ℝ)
    (hA : ∀ᶠ T in atTop, CoefHyp KA s M CA T (a T)) (hC : ∀ᶠ T in atTop, CoefHyp KC s M CC T (c T))
    (hMV : ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ a c : ℕ → ℝ,
      (∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) → (∀ n, c n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) →
      ∃ v : ℝ,
        HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          ((∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
            star (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) v ∧
        |v - w.kap1 * (T / (2 * Real.pi)) *
            (Real.log (T / (2 * Real.pi)) * S1 a c ⌊T ^ s⌋₊ - S2 a c ⌊T ^ s⌋₊)| ≤
          D * T * (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n ^ 2 + c n ^ 2) / n)) :
    MomentLimit w (fun T z => ((∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a T n : ℂ) * (n : ℂ) ^ (-z)) *
      star (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (c T n : ℂ) * (n : ℂ) ^ (-z))).re) (pairing KA KC) := by
  obtain ⟨D, hD0, hD⟩ := hMV
  obtain ⟨h1, h2⟩ := sigma_limits hKA hKC hs1 hlA hlC M a c CA CC hA hC
  obtain ⟨B, hB⟩ := flat_sum
  rw [pairing_eq_sum KC hRM hdeg]
  intro ε hε
  filter_upwards [hD, assemble w.kap1 _ _ (D * (CA * (CA * B) + CC * (CC * B))) _ _ h1 h2 ε hε, hA, hC,
    eventually_ge_atTop 2] with T hDT hasT hAT hCT hT
  have hT1 : (1 : ℝ) < T := by linarith
  obtain ⟨v, hv, hvb⟩ := hDT (a T) (c T) (hAT.supp_real hT1.le) (hCT.supp_real hT1.le)
  refine ⟨v, hv, hasT v (hvb.trans ?_)⟩
  have hBT := hB T hT _ (floor_rpow_le hT1.le hs1)
  have hE : ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a T n ^ 2 + c T n ^ 2) / n ≤ CA * (CA * B) + CC * (CC * B) := by
    simp only [add_div, Finset.sum_add_distrib]
    exact add_le_add (hAT.sq_sum_le hT1 hs1 hBT) (hCT.sq_sum_le hT1 hs1 hBT)
  calc D * T * ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a T n ^ 2 + c T n ^ 2) / n ≤
      D * T * (CA * (CA * B) + CC * (CC * B)) :=
        mul_le_mul_of_nonneg_left hE (mul_nonneg hD0 (by linarith))
    _ = D * (CA * (CA * B) + CC * (CC * B)) * T := by ring
def cut (coef : ℕ → ℝ) (T h : ℝ) (n : ℕ) : ℝ := if n ∈ Finset.Icc 1 ⌊T ^ h⌋₊ then coef n else 0
theorem eval_cut (coef : ℕ → ℝ) {T h s : ℝ} (hT : 1 ≤ T) (hhs : h ≤ s) (z : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (cut coef T h n : ℂ) * (n : ℂ) ^ (-z) =
      ∑ n ∈ Finset.Icc 1 ⌊T ^ h⌋₊, (coef n : ℂ) * (n : ℂ) ^ (-z) := by
  have hsub : Finset.Icc 1 ⌊T ^ h⌋₊ ⊆ Finset.Icc 1 ⌊T ^ s⌋₊ :=
    Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hT hhs))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun n hn => ?_
    rw [cut, if_pos hn]
  · intro n _ hn
    rw [cut, if_neg hn]
    simp
theorem lenLE_mono {K : Kern} {h s : ℝ} (hl : K.LenLE h) (hhs : h ≤ s) : K.LenLE s :=
  fun r u hu => (hl r u hu).trans hhs
theorem k3_injective {K : Kern} (hK : K.Regular) {T : ℝ} (coef : ℕ → ℝ)
    (k3 : ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
      coef (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i)))
    (r : ℕ) (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    coef (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i)) := by
  set σ := Tuple.sort p
  have hmono : StrictMono (p ∘ σ) := (Tuple.monotone_sort p).strictMono_of_injective (hp.comp σ.injective)
  have h := k3 r (p ∘ σ) hmono (fun i => hpr _)
  simp only [Function.comp_apply] at h
  rw [Equiv.prod_comp σ (fun i => p i), Equiv.prod_comp σ (fun i => un T (p i))] at h
  rw [h]
  congr 1
  exact hK.symm r σ (fun i => un T (p i))
theorem coefHyp_of {K : Kern} (hK : K.Regular) {h s : ℝ} (hhs : h ≤ s) (hl : K.LenLE h) {M R : ℕ}
    (hRM : R < M) {C T : ℝ} (hT : 1 < T) (coef : ℕ → ℝ)
    (k1 : ∀ n, coef n ≠ 0 → n.primeFactors.card ≤ R)
    (k2 : ∀ n, |coef n| ≤ C * ∏ p ∈ n.primeFactors, un T p)
    (k3 : ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
      coef (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i))) :
    CoefHyp K s M C T (cut coef T h) := by
  have hC0 : 0 ≤ C := by
    have h1 := k2 1
    rw [Nat.primeFactors_one, Finset.prod_empty, mul_one] at h1
    exact (abs_nonneg _).trans h1
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n => ?_, fun r p hp hpr => ?_⟩
  · unfold cut at hn
    split_ifs at hn with h1
    · rw [Finset.mem_Icc] at h1
      exact ⟨h1.1, h1.2.trans (Nat.floor_le_floor (Real.rpow_le_rpow_of_exponent_le hT.le hhs))⟩
    · exact absurd rfl hn
  · unfold cut at hn
    split_ifs at hn
    · exact lt_of_le_of_lt (k1 n hn) hRM
    · exact absurd rfl hn
  · unfold cut
    split_ifs
    · exact k2 n
    · rw [abs_zero]
      exact mul_nonneg hC0 (prod_un_nonneg hT n)
  · have e := k3_injective hK coef k3 r p hp hpr
    unfold cut
    split_ifs with h1
    · exact e
    ·
      have hL : 0 < Real.log T := Real.log_pos hT
      have hpos := prod_tuple_pos hpr
      have hgt : T ^ h < ((∏ i, p i : ℕ) : ℝ) := by
        rw [Finset.mem_Icc, not_and_or] at h1
        rcases h1 with h1 | h1
        · omega
        · exact Nat.lt_of_floor_lt (not_le.mp h1)
      have hK0 : K.f r (fun i => un T (p i)) = 0 := by
        by_contra hne
        have hsum := hl r _ hne
        have hlog : ∑ i, un T (p i) = Real.log ((∏ i, p i : ℕ) : ℝ) / Real.log T := by
          rw [Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hpr i).ne_zero), Finset.sum_div]
          rfl
        rw [hlog, div_le_iff₀ hL] at hsum
        have h2 : Real.log (T ^ h) < Real.log ((∏ i, p i : ℕ) : ℝ) :=
          Real.log_lt_log (Real.rpow_pos_of_pos (by linarith) h) hgt
        rw [Real.log_rpow (by linarith)] at h2
        linarith
      rw [hK0, mul_zero]
end Distinct67.WPB.MB
end
end Src_Distinct67_WPB_MeanB
section Src_Distinct67_WPB_WordKernel
open MeasureTheory Filter
open scoped BigOperators
noncomputable section
namespace Distinct67.WPB
theorem regular_dilate {K : Kern} (hK : K.Regular) {ψ : ℝ} (hψ : 0 < ψ) : (K.dilate ψ).Regular where
  deg := by
    obtain ⟨R, hR⟩ := hK.deg
    exact ⟨R, fun r hr u => by simp [Kern.dilate, hR r hr]⟩
  reg r := by
    have hreg := hK.reg r
    have hdiv : (fun u : Fin r → ℝ => fun i => u i / ψ) = fun u => ψ⁻¹ • u := by
      funext u i; simp [div_eq_inv_mul]
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact measurable_const.mul (hreg.meas.comp (Measurable.of_eval fun i => by fun_prop))
    · obtain ⟨C, hC⟩ := hreg.bdd
      exact ⟨|ψ⁻¹ ^ r| * C, fun u => by
        simp only [Kern.dilate, abs_mul]
        exact mul_le_mul_of_nonneg_left (hC _) (abs_nonneg _)⟩
    · obtain ⟨R, hR⟩ := hreg.supp
      refine ⟨ψ * R, fun u hu i => ?_⟩
      have h1 : K.f r (fun i => u i / ψ) ≠ 0 := fun h => hu (by simp [Kern.dilate, h])
      obtain ⟨h2, h3⟩ := hR _ h1 i
      have e : u i = ψ * (u i / ψ) := by field_simp
      rw [e]
      exact ⟨mul_nonneg hψ.le h2, mul_le_mul_of_nonneg_left h3 hψ.le⟩
    · have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Fin r → ℝ))
        (inv_ne_zero hψ.ne')).ae hreg.ae_cont
      filter_upwards [hq] with u hu
      have hc : ContinuousAt (fun u : Fin r → ℝ => ψ⁻¹ • u) u := (continuous_const_smul _).continuousAt
      have : (fun u : Fin r → ℝ => (K.dilate ψ).f r u) = fun u => ψ⁻¹ ^ r * K.f r (ψ⁻¹ • u) := by
        funext u
        have e := congrFun hdiv u
        simp only [Kern.dilate]
        rw [e]
      show ContinuousAt (fun u => (K.dilate ψ).f r u) u
      rw [this]
      exact continuousAt_const.mul (hu.comp hc)
  symm r σ u := by
    simp only [Kern.dilate]
    congr 1
    exact hK.symm r σ (fun i => u i / ψ)
end Distinct67.WPB
namespace Distinct67.WPB.WK
theorem primeFactors_tuple {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime) :
    (∏ i, p i).primeFactors = Finset.univ.image p := by
  classical
  have e : ∏ i, p i = ∏ x ∈ Finset.univ.image p, x := by
    rw [Finset.prod_image (fun a _ b _ h => hp h)]
  rw [e]
  exact Nat.primeFactors_prod fun q hq => by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hq
    exact hpr i
theorem prod_tuple_ne_zero {r : ℕ} (p : Fin r → ℕ) (hpr : ∀ i, (p i).Prime) : ∏ i, p i ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ => (hpr i).ne_zero
theorem card_eq_of_prod_eq {r d : ℕ} (p : Fin r → ℕ) (hp : StrictMono p) (hpr : ∀ i, (p i).Prime)
    (q : Fin d → ℕ) (hq : StrictMono q) (hqr : ∀ i, (q i).Prime) (h : ∏ i, q i = ∏ i, p i) : d = r := by
  classical
  have h1 := congrArg Finset.card (primeFactors_tuple q hq.injective hqr)
  have h2 := congrArg Finset.card (primeFactors_tuple p hp.injective hpr)
  rw [Finset.card_image_of_injective _ hq.injective, Finset.card_univ, Fintype.card_fin] at h1
  rw [Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin] at h2
  rw [← h1, ← h2, h]
theorem eq_of_prod_eq {r : ℕ} (p q : Fin r → ℕ) (hp : StrictMono p) (hpr : ∀ i, (p i).Prime)
    (hq : StrictMono q) (hqr : ∀ i, (q i).Prime) (h : ∏ i, q i = ∏ i, p i) : q = p := by
  classical
  set s := (∏ i, p i).primeFactors
  have hs : s = Finset.univ.image p := primeFactors_tuple p hp.injective hpr
  have hs' : s = Finset.univ.image q := by
    simp only [s]; rw [← h]; exact primeFactors_tuple q hq.injective hqr
  have hc : s.card = r := by
    rw [hs, Finset.card_image_of_injective _ hp.injective, Finset.card_univ, Fintype.card_fin]
  rw [Finset.orderEmbOfFin_unique hc (f := p)
      (fun x => by rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)) hp,
    Finset.orderEmbOfFin_unique hc (f := q)
      (fun x => by rw [hs']; exact Finset.mem_image_of_mem _ (Finset.mem_univ x)) hq]
theorem prod_orderEmb {M : Type*} [CommMonoid M] {r : ℕ} (S : Finset (Fin r)) (g : Fin r → M) :
    ∏ j : Fin S.card, g (S.orderEmbOfFin rfl j) = ∏ i ∈ S, g i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.prod_map]
  rfl
theorem sum_orderEmb {M : Type*} [AddCommMonoid M] {r : ℕ} (S : Finset (Fin r)) (g : Fin r → M) :
    ∑ j : Fin S.card, g (S.orderEmbOfFin rfl j) = ∑ i ∈ S, g i := by
  conv_rhs => rw [← Finset.map_orderEmbOfFin_univ S rfl]
  rw [Finset.sum_map]
  rfl
theorem dvd_prod_iff {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (S : Finset (Fin r)) (i : Fin r) : p i ∣ ∏ j ∈ S, p j ↔ i ∈ S := by
  constructor
  · intro h
    obtain ⟨j, hj, hdvd⟩ := ((Nat.prime_iff.mp (hpr i)).dvd_finsetProd_iff p).mp h
    have := (Nat.prime_dvd_prime_iff_eq (hpr i) (hpr j)).mp hdvd
    rwa [hp this]
  · intro h
    exact Finset.dvd_prod_of_mem p h
theorem sum_divisorsAntidiagonal_tuple {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p)
    (hpr : ∀ i, (p i).Prime) (F : ℕ → ℕ → ℝ) :
    ∑ x ∈ (∏ i, p i).divisorsAntidiagonal, F x.1 x.2 =
      ∑ S : Finset (Fin r), F (∏ i ∈ S, p i) (∏ i ∈ Sᶜ, p i) := by
  classical
  have hn := prod_tuple_ne_zero p hpr
  symm
  refine Finset.sum_nbij' (fun S => (∏ i ∈ S, p i, ∏ i ∈ Sᶜ, p i))
    (fun x => Finset.univ.filter (fun i => p i ∣ x.1)) ?_ ?_ ?_ ?_ ?_
  · intro S _
    rw [Nat.mem_divisorsAntidiagonal]
    exact ⟨Finset.prod_mul_prod_compl S p, hn⟩
  · intro _ _; exact Finset.mem_univ _
  · intro S _
    ext i
    simp [dvd_prod_iff p hp hpr]
  · intro x hx
    rw [Nat.mem_divisorsAntidiagonal] at hx
    obtain ⟨hxy, -⟩ := hx
    set S := Finset.univ.filter (fun i => p i ∣ x.1)
    have h1 : ∏ i ∈ S, p i ∣ x.1 := by
      rw [show ∏ i ∈ S, p i = ∏ a ∈ S.image p, a from
        (Finset.prod_image (f := fun a : ℕ => a) (fun a _ b _ h => hp h)).symm]
      refine Finset.prod_primes_dvd _ (fun a ha => ?_) (fun a ha => ?_)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact Nat.prime_iff.mp (hpr i)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        exact (Finset.mem_filter.mp hi).2
    have h2 : ∏ i ∈ Sᶜ, p i ∣ x.2 := by
      rw [show ∏ i ∈ Sᶜ, p i = ∏ a ∈ Sᶜ.image p, a from
        (Finset.prod_image (f := fun a : ℕ => a) (fun a _ b _ h => hp h)).symm]
      refine Finset.prod_primes_dvd _ (fun a ha => ?_) (fun a ha => ?_)
      · obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp ha
        exact Nat.prime_iff.mp (hpr i)
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
        have hi' : ¬ p i ∣ x.1 := by simpa [S] using hi
        have hdvd : p i ∣ x.1 * x.2 := by
          rw [hxy]; exact Finset.dvd_prod_of_mem p (Finset.mem_univ i)
        exact ((Nat.Prime.dvd_mul (hpr i)).mp hdvd).resolve_left hi'
    obtain ⟨c, hc⟩ := h1
    obtain ⟨d, hd⟩ := h2
    have hprod : (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) ≠ 0 := by
      rw [Finset.prod_mul_prod_compl]; exact hn
    have hcd : c * d = 1 := by
      have : (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * (c * d) = (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * 1 := by
        calc (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * (c * d)
              = ((∏ i ∈ S, p i) * c) * ((∏ i ∈ Sᶜ, p i) * d) := by ring
          _ = x.1 * x.2 := by rw [← hc, ← hd]
          _ = (∏ i ∈ S, p i) * (∏ i ∈ Sᶜ, p i) * 1 := by rw [hxy, mul_one, Finset.prod_mul_prod_compl]
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hprod) this
    have hc1 : c = 1 := Nat.eq_one_of_mul_eq_one_right hcd
    have hd1 : d = 1 := Nat.eq_one_of_mul_eq_one_left hcd
    ext
    · simp [hc, hc1]
    · simp [hd, hd1]
  · intro S _; rfl
theorem word_kern_cons (L : Letter) (W : Word) : Word.kern (L ::ₘ W) = L.kern * W.kern := by
  simp [Word.kern]
theorem word_kern_zero : Word.kern 0 = 1 := by simp [Word.kern]
theorem word_len_cons (L : Letter) (W : Word) : Word.len (L ::ₘ W) = L.len + W.len := by
  simp [Word.len]
theorem word_len_zero : Word.len 0 = 0 := by simp [Word.len]
theorem single_f_ne {d r : ℕ} (F : (Fin d → ℝ) → ℝ) (h : r ≠ d) (u : Fin r → ℝ) :
    (Kern.single d F).f r u = 0 := by
  simp [Kern.single, h]
theorem single_f_self {d : ℕ} (F : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : (Kern.single d F).f d u = F u := by
  simp [Kern.single]
theorem letter_kern_deg (L : Letter) : ∀ r, letterDeg L < r → ∀ u, L.kern.f r u = 0 := by
  intro r hr u
  cases L with
  | J σ h =>
    simp only [letterDeg] at hr
    simp only [Letter.kern]
    exact single_f_ne _ (by omega) u
  | A d K h =>
    simp only [letterDeg] at hr
    simp only [Letter.kern]
    exact single_f_ne _ (by omega) u
theorem kern_deg (W : Word) : ∀ r, wordDeg W < r → ∀ u, W.kern.f r u = 0 := by
  induction W using Multiset.induction_on with
  | empty =>
    intro r hr u
    rw [word_kern_zero, Kern.one_f, if_neg (by simp at hr; omega)]
  | cons L W ih =>
    intro r hr u
    rw [wordDeg_cons] at hr
    rw [word_kern_cons, Kern.mul_f]
    refine Finset.sum_eq_zero fun S _ => ?_
    have h := Finset.card_add_card_compl S
    rw [Fintype.card_fin] at h
    by_cases hS : letterDeg L < S.card
    · rw [letter_kern_deg L _ hS, zero_mul]
    · rw [ih _ (by omega), mul_zero]
theorem restrict_sum {r : ℕ} (u : Fin r → ℝ) (S : Finset (Fin r)) :
    ∑ j, Kern.restrict u S j = ∑ i ∈ S, u i :=
  sum_orderEmb S u
theorem lenLE_mul {K L : Kern} {a b : ℝ} (hK : K.LenLE a) (hL : L.LenLE b) : (K * L).LenLE (a + b) := by
  intro r u hu
  rw [Kern.mul_f] at hu
  obtain ⟨S, -, hS⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have h1 := hK _ _ (left_ne_zero_of_mul hS)
  have h2 := hL _ _ (right_ne_zero_of_mul hS)
  rw [restrict_sum] at h1 h2
  rw [← Finset.sum_add_sum_compl S u]
  linarith
theorem lenLE_one : (1 : Kern).LenLE 0 := by
  intro r u hu
  rw [Kern.one_f] at hu
  split_ifs at hu with h
  · subst h; exact le_of_eq (Fin.sum_univ_zero _)
  · exact absurd rfl hu
theorem lenLE_dilate {K : Kern} {h ψ : ℝ} (hK : K.LenLE h) (hψ : 0 < ψ) : (K.dilate ψ).LenLE (ψ * h) := by
  intro r u hu
  have h0 : K.f r (fun i => u i / ψ) ≠ 0 := fun h0 => hu (by simp [Kern.dilate, h0])
  have := hK _ _ h0
  rw [← Finset.sum_div, div_le_iff₀ hψ] at this
  linarith
theorem letter_lenLE {L : Letter} (hL : L.Regular) : L.kern.LenLE L.len := by
  intro r u hu
  cases L with
  | J σ h =>
    simp only [Letter.kern] at hu
    obtain ⟨-, -, -, hs⟩ := hL
    by_cases hr : r = 1
    · subst hr
      rw [single_f_self] at hu
      simpa [Letter.len] using (hs _ hu).2
    · exact absurd (single_f_ne _ hr u) hu
  | A d K h =>
    simp only [Letter.kern] at hu
    obtain ⟨-, -, -, -, -, hs⟩ := hL
    by_cases hr : r = d
    · subst hr
      rw [single_f_self] at hu
      simpa [Letter.len] using (hs _ hu).2
    · exact absurd (single_f_ne _ hr u) hu
theorem word_lenLE (W : Word) (hW : W.Regular) : W.kern.LenLE W.len := by
  induction W using Multiset.induction_on with
  | empty => rw [word_kern_zero, word_len_zero]; exact lenLE_one
  | cons L W ih =>
    rw [word_kern_cons, word_len_cons]
    exact lenLE_mul (letter_lenLE (hW L (Multiset.mem_cons_self L W)))
      (ih fun L' hL' => hW L' (Multiset.mem_cons_of_mem hL'))
theorem mem_primeTuples {d : ℕ} {X : ℝ} {q : Fin d → ℕ} :
    q ∈ primeTuples d X ↔ (∀ i, (q i).Prime) ∧ StrictMono q ∧ ((∏ i, q i : ℕ) : ℝ) ≤ X := by
  unfold primeTuples
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨fun i => (Finset.mem_filter.mp (h1 i)).2, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨fun i => Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(h1 i).one_lt.le, ?_⟩, h1 i⟩, h2, h3⟩
    have hle : q i ≤ ∏ j, q j :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (prod_tuple_ne_zero q h1)) (Finset.dvd_prod_of_mem q (Finset.mem_univ i))
    exact Nat.le_floor ((Nat.cast_le.mpr hle).trans h3)
theorem vonMangoldt_tuple {r : ℕ} (p : Fin r → ℕ) (hp : Function.Injective p) (hpr : ∀ i, (p i).Prime)
    (hr : r ≠ 1) : ArithmeticFunction.vonMangoldt (∏ i, p i) = 0 := by
  rw [ArithmeticFunction.vonMangoldt_eq_zero_iff, isPrimePow_iff_card_primeFactors_eq_one,
    primeFactors_tuple p hp hpr, Finset.card_image_of_injective _ hp, Finset.card_univ, Fintype.card_fin]
  exact hr
theorem sum_un {r : ℕ} (T : ℝ) (p : Fin r → ℕ) (hpr : ∀ i, (p i).Prime) :
    ∑ i, un T (p i) = Real.log ((∏ i, p i : ℕ) : ℝ) / Real.log T := by
  simp only [un]
  rw [← Finset.sum_div, Nat.cast_prod, Real.log_prod (fun i _ => by exact_mod_cast (hpr i).ne_zero)]
theorem lt_un {T ψ h : ℝ} (hT : 1 < T) {n : ℕ} (hn : T ^ (ψ * h) < (n : ℝ)) : ψ * h < un T n := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT
  have hX : 0 < T ^ (ψ * h) := Real.rpow_pos_of_pos hT0 _
  have h1 := Real.log_lt_log hX hn
  rw [Real.log_rpow hT0] at h1
  unfold un
  rw [lt_div_iff₀ hlogT]
  exact h1
theorem letter_k3 (ψ : ℝ) (hψ : 0 < ψ) (L : Letter) (hL : L.Regular) (T : ℝ) (hT : 1 < T) (r : ℕ)
    (p : Fin r → ℕ) (hp : StrictMono p) (hpr : ∀ i, (p i).Prime) :
    letterAF ψ T L (∏ i, p i) = (∏ i, un T (p i)) * (L.kern.dilate ψ).f r (fun i => un T (p i)) := by
  have hT0 : 0 < T := by linarith
  have hlogT : 0 < Real.log T := Real.log_pos hT
  cases L with
  | J σ h =>
    obtain ⟨-, -, -, hs⟩ := hL
    simp only [letterAF_apply, letterCoef, Letter.kern, Kern.dilate]
    by_cases hr : r = 1
    · subst hr
      rw [single_f_self]
      simp only [Fin.prod_univ_one]
      rw [ArithmeticFunction.vonMangoldt_apply_prime (hpr 0)]
      have hX : 0 ≤ T ^ (ψ * h) := (Real.rpow_pos_of_pos hT0 _).le
      split_ifs with hmem
      · simp only [un]
        ring
      · have hlt : T ^ (ψ * h) < (p 0 : ℝ) := by
          rw [Finset.mem_Icc, not_and_or] at hmem
          rcases hmem with h1 | h1
          · exact absurd (hpr 0).one_lt.le h1
          · exact (Nat.floor_lt hX).mp (not_le.mp h1)
        have h2 := lt_un hT hlt
        have h3 : σ (un T (p 0) / ψ) = 0 := by
          by_contra hne
          have := (hs _ hne).2
          rw [div_le_iff₀ hψ] at this
          linarith
        simp [h3]
    · rw [single_f_ne _ hr, vonMangoldt_tuple p hp.injective hpr hr]
      simp
  | A d K h =>
    obtain ⟨-, -, -, -, -, hs⟩ := hL
    simp only [letterAF_apply, letterCoef, Letter.kern, Kern.dilate]
    by_cases hrd : r = d
    · subst hrd
      rw [single_f_self]
      by_cases hX : ((∏ i, p i : ℕ) : ℝ) ≤ T ^ (ψ * h)
      · have hmem : p ∈ (primeTuples r (T ^ (ψ * h))).filter (fun q => ∏ i, q i = ∏ i, p i) :=
          Finset.mem_filter.mpr ⟨mem_primeTuples.mpr ⟨hpr, hp, hX⟩, rfl⟩
        rw [Finset.sum_eq_single_of_mem p hmem]
        intro q hq hqp
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqr, hqm, -⟩ := mem_primeTuples.mp hq1
        exact absurd (eq_of_prod_eq p q hp hpr hqm hqr hq2) hqp
      · have h0 : K (fun i => un T (p i) / ψ) = 0 := by
          by_contra hne
          have h1 := (hs _ hne).2
          rw [← Finset.sum_div, div_le_iff₀ hψ, sum_un T p hpr] at h1
          have h2 := lt_un (n := ∏ i, p i) hT (not_le.mp hX)
          unfold un at h2
          linarith
        rw [h0, mul_zero, mul_zero]
        refine Finset.sum_eq_zero fun q hq => ?_
        obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
        obtain ⟨hqr, hqm, hq3⟩ := mem_primeTuples.mp hq1
        have := eq_of_prod_eq p q hp hpr hqm hqr hq2
        subst this
        exact absurd hq3 hX
    · rw [single_f_ne _ hrd, mul_zero, mul_zero]
      refine Finset.sum_eq_zero fun q hq => ?_
      obtain ⟨hq1, hq2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hqr, hqm, -⟩ := mem_primeTuples.mp hq1
      exact absurd (card_eq_of_prod_eq p hp hpr q hqm hqr hq2).symm hrd
theorem word_k3 (ψ : ℝ) (hψ : 0 < ψ) (T : ℝ) (hT : 1 < T) (W : Word) (hW : W.Regular) :
    ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
      wordAF ψ T W (∏ i, p i) = (∏ i, un T (p i)) * (W.kern.dilate ψ).f r (fun i => un T (p i)) := by
  induction W using Multiset.induction_on with
  | empty =>
    intro r p hp hpr
    rw [wordAF_zero, ArithmeticFunction.one_apply, word_kern_zero]
    simp only [Kern.dilate, Kern.one_f]
    by_cases hr : r = 0
    · subst hr
      simp only [Fin.prod_univ_zero, pow_zero, ↓reduceIte, mul_one, one_mul]
    · have hne : ∏ i, p i ≠ 1 := by
        intro h1
        have hd : p ⟨0, Nat.pos_of_ne_zero hr⟩ ∣ ∏ i, p i := Finset.dvd_prod_of_mem p (Finset.mem_univ _)
        rw [h1, Nat.dvd_one] at hd
        exact (hpr _).ne_one hd
      simp only [if_neg hne, if_neg hr, mul_zero, zero_mul]
  | cons L W ih =>
    intro r p hp hpr
    have hL : L.Regular := hW L (Multiset.mem_cons_self L W)
    have hW' : Word.Regular W := fun L' hL' => hW L' (Multiset.mem_cons_of_mem hL')
    rw [wordAF_cons, ArithmeticFunction.mul_apply,
      sum_divisorsAntidiagonal_tuple p hp.injective hpr (fun x y => letterAF ψ T L x * wordAF ψ T W y),
      word_kern_cons, Kern.dilate_mul, Kern.mul_f, Finset.mul_sum]
    refine Finset.sum_congr rfl fun S _ => ?_
    rw [← prod_orderEmb S p, ← prod_orderEmb Sᶜ p,
      letter_k3 ψ hψ L hL T hT S.card (fun j => p (S.orderEmbOfFin rfl j))
        (hp.comp (S.orderEmbOfFin rfl).strictMono) (fun j => hpr _),
      ih hW' Sᶜ.card (fun j => p (Sᶜ.orderEmbOfFin rfl j))
        (hp.comp (Sᶜ.orderEmbOfFin rfl).strictMono) (fun j => hpr _),
      prod_orderEmb S (fun i => un T (p i)), prod_orderEmb Sᶜ (fun i => un T (p i)),
      ← Finset.prod_mul_prod_compl S (fun i => un T (p i))]
    unfold Kern.restrict
    ring
end Distinct67.WPB.WK
namespace Distinct67.WPB
open WK
theorem word_kern_dilate_regular (ψ : ℝ) (hψ : 0 < ψ) (W : Word) (hW : W.Regular) : (W.kern.dilate ψ).Regular :=
  regular_dilate (Word.kern_regular hW) hψ
theorem word_kern_deg (ψ : ℝ) (W : Word) : ∀ r, wordDeg W < r → ∀ u, (W.kern.dilate ψ).f r u = 0 := by
  intro r hr u
  simp only [Kern.dilate]
  rw [kern_deg W r hr, mul_zero]
theorem word_kern_lenLE (ψ : ℝ) (hψ : 0 < ψ) (W : Word) (hW : W.Regular) : (W.kern.dilate ψ).LenLE (ψ * W.len) :=
  lenLE_dilate (word_lenLE W hW) hψ
theorem wordAF_k3 (ψ : ℝ) (hψ : 0 < ψ) (W : Word) (hW : W.Regular) (T : ℝ) (hT : 1 < T) (r : ℕ) (p : Fin r → ℕ)
    (hp : StrictMono p) (hpr : ∀ i, (p i).Prime) :
    wordAF ψ T W (∏ i, p i) = (∏ i, un T (p i)) * (W.kern.dilate ψ).f r (fun i => un T (p i)) :=
  word_k3 ψ hψ T hT W hW r p hp hpr
end Distinct67.WPB
end
end Src_Distinct67_WPB_WordKernel
section Src_Distinct67_MeanValue
open MeasureTheory Filter
open scoped BigOperators Real
noncomputable section
namespace Distinct67
structure DPoly where
  coef : ℝ → ℕ → ℝ
  len : ℝ
def DPoly.eval (A : DPoly) (T : ℝ) (s : ℂ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊T ^ A.len⌋₊, (A.coef T n : ℂ) * (n : ℂ) ^ (-s)
structure DPoly.HasKernel (A : DPoly) (K : Kern) (R : ℕ) : Prop where
  deg : ∀ r, R < r → ∀ u, K.f r u = 0
  klen : K.LenLE A.len
  k1 : ∀ T n, A.coef T n ≠ 0 → n.primeFactors.card ≤ R
  k2 : ∃ C : ℝ, ∀ T, 1 < T → ∀ n, |A.coef T n| ≤ C * ∏ p ∈ n.primeFactors, un T p
  k3 : ∀ T, 1 < T → ∀ (r : ℕ) (p : Fin r → ℕ), StrictMono p → (∀ i, (p i).Prime) →
    A.coef T (∏ i, p i) = (∏ i, un T (p i)) * K.f r (fun i => un T (p i))
def sigma1 (a c : ℕ → ℝ) (X : ℕ) : ℝ := ∑ n ∈ Finset.Icc 1 X, a n * c n / n
def sigma2 (a c : ℕ → ℝ) (X : ℕ) : ℝ :=
  ∑ l ∈ Finset.Icc 2 X, ∑ n ∈ Finset.Icc 1 X,
    ArithmeticFunction.vonMangoldt l / (l * n) * (a (l * n) * c n + a n * c (l * n))
namespace WPB
theorem cpow_neg_eq_conj_phase (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 < T) {n : ℕ} (hn : 1 ≤ n)
    (z : Zeta23.zetaZeroConfig.carrier) :
    (n : ℂ) ^ (-(z : ℂ)) =
      (((Real.sqrt n)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (TMA.phase T 1 (z : ℂ) (TMA.lamOf T 1 n)) := by
  rw [BHB.Red.natCast_cpow_neg_zero hRH hn z]
  congr 1
  unfold TMA.phase TMA.lamOf
  rw [← Complex.exp_conj]
  congr 1
  have hlog : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have h : (1 * Real.log T * (z : ℂ).im * (Real.log n / (1 * Real.log T)) : ℝ) =
      (z : ℂ).im * Real.log n := by
    field_simp
  rw [h, map_mul, Complex.conj_I, Complex.conj_ofReal]
  push_cast
  ring
theorem dirichlet_eq_conj_polynomial (hRH : RiemannHypothesis) {T : ℝ} (hT : 1 < T) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 1 ≤ n) (a : ℕ → ℝ) (z : Zeta23.zetaZeroConfig.carrier) :
    ∑ n ∈ S, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ)) =
      starRingEnd ℂ (FejerPrimeMoments.polynomial S (fun n => a n / Real.sqrt n) T 1 z) := by
  unfold FejerPrimeMoments.polynomial
  rw [map_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [cpow_neg_eq_conj_phase hRH hT (hS n hn) z, map_mul, Complex.conj_ofReal]
  push_cast
  ring
theorem re_conj_mul_star_conj (x y : ℂ) :
    (starRingEnd ℂ x * star (starRingEnd ℂ y)).re = (x * starRingEnd ℂ y).re := by
  simp [Complex.mul_re]
theorem sqrt_coeff_eq {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (A B L : ℝ) :
    A / Real.sqrt ((m * k : ℕ) : ℝ) * (B / Real.sqrt m) * (L / Real.sqrt k) = L / (k * m) * (A * B) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 := Real.mul_self_sqrt hm'.le
  have h2 := Real.mul_self_sqrt hk'.le
  rw [Nat.cast_mul, Real.sqrt_mul hm'.le, div_mul_div_comm, div_mul_div_comm]
  have h3 : Real.sqrt m * Real.sqrt k * Real.sqrt m * Real.sqrt k = m * k := by
    calc Real.sqrt m * Real.sqrt k * Real.sqrt m * Real.sqrt k
        = (Real.sqrt m * Real.sqrt m) * (Real.sqrt k * Real.sqrt k) := by ring
      _ = m * k := by rw [h1, h2]
  rw [h3]
  ring
theorem divisorMass_sum (a c : ℕ → ℝ) {X K : ℕ} (hXK : X ≤ K)
    (ha : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X) (hc : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X) :
    ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        a n / Real.sqrt n * (c m / Real.sqrt m) * FejerPrimeMoments.divisorMass K n m = sigma2 a c X := by
  have ha0 : ∀ n, X < n → a n = 0 := fun n hn => by
    by_contra h; have := (ha n h).2; omega
  have hc0 : ∀ n, X < n → c n = 0 := fun n hn => by
    by_contra h; have := (hc n h).2; omega
  set S := Finset.Icc 1 X
  have hsub : Finset.Icc 2 X ⊆ Finset.Icc 2 K := Finset.Icc_subset_Icc le_rfl hXK
  have hsplit : ∀ n m, a n / Real.sqrt n * (c m / Real.sqrt m) * FejerPrimeMoments.divisorMass K n m =
      (∑ k ∈ Finset.Icc 2 K, if n = m * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) +
      ∑ k ∈ Finset.Icc 2 K, if m = n * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0 := by
    intro n m
    unfold FejerPrimeMoments.divisorMass
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> ring
  simp only [hsplit, Finset.sum_add_distrib]
  unfold sigma2
  simp only [mul_add, Finset.sum_add_distrib]
  congr 1
  ·
    rw [Finset.sum_comm]
    rw [Finset.sum_congr rfl fun m _ => Finset.sum_comm]
    have hin : ∀ m ∈ S, ∀ k ∈ Finset.Icc 2 K, (∑ n ∈ S, if n = m * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) =
        a (m * k) / Real.sqrt ((m * k : ℕ) : ℝ) * (c m / Real.sqrt m) * TMA.lamCoeff k := by
      intro m _ k _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · rfl
      · have : X < m * k := by
          by_contra h'
          exact h (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by
            intro h0; rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> simp_all [S]), by omega⟩)
        rw [ha0 _ this]; ring
    rw [Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun k hk => hin m hm k hk]
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      unfold TMA.lamCoeff
      rw [sqrt_coeff_eq hm1 hk1, mul_comm m k]
    · intro k hk hk'
      have hkX : X < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk' hk
        exact hk' hk.1
      refine Finset.sum_eq_zero fun m hm => ?_
      have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [ha0 (m * k) (by nlinarith)]; ring
  ·
    rw [Finset.sum_congr rfl fun n _ => Finset.sum_comm]
    have hin : ∀ n ∈ S, ∀ k ∈ Finset.Icc 2 K, (∑ m ∈ S, if m = n * k then
        a n / Real.sqrt n * (c m / Real.sqrt m) * TMA.lamCoeff k else 0) =
        c (n * k) / Real.sqrt ((n * k : ℕ) : ℝ) * (a n / Real.sqrt n) * TMA.lamCoeff k := by
      intro n _ k _
      rw [Finset.sum_ite_eq']
      split_ifs with h
      · ring
      · have : X < n * k := by
          by_contra h'
          exact h (Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr (by
            intro h0; rcases Nat.mul_eq_zero.mp h0 with h0 | h0 <;> simp_all [S]), by omega⟩)
        rw [hc0 _ this]; ring
    rw [Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun k hk => hin n hn k hk]
    rw [Finset.sum_comm]
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      have hk1 : 1 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
      unfold TMA.lamCoeff
      rw [sqrt_coeff_eq hn1 hk1, mul_comm n k]
      ring
    · intro k hk hk'
      have hkX : X < k := by
        simp only [Finset.mem_Icc, not_and, not_le] at hk' hk
        exact hk' hk.1
      refine Finset.sum_eq_zero fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
      rw [hc0 (n * k) (by nlinarith)]; ring
end WPB
theorem mean_value_a (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {s : ℝ} (hs : 0 < s) (hs' : s < 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ T : ℝ in atTop, ∀ a c : ℕ → ℝ,
      (∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) → (∀ n, c n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ s) →
      ∃ v : ℝ,
        HasSum (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          ((∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
            star (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) v ∧
        |v - w.kap1 * (T / (2 * π)) *
            (Real.log (T / (2 * π)) * sigma1 a c ⌊T ^ s⌋₊ - sigma2 a c ⌊T ^ s⌋₊)| ≤
          D * T * (∑ n ∈ Finset.Icc 1 ⌊T ^ s⌋₊, (a n ^ 2 + c n ^ 2) / n) := by
  obtain ⟨D, hD, h⟩ := PairMoments.hermitian_two hRH w hs hs'
  refine ⟨D, hD, ?_⟩
  filter_upwards [h, eventually_gt_atTop (1 : ℝ)] with T hT hT1 a c ha hc
  set X := ⌊T ^ s⌋₊ with hXdef
  have hS : BHB.Krange s T = Finset.Icc 1 X := rfl
  have hS1 : ∀ n ∈ Finset.Icc 1 X, 1 ≤ n := fun n hn => (Finset.mem_Icc.mp hn).1
  have ha' : ∀ n, a n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n hn =>
    ⟨(ha n hn).1, Nat.le_floor (ha n hn).2⟩
  have hc' : ∀ n, c n ≠ 0 → 1 ≤ n ∧ n ≤ X := fun n hn =>
    ⟨(hc n hn).1, Nat.le_floor (hc n hn).2⟩
  have hXK : X ≤ TMA.Nmax T 1 := by
    unfold TMA.Nmax
    apply Nat.floor_le_floor
    rw [Real.rpow_one]
    have : T ^ s ≤ T := by
      calc T ^ s ≤ T ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hT1.le hs'.le
        _ = T := Real.rpow_one T
    linarith
  obtain ⟨v, hv, hb⟩ := hT (Finset.Icc 1 X) (Finset.Icc 1 X) hS.le hS.le
    (fun n => a n / Real.sqrt n) (fun n => c n / Real.sqrt n)
  refine ⟨v, ?_, ?_⟩
  · have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
        ((∑ n ∈ Finset.Icc 1 X, (a n : ℂ) * (n : ℂ) ^ (-(z : ℂ))) *
          star (∑ n ∈ Finset.Icc 1 X, (c n : ℂ) * (n : ℂ) ^ (-(z : ℂ)))).re) =
        fun z : Zeta23.zetaZeroConfig.carrier => TMA.cw w.h T z *
          (FejerPrimeMoments.polynomial (Finset.Icc 1 X) (fun n => a n / Real.sqrt n) T 1 (z : ℂ) *
            (starRingEnd ℂ) (FejerPrimeMoments.polynomial (Finset.Icc 1 X)
              (fun n => c n / Real.sqrt n) T 1 (z : ℂ))).re := by
      funext z
      rw [WPB.dirichlet_eq_conj_polynomial hRH hT1 _ hS1 a z,
        WPB.dirichlet_eq_conj_polynomial hRH hT1 _ hS1 c z, WPB.re_conj_mul_star_conj]
    rw [hfun]
    exact hv
  · have hmain : ∑ n ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 X,
        a n / Real.sqrt n * (c m / Real.sqrt m) * PairMoments.kzero w T n m =
        w.kap1 * (T / (2 * π)) * (Real.log (T / (2 * π)) * sigma1 a c X - sigma2 a c X) := by
      rw [← WPB.divisorMass_sum a c hXK ha' hc']
      unfold PairMoments.kzero sigma1
      simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero]
      rw [Finset.sum_congr rfl fun n hn => Finset.sum_ite_eq (Finset.Icc 1 X) n _]
      simp only [Finset.mem_Icc]
      rw [Finset.sum_congr rfl fun n hn => if_pos (Finset.mem_Icc.mp hn)]
      have hsq : ∀ n ∈ Finset.Icc 1 X, a n / Real.sqrt n * (c n / Real.sqrt n) = a n * c n / n := by
        intro n _
        rw [div_mul_div_comm, Real.mul_self_sqrt (Nat.cast_nonneg n)]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      · refine Finset.sum_congr rfl fun n hn => ?_
        rw [← hsq n hn]
        ring
      · refine Finset.sum_congr rfl fun n _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        ring
    have henergy : ∑ n ∈ Finset.Icc 1 X, (a n / Real.sqrt n) ^ 2 +
        ∑ m ∈ Finset.Icc 1 X, (c m / Real.sqrt m) ^ 2 =
        ∑ n ∈ Finset.Icc 1 X, (a n ^ 2 + c n ^ 2) / n := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [div_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg n), add_div]
    rw [← hmain, ← henergy]
    exact hb
theorem mean_value_b (hRH : RiemannHypothesis) (w : TMA.HeightWeight) (A C : DPoly) (KA KC : Kern) (RA RC : ℕ)
    (hA : A.HasKernel KA RA) (hC : C.HasKernel KC RC) (hKA : KA.Regular) (hKC : KC.Regular)
    (hlA : A.len < 1) (hlC : C.len < 1) :
    MomentLimit w (fun T z => (A.eval T z * star (C.eval T z)).re) (pairing KA KC) := by
  set s : ℝ := max (max A.len C.len) (1 / 2) with hs
  have hs0 : 0 < s := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hs1 : s < 1 := max_lt (max_lt hlA hlC) (by norm_num)
  have hAs : A.len ≤ s := (le_max_left _ _).trans (le_max_left _ _)
  have hCs : C.len ≤ s := (le_max_right _ _).trans (le_max_left _ _)
  obtain ⟨CA, hCA⟩ := hA.k2
  obtain ⟨CC, hCC⟩ := hC.k2
  have hHA : ∀ᶠ T in atTop,
      WPB.MB.CoefHyp KA s (RA + RC + 1) CA T (WPB.MB.cut (A.coef T) T A.len) := by
    filter_upwards [eventually_gt_atTop 1] with T hT
    exact WPB.MB.coefHyp_of hKA hAs hA.klen (by omega) hT (A.coef T) (hA.k1 T) (hCA T hT) (hA.k3 T hT)
  have hHC : ∀ᶠ T in atTop,
      WPB.MB.CoefHyp KC s (RA + RC + 1) CC T (WPB.MB.cut (C.coef T) T C.len) := by
    filter_upwards [eventually_gt_atTop 1] with T hT
    exact WPB.MB.coefHyp_of hKC hCs hC.klen (by omega) hT (C.coef T) (hC.k1 T) (hCC T hT) (hC.k3 T hT)
  refine WPB.MB.momentLimit_congr_ev (WPB.MB.momentLimit_of_coef w hKA hKC hs1.le
    (WPB.MB.lenLE_mono hA.klen hAs) (WPB.MB.lenLE_mono hC.klen hCs) (R := RA) (by omega) hA.deg
    (fun T => WPB.MB.cut (A.coef T) T A.len) (fun T => WPB.MB.cut (C.coef T) T C.len) CA CC hHA hHC
    (mean_value_a hRH w hs0 hs1)) ?_
  filter_upwards [eventually_ge_atTop 1] with T hT z
  rw [WPB.MB.eval_cut (A.coef T) hT hAs, WPB.MB.eval_cut (C.coef T) hT hCs]
  rfl
namespace WPB
open scoped Pointwise
theorem setIntegral_Ici_comp_smul {n : ℕ} (g : (Fin n → ℝ) → ℝ) {c : ℝ} (hc : 0 < c) :
    ∫ x in Set.Ici (0 : Fin n → ℝ), g (c • x) = (c ^ n)⁻¹ * ∫ x in Set.Ici (0 : Fin n → ℝ), g x := by
  have hset : c • Set.Ici (0 : Fin n → ℝ) = Set.Ici 0 := by
    ext y
    rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne']
    simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
    constructor
    · intro h i
      exact (mul_nonneg_iff_of_pos_left (inv_pos.mpr hc)).mp (h i)
    · intro h i
      exact mul_nonneg (inv_nonneg.mpr hc.le) (h i)
  rw [Measure.setIntegral_comp_smul_of_pos volume g _ hc, Module.finrank_fin_fun, smul_eq_mul, hset]
theorem pairT1_dilate (A C : Kern) (ψ : ℝ) (r : ℕ) (u : Fin r → ℝ) :
    pairT1 (A.dilate ψ) (C.dilate ψ) r u = ψ⁻¹ ^ r * pairT1 A C r (ψ⁻¹ • u) := by
  have hu : (fun i => u i / ψ) = ψ⁻¹ • u := by funext i; simp [div_eq_inv_mul]
  have hp : ∏ i, (ψ⁻¹ • u) i = ψ⁻¹ ^ r * ∏ i, u i := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [pairT1, Kern.dilate, hu, hp]
  ring
theorem pairT2_dilate (A C : Kern) (ψ : ℝ) (r : ℕ) (w : Fin (r + 1) → ℝ) :
    pairT2 (A.dilate ψ) (C.dilate ψ) r w = ψ⁻¹ ^ r * pairT2 A C r (ψ⁻¹ • w) := by
  have hw : (fun i => w i / ψ) = ψ⁻¹ • w := by funext i; simp [div_eq_inv_mul]
  have hiw : (fun i => Fin.init w i / ψ) = Fin.init (ψ⁻¹ • w) := by
    funext i; simp [Fin.init, div_eq_inv_mul]
  have hp : ∏ i, (ψ⁻¹ • w) i = ψ⁻¹ ^ (r + 1) * ∏ i, w i := by
    simp [Finset.prod_mul_distrib, Finset.prod_const]
  simp only [pairT2, Kern.dilate, hw, hiw, hp]
  ring
theorem integral_pairT1_dilate (A C : Kern) {ψ : ℝ} (hψ : 0 < ψ) (r : ℕ) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 (A.dilate ψ) (C.dilate ψ) r u =
      ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u := by
  simp only [pairT1_dilate]
  rw [integral_const_mul, setIntegral_Ici_comp_smul (pairT1 A C r) (inv_pos.mpr hψ), ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero _ (inv_ne_zero hψ.ne')), one_mul]
theorem integral_pairT2_dilate (A C : Kern) {ψ : ℝ} (hψ : 0 < ψ) (r : ℕ) :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 (A.dilate ψ) (C.dilate ψ) r w =
      ψ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w := by
  simp only [pairT2_dilate]
  rw [integral_const_mul, setIntegral_Ici_comp_smul (pairT2 A C r) (inv_pos.mpr hψ), ← mul_assoc]
  congr 1
  rw [inv_pow ψ (r + 1), inv_inv, pow_succ, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hψ.ne', one_pow, one_mul]
end WPB
theorem pairing_dilate_affine (A C : Kern) (hA : A.Regular) (hC : C.Regular) :
    ∃ a b : ℝ, ∀ ψ : ℝ, 0 < ψ → pairing (A.dilate ψ) (C.dilate ψ) = a + b * ψ := by
  obtain ⟨R, hR⟩ := hA.deg
  set x : ℕ → ℝ := fun r => (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), pairT1 A C r u with hxdef
  set y : ℕ → ℝ := fun r =>
    -((r.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), pairT2 A C r w) with hydef
  have hx : Summable x := by
    refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
    have hr' : R < r := by simp at hr; omega
    have h0 : (fun u => pairT1 A C r u) = fun _ => 0 := funext fun u => by simp [pairT1, hR r hr' u]
    simp only [hxdef, h0, integral_zero, mul_zero]
  have hy : Summable y := by
    refine summable_of_ne_finset_zero (s := Finset.range (R + 1)) fun r hr => ?_
    have hr' : R < r := by simp at hr; omega
    have h0 : (fun w => pairT2 A C r w) = fun _ => 0 := funext fun w => by
      simp [pairT2, hR r hr', hR (r + 1) (by omega) w]
    simp only [hydef, h0, integral_zero, mul_zero, neg_zero]
  refine ⟨∑' r, x r, ∑' r, y r, fun ψ hψ => ?_⟩
  have hterm : ∀ r, pairTerm (A.dilate ψ) (C.dilate ψ) r = x r + y r * ψ := by
    intro r
    simp only [pairTerm, WPB.integral_pairT1_dilate A C hψ, WPB.integral_pairT2_dilate A C hψ, hxdef, hydef]
    ring
  unfold pairing
  rw [tsum_congr hterm, hx.tsum_add (hy.mul_right ψ), tsum_mul_right]
namespace WPB
def wordPoly (ψ : ℝ) (W : Word) : DPoly := ⟨fun T n => wordAF ψ T W n, ψ * W.len⟩
theorem wordPoly_eval (ψ T : ℝ) (hT : 1 < T) (W : Word) (s : ℂ) : (wordPoly ψ W).eval T s = W.eval ψ T s :=
  (word_eval_eq ψ T hT W s).symm
theorem wordPoly_hasKernel {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) (W : Word) (hW : W.Regular) (hl : W.len ≤ 1) :
    (wordPoly ψ W).HasKernel (W.kern.dilate ψ) (wordDeg W) where
  deg := word_kern_deg ψ W
  klen := word_kern_lenLE ψ hψ W hW
  k1 := fun T n hn => wordAF_primeFactors ψ T W n hn
  k2 := wordAF_bound ψ hψ hψ1 W hW hl
  k3 := fun T hT r p hp hpr => wordAF_k3 ψ hψ W hW T hT r p hp hpr
end WPB
theorem word_mean (hRH : RiemannHypothesis) (w : TMA.HeightWeight) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1)
    (A C : Word) (hA : A.Regular) (hC : C.Regular) (hlA : A.len ≤ 1) (hlC : C.len ≤ 1) :
    MomentLimit w (fun T z => (A.eval ψ T z * star (C.eval ψ T z)).re)
      (pairing (A.kern.dilate ψ) (C.kern.dilate ψ)) := by
  have hlen : ∀ W : Word, W.len ≤ 1 → ψ * W.len < 1 := fun W hW =>
    (mul_le_mul_of_nonneg_left hW hψ.le).trans_lt (by linarith)
  have h := mean_value_b hRH w (WPB.wordPoly ψ A) (WPB.wordPoly ψ C) (A.kern.dilate ψ) (C.kern.dilate ψ)
    (WPB.wordDeg A) (WPB.wordDeg C) (WPB.wordPoly_hasKernel hψ hψ1.le A hA hlA)
    (WPB.wordPoly_hasKernel hψ hψ1.le C hC hlC) (WPB.word_kern_dilate_regular ψ hψ A hA)
    (WPB.word_kern_dilate_regular ψ hψ C hC) (hlen A hlA) (hlen C hlC)
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop (1 : ℝ)] with T ⟨v, hv, hb⟩ hT
  refine ⟨v, ?_, hb⟩
  simpa only [WPB.wordPoly_eval ψ T hT] using hv
end Distinct67
end
end Src_Distinct67_MeanValue
section Src_Distinct67_WPC_Transport
open Lean Elab Command Meta Term
namespace Distinct67.WPC.Transport
def pre : Name := `Distinct67.WPC
def tapType : Expr := .const `Distinct67.WPC.Tap []
def bases : List Name :=
  [`BHB.Ppoly, `BHB.MT.dPpoly, `BHB.MT.PPpoly, `BHB.MTP.LR2.SPpoly, `BHB.cM, `BHB.cP, `BHB.c2, `BHB.c1,
   `BHB.MTP.leadPoly, `BHB.MTP.Xi, `BHB.M2.kap, `BHB.MTP.AQ.GA2, `Distinct67.WPCSrc.ddPpoly]
def inBHB (env : Environment) (n : Name) : Bool :=
  !(`Distinct67.WPC).isPrefixOf n &&
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    m.getRoot == `BHB || (`Distinct67.WPC).isPrefixOf m || m == `Solution.Candidate || (`Submission.PublicKnausgard).isPrefixOf m
  | none => true
def cone (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let bs : NameSet := bases.foldl NameSet.insert {}
  let mut memo : Std.HashMap Name Bool := {}
  let mut visiting : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!
    stack := stack.pop
    if memo.contains n then continue
    if bs.contains n then
      memo := memo.insert n true
      continue
    if !inBHB env n then
      memo := memo.insert n false
      continue
    match env.find? n with
    | none => memo := memo.insert n false
    | some ci =>
      let deps := ci.getUsedConstantsAsSet
      if done then
        memo := memo.insert n (deps.toList.any fun k => memo.getD k false)
      else if !visiting.contains n then
        visiting := visiting.insert n
        stack := stack.push (n, true)
        for k in deps do
          if !memo.contains k && !visiting.contains k then stack := stack.push (k, false)
  return memo.fold (fun acc k v => if v then acc.insert k else acc) {}
def subst (env : Environment) (g : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const k ls => if env.contains (pre ++ k) then some (mkApp (.const (pre ++ k) ls) g) else none
    | _ => none
def gfv : Expr := .fvar ⟨`_distinct67_wpc_tap⟩
def abstractPi (env : Environment) (e : Expr) : Expr :=
  .forallE `g tapType ((subst env gfv e).abstract #[gfv]) .default
def abstractLam (env : Environment) (e : Expr) : Expr :=
  .lam `g tapType ((subst env gfv e).abstract #[gfv]) .default
structure St where
  done : NameSet := {}
  failed : Std.HashMap Name String := {}
  primary : Array Name := #[]
partial def transport (cn : NameSet) (n : Name) (explore := false) : StateRefT St CoreM Bool := do
  if (← getEnv).contains (pre ++ n) then return true
  if !cn.contains n then return true
  if (← get).failed.contains n then return false
  if bases.contains n then
    modify fun s => { s with failed := s.failed.insert n "base constant without a supplied version",
                             primary := s.primary.push n }
    return false
  let ci ← getConstInfo n
  unless ci matches .thmInfo _ | .defnInfo _ do
    modify fun s => { s with failed := s.failed.insert n "not a definition or theorem",
                             primary := s.primary.push n }
    return false
  for k in ci.getUsedConstantsAsSet do
    if k != n then
      unless ← transport cn k explore do
        modify fun s => { s with failed := s.failed.insert n s!"depends on {k}" }
        return false
  let env ← getEnv
  let name := pre ++ n
  let decl : Declaration ← match ci with
    | .thmInfo t =>
      let tv : TheoremVal := { t with name := name, type := abstractPi env t.type,
                                      value := abstractLam env t.value, all := [name] }
      pure (Declaration.thmDecl tv)
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      let dv : DefinitionVal := { d with name := name, type := abstractPi env d.type,
                                         value := abstractLam env d.value, all := [name] }
      pure (Declaration.defnDecl dv)
    | _ => throwError "unreachable"
  try
    addDecl decl
    if decl matches .defnDecl _ then modifyEnv (addNoncomputable · name)
    modify fun s => { s with done := s.done.insert n }
    return true
  catch ex =>
    unless explore do setEnv env
    let msg ← ex.toMessageData.toString
    modify fun s => { s with failed := s.failed.insert n (msg.take 400).toString,
                             primary := s.primary.push n }
    return explore
elab "#gt_transport " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n).run {}
  if st.primary.isEmpty then
    logInfo m!"transported {st.done.size} declarations (cone {cn.size})"
  else
    let lines := st.primary.toList.map fun n => m!"\n• {n}: {st.failed.getD n ""}"
    logError (m!"{st.primary.size} declarations failed ({st.done.size} transported):" ++
      MessageData.joinSep lines "")
elab "#gt_explore " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n true).run {}
  let lines := st.primary.toList.map fun n => m!"\n• {n}: {(st.failed.getD n "").take 150}"
  logError (m!"EXPLORE: {st.primary.size} declarations failed ({st.done.size} transported, cone {cn.size}):" ++
    MessageData.joinSep lines "")
def transportedType (n : Name) : CommandElabM (Expr × List Name) := do
  let env ← getEnv
  let ci ← getConstInfo n
  let cn := cone env #[n]
  let (_, st) ← liftCoreM <| (ci.type.getUsedConstantsAsSet.toList.forM fun k =>
    discard <| transport cn k).run {}
  unless st.primary.isEmpty do
    throwError m!"the statement of {n} needs declarations that failed: {st.primary.toList}"
  return (abstractPi (← getEnv) ci.type, ci.levelParams)
elab "#gt_stmt " id:ident : command => do
  let (ty, _) ← transportedType id.getId
  logInfo m!"{ty}"
elab "gt_theorem " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the proof of {n}"
    let tv : TheoremVal := { name := pre ++ n, levelParams := lps, type := ty, value := v }
    addDecl (.thmDecl tv)
elab "gt_def " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the definition of {n}"
    let dv : DefinitionVal := { name := pre ++ n, levelParams := lps, type := ty, value := v,
                                hints := .abbrev, safety := .safe }
    addDecl (.defnDecl dv)
    modifyEnv (addNoncomputable · (pre ++ n))
end Distinct67.WPC.Transport
end Src_Distinct67_WPC_Transport
section Src_Distinct67_WPC_SrcBasic
open MeasureTheory Complex
open scoped BigOperators Real
noncomputable section
namespace Distinct67.WPCSrc
open BHB BHB.MT
def ddPpoly (_x : ℝ) : ℝ := -1
theorem contDiff_dPpoly : ContDiff ℝ 1 dPpoly := by
  unfold dPpoly
  fun_prop
theorem hasDerivAt_dPpoly' (x : ℝ) : HasDerivAt dPpoly (ddPpoly x) x := hasDerivAt_dPpoly x
theorem continuous_ddPpoly : Continuous ddPpoly := continuous_const
theorem abs_ddPpoly_le {x : ℝ} (_h0 : 0 ≤ x) (_h1 : x ≤ 1) : |ddPpoly x| ≤ 1 := by
  simp [ddPpoly]
theorem continuous_Ppoly : Continuous Ppoly := contDiff_Ppoly.continuous
theorem continuous_dPpoly : Continuous dPpoly := contDiff_dPpoly.continuous
theorem deriv_dPpoly' : deriv dPpoly = ddPpoly := funext fun x => (hasDerivAt_dPpoly' x).deriv
def P1c : ℝ := Ppoly 1
def Ic : ℝ := ∫ x in (0 : ℝ)..1, Ppoly x
def I2c : ℝ := ∫ x in (0 : ℝ)..1, Ppoly x ^ 2
def Jc : ℝ := ∫ x in (0 : ℝ)..1, dPpoly x ^ 2
def cM' (θ : ℝ) : ℝ := P1c ^ 2 / 2 + θ * I2c + Jc / (3 * θ)
def cP' (θ : ℝ) : ℝ := -(P1c ^ 2 / 6 - θ * P1c * Ic - θ ^ 2 * Ic ^ 2 + θ * I2c + Jc / (4 * θ))
def c2' (θ : ℝ) : ℝ := P1c ^ 2 / 3 + θ * P1c * Ic + θ ^ 2 * Ic ^ 2 + Jc / (12 * θ)
def leadPoly' (L₀ ly : ℝ) : ℝ :=
  Jc * L₀ ^ 4 / (8 * ly) + P1c ^ 2 * L₀ ^ 3 / 12 - ly * L₀ ^ 2 * (P1c * Ic - I2c) / 2
    - ly ^ 2 * L₀ * Ic ^ 2 / 2
def Xi' (ly : ℝ) (ε : ℂ) : ℂ :=
  ((3 * Jc : ℝ) : ℂ) / (ly * ε ^ 5) + ((P1c ^ 2 : ℝ) : ℂ) / (2 * ε ^ 4)
    - ((P1c * Ic - I2c : ℝ) : ℂ) * ly / ε ^ 3 - ((Ic ^ 2 / 2 : ℝ) : ℂ) * ly ^ 2 / ε ^ 2
def kap' (i j : ℕ) : ℝ :=
  if i = 0 ∧ j = 0 then Jc
  else if (i = 1 ∧ j = 0) ∨ (i = 0 ∧ j = 1) then -(P1c ^ 2 / 2)
  else if i = 1 ∧ j = 1 then I2c
  else 0
def GA2' (ly : ℝ) (lam : ℂ) (V v : ℝ) : ℂ :=
  exp (-lam * (v : ℂ)) * (lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
    + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ) + ((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ))
theorem P1c_val : P1c = 1 := Ppoly_one
theorem Ic_val : Ic = 7 / 12 := by
  unfold Ic
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_PPpoly x)
    (continuous_Ppoly.intervalIntegrable 0 1), PPpoly_one, PPpoly_zero]
  norm_num
theorem I2c_val : I2c = 17 / 40 := by
  unfold I2c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => BHB.MTP.LR2.hasDerivAt_SPpoly x)
    ((continuous_Ppoly.pow 2).intervalIntegrable 0 1), BHB.MTP.LR2.SPpoly_one, BHB.MTP.LR2.SPpoly_zero]
  norm_num
theorem Jc_val : Jc = 13 / 12 := by
  unfold Jc
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => -dPpoly x ^ 3 / 3) (dPpoly x ^ 2) x := by
    intro x _
    refine (((hasDerivAt_dPpoly x).pow 3).neg.div_const 3).congr_deriv ?_
    push_cast
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((continuous_dPpoly.pow 2).intervalIntegrable 0 1)]
  unfold dPpoly
  norm_num
theorem cM_eq' : cM = cM' := by
  funext θ
  unfold cM cM'
  rw [P1c_val, I2c_val, Jc_val]
  ring
theorem cP_eq' : cP = cP' := by
  funext θ
  unfold cP cP'
  rw [P1c_val, Ic_val, I2c_val, Jc_val]
  ring
theorem c2_eq' : c2 = c2' := by
  funext θ
  unfold c2 c2'
  rw [P1c_val, Ic_val, Jc_val]
  ring
theorem leadPoly_eq' : BHB.MTP.leadPoly = leadPoly' := by
  funext L₀ ly
  unfold BHB.MTP.leadPoly leadPoly'
  rw [P1c_val, Ic_val, I2c_val, Jc_val]
  ring
theorem Xi_eq' : BHB.MTP.Xi = Xi' := by
  funext ly ε
  unfold BHB.MTP.Xi Xi'
  rw [P1c_val, Ic_val, I2c_val, Jc_val]
  push_cast
  ring
theorem kap_eq' : BHB.M2.kap = kap' := by
  funext i j
  unfold BHB.M2.kap kap'
  rw [P1c_val, I2c_val, Jc_val]
  norm_num
theorem GA2_eq' : BHB.MTP.AQ.GA2 = GA2' := by
  funext ly lam V v
  unfold BHB.MTP.AQ.GA2 GA2' ddPpoly
  push_cast
  ring
namespace LB
theorem continuous_Ppoly : Continuous Ppoly := Distinct67.WPCSrc.continuous_Ppoly
theorem continuous_dPpoly : Continuous dPpoly := Distinct67.WPCSrc.continuous_dPpoly
end LB
namespace LR1
theorem continuous_dPpoly : Continuous dPpoly := Distinct67.WPCSrc.continuous_dPpoly
end LR1
namespace DL
theorem continuous_dF (r : ℕ) : Continuous (BHB.M2.dF r) := by
  unfold BHB.M2.dF
  have h1 := Distinct67.WPCSrc.continuous_dPpoly
  have h2 := Distinct67.WPCSrc.continuous_Ppoly
  fun_prop
end DL
theorem Qr_zero (r : ℕ) : BHB.M2.Qr r 0 = 0 := by
  unfold BHB.M2.Qr
  rw [Ppoly_zero]
  ring
theorem contDiff_Qr (r : ℕ) : ContDiff ℝ 2 (BHB.M2.Qr r) := by
  have h : BHB.M2.Qr r = fun x => Ppoly x * (1 - x) ^ r := rfl
  rw [h]
  have := contDiff_Ppoly
  fun_prop
namespace DG
theorem contDiff_dF (r : ℕ) : ContDiff ℝ 1 (BHB.M2.dF r) := by
  have h : BHB.M2.dF r = fun u : ℝ =>
      -(dPpoly (1 - u)) * u ^ r + Ppoly (1 - u) * ((r : ℝ) * u ^ (r - 1)) := rfl
  rw [h]
  have h1 := contDiff_dPpoly
  have h2 : ContDiff ℝ 1 Ppoly := contDiff_Ppoly.of_le (by norm_num)
  fun_prop
end DG
namespace AQ
theorem contDiff_dPolyF (ly V : ℝ) :
    ContDiff ℝ 1 (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ)) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  exact h1.comp (contDiff_dPpoly.comp ((contDiff_const.sub contDiff_id).div_const ly))
end AQ
namespace LR2
open BHB.MTP
theorem continuous_dP_param (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * exp (-p.1.1 * p.2)) := by
  have h := Distinct67.WPCSrc.continuous_dPpoly
  fun_prop
theorem continuous_dP_param' (ly : ℝ) :
    Continuous (fun p : (ℂ × ℝ) × ℝ =>
      ((dPpoly ((p.1.2 - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1.1 * p.2))) := by
  have h := Distinct67.WPCSrc.continuous_dPpoly
  fun_prop
theorem continuous_AAm' (ly : ℝ) (lam : ℂ) : Continuous (AAm ly lam) := by
  unfold AAm
  have h1 := Distinct67.WPCSrc.continuous_dPpoly
  have h2 := Distinct67.WPCSrc.continuous_Ppoly
  fun_prop
theorem hasDerivAt_inner (ly V : ℝ) (z : ℂ) :
    HasDerivAt (fun z : ℂ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
      (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v))) z := by
  have hc := Distinct67.WPCSrc.continuous_dPpoly
  refine BHB.MTP.LR2.hasDerivAt_integral_param
    (f := fun z v => ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * exp (-z * v))
    (f' := fun z v => ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-z * v)))
    ?_ ?_ ?_ 0 V z
  · show Continuous (fun p : ℂ × ℝ => ((dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * exp (-p.1 * p.2))
    fun_prop
  · show Continuous (fun p : ℂ × ℝ =>
      ((dPpoly ((V - p.2) / ly) : ℝ) : ℂ) * (-(p.2 : ℂ) * exp (-p.1 * p.2)))
    fun_prop
  · intro z v
    have h1 : HasDerivAt (fun z : ℂ => -z * (v : ℂ)) (-1 * (v : ℂ)) z :=
      ((hasDerivAt_id' z).neg).mul_const (v : ℂ)
    have h := (h1.cexp).const_mul (((dPpoly ((V - v) / ly) : ℝ) : ℂ))
    exact h.congr_deriv (by ring)
theorem inner_one {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * 1)
      = ((ly * Ppoly (V / ly) : ℝ) : ℂ) := by
  simp only [mul_one]
  have hc := Distinct67.WPCSrc.continuous_dPpoly
  rw [BHB.MTP.LR2.integral_ofReal_eq (F := fun v => -ly * Ppoly ((V - v) / ly))
    (f := fun v => dPpoly ((V - v) / ly))
    (fun v => ((BHB.MTP.LR2.hasDerivAt_comp_sub_div ly V v (hasDerivAt_Ppoly _)).const_mul
      (-ly)).congr_deriv (by field_simp))
    (by fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Ppoly_zero]
  ring
theorem inner_id {ly : ℝ} (hly : ly ≠ 0) (V : ℝ) :
    (∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (v : ℂ))
      = ((ly ^ 2 * PPpoly (V / ly) : ℝ) : ℂ) := by
  simp only [← Complex.ofReal_mul]
  have hc := Distinct67.WPCSrc.continuous_dPpoly
  have hd : ∀ v : ℝ, HasDerivAt
      (fun v => -ly * v * Ppoly ((V - v) / ly) - ly ^ 2 * PPpoly ((V - v) / ly))
      (dPpoly ((V - v) / ly) * v) v := by
    intro v
    have h1 := ((hasDerivAt_id' v).const_mul (-ly)).mul
      (BHB.MTP.LR2.hasDerivAt_comp_sub_div ly V v (hasDerivAt_Ppoly ((V - v) / ly)))
    have h2 := (BHB.MTP.LR2.hasDerivAt_comp_sub_div ly V v
      (hasDerivAt_PPpoly ((V - v) / ly))).const_mul (ly ^ 2)
    refine (h1.sub h2).congr_deriv ?_
    field_simp
    ring
  rw [BHB.MTP.LR2.integral_ofReal_eq hd (by fun_prop)]
  congr 1
  rw [sub_self, sub_zero, zero_div, Ppoly_zero, PPpoly_zero]
  ring
end LR2
end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcBasic
section Src_Distinct67_WPC_Tap
open MeasureTheory
open scoped BigOperators Real
noncomputable section
namespace Distinct67.WPC
structure Tap where
  P : Polynomial ℝ
  zero : P.eval 0 = 0
  mem : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.eval x ∧ P.eval x ≤ 1
  dmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ P.derivative.eval x ∧ P.derivative.eval x ≤ 3 / 2
  ddmem : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.derivative.derivative.eval x| ≤ 1
theorem poly_contDiff (p : Polynomial ℝ) (n : WithTop ℕ∞) : ContDiff ℝ n (fun x : ℝ => p.eval x) := by
  have h := Polynomial.contDiff_aeval (𝕜 := ℝ) p n
  simpa [Polynomial.coe_aeval_eq_eval] using h
theorem poly_hasDerivAt_integral (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    HasDerivAt (fun x => ∫ t in (0 : ℝ)..x, f t) (f x) x :=
  (hf.integral_hasStrictDerivAt 0 x).hasDerivAt
end Distinct67.WPC
set_option Elab.async false
open Distinct67.WPC
gt_def BHB.Ppoly := fun g x => g.P.eval x
gt_def BHB.MT.dPpoly := fun g x => g.P.derivative.eval x
gt_def Distinct67.WPCSrc.ddPpoly := fun g x => g.P.derivative.derivative.eval x
gt_def BHB.MT.PPpoly := fun g x => ∫ t in (0 : ℝ)..x, g.P.eval t
gt_def BHB.MTP.LR2.SPpoly := fun g x => ∫ t in (0 : ℝ)..x, g.P.eval t ^ 2
gt_theorem BHB.MT.Ppoly_zero := fun g => g.zero
gt_theorem BHB.MT.Ppoly_mem := fun g _ h0 h1 => g.mem _ ⟨h0, h1⟩
gt_theorem BHB.Red.BD.Ppoly_mem_Icc := fun g _ h0 h1 => g.mem _ ⟨h0, h1⟩
gt_theorem BHB.Arith.Asm.Ppoly_mem_Icc := fun g _ h0 h1 => g.mem _ ⟨h0, h1⟩
gt_theorem BHB.MT.dPpoly_mem := fun g _ h0 h1 => g.dmem _ ⟨h0, h1⟩
gt_theorem Distinct67.WPCSrc.abs_ddPpoly_le := fun g _ h0 h1 => g.ddmem _ ⟨h0, h1⟩
gt_theorem BHB.MT.hasDerivAt_Ppoly := fun g x => Polynomial.hasDerivAt g.P x
gt_theorem Distinct67.WPCSrc.hasDerivAt_dPpoly' := fun g x => Polynomial.hasDerivAt g.P.derivative x
gt_theorem BHB.MT.contDiff_Ppoly := fun g => poly_contDiff g.P 2
gt_theorem Distinct67.WPCSrc.contDiff_dPpoly := fun g => poly_contDiff g.P.derivative 1
gt_theorem Distinct67.WPCSrc.continuous_ddPpoly := fun g => g.P.derivative.derivative.continuous
gt_theorem BHB.MT.PPpoly_zero := fun _ => intervalIntegral.integral_same
gt_theorem BHB.MT.hasDerivAt_PPpoly := fun g x => poly_hasDerivAt_integral _ g.P.continuous x
gt_theorem BHB.MTP.LR2.SPpoly_zero := fun _ => intervalIntegral.integral_same
gt_theorem BHB.MTP.LR2.hasDerivAt_SPpoly := fun g x =>
  poly_hasDerivAt_integral (fun t => g.P.eval t ^ 2) (g.P.continuous.pow 2) x
#gt_transport Distinct67.WPCSrc.P1c Distinct67.WPCSrc.Ic Distinct67.WPCSrc.I2c Distinct67.WPCSrc.Jc
  Distinct67.WPCSrc.cM' Distinct67.WPCSrc.cP' Distinct67.WPCSrc.c2' Distinct67.WPCSrc.leadPoly'
  Distinct67.WPCSrc.Xi' Distinct67.WPCSrc.kap' Distinct67.WPCSrc.GA2'
gt_def BHB.cM := Distinct67.WPC.Distinct67.WPCSrc.cM'
gt_def BHB.cP := Distinct67.WPC.Distinct67.WPCSrc.cP'
gt_def BHB.c2 := Distinct67.WPC.Distinct67.WPCSrc.c2'
gt_def BHB.MTP.leadPoly := Distinct67.WPC.Distinct67.WPCSrc.leadPoly'
gt_def BHB.MTP.Xi := Distinct67.WPC.Distinct67.WPCSrc.Xi'
gt_def BHB.M2.kap := Distinct67.WPC.Distinct67.WPCSrc.kap'
gt_def BHB.MTP.AQ.GA2 := Distinct67.WPC.Distinct67.WPCSrc.GA2'
gt_theorem Distinct67.WPCSrc.cM_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.cP_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.c2_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.leadPoly_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.Xi_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.kap_eq' := fun _ => rfl
gt_theorem Distinct67.WPCSrc.GA2_eq' := fun _ => rfl
#gt_transport Distinct67.WPCSrc.LB.continuous_Ppoly Distinct67.WPCSrc.LB.continuous_dPpoly
  Distinct67.WPCSrc.LR1.continuous_dPpoly Distinct67.WPCSrc.DL.continuous_dF Distinct67.WPCSrc.Qr_zero
  Distinct67.WPCSrc.contDiff_Qr Distinct67.WPCSrc.DG.contDiff_dF Distinct67.WPCSrc.AQ.contDiff_dPolyF
  Distinct67.WPCSrc.LR2.continuous_dP_param Distinct67.WPCSrc.LR2.continuous_dP_param'
  Distinct67.WPCSrc.LR2.continuous_AAm' Distinct67.WPCSrc.LR2.hasDerivAt_inner Distinct67.WPCSrc.LR2.inner_one
  Distinct67.WPCSrc.LR2.inner_id
gt_theorem BHB.MTP.LB.continuous_Ppoly := Distinct67.WPC.Distinct67.WPCSrc.LB.continuous_Ppoly
gt_theorem BHB.MTP.LB.continuous_dPpoly := Distinct67.WPC.Distinct67.WPCSrc.LB.continuous_dPpoly
gt_theorem BHB.MTP.LR1.continuous_dPpoly := Distinct67.WPC.Distinct67.WPCSrc.LR1.continuous_dPpoly
gt_theorem BHB.M2.DL.continuous_dF := Distinct67.WPC.Distinct67.WPCSrc.DL.continuous_dF
gt_theorem BHB.M2.Qr_zero := Distinct67.WPC.Distinct67.WPCSrc.Qr_zero
gt_theorem BHB.M2.contDiff_Qr := Distinct67.WPC.Distinct67.WPCSrc.contDiff_Qr
gt_theorem BHB.M2.DG.contDiff_dF := Distinct67.WPC.Distinct67.WPCSrc.DG.contDiff_dF
gt_theorem BHB.MTP.AQ.contDiff_dPolyF := Distinct67.WPC.Distinct67.WPCSrc.AQ.contDiff_dPolyF
gt_theorem BHB.MTP.LR2.continuous_dP_param := Distinct67.WPC.Distinct67.WPCSrc.LR2.continuous_dP_param
gt_theorem BHB.MTP.LR2.continuous_dP_param' := Distinct67.WPC.Distinct67.WPCSrc.LR2.continuous_dP_param'
gt_theorem BHB.MTP.LR2.continuous_AAm' := Distinct67.WPC.Distinct67.WPCSrc.LR2.continuous_AAm'
gt_theorem BHB.MTP.LR2.hasDerivAt_inner := Distinct67.WPC.Distinct67.WPCSrc.LR2.hasDerivAt_inner
gt_theorem BHB.MTP.LR2.inner_one := Distinct67.WPC.Distinct67.WPCSrc.LR2.inner_one
gt_theorem BHB.MTP.LR2.inner_id := Distinct67.WPC.Distinct67.WPCSrc.LR2.inner_id
end
end Src_Distinct67_WPC_Tap
section Src_Distinct67_WPC_SrcAQ
open MeasureTheory Complex
open scoped BigOperators ArithmeticFunction ArithmeticFunction.Moebius Nat Real
noncomputable section
namespace Distinct67.WPCSrc
open BHB BHB.MT BHB.MTP
namespace AQ
theorem hasDerivAt_dPolyC' (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ))
      (((ddPpoly ((V - v) / ly) / ly ^ 2) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := (hasDerivAt_dPpoly' ((V - v) / ly)).comp v h1
  have h3 := ((h2.div_const ly).neg).ofReal_comp
  refine h3.congr_deriv ?_
  push_cast
  ring
theorem hasDerivAt_dPolyF' (ly V v : ℝ) :
    HasDerivAt (fun v : ℝ => ((dPpoly ((V - v) / ly) : ℝ) : ℂ))
      (((-(ddPpoly ((V - v) / ly)) / ly) : ℝ) : ℂ) v := by
  have h1 : HasDerivAt (fun v : ℝ => (V - v) / ly) (-1 / ly) v := by
    have := ((hasDerivAt_id' v).const_sub V).div_const ly
    simpa using this
  have h2 := ((hasDerivAt_dPpoly' ((V - v) / ly)).comp v h1).ofReal_comp
  refine h2.congr_deriv ?_
  push_cast
  ring
theorem hasDerivAt_GA1 (ly : ℝ) (lam : ℂ) (V v : ℝ) :
    HasDerivAt (BHB.MTP.AQ.GA1 ly lam V) (BHB.MTP.AQ.GA2 ly lam V v) v := by
  have h1 := ((BHB.MTP.AQ.hasDerivAt_expNeg lam v).const_mul (-lam)).mul
    (BHB.MTP.AQ.hasDerivAt_PolyC ly V v)
  have h2 := (BHB.MTP.AQ.hasDerivAt_expNeg lam v).mul (hasDerivAt_dPolyC' ly V v)
  have h := h1.add h2
  have e : BHB.MTP.AQ.GA1 ly lam V = (fun v : ℝ =>
      -lam * exp (-lam * (v : ℂ)) * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + exp (-lam * (v : ℂ)) * ((-(dPpoly ((V - v) / ly) / ly) : ℝ) : ℂ)) := rfl
  rw [e]
  refine h.congr_deriv ?_
  rw [GA2_eq']
  unfold GA2'
  push_cast
  ring
theorem deriv_GA1 (ly : ℝ) (lam : ℂ) (V : ℝ) :
    deriv (BHB.MTP.AQ.GA1 ly lam V) = BHB.MTP.AQ.GA2 ly lam V :=
  funext fun v => (hasDerivAt_GA1 ly lam V v).deriv
theorem Ppoly_C2_bound : ∀ x ∈ Set.Icc (0 : ℝ) 1,
    |Ppoly x| + |deriv Ppoly x| + |deriv (deriv Ppoly) x| ≤ 4 := by
  intro x hx
  obtain ⟨h0, h1⟩ := Ppoly_mem hx.1 hx.2
  obtain ⟨h2, h3⟩ := dPpoly_mem hx.1 hx.2
  have e2 := abs_ddPpoly_le hx.1 hx.2
  rw [deriv_Ppoly, deriv_dPpoly', abs_of_nonneg h0, abs_of_nonneg h2]
  linarith
end AQ
theorem GA_facts {ly : ℝ} (hly : 0 < ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1 / 10) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) :
    ContDiff ℝ 2 (GA ly lam V) ∧ GA ly lam V V = 0 ∧ -(deriv (GA ly lam V) 0) = AAm ly lam V ∧
    ‖deriv (GA ly lam V) 0‖ ≤ 2 / ly ∧
    ∀ v ∈ Set.Icc 0 V, ‖deriv (deriv (GA ly lam V)) v‖ ≤ 2 / ly ^ 2 := by
  have hlamn : ‖lam‖ ≤ (1 / 10) / ly := by
    rw [le_div_iff₀ hly]
    exact hlam
  have hx : ∀ v ∈ Set.Icc 0 V, 0 ≤ (V - v) / ly ∧ (V - v) / ly ≤ 1 := by
    intro v hv
    refine ⟨div_nonneg (by linarith [hv.2]) hly.le, ?_⟩
    rw [div_le_one hly]
    linarith [hv.1, hV.2]
  have e0 : BHB.MTP.AQ.GA1 ly lam V 0 = -(AAm ly lam V) := by
    unfold BHB.MTP.AQ.GA1 AAm
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_zero]
    push_cast
    ring
  refine ⟨BHB.MTP.AQ.contDiff_GA ly lam V, ?_, ?_, ?_, ?_⟩
  · unfold GA
    rw [sub_self, zero_div, Ppoly_zero]
    simp
  · rw [BHB.MTP.AQ.deriv_GA, e0, neg_neg]
  · rw [BHB.MTP.AQ.deriv_GA, e0, norm_neg]
    obtain ⟨hx0, hx1⟩ := hx 0 ⟨le_rfl, hV.1⟩
    rw [sub_zero] at hx0 hx1
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    unfold AAm
    have h1 : ‖((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 2) / ly := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hd0 hly.le)]
      exact div_le_div_of_nonneg_right hd1 hly.le
    have h2 : ‖lam * ((Ppoly (V / ly) : ℝ) : ℂ)‖ ≤ (1 / 10) / ly := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      calc ‖lam‖ * Ppoly (V / ly) ≤ ‖lam‖ * 1 := mul_le_mul_of_nonneg_left hP1 (norm_nonneg _)
        _ ≤ (1 / 10) / ly := by rw [mul_one]; exact hlamn
    refine (norm_add_le _ _).trans ?_
    have : (3 / 2) / ly + (1 / 10) / ly ≤ 2 / ly := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by norm_num) hly.le
    linarith
  · intro v hv
    rw [BHB.MTP.AQ.deriv_GA, AQ.deriv_GA1, GA2_eq']
    obtain ⟨hx0, hx1⟩ := hx v hv
    obtain ⟨hP0, hP1⟩ := Ppoly_mem hx0 hx1
    obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
    have hdd := abs_ddPpoly_le hx0 hx1
    unfold GA2'
    have hE := BHB.MTP.AQ.norm_expNeg_le hlam hv.1 (hv.2.trans hV.2)
    have hly2 : 0 < ly ^ 2 := by positivity
    have h1 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)‖ ≤ (1 / 100) / ly ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hP0]
      have : ‖lam‖ ^ 2 ≤ ((1 / 10) / ly) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hlamn 2
      calc ‖lam‖ ^ 2 * Ppoly ((V - v) / ly) ≤ ((1 / 10) / ly) ^ 2 * 1 :=
            mul_le_mul this hP1 hP0 (by positivity)
        _ = (1 / 100) / ly ^ 2 := by rw [mul_one, div_pow]; norm_num
    have h2 : ‖2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)‖ ≤ (3 / 10) / ly ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg hd0 hly.le)]
      have h3 : dPpoly ((V - v) / ly) / ly ≤ (3 / 2) / ly :=
        div_le_div_of_nonneg_right hd1 hly.le
      have h4 : ‖(2 : ℂ)‖ * ‖lam‖ ≤ 2 * ((1 / 10) / ly) := by
        rw [Complex.norm_ofNat]
        linarith
      calc ‖(2 : ℂ)‖ * ‖lam‖ * (dPpoly ((V - v) / ly) / ly)
          ≤ 2 * ((1 / 10) / ly) * ((3 / 2) / ly) :=
            mul_le_mul h4 h3 (div_nonneg hd0 hly.le) (by positivity)
        _ = (3 / 10) / ly ^ 2 := by ring
    have h3 : ‖((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ)‖ ≤ 1 / ly ^ 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly2]
      exact div_le_div_of_nonneg_right hdd hly2.le
    have h4 : ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)
          + ((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (131 / 100) / ly ^ 2 := by
      refine (norm_add_le _ _).trans ?_
      refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
      have : (1 / 100) / ly ^ 2 + (3 / 10) / ly ^ 2 + 1 / ly ^ 2 = (131 / 100) / ly ^ 2 := by
        ring
      linarith
    rw [norm_mul]
    calc ‖exp (-lam * (v : ℂ))‖ * ‖lam ^ 2 * ((Ppoly ((V - v) / ly) : ℝ) : ℂ)
        + 2 * lam * ((dPpoly ((V - v) / ly) / ly : ℝ) : ℂ)
          + ((ddPpoly ((V - v) / ly) / ly ^ 2 : ℝ) : ℂ)‖
        ≤ (10 / 9) * ((131 / 100) / ly ^ 2) :=
          mul_le_mul hE h4 (norm_nonneg _) (by norm_num)
      _ ≤ 2 / ly ^ 2 := by
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right (by norm_num) hly2.le
namespace LB
theorem hasDerivAt_AAm' (ly : ℝ) (lam : ℂ) (V : ℝ) :
    HasDerivAt (AAm ly lam)
      (((ddPpoly (V / ly) / ly / ly : ℝ) : ℂ) + lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)) V := by
  have h1 : HasDerivAt (fun V : ℝ => dPpoly (V / ly) / ly) (ddPpoly (V / ly) / ly / ly) V :=
    (BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_dPpoly' (V / ly))).div_const ly
  have h2 := BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))
  have hfun : AAm ly lam = fun V : ℝ =>
      ((dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact h1.ofReal_comp.fun_add (h2.ofReal_comp.const_mul lam)
def Fn (ly : ℝ) (x : ℝ) : ℂ := ((dPpoly (-x / ly) : ℝ) : ℂ)
theorem hasDerivAt_Fn (ly x : ℝ) :
    HasDerivAt (Fn ly) (((ddPpoly (-x / ly) * (-1 / ly) : ℝ)) : ℂ) x := by
  have h1 : HasDerivAt (fun x : ℝ => -x / ly) (-1 / ly) x := ((hasDerivAt_id' x).neg).div_const ly
  exact ((hasDerivAt_dPpoly' (-x / ly)).comp x h1).ofReal_comp
theorem contDiff_Fn (ly : ℝ) : ContDiff ℝ 1 (Fn ly) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  exact h1.comp (contDiff_dPpoly.comp (contDiff_neg.div_const ly))
theorem inner_eq_Jfun (ly : ℝ) (k : ℝ → ℂ) :
    (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * k v)
      = (BHB.MTP.Jfun (Fn ly) k 0) ∘ (fun V => -V) := by
  funext V
  simp only [Function.comp, BHB.MTP.Jfun]
  rw [show (0 : ℝ) - -V = V by ring]
  refine intervalIntegral.integral_congr fun u _ => ?_
  simp only [Fn]
  rw [show -(-V + u) / ly = (V - u) / ly by ring]
theorem hasDerivAt_inner' (ly : ℝ) {k : ℝ → ℂ} (hk : Continuous k) (V : ℝ) :
    HasDerivAt (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * k v)
      (((dPpoly 0 : ℝ) : ℂ) * k V
        + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * k v) V := by
  have hJ := BHB.MTP.hasDerivAt_Jfun (contDiff_Fn ly) hk 0 (-V)
  have hcomp := hJ.scomp V (hasDerivAt_neg V)
  rw [inner_eq_Jfun]
  refine hcomp.congr_deriv ?_
  rw [show (0 : ℝ) - -V = V by ring, neg_one_smul]
  have hd : ∀ x, deriv (Fn ly) x = (((ddPpoly (-x / ly) * (-1 / ly) : ℝ)) : ℂ) :=
    fun x => (hasDerivAt_Fn ly x).deriv
  simp only [hd]
  have hi : (∫ u in (0 : ℝ)..V, ((ddPpoly (-(-V + u) / ly) * (-1 / ly) : ℝ) : ℂ) * k u)
      = ((-1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * k v := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    show ((ddPpoly (-(-V + u) / ly) * (-1 / ly) : ℝ) : ℂ) * k u
      = ((-1 / ly : ℝ) : ℂ) * (((ddPpoly ((V - u) / ly) : ℝ) : ℂ) * k u)
    rw [show -(-V + u) / ly = (V - u) / ly by ring]
    push_cast
    ring
  rw [hi]
  simp only [Fn, neg_zero, zero_div]
  push_cast
  ring
theorem contDiff_inner (ly : ℝ) {k : ℝ → ℂ} (hk : Continuous k) :
    ContDiff ℝ 1 (fun V : ℝ => ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * k v) := by
  rw [inner_eq_Jfun]
  exact (BHB.MTP.contDiff_Jfun (contDiff_Fn ly) hk 0).comp contDiff_neg
theorem hasDerivAt_QQm' (ly : ℝ) (ε α ν β w : ℂ) (V : ℝ) :
    HasDerivAt (QQm ly ε α ν β w)
      (((1 / ly : ℝ) : ℂ) * (((ddPpoly (V / ly) / ly : ℝ) : ℂ)
        + (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V
          + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
              ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v))) V := by
  have h1 := (BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_dPpoly' (V / ly))).ofReal_comp
  have h2 := hasDerivAt_inner' ly (BHB.MTP.continuous_Dker ε α ν β w) V
  have hfun : QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * ((dPpoly (V / ly) : ℝ)
      + ∫ v in (0 : ℝ)..V, (dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v) := rfl
  rw [hfun]
  exact (h1.add h2).const_mul _
end LB
theorem contDiff_AAm (ly : ℝ) (lam : ℂ) : ContDiff ℝ 1 (AAm ly lam) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have hd : ContDiff ℝ 1 (fun V : ℝ => dPpoly (V / ly) / ly) :=
    (contDiff_dPpoly.comp (contDiff_id.div_const ly)).div_const ly
  have hp : ContDiff ℝ 1 (fun V : ℝ => Ppoly (V / ly)) :=
    (contDiff_Ppoly.of_le (by norm_num)).comp (contDiff_id.div_const ly)
  have hfun : AAm ly lam = fun V : ℝ =>
      ((dPpoly (V / ly) / ly : ℝ) : ℂ) + lam * ((Ppoly (V / ly) : ℝ) : ℂ) := rfl
  rw [hfun]
  exact (h1.comp hd).add (contDiff_const.mul (h1.comp hp))
theorem norm_deriv_AAm_le {ly : ℝ} (hly : 1 ≤ ly) {lam : ℂ} (hlam : ‖lam‖ * ly ≤ 1) {V : ℝ}
    (hV : V ∈ Set.Icc 0 ly) : ‖deriv (AAm ly lam) V‖ ≤ 3 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  obtain ⟨hx0, hx1⟩ := BHB.MTP.LB.div_mem hly0 hV
  obtain ⟨hd0, hd1⟩ := dPpoly_mem hx0 hx1
  have hdd := abs_ddPpoly_le hx0 hx1
  have hlam' : ‖lam‖ ≤ 1 / ly := by
    rw [le_div_iff₀ hly0]
    exact hlam
  rw [(LB.hasDerivAt_AAm' ly lam V).deriv]
  have h1 : ‖((ddPpoly (V / ly) / ly / ly : ℝ) : ℂ)‖ ≤ 1 / ly ^ 2 := by
    rw [Complex.norm_real, Real.norm_eq_abs, div_div, abs_div, abs_of_pos (by positivity : 0 < ly * ly),
      ← sq]
    exact div_le_div_of_nonneg_right hdd (by positivity)
  have h2 : ‖lam * ((dPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 3 / 2 / ly ^ 2 := by
    rw [norm_mul, Complex.norm_of_nonneg (div_nonneg hd0 hly0.le)]
    calc ‖lam‖ * (dPpoly (V / ly) / ly) ≤ 1 / ly * (3 / 2 / ly) :=
          mul_le_mul hlam' (div_le_div_of_nonneg_right hd1 hly0.le)
            (div_nonneg hd0 hly0.le) (by positivity)
      _ = 3 / 2 / ly ^ 2 := by
          field_simp
  have h3 : (1 : ℝ) / ly ^ 2 + 3 / 2 / ly ^ 2 ≤ 3 / ly ^ 2 := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans h3)
theorem contDiff_QQm (ly : ℝ) (ε α ν β w : ℂ) : ContDiff ℝ 1 (QQm ly ε α ν β w) := by
  have h1 : ContDiff ℝ 1 (fun v : ℝ => (v : ℂ)) := Complex.ofRealCLM.contDiff
  have hd : ContDiff ℝ 1 (fun V : ℝ => ((dPpoly (V / ly) : ℝ) : ℂ)) :=
    h1.comp (contDiff_dPpoly.comp (contDiff_id.div_const ly))
  have hI := LB.contDiff_inner ly (BHB.MTP.continuous_Dker ε α ν β w)
  have hfun : QQm ly ε α ν β w = fun V : ℝ => ((1 / ly : ℝ) : ℂ) * ((dPpoly (V / ly) : ℝ)
      + ∫ v in (0 : ℝ)..V, (dPpoly ((V - v) / ly) : ℝ) * Dker ε α ν β w v) := rfl
  rw [hfun]
  exact contDiff_const.mul (hd.add hI)
theorem norm_deriv_QQm_le {ρ ly : ℝ} (hly : 1 ≤ ly) (hρ : 0 < ρ) (hρly : ρ * ly ≤ 1 / 100)
    {ε α ν β w : ℂ} (hε : ‖ε‖ ≤ 6 * ρ) (hα : ‖α‖ ≤ ρ) (hν : ‖ν‖ ≤ ρ) (hβ : ‖β‖ ≤ ρ)
    (hw : ‖w‖ ≤ ρ) {V : ℝ} (hV : V ∈ Set.Icc 0 ly) :
    ‖deriv (QQm ly ε α ν β w) V‖ ≤ 2 / ly ^ 2 := by
  have hly0 : 0 < ly := by linarith
  have ht0 : (0 : ℝ) ≤ 1 / ly := by positivity
  obtain ⟨hx0, hx1⟩ := BHB.MTP.LB.div_mem hly0 hV
  have hdd := abs_ddPpoly_le hx0 hx1
  obtain ⟨hz0, hz1⟩ := dPpoly_mem (le_refl (0 : ℝ)) zero_le_one
  have hDV : ‖Dker ε α ν β w V‖ ≤ 20 * ρ := norm_Dker_le hρ hρly hε hα hν hβ hw hV
  have hρV : ρ * V ≤ 1 / 100 := (mul_le_mul_of_nonneg_left hV.2 hρ.le).trans hρly
  have hρ' : ρ ≤ 1 / 100 * (1 / ly) := by
    rw [← div_eq_mul_one_div, le_div_iff₀ hly0]
    exact hρly
  have hI0 : ‖∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
      ≤ 20 * ρ * V := by
    have h : ‖∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖
        ≤ 1 * (20 * ρ) * |V - 0| := by
      refine intervalIntegral.norm_integral_le_of_norm_le_const fun v hv => ?_
      rw [Set.uIoc_of_le hV.1] at hv
      have hy0 : 0 ≤ (V - v) / ly := div_nonneg (by linarith [hv.2]) hly0.le
      have hy1 : (V - v) / ly ≤ 1 := (div_le_one hly0).2 (by linarith [hv.1, hV.2])
      have he := abs_ddPpoly_le hy0 hy1
      have hDv : ‖Dker ε α ν β w v‖ ≤ 20 * ρ :=
        norm_Dker_le hρ hρly hε hα hν hβ hw ⟨hv.1.le, hv.2.trans hV.2⟩
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul he hDv (norm_nonneg _) (by norm_num)
    rw [sub_zero, abs_of_nonneg hV.1] at h
    linarith
  rw [(LB.hasDerivAt_QQm' ly ε α ν β w V).deriv]
  have h1 : ‖((ddPpoly (V / ly) / ly : ℝ) : ℂ)‖ ≤ 1 / ly := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hly0]
    exact div_le_div_of_nonneg_right hdd hly0.le
  have h2 : ‖((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V‖ ≤ 3 / 2 * (20 * ρ) := by
    rw [norm_mul, Complex.norm_of_nonneg hz0]
    exact mul_le_mul hz1 hDV (norm_nonneg _) (by norm_num)
  have h3 : ‖((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
        ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v‖ ≤ 1 / ly * (20 * ρ * V) := by
    rw [norm_mul, Complex.norm_of_nonneg ht0]
    exact mul_le_mul_of_nonneg_left hI0 ht0
  have h4 : 1 / ly * (20 * ρ * V) ≤ 1 / ly * (20 / 100) :=
    mul_le_mul_of_nonneg_left (by linarith) ht0
  have hsum : ‖((ddPpoly (V / ly) / ly : ℝ) : ℂ) + (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V
      + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
          ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)‖ ≤ 2 * (1 / ly) := by
    refine (norm_add_le _ _).trans ?_
    have h23 := norm_add_le (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V)
      (((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V, ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)
    linarith
  rw [norm_mul, Complex.norm_of_nonneg ht0]
  calc 1 / ly * ‖((ddPpoly (V / ly) / ly : ℝ) : ℂ) + (((dPpoly 0 : ℝ) : ℂ) * Dker ε α ν β w V
        + ((1 / ly : ℝ) : ℂ) * ∫ v in (0 : ℝ)..V,
            ((ddPpoly ((V - v) / ly) : ℝ) : ℂ) * Dker ε α ν β w v)‖
      ≤ 1 / ly * (2 * (1 / ly)) := mul_le_mul_of_nonneg_left hsum ht0
    _ = 2 / ly ^ 2 := by ring
theorem QQn_asymp {C₀ : ℝ} (hM : MobiusHyp C₀) : ∃ C y₀ : ℝ, 0 ≤ C ∧ ∀ y ≥ y₀, ∀ ρ : ℝ, 0 < ρ →
    ρ * Real.log y ≤ 1 / 100 → ∀ ε α ν β w : ℂ, ‖ε‖ ≤ 6 * ρ → ‖α‖ ≤ ρ → ‖ν‖ ≤ ρ → ‖β‖ ≤ ρ →
    ‖w‖ ≤ ρ → ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ y →
    ‖QQn y ε α ν β w n
        - (((n : ℝ) / φ n : ℝ) : ℂ) * QQm (Real.log y) ε α ν β w (Real.log (y / n))‖
      ≤ C * (mobiusF (1 / 32) n
            * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
          + (n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) := by
  obtain ⟨A, hA⟩ := LLsum_asymp hM
  obtain ⟨Kd, hKd⟩ := norm_delta_le
  obtain ⟨Cd, hCd0, hCd⟩ := sum_delta_le Kd
  obtain ⟨Cp, hCp0, hCp⟩ := pert_sum
  have hA0 : 0 ≤ |A| := abs_nonneg A
  refine ⟨4 * |A| * (1 + 2 * Cd) + 5 / 2 * Cp, 3, by positivity, ?_⟩
  intro y hy ρ hρ hρly ε α ν β w hε hα hν hβ hw n hn hny
  have hy0 : 0 < y := by linarith
  have hy1 : (1 : ℝ) < y := by linarith
  have hy2 : (2 : ℝ) ≤ y := by linarith
  have hly1 : 1 ≤ Real.log y := by
    have h := Real.exp_one_lt_d9
    have h' : Real.exp 1 ≤ y := by linarith
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos 1) h'
  have hly : 0 < Real.log y := by linarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hz : 1 ≤ y / n := (one_le_div hn0).mpr hny
  have hz0 : 0 < y / n := by linarith
  have hV0 : 0 ≤ Real.log (y / n) := Real.log_nonneg hz
  have hVly : Real.log (y / n) ≤ Real.log y :=
    Real.log_le_log hz0 (div_le_self hy0.le (by exact_mod_cast hn))
  have hN1 : 1 ≤ ⌊y / n⌋₊ := Nat.le_floor (by exact_mod_cast hz)
  have hρl : ρ / Real.log y ≤ 1 / Real.log y ^ 2 := by
    rw [div_le_div_iff₀ hly (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hρly hly.le]
  have hFn0 : 0 < mobiusF (1 / 32) n := mobiusF_pos (by norm_num) n
  have hr0 : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) := Real.rpow_nonneg (div_nonneg hn0.le hy0.le) _
  have hrz : ((n : ℝ) / y) ^ (1 / 32 : ℝ) * (y / n) ^ (1 / 32 : ℝ) = 1 := by
    rw [← Real.mul_rpow (div_nonneg hn0.le hy0.le) hz0.le, div_mul_div_comm, mul_comm (n : ℝ) y,
      div_self (by positivity), Real.one_rpow]
  have hly2 : 0 ≤ 1 / Real.log y ^ 2 := div_nonneg zero_le_one (pow_nonneg hly.le 2)
  have hrl : 0 ≤ ((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y := div_nonneg hr0 hly.le
  have hc0 : 0 ≤ (n : ℝ) / φ n := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hl0 : 0 ≤ 1 / Real.log y := div_nonneg zero_le_one hly.le
  have hvar := AQ.varpi_nonneg n
  have hdl : ∀ p : ℕ, p.Prime → Real.log p ≤ Real.log y →
      0 ≤ ‖1 - taup ε α ν β w p‖ ∧ ‖1 - taup ε α ν β w p‖ ≤ Kd * ρ * Real.log p := by
    intro p hp hpl
    exact ⟨norm_nonneg _, hKd ρ p hp hρ ((mul_le_mul_of_nonneg_left hpl hρ.le).trans hρly)
      ε α ν β w hε hα hν hβ hw⟩
  obtain ⟨hT0, hT1⟩ := hCd (Real.log y) ρ (y / n) hly1 hρ hρly hz hVly
    (fun p => ‖1 - taup ε α ν β w p‖) hdl
  have hsub : (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n)
      ⊆ (Finset.Icc 1 ⌊y / n⌋₊).filter Squarefree := by
    intro q hq
    rw [Finset.mem_filter] at hq ⊢
    exact ⟨hq.1, hq.2.1⟩
  have hS0 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q / (q : ℝ) ≤ Cd := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans hT0
    exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
      (mobiusF_pos (by norm_num) q).le) (Nat.cast_nonneg q)
  have hS1 : ∑ q ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      (∏ p ∈ q.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q
        * (q : ℝ) ^ ((1 / 32 : ℝ) - 1) ≤ 1 + Cd * ρ * (y / n) ^ (1 / 32 : ℝ) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ => ?_).trans ?_
    · exact mul_nonneg (mul_nonneg (Finset.prod_nonneg fun p _ => norm_nonneg _)
        (mobiusF_pos (by norm_num) q).le) (Real.rpow_nonneg (Nat.cast_nonneg q) _)
    · rw [AQ.sum_sqfree_Icc_one _ hN1]
      simp only [Nat.primeFactors_one, Finset.prod_empty, mobiusF_one, Nat.cast_one,
        Real.one_rpow, mul_one]
      linarith
  have hterm : ∀ q₁ ∈ (Finset.Icc 1 ⌊y / n⌋₊).filter (fun q => Squarefree q ∧ Nat.Coprime q n),
      ‖(∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((LLsum Ppoly y ((n : ℝ) * q₁) (n * q₁) 0 : ℝ) : ℂ)
          - (∏ p ∈ q₁.primeFactors, (1 - taup ε α ν β w p)) / (q₁ : ℂ)
            * ((((n * q₁ : ℕ) : ℝ) / φ (n * q₁)
              * dPpoly (Real.log (y / ((n : ℝ) * q₁)) / Real.log y) / Real.log y : ℝ) : ℂ)‖
        ≤ 4 * |A| * mobiusF (1 / 32) n
          * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  * (q₁ : ℝ) ^ ((1 / 32 : ℝ) - 1))
            + 1 / Real.log y ^ 2
              * ((∏ p ∈ q₁.primeFactors, ‖1 - taup ε α ν β w p‖) * mobiusF (1 / 32) q₁
                  / (q₁ : ℝ))) := by
    intro q₁ hq₁
    rw [Finset.mem_filter, Finset.mem_Icc] at hq₁
    obtain ⟨⟨hq1, hqN⟩, -, hcop⟩ := hq₁
    have hq1' : (1 : ℝ) ≤ q₁ := by exact_mod_cast hq1
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hkk1 : (1 : ℝ) ≤ (n : ℝ) * q₁ := by nlinarith
    have hkky : (n : ℝ) * q₁ ≤ y := by
      have h1 : (q₁ : ℝ) ≤ y / n := (Nat.cast_le.mpr hqN).trans (Nat.floor_le hz0.le)
      rw [le_div_iff₀ hn0] at h1
      linarith
    have hLL := (hA Ppoly 4 contDiff_Ppoly Ppoly_zero Distinct67.WPCSrc.AQ.Ppoly_C2_bound y hy2 ((n : ℝ) * q₁)
      hkk1 hkky (n * q₁) (Nat.mul_pos hn hq1)).1
    rw [deriv_Ppoly] at hLL
    exact AQ.term_le _ _ (norm_prod _ _) hy0 hly hn hq1 hcop hLL
  have hE1 := AQ.err1_sum_le hterm hS1 hS0 hrz hρl (mul_nonneg (by positivity) hFn0.le) hCd0 hrl hly2
  rw [Finset.sum_sub_distrib] at hE1
  have hP := hCp (Real.log y) ρ hly1 hρ hρly ε α ν β w hε hα hν hβ hw n hn (Real.log (y / n))
    ⟨hV0, hVly⟩ (fun v : ℝ => ((dPpoly ((Real.log (y / n) - v) / Real.log y) : ℝ) : ℂ))
    (AQ.contDiff_dPolyF _ _) (3 / 2) (1 / Real.log y)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      obtain ⟨h0, h1⟩ := dPpoly_mem hx0 hx1
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]
      exact h1)
    (by
      intro v hv
      have hx0 : 0 ≤ (Real.log (y / n) - v) / Real.log y := div_nonneg (by linarith [hv.2]) hly.le
      have hx1 : (Real.log (y / n) - v) / Real.log y ≤ 1 := by
        rw [div_le_one hly]
        linarith [hv.1]
      rw [(Distinct67.WPCSrc.AQ.hasDerivAt_dPolyF' _ _ v).deriv, Complex.norm_real, Real.norm_eq_abs,
        abs_div, abs_of_pos hly, div_le_div_iff_of_pos_right hly]
      rw [abs_neg]
      exact Distinct67.WPCSrc.abs_ddPpoly_le hx0 hx1)
  rw [Real.exp_log hz0] at hP
  simp only [sub_zero] at hP
  have hVl : Real.log (y / n) * (1 / Real.log y) ≤ 1 := by
    rw [mul_one_div, div_le_one hly]
    exact hVly
  have hE2 := AQ.err2_le hc0 hl0 (mul_nonneg (mul_nonneg hCp0 hρ.le) (by linarith)) hVl hP
  have hE1' := hE1.trans_eq (show 4 * |A| * mobiusF (1 / 32) n * (1 + 2 * Cd)
      * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)
      = 4 * |A| * (1 + 2 * Cd) * (mobiusF (1 / 32) n
        * (((n : ℝ) / y) ^ (1 / 32 : ℝ) / Real.log y + 1 / Real.log y ^ 2)) by ring)
  have hE2' := hE2.trans_eq (show 5 / 2 * (Cp * ρ * (1 + varpi n)) * ((n : ℝ) / φ n * (1 / Real.log y))
      = 5 / 2 * Cp * ((n : ℝ) / φ n * (1 + varpi n) * ρ / Real.log y) by ring)
  exact AQ.final_le (Qm := QQm (Real.log y) ε α ν β w (Real.log (y / n)))
    (QQn_eq_sum_LL hy1 ε α ν β w hn) (QQn_main_eq hy1 ε α ν β w hn) rfl
    hE1' hE2' (by positivity) (by positivity) (mul_nonneg hFn0.le (add_nonneg hrl hly2))
    (div_nonneg (mul_nonneg (mul_nonneg hc0 (by linarith)) hρ.le) hly.le)
end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcAQ
section Src_Distinct67_WPC_SrcLead
open MeasureTheory Complex
open scoped BigOperators Nat Real
noncomputable section
namespace Distinct67.WPCSrc
open BHB BHB.MT BHB.MTP
def JPprim (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, dPpoly t ^ 2
theorem hasDerivAt_JPprim (x : ℝ) : HasDerivAt JPprim (dPpoly x ^ 2) x :=
  ((continuous_dPpoly.pow 2).integral_hasStrictDerivAt 0 x).hasDerivAt
theorem JPprim_zero : JPprim 0 = 0 := intervalIntegral.integral_same
theorem JPprim_one : JPprim 1 = Jc := rfl
theorem continuous_PPpoly : Continuous PPpoly :=
  continuous_iff_continuousAt.2 fun x => (hasDerivAt_PPpoly x).continuousAt
theorem PPpoly_one' : PPpoly 1 = Ic := by
  unfold Ic
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_PPpoly x)
    (continuous_Ppoly.intervalIntegrable 0 1), PPpoly_zero, sub_zero]
theorem SPpoly_one' : BHB.MTP.LR2.SPpoly 1 = I2c := by
  unfold I2c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => BHB.MTP.LR2.hasDerivAt_SPpoly x)
    ((continuous_Ppoly.pow 2).intervalIntegrable 0 1), BHB.MTP.LR2.SPpoly_zero, sub_zero]
theorem L0c_eq' {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    L0c ly lam = (Jc : ℂ) / ly + lam * ((P1c ^ 2 / 2 : ℝ) : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have e : L0c ly lam = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) ^ 2 / ly ^ 2 : ℝ) : ℂ)
        + lam * ((Ppoly (V / ly) * dPpoly (V / ly) / ly : ℝ) : ℂ)) := by
    unfold L0c
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only [AAm]
    push_cast
    ring
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => JPprim (V / ly) / ly) (dPpoly (V / ly) ^ 2 / ly ^ 2) V := by
    intro V
    refine ((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_JPprim (V / ly))).div_const
      ly).congr_deriv ?_
    field_simp
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => Ppoly (V / ly) ^ 2 / 2)
      (Ppoly (V / ly) * dPpoly (V / ly) / ly) V := by
    intro V
    refine (((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  have hc := continuous_dPpoly
  have hp := continuous_Ppoly
  rw [e, BHB.MTP.LR2.integral_ofReal_add_mul lam h₁ h₂ (by fun_prop) (by fun_prop)]
  rw [div_self hly0, zero_div, JPprim_one, JPprim_zero, Ppoly_zero]
  unfold P1c
  push_cast
  ring
theorem Lfun_one' {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Lfun ly lam (fun _ => 1) = ((P1c ^ 2 / 2 : ℝ) : ℂ) + lam * ly * (I2c : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Lfun ly lam (fun _ => 1) = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) * Ppoly (V / ly) / ly : ℝ) : ℂ)
        + lam * ((Ppoly (V / ly) ^ 2 : ℝ) : ℂ)) := by
    unfold Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [BHB.MTP.LR2.inner_one hly0 V]
    simp only [AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt (fun V => Ppoly (V / ly) ^ 2 / 2)
      (dPpoly (V / ly) * Ppoly (V / ly) / ly) V := by
    intro V
    refine (((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).pow 2).div_const
      2).congr_deriv ?_
    norm_num
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly * BHB.MTP.LR2.SPpoly (V / ly)) (Ppoly (V / ly) ^ 2) V := by
    intro V
    refine ((BHB.MTP.LR2.hasDerivAt_comp_div ly V (BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly))).const_mul
      ly).congr_deriv ?_
    field_simp
  have hc := continuous_dPpoly
  have hp := continuous_Ppoly
  rw [e, BHB.MTP.LR2.integral_ofReal_add_mul lam h₁ h₂ (by fun_prop) (by fun_prop)]
  rw [div_self hly0, zero_div, Ppoly_zero, SPpoly_one', BHB.MTP.LR2.SPpoly_zero]
  unfold P1c
  push_cast
  ring
theorem Lfun_id' {ly : ℝ} (hly : 0 < ly) (lam : ℂ) :
    Lfun ly lam (fun v => (v : ℂ))
      = ly * ((P1c * Ic - I2c : ℝ) : ℂ) + lam * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ) := by
  have hly0 : ly ≠ 0 := hly.ne'
  have hlyc : (ly : ℂ) ≠ 0 := by exact_mod_cast hly0
  have e : Lfun ly lam (fun v => (v : ℂ)) = ∫ V in (0 : ℝ)..ly,
      (((dPpoly (V / ly) * PPpoly (V / ly) : ℝ) : ℂ)
        + lam * ((ly * Ppoly (V / ly) * PPpoly (V / ly) : ℝ) : ℂ)) := by
    unfold Lfun
    refine intervalIntegral.integral_congr fun V _ => ?_
    simp only
    rw [BHB.MTP.LR2.inner_id hly0 V]
    simp only [AAm]
    push_cast
    field_simp
  have h₁ : ∀ V : ℝ, HasDerivAt
      (fun V => ly * (Ppoly (V / ly) * PPpoly (V / ly) - BHB.MTP.LR2.SPpoly (V / ly)))
      (dPpoly (V / ly) * PPpoly (V / ly)) V := by
    intro V
    refine ((((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_Ppoly (V / ly))).mul
      (BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_PPpoly (V / ly)))).sub
      (BHB.MTP.LR2.hasDerivAt_comp_div ly V (BHB.MTP.LR2.hasDerivAt_SPpoly (V / ly)))).const_mul
        ly).congr_deriv ?_
    field_simp
    ring
  have h₂ : ∀ V : ℝ, HasDerivAt (fun V => ly ^ 2 * PPpoly (V / ly) ^ 2 / 2)
      (ly * Ppoly (V / ly) * PPpoly (V / ly)) V := by
    intro V
    refine ((((BHB.MTP.LR2.hasDerivAt_comp_div ly V (hasDerivAt_PPpoly (V / ly))).pow 2).const_mul
      (ly ^ 2)).div_const 2).congr_deriv ?_
    norm_num
    field_simp
  have hc := continuous_dPpoly
  have hp := continuous_Ppoly
  have hpp := continuous_PPpoly
  rw [e, BHB.MTP.LR2.integral_ofReal_add_mul lam h₁ h₂ (by fun_prop) (by fun_prop)]
  rw [div_self hly0, zero_div, Ppoly_zero, PPpoly_one', PPpoly_zero, SPpoly_one',
    BHB.MTP.LR2.SPpoly_zero]
  unfold P1c
  push_cast
  ring
theorem G1_nu_zero' {ly : ℝ} (hly : 0 < ly) (ε α w : ℂ) :
    G1 ly ε α 0 w
      = ((Jc : ℂ) / ly + (ε + w) * ((P1c ^ 2 / 2 : ℝ) : ℂ) + (α - w) * (((P1c ^ 2 / 2 : ℝ) : ℂ) + (ε + w) * ly * (I2c : ℂ)))
          / (ε * (ε + α) * ε) := by
  have hY : Yker α 0 w = fun _ => (α - w) * 1 :=
    funext fun v => by rw [Yker_nu_zero]; ring
  unfold G1
  rw [hY, LR2.Lfun_smul, Lfun_one' hly, L0c_eq' hly, add_zero]
theorem G1_w_zero' {ly : ℝ} (hly : 0 < ly) (ε α ν : ℂ) :
    G1 ly ε α ν 0
      = ((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ) + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) := by
  have hY : Lfun ly (ε + 0) (Yker α ν 0) = (α - ν) * PhiN ly ε ν := by
    rw [LR2.Lfun_congr' hly.le (ε + 0) (D₂ := fun v => (α - ν) * exp (-ν * v))
      (fun v hv => Yker_w_zero α ν hv.1), LR2.Lfun_smul, add_zero]
    rfl
  unfold G1
  rw [hY, L0c_eq' hly, add_zero]
theorem PhiN_zero' {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    PhiN ly ε 0 = ((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ) := by
  have e : PhiN ly ε 0 = Lfun ly ε (fun _ => 1) := by
    unfold PhiN
    congr 1
    funext v
    simp
  rw [e, Lfun_one' hly]
theorem deriv_PhiN_zero' {ly : ℝ} (hly : 0 < ly) (ε : ℂ) :
    deriv (PhiN ly ε) 0 = -(ly * ((P1c * Ic - I2c : ℝ) : ℂ) + ε * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ)) := by
  rw [(LR2.hasDerivAt_PhiN ly ε 0).deriv]
  have e : (∫ V in (0 : ℝ)..ly, AAm ly ε V * (((1 / ly : ℝ) : ℂ) *
      ∫ v in (0 : ℝ)..V, ((dPpoly ((V - v) / ly) : ℝ) : ℂ) * (-(v : ℂ) * exp (-0 * v))))
      = Lfun ly ε (fun v => (-1) * (v : ℂ)) := by
    unfold Lfun
    have h : ∀ v : ℝ, -(v : ℂ) * exp (-0 * v) = (-1) * (v : ℂ) := by
      intro v
      simp
    simp only [h]
  rw [e, LR2.Lfun_smul, Lfun_id' hly]
  ring
theorem cc_G1_alpha_sq' {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 2 (fun α => G1 ly ε α 0 0)
      = (((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ)) / ε ^ 2 - (((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ)) / ε) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have e : (fun α => G1 ly ε α 0 0) = fun α =>
      (((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ)) + α * (((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ))) / (ε * (ε + α) * ε) := by
    funext α
    rw [G1_nu_zero' hly]
    simp only [add_zero, sub_zero]
  rw [e, cc_two_slice hρ hε']
theorem cc_G1_alpha_nu' {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun ν => G1 ly ε α ν 0))
      = (((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ)) / ε ^ 2
          - (ly * ((P1c * Ic - I2c : ℝ) : ℂ) + ε * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ))) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  obtain ⟨b₀, hb₀⟩ : ∃ b : ℂ, b = (Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ) := ⟨_, rfl⟩
  obtain ⟨Φ₀, hΦ₀⟩ : ∃ b : ℂ, b = PhiN ly ε 0 := ⟨_, rfl⟩
  obtain ⟨Φ₁, hΦ₁⟩ : ∃ b : ℂ, b = deriv (PhiN ly ε) 0 := ⟨_, rfl⟩
  have hd : HasDerivAt (PhiN ly ε) Φ₁ 0 := hΦ₁ ▸ (differentiable_PhiN ly ε 0).hasDerivAt
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun ν => G1 ly ε α ν 0)
      = (ε ^ 3)⁻¹ * (((-b₀ - ε * Φ₀) + α * (ε * Φ₁ - Φ₀)) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun ν => G1 ly ε α ν 0)
        = fun ν => (b₀ + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)) :=
      funext fun ν => by rw [hb₀]; exact G1_w_zero' hly ε α ν
    have hu : HasDerivAt (fun ν => b₀ + (α - ν) * PhiN ly ε ν)
        (-1 * PhiN ly ε 0 + (α - 0) * Φ₁) 0 :=
      (((hasDerivAt_id' (0 : ℂ)).const_sub α).mul hd).const_add b₀
    have hden : HasDerivAt (fun ν => ε * (ε + α) * (ε + ν)) (ε * (ε + α) * 1) 0 :=
      ((hasDerivAt_id' (0 : ℂ)).const_add ε).const_mul (ε * (ε + α))
    have hden0 : ε * (ε + α) * (ε + 0) ≠ 0 := by
      rw [add_zero]
      exact mul_ne_zero (mul_ne_zero hε0 hεα) hε0
    have hq : HasDerivAt (fun ν => (b₀ + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (((-1 * PhiN ly ε 0 + (α - 0) * Φ₁) * (ε * (ε + α) * (ε + 0))
          - (b₀ + (α - 0) * PhiN ly ε 0) * (ε * (ε + α) * 1)) / (ε * (ε + α) * (ε + 0)) ^ 2) 0 :=
      hu.div hden hden0
    have hdiff : DifferentiableOn ℂ
        (fun ν => (b₀ + (α - ν) * PhiN ly ε ν) / (ε * (ε + α) * (ε + ν)))
        (Metric.closedBall 0 ρ) := by
      intro ν hν
      have hν' : ‖ν‖ ≤ ρ := by simpa using hν
      have h1 : ε + ν ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hν'
      apply DifferentiableAt.differentiableWithinAt
      apply DifferentiableAt.div
      · exact (differentiableAt_const _).add
          (((differentiableAt_const _).sub differentiableAt_id).mul (differentiable_PhiN ly ε ν))
      · fun_prop
      · exact mul_ne_zero (mul_ne_zero hε0 hεα) h1
    rw [e, cc_one_eq_deriv hρ hdiff, hq.deriv, ← hΦ₀]
    simp only [sub_zero, add_zero, mul_one]
    field_simp
    ring
  have hΦ₀v : Φ₀ = ((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ) := by rw [hΦ₀, PhiN_zero' hly]
  have hΦ₁v : Φ₁ = -(ly * ((P1c * Ic - I2c : ℝ) : ℂ) + ε * ly ^ 2 * ((Ic ^ 2 / 2 : ℝ) : ℂ)) := by
    rw [hΦ₁, deriv_PhiN_zero' hly]
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε', hΦ₁v, hb₀]
  field_simp
  ring
theorem cc_G1_alpha_w' {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    cc ρ 1 (fun α => cc ρ 1 (fun w => G1 ly ε α 0 w)) = 2 * ly * (I2c : ℂ) / ε ^ 3 := by
  have hε' : ρ < ‖ε‖ := by linarith
  have hε0 : ε ≠ 0 := LR2.ne_zero_of_lt_norm hρ.le hε'
  have inner : ∀ α : ℂ, ‖α‖ = ρ → cc ρ 1 (fun w => G1 ly ε α 0 w)
      = (ly * (I2c : ℂ) / ε ^ 2) * ((-ε + α * 1) / (ε + α)) := by
    intro α hα
    have hεα : ε + α ≠ 0 := LR2.add_ne_zero_of_norm_le hε' hα.le
    have e : (fun w => G1 ly ε α 0 w) = fun w =>
        ((Jc : ℂ) / ly + ε * ((P1c ^ 2 / 2 : ℝ) : ℂ) + α * (((P1c ^ 2 / 2 : ℝ) : ℂ) + ε * ly * (I2c : ℂ))) / (ε * (ε + α) * ε)
          + w * (ly * (I2c : ℂ) * (α - ε) / (ε * (ε + α) * ε)
            + w * (-(ly * (I2c : ℂ)) / (ε * (ε + α) * ε))) := by
      funext w
      rw [G1_nu_zero' hly]
      ring
    rw [e, LR2.cc_one_quad hρ]
    field_simp
    ring
  rw [cc_congr hρ.le 1 inner, LR2.cc_one_affine hρ hε']
  field_simp
  ring
theorem DDc_Glead {ly ρ : ℝ} (hly : 0 < ly) (hρ : 0 < ρ) {ε : ℂ} (hε : 3 * ρ ≤ ‖ε‖) :
    DDc ρ (fun α ν β w => Zl ε α ν β * SSlead ly ε α ν β w) = Xi ly ε := by
  have h0 : ‖(0 : ℂ)‖ ≤ ρ := by simpa using hρ.le
  have hε0 : ε ≠ 0 := by
    intro h
    rw [h, norm_zero] at hε
    linarith
  have e1 : cc ρ 2 (fun α => cc ρ 1 (fun β => Zl ε α 0 β * SSlead ly ε α 0 β 0))
      = cc ρ 2 (fun α => -1 * G1 ly ε α 0 0) :=
    cc_congr hρ.le 2 fun α hα => by
      rw [cc_beta_Glead hly hρ hε hα.le h0 h0]
      ring
  have e2 : cc ρ 1 (fun α => cc ρ 1 (fun ν => cc ρ 1 (fun β => Zl ε α ν β * SSlead ly ε α ν β 0)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun ν => G1 ly ε α ν 0)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun ν hν => by
        rw [cc_beta_Glead hly hρ hε hα.le hν.le h0]
        ring
  have e3 : cc ρ 1 (fun α => cc ρ 1 (fun w => cc ρ 1 (fun β => Zl ε α 0 β * SSlead ly ε α 0 β w)))
      = cc ρ 1 (fun α => -1 * cc ρ 1 (fun w => G1 ly ε α 0 w)) :=
    cc_congr hρ.le 1 fun α hα => by
      rw [← cc_const_mul]
      exact cc_congr hρ.le 1 fun w hw => by
        rw [cc_beta_Glead hly hρ hε hα.le h0 hw.le]
        ring
  unfold DDc
  rw [e1, e2, e3, cc_const_mul, cc_const_mul, cc_const_mul, cc_G1_alpha_sq' hly hρ hε,
    cc_G1_alpha_nu' hly hρ hε, cc_G1_alpha_w' hly hρ hε]
  rw [Xi_eq']
  unfold Xi'
  have hly0 : (ly : ℂ) ≠ 0 := by exact_mod_cast hly.ne'
  push_cast
  field_simp
  ring
theorem sqInt_exp_Xi {r : ℝ} (hr : 0 < r) {ly : ℝ} (hly : ly ≠ 0) (L₀ : ℝ) :
    (2 * π * I)⁻¹ * sqInt r (fun ε => exp (ε * (L₀ : ℂ)) * Xi ly ε) = (leadPoly L₀ ly : ℂ) := by
  have hc := fun n : ℕ => BHB.MTP.SQ.continuousOn_exp_div_pow_sqBdy hr (L₀ : ℂ) n
  set a4 : ℂ := ((3 * Jc : ℝ) : ℂ) with ha4
  set a3 : ℂ := ((P1c ^ 2 / 2 : ℝ) : ℂ) with ha3
  set a2 : ℂ := ((P1c * Ic - I2c : ℝ) : ℂ) with ha2
  set a1 : ℂ := ((Ic ^ 2 / 2 : ℝ) : ℂ) with ha1
  have e : (fun ε : ℂ => exp (ε * (L₀ : ℂ)) * Xi ly ε)
      = fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
        + a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
        - a2 * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))
        - a1 * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)) := by
    funext ε
    rw [Xi_eq']
    unfold Xi'
    rw [mul_comm ε (L₀ : ℂ), ha4, ha3, ha2, ha1]
    push_cast
    ring
  have h1 : ContinuousOn (fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (4 + 1))
  have h2 : ContinuousOn (fun ε : ℂ => a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (3 + 1))
  have h3 : ContinuousOn (fun ε : ℂ => a2 * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (2 + 1))
  have h4 : ContinuousOn (fun ε : ℂ => a1 * ly ^ 2 * (exp ((L₀ : ℂ) * ε) / ε ^ (1 + 1)))
      (sqBdy r) := continuousOn_const.mul (hc (1 + 1))
  have h12 : ContinuousOn (fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))) (sqBdy r) := h1.add h2
  have h123 : ContinuousOn (fun ε : ℂ => a4 / ly * (exp ((L₀ : ℂ) * ε) / ε ^ (4 + 1))
      + a3 * (exp ((L₀ : ℂ) * ε) / ε ^ (3 + 1))
      - a2 * ly * (exp ((L₀ : ℂ) * ε) / ε ^ (2 + 1))) (sqBdy r) := h12.sub h3
  rw [e, sqInt_sub hr.le h123 h4, sqInt_sub hr.le h12 h3,
    sqInt_add hr.le h1 h2, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul, sqInt_const_mul,
    sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr, sqInt_exp_div_pow hr]
  have hπ : (2 * π * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  have hly' : (ly : ℂ) ≠ 0 := by exact_mod_cast hly
  rw [leadPoly_eq']
  unfold leadPoly'
  rw [ha4, ha3, ha2, ha1]
  simp only [Nat.factorial]
  push_cast
  field_simp
  ring
theorem leadPoly_diag {θ L : ℝ} (hθ : θ ≠ 0) (hL : L ≠ 0) :
    leadPoly L (θ * L) = -(cP θ) / 2 * L ^ 3 := by
  rw [leadPoly_eq', cP_eq']
  unfold leadPoly' cP'
  field_simp
  ring
theorem leadPoly_approx {θ : ℝ} (hθ : 0 < θ) (c : ℝ) : ∃ K : ℝ, 0 ≤ K ∧ ∀ L : ℝ, 1 ≤ L →
    |leadPoly (L - c) (θ * L) - -(cP θ) / 2 * L ^ 3| ≤ K * L ^ 2 := by
  set a2 : ℝ := -(c * Jc / (2 * θ)) - c * P1c ^ 2 / 4 + θ * (P1c * Ic - I2c) * c + θ ^ 2 * Ic ^ 2 * c / 2
    with ha2
  set a1 : ℝ := 3 * c ^ 2 * Jc / (4 * θ) + c ^ 2 * P1c ^ 2 / 4 - θ * (P1c * Ic - I2c) * c ^ 2 / 2 with ha1
  set a0 : ℝ := -(c ^ 3 * Jc / (2 * θ)) - c ^ 3 * P1c ^ 2 / 12 with ha0
  set am : ℝ := c ^ 4 * Jc / (8 * θ) with ham
  refine ⟨|a2| + |a1| + |a0| + |am|, by positivity, fun L hL => ?_⟩
  have hL0 : 0 < L := by linarith
  have e : leadPoly (L - c) (θ * L) - -(cP θ) / 2 * L ^ 3 = a2 * L ^ 2 + a1 * L + a0 + am / L := by
    rw [← leadPoly_diag hθ.ne' hL0.ne']
    rw [leadPoly_eq']
    unfold leadPoly'
    rw [ha2, ha1, ha0, ham]
    field_simp
    ring
  rw [e]
  have hL2 : L ≤ L ^ 2 := by nlinarith
  have h1L2 : (1 : ℝ) ≤ L ^ 2 := by nlinarith
  have hinv : 1 / L ≤ L ^ 2 := by
    rw [div_le_iff₀ hL0]
    nlinarith
  have b2 : |a2 * L ^ 2| = |a2| * L ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ L ^ 2)]
  have b1 : |a1 * L| ≤ |a1| * L ^ 2 := by
    rw [abs_mul, abs_of_pos hL0]
    exact mul_le_mul_of_nonneg_left hL2 (abs_nonneg _)
  have b0 : |a0| ≤ |a0| * L ^ 2 := by
    have := mul_le_mul_of_nonneg_left h1L2 (abs_nonneg a0)
    linarith
  have bm : |am / L| ≤ |am| * L ^ 2 := by
    rw [abs_div, abs_of_pos hL0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
  calc |a2 * L ^ 2 + a1 * L + a0 + am / L|
      ≤ |a2 * L ^ 2| + |a1 * L| + |a0| + |am / L| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_add_le _ _
    _ ≤ |a2| * L ^ 2 + |a1| * L ^ 2 + |a0| * L ^ 2 + |am| * L ^ 2 := by
        rw [b2]
        linarith
    _ = (|a2| + |a1| + |a0| + |am|) * L ^ 2 := by ring
theorem cM_add_cP {θ : ℝ} (hθ : θ ≠ 0) : cM θ + cP θ = c2 θ := by
  rw [cM_eq', cP_eq', c2_eq']
  unfold cM' cP' c2'
  field_simp
  ring
end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcLead
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
