import ArtinPrimitiveRoots.Proofs.qs_p1_p.AnalyticPart001


/-!
# P1 analytic helpers

The initial helper proves absolute convergence of the transformed ideal series. The contour and
Mellin continuation arguments are added below as they are established.
-/

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain MeasureTheory
open Asymptotics
open Set
open Filter Topology
open scoped FourierTransform
open scoped Interval

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {K : Type} [Field K] [NumberField K]

def qsP1Aux_qsP1MellinLogKernel (c : ℝ) (h : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-c * u) : ℝ) • h (Real.exp (-u))

def qsP1Aux_qsP1LogKernel (h : ℝ → ℂ) (u : ℝ) : ℂ :=
  qsP1Aux_qsP1MellinLogKernel 2 h u

theorem qsP1Aux_qs_p1_iteratedDeriv_logKernel_integrable
    (h : ℝ → ℂ) (hh : IsQSWeight h) (c : ℝ) (hc : 0 < c) (j : ℕ) :
    Integrable (fun u : ℝ => iteratedDeriv j (qsP1Aux_qsP1MellinLogKernel c h) u) := by
  obtain ⟨B, hB⟩ := hh.2.1
  obtain ⟨δ, hδ, hconst⟩ := hh.2.2
  let B₀ := max B 1
  let δ₀ := min δ (1 / 2)
  have hB₀ : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by norm_num)
  have hδ₀δ : δ₀ ≤ δ := min_le_left _ _
  have hδ₀_le : δ₀ ≤ 1 / 2 := min_le_right _ _
  let A := -Real.log B₀
  let C := -Real.log δ₀
  have hAC : A ≤ C := by
    have hA : A ≤ 0 := by
      dsimp [A]
      exact neg_nonpos.mpr (Real.log_nonneg (by dsimp [B₀]; exact le_max_right _ _))
    have hC : 0 ≤ C := by
      dsimp [C]
      have hδ₀_le_one : δ₀ ≤ 1 := hδ₀_le.trans (by norm_num)
      exact neg_nonneg.mpr (Real.log_nonpos hδ₀.le hδ₀_le_one)
    linarith
  have hker : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (qsP1Aux_qsP1MellinLogKernel c h) := by
    have hhs : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) h := hh.1
    unfold qsP1Aux_qsP1MellinLogKernel
    fun_prop
  have hdercont : Continuous (fun u : ℝ => iteratedDeriv j (qsP1Aux_qsP1MellinLogKernel c h) u) :=
    hker.continuous_iteratedDeriv j (by simp)
  have hleft : ∀ u : ℝ, u < A → iteratedDeriv j (qsP1Aux_qsP1MellinLogKernel c h) u = 0 := by
    intro u hu
    have hloc : qsP1Aux_qsP1MellinLogKernel c h =ᶠ[𝓝 u] (fun _ : ℝ => (0 : ℂ)) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Iio hu] with v hv
      change v < A at hv
      have hlog : Real.log B₀ < -v := by
        have := neg_lt_neg hv
        simpa [A] using this
      have hnorm : B₀ < Real.exp (-v) := by
        have he := Real.exp_lt_exp.mpr hlog
        simpa [Real.exp_log hB₀] using he
      have hzero := hB (Real.exp (-v)) (le_trans (le_max_left _ _) hnorm.le)
      simp [qsP1Aux_qsP1MellinLogKernel, hzero]
    rw [hloc.iteratedDeriv_eq j]
    simp [iteratedDeriv_const]
  have hright : ∃ coef : ℂ, ∀ u : ℝ, C < u →
      iteratedDeriv j (qsP1Aux_qsP1MellinLogKernel c h) u =
        coef * ((Real.exp (-c * u) : ℝ) : ℂ) := by
    let coef : ℂ := ((((-c : ℝ) ^ j) : ℝ) : ℂ) * h 0
    refine ⟨coef, ?_⟩
    intro u hu
    have hloc : qsP1Aux_qsP1MellinLogKernel c h =ᶠ[𝓝 u]
        (fun v : ℝ => (Real.exp (-c * v) : ℝ) • h 0) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioi hu] with v hv
      change C < v at hv
      have hlog : -v < Real.log δ₀ := by
        have := neg_lt_neg hv
        simpa [C] using this
      have hnorm : Real.exp (-v) < δ₀ := by
        have he := Real.exp_lt_exp.mpr hlog
        simpa [Real.exp_log hδ₀] using he
      have hval := hconst (Real.exp (-v))
        ⟨(Real.exp_pos _).le, hnorm.le.trans hδ₀δ⟩
      simpa [qsP1Aux_qsP1MellinLogKernel, hval]
    have hEq := hloc.iteratedDeriv_eq j
    have hexp : iteratedDeriv j (fun v : ℝ => Real.exp (-c * v)) u =
        (-c : ℝ) ^ j * Real.exp (-c * u) := by
      simpa using congrFun (iteratedDeriv_exp_const_mul j (-c : ℝ)) u
    rw [hEq]
    have hExpCont : ContDiffAt ℝ (j : ℕ∞) (fun v : ℝ => Real.exp (-c * v)) u := by
      fun_prop
    rw [iteratedDeriv_smul_const hExpCont (h 0), hexp]
    dsimp [coef]
    simp only [smul_eq_mul, Complex.ofReal_mul]
    ring
  exact qsP1Aux_qs_p1_integrable_of_tails hdercont A C c hAC hc hleft hright

theorem qsP1Aux_qs_p1_mellin_convergent (h : ℝ → ℂ) (hh : IsQSWeight h)
    (s : ℂ) (hs : 0 < s.re) : MellinConvergent h s := by
  obtain ⟨B, hB⟩ := hh.2.1
  have hlocal : LocallyIntegrableOn h (Set.Ioi (0 : ℝ)) :=
    hh.1.continuous.continuousOn.locallyIntegrableOn measurableSet_Ioi
  have htop : h =O[atTop] (fun x : ℝ => x ^ (-(s.re + 1) : ℝ)) := by
    rw [Asymptotics.isBigO_iff_eventually]
    filter_upwards [eventually_atTop.2 ⟨1, fun _ hc => hc⟩] with C hC
    filter_upwards [eventually_atTop.2 ⟨max B 1, fun _ hx => hx⟩] with x hx
    have hxB : B ≤ x := (le_max_left _ _).trans hx
    simp [hB x hxB]
    have hx1 : 1 ≤ x := (le_max_right _ _).trans hx
    positivity
  have hbot : h =O[nhdsWithin 0 (Set.Ioi (0 : ℝ))] (fun _ : ℝ => (1 : ℂ)) := by
    simpa using
      (hh.1.continuous.continuousAt.mono_left nhdsWithin_le_nhds).isBigO_one ℂ
  exact mellinConvergent_of_isBigO_rpow (a := s.re + 1) (b := 0) hlocal htop
    (by linarith) (by simpa using hbot) hs

/-- The Mellin transform of the indicator of `(0, δ]`. -/
theorem qsP1Aux_qs_p1_mellin_indicator_Ioc {δ : ℝ} (hδ : 0 < δ) (s : ℂ)
    (hs : 0 < s.re) :
    mellin (Set.indicator (Set.Ioc (0 : ℝ) δ) (fun _ : ℝ => (1 : ℂ))) s =
      (δ : ℂ) ^ s / s := by
  let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) δ) (fun _ => 1)
  have hscaled : (fun t : ℝ => f (δ * t)) =
      Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) := by
    funext t
    by_cases ht : t ∈ Set.Ioc (0 : ℝ) 1
    · have hδt : δ * t ∈ Set.Ioc (0 : ℝ) δ := by
        constructor
        · exact mul_pos hδ ht.1
        · nlinarith [mul_le_mul_of_nonneg_left ht.2 hδ.le]
      simp [f, ht, hδt]
    · have hδt : δ * t ∉ Set.Ioc (0 : ℝ) δ := by
        intro h
        apply ht
        constructor
        · exact (mul_pos_iff_of_pos_left hδ).mp h.1
        · exact (mul_le_mul_iff_of_pos_left hδ).mp (by simpa using h.2)
      simp [f, ht, hδt]
  have hbase := (hasMellin_one_Ioc hs).2
  have hcomp := mellin_comp_mul_left f s hδ
  rw [hscaled] at hcomp
  rw [hbase] at hcomp
  simp only [smul_eq_mul] at hcomp
  have hδpow : (δ : ℂ) ^ s ≠ 0 := by
    apply Complex.cpow_ne_zero_iff.mpr
    left
    exact_mod_cast hδ.ne'
  calc
    mellin (Set.indicator (Set.Ioc 0 δ) fun _ : ℝ => (1 : ℂ)) s =
        (δ : ℂ) ^ s * ((δ : ℂ) ^ (-s) *
          mellin (Set.indicator (Set.Ioc 0 δ) fun _ : ℝ => (1 : ℂ)) s) := by
            rw [Complex.cpow_neg]
            simp [hδpow, mul_assoc]
    _ = (δ : ℂ) ^ s * (1 / s) := by
          exact congrArg (fun z : ℂ => (δ : ℂ) ^ s * z) hcomp.symm
    _ = (δ : ℂ) ^ s / s := by ring

/-- Mellin transform with the constant near zero separated as its meromorphic term. -/
def qsP1Mellin (h : ℝ → ℂ) (δ : ℝ) (s : ℂ) : ℂ :=
  mellin (fun x => h x - (if x ≤ δ then h 0 else 0)) s +
    ((δ : ℂ) ^ s * h 0 / s)

/-- On the half-plane of convergence, the regularized transform equals the raw Mellin transform. -/
theorem qs_p1_regularized_mellin_agrees (h : ℝ → ℂ) (hh : IsQSWeight h)
    (δ : ℝ) (hδ : 0 < δ)
    (hconst : ∀ x ∈ Set.Icc (0 : ℝ) δ, h x = h 0) (s : ℂ) (hs : 0 < s.re) :
    qsP1Mellin h δ s = mellin h s := by
  let c : ℝ → ℂ := fun x => if x ≤ δ then h 0 else 0
  let i : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) δ) (fun _ => h 0)
  have hci : ∀ x ∈ Set.Ioi (0 : ℝ), c x = i x := by
    intro x hx
    by_cases hxd : x ≤ δ
    · have hxi : x ∈ Set.Ioc (0 : ℝ) δ := ⟨hx, hxd⟩
      simp [c, i, hxd, hxi]
    · have hxi : x ∉ Set.Ioc (0 : ℝ) δ := by
        intro hmem
        exact hxd hmem.2
      simp [c, i, hxd, hxi]
  have hconstM : MellinConvergent i s := by
    have hbase := (hasMellin_one_Ioc hs).1
    let f : ℝ → ℂ := Set.indicator (Set.Ioc (0 : ℝ) δ) (fun _ => (1 : ℂ))
    have heq : (fun x : ℝ => f (δ * x)) =
        Set.indicator (Set.Ioc (0 : ℝ) 1) (fun _ => (1 : ℂ)) := by
      funext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) 1
      · have hδx : δ * x ∈ Set.Ioc (0 : ℝ) δ := by
          constructor
          · exact mul_pos hδ hx.1
          · nlinarith [mul_le_mul_of_nonneg_left hx.2 hδ.le]
        simp [f, hx, hδx]
      · have hδx : δ * x ∉ Set.Ioc (0 : ℝ) δ := by
          intro hmem
          apply hx
          constructor
          · exact (mul_pos_iff_of_pos_left hδ).mp hmem.1
          · exact (mul_le_mul_iff_of_pos_left hδ).mp (by simpa using hmem.2)
        simp [f, hx, hδx]
    have hscaled : MellinConvergent (fun x : ℝ => f (δ * x)) s := by
      rw [heq]
      exact hbase
    have hfM : MellinConvergent f s :=
      (MellinConvergent.comp_mul_left (f := f) (s := s) hδ).1 hscaled
    have hconstM' := hfM.const_smul (h 0)
    have hieq : i = fun x => h 0 • f x := by
      funext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) δ <;> simp [i, f, hx]
    rw [hieq]
    exact hconstM'
  have hcM : MellinConvergent c s := by
    change IntegrableOn (fun x : ℝ => (x : ℂ) ^ (s - 1) • c x) (Set.Ioi 0)
    exact hconstM.congr_fun (fun x hx => by rw [hci x hx]) measurableSet_Ioi
  have hraw : MellinConvergent h s := qsP1Aux_qs_p1_mellin_convergent h hh s hs
  have hsub := hasMellin_sub hraw hcM
  have hciM : mellin c s = mellin i s := by
    unfold mellin
    change (∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • c x) =
      ∫ x in Set.Ioi (0 : ℝ), (x : ℂ) ^ (s - 1) • i x
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [hci x hx]
  have hiM : mellin i s = (δ : ℂ) ^ s * h 0 / s := by
    have hi : i = fun t => h 0 • Set.indicator (Set.Ioc (0 : ℝ) δ) (fun _ => (1 : ℂ)) t := by
      funext x
      by_cases hx : x ∈ Set.Ioc (0 : ℝ) δ <;> simp [i, hx]
    rw [hi, mellin_const_smul, qsP1Aux_qs_p1_mellin_indicator_Ioc hδ s hs]
    ring
  unfold qsP1Mellin
  rw [show (fun x : ℝ => h x - (if x ≤ δ then h 0 else 0)) = fun x => h x - c x by rfl]
  rw [hsub.2, hciM, hiM]
  ring



end ArtinPrimitiveRoots.A2

end
