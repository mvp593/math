import ArtinPrimitiveRoots.Theta.LocalIntFin22

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

set_option maxHeartbeats 5000000

/-- **int:spherical**: `M f°_s = c_v(s) f°_{-s}` at a tame place, `Re s > 0`. -/
theorem intertwine_spherical (L : FinLocalCover D H v) (τ : TameSplitting L) (T : TorusRep D H v)
    (B : TameTorusBasis T) (μ : LocHaar v) (hv : (6 : 𝓞 F) ∉ v.asIdeal) (s : ℂ) (hs : 0 < s.re)
    (f0 : L.L → T.V) (hf0 : IsSection L T s f0) (h1 : f0 1 = B.e 0)
    (hK : ∀ g, ∀ k ∈ τ.Kmax, f0 (g * k) = f0 g)
    (f0' : L.L → T.V) (hf0' : IsSection L T.weyl (-s) f0') (h1' : f0' 1 = B.weyl.e 0)
    (hK' : ∀ g, ∀ k ∈ τ.Kmax, f0' (g * k) = f0' g) :
    intertwine L μ f0 = cv v s • f0' := by
  classical
  have hfM : IsSection L T.weyl (-s) (intertwine L μ f0) :=
    (intertwine_isSection L T μ s hs f0 hf0).2
  have hKM : ∀ g, ∀ k ∈ τ.Kmax,
      (intertwine L μ f0) (g * k) = (intertwine L μ f0) g := by
    intro g k hk
    have hsource : rtr k f0 = f0 := by
      funext x
      exact hK x k hk
    have hcomm : intertwine L μ f0 = rtr k (intertwine L μ f0) := by
      calc
        intertwine L μ f0 = intertwine L μ (rtr k f0) :=
          congrArg (intertwine L μ) hsource.symm
        _ = rtr k (intertwine L μ f0) := intertwine_rtr L μ f0 k
    simpa [rtr] using (congrFun hcomm g).symm
  obtain ⟨fstd, hfstd, hfstd1, hfstdK, huniq⟩ :=
    spherical_section L τ T.weyl B.weyl hv (-s)
  obtain ⟨c', hc'⟩ := huniq f0' hf0' hK'
  have hc'V : (f0' : L.L → T.weyl.V) = c' • fstd := hc'
  have hstdEvalW : (f0' 1 : T.weyl.V) = c' • B.weyl.e 0 := by
    have h := congrFun hc'V 1
    simpa [Pi.smul_apply, hfstd1] using h
  have hstdEqW : (f0' : L.L → T.weyl.V) = fstd := by
    have he0 : B.weyl.e 0 ≠ 0 := B.weyl.linIndep.ne_zero 0
    have h1'W : (f0' 1 : T.weyl.V) = B.weyl.e 0 := by
      simpa [TorusRep.weyl, TameTorusBasis.weyl] using h1'
    have hc'val : c' = 1 := by
      have hEval' : B.weyl.e 0 = c' • B.weyl.e 0 := h1'W.symm.trans hstdEvalW
      have hEval : (1 : ℂ) • B.weyl.e 0 = c' • B.weyl.e 0 := by
        simpa only [one_smul] using hEval'
      exact (smul_left_injective ℂ he0) hEval.symm
    rw [hc'val] at hc'V
    simpa only [one_smul] using hc'V
  obtain ⟨cM, hcM⟩ := huniq (intertwine L μ f0) hfM hKM
  have hcMpointW (g : L.L) : ((intertwine L μ f0) g : T.weyl.V) = cM • fstd g := by
    have h := congrFun hcM g
    change ((intertwine L μ f0) g : T.weyl.V) = cM • fstd g at h
    exact h
  have hcMpoint (g : L.L) : (intertwine L μ f0) g = cM • fstd g := by
    have h := hcMpointW g
    change (intertwine L μ f0) g = cM • fstd g
    exact h
  have hAtOne := localIntAux_intertwine_spherical_at_one L τ T B μ hv s hs f0 hf0 h1 hK
  have hstd1V : fstd 1 = B.e 0 := by
    simpa [TorusRep.weyl, TameTorusBasis.weyl] using hfstd1
  have hcMval : cM = cv v s := by
    have he0 : B.e 0 ≠ 0 := B.linIndep.ne_zero 0
    have hMone : (intertwine L μ f0) 1 = cM • B.e 0 := by
      have h := hcMpoint 1
      rw [hstd1V] at h
      exact h
    have hEval : cv v s • B.e 0 = cM • B.e 0 := hAtOne.symm.trans hMone
    exact (smul_left_injective ℂ he0) hEval.symm
  have hstdEq : f0' = fstd := by
    funext g
    have h := congrFun hstdEqW g
    simpa [TorusRep.weyl] using h
  have hfinal (g : L.L) : (intertwine L μ f0) g = cv v s • f0' g := by
    have h := hcMpoint g
    rw [hcMval] at h
    exact h.trans (congrArg (fun z : T.V => cv v s • z) (congrFun hstdEq.symm g))
  funext g
  exact hfinal g

/-- **int:analytic**: on big-cell sections, `s ↦ (M f_{φ,s})(g)` is holomorphic on `Re s > 0`. -/
theorem localIntAux_abs_log_mul_rpow_small {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hsmall : r ≤ 1) : |Real.log r| * r ^ δ ≤ 1 / δ := by
  have hlog := Real.abs_log_mul_self_rpow_lt r δ hr hsmall hδ
  rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hr δ)] at hlog
  exact hlog.le

theorem localIntAux_abs_log_mul_rpow_large {r δ : ℝ} (hr : 0 < r) (hδ : 0 < δ)
    (hlarge : 1 ≤ r) : |Real.log r| * r ^ (-δ) ≤ 1 / δ := by
  have hu : 0 < r⁻¹ := inv_pos.mpr hr
  have hu1 : r⁻¹ ≤ 1 := (inv_le_one₀ hr).2 hlarge
  have hlog := Real.abs_log_mul_self_rpow_lt r⁻¹ δ hu hu1 hδ
  have hEq : |Real.log (r⁻¹) * (r⁻¹) ^ δ| = |Real.log r| * r ^ (-δ) := by
    rw [Real.log_inv, Real.inv_rpow hr.le δ, abs_mul, abs_neg,
      abs_of_pos (inv_pos.mpr (Real.rpow_pos_of_pos hr δ)), Real.rpow_neg hr.le]
  rw [← hEq]
  exact hlog.le

theorem localIntAux_section_intertwine_locallyConstant (L : FinLocalCover D H v)
    (T : TorusRep D H v) (s : ℂ) (f : L.L → T.V) (hf : IsSection L T s f)
    (g : L.L) :
    IsLocallyConstant (fun x => f (L.w * L.n (Multiplicative.ofAdd x) * g)) := by
  classical
  let f' : L.L → T.V := rtr g f
  have hf' : IsSection L T s f' := hf.rtr g
  obtain ⟨m, hm, hK⟩ := hf'.2.2
  let hfun : v.adicCompletion F → T.V := fun x => f' (L.w * L.n (Multiplicative.ofAdd x))
  apply (IsLocallyConstant.iff_exists_open hfun).mpr
  intro x
  let U := (fun x' : v.adicCompletion F => x' - x) ⁻¹' ball v (m : ℤ)
  have hBopen : IsOpen (ball v (m : ℤ)) :=
    v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hU : IsOpen U := hBopen.preimage (continuous_id.sub continuous_const)
  have hxU : x ∈ U := by
    dsimp [U]
    change Valued.v (x - x) ≤ WithZero.exp (-(m : ℤ))
    simp
  refine ⟨U, hU, hxU, ?_⟩
  intro x' hx'
  have hz : x' - x ∈ ball v (m : ℤ) := by simpa [U] using hx'
  let z := x' - x
  have hxEq : x' = x + z := by dsimp [z]; abel
  have hgroup : L.w * L.n (Multiplicative.ofAdd x') =
      (L.w * L.n (Multiplicative.ofAdd x)) * L.n (Multiplicative.ofAdd z) := by
    rw [hxEq]
    simp [ofAdd_add, mul_assoc]
  have hsmall : L.n (Multiplicative.ofAdd z) ∈ L.Kc m := L.n_Kc m hm z hz
  change f' (L.w * L.n (Multiplicative.ofAdd x')) =
    f' (L.w * L.n (Multiplicative.ofAdd x))
  rw [hgroup]
  exact hK (L.w * L.n (Multiplicative.ofAdd x)) _ hsmall

theorem localIntAux_bigCell_param_hasDerivAt (L : FinLocalCover D H v)
    (T : TorusRep D H v) (φ : v.adicCompletion F → T.V) (g : L.L) (s : ℂ) :
    HasDerivAt (fun z => bigCell L T z φ g)
      (deriv (fun z => bigCell L T z φ g) s) s := by
  classical
  by_cases h : ∃ x ζ y t,
      g = L.n (Multiplicative.ofAdd x) * L.z ζ * L.a y * L.w *
        L.n (Multiplicative.ofAdd t)
  · let ζ := h.choose_spec.choose
    let y := h.choose_spec.choose_spec.choose
    let t := h.choose_spec.choose_spec.choose_spec.choose
    let W := T.σa y (φ t)
    let r : ℂ := (absFin v y : ℂ)
    have hr : 0 < absFin v y := absFin_pos y.ne_zero
    have hrne : r ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hgroup : g = L.n (Multiplicative.ofAdd h.choose) * L.z ζ * L.a y * L.w *
        L.n (Multiplicative.ofAdd t) := by
      simpa [ζ, y, t] using h.choose_spec.choose_spec.choose_spec.choose_spec
    have hlin : HasDerivAt (fun z : ℂ => (1 : ℂ) / 2 + z) 1 s :=
      (hasDerivAt_id s).const_add _
    have hpow : HasDerivAt (fun z : ℂ => r ^ ((1 : ℂ) / 2 + z))
        (r ^ ((1 : ℂ) / 2 + s) * Complex.log r) s := by
      simpa [r, mul_one] using hlin.const_cpow (Or.inl hrne)
    have hscaled : HasDerivAt (fun z : ℂ => (r ^ ((1 : ℂ) / 2 + z)) • W)
        ((r ^ ((1 : ℂ) / 2 + s) * Complex.log r) • W) s := hpow.smul_const W
    have hexpr : HasDerivAt (fun z : ℂ => (ζ : ℂˣ) •
        ((r ^ ((1 : ℂ) / 2 + z)) • W))
        ((ζ : ℂˣ) • ((r ^ ((1 : ℂ) / 2 + s) * Complex.log r) • W)) s :=
      hscaled.const_smul (ζ : ℂˣ)
    have hformula (z : ℂ) : bigCell L T z φ g =
        (ζ : ℂˣ) • ((r ^ ((1 : ℂ) / 2 + z)) • W) := by
      rw [hgroup, bigCell_apply L T z φ h.choose ζ y t]
      rfl
    have hbig : HasDerivAt (fun z => bigCell L T z φ g)
        ((ζ : ℂˣ) • ((r ^ ((1 : ℂ) / 2 + s) * Complex.log r) • W)) s :=
      hexpr.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => hformula z)
    exact hbig.congr_deriv hbig.deriv.symm
  ·
    have hnot : ¬ ∃ (x : v.adicCompletion F) (a : ℂˣ) (ha : a ^ 3 = 1)
        (y : (v.adicCompletion F)ˣ) (t : v.adicCompletion F),
        g = L.n (Multiplicative.ofAdd x) *
          L.z ⟨a, (mem_rootsOfUnity 3 a).2 ha⟩ * L.a y * L.w *
          L.n (Multiplicative.ofAdd t) := by
      intro h'
      rcases h' with ⟨x, a, ha, y, t, h'⟩
      apply h
      let ζ : rootsOfUnity 3 ℂ := ⟨a, (mem_rootsOfUnity 3 a).2 ha⟩
      exact ⟨x, ζ, y, t, h'⟩
    have hzero : (fun z => bigCell L T z φ g) = fun _ => (0 : T.V) := by
      funext z
      simp [bigCell, hnot]
    rw [hzero]
    simpa [deriv_const] using (hasDerivAt_const s (0 : T.V))


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
