import ArtinPrimitiveRoots.Theta.EisPart018

set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A1.Theta
open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-EIS -/

section Eis

open MeasureTheory

variable {D : FieldData F} {CE : ℕ} {condη : Ideal (𝓞 F)} {S : SData F CE condη}
  {H : HilbertData F} {A : AddCharData F}

/-- The Bruhat integral has explicit local finite factors and a fixed complex factor. -/
theorem scalarOf_bruhat_arch_integral
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP) (δ : Fˣ) (ξ : F) :
    let H : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v x =>
      G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r))
    let C : InfinitePlace F → ℂ → ℂ := fun w z => Fs.fC w
      (aC (Units.map w.embedding.toMonoidHom δ) * wC * nC z * P.compC w r)
    (∫ x : InfinitePlace F → ℂ, scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r)) =
      (∏ᶠ v, H v (algebraMap F (v.adicCompletion F) ξ)) *
        ∏ w, ∫ z : ℂ, C w z ∧
    (∫ x : InfinitePlace F → ℂ, ‖scalarOf P G Fs.f Fs.fC
      (P.tc.rat (diagGL δ * weylGL) * nFin P ξ * nInf P x * P.q r)‖) =
      ‖∏ᶠ v, H v (algebraMap F (v.adicCompletion F) ξ)‖ *
        ∏ w, ∫ z : ℂ, ‖C w z‖ := by
  classical
  dsimp only
  obtain ⟨u, hqu, hFu, hCu⟩ := nFin_components P ξ
  let t : P.RP := P.ratRP (diagGL δ) * P.ratRP weylGL * u
  have hq : P.q t = P.tc.rat (diagGL δ * weylGL) * nFin P ξ := by
    simp only [t, map_mul, P.q_ratRP, hqu]
  have hweyl {K : Type} [Field K] (φ : F →+* K) :
      Matrix.GeneralLinearGroup.map φ (weylGL (F := F)) = weylM K := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map, weylGL, weylM]
  have haF (v : FinPlace F) : P.compF v (P.ratRP (diagGL δ)) =
      (P.loc v).a (toLoc v δ) := by
    rw [P.compF_ratRP, eisAux_scalar_glMap_diagGL, (P.loc v).sec_a]
    rfl
  have hwF (v : FinPlace F) : P.compF v (P.ratRP weylGL) = (P.loc v).w := by
    rw [P.compF_ratRP, hweyl, ← (P.loc v).sec_w]
  have haC (w : InfinitePlace F) : P.compC w (P.ratRP (diagGL δ)) =
      aC (Units.map w.embedding.toMonoidHom δ) := by
    rw [P.compC_ratRP, eisAux_scalar_glMap_diagGL]
    rfl
  have hwC (w : InfinitePlace F) : P.compC w (P.ratRP weylGL) = wC := by
    rw [P.compC_ratRP, hweyl]
    rfl
  have hcompF (v : FinPlace F) : P.compF v (t * r) =
      (P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd (algebraMap F (v.adicCompletion F) ξ)) *
          P.compF v r := by
    simp only [t, map_mul, haF, hwF, hFu]
  have hcompC (w : InfinitePlace F) : P.compC w t =
      aC (Units.map w.embedding.toMonoidHom δ) * wC := by
    simp only [t, map_mul, haC, hwC, hCu, mul_one]
  simpa only [hq, hcompF, hcompC] using
    scalarOf_arch_integral_product_lifts P G Fs t r

/-- Local Bruhat period quotients normalize and reindex the rational ideal quotient. -/
theorem bruhat_ideal_quotient_reindex
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    {s : ℂ} (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0) (δ : Fˣ) :
    let H : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v x =>
      G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r))
    let Q := fun v : FinPlace F => (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v
    let L : ∀ v : FinPlace F, Q v → ℂ := fun v η => H v (Quotient.out η)
    (∃ T : Finset (FinPlace F), ∀ v ∉ T, L v 0 = 1) ∧
    (∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
      ∏ᶠ v, H v (algebraMap F (v.adicCompletion F) (Quotient.out η))) =
      (∑' a : Π₀ v : FinPlace F, Q v, ∏ᶠ v, L v (a v)) ∧
    (Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ‖∏ᶠ v, H v (algebraMap F (v.adicCompletion F) (Quotient.out η))‖) ↔
      Summable (fun a : Π₀ v : FinPlace F, Q v => ‖∏ᶠ v, L v (a v)‖)) := by
  classical
  let Hfn : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v x =>
    G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
      (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r))
  let Q := fun v : FinPlace F => (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v
  let Lfn : ∀ v : FinPlace F, Q v → ℂ := fun v η => Hfn v (Quotient.out η)
  let J := F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup
  let M := Π₀ v : FinPlace F, Q v
  let f (η : J) : ℂ := ∏ᶠ v, Hfn v (algebraMap F (v.adicCompletion F) (Quotient.out η))
  let k (a : M) : ℂ := ∏ᶠ v, Lfn v (a v)
  change (∃ T : Finset (FinPlace F), ∀ v ∉ T, Lfn v 0 = 1) ∧
    (∑' η : J, f η) = (∑' a : M, k a) ∧
    (Summable (fun η : J => ‖f η‖) ↔ Summable (fun a : M => ‖k a‖))
  have hperiod (v : FinPlace F) (x y : v.adicCompletion F)
      (hy : y ∈ idealLocalPeriods 𝔞 v) : Hfn v (x + y) = Hfn v x := by
    dsimp only [Hfn]
    simpa only [ofAdd_add, map_mul, mul_assoc] using
      local_scalar_ideal_periods_of_nonzero P G Fs r 𝔞 h𝔞 hfix hΦ v
        ((P.loc v).a (toLoc v δ) * (P.loc v).w *
          (P.loc v).n (Multiplicative.ofAdd x)) y hy
  have hout0 (v : FinPlace F) :
      Quotient.out (0 : Q v) ∈ idealLocalPeriods 𝔞 v := by
    have hc : (QuotientAddGroup.mk (Quotient.out (0 : Q v)) : Q v) =
        QuotientAddGroup.mk (0 : v.adicCompletion F) :=
      (QuotientAddGroup.out_eq' (0 : Q v)).trans (by simp)
    simpa only [sub_zero] using QuotientAddGroup.eq_iff_sub_mem.mp hc
  have hzero (v : FinPlace F) : Lfn v 0 = Hfn v 0 := by
    simpa only [Lfn, zero_add] using
      hperiod v 0 (Quotient.out (0 : Q v)) (hout0 v)
  let R : P.RP := P.ratRP (diagGL δ) * P.ratRP weylGL * r
  have hweyl {K : Type} [Field K] (φ : F →+* K) :
      Matrix.GeneralLinearGroup.map φ (weylGL (F := F)) = weylM K := by
    apply Units.ext
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.GeneralLinearGroup.map, weylGL, weylM]
  have haF (v : FinPlace F) : P.compF v (P.ratRP (diagGL δ)) =
      (P.loc v).a (toLoc v δ) := by
    rw [P.compF_ratRP, eisAux_scalar_glMap_diagGL, (P.loc v).sec_a]
    rfl
  have hwF (v : FinPlace F) : P.compF v (P.ratRP weylGL) = (P.loc v).w := by
    rw [P.compF_ratRP, hweyl, ← (P.loc v).sec_w]
  have hcompF (v : FinPlace F) : P.compF v R =
      (P.loc v).a (toLoc v δ) * (P.loc v).w * P.compF v r := by
    simp only [R, map_mul, haF, hwF]
  have hraw0 (v : FinPlace F) : Hfn v 0 = G.lam v (Fs.f v (P.compF v R)) := by
    rw [hcompF]
    simp only [Hfn, ofAdd_zero, map_one, mul_one]
  have hfinite : (Function.mulSupport (fun v => Hfn v 0)).Finite := by
    simpa only [hraw0] using (scalarOf_q P G Fs R).1
  obtain ⟨E, hE⟩ := ideal_additive_quotient_equiv 𝔞 h𝔞
  have hclass (η : J) (v : FinPlace F) :
      (QuotientAddGroup.mk (algebraMap F (v.adicCompletion F) (Quotient.out η)) : Q v) =
        E η v := by
    calc
      _ = E (QuotientAddGroup.mk (Quotient.out η)) v := (hE (Quotient.out η) v).symm
      _ = E η v := by rw [QuotientAddGroup.out_eq']
  have hterm (η : J) (v : FinPlace F) :
      Hfn v (algebraMap F (v.adicCompletion F) (Quotient.out η)) = Lfn v (E η v) := by
    let x := algebraMap F (v.adicCompletion F) (Quotient.out η)
    let y := Quotient.out (E η v)
    have hm : x - y ∈ idealLocalPeriods 𝔞 v :=
      QuotientAddGroup.eq_iff_sub_mem.mp
        ((hclass η v).trans (QuotientAddGroup.out_eq' (E η v)).symm)
    change Hfn v x = Hfn v y
    have hxy : x = y + (x - y) := by abel
    rw [hxy]
    exact hperiod v y (x - y) hm
  have hprod (η : J) : f η = k (E η) := by
    dsimp only [f, k]
    exact finprod_congr (hterm η)
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨hfinite.toFinset, ?_⟩
    intro v hv
    rw [hzero]
    have hvnot : ¬Hfn v 0 ≠ 1 := by
      simpa only [hfinite.mem_toFinset, Function.mem_mulSupport] using hv
    exact not_not.mp hvnot
  · calc
      (∑' η : J, f η) = ∑' η : J, k (E η) := tsum_congr hprod
      _ = ∑' a : M, k a := E.toEquiv.tsum_eq k
  · constructor
    · intro hf
      have hh := hf.comp_injective E.symm.injective
      exact hh.congr fun a => by
        change ‖f (E.symm a)‖ = ‖k a‖
        rw [hprod, E.apply_symm_apply]
    · intro hk
      have hh := hk.comp_injective E.injective
      exact hh.congr fun η => by
        change ‖k (E η)‖ = ‖f η‖
        rw [hprod]

/-- An absolutely summable Bruhat ideal quotient is the product of normalized local intertwines. -/
theorem bruhat_local_quotient_hasProd
    (P : CoverPackage D S H A) (G : GlobalDatum P)
    (μ : ∀ v : FinPlace F, LocHaar v) {s : ℂ} (hs : 0 < s.re)
    (Fs : GlobalSection P G s) (r : P.RP)
    (𝔞 : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) (h𝔞 : 𝔞 ≠ 0)
    (hfix : ∀ ξ ∈ (𝔞 : Submodule (𝓞 F) F), ∀ h,
      scalarOf P G Fs.f Fs.fC
        (h * ((P.q r)⁻¹ * nFin P ξ * P.q r)) = scalarOf P G Fs.f Fs.fC h)
    (hΦ : ∃ g : P.tc.G, scalarOf P G Fs.f Fs.fC g ≠ 0) (δ : Fˣ)
    (habs : Summable (fun η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup =>
      ‖∏ᶠ v, G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
        (P.loc v).n (Multiplicative.ofAdd
          (algebraMap F (v.adicCompletion F) (Quotient.out η))) * P.compF v r))‖)) :
    HasProd
      (fun v : FinPlace F =>
        ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
          ((absFin v (toLoc v δ) : ℂ) * G.lam v
            (intertwine (P.loc v) (μ v) (Fs.f v)
              ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r))))
      (∑' η : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup,
        ∏ᶠ v, G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
          (P.loc v).n (Multiplicative.ofAdd
            (algebraMap F (v.adicCompletion F) (Quotient.out η))) * P.compF v r))) := by
  classical
  let Hfn : ∀ v : FinPlace F, v.adicCompletion F → ℂ := fun v x =>
    G.lam v (Fs.f v ((P.loc v).a (toLoc v δ) * (P.loc v).w *
      (P.loc v).n (Multiplicative.ofAdd x) * P.compF v r))
  let Q := fun v : FinPlace F => (v.adicCompletion F) ⧸ idealLocalPeriods 𝔞 v
  let Lfn : ∀ v : FinPlace F, Q v → ℂ := fun v η => Hfn v (Quotient.out η)
  let _ : Countable F := Finsupp.Countable.of_moduleFinite (R := ℚ)
  let _ : Countable (F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup) :=
    (show Function.Surjective (fun ξ : F =>
      (QuotientAddGroup.mk ξ : F ⧸ (𝔞 : Submodule (𝓞 F) F).toAddSubgroup)) from
      fun η => ⟨Quotient.out η, QuotientAddGroup.out_eq' η⟩).countable
  obtain ⟨E, _⟩ := ideal_additive_quotient_equiv 𝔞 h𝔞
  let _ : Countable (Π₀ v : FinPlace F, Q v) :=
    E.symm.injective.countable
  let _ : ∀ v : FinPlace F, Countable (Q v) := fun v =>
    (DFinsupp.single_injective (β := Q) (i := v)).countable
  obtain ⟨⟨T, hzero⟩, hseries, habstransfer⟩ :=
    bruhat_ideal_quotient_reindex P G Fs r 𝔞 h𝔞 hfix hΦ δ
  have hdirect : Summable (fun a : Π₀ v : FinPlace F, Q v => ‖∏ᶠ v, Lfn v (a v)‖) :=
    habstransfer.mp habs
  have hp := dfinsupp_finprod_hasProd Lfn T hzero hdirect
  have hlocal (v : FinPlace F) :
      (∑' η : Q v, Lfn v η) =
        ((((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)⁻¹) *
          ((absFin v (toLoc v δ) : ℂ) * G.lam v
            (intertwine (P.loc v) (μ v) (Fs.f v)
              ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r))) := by
    let mass : ℂ := (((qv v) ^ (-FractionalIdeal.count F v 𝔞) : ℝ) : ℂ)
    let I : ℂ := (absFin v (toLoc v δ) : ℂ) * G.lam v
      (intertwine (P.loc v) (μ v) (Fs.f v)
        ((P.loc v).a (toLoc v δ)⁻¹ * P.compF v r))
    have hmass : mass ≠ 0 := by
      dsimp only [mass]
      exact_mod_cast (zpow_pos (zero_lt_one.trans (qv_gt_one v))
        (-FractionalIdeal.count F v 𝔞)).ne'
    have hc := (local_bruhat_coset_hasSum P G μ hs Fs r 𝔞 h𝔞 hfix hΦ v (toLoc v δ)).1
    change HasSum (fun η : Q v => mass * Lfn v η) I at hc
    have hd := hc.mul_left mass⁻¹
    have hsL : HasSum (Lfn v) (mass⁻¹ * I) := by
      simpa only [← mul_assoc, inv_mul_cancel₀ hmass, one_mul] using hd
    exact hsL.tsum_eq
  simp only [hlocal] at hp
  rw [← hseries] at hp
  exact hp


end Eis

end ArtinPrimitiveRoots.A1.Theta
