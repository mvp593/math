import ArtinPrimitiveRoots.Theta.LocalWhitPart013

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem localWhitAux_localCoeff_adicCompletion_ball_compact (v : FinPlace F) (N : ℕ) :
    IsCompact (ball v (-(N : ℤ))) := by
  let K := v.adicCompletion F
  letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  let R : ℝ := (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
    (WithZero.exp (N : ℤ)) : ℝ)
  have hball : ball v (-(N : ℤ)) = Metric.closedBall (0 : K) R := by
    ext x
    simp only [ball, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    rw [FinitePlace.norm_def]
    simp only [R, NNReal.coe_le_coe]
    simpa only [neg_neg] using
      ((WithZeroMulInt.toNNReal_strictMono
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le
          (a := Valued.v x) (b := WithZero.exp (N : ℤ))).symm
  rw [hball]
  exact hproper.isCompact_closedBall 0 R

theorem localWhitAux_localCoeff_compactSupport_in_ball (T : TorusRep D H v)
    (φ : v.adicCompletion F → T.V)
    (hφc : HasCompactSupport φ) :
    ∃ N : ℕ, tsupport φ ⊆ ball v (-(N : ℤ)) := by
  classical
  have hS : IsCompact (tsupport φ) := hφc
  have hcover : tsupport φ ⊆ ⋃ N : ℕ, ball v (-(N : ℤ)) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst x
      exact Set.mem_iUnion.mpr ⟨0, by simp [ball]⟩
    · have hxVne : Valued.v x ≠ 0 := (Valuation.ne_zero_iff _).mpr hx0
      let k : ℤ := WithZero.log (Valued.v x)
      have hxVal : Valued.v x = WithZero.exp k := by
        simpa [k] using (WithZero.exp_log hxVne).symm
      let N : ℕ := Int.toNat (max 0 k)
      have hkN : k ≤ (N : ℤ) := by
        by_cases hk : 0 ≤ k
        · simp [N, max_eq_right hk, Int.toNat_of_nonneg hk]
        · have hkneg : k < 0 := lt_of_not_ge hk
          simp [N, max_eq_left (le_of_lt hkneg)]
          omega
      have hxBall : x ∈ ball v (-(N : ℤ)) := by
        simp only [ball, Set.mem_setOf_eq, neg_neg]
        rw [hxVal]
        exact WithZero.exp_le_exp.mpr (by exact_mod_cast hkN)
      exact Set.mem_iUnion.mpr ⟨N, hxBall⟩
  have hopen (N : ℕ) : IsOpen (ball v (-(N : ℤ))) := by
    change IsOpen {x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-(-(N : ℤ)))}
    exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  obtain ⟨t, ht⟩ := hS.elim_finite_subcover
    (fun N : ℕ => ball v (-(N : ℤ))) hopen hcover
  let N : ℕ := t.sup id
  have hballMono {a b : ℕ} (hab : a ≤ b) :
      ball v (-(a : ℤ)) ⊆ ball v (-(b : ℤ)) := by
    intro x hx
    simp only [ball, Set.mem_setOf_eq, Int.neg_neg] at hx ⊢
    exact hx.trans (WithZero.exp_le_exp.mpr (by exact_mod_cast hab))
  refine ⟨N, ?_⟩
  intro x hx
  rcases Set.mem_iUnion₂.1 (ht hx) with ⟨n, hn, hxn⟩
  exact hballMono (Finset.le_sup hn) hxn

theorem localWhitAux_localCoeff_addChar_locallyConstant (A : AddCharData F) (v : FinPlace F) :
    IsLocallyConstant (A.ψ v) := by
  classical
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  apply (IsLocallyConstant.iff_exists_open (f := A.ψ v)).2
  intro x
  let U : Set K := {y | y - x ∈ O}
  have hOopen : IsOpen (O : Set K) := Valued.isOpen_valuationSubring K
  have hUopen : IsOpen U := by
    change IsOpen ((fun y : K => y - x) ⁻¹' (O : Set K))
    exact hOopen.preimage (by fun_prop)
  refine ⟨U, hUopen, ?_, ?_⟩
  · change x - x ∈ O
    simp [O]
  · intro y hy
    change y - x ∈ O at hy
    have hEq : y = x + (y - x) := by abel
    rw [hEq, AddChar.map_add_eq_mul, A.integral v (y - x) hy, mul_one]

theorem localWhitAux_localCoeff_shiftedKernel_integrable (T : TorusRep D H v)
    (A : AddCharData F) (μ : LocHaar v)
    (φ : v.adicCompletion F → T.V) (hφ : IsLocallyConstant φ) (hφc : HasCompactSupport φ)
    (a : v.adicCompletion F) :
    Integrable (fun y => A.ψ v (-y) • φ (a + y)) μ.μ := by
  let K := v.adicCompletion F
  have hψlc : IsLocallyConstant (fun y : K => A.ψ v (-y)) :=
    (localWhitAux_localCoeff_addChar_locallyConstant A v).comp_continuous (by fun_prop)
  have hφlc : IsLocallyConstant (fun y : K => φ (a + y)) :=
    hφ.comp_continuous (by fun_prop)
  have hloc : IsLocallyConstant (fun y : K => A.ψ v (-y) • φ (a + y)) :=
    hψlc.comp₂ hφlc (fun c x => c • x)
  have hcont : Continuous (fun y : K => A.ψ v (-y) • φ (a + y)) := hloc.continuous
  have hφshift : HasCompactSupport (fun y : K => φ (a + y)) := by
    unfold HasCompactSupport
    let e : Homeomorph K K := Homeomorph.addLeft a
    change IsCompact (tsupport (φ ∘ e))
    rw [tsupport_comp_eq_preimage φ e, ← e.image_symm]
    exact hφc.image e.symm.continuous
  exact hcont.integrable_of_hasCompactSupport (hφshift.smul_left)

theorem localWhitAux_localCoeff_shiftedFourierIntegral (T : TorusRep D H v)
    (A : AddCharData F) (μ : LocHaar v)
    (φ : v.adicCompletion F → T.V) (z : T.V) (hhat : ∀ y,
      ∫ t, A.ψ v (-((y : v.adicCompletion F) * t)) • φ t ∂μ.μ =
        (v.adicCompletionIntegers F : Set (v.adicCompletion F)).indicator (fun _ => z) y)
    (N : ℕ) (hSupport : tsupport φ ⊆ ball v (-(N : ℤ)))
    (a : v.adicCompletion F) :
    ∫ y in ball v (-(N : ℤ)), A.ψ v (-y) • φ (a + y) ∂μ.μ =
      if a ∈ ball v (-(N : ℤ)) then A.ψ v a • z else 0 := by
  classical
  let K := v.adicCompletion F
  let B : Set K := ball v (-(N : ℤ))
  have hBadd {x y : K} (hx : x ∈ B) (hy : y ∈ B) : x + y ∈ B := by
    have hx' : Valued.v x ≤ WithZero.exp (-(-(N : ℤ))) := by
      change Valued.v x ≤ WithZero.exp (-(-(N : ℤ))) at hx
      exact hx
    have hy' : Valued.v y ≤ WithZero.exp (-(-(N : ℤ))) := by
      change Valued.v y ≤ WithZero.exp (-(-(N : ℤ))) at hy
      exact hy
    change Valued.v (x + y) ≤ WithZero.exp (-(-(N : ℤ)))
    exact (map_add_le_max Valued.v x y).trans (max_le hx' hy')
  have hBneg {x : K} (hx : x ∈ B) : -x ∈ B := by
    have hx' : Valued.v x ≤ WithZero.exp (-(-(N : ℤ))) := by
      change Valued.v x ≤ WithZero.exp (-(-(N : ℤ))) at hx
      exact hx
    change Valued.v (-x) ≤ WithZero.exp (-(-(N : ℤ)))
    calc
      Valued.v (-x) = Valued.v x := Valuation.map_neg (v := Valued.v) x
      _ ≤ WithZero.exp (-(-(N : ℤ))) := hx'
  let g : K → T.V := fun t => A.ψ v (-t) • φ t
  have hgSupport (t : K) (ht : t ∉ B) : g t = 0 := by
    have hts : t ∉ tsupport φ := fun hs => ht (hSupport hs)
    have hφt : φ t = 0 := by
      by_contra hne
      apply hts
      change t ∈ closure (Function.support φ)
      exact subset_closure (by simpa [Function.mem_support] using hne)
    simp [g, hφt]
  have hfull : ∫ t in B, g t ∂μ.μ = ∫ t, g t ∂μ.μ :=
    MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero hgSupport
  have hO : (1 : K) ∈ v.adicCompletionIntegers F := by simp
  have hFourier : ∫ t, g t ∂μ.μ = z := by
    have h := hhat (1 : K)
    simpa [g, hO] using h
  have hpsiRel (y : K) : A.ψ v (-y) = A.ψ v a * A.ψ v (-(y + a)) := by
    have hprod : A.ψ v a * A.ψ v (-a) = 1 := by
      calc
        A.ψ v a * A.ψ v (-a) = A.ψ v (a + -a) :=
          (AddChar.map_add_eq_mul (A.ψ v) a (-a)).symm
        _ = A.ψ v 0 := by congr 1; abel
        _ = 1 := AddChar.map_zero_eq_one _
    calc
      A.ψ v (-y) = 1 * A.ψ v (-y) := by simp
      _ = (A.ψ v a * A.ψ v (-a)) * A.ψ v (-y) := by rw [hprod]
      _ = A.ψ v a * A.ψ v (-(y + a)) := by
        rw [show -(y + a) = (-a) + (-y) by abel, AddChar.map_add_eq_mul]
        ring
  have hUtranslate (ha : a ∈ B) : (MeasurableEquiv.addRight a) ⁻¹' B = B := by
    ext y
    change y + a ∈ B ↔ y ∈ B
    constructor
    · intro hya
      have hy' := hBadd hya (hBneg ha)
      have heq : y + a + -a = y := by group
      simpa only [heq] using hy'
    · intro hy
      exact hBadd hy ha
  have hMP (ha : a ∈ B) : MeasurePreserving (MeasurableEquiv.addRight a) μ.μ μ.μ := by
    simpa using MeasureTheory.measurePreserving_add_right μ.μ a
  have hshift (ha : a ∈ B) :
      ∫ y in B, g (y + a) ∂μ.μ = ∫ t in B, g t ∂μ.μ := by
    calc
      ∫ y in B, g (y + a) ∂μ.μ =
          ∫ y in (MeasurableEquiv.addRight a) ⁻¹' B, g (MeasurableEquiv.addRight a y) ∂μ.μ := by
        rw [hUtranslate ha]
        rfl
      _ = ∫ t in B, g t ∂μ.μ :=
        (hMP ha).setIntegral_preimage_emb (MeasurableEquiv.addRight a).measurableEmbedding g B
  by_cases ha : a ∈ B
  · have ha' : a ∈ ball v (-(N : ℤ)) := by simpa [B] using ha
    rw [if_pos ha']
    have hpoint (y : K) : A.ψ v (-y) • φ (a + y) = A.ψ v a • g (y + a) := by
      dsimp [g]
      rw [hpsiRel y]
      rw [add_comm a y]
      simp [smul_smul]
    calc
      ∫ y in B, A.ψ v (-y) • φ (a + y) ∂μ.μ =
          ∫ y in B, A.ψ v a • g (y + a) ∂μ.μ := by
        apply MeasureTheory.setIntegral_congr_fun (show MeasurableSet B from
          (localWhitAux_localCoeff_adicCompletion_ball_compact v N).isClosed.measurableSet)
        intro y hy
        exact hpoint y
      _ = A.ψ v a • ∫ y in B, g (y + a) ∂μ.μ := by rw [integral_smul]
      _ = A.ψ v a • ∫ t in B, g t ∂μ.μ := by rw [hshift ha]
      _ = A.ψ v a • z := by
        rw [hfull, hFourier]
  · have ha' : a ∉ ball v (-(N : ℤ)) := by simpa [B] using ha
    rw [if_neg ha']
    have hzero (y : K) (hy : y ∈ B) : φ (a + y) = 0 := by
      by_contra hne
      have htSupport : a + y ∈ tsupport φ := by
        change a + y ∈ closure (Function.support φ)
        exact subset_closure (by simpa [Function.mem_support] using hne)
      have htB : a + y ∈ B := hSupport htSupport
      have haB : a ∈ B := by
        have h := hBadd htB (hBneg hy)
        have heq : a + y + -y = a := by group
        simpa only [heq] using h
      exact ha haB
    have hzeroInt : ∫ y in B, A.ψ v (-y) • φ (a + y) ∂μ.μ = 0 := by
      have hEq : Set.EqOn (fun y : K => A.ψ v (-y) • φ (a + y))
          (fun _ => (0 : T.V)) B := by
        intro y hy
        simp [hzero y hy]
      calc
        ∫ y in B, A.ψ v (-y) • φ (a + y) ∂μ.μ =
            ∫ y in B, (fun _ : K => (0 : T.V)) y ∂μ.μ := by
          exact MeasureTheory.setIntegral_congr_fun
            (show MeasurableSet B from (localWhitAux_localCoeff_adicCompletion_ball_compact v N).isClosed.measurableSet)
            hEq
        _ = 0 := by simp
    simpa [B] using hzeroInt


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
