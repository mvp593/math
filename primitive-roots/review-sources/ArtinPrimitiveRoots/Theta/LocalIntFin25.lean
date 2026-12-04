import ArtinPrimitiveRoots.Theta.LocalIntFin24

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

def localIntAux_localUnitShell (v : FinPlace F) : Set (v.adicCompletion F) :=
  {x | Valued.v x = 1}

theorem localIntAux_localUnitShell_eq_diff (v : FinPlace F) :
    localIntAux_localUnitShell v =
      (v.adicCompletionIntegers F : Set (v.adicCompletion F)) \ ball v 1 := by
  ext x
  have hO : x ∈ v.adicCompletionIntegers F ↔ Valued.v x ≤ 1 := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
  change Valued.v x = 1 ↔ x ∈ v.adicCompletionIntegers F ∧ x ∉ ball v 1
  rw [hO]
  change Valued.v x = 1 ↔ Valued.v x ≤ 1 ∧ ¬ Valued.v x ≤ WithZero.exp (-1 : ℤ)
  constructor
  · intro hx
    rw [hx]
    simp
  · rintro ⟨hO, hnot⟩
    have hne : Valued.v x ≠ 0 := by
      intro hzero
      apply hnot
      rw [hzero]
      exact bot_le
    lift Valued.v x to ℤ using hne with n hn
    have hnle : n ≤ 0 := by
      have h := hO
      rw [← WithZero.exp_zero, WithZero.exp_le_exp] at h
      exact h
    have hngt : -1 < n := by
      by_contra h
      apply hnot
      exact (WithZero.exp_le_exp).mpr (by omega)
    have hn0 : n = 0 := by omega
    simpa [hn0]

theorem localIntAux_localInteger_compact (v : FinPlace F) :
    IsCompact (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
  let K := v.adicCompletion F
  let _ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).RankOne := inferInstance
  let _ : NormedField K := inferInstance
  let _ : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  have hset : (v.adicCompletionIntegers F : Set K) = Metric.closedBall (0 : K) 1 := by
    change (↑((Valued.v : Valuation K (WithZero (Multiplicative ℤ))).integer) : Set K) = _
    exact Valued.toNormedField.setOfPred_mem_integer_eq_closedBall (L := K)
  rw [hset]
  exact hproper.isCompact_closedBall 0 1

theorem localIntAux_localPrimeBall_compact (v : FinPlace F) : IsCompact (ball v 1) := by
  let K := v.adicCompletion F
  let π := unifLoc v
  have hπval : Valued.v (π : K) = WithZero.exp (-1 : ℤ) := by
    have hunif : HeightOneSpectrum.valuation F v (unif v) = WithZero.exp (-1 : ℤ) := by
      dsimp [unif]
      exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
    change Valued.v (algebraMap F K (unif v)) = WithZero.exp (-1 : ℤ)
    change Valued.v ((unif v : F) : K) = WithZero.exp (-1 : ℤ)
    rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hunif
  have hπinvval : Valued.v ((π⁻¹ : Kˣ) : K) = WithZero.exp (1 : ℤ) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hπval]
    simp
  have hball : ball v 1 =
      (fun x : K => (π : K) * x) '' (v.adicCompletionIntegers F : Set K) := by
    ext y
    constructor
    · intro hy
      change Valued.v y ≤ WithZero.exp (-1 : ℤ) at hy
      refine ⟨((π⁻¹ : Kˣ) : K) * y, ?_, ?_⟩
      · change Valued.v (((π⁻¹ : Kˣ) : K) * y) ≤ 1
        rw [map_mul, hπinvval]
        calc
          WithZero.exp (1 : ℤ) * Valued.v y ≤
              WithZero.exp (1 : ℤ) * WithZero.exp (-1 : ℤ) := by gcongr
          _ = 1 := by rw [← WithZero.exp_add]; norm_num
      · simp [mul_assoc]
    · rintro ⟨x, hx, rfl⟩
      change Valued.v ((π : K) * x) ≤ WithZero.exp (-1 : ℤ)
      have hx' : x ∈ v.adicCompletionIntegers F := hx
      rw [HeightOneSpectrum.mem_adicCompletionIntegers] at hx'
      have hxval : Valued.v x ≤ 1 := hx'
      rw [map_mul, hπval]
      calc
        WithZero.exp (-1 : ℤ) * Valued.v x ≤ WithZero.exp (-1 : ℤ) * 1 := by gcongr
        _ = WithZero.exp (-1 : ℤ) := by simp
  rw [hball]
  exact (localIntAux_localInteger_compact v).image (continuous_const.mul continuous_id)

theorem localIntAux_localUnitShell_compact (v : FinPlace F) : IsCompact (localIntAux_localUnitShell v) := by
  have hOclosed : IsClosed (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    have hset : (v.adicCompletionIntegers F : Set (v.adicCompletion F)) =
        Metric.closedBall (0 : v.adicCompletion F) 1 := by
      change (↑((Valued.v : Valuation (v.adicCompletion F)
        (WithZero (Multiplicative ℤ))).integer) : Set (v.adicCompletion F)) = _
      exact Valued.toNormedField.setOfPred_mem_integer_eq_closedBall (L := v.adicCompletion F)
    rw [hset]
    exact Metric.isClosed_closedBall
  have hballopen : IsOpen (ball v 1) := by
    exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hclosed : IsClosed (localIntAux_localUnitShell v) := by
    rw [localIntAux_localUnitShell_eq_diff]
    simpa only [Set.diff_eq] using hOclosed.inter hballopen.isClosed_compl
  exact (localIntAux_localInteger_compact v).of_isClosed_subset hclosed (by
    rw [localIntAux_localUnitShell_eq_diff]
    exact Set.diff_subset)

theorem localIntAux_localUnitShell_realMeasure (μ : LocHaar v) :
    μ.μ.real (localIntAux_localUnitShell v) = 1 - (qv v)⁻¹ := by
  rw [localIntAux_localUnitShell_eq_diff]
  have hballmeas : MeasurableSet (ball v 1) := by
    exact (v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero).measurableSet
  have hballsub : ball v 1 ⊆ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) := by
    intro x hx
    change x ∈ v.adicCompletionIntegers F
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v x ≤ WithZero.exp (-1 : ℤ) at hx
    exact hx.trans (by simp)
  have hOfinite : μ.μ (v.adicCompletionIntegers F : Set (v.adicCompletion F)) ≠ ⊤ := by
    rw [μ.norm_O]
    simp
  rw [MeasureTheory.measureReal_sdiff hballsub hballmeas hOfinite]
  have hball : μ.μ.real (ball v 1) = (qv v)⁻¹ := by
    rw [MeasureTheory.measureReal_def, localIntAux_locHaar_ball_one μ]
    simp [qv]
  rw [hball]
  simp [MeasureTheory.measureReal_def, μ.norm_O]

theorem localIntAux_localUnitShell_ne_zero (x : localIntAux_localUnitShell v) : (x : v.adicCompletion F) ≠ 0 := by
  intro hx
  have h := x.property
  rw [hx] at h
  simp [localIntAux_localUnitShell] at h

noncomputable def localIntAux_localUnitShell.unit (x : localIntAux_localUnitShell v) : (v.adicCompletion F)ˣ :=
  Units.mk0 x (localIntAux_localUnitShell_ne_zero x)

theorem localIntAux_localUnitShell_isLocUnit (x : localIntAux_localUnitShell v) :
    IsLocUnit v (localIntAux_localUnitShell.unit x) := by
  have hx : Valued.v (localIntAux_localUnitShell.unit x : v.adicCompletion F) = 1 := by
    change Valued.v (x : v.adicCompletion F) = 1
    exact x.property
  have hxi :
      Valued.v (((localIntAux_localUnitShell.unit x)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) = 1 := by
    simp [hx]
  constructor
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hx]
  · rw [HeightOneSpectrum.mem_adicCompletionIntegers, hxi]

theorem localIntAux_localUnitShell_charPower_congr (D : FieldData F) (hv : (6 : 𝓞 F) ∉ v.asIdeal)
    (j : ℤ) (x y : localIntAux_localUnitShell v) (hxy : (y : v.adicCompletion F) - x ∈ ball v 1) :
    (localChi D v (localIntAux_localUnitShell.unit y)) ^ j =
      (localChi D v (localIntAux_localUnitShell.unit x)) ^ j := by
  have hlt : Valued.v ((y : v.adicCompletion F) - x) < 1 := by
    change Valued.v ((y : v.adicCompletion F) - x) ≤ WithZero.exp (-1 : ℤ) at hxy
    have hsmall : WithZero.exp (-1 : ℤ) < (1 : WithZero (Multiplicative ℤ)) := by
      rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
      norm_num
    exact lt_of_le_of_lt hxy hsmall
  have hbasic := localChi_basic (D := D) (v := v) hv
  have hχ := hbasic.2.2.2.2 (localIntAux_localUnitShell.unit y) (localIntAux_localUnitShell.unit x)
    (localIntAux_localUnitShell_isLocUnit y) (localIntAux_localUnitShell_isLocUnit x) hlt
  rw [hχ]


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
