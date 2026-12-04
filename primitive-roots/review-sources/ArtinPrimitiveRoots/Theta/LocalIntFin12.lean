import ArtinPrimitiveRoots.Theta.LocalIntFin11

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

/-- **jq:T5-local** (T5 at a finite place of `S`): for `U ⊆ O^{×6}` compact open there is a
big-cell section with `𝒥(π(a(y))f) = 1_U(y)·x` for all `y ∈ K^×`. -/
theorem exists_T5_section (L : FinLocalCover D H v) (T : TorusRep D H v) (A : AddCharData F)
    (μ : LocHaar v) (s : ℂ) (U : Set (v.adicCompletion F)) (hUc : IsCompact U) (hUo : IsOpen U)
    (hU1 : ∀ y ∈ U, Valued.v y = 1)
    (hU6 : ∀ y ∈ U, ∃ c : (v.adicCompletion F)ˣ, y = ((c ^ 6 : (v.adicCompletion F)ˣ) : v.adicCompletion F))
    (x : T.V) :
    ∃ φ : v.adicCompletion F → T.V, IsLocallyConstant φ ∧ HasCompactSupport φ ∧
      ∀ y : (v.adicCompletion F)ˣ,
        jacquet L A μ (rtr (L.a y) (bigCell L T s φ)) = U.indicator (fun _ => x) (y : v.adicCompletion F) := by
  classical
  obtain ⟨φ, hφ, hc, hFourier⟩ :=
    exists_fourier_indicator (A := A) (μ := μ) U hUc hUo x
  refine ⟨φ, hφ, hc, ?_⟩
  intro y
  rw [jacquet_bigCell L T A μ s φ hφ hc y, hFourier (y : v.adicCompletion F)]
  by_cases hy : (y : v.adicCompletion F) ∈ U
  · have hyNorm : absFin v y = 1 := by
      rw [absFin_eq_norm]
      exact Valued.toNormedField.norm_eq_one_iff.mpr (hU1 (y : v.adicCompletion F) hy)
    obtain ⟨c, hc⟩ := hU6 (y : v.adicCompletion F) hy
    have hyEq : y = c ^ 6 := Units.ext hc
    have hσ : T.σa y⁻¹ = LinearMap.id := by
      rw [hyEq]
      have hpow : ((c⁻¹ : (v.adicCompletion F)ˣ) ^ 2) ^ 3 = (c ^ 6)⁻¹ := by
        group
      rw [← hpow]
      exact T.σa_cube (c⁻¹ ^ 2)
    rw [Set.indicator_of_mem hy, hσ]
    simp [hyNorm]
  · rw [Set.indicator_of_notMem hy]
    simp

theorem localIntAux_torus_sigma_uniform_bound (T : TorusRep D H v) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u (x : T.V), ‖T.σa u x‖ ≤ C * ‖x‖ := by
  classical
  let normOp : (T.V →ₗ[ℂ] T.V) → ℝ := fun f => ‖f.toContinuousLinearMap‖
  let opNorm : (v.adicCompletion F)ˣ → ℝ := fun u => normOp (T.σa u)
  have hfinite : (Set.range opNorm).Finite := by
    rw [Set.range_comp' normOp T.σa]
    exact T.σa_finite.image normOp
  have hbounded : BddAbove (Set.range opNorm) := hfinite.bddAbove
  obtain ⟨C, hC⟩ := hbounded
  refine ⟨max C 0, le_max_right _ _, ?_⟩
  intro u x
  have hle : opNorm u ≤ C := hC ⟨u, rfl⟩
  calc
    ‖T.σa u x‖ ≤ opNorm u * ‖x‖ := (T.σa u).toContinuousLinearMap.le_opNorm x
    _ ≤ C * ‖x‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg x)
    _ ≤ max C 0 * ‖x‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg x)

def localIntAux_jacquetUnitShell (v : FinPlace F) : Set (v.adicCompletion F) :=
  {x | absFin v x = 1}

def localIntAux_jacquetShell (v : FinPlace F) (k : ℤ) : Set (v.adicCompletion F) :=
  Set.image (fun x : v.adicCompletion F =>
    ((unifLoc v ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) * x)
    (localIntAux_jacquetUnitShell v)

theorem localIntAux_jacquetUnitShell_compact (v : FinPlace F) : IsCompact (localIntAux_jacquetUnitShell v) := by
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  letI : ProperSpace K := localIntAux_adicCompletion_properSpace v
  have hO : (O : Set K) = Metric.closedBall (0 : K) 1 := by
    change (↑((Valued.v : Valuation K (WithZero (Multiplicative ℤ))).integer) : Set K) = _
    exact Valued.toNormedField.setOfPred_mem_integer_eq_closedBall (L := K)
  have hOcomp : IsCompact (O : Set K) := by
    rw [hO]
    exact isCompact_closedBall 0 1
  have hnormcont : Continuous (fun x : K => absFin v x) := by
    simpa only [absFin_eq_norm] using (continuous_norm : Continuous fun x : K => ‖x‖)
  have hclosed : IsClosed (localIntAux_jacquetUnitShell v) := isClosed_singleton.preimage hnormcont
  have hsub : localIntAux_jacquetUnitShell v ⊆ (O : Set K) := by
    intro x hx
    rw [hO, Metric.mem_closedBall, dist_zero_right, ← absFin_eq_norm, hx]
  exact hOcomp.of_isClosed_subset hclosed hsub

theorem localIntAux_jacquetShell_compact (v : FinPlace F) (k : ℤ) :
    IsCompact (localIntAux_jacquetShell v k) := by
  apply (localIntAux_jacquetUnitShell_compact v).image
  fun_prop

theorem localIntAux_jacquet_unifLoc_valuation (v : FinPlace F) :
    Valued.v (unifLoc v : v.adicCompletion F) = WithZero.exp (-1 : ℤ) := by
  have hπcoerce : (unifLoc v : v.adicCompletion F) =
      algebraMap F (v.adicCompletion F) (unif (F := F) v) := by
    simp [unifLoc, toLoc]
  rw [hπcoerce]
  change Valued.v ((unif (F := F) v : F) : v.adicCompletion F) = WithZero.exp (-1 : ℤ)
  rw [HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
  simpa [unif] using (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec

theorem localIntAux_jacquetShell_radius (v : FinPlace F) (k : ℤ) :
    absFin v ((unifLoc v ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
      (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  let π := unifLoc v
  let q : ℝ := Ideal.absNorm v.asIdeal
  have hπ : absFin v (π : v.adicCompletion F) = q⁻¹ := by
    rw [absFin_eq_norm, FinitePlace.norm_def]
    unfold q
    rw [localIntAux_jacquet_unifLoc_valuation]
    rw [WithZeroMulInt.toNNReal_neg_apply (HeightOneSpectrum.absNorm_ne_zero v) (by simp)]
    rw [WithZero.toAdd_unzero_eq_log (by simp)]
    simp
  calc
    absFin v ((π ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) =
        ‖((π ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F)‖ := absFin_eq_norm v _
    _ = ‖(π : v.adicCompletion F)‖ ^ k := by simp
    _ = (q⁻¹) ^ k := by rw [← absFin_eq_norm, hπ]
    _ = q ^ (-k) := by rw [inv_zpow, zpow_neg]

theorem localIntAux_jacquetShell_mem_radius (v : FinPlace F) (k : ℤ)
    {x : v.adicCompletion F} (hx : x ∈ localIntAux_jacquetShell v k) :
    absFin v x = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
  rcases hx with ⟨u, hu, rfl⟩
  calc
    absFin v (((unifLoc v ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) * u) =
        absFin v ((unifLoc v ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) * absFin v u := by
          simp only [absFin_eq_norm, norm_mul]
    _ = (Ideal.absNorm v.asIdeal : ℝ) ^ (-k) := by
      rw [hu, localIntAux_jacquetShell_radius]
      ring

theorem localIntAux_jacquetShell_valuation (v : FinPlace F) (k : ℤ)
    {x : v.adicCompletion F} (hx : x ∈ localIntAux_jacquetShell v k) :
    Valued.v x = WithZero.exp (-k) := by
  rcases hx with ⟨u, hu, rfl⟩
  have hnorm : ‖u‖ = 1 := by rw [← absFin_eq_norm]; exact hu
  have huval : Valued.v u = 1 := Valued.toNormedField.norm_eq_one_iff.mp hnorm
  calc
    Valued.v (((unifLoc v ^ k : (v.adicCompletion F)ˣ) : v.adicCompletion F) * u) =
        Valued.v (unifLoc v : v.adicCompletion F) ^ k * Valued.v u := by simp
    _ = WithZero.exp (-1 : ℤ) ^ k := by rw [localIntAux_jacquet_unifLoc_valuation, huval]; simp
    _ = WithZero.exp (-k) := by
      rw [← WithZero.exp_zsmul]
      rw [show k • (-1 : ℤ) = -k by ring]

theorem localIntAux_jacquetUnitShell_real_measure_le_one (v : FinPlace F) (μ : LocHaar v) :
    μ.μ.real (localIntAux_jacquetUnitShell v) ≤ 1 := by
  let K := v.adicCompletion F
  let O := v.adicCompletionIntegers F
  have hO : (O : Set K) = Metric.closedBall (0 : K) 1 := by
    change (↑((Valued.v : Valuation K (WithZero (Multiplicative ℤ))).integer) : Set K) = _
    exact Valued.toNormedField.setOfPred_mem_integer_eq_closedBall (L := K)
  have hsub : localIntAux_jacquetUnitShell v ⊆ (O : Set K) := by
    intro x hx
    rw [hO, Metric.mem_closedBall, dist_zero_right, ← absFin_eq_norm, hx]
  have hfinite : μ.μ (O : Set K) ≠ ⊤ := by rw [μ.norm_O]; simp
  calc
    μ.μ.real (localIntAux_jacquetUnitShell v) ≤ μ.μ.real (O : Set K) := measureReal_mono hsub hfinite
    _ = 1 := by
      change (μ.μ (O : Set K)).toReal = 1
      rw [μ.norm_O]
      simp


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
