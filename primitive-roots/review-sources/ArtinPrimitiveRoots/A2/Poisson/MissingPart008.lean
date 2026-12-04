import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.FiniteRowL2
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.FourierAffine
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.FourierCoefficients
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.FourierFamily
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.HaarDilation
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.LabeledAdditiveSieve
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.Lead.MellinIdentity
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.Lead.OrbitExpansion
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.MellinInversions
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.LocalRadialIntegral
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.LogArchKernel
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.LogFamilyRegularity
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeAdditiveCandidates
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeAdditiveMass
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeDenominators
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeFrequencySeparation
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeLogFamily
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeLogRegularity
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeResidueAdditiveSieve
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeResidueLift
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeResidueMask
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeRowWindow
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ProbeSheetProfile
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.ReflectionRowLift
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.SchwartzAffine
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.SchwartzRadial
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.TensorFourier
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.TensorSheetDecay
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE.TensorSheetIntegrable
import ArtinPrimitiveRoots.A2.Poisson.MissingPart007

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
/-- Corrected `prop:probe-low` consumer, `sol-gate-a2b` (05:194–246): the legacy reflection
route receives the split Gauss characters, including the angular datum used by the admissible
row-character producer. -/
def probeLowStatement (η : HeckeChar F) : Prop :=
  GaussSplit (D := D) (S := S) (H := H) (Bd := Bd) (A := A) (ϑ := ϑ) η →
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Z : ℝ, 2 ≤ Z →
    ‖probe R W (Z ^ a) (Z ^ b) Z‖ ≤ C * Z ^ (933 / 2000 + ε)

theorem poissonAux_po_probe_low_row_window :
    ∃ K : Set S.FSˣ, IsCompact K ∧
      ∀ Z : ℝ, ∀ hZ : 2 ≤ Z, ∀ t : S.FSˣ, ∀ s : S.ExtIdeal,
        W.W1 (qI s.1 / (Z ^ b)) ≠ 0 → ∀ m : S.R,
        W.W0 (S.diag (m : F) *
          ((t * R.sheets.ellU (qI s.1 * (Z ^ a)))⁻¹ : S.FSˣ).val) ≠ 0 →
        ∃ y ∈ K, S.diag (m : F) =
          S.ell D (Z ^ M0) (Real.rpow_pos_of_pos (by linarith) M0) *
            ((t * y : S.FSˣ) : S.FS) := by
  obtain ⟨K, hK, hwindow⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_row_window D S R.sheets
      W.W0 W.W1 W.W0_compact W.W0_units W.W1_compact W.W1_positive_support
      W.W1_smooth.continuous W.W1_nonzero
  refine ⟨K, hK, ?_⟩
  intro Z hZ t s hs m hm
  exact hwindow Z hZ t (qI s.1) hs (S.diag (m : F)) hm

def poissonAux_po_probe_low_log_kernel (u : ℝ) (x : S.FS) : ℂ :=
  ((Real.exp u ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * W.W1 (Real.exp u) *
    W.W0 (x * ((R.sheets.ellU (Real.exp u))⁻¹ : S.FSˣ).val)

theorem poissonAux_po_probe_low_log_regular :
    (∀ x : S.FS, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
      (fun u : ℝ => poissonAux_po_probe_low_log_kernel R W u x)) ∧
      ∀ n : ℕ, Continuous (fun p : ℝ × S.FS =>
        iteratedDeriv n (fun u : ℝ => poissonAux_po_probe_low_log_kernel R W u p.2) p.1) := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_log_regular D S R.sheets
    W.W0 W.W1 W.arch W.finite W.W1_smooth W.W0_tensor

theorem poissonAux_po_probe_low_log_family :
    ∃ lo hi C0 C2 : ℝ, lo < hi ∧ 0 < C0 ∧ 0 < C2 ∧
      ∃ K : Set S.FSˣ, IsCompact K ∧
        (∀ v ∈ tsupport W.W1, Real.log v ∈ Set.Ioo lo hi) ∧
        (∀ x : S.FS, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞)
          (fun u => poissonAux_po_probe_low_log_kernel R W u x)) ∧
        Continuous (fun p : ℝ × S.FS => poissonAux_po_probe_low_log_kernel R W p.1 p.2) ∧
        Continuous (fun p : ℝ × S.FS =>
          iteratedDeriv 2 (fun u => poissonAux_po_probe_low_log_kernel R W u p.2) p.1) ∧
        (∀ x u, u ∈ Set.Icc lo hi →
          ‖poissonAux_po_probe_low_log_kernel R W u x‖ ≤ C0 ∧
          ‖iteratedDeriv 2 (fun v => poissonAux_po_probe_low_log_kernel R W v x) u‖ ≤ C2) ∧
        (∀ x, poissonAux_po_probe_low_log_kernel R W lo x = 0 ∧
          poissonAux_po_probe_low_log_kernel R W hi x = 0 ∧
          deriv (fun u => poissonAux_po_probe_low_log_kernel R W u x) lo = 0 ∧
          deriv (fun u => poissonAux_po_probe_low_log_kernel R W u x) hi = 0) ∧
        (∀ x, x ∉ (Units.val : S.FSˣ → S.FS) '' K →
          ∀ u, poissonAux_po_probe_low_log_kernel R W u x = 0) := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_log_family D S R.sheets W.W0 W.W1
    W.W0_compact W.W0_units W.W1_compact W.W1_positive_support W.W1_smooth.continuous
    W.W1_nonzero (poissonAux_po_probe_low_log_regular R W)

theorem poissonAux_po_probe_low_fourier :
    ∃ T : ℝ, 0 < T ∧ ∃ K : Set S.FSˣ, IsCompact K ∧
      ∃ c : ℤ → S.FS → ℂ, ∃ bound : ℤ → ℝ,
        (∀ j, 0 ≤ bound j) ∧ Summable bound ∧
        (∀ j, Continuous (c j)) ∧
        (∀ j x, ‖c j x‖ ≤ bound j) ∧
        (∀ j x, x ∉ (Units.val : S.FSˣ → S.FS) '' K → c j x = 0) ∧
        ∀ v ∈ tsupport W.W1, ∀ x : S.FS,
          ((v ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * W.W1 v *
              W.W0 (x * ((R.sheets.ellU v)⁻¹ : S.FSˣ).val) =
            ∑' j : ℤ, c j x * Complex.exp
              (((2 * Real.pi : ℝ) : ℂ) * Complex.I * (j : ℂ) *
                (Real.log v : ℂ) / (T : ℂ)) := by
  obtain ⟨lo, hi, C0, C2, hlohi, hC0, hC2, K, hK, hlog, hsmooth,
    hcontinuous, hcontinuous2, hbound, hend, hzero⟩ := poissonAux_po_probe_low_log_family R W
  obtain ⟨bound, hnonneg, hsum, hcoeffContinuous, hcoeffBound, hcoeffZero, hreconstruct⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_probe_sol.fourierCoeffOn_smooth_family lo hi hlohi
      (poissonAux_po_probe_low_log_kernel R W) C0 C2 hC0.le hC2.le hsmooth hcontinuous hcontinuous2
      hbound hend ((Units.val : S.FSˣ → S.FS) '' K) hzero
  refine ⟨hi - lo, sub_pos.mpr hlohi, K, hK,
    (fun j x => fourierCoeffOn hlohi (fun u => poissonAux_po_probe_low_log_kernel R W u x) j),
    bound, hnonneg, hsum, hcoeffContinuous, hcoeffBound, hcoeffZero, ?_⟩
  intro v hv x
  have hvpos : 0 < v := W.W1_positive_support hv
  have hlogv := hlog v hv
  have hs := hreconstruct x (Real.log v) ⟨hlogv.1.le, hlogv.2.le⟩
  simpa [poissonAux_po_probe_low_log_kernel, Real.exp_log hvpos] using hs.tsum_eq.symm

theorem poissonAux_po_probe_low_additive_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ Y : ℝ, 1 ≤ Y →
      ∃ P : Finset S.ExtIdeal,
        (∀ s : S.ExtIdeal, s ∈ P ↔ W.W1 (qI s.1 / Y) ≠ 0) ∧
        ∀ ρ : ∀ s : S.ExtIdeal, ResidueRing R.exterior s → ℂ,
          (∀ s d, ‖ρ s d‖ ≤ 1) →
          (∑ s ∈ P, ∑ᶠ d : ResidueRing R.exterior s,
            ‖(Y : ℂ)⁻¹ * ((qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ρ s d‖ ^ 2)
            ≤ C / Y := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_additive_mass R.exterior W.W1
    W.W1_compact W.W1_positive_support W.W1_smooth.continuous W.W1_nonzero

theorem poissonAux_po_probe_low_residue_lift :
    ∀ s : S.ExtIdeal, ∀ d : ResidueRing R.exterior s, IsUnit d →
      ∃ c : 𝓞 F, IsCoprime (Ideal.span {c}) s.1 ∧
        ∃ r : S.R, (d.out : F) - algebraMap (𝓞 F) F c =
          (bc.gen s : F) * (r : F) := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_residue_lift R.exterior

theorem poissonAux_po_probe_low_residue_frequencies_separated :
    ∀ s t : S.ExtIdeal, ∀ d : ResidueRing R.exterior s, ∀ e : ResidueRing R.exterior t,
      IsUnit d → IsUnit e →
      (d.out : F) / (bc.gen s : F) - (e.out : F) / (bc.gen t : F) ∈ S.R →
      s = t ∧ HEq d e := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_residue_frequencies_separated R.exterior

theorem poissonAux_po_probe_low_nonzero_residue_symbol_isUnit :
    ∀ s : S.ExtIdeal, ∀ d : ResidueRing R.exterior s,
      chiIdealPow D s.1 (d.out : F) 1 ≠ 0 → IsUnit d := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_nonzero_residue_symbol_isUnit R.exterior

theorem poissonAux_po_probe_low_additive_candidates (P : Finset S.ExtIdeal) (V : ℝ)
    (hcutoff : ∀ s ∈ P, idealNorm s.1 ≤ V) :
    let L := Σ s : {s : S.ExtIdeal // s ∈ P},
      {d : ResidueRing R.exterior s.1 // IsUnit d}
    ∃ α : L → S.FS, Function.Injective α ∧
      (∀ p, α p ∈ AdditiveCandidates D S bc V) ∧
      (∀ p, SameModuloSIntegers S (α p)
        (S.diag ((p.2.1.out : F) / (bc.gen p.1.1 : F)))) ∧
      ∃ Q : Finset S.FS,
        (∀ x, x ∈ Q ↔ ∃ p, α p = x) ∧
        ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ¬ SameModuloSIntegers S x y := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_additive_candidates
    R.exterior P V hcutoff

theorem poissonAux_po_probe_low_labeled_sieve (K : Set S.FS) (hK : IsCompact K) :
    ∃ C : ℝ, 0 < C ∧ ∀ N V : ℝ, (hN : 2 ≤ N) → (hV : 2 ≤ V) →
      ∀ (L : Type) [Fintype L] (α : L → S.FS),
        (∀ p, α p ∈ AdditiveCandidates D S bc V) →
        (∀ p q, p ≠ q → ¬ SameModuloSIntegers S (α p) (α q)) →
        ∀ c : L → ℂ,
          (∑' m : {m : S.R // InAdditiveWindow D S K N (by linarith [hN]) m},
            ‖∑ p : L, c p * additivePhase S A m.1 (α p)‖ ^ 2) ≤
            C * (N + V ^ 2) * ∑ p : L, ‖c p‖ ^ 2 := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.additive_sieve_labeled D S H A Bd bc K hK

theorem poissonAux_po_probe_low_residue_additive_sieve (K : Set S.FS) (hK : IsCompact K) :
    ∃ B C : ℝ, 2 ≤ B ∧ 0 < C ∧ ∀ Y N : ℝ, 1 ≤ Y → (hN : 2 ≤ N) →
      ∃ P : Finset S.ExtIdeal,
        (∀ s : S.ExtIdeal, s ∈ P ↔ W.W1 (qI s.1 / Y) ≠ 0) ∧
        ∀ ρ : ∀ s : S.ExtIdeal, ResidueRing R.exterior s → ℂ,
          (∀ s d, ‖ρ s d‖ ≤ 1) →
          (∀ s d, ¬ IsUnit d → ρ s d = 0) →
          (∑' m : {m : S.R // InAdditiveWindow D S K N (by linarith [hN]) m},
            ‖∑ s ∈ P, ∑ᶠ d : ResidueRing R.exterior s,
              (Y : ℂ)⁻¹ * ((qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ρ s d *
                S.e A (S.diag (-(m.1 : F) * (d.out : F) / (bc.gen s : F)))‖ ^ 2) ≤
            C * (N + (B * Y) ^ 2) / Y := by
  exact ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_residue_additive_sieve
    A R.exterior K hK W.W1 W.W1_compact W.W1_positive_support
    W.W1_smooth.continuous W.W1_nonzero

theorem poissonAux_po_probe_low_gauss_sieve (K : Set S.FS) (hK : IsCompact K) :
    ∃ B C : ℝ, 2 ≤ B ∧ 0 < C ∧ ∀ Y N : ℝ, 1 ≤ Y → (hN : 2 ≤ N) →
      ∃ P : Finset S.ExtIdeal,
        (∀ s : S.ExtIdeal, s ∈ P ↔ W.W1 (qI s.1 / Y) ≠ 0) ∧
        ∀ ψ : S.ExtIdeal → ℂ, (∀ s, ‖ψ s‖ ≤ 1) →
          (∑' m : {m : S.R // InAdditiveWindow D S K N (by linarith [hN]) m},
            ‖(Y : ℂ)⁻¹ * ∑ s ∈ P,
              ((qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ s *
                finiteGauss R s (-(m.1 : F))‖ ^ 2) ≤
            C * (N + (B * Y) ^ 2) / Y := by
  obtain ⟨B, C, hB, hC, hsieve⟩ := poissonAux_po_probe_low_residue_additive_sieve R W K hK
  refine ⟨B, C, hB, hC, ?_⟩
  intro Y N hY hN
  obtain ⟨P, hP, hbound⟩ := hsieve Y N hY hN
  refine ⟨P, hP, ?_⟩
  intro ψ hψ
  let ρ (s : S.ExtIdeal) (d : ResidueRing R.exterior s) : ℂ :=
    ψ s * chiIdealPow D s.1 (d.out : F) 1
  have hρ (s : S.ExtIdeal) (d : ResidueRing R.exterior s) : ‖ρ s d‖ ≤ 1 := by
    have hchi := (a2_bridge_SYMBOL D S).ideal_norm_le s.1 (d.out : F) 1
    calc
      _ = ‖ψ s‖ * ‖chiIdealPow D s.1 (d.out : F) 1‖ := norm_mul _ _
      _ ≤ 1 * 1 := mul_le_mul (hψ s) hchi (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hmask (s : S.ExtIdeal) (d : ResidueRing R.exterior s)
      (hd : ¬ IsUnit d) : ρ s d = 0 := by
    have hchi : chiIdealPow D s.1 (d.out : F) 1 = 0 := by
      by_contra hne
      exact hd (poissonAux_po_probe_low_nonzero_residue_symbol_isUnit R s d hne)
    simp only [ρ, hchi, mul_zero]
  have hrow (m : S.R) :
      (Y : ℂ)⁻¹ * (∑ s ∈ P,
        ((qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ψ s * finiteGauss R s (-(m : F))) =
      ∑ s ∈ P, ∑ᶠ d : ResidueRing R.exterior s,
        (Y : ℂ)⁻¹ * ((qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ρ s d *
          S.e A (S.diag (-(m : F) * (d.out : F) / (bc.gen s : F))) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s hs
    let : Fintype (ResidueRing R.exterior s) := R.exterior.residueFinite s
    simp only [finiteGauss, finiteGaussAt, finsum_eq_sum_of_fintype, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d hd
    dsimp only [ρ]
    ring
  calc
    _ = ∑' m : {m : S.R // InAdditiveWindow D S K N (by linarith [hN]) m},
        ‖∑ s ∈ P, ∑ᶠ d : ResidueRing R.exterior s,
          (Y : ℂ)⁻¹ * ((qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ρ s d *
            S.e A (S.diag (-(m.1 : F) * (d.out : F) / (bc.gen s : F)))‖ ^ 2 := by
      apply tsum_congr
      intro m
      rw [hrow]
    _ ≤ _ := hbound ρ hρ hmask


end Poisson

end ArtinPrimitiveRoots.A2
