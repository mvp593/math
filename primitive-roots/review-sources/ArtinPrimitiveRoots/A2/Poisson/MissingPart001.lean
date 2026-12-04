import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.PreserveClosedProofs
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Definitions
import ArtinPrimitiveRoots.A2.Reflection.MissingPart005
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.Complex
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.ComplexFE
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.Finite
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.Exist
import ArtinPrimitiveRoots.A2.Proofs.A2_WEIGHTS.Witness
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-POISSON».P0
import ArtinPrimitiveRoots.A2.Interface
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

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

elab "po_w1_qs_uniform_decay" : tactic => do
  let mut n := Lean.Name.str Lean.Name.anonymous "_private"
  for p in ["ArtinPrimitiveRoots", "A2", "Proofs", "A2-QS-POISSON", "P0"] do
    n := Lean.Name.str n p
  n := Lean.Name.num n 0
  for p in ["ArtinPrimitiveRoots", "A2", "qs_mellin_vertical_decay_uniform_of_zero"] do
    n := Lean.Name.str n p
  liftMetaTactic fun g => do
    let e ← Lean.Meta.mkConstWithFreshMVarLevels n
    g.apply e
  evalTactic (← `(tactic| all_goals assumption))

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
def weightW1hat (w : ℂ) : ℂ := ∫ t in Set.Ioi (0 : ℝ), W.W1 t * (t : ℂ) ^ w / (t : ℂ)
def weightV0 (T : ℝ) : ℂ :=
  ∫ y, weightFourier sd W y ∂(R.sheets.sheet T)


def WeightDecay : Prop :=
  DifferentiableOn ℂ (weightM R sd W) {z | 0 < z.re} ∧ Differentiable ℂ (weightW1hat W) ∧
  (∀ l r A0 : ℝ, 0 < l → l ≤ r → 0 < A0 → ∃ C : ℝ, 0 < C ∧
    ∀ σ τ : ℝ, l ≤ σ → σ ≤ r →
      ‖weightM R sd W (σ + τ * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-A0)) ∧
  (∀ l r A0 : ℝ, l ≤ r → 0 < A0 → ∃ C : ℝ, 0 < C ∧
    ∀ σ τ : ℝ, l ≤ σ → σ ≤ r →
      ‖weightW1hat W (σ + τ * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-A0)) ∧
  (∀ σ : ℝ, 0 < σ → Integrable (fun y =>
    ‖weightFourier sd W y‖ * S.absS y ^ σ) R.sheets.mul)

theorem poissonAux_po_finiteFourier_regular (v : S.Sf)
    (f : v.1.adicCompletion F → ℂ) (hf : IsLocallyConstant f)
    (hfc : HasCompactSupport f) :
    Continuous (ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
      v.1 A (μ v.1) f) ∧
      HasCompactSupport (ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) f) := by
  obtain ⟨k, hperiod⟩ := ArtinPrimitiveRoots.Proofs.a2_weights.finiteTest_exists_period_ball
    v.1 f hf hfc
  constructor
  · exact (ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier_isLocallyConstant
      v.1 A (μ v.1) f hfc).continuous
  · exact ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier_hasCompactSupport_of_period
      v.1 A (μ v.1) f k hperiod

def poissonAux_poFiniteMellinLocal (W : PoissonWeights (S := S))
    (v : S.Sf) (s : ℂ) : ℂ :=
  ∫ y, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
    v.1 A (μ v.1) (W.finite v).1 y * (absFin v.1 y : ℂ) ^ s
    ∂Theta.mulHaarFin (μ v.1)

def poissonAux_poArchMellinLocal (W : PoissonWeights (S := S))
    (w : InfinitePlace F) (s : ℂ) : ℂ :=
  ∫ y, ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz
    (W.arch w) y * (Complex.normSq y : ℂ) ^ s ∂Theta.mulHaarC

def poissonAux_poWeightMScale (sd : S.SelfDualMeasure A)
    (μ : ∀ v : FinPlace F, Theta.LocHaar v) : ℂ :=
  ArtinPrimitiveRoots.Proofs.a2_weights_p.pSheetMulScale *
    ArtinPrimitiveRoots.Proofs.a2_weights_p.pWeightFourierScale sd μ

theorem poissonAux_po_weightM_factorization (W : PoissonWeights (S := S))
    (hW0ne : ∃ y, W.W0 y ≠ 0) (s : ℂ) (hs : 0 < s.re) :
    Integrable (fun y => weightFourier sd W y * (S.absS y : ℂ) ^ s) R.sheets.mul ∧
      weightM R sd W s = poissonAux_poWeightMScale sd μ *
        ((∏ v : S.Sf, poissonAux_poFiniteMellinLocal (A := A) (μ := μ) W v s) *
          ∏ w : InfinitePlace F, poissonAux_poArchMellinLocal W w s) := by
  have hfactor := ArtinPrimitiveRoots.Proofs.a2_weights_p.pWeightM_factorization
    R sd W.arch W.finite W.W0 W.W0_tensor W.W0_compact hW0ne s hs
  constructor
  · simpa [weightFourier] using hfactor.1
  · unfold weightM weightFourier
    simpa [poissonAux_poWeightMScale, poissonAux_poFiniteMellinLocal, poissonAux_poArchMellinLocal] using hfactor.2

theorem poissonAux_po_weightM_differentiable (W : PoissonWeights (S := S))
    (hW0ne : ∃ y, W.W0 y ≠ 0) :
    DifferentiableOn ℂ (weightM R sd W) {z | 0 < z.re} := by
  intro s hs
  have hFin (v : S.Sf) :
      DifferentiableAt ℂ (poissonAux_poFiniteMellinLocal (A := A) (μ := μ) W v) s := by
    obtain ⟨hcont, hcompact⟩ := poissonAux_po_finiteFourier_regular v
      (W.finite v).1 (W.finite v).2.2.2 (W.finite v).2.2.1
    change DifferentiableAt ℂ
      (fun z => ∫ y, ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (W.finite v).1 y * (absFin v.1 y : ℂ) ^ z
          ∂Theta.mulHaarFin (μ v.1)) s
    exact ArtinPrimitiveRoots.Proofs.a2_weights_p.pFiniteMellin_differentiableAt
      v.1 (μ v.1)
      (ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (W.finite v).1)
      hcont hcompact s hs
  have hArch (w : InfinitePlace F) :
      DifferentiableAt ℂ (poissonAux_poArchMellinLocal W w) s := by
    change DifferentiableAt ℂ
      (fun z => ∫ y : ℂ,
        ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (W.arch w) y *
          (Complex.normSq y : ℂ) ^ z ∂Theta.mulHaarC) s
    exact ArtinPrimitiveRoots.Proofs.a2_weights_p.pComplexMellin_differentiableAt
      (ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (W.arch w)) s hs
  have hFinProd : DifferentiableAt ℂ
      (fun z : ℂ => ∏ v : S.Sf, poissonAux_poFiniteMellinLocal (A := A) (μ := μ) W v z) s := by
    apply DifferentiableAt.fun_finsetProd (u := Finset.univ)
    intro v hv
    exact hFin v
  have hArchProd : DifferentiableAt ℂ
      (fun z : ℂ => ∏ w : InfinitePlace F, poissonAux_poArchMellinLocal W w z) s := by
    apply DifferentiableAt.fun_finsetProd (u := Finset.univ)
    intro w hw
    exact hArch w
  have hprod : DifferentiableAt ℂ
      (fun z : ℂ => poissonAux_poWeightMScale sd μ *
        ((∏ v : S.Sf, poissonAux_poFiniteMellinLocal (A := A) (μ := μ) W v z) *
          ∏ w : InfinitePlace F, poissonAux_poArchMellinLocal W w z)) s := by
    exact (differentiableAt_const _).mul (hFinProd.mul hArchProd)
  have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
  have hformula : (weightM R sd W) =ᶠ[𝓝 s]
      fun z => poissonAux_poWeightMScale sd μ *
        ((∏ v : S.Sf, poissonAux_poFiniteMellinLocal (A := A) (μ := μ) W v z) *
          ∏ w : InfinitePlace F, poissonAux_poArchMellinLocal W w z) := by
    filter_upwards [hopen.mem_nhds hs] with z hz
    exact (poissonAux_po_weightM_factorization (R := R) (sd := sd) W hW0ne z hz).2
  exact (hformula.differentiableAt_iff.mpr hprod).differentiableWithinAt

theorem poissonAux_po_weightM_verticalDecay (W : PoissonWeights (S := S))
    (hW0ne : ∃ y, W.W0 y ≠ 0)
    (l r A0 : ℝ) (hl : 0 < l) (hlr : l ≤ r) (hA0 : 0 < A0) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, l ≤ σ → σ ≤ r →
      ‖weightM R sd W (σ + τ * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-A0) := by
  classical
  let m : ℝ := Fintype.card (InfinitePlace F)
  have hnonempty : Nonempty (InfinitePlace F) := inferInstance
  have hmNat : 0 < Fintype.card (InfinitePlace F) := Fintype.card_pos_iff.mpr hnonempty
  have hm : 0 < m := by dsimp [m]; exact_mod_cast hmNat
  let Aarch : ℝ := A0 / m
  have hAarch : 0 < Aarch := div_pos hA0 hm
  let Mfin : S.Sf → ℂ → ℂ := fun v => poissonAux_poFiniteMellinLocal (A := A) (μ := μ) W v
  let March : InfinitePlace F → ℂ → ℂ := fun w => poissonAux_poArchMellinLocal W w
  let K : ℂ := ArtinPrimitiveRoots.Proofs.a2_weights_p.pSheetMulScale *
    ArtinPrimitiveRoots.Proofs.a2_weights_p.pWeightFourierScale sd μ
  have hformula (s : ℂ) (hs : 0 < s.re) :
      weightM R sd W s = K * ((∏ v : S.Sf, Mfin v s) * ∏ w : InfinitePlace F, March w s) := by
    have h := poissonAux_po_weightM_factorization (R := R) (sd := sd) W hW0ne s hs
    simpa [K, Mfin, March, poissonAux_poFiniteMellinLocal, poissonAux_poArchMellinLocal,
      poissonAux_poWeightMScale, mul_assoc] using h.2
  let Cfin : S.Sf → ℝ := fun v =>
    (∫ y, ‖ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
      v.1 A (μ v.1) (W.finite v).1 y‖ * absFin v.1 y ^ l ∂Theta.mulHaarFin (μ v.1)) +
    (∫ y, ‖ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
      v.1 A (μ v.1) (W.finite v).1 y‖ * absFin v.1 y ^ r ∂Theta.mulHaarFin (μ v.1)) + 1
  have hCfin : ∀ v, 0 < Cfin v := by
    intro v
    dsimp [Cfin]
    have hLnonneg : 0 ≤ ∫ y, ‖ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (W.finite v).1 y‖ * absFin v.1 y ^ l ∂Theta.mulHaarFin (μ v.1) :=
      integral_nonneg fun y => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
        (by rw [Theta.absFin_eq_norm]; positivity) _)
    have hRnonneg : 0 ≤ ∫ y, ‖ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (W.finite v).1 y‖ * absFin v.1 y ^ r ∂Theta.mulHaarFin (μ v.1) :=
      integral_nonneg fun y => mul_nonneg (norm_nonneg _) (Real.rpow_nonneg
        (by rw [Theta.absFin_eq_norm]; positivity) _)
    linarith
  let hArchChoice : ∀ w : InfinitePlace F,
      ∃ C : ℝ, 0 < C ∧ ∀ σ τ : ℝ, l ≤ σ → σ ≤ r →
        ‖March w (σ + τ * Complex.I)‖ ≤ C * (1 + |τ|) ^ (-Aarch) := by
    intro w
    simpa [March, poissonAux_poArchMellinLocal] using
      (ArtinPrimitiveRoots.Proofs.a2_weights_p.pComplexMellin_vertical_decay
        (ArtinPrimitiveRoots.Proofs.a2_weights.complexFourierSchwartz (W.arch w))
        l r Aarch hl hlr hAarch)
  let Carch : InfinitePlace F → ℝ := fun w => Classical.choose (hArchChoice w)
  have hCarch : ∀ w, 0 < Carch w ∧ ∀ (σ τ : ℝ), l ≤ σ → σ ≤ r →
      ‖March w (σ + τ * Complex.I)‖ ≤ Carch w * (1 + |τ|) ^ (-Aarch) := by
    intro w
    exact Classical.choose_spec (hArchChoice w)
  let CP : ℝ := ∏ v : S.Sf, Cfin v
  let CA : ℝ := ∏ w : InfinitePlace F, Carch w
  have hCP : 0 ≤ CP := by
    dsimp [CP]
    apply Finset.prod_nonneg
    intro v hv
    exact (hCfin v).le
  have hCA : 0 < CA := by
    dsimp [CA]
    apply Finset.prod_pos
    intro w hw
    exact hCarch w |>.1
  let C : ℝ := (‖K‖ + 1) * CP * CA + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  intro σ τ hσl hσr
  let s : ℂ := (σ : ℂ) + (τ : ℂ) * Complex.I
  have hs : 0 < s.re := by dsimp [s]; simp; exact lt_of_lt_of_le hl hσl
  have hsre : s.re = σ := by simp [s]
  have hsformula := hformula s hs
  have hfinBound (v : S.Sf) : ‖Mfin v s‖ ≤ Cfin v := by
    obtain ⟨hcont, hcompact⟩ := poissonAux_po_finiteFourier_regular v
      (W.finite v).1 (W.finite v).2.2.2 (W.finite v).2.2.1
    have hnorm := ArtinPrimitiveRoots.Proofs.a2_weights_p.pFiniteMellin_norm_bound
      v.1 (μ v.1) (ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (W.finite v).1) hcont hcompact s hs
    have hstrip := ArtinPrimitiveRoots.Proofs.a2_weights_p.pFiniteWeighted_integral_strip_le
      v.1 (μ v.1) (ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
        v.1 A (μ v.1) (W.finite v).1) hcont hcompact l r σ hl hlr hσl hσr
    have hnormσ : ‖Mfin v s‖ ≤
        ∫ y, ‖ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
          v.1 A (μ v.1) (W.finite v).1 y‖ * absFin v.1 y ^ σ
          ∂Theta.mulHaarFin (μ v.1) := by
      simpa [Mfin, poissonAux_poFiniteMellinLocal, hsre] using hnorm
    have hCfinBound :
        (∫ y, ‖ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
          v.1 A (μ v.1) (W.finite v).1 y‖ * absFin v.1 y ^ l
          ∂Theta.mulHaarFin (μ v.1)) +
        ∫ y, ‖ArtinPrimitiveRoots.Proofs.a2_weights.finiteFourier
          v.1 A (μ v.1) (W.finite v).1 y‖ * absFin v.1 y ^ r
          ∂Theta.mulHaarFin (μ v.1) ≤ Cfin v := by
      dsimp [Cfin]
      linarith
    exact hnormσ.trans hstrip |>.trans hCfinBound
  have hArchBound (w : InfinitePlace F) :
      ‖March w s‖ ≤ Carch w * (1 + |τ|) ^ (-Aarch) := by
    have h := (hCarch w).2 σ τ hσl hσr
    simpa [March, poissonAux_poArchMellinLocal, s] using h
  have hFinProd : ∏ v : S.Sf, ‖Mfin v s‖ ≤ CP := by
    exact Finset.prod_le_prod₀
      (fun v hv => norm_nonneg _)
      (fun v hv => hfinBound v)
  have hArchProd : ∏ w : InfinitePlace F, ‖March w s‖ ≤
      CA * (1 + |τ|) ^ (-A0) := by
    let d : ℝ := (1 + |τ|) ^ (-Aarch)
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hprod : ∏ w : InfinitePlace F, ‖March w s‖ ≤
        ∏ w : InfinitePlace F, Carch w * d := by
      exact Finset.prod_le_prod₀
        (fun w hw => norm_nonneg _)
        (fun w hw => by simpa [d] using hArchBound w)
    have hprodEq : (∏ w : InfinitePlace F, Carch w * d) = CA * d ^ Fintype.card (InfinitePlace F) := by
      simp [CA, Finset.prod_mul_distrib]
    have hpow : d ^ Fintype.card (InfinitePlace F) = (1 + |τ|) ^ (-A0) := by
      dsimp [d, Aarch, m]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      have hmEq : (Fintype.card (InfinitePlace F) : ℝ) = m := rfl
      rw [hmEq]
      field_simp [ne_of_gt hm]
    calc
      _ ≤ ∏ w : InfinitePlace F, Carch w * d := hprod
      _ = CA * d ^ Fintype.card (InfinitePlace F) := hprodEq
      _ = CA * (1 + |τ|) ^ (-A0) := by rw [hpow]
  have hnormFormula : ‖weightM R sd W s‖ =
      ‖K‖ * (∏ v : S.Sf, ‖Mfin v s‖) * ∏ w : InfinitePlace F, ‖March w s‖ := by
    rw [hsformula]
    simp only [norm_mul, norm_prod]
    ring
  have hbound : ‖weightM R sd W s‖ ≤
      (‖K‖ * CP * CA) * (1 + |τ|) ^ (-A0) := by
    rw [hnormFormula]
    calc
      _ ≤ ‖K‖ * CP * (∏ w : InfinitePlace F, ‖March w s‖) := by
        gcongr
      _ ≤ ‖K‖ * CP * (CA * (1 + |τ|) ^ (-A0)) := by
        exact mul_le_mul_of_nonneg_left hArchProd (mul_nonneg (norm_nonneg _) hCP)
      _ = _ := by ring
  have hbound' : ‖weightM R sd W s‖ ≤ C * (1 + |τ|) ^ (-A0) := by
    dsimp [C]
    have hdec : 0 ≤ (1 + |τ|) ^ (-A0) := Real.rpow_nonneg (by positivity) _
    have hcoef : ‖K‖ * CP * CA ≤ (‖K‖ + 1) * CP * CA + 1 := by
      have hnormK : 0 ≤ ‖K‖ := norm_nonneg _
      have hCPCA : 0 ≤ CP * CA := mul_nonneg hCP hCA.le
      calc
        ‖K‖ * CP * CA = ‖K‖ * (CP * CA) := by ring
        _ ≤ (‖K‖ + 1) * (CP * CA) :=
          mul_le_mul_of_nonneg_right (by linarith) hCPCA
        _ = (‖K‖ + 1) * CP * CA := by ring
        _ ≤ (‖K‖ + 1) * CP * CA + 1 := le_add_of_nonneg_right (by norm_num)
    exact hbound.trans (mul_le_mul_of_nonneg_right hcoef hdec)
  simpa [s] using hbound'


end Poisson

end ArtinPrimitiveRoots.A2
