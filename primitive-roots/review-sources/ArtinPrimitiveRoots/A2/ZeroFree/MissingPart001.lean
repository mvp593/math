import ArtinPrimitiveRoots.A2.ZeroFree.MissingDensityData
import DedekindResidue.CompletedZeta.Existence
import ArtinPrimitiveRoots.A2.ZeroFree.Nodes
import ArtinPrimitiveRoots.A2.ZeroFree.Density
import ArtinPrimitiveRoots.A2.Poisson.MissingPart004
import ArtinPrimitiveRoots.A2.Poisson.MissingIntegralDefinitions
import ArtinPrimitiveRoots.A2.Interface
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE_ASYM.FiniteContour
import ArtinPrimitiveRoots.A2.Proofs.A2_PROBE_ASYM.SignalEndpoints
import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-MATRIX».M0
import ArtinPrimitiveRoots.A2.Proofs.A2_ROWS.HeightConvolution
import ArtinPrimitiveRoots.A2.Proofs.A2_ROWS.SimplePole
import ArtinPrimitiveRoots.A1.Coeff.IdealSummable
import ArtinPrimitiveRoots.A2.Proofs.QS_ANALYTIC.RNDict
import ArtinPrimitiveRoots.Hecke.Convexity
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

/-- zf:height-decay, 06:389–411. Real strips are fixed, with positive lower z endpoint. -/
theorem zf_height_decay : ∀ lξ rξ lw rw lz rz A0 : ℝ,
  lξ ≤ rξ → lw ≤ rw → 0 < lz → lz ≤ rz → 0 < A0 → ∃ C : ℝ, 0 < C ∧
    ∀ ξ w z : ℂ, lξ ≤ ξ.re → ξ.re ≤ rξ → lw ≤ w.re → w.re ≤ rw → lz ≤ z.re → z.re ≤ rz →
      ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ ≤
        C * Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by
  intro lξ rξ lw rw lz rz A0 hlξrξ hlwrw hlz hlzrz hA0
  obtain ⟨_, _, hM, hW, _⟩ := (po_weights_exist R sd).2 W
  obtain ⟨CM, hCM, hM⟩ := hM lz rz A0 hlz hlzrz hA0
  obtain ⟨CW, hCW, hW⟩ := hW lw rw A0 hlwrw hA0
  let B : ℝ := max |lξ| |rξ| + max |lz| |rz| + 1
  have hB : 0 ≤ B := by positivity
  have hξabs (ξ : ℂ) (hξl : lξ ≤ ξ.re) (hξr : ξ.re ≤ rξ) :
      |ξ.re| ≤ max |lξ| |rξ| := by
    by_cases hξ0 : 0 ≤ ξ.re
    · rw [abs_of_nonneg hξ0]
      exact (hξr.trans (le_trans (le_abs_self rξ) (le_max_right |lξ| |rξ|)))
    · have hξn : ξ.re ≤ 0 := le_of_not_ge hξ0
      rw [abs_of_nonpos hξn]
      have hlow : -|lξ| ≤ ξ.re := (neg_abs_le lξ).trans hξl
      nlinarith [le_abs_self lξ, le_max_left |lξ| |rξ|]
  have hzabs (z : ℂ) (hzl : lz ≤ z.re) (hzr : z.re ≤ rz) :
      |z.re| ≤ max |lz| |rz| := by
    by_cases hz0 : 0 ≤ z.re
    · rw [abs_of_nonneg hz0]
      exact (hzr.trans (le_trans (le_abs_self rz) (le_max_right |lz| |rz|)))
    · have hzn : z.re ≤ 0 := le_of_not_ge hz0
      rw [abs_of_nonpos hzn]
      have hlow : -|lz| ≤ z.re := (neg_abs_le lz).trans hzl
      nlinarith [le_abs_self lz, le_max_left |lz| |rz|]
  refine ⟨Real.exp (B ^ 2) * CM * CW, by positivity, ?_⟩
  intro ξ w z hξl hξr hwl hwr hzl hzr
  have hheight : |ξ.re + z.re - 1| ≤ B := by
    calc
      |ξ.re + z.re - 1| ≤ |ξ.re| + |z.re| + 1 := by
        calc
          |ξ.re + z.re - 1| = |(ξ.re + z.re) + (-1)| := by congr 1 <;> ring
          _ ≤ |ξ.re + z.re| + |-1| := abs_add_le _ _
          _ ≤ |ξ.re| + |z.re| + 1 := by
            have habs : |ξ.re + z.re| ≤ |ξ.re| + |z.re| := abs_add_le _ _
            rw [abs_neg, abs_one]
            linarith
      _ ≤ B := by dsimp [B]; gcongr <;> first | exact hξabs ξ hξl hξr | exact hzabs z hzl hzr
  have hsq : ((ξ + z - 1) ^ 2).re = (ξ.re + z.re - 1) ^ 2 - (ξ.im + z.im) ^ 2 := by
    have hsq' (q : ℂ) : (q ^ 2).re = q.re ^ 2 - q.im ^ 2 := by
      rw [pow_two, Complex.mul_re]
      ring
    calc
      ((ξ + z - 1) ^ 2).re = (ξ + z - 1).re ^ 2 - (ξ + z - 1).im ^ 2 := hsq' _
      _ = (ξ.re + z.re - 1) ^ 2 - (ξ.im + z.im) ^ 2 := by simp <;> ring
  have hexp_eq : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ =
      Real.exp ((ξ.re + z.re - 1) ^ 2) * Real.exp (-((ξ.im + z.im) ^ 2)) := by
    rw [Complex.norm_exp, hsq, Real.exp_sub, Real.exp_neg, div_eq_mul_inv]
  have hsqle : (ξ.re + z.re - 1) ^ 2 ≤ B ^ 2 := by
    have hnonneg : 0 ≤ B - |ξ.re + z.re - 1| := sub_nonneg.mpr hheight
    have hplus : 0 ≤ B + |ξ.re + z.re - 1| := by positivity
    nlinarith [mul_nonneg hnonneg hplus, sq_abs (ξ.re + z.re - 1)]
  have hexp : ‖Complex.exp ((ξ + z - 1) ^ 2)‖ ≤
      Real.exp (B ^ 2) * Real.exp (-((ξ.im + z.im) ^ 2)) := by
    rw [hexp_eq]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsqle) (Real.exp_pos _).le
  have hMbound : ‖weightM R sd W z‖ ≤ CM * (1 + |z.im|) ^ (-A0) := by
    have h := hM z.re z.im hzl hzr
    simpa only [Complex.re_add_im] using h
  have hWbound : ‖weightW1hat W w‖ ≤ CW * (1 + |w.im|) ^ (-A0) := by
    have h := hW w.re w.im hwl hwr
    simpa only [Complex.re_add_im] using h
  have hPz : 0 ≤ (1 + |z.im|) ^ (-A0) := by positivity
  have hPw : 0 ≤ (1 + |w.im|) ^ (-A0) := by positivity
  calc
    ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ =
        ‖Complex.exp ((ξ + z - 1) ^ 2)‖ * ‖weightM R sd W z‖ * ‖weightW1hat W w‖ := by
          simp [norm_mul, mul_assoc]
    _ ≤ (Real.exp (B ^ 2) * Real.exp (-((ξ.im + z.im) ^ 2))) *
          (CM * (1 + |z.im|) ^ (-A0)) * (CW * (1 + |w.im|) ^ (-A0)) := by
          gcongr
    _ = (Real.exp (B ^ 2) * CM * CW) * Real.exp (-((ξ.im + z.im) ^ 2)) *
          (1 + |z.im|) ^ (-A0) * (1 + |w.im|) ^ (-A0) := by ring
/-- zf:height-decay, 06:389-411. Gaussian convolution preserves arbitrary polynomial decay. -/
theorem zf_height_convolution : ∀ A1 : ℝ, 0 < A1 → ∃ A0 C : ℝ, 1 < A0 ∧ 0 < C ∧ ∀ T : ℝ,
  (∫ v : ℝ, Real.exp (-((T + v) ^ 2)) * (1 + |v|) ^ (-A0)) ≤ C * (1 + |T|) ^ (-A1) := by
  exact ArtinPrimitiveRoots.Proofs.A2Rows.zf_height_convolution_proof
/-- def:zf-principal-mellin, 06:458–476: the exact residue scalar in the chosen normalization. -/
def principalConstant : ℂ := HA.RS S ^ 2 / 6 * weightM R sd W (1 / 6) * weightW1hat W 1
def principalSignal (Z : ℝ) : ℂ := fEta (Heta R η U HC) (HA.LS S η) Z

def rowKernel (u : U.U) (Z : ℝ) (ξ w z : ℂ) : ℂ :=
  mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z * (U.q u : ℂ) ^ (-z) *
    HA.LS S 1 (6 * z) * HA.LS S (U.kummer u) w * HC.H u ![ξ,w,z] / HA.LS S (rowTwist η U u) ξ

def rowContribution (C : Finset U.U) (Z : ℝ) : ℂ :=
  tripleVertical 4 4 2 (fun ξ w z => mellinWeight R sd W (Z ^ a) (Z ^ b) Z ξ w z *
    ∑ u ∈ C, (U.q u : ℂ) ^ (-z) * calF R η U u ξ w z)

def principalRw (Z : ℝ) : ℂ := tripleVertical (1 + δ1) (95 / 100) (1 / 6 + δ1) (rowKernel R sd W η U HA HC U.one Z)
def principalRz (Z : ℝ) : ℂ := HA.RS S * weightW1hat W 1 *
  vertical (1 + δ1) (fun ξ => vertical (16 / 100) (fun z =>
    (Z : ℂ) ^ ((a : ℂ) / 2 + ξ - 1 + (h0 : ℂ) * z) * Complex.exp ((ξ + z - 1) ^ 2) *
      weightM R sd W z * HA.LS S 1 (6 * z) * HC.H U.one ![ξ,1,z] / HA.LS S η ξ))

/-- Finite-order Hecke characters take unit-modulus values on ideles. -/
theorem zeroFreeAux_rows_char_unitary (χ : HeckeChar F) (hχ : IsOfFinOrder χ) :
    ∀ x, ‖((χ x : ℂˣ) : ℂ)‖ = 1 := by
  obtain ⟨n, hn, hp⟩ := (isOfFinOrder_iff_pow_eq_one.mp hχ)
  intro x
  have hx : (χ x : ℂˣ) ^ n = 1 := by
    have h := congrArg (fun f : HeckeChar F => f x) hp
    simpa using h
  have hx' : ((χ x : ℂˣ) : ℂ) ^ n = 1 := by
    exact congrArg (fun z : ℂˣ => (z : ℂ)) hx
  have hfin : IsOfFinOrder ((χ x : ℂˣ) : ℂ) := by
    rw [isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, hn, hx'⟩
  exact hfin.norm_eq_one

theorem zeroFreeAux_rows_multiset_prod_norm_le_one {α : Type} (s : Multiset α)
    (f : α → ℂ) (hf : ∀ x, x ∈ s → ‖f x‖ ≤ 1) : ‖(s.map f).prod‖ ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact mul_le_one₀ (hf a (by simp)) (norm_nonneg _) <| ih fun x hx =>
        hf x (Multiset.mem_cons_of_mem hx)

theorem zeroFreeAux_rows_primeValue_norm_le_one (χ : HeckeChar F) (hχ : IsOfFinOrder χ)
    (v : FinPlace F) : ‖χ.primeValue v‖ ≤ 1 := by
  classical
  unfold HeckeChar.primeValue
  split_ifs with hv
  · have h := zeroFreeAux_rows_char_unitary χ hχ (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
      (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))))
    simpa [HeckeChar.loc] using le_of_eq h
  · simp

theorem zeroFreeAux_rows_idealValue_norm_le_one (χ : HeckeChar F) (hχ : IsOfFinOrder χ)
    (I : Ideal (𝓞 F)) : ‖χ.idealValue I‖ ≤ 1 := by
  unfold HeckeChar.idealValue
  apply zeroFreeAux_rows_multiset_prod_norm_le_one
  intro P hP
  by_cases h : P.IsPrime ∧ P ≠ ⊥
  · simpa [h] using zeroFreeAux_rows_primeValue_norm_le_one χ hχ ⟨P, h.1, h.2⟩
  · simp [h]

def zeroFreeAux_rows_absNorm_majorant : ℝ :=
  ∑' I : {I : Ideal (𝓞 F) // I ≠ ⊥}, (Ideal.absNorm I.1 : ℝ) ^ (-(12 / 5 : ℝ))

theorem zeroFreeAux_rows_absNorm_majorant_summable :
    Summable (fun I : {I : Ideal (𝓞 F) // I ≠ ⊥} =>
      (Ideal.absNorm I.1 : ℝ) ^ (-(12 / 5 : ℝ))) := by
  have h := ArtinPrimitiveRoots.A1.Coeff.summable_absNorm_rpow (F := F)
    (12 / 5 : ℝ) (by norm_num)
  exact h.comp_injective Subtype.val_injective

theorem zeroFreeAux_rows_absNorm_majorant_nonneg : 0 ≤ zeroFreeAux_rows_absNorm_majorant (F := F) := by
  unfold zeroFreeAux_rows_absNorm_majorant
  exact tsum_nonneg fun I => Real.rpow_nonneg (Nat.cast_nonneg _) _


end ZeroFree

end ArtinPrimitiveRoots.A2
