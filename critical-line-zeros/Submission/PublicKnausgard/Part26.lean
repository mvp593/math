/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part25
import Lean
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

section Src_Distinct67_WPC_SrcT2

open MeasureTheory
open scoped BigOperators Real

noncomputable section

namespace Distinct67.WPCSrc

open BHB BHB.MT BHB.M2

theorem Jc_nonneg : 0 ≤ Jc := by
  unfold Jc
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _

theorem I2c_nonneg : 0 ≤ I2c := by
  unfold I2c
  exact intervalIntegral.integral_nonneg zero_le_one fun x _ => sq_nonneg _

namespace DL

theorem integral_dP_sq' : ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * -dPpoly (1 - u) = Jc := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * -dPpoly (1 - u) = (fun x => dPpoly x ^ 2) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => dPpoly x ^ 2) 1]
  norm_num
  rfl

theorem integral_P_sq' : ∫ u in (0 : ℝ)..1, Ppoly (1 - u) * Ppoly (1 - u) = I2c := by
  have e : ∀ u : ℝ, Ppoly (1 - u) * Ppoly (1 - u) = (fun x => Ppoly x ^ 2) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => Ppoly x ^ 2) 1]
  norm_num
  rfl

theorem integral_dP_P' : ∫ u in (0 : ℝ)..1, -dPpoly (1 - u) * Ppoly (1 - u) = -(P1c ^ 2 / 2) := by
  have e : ∀ u : ℝ, -dPpoly (1 - u) * Ppoly (1 - u) = (fun x => -(dPpoly x * Ppoly x)) (1 - u) := by
    intro u
    simp only
    ring
  simp only [e]
  rw [intervalIntegral.integral_comp_sub_left (fun x => -(dPpoly x * Ppoly x)) 1]
  norm_num
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun x => Ppoly x ^ 2 / 2) (dPpoly x * Ppoly x) x := by
    intro x _
    refine (((hasDerivAt_Ppoly x).pow 2).div_const 2).congr_deriv ?_
    push_cast
    ring
  have hc : Continuous (fun x => dPpoly x * Ppoly x) := continuous_dPpoly.mul continuous_Ppoly
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable 0 1), Ppoly_zero]
  unfold P1c
  ring

end DL

theorem sum_integral_dF (i j : ℕ) (hij : i + j ≤ 3) :
    ∑ r₂ ∈ Finset.range (i + 1), ∑ r₁ ∈ Finset.range (j + 1),
        ((i.choose r₂ : ℝ) * (j.choose r₁ : ℝ) * (-1) ^ (i - r₂ + (j - r₁)))
          * ∫ u in (0 : ℝ)..1, dF r₁ u * dF r₂ u * u ^ (i - r₂ + (j - r₁))
      = kap i j := by
  have hi : i ≤ 3 := by omega
  have hj : j ≤ 3 := by omega
  rw [BHB.M2.DL.sum_integral_eq, kap_eq']
  simp only [BHB.M2.sum_choose_dF i hi, BHB.M2.sum_choose_dF j hj]
  interval_cases i <;> interval_cases j <;> first
    | omega
    | (simp (config := {decide := true}) only [kap', ↓reduceIte, mul_zero, zero_mul,
        intervalIntegral.integral_zero]; done)
    | (simp (config := {decide := true}) only [kap', ↓reduceIte]; first
        | exact DL.integral_dP_sq'
        | exact DL.integral_dP_P'
        | exact DL.integral_P_sq'
        | (simp only [mul_comm (Ppoly _)]; exact DL.integral_dP_P'))

theorem BrSum_asymp' {C₀ : ℝ} (hM : MobiusHyp C₀) {θ : ℝ} (hθ : 0 < θ) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T → ∀ l : ℝ,
      |BrSum θ T l - (l ^ 3 * Jc / (3 * Real.log (ymol θ T)) + l ^ 2 * (P1c ^ 2 / 2)
          + l * Real.log (ymol θ T) * I2c)|
        ≤ C * (1 + |l| + Real.log (ymol θ T)) ^ 3 / Real.log (ymol θ T) ^ 2 := by
  obtain ⟨C, T₀, h⟩ := Dsum_asymp hM hθ
  refine ⟨(|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * |C|
      + (|(1 : ℝ)| + |2 * stj 0|) * |C|
      + 1 / 6 * |C| + 1 / 6 * |C| + 1 / 2 * |C| + 1 / 2 * |C|
      + (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * |Jc|
      + (|stj 0| + |-(2 * stj 1)|) * P1c ^ 2
      + |2 * stj 0 * I2c| * 1, max T₀ (Real.exp (1 / θ)), fun T hT l => ?_⟩
  have hT0 : T₀ ≤ T := le_trans (le_max_left _ _) hT
  have hTe : Real.exp (1 / θ) ≤ T := le_trans (le_max_right _ _) hT
  have hTpos : 0 < T := lt_of_lt_of_le (Real.exp_pos _) hTe
  have hly1 : 1 ≤ Real.log (ymol θ T) := by
    rw [BHB.MT.log_ymol hTpos θ]
    have h1 : 1 / θ ≤ Real.log T := (Real.le_log_iff_exp_le hTpos).mpr hTe
    calc (1 : ℝ) = θ * (1 / θ) := by field_simp
      _ ≤ θ * Real.log T := mul_le_mul_of_nonneg_left h1 hθ.le
  have hD := h T hT0
  rw [BrSum_eq]
  generalize Real.log (ymol θ T) = ly at hly1 hD ⊢
  have hly0 : 0 < ly := by linarith
  have hlyne : ly ≠ 0 := hly0.ne'
  have hlS : |l| ≤ 1 + |l| + ly := by linarith
  have hlyS : ly ≤ 1 + |l| + ly := by
    have := abs_nonneg l
    linarith
  have hS1 : 1 ≤ 1 + |l| + ly := hly1.trans hlyS
  generalize 1 + |l| + ly = S at hlS hlyS hS1 ⊢
  have hCabs : ∀ i j : ℕ, i + j ≤ 3 →
      |Dsum θ T i j - kap i j * ly ^ (i + j) / ly| ≤ |C| * ly ^ (i + j) / ly ^ 2 := by
    intro i j hij
    refine (hD i j hij).trans ?_
    have h1 : 0 ≤ ly ^ (i + j) / ly ^ 2 := by positivity
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_abs_self C) h1
  have d00 := hCabs 0 0 (by norm_num)
  have d10 := hCabs 1 0 (by norm_num)
  have d01 := hCabs 0 1 (by norm_num)
  have d11 := hCabs 1 1 (by norm_num)
  have d30 := hCabs 3 0 (by norm_num)
  have d03 := hCabs 0 3 (by norm_num)
  have d21 := hCabs 2 1 (by norm_num)
  have d12 := hCabs 1 2 (by norm_num)
  have k00 : kap 0 0 = Jc := by rw [kap_eq']; simp [kap']
  have k10 : kap 1 0 = -(P1c ^ 2 / 2) := by rw [kap_eq']; simp [kap']
  have k01 : kap 0 1 = -(P1c ^ 2 / 2) := by rw [kap_eq']; simp [kap']
  have k11 : kap 1 1 = I2c := by rw [kap_eq']; simp [kap']
  rw [k00] at d00
  rw [k10] at d10
  rw [k01] at d01
  rw [k11] at d11
  rw [DL.kap_30] at d30
  rw [DL.kap_03] at d03
  rw [DL.kap_21] at d21
  rw [DL.kap_12] at d12
  have hC0 : 0 ≤ |C| := abs_nonneg C

  have a3 : |l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|(1 / 3 : ℝ)| + |stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 3 := by
    have e : l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = 1 / 3 * l ^ 3 + stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_cub_le hlS hS1 _ _ _ _
  have a2 : |l ^ 2 / 2 + stj 0 * l - 2 * stj 1|
      ≤ (|(1 / 2 : ℝ)| + |stj 0| + |-(2 * stj 1)|) * S ^ 2 := by
    have e : l ^ 2 / 2 + stj 0 * l - 2 * stj 1 = 1 / 2 * l ^ 2 + stj 0 * l + -(2 * stj 1) := by
      ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have a1 : |l + 2 * stj 0| ≤ (|(1 : ℝ)| + |2 * stj 0|) * S ^ 1 := by
    have e : l + 2 * stj 0 = 1 * l + 2 * stj 0 := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r2 : |stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2|
      ≤ (|stj 0| + |-(2 * stj 1)| + |2 * stj 2|) * S ^ 2 := by
    have e : stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2
        = stj 0 * l ^ 2 + -(2 * stj 1) * l + 2 * stj 2 := by ring
    rw [e]
    exact DL.abs_quad_le hlS hS1 _ _ _
  have r1 : |stj 0 * l - 2 * stj 1| ≤ (|stj 0| + |-(2 * stj 1)|) * S ^ 1 := by
    have e : stj 0 * l - 2 * stj 1 = stj 0 * l + -(2 * stj 1) := by ring
    rw [e]
    exact DL.abs_lin_le hlS hS1 _ _
  have r0 : |2 * stj 0 * I2c| ≤ |2 * stj 0 * I2c| * S ^ 0 := by
    rw [pow_zero, mul_one]
  have c6 : |(1 / 6 : ℝ)| ≤ 1 / 6 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have c2 : |(1 / 2 : ℝ)| ≤ 1 / 2 * S ^ 0 := by
    rw [pow_zero, mul_one, abs_of_nonneg (by norm_num)]
  have e1 : |Jc * ly ^ 1 / ly ^ 2| ≤ |Jc| * ly ^ 1 / ly ^ 2 := by
    rw [mul_div_assoc, mul_div_assoc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ly ^ 1 / ly ^ 2)]
  have e2 : |P1c ^ 2 * ly ^ 2 / ly ^ 2| ≤ P1c ^ 2 * ly ^ 2 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))
  have e3 : |1 * ly ^ 3 / ly ^ 2| ≤ 1 * ly ^ 3 / ly ^ 2 :=
    le_of_eq (abs_of_nonneg (by positivity))

  have b1 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a3 d00
  have b2 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d10
  have b3 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a2 d01
  have b4 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) hC0 a1 d11
  have b5 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d30
  have b6 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c6 d03
  have b7 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d21
  have b8 := DL.prod_bound hly1 hlyS (by norm_num) (by norm_num) hC0 c2 d12
  have b9 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (abs_nonneg Jc) r2 e1
  have b10 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by positivity) r1 e2
  have b11 := DL.prod_bound hly1 hlyS (by norm_num) (by positivity) (by norm_num) r0 e3
  have hid : (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * Dsum θ T 0 0
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 + Dsum θ T 0 1)
        + (l + 2 * stj 0) * Dsum θ T 1 1
        + (Dsum θ T 3 0 + Dsum θ T 0 3) / 6 - (Dsum θ T 2 1 + Dsum θ T 1 2) / 2
        - (l ^ 3 * Jc / (3 * ly) + l ^ 2 * (P1c ^ 2 / 2) + l * ly * I2c)
      = (l ^ 3 / 3 + stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2)
            * (Dsum θ T 0 0 - Jc * ly ^ (0 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 1 0 - -(P1c ^ 2 / 2) * ly ^ (1 + 0) / ly)
        - (l ^ 2 / 2 + stj 0 * l - 2 * stj 1) * (Dsum θ T 0 1 - -(P1c ^ 2 / 2) * ly ^ (0 + 1) / ly)
        + (l + 2 * stj 0) * (Dsum θ T 1 1 - I2c * ly ^ (1 + 1) / ly)
        + 1 / 6 * (Dsum θ T 3 0 - 0 * ly ^ (3 + 0) / ly)
        + 1 / 6 * (Dsum θ T 0 3 - 0 * ly ^ (0 + 3) / ly)
        - 1 / 2 * (Dsum θ T 2 1 - 0 * ly ^ (2 + 1) / ly)
        - 1 / 2 * (Dsum θ T 1 2 - 0 * ly ^ (1 + 2) / ly)
        + (stj 0 * l ^ 2 - 2 * stj 1 * l + 2 * stj 2) * (Jc * ly ^ 1 / ly ^ 2)
        + (stj 0 * l - 2 * stj 1) * (P1c ^ 2 * ly ^ 2 / ly ^ 2)
        + 2 * stj 0 * I2c * (1 * ly ^ 3 / ly ^ 2) := by
    field_simp
    ring
  rw [hid]
  refine (DL.abs_sum11_le b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11).trans (le_of_eq ?_)
  ring

theorem integral_main_le' (w : Weight) {θ : ℝ} (hθ : 0 < θ) (_hθ1 : θ ≤ 1) : ∃ C T₀ : ℝ,
    ∀ T : ℝ, T₀ ≤ T →
      |(∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C, T₁, h⟩ := H0_moment w
  have hJ := Jc_nonneg
  have hI2 := I2c_nonneg
  refine ⟨|C| * (Jc / (3 * θ) + P1c ^ 2 / 2 + θ * I2c), max T₁ 3, fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_max_left _ _) hT
  have hT3 : (3 : ℝ) ≤ T := le_trans (le_max_right _ _) hT
  have hT0 : 0 < T := by linarith
  have hL : 1 ≤ Real.log T := one_le_log hT3
  have hL0 : 0 < Real.log T := lt_of_lt_of_le zero_lt_one hL
  have hly : Real.log (ymol θ T) = θ * Real.log T := BHB.MT.log_ymol hT0 θ
  rw [hly]
  set L := Real.log T with hLdef
  have m3 := h T hT1 3 (by norm_num)
  have m2 := h T hT1 2 (by norm_num)
  have m1 := h T hT1 1 (by norm_num)
  set M3 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 3 with hM3
  set M2 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 2 with hM2
  set M1 := ∫ t : ℝ, H0 w T t * Real.log (|t| / (2 * π)) ^ 1 with hM1
  have i3 := (integrable_H0_log w hT0 3).const_mul (Jc / (3 * (θ * L)))
  have i2 := (integrable_H0_log w hT0 2).const_mul (P1c ^ 2 / 2)
  have i1 := (integrable_H0_log w hT0 1).const_mul (θ * L * I2c)
  have e : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * (θ * L))
        + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
        + Real.log (|t| / (2 * π)) * (θ * L) * I2c))
      = Jc / (3 * (θ * L)) * M3 + P1c ^ 2 / 2 * M2 + θ * L * I2c * M1 := by
    have s : (∫ t : ℝ, H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * (θ * L))
          + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
          + Real.log (|t| / (2 * π)) * (θ * L) * I2c))
        = ∫ t : ℝ, (Jc / (3 * (θ * L)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
          + P1c ^ 2 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2))
          + θ * L * I2c * (H0 w T t * Real.log (|t| / (2 * π)) ^ 1) :=
      integral_congr_ae (Filter.Eventually.of_forall fun t => by ring)
    have i32 : Integrable (fun t : ℝ => Jc / (3 * (θ * L)) * (H0 w T t * Real.log (|t| / (2 * π)) ^ 3)
        + P1c ^ 2 / 2 * (H0 w T t * Real.log (|t| / (2 * π)) ^ 2)) := i3.add i2
    rw [s, integral_add i32 i1, integral_add i3 i2, integral_const_mul, integral_const_mul,
      integral_const_mul]
  rw [e]
  have hθ0 : θ ≠ 0 := hθ.ne'
  have hLne : L ≠ 0 := hL0.ne'
  have hπ : (2 * π : ℝ) ≠ 0 := by positivity
  have key : Jc / (3 * (θ * L)) * M3 + P1c ^ 2 / 2 * M2 + θ * L * I2c * M1
        - cM θ * w.kap1 * T * L ^ 3 / (2 * π)
      = Jc / (3 * (θ * L)) * (M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1))
        + P1c ^ 2 / 2 * (M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1))
        + θ * L * I2c * (M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1)) := by
    rw [cM_eq']
    unfold cM'
    field_simp
    ring
  rw [key]
  have c3 : 0 ≤ Jc / (3 * (θ * L)) := div_nonneg hJ (by positivity)
  have c2 : 0 ≤ P1c ^ 2 / 2 := by positivity
  have c1 : 0 ≤ θ * L * I2c := mul_nonneg (by positivity) hI2
  have hTL : 0 ≤ T * L ^ 2 := by positivity
  have hC := le_abs_self C
  have b3 : |Jc / (3 * (θ * L)) * (M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1))|
      ≤ |C| * (Jc / (3 * θ)) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c3]
    calc Jc / (3 * (θ * L)) * |M3 - w.kap1 / (2 * π) * T * L ^ (3 + 1)|
        ≤ Jc / (3 * (θ * L)) * (C * T * L ^ 3) := mul_le_mul_of_nonneg_left m3 c3
      _ = C * (Jc / (3 * θ) * (T * L ^ 2)) := by
          field_simp
      _ ≤ |C| * (Jc / (3 * θ) * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (div_nonneg hJ (by positivity)) hTL)
      _ = |C| * (Jc / (3 * θ)) * (T * L ^ 2) := by ring
  have b2 : |P1c ^ 2 / 2 * (M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1))|
      ≤ |C| * (P1c ^ 2 / 2) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c2]
    calc P1c ^ 2 / 2 * |M2 - w.kap1 / (2 * π) * T * L ^ (2 + 1)|
        ≤ P1c ^ 2 / 2 * (C * T * L ^ 2) := mul_le_mul_of_nonneg_left m2 c2
      _ = C * (P1c ^ 2 / 2 * (T * L ^ 2)) := by ring
      _ ≤ |C| * (P1c ^ 2 / 2 * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg c2 hTL)
      _ = |C| * (P1c ^ 2 / 2) * (T * L ^ 2) := by ring
  have b1 : |θ * L * I2c * (M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1))|
      ≤ |C| * (θ * I2c) * (T * L ^ 2) := by
    rw [abs_mul, abs_of_nonneg c1]
    calc θ * L * I2c * |M1 - w.kap1 / (2 * π) * T * L ^ (1 + 1)|
        ≤ θ * L * I2c * (C * T * L ^ 1) := mul_le_mul_of_nonneg_left m1 c1
      _ = C * (θ * I2c * (T * L ^ 2)) := by ring
      _ ≤ |C| * (θ * I2c * (T * L ^ 2)) :=
          mul_le_mul_of_nonneg_right hC (mul_nonneg (mul_nonneg hθ.le hI2) hTL)
      _ = |C| * (θ * I2c) * (T * L ^ 2) := by ring
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  calc _ ≤ |C| * (Jc / (3 * θ)) * (T * L ^ 2) + |C| * (P1c ^ 2 / 2) * (T * L ^ 2)
          + |C| * (θ * I2c) * (T * L ^ 2) := add_le_add (add_le_add b3 b2) b1
    _ = |C| * (Jc / (3 * θ) + P1c ^ 2 / 2 + θ * I2c) * T * L ^ 2 := by ring

theorem M2pred_asymp (w : Weight) {θ : ℝ} (hθ : 0 < θ) (hθ1 : θ ≤ 1) {C₀ : ℝ}
    (hM : MobiusHyp C₀) : ∃ C T₀ : ℝ, ∀ T : ℝ, T₀ ≤ T →
      |M2pred w θ T - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)| ≤ C * T * Real.log T ^ 2 := by
  obtain ⟨C₁, T₁, h₁⟩ := BrSum_asymp' hM hθ
  obtain ⟨C₂, T₂, h₂⟩ := integral_main_le' w hθ hθ1
  obtain ⟨C₃, T₃, h₃⟩ := integral_err_le w hθ hθ1
  refine ⟨|C₁| * |C₃| + |C₂|, max (max T₁ T₂) (max T₃ 3), fun T hT => ?_⟩
  have hT1 : T₁ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT
  have hT2 : T₂ ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT
  have hT3 : T₃ ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hT
  have hT4 : (3 : ℝ) ≤ T := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hT
  have hT0 : 0 < T := by linarith
  have hL0 : 0 ≤ Real.log T := le_trans zero_le_one (one_le_log hT4)
  have hly0 : 0 ≤ Real.log (ymol θ T) :=
    Real.log_nonneg (Real.one_le_rpow (by linarith) hθ.le)
  have hTL : 0 ≤ T * Real.log T ^ 2 := by positivity
  have a2 := h₂ T hT2
  obtain ⟨i3, a3⟩ := h₃ T hT3
  have hI := integrable_H0_BrSum w θ hT0
  have hm : Integrable (fun t : ℝ => H0 w T t
      * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
        + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
        + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)) := by
    have j1 := (integrable_H0_log w hT0 3).const_mul (Jc / (3 * Real.log (ymol θ T)))
    have j2 := (integrable_H0_log w hT0 2).const_mul (P1c ^ 2 / 2)
    have j3 := (integrable_H0_log w hT0 1).const_mul (Real.log (ymol θ T) * I2c)
    refine ((j1.add j2).add j3).congr (Filter.Eventually.of_forall fun t => ?_)
    simp only [Pi.add_apply]
    ring
  rw [M2pred_eq_integral w θ hT0]
  have e : (∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)
      = ((∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
          - ∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
        + ((∫ t : ℝ, H0 w T t
            * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))
          - cM θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  have d1 : |(∫ t : ℝ, H0 w T t * BrSum θ T (Real.log (|t| / (2 * π))))
        - ∫ t : ℝ, H0 w T t
          * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
      ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := by
    rw [← integral_sub hI hm]
    have hb : ∀ t : ℝ, ‖H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
          - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
            + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
            + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)‖
        ≤ |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2)) := by
      intro t
      rw [← mul_sub, Real.norm_eq_abs, abs_mul]
      have h := h₁ T hT1 (Real.log (|t| / (2 * π)))
      have hE : 0 ≤ (1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
          / Real.log (ymol θ T) ^ 2 := by positivity
      have h' : |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
          ≤ |C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2) := by
        refine h.trans ?_
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_right (le_abs_self _) hE
      calc |H0 w T t| * |BrSum θ T (Real.log (|t| / (2 * π)))
            - (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c)|
          ≤ |H0 w T t| * (|C₁| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := mul_le_mul_of_nonneg_left h' (abs_nonneg _)
        _ = |C₁| * (|H0 w T t| * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
            / Real.log (ymol θ T) ^ 2)) := by ring
    calc |∫ t : ℝ, (H0 w T t * BrSum θ T (Real.log (|t| / (2 * π)))
            - H0 w T t * (Real.log (|t| / (2 * π)) ^ 3 * Jc / (3 * Real.log (ymol θ T))
              + Real.log (|t| / (2 * π)) ^ 2 * (P1c ^ 2 / 2)
              + Real.log (|t| / (2 * π)) * Real.log (ymol θ T) * I2c))|
        ≤ ∫ t : ℝ, |C₁| * (|H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2)) := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_of_norm_le (i3.const_mul _) (Filter.Eventually.of_forall hb)
      _ = |C₁| * ∫ t : ℝ, |H0 w T t|
            * ((1 + |Real.log (|t| / (2 * π))| + Real.log (ymol θ T)) ^ 3
              / Real.log (ymol θ T) ^ 2) := integral_const_mul _ _
      _ ≤ |C₁| * (C₃ * T * Real.log T ^ 2) := mul_le_mul_of_nonneg_left a3 (abs_nonneg _)
  have d2 : |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) := by
    have : C₃ * T * Real.log T ^ 2 ≤ |C₃| * (T * Real.log T ^ 2) := by
      calc C₃ * T * Real.log T ^ 2 = C₃ * (T * Real.log T ^ 2) := by ring
        _ ≤ |C₃| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
    calc |C₁| * (C₃ * T * Real.log T ^ 2) ≤ |C₁| * (|C₃| * (T * Real.log T ^ 2)) :=
          mul_le_mul_of_nonneg_left this (abs_nonneg _)
      _ = |C₁| * |C₃| * (T * Real.log T ^ 2) := by ring
  have d3 : C₂ * T * Real.log T ^ 2 ≤ |C₂| * (T * Real.log T ^ 2) := by
    calc C₂ * T * Real.log T ^ 2 = C₂ * (T * Real.log T ^ 2) := by ring
      _ ≤ |C₂| * (T * Real.log T ^ 2) := mul_le_mul_of_nonneg_right (le_abs_self _) hTL
  calc _ ≤ |C₁| * |C₃| * (T * Real.log T ^ 2) + |C₂| * (T * Real.log T ^ 2) :=
        add_le_add (d1.trans d2) (a2.trans d3)
    _ = (|C₁| * |C₃| + |C₂|) * T * Real.log T ^ 2 := by ring

end Distinct67.WPCSrc
end
end Src_Distinct67_WPC_SrcT2

section Src_Distinct67_WPC_Second

open MeasureTheory Filter
open scoped BigOperators Real

noncomputable section

set_option Elab.async false

open Distinct67.WPC

#gt_transport Distinct67.WPCSrc.AQ.hasDerivAt_GA1 Distinct67.WPCSrc.GA_facts Distinct67.WPCSrc.AQ.Ppoly_C2_bound
  Distinct67.WPCSrc.QQn_asymp Distinct67.WPCSrc.contDiff_AAm Distinct67.WPCSrc.norm_deriv_AAm_le
  Distinct67.WPCSrc.contDiff_QQm Distinct67.WPCSrc.norm_deriv_QQm_le

gt_theorem BHB.MTP.AQ.hasDerivAt_GA1 := Distinct67.WPC.Distinct67.WPCSrc.AQ.hasDerivAt_GA1
gt_theorem BHB.MTP.GA_facts := Distinct67.WPC.Distinct67.WPCSrc.GA_facts
gt_theorem BHB.MTP.AQ.Ppoly_C2_bound := Distinct67.WPC.Distinct67.WPCSrc.AQ.Ppoly_C2_bound
gt_theorem BHB.MTP.QQn_asymp := Distinct67.WPC.Distinct67.WPCSrc.QQn_asymp
gt_theorem BHB.MTP.contDiff_AAm := Distinct67.WPC.Distinct67.WPCSrc.contDiff_AAm
gt_theorem BHB.MTP.norm_deriv_AAm_le := Distinct67.WPC.Distinct67.WPCSrc.norm_deriv_AAm_le
gt_theorem BHB.MTP.contDiff_QQm := Distinct67.WPC.Distinct67.WPCSrc.contDiff_QQm
gt_theorem BHB.MTP.norm_deriv_QQm_le := Distinct67.WPC.Distinct67.WPCSrc.norm_deriv_QQm_le

#gt_transport Distinct67.WPCSrc.DDc_Glead Distinct67.WPCSrc.sqInt_exp_Xi Distinct67.WPCSrc.leadPoly_diag
  Distinct67.WPCSrc.leadPoly_approx Distinct67.WPCSrc.cM_add_cP

gt_theorem BHB.MTP.DDc_Glead := Distinct67.WPC.Distinct67.WPCSrc.DDc_Glead
gt_theorem BHB.MTP.sqInt_exp_Xi := Distinct67.WPC.Distinct67.WPCSrc.sqInt_exp_Xi
gt_theorem BHB.MTP.leadPoly_diag := Distinct67.WPC.Distinct67.WPCSrc.leadPoly_diag
gt_theorem BHB.MTP.leadPoly_approx := Distinct67.WPC.Distinct67.WPCSrc.leadPoly_approx
gt_theorem BHB.cM_add_cP := Distinct67.WPC.Distinct67.WPCSrc.cM_add_cP

#gt_transport Distinct67.WPCSrc.sum_integral_dF

gt_theorem BHB.M2.sum_integral_dF := Distinct67.WPC.Distinct67.WPCSrc.sum_integral_dF

#gt_transport Distinct67.WPCSrc.M2pred_asymp
gt_theorem BHB.M2.M2pred_asymp := Distinct67.WPC.Distinct67.WPCSrc.M2pred_asymp

#gt_transport BHB.S2_reduction BHB.PrimeLin_sub_MainP BHB.M2inf_asymp BHB.MainP_asymp BHB.Red.summable_S2

namespace Distinct67.WPC

theorem c2_eq_Dgram (g : Tap) {θ : ℝ} (hθ : 0 < θ) :
    Distinct67.WPC.BHB.c2 g θ * 1 = Distinct67.Dgram g.P g.P θ := by
  have e : Distinct67.WPC.BHB.c2 g θ = (g.P.eval 1) ^ 2 / 3
      + θ * g.P.eval 1 * (∫ x in (0 : ℝ)..1, g.P.eval x)
      + θ ^ 2 * (∫ x in (0 : ℝ)..1, g.P.eval x) ^ 2
      + (∫ x in (0 : ℝ)..1, g.P.derivative.eval x ^ 2) / (12 * θ) := rfl
  have e2 : (∫ x in (0 : ℝ)..1, g.P.derivative.eval x * g.P.derivative.eval x)
      = ∫ x in (0 : ℝ)..1, g.P.derivative.eval x ^ 2 :=
    intervalIntegral.integral_congr fun x _ => by ring
  rw [e, Distinct67.Dgram, Distinct67.mP, e2]
  field_simp
  ring

theorem detector_eq (g : Tap) (θ T : ℝ) (s : ℂ) :
    Distinct67.detector g.P θ T s
      = deriv riemannZeta s * Distinct67.WPC.BHB.Bmol g θ T s / (Real.log T : ℂ) := rfl

theorem second_moment (hRH : RiemannHypothesis) (g : Tap) (w : _root_.BHB.Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (Distinct67.detector g.P θ T z * star (Distinct67.detector g.P θ T z)).re)
      (Distinct67.Dgram g.P g.P θ) := by
  rw [← c2_eq_Dgram g hθ, mul_one]
  intro ε hε
  set δ := ε / (8 * π) with hδdef
  have hδ : 0 < δ := by positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.S2_reduction g hRH w hθ hθ' δ hδ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.PrimeLin_sub_MainP g w hθ hθ' δ hδ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.M2inf_asymp g hRH w hθ hθ' δ hδ),
    eventually_atTop.mpr (Distinct67.WPC.BHB.MainP_asymp g hRH w hθ hθ' δ hδ)]
    with T hT h₁ h₂ h₃ h₄
  have hL : 0 < Real.log T := Real.log_pos (by linarith)
  have hL2 : 0 < Real.log T ^ 2 := by positivity
  have hπ := Real.pi_pos
  have hsum := (Distinct67.WPC.BHB.Red.summable_S2 g hRH w hθ hT).hasSum.div_const (Real.log T ^ 2)
  refine ⟨Distinct67.WPC.BHB.S2 g w.h θ T / Real.log T ^ 2, hsum.congr_fun ?_, ?_⟩
  · intro z
    rw [detector_eq]
    set a : ℂ := deriv riemannZeta (z : ℂ) * Distinct67.WPC.BHB.Bmol g θ T (z : ℂ)
    have hstar : star (a / (Real.log T : ℂ)) = (starRingEnd ℂ) (a / (Real.log T : ℂ)) := rfl
    rw [hstar, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq, norm_div,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL, div_pow]
    unfold TMA.cw
    ring
  · have hc := Distinct67.WPC.BHB.cM_add_cP g hθ.ne'
    have hr : ∀ z y : ℂ, |z.re - y.re| ≤ ‖z - y‖ := fun z y => by
      rw [← Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have b2 := (hr _ _).trans h₂
    have key : |Distinct67.WPC.BHB.S2 g w.h θ T
        - Distinct67.WPC.BHB.c2 g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)|
        ≤ 4 * δ * T * Real.log T ^ 3 := by
      rw [← hc]
      have e : Distinct67.WPC.BHB.S2 g w.h θ T
          - (Distinct67.WPC.BHB.cM g θ + Distinct67.WPC.BHB.cP g θ) * w.kap1 * T * Real.log T ^ 3
            / (2 * π)
          = (Distinct67.WPC.BHB.S2 g w.h θ T - (Distinct67.WPC.BHB.M2inf g w.h θ T
              + (Distinct67.WPC.BHB.PrimeLin g w.h θ T).re))
            + ((Distinct67.WPC.BHB.PrimeLin g w.h θ T).re - (Distinct67.WPC.BHB.MainP g w.h θ T).re)
            + (Distinct67.WPC.BHB.M2inf g w.h θ T
              - Distinct67.WPC.BHB.cM g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π))
            + ((Distinct67.WPC.BHB.MainP g w.h θ T).re
              - Distinct67.WPC.BHB.cP g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) := by ring
      rw [e]
      refine (abs_add_le _ _).trans ?_
      refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
      refine (add_le_add (add_le_add (abs_add_le _ _) le_rfl) le_rfl).trans ?_
      linarith
    have e : Distinct67.WPC.BHB.S2 g w.h θ T / Real.log T ^ 2
        - w.kap1 * Distinct67.WPC.BHB.c2 g θ * TMA.Dsc T
        = (Distinct67.WPC.BHB.S2 g w.h θ T
          - Distinct67.WPC.BHB.c2 g θ * w.kap1 * T * Real.log T ^ 3 / (2 * π)) / Real.log T ^ 2 := by
      unfold TMA.Dsc
      field_simp
    rw [e, abs_div, abs_of_pos hL2, div_le_iff₀ hL2]
    refine key.trans (le_of_eq ?_)
    rw [hδdef]
    unfold TMA.Dsc
    field_simp
    ring

end Distinct67.WPC
end
end Src_Distinct67_WPC_Second

section Src_Distinct67_WPC_Polar

open MeasureTheory Filter Polynomial
open scoped BigOperators

noncomputable section

namespace Distinct67.WPC

def monoP (n : ℕ) : Polynomial ℝ := (1 / ((n : ℝ) + 1) ^ 2) • X ^ (n + 1)

theorem monoP_eval (n : ℕ) (x : ℝ) : (monoP n).eval x = x ^ (n + 1) / ((n : ℝ) + 1) ^ 2 := by
  simp [monoP]
  ring

theorem monoP_deriv_eval (n : ℕ) (x : ℝ) : (monoP n).derivative.eval x = x ^ n / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [monoP]
  field_simp

theorem monoP_dderiv_eval (n : ℕ) (x : ℝ) :
    (monoP n).derivative.derivative.eval x = (n : ℝ) * x ^ (n - 1) / ((n : ℝ) + 1) := by
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  simp [monoP, Polynomial.derivative_X_pow]
  field_simp

def monoTap (n : ℕ) : Tap where
  P := monoP n
  zero := by simp [monoP]
  mem := by
    intro x hx
    rw [monoP_eval]
    have h1 : x ^ (n + 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h0 : 0 ≤ x ^ (n + 1) := pow_nonneg hx.1 _
    have hn : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)])
    refine ⟨div_nonneg h0 (by positivity), ?_⟩
    rw [div_le_one (by positivity)]
    linarith
  dmem := by
    intro x hx
    rw [monoP_deriv_eval]
    have h1 : x ^ n ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h0 : 0 ≤ x ^ n := pow_nonneg hx.1 _
    have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    refine ⟨div_nonneg h0 (by positivity), ?_⟩
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  ddmem := by
    intro x hx
    rw [monoP_dderiv_eval]
    have h1 : x ^ (n - 1) ≤ 1 := pow_le_one₀ hx.1 hx.2
    have h0 : 0 ≤ x ^ (n - 1) := pow_nonneg hx.1 _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [abs_of_nonneg (div_nonneg (mul_nonneg hn0 h0) (by positivity)), div_le_one (by positivity)]
    nlinarith

def avgTap (g h : Tap) : Tap where
  P := (1 / 2 : ℝ) • (g.P + h.P)
  zero := by simp [g.zero, h.zero]
  mem := by
    intro x hx
    have a := g.mem x hx
    have b := h.mem x hx
    simp only [eval_smul, eval_add, smul_eq_mul]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  dmem := by
    intro x hx
    have a := g.dmem x hx
    have b := h.dmem x hx
    simp only [derivative_smul, derivative_add, eval_smul, eval_add, smul_eq_mul]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  ddmem := by
    intro x hx
    have a := g.ddmem x hx
    have b := h.ddmem x hx
    simp only [derivative_smul, derivative_add, eval_smul, eval_add, smul_eq_mul]
    rw [abs_le] at a b ⊢
    constructor <;> linarith [a.1, a.2, b.1, b.2]

theorem Bmol_add (P R : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    Bmol (P + R) θ T s = Bmol P θ T s + Bmol R θ T s := by
  unfold Bmol
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_add]
  push_cast
  ring

theorem Bmol_smul (c : ℝ) (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    Bmol (c • P) θ T s = c * Bmol P θ T s := by
  unfold Bmol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [eval_smul, smul_eq_mul]
  push_cast
  ring

theorem detector_add (P R : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    detector (P + R) θ T s = detector P θ T s + detector R θ T s := by
  unfold detector
  rw [Bmol_add]
  ring

theorem detector_smul (c : ℝ) (P : Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    detector (c • P) θ T s = c * detector P θ T s := by
  unfold detector
  rw [Bmol_smul]
  ring

theorem detector_sum {ι : Type*} (S : Finset ι) (a : ι → ℝ) (Q : ι → Polynomial ℝ) (θ T : ℝ) (s : ℂ) :
    detector (∑ i ∈ S, a i • Q i) θ T s = ∑ i ∈ S, (a i : ℂ) * detector (Q i) θ T s := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simpa using detector_smul 0 0 θ T s
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, detector_add, detector_smul, ih]

theorem mP_add (P R : Polynomial ℝ) (θ : ℝ) : mP (P + R) θ = mP P θ + mP R θ := by
  unfold mP
  simp only [eval_add]
  rw [intervalIntegral.integral_add (P.continuous.intervalIntegrable 0 1)
    (R.continuous.intervalIntegrable 0 1)]
  ring

theorem mP_smul (c : ℝ) (P : Polynomial ℝ) (θ : ℝ) : mP (c • P) θ = c * mP P θ := by
  unfold mP
  simp only [eval_smul, smul_eq_mul]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem Dgram_comm (P R : Polynomial ℝ) (θ : ℝ) : Dgram P R θ = Dgram R P θ := by
  unfold Dgram
  rw [mul_comm (mP P θ), mul_comm (P.eval 1)]
  congr 4
  exact intervalIntegral.integral_congr fun t _ => mul_comm _ _

theorem Dgram_add_left (P P' R : Polynomial ℝ) (θ : ℝ) :
    Dgram (P + P') R θ = Dgram P R θ + Dgram P' R θ := by
  unfold Dgram
  rw [mP_add]
  simp only [derivative_add, eval_add, add_mul]
  have i1 : IntervalIntegrable (fun x => P.derivative.eval x * R.derivative.eval x) volume 0 1 :=
    (P.derivative.continuous.mul R.derivative.continuous).intervalIntegrable 0 1
  have i2 : IntervalIntegrable (fun x => P'.derivative.eval x * R.derivative.eval x) volume 0 1 :=
    (P'.derivative.continuous.mul R.derivative.continuous).intervalIntegrable 0 1
  rw [intervalIntegral.integral_add i1 i2]
  ring

theorem Dgram_smul_left (c : ℝ) (P R : Polynomial ℝ) (θ : ℝ) :
    Dgram (c • P) R θ = c * Dgram P R θ := by
  unfold Dgram
  rw [mP_smul]
  simp only [derivative_smul, eval_smul, smul_eq_mul, mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

theorem Dgram_add_right (P R R' : Polynomial ℝ) (θ : ℝ) :
    Dgram P (R + R') θ = Dgram P R θ + Dgram P R' θ := by
  rw [Dgram_comm, Dgram_add_left, Dgram_comm R, Dgram_comm R']

theorem Dgram_smul_right (c : ℝ) (P R : Polynomial ℝ) (θ : ℝ) :
    Dgram P (c • R) θ = c * Dgram P R θ := by
  rw [Dgram_comm, Dgram_smul_left, Dgram_comm]

theorem Dgram_zero_left (R : Polynomial ℝ) (θ : ℝ) : Dgram 0 R θ = 0 := by
  have h := Dgram_smul_left 0 0 R θ
  simpa using h

theorem Dgram_sum_left {ι : Type*} (S : Finset ι) (a : ι → ℝ) (Q : ι → Polynomial ℝ) (R : Polynomial ℝ)
    (θ : ℝ) : Dgram (∑ i ∈ S, a i • Q i) R θ = ∑ i ∈ S, a i * Dgram (Q i) R θ := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using Dgram_zero_left R θ
  | insert b S hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Dgram_add_left, Dgram_smul_left, ih]

theorem Dgram_sum_right {ι : Type*} (S : Finset ι) (b : ι → ℝ) (Q : ι → Polynomial ℝ) (P : Polynomial ℝ)
    (θ : ℝ) : Dgram P (∑ j ∈ S, b j • Q j) θ = ∑ j ∈ S, b j * Dgram P (Q j) θ := by
  rw [Dgram_comm, Dgram_sum_left]
  exact Finset.sum_congr rfl fun j _ => by rw [Dgram_comm]

theorem re_mul_star_polar (a b : ℂ) :
    (a * star b).re = 2 * ((a + b) / 2 * star ((a + b) / 2)).re - (a * star a).re / 2
      - (b * star b).re / 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring

theorem cross_moment (hRH : RiemannHypothesis) (g h : Tap) (w : _root_.BHB.Weight) {θ : ℝ} (hθ : 0 < θ)
    (hθ' : θ < 1 / 2) :
    MomentLimit w.toHeightWeight
      (fun T z => (detector g.P θ T z * star (detector h.P θ T z)).re) (Dgram g.P h.P θ) := by
  have hM := second_moment hRH (avgTap g h) w hθ hθ'
  have hg := second_moment hRH g w hθ hθ'
  have hh := second_moment hRH h w hθ hθ'
  have hc := ((hM.const_mul 2).add (hg.const_mul (-(1 / 2)))).add (hh.const_mul (-(1 / 2)))
  have hval : 2 * Dgram (avgTap g h).P (avgTap g h).P θ + -(1 / 2) * Dgram g.P g.P θ
      + -(1 / 2) * Dgram h.P h.P θ = Dgram g.P h.P θ := by
    show 2 * Dgram ((1 / 2 : ℝ) • (g.P + h.P)) ((1 / 2 : ℝ) • (g.P + h.P)) θ + _ + _ = _
    rw [Dgram_smul_left, Dgram_smul_right, Dgram_add_left, Dgram_add_right, Dgram_add_right,
      Dgram_comm h.P g.P]
    ring
  rw [hval] at hc
  refine hc.congr fun T z => ?_
  have hd : detector (avgTap g h).P θ T z = (detector g.P θ T z + detector h.P θ T z) / 2 := by
    show detector ((1 / 2 : ℝ) • (g.P + h.P)) θ T z = _
    rw [detector_smul, detector_add]
    push_cast
    ring
  rw [hd, re_mul_star_polar (detector g.P θ T z) (detector h.P θ T z)]
  ring

theorem poly_eq_sum_mono (P : Polynomial ℝ) (hP : P.eval 0 = 0) :
    P = ∑ n ∈ Finset.range P.natDegree, (P.coeff (n + 1) * ((n : ℝ) + 1) ^ 2) • monoP n := by
  conv_lhs => rw [P.as_sum_range_C_mul_X_pow, Finset.sum_range_succ']
  have h0 : P.coeff 0 = 0 := by rw [Polynomial.coeff_zero_eq_eval_zero, hP]
  rw [h0, C_0, zero_mul, add_zero]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hn : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
  rw [monoP, smul_smul, mul_assoc, mul_one_div_cancel hn, mul_one, Polynomial.smul_eq_C_mul]

theorem gram (hRH : RiemannHypothesis) (w : _root_.BHB.Weight) (P R : Polynomial ℝ) (hP : P.eval 0 = 0)
    (hR : R.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (detector R θ T z)).re)
      (Dgram P R θ) := by
  set S := Finset.range P.natDegree
  set S' := Finset.range R.natDegree
  set a : ℕ → ℝ := fun n => P.coeff (n + 1) * ((n : ℝ) + 1) ^ 2
  set b : ℕ → ℝ := fun n => R.coeff (n + 1) * ((n : ℝ) + 1) ^ 2
  have eP := poly_eq_sum_mono P hP
  have eR := poly_eq_sum_mono R hR
  have hsum : MomentLimit w.toHeightWeight
      (fun T z => ∑ i ∈ S, ∑ j ∈ S', a i * b j *
        (detector (monoTap i).P θ T z * star (detector (monoTap j).P θ T z)).re)
      (∑ i ∈ S, ∑ j ∈ S', a i * b j * Dgram (monoTap i).P (monoTap j).P θ) :=
    MomentLimit.sum S fun i _ => MomentLimit.sum S' fun j _ =>
      (cross_moment hRH (monoTap i) (monoTap j) w hθ hθ').const_mul (a i * b j)
  have hval : ∑ i ∈ S, ∑ j ∈ S', a i * b j * Dgram (monoTap i).P (monoTap j).P θ = Dgram P R θ := by
    rw [eP, eR, Dgram_sum_left]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Dgram_sum_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    show a i * b j * Dgram (monoP i) (monoP j) θ = a i * (b j * Dgram (monoP i) (monoP j) θ)
    ring
  rw [hval] at hsum
  refine hsum.congr fun T z => ?_
  conv_rhs => rw [eP, eR, detector_sum, detector_sum]
  rw [star_sum, Finset.sum_mul_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  show a i * b j * (detector (monoP i) θ T z * star (detector (monoP j) θ T z)).re = _
  rw [star_mul', show star (b j : ℂ) = (b j : ℂ) from Complex.conj_ofReal _]
  rw [show (a i : ℂ) * detector (monoP i) θ T z * ((b j : ℂ) * star (detector (monoP j) θ T z))
      = ((a i * b j : ℝ) : ℂ) * (detector (monoP i) θ T z * star (detector (monoP j) θ T z)) by
    push_cast; ring]
  rw [Complex.re_ofReal_mul]

end Distinct67.WPC
end
end Src_Distinct67_WPC_Polar

section Src_Distinct67_DetectorMoments

open MeasureTheory Filter
open scoped BigOperators

noncomputable section

namespace Distinct67

theorem detector_gram (hRH : RiemannHypothesis) (w : BHB.Weight) (P R : Polynomial ℝ) (hP : P.eval 0 = 0)
    (hR : R.eval 0 = 0) {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    MomentLimit w.toHeightWeight (fun T z => (detector P θ T z * star (detector R θ T z)).re) (Dgram P R θ) :=
  WPC.gram hRH w P R hP hR hθ hθ'

end Distinct67
end
end Src_Distinct67_DetectorMoments

section Src_Distinct67_WPD_Defs

open Filter Complex
open scoped BigOperators ArithmeticFunction Real

noncomputable section

namespace Distinct67.WPD

def varpi (n : ℕ) : ℝ := ∑ d ∈ n.divisors, ArithmeticFunction.vonMangoldt d * Real.log d

def ckn (T : ℝ) (k n : ℕ) : ℝ :=
  let k' := k / Nat.gcd k n
  let n' := n / Nat.gcd k n
  if k' = 1 then (Real.log T - Real.log n') ^ 2 / 2 - varpi n'
  else if k'.Prime then Real.log k' / ((k' : ℝ) - 1) * (Real.log n' - Real.log T + Real.log k' / 2)
  else if Squarefree k' ∧ k'.primeFactors.card = 2 then
    ∏ l ∈ k'.primeFactors, Real.log l / ((l : ℝ) - 1)
  else 0

def MM (T : ℝ) (x a : ℕ → ℝ) : ℝ :=
  (Real.log T)⁻¹ ^ 2 * ∑' k : ℕ, ∑' n : ℕ, x k * a n / n * ckn T k n

def Xpoly (a : ℕ → ℝ) (s : ℂ) : ℂ := ∑' n : ℕ, (a n : ℂ) * (n : ℂ) ^ (-s)

structure CondN (h : ℝ) (R : ℕ) (M T : ℝ) (a : ℕ → ℝ) : Prop where
  supp : ∀ n, a n ≠ 0 → 1 ≤ n ∧ (n : ℝ) ≤ T ^ h ∧ n.primeFactors.card ≤ R
  bdd : ∀ n, |a n| ≤ M * ∏ p ∈ n.primeFactors, un T p
  bv : ∀ m, 1 ≤ m → ∃ wm : ℝ → ℝ, (∀ t, 0 ≤ t → |wm t| ≤ M) ∧
    eVariationOn wm (Set.Ici 0) ≤ ENNReal.ofReal M ∧
    ∀ p, p.Prime → ¬ p ∣ m → a (p * m) = un T p * wm (un T p)

def molCoef (P : Polynomial ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  (ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k)

def kernCoef (d : ℕ) (K : (Fin d → ℝ) → ℝ) (T : ℝ) (n : ℕ) : ℝ :=
  if Squarefree n ∧ n.primeFactors.card = d then
    (∏ p ∈ n.primeFactors, un T p) * K (fun i => un T ((n.primeFactors.sort (· ≤ ·)).getD i 0))
  else 0

open LowBand BHB BHB.Red

def diagCoef (L : LowBand.Data) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange L.θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k = n then L.b T k * dco (Xtr T) m else 0

def forwCoef (L : LowBand.Data) (T : ℝ) (n : ℕ) : ℝ :=
  ∑ k ∈ Krange L.θ T, ∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then L.b T k * dco (Xtr T) m * Λ (n / (m * k)) else 0

def Zcross (L : LowBand.Data) (w : BHB.Weight) (T : ℝ) (A : ℂ → ℂ) : ℂ :=
  zsum w.h T (fun s => deriv riemannZeta s * BmolP L.P L.θ T s * (starRingEnd ℂ) (A s))

structure NData where
  L : LowBand.Data
  hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |L.P x| ≤ 1
  S : ℝ → Finset ℕ
  v : ℝ → ℕ → ℝ
  h : ℝ
  hh : 0 < h
  hh₁ : h < 1
  hS : ∀ T, 2 ≤ T → S T ⊆ Krange h T
  hv : ∀ T n, n ∉ S T → v T n = 0
  M : ℝ
  hM : 0 ≤ M ∧ ∀ T, 2 ≤ T → ∀ n, |v T n| ≤ M

  hτ : ∃ (c : ℕ) (Cτ : ℝ), ∀ T, 2 ≤ T → ∀ n ∈ S T, (n.divisors.card : ℝ) ≤ Cτ * (1 + Real.log T) ^ c
  hsum : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ∑ n ∈ S T, |v T n| / n ≤ C

namespace NData
variable (D : NData)

def V (T : ℝ) (s : ℂ) : ℂ := D9.dirPoly (D.S T) (D.v T) s

def ZV (w : BHB.Weight) (T : ℝ) : ℂ := Zcross D.L w T (D.V T)

def LinVp (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
    ∑' M : ℕ, (acoefV k n M : ℂ) * wtwo w.h T ((M : ℝ) * n / k)

def AV (T : ℝ) (k u : ℕ) : ℝ := ∑ n ∈ D.S T, if n ∣ u then D.v T n * acoefV k n (u / n) else 0

def LinV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)

def MainV (w : BHB.Weight) (T : ℝ) : ℂ :=
  ∑ k ∈ Krange D.L.θ T, ((D.L.b T k / k : ℝ) : ℂ) *
    ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)

def Gdiag (w : BHB.Weight) (T : ℝ) : ℂ :=
  Gam w T 1 * ((∑ n ∈ D.S T, D.v T n / n * diagCoef D.L T n : ℝ) : ℂ)

def Forw (w : BHB.Weight) (T : ℝ) : ℂ :=
  ((T : ℂ) * w.k 0) * ((∑ n ∈ D.S T, D.v T n / n * forwCoef D.L T n : ℝ) : ℂ)

def PhiSum (β : Betas) (T : ℝ) : ℝ := ∑ n ∈ D.S T, D.v T n / n * Phi D.L β T n

end NData

def thetaP (θ h : ℝ) : ℝ := max θ (h - 1 / 2)

def cutθ (θ h : ℝ) : ℝ := (1 + 2 * thetaP θ h) / 4

theorem thetaP_lt {θ h : ℝ} (hθ : θ < 1 / 2) (hh : h < 1) : thetaP θ h < 1 / 2 :=
  max_lt hθ (by linarith)

theorem le_thetaP (θ h : ℝ) : θ ≤ thetaP θ h := le_max_left _ _

theorem lt_cutθ {θ h : ℝ} (hθ : θ < 1 / 2) (hh : h < 1) : θ < cutθ θ h := by
  have h1 := le_thetaP θ h
  have h2 := thetaP_lt hθ hh
  unfold cutθ
  linarith

theorem cutθ_lt {θ h : ℝ} (hθ : θ < 1 / 2) (hh : h < 1) : cutθ θ h < 1 / 2 := by
  have h2 := thetaP_lt hθ hh
  unfold cutθ
  linarith

end Distinct67.WPD
end
end Src_Distinct67_WPD_Defs

section Src_Distinct67_WPD_Short_Split

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : NData)

def cc (T : ℝ) (k m n : ℕ) : ℝ := bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T n

def tri (T : ℝ) (F : ℕ → ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T), F k m n

def ccs (T : ℝ) (k m n : ℕ) : ℂ := ((cc D T k m n / Real.sqrt ((m : ℝ) * k * n) : ℝ) : ℂ)

def ZD (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))

def Zp (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))

def ZE (w : Weight) (T : ℝ) : ℂ :=
  zsum w.h T (fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))

def PoleV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  (cc D T k m n : ℂ) * (Hc w (I / (2 * T)) / (n : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k))

def GamV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Gam w T ((m : ℝ) * k / n)

def GoffV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  if m * k = n then 0 else ccs D T k m n * Gam w T ((m : ℝ) * k / n)

def PsV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * Pside w T ((m : ℝ) * k / n)

def ReflV (w : Weight) (T : ℝ) : ℂ := tri D T fun k m n =>
  ccs D T k m n * ∑' ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
    ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))))

def pois (T : ℝ) (F : ℕ → ℕ → ℂ) : ℂ :=
  ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
    ∑' ℓ : ℕ, (Λ ℓ : ℂ) * F k (ℓ * n)

def J0V (w : Weight) (T : ℝ) : ℂ := pois D T fun k N => Iterm1 w T k N 0

def JneV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k N j

def LsumV (w : Weight) (T : ℝ) : ℂ :=
  pois D T fun k N => ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k N j

theorem exists_MP : ∃ M : ℝ, 1 ≤ M ∧ ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ M ∧ |deriv D.L.P x| ≤ M :=
  D.L.exists_MP

theorem abs_b_le' {M : ℝ} (hM : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ M) {T : ℝ} (hT : 1 < T) {k : ℕ}
    (hk : k ∈ Krange D.L.θ T) : |bcoefP D.L.P D.L.θ T k| ≤ M :=
  abs_b_le D.L hM hT hk

theorem norm_B_le' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∀ t : ℝ, ‖BmolP D.L.P D.L.θ T (1/2 + t*I)‖ ≤ C * T ^ (D.L.θ/2) :=
  norm_B_le D.L

theorem sums_k' : ∃ C : ℝ, ∀ T ≥ (2:ℝ), ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| ≤ C * T ^ D.L.θ ∧
    ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k ≤ C * Real.log T :=
  sums_k D.L

theorem mem_S {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h := by
  have h := D.hS T hT hn
  exact ⟨one_le_of_mem_Krange h, le_of_mem_Krange (by linarith) h⟩

theorem norm_V_le {T : ℝ} (hT : 2 ≤ T) (t : ℝ) : ‖D.V T (1/2 + t*I)‖ ≤ 2 * D.M * T ^ (D.h/2) := by
  show ‖∑ n ∈ D.S T, (D.v T n : ℂ) * (n : ℂ) ^ (-(1 / 2 + (t : ℂ) * I))‖ ≤ _
  exact BoundsAux.norm_sum_le_of_subset (by linarith) D.hM.1 (D.hS T hT) (D.v T)
    (fun n _ => D.hM.2 T hT n) t

theorem sums_v (η : ℝ) (hη : 0 < η) : ∃ C T₀ : ℝ, 0 ≤ C ∧ 2 ≤ T₀ ∧ ∀ T ≥ T₀,
    ∑ n ∈ D.S T, |D.v T n| / n ≤ C ∧ ∑ n ∈ D.S T, |D.v T n| * (n:ℝ) ^ (-(1+η)) ≤ C ∧
    ∑ n ∈ D.S T, |D.v T n| ≤ C * T ^ D.h := by
  obtain ⟨C, T₀, hC⟩ := D.hsum
  have hM0 := D.hM.1
  refine ⟨max C D.M, max T₀ 2, le_max_of_le_right hM0, le_max_right _ _, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  have h1 : ∑ n ∈ D.S T, |D.v T n| / n ≤ max C D.M := (hC T hTT).trans (le_max_left _ _)
  refine ⟨h1, le_trans (Finset.sum_le_sum fun n hn => ?_) h1, ?_⟩
  · have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (mem_S D hT2 hn).1
    rw [div_eq_mul_inv]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  · have hc : ((D.S T).card : ℝ) ≤ T ^ D.h :=
      (Nat.cast_le.mpr (Finset.card_le_card (D.hS T hT2))).trans (BHB.Red.BD.card_Krange_le hT0.le)
    calc ∑ n ∈ D.S T, |D.v T n| ≤ ∑ n ∈ D.S T, D.M := Finset.sum_le_sum fun n _ => D.hM.2 T hT2 n
      _ = (D.S T).card * D.M := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T ^ D.h * D.M := mul_le_mul_of_nonneg_right hc hM0
      _ ≤ max C D.M * T ^ D.h := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hT0.le _)

theorem norm_BV_le (hRH : RiemannHypothesis) : ∃ C : ℝ, 0 ≤ C ∧ ∀ T : ℝ, 2 ≤ T →
    ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ C * T ^ ((D.L.θ + D.h) / 2) := by
  obtain ⟨CB, hCB⟩ := (norm_B_le' D)
  have hM0 := D.hM.1
  refine ⟨|CB| * (2 * D.M), mul_nonneg (abs_nonneg _) (by linarith), fun T hT ρ => ?_⟩
  have hT0 : 0 < T := by linarith
  have h1 := hCB T hT (ρ : ℂ).im
  have h2 := norm_V_le D hT (ρ : ℂ).im
  rw [← zero_eq hRH ρ] at h1 h2
  have h1' : ‖BmolP D.L.P D.L.θ T ρ‖ ≤ |CB| * T ^ (D.L.θ / 2) :=
    h1.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
  rw [norm_mul, Complex.norm_conj]
  have hV0 : 0 ≤ 2 * D.M * T ^ (D.h / 2) := mul_nonneg (by linarith) (Real.rpow_nonneg hT0.le _)
  calc ‖BmolP D.L.P D.L.θ T ρ‖ * ‖D.V T ρ‖ ≤ (|CB| * T ^ (D.L.θ / 2)) * (2 * D.M * T ^ (D.h / 2)) :=
        mul_le_mul h1' h2 (norm_nonneg _) (by positivity)
    _ = |CB| * (2 * D.M) * T ^ ((D.L.θ + D.h) / 2) := by
        rw [add_div, Real.rpow_add hT0]; ring

theorem summable_pieces (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Dtr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (ptr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) ∧
    Summable (fun ρ : Zeta23.zetaZeroConfig.carrier => (Zeta23.zeroMult ρ : ℂ) *
      (Etr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)) * (w.h ((ρ : ℂ).im / T) : ℂ)) := by
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  obtain ⟨M, -, hM⟩ := norm_BV_le D hRH
  refine ⟨?_, ?_, ?_⟩
  · refine summable_zsum_of_poly w hT
      (F := fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m) * (M * T ^ ((D.L.θ + D.h) / 2))) 0 fun ρ => ?_
    rw [pow_zero, mul_one]
    show ‖Dtr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul (S1Aux.norm_Dtr_le (Xtr T) (S1Aux.zero_re hRH ρ)) (hM T hT ρ) (norm_nonneg _)
      (Finset.sum_nonneg fun m _ => dco_nonneg _ m)
  · obtain ⟨C, hC⟩ := norm_ptr_le 0
    refine summable_zsum_of_poly w hT
      (F := fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := (C * Real.sqrt (Xtr T) * Real.log (Xtr T)) * (M * T ^ ((D.L.θ + D.h) / 2))) 0 fun ρ => ?_
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ, pow_zero, div_one] at h
    rw [pow_zero, mul_one]
    show ‖ptr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    exact mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
  · obtain ⟨C, hC⟩ := Etr_poly
    refine summable_zsum_of_poly w hT
      (F := fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      (M := C * (M * T ^ ((D.L.θ + D.h) / 2))) 2 fun ρ => ?_
    have h := hC T hT (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    show ‖Etr (Xtr T) ρ * BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ _
    rw [mul_assoc, norm_mul]
    calc ‖Etr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (C * (1 + |(ρ : ℂ).im|) ^ 2) * (M * T ^ ((D.L.θ + D.h) / 2)) :=
          mul_le_mul h (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h)
      _ = C * (M * T ^ ((D.L.θ + D.h) / 2)) * (1 + |(ρ : ℂ).im|) ^ 2 := by ring

theorem DBV_eq (T : ℝ) (s : ℂ) :
    Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)
      = ∑ i ∈ D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) := by
  have hV : (starRingEnd ℂ) (D.V T s)
      = ∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)) := by
    simp only [NData.V, D9.dirPoly, map_sum, map_mul, Complex.conj_ofReal]
  have h3 : Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)
      = (∑ n ∈ D.S T, (D.v T n : ℂ) * (starRingEnd ℂ) ((n : ℂ) ^ (-s)))
        * ((∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) * (k : ℂ) ^ (-s))
          * (∑ m ∈ Mrange (Xtr T), (dco (Xtr T) m : ℂ) * (m : ℂ) ^ (-s))) := by
    rw [hV]
    simp only [Dtr, BmolP]
    ring
  rw [h3, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_product]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  unfold cc
  rw [Nat.cast_mul, Complex.natCast_mul_natCast_cpow]
  push_cast
  ring

theorem ZV_split (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    D.ZV w T = -ZD D w T + Zp D w T + ZE D w T := by
  obtain ⟨h1, h2, h3⟩ := summable_pieces D hRH w hT
  unfold NData.ZV WPD.Zcross ZD Zp ZE zsum
  rw [← tsum_neg, ← (h1.neg).tsum_add h2, ← ((h1.neg).add h2).tsum_add h3]
  refine tsum_congr fun ρ => ?_
  dsimp only
  rw [deriv_zeta_eq (Xtr T) (ρ : ℂ)]
  ring

theorem norm_Zp_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖Zp D w T‖ ≤ C * T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T := by
  obtain ⟨C, hC⟩ := norm_ptr_le 4
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  obtain ⟨Z, hZ⟩ := zero_sum_low w
  refine ⟨|C| * (3 / 2) * M * |Z|, 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hX : 2 ≤ Xtr T := hT.trans (le_Xtr hT1)
  have hlogX : 0 ≤ Real.log (Xtr T) := Real.log_nonneg (by linarith)
  obtain ⟨K, hK⟩ : ∃ K : ℝ,
      K = |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) * (M * T ^ ((D.L.θ + D.h) / 2)) := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => K / (1 + |s.im|) ^ 4) (ρ : ℂ) := by
    intro ρ
    have h := hC (Xtr T) hX (ρ : ℂ).im
    rw [← zero_eq hRH ρ] at h
    have h' : ‖ptr (Xtr T) ρ‖
        ≤ |C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
      refine h.trans ?_
      gcongr
      exact le_abs_self C
    dsimp only
    rw [mul_assoc, norm_mul]
    calc ‖ptr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
        ≤ (|C| * Real.sqrt (Xtr T) * Real.log (Xtr T) / (1 + |(ρ : ℂ).im|) ^ 4)
            * (M * T ^ ((D.L.θ + D.h) / 2)) :=
          mul_le_mul h' (hM T hT ρ) (norm_nonneg _) ((norm_nonneg _).trans h')
      _ = K / (1 + |(ρ : ℂ).im|) ^ 4 := by rw [hK]; ring
  obtain ⟨hs, hle⟩ := hZ T hT
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)) :=
    (hs.mul_left K).congr fun ρ => by ring
  have h1 := (norm_zsum_le w
    (F := fun s => ptr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => K / (1 + |s.im|) ^ 4) hF hsumm).2
  have h2 : ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (K / (1 + |(ρ : ℂ).im|) ^ 4) * w.h ((ρ : ℂ).im / T)
        = K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4 := by
    rw [← tsum_mul_left]
    exact tsum_congr fun ρ => by ring
  unfold Zp
  refine h1.trans ?_
  rw [h2]
  calc K * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
        (Zeta23.zeroMult ρ : ℝ) * w.h ((ρ : ℂ).im / T) / (1 + |(ρ : ℂ).im|) ^ 4
      ≤ K * (|Z| / T ^ 2) :=
        mul_le_mul_of_nonneg_left (hle.trans (div_le_div_of_nonneg_right (le_abs_self Z) (by positivity)))
          hK0
    _ = |C| * (3 / 2) * M * |Z| * T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T := by
        rw [hK, sqrt_Xtr hT0, log_Xtr hT0, Real.rpow_sub hT0, Real.rpow_add hT0, Real.rpow_two]
        field_simp

theorem norm_ZE_le (hRH : RiemannHypothesis) (w : Weight) : ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖ZE D w T‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := Etr_small 3
  obtain ⟨C₂, hC₂⟩ := Etr_poly
  obtain ⟨D₀, hD₀⟩ := zero_sum_poly w 0
  obtain ⟨D₂, hD₂⟩ := zero_sum_poly w 2
  obtain ⟨D₃, hD₃⟩ := zero_sum_tail w 2 1
  obtain ⟨M, hM0, hM⟩ := norm_BV_le D hRH
  refine ⟨M * (|C₁| * |D₀|) + M * (|C₂| * |D₃|), 2, fun T hT => ?_⟩
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  have hlog0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hlogT : Real.log T ≤ T := by linarith [Real.log_le_sub_one_of_pos hT0]
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = T ^ ((D.L.θ + D.h) / 2) := ⟨_, rfl⟩
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have huT : u ≤ T := by
    rw [hu]
    calc T ^ ((D.L.θ + D.h) / 2) ≤ T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hT1.le (by linarith [D.L.hθ', D.hh₁])
      _ = T := Real.rpow_one T
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = M * u * (|C₁| / T ^ 3) := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = M * u * |C₂| := ⟨_, rfl⟩
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hF : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      ‖(fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s)) (ρ : ℂ)‖
        ≤ (fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) (ρ : ℂ) := by
    intro ρ
    have hB : ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖ ≤ M * u := by
      rw [hu]
      exact hM T hT ρ
    dsimp only
    rw [mul_assoc, norm_mul]
    by_cases hγ : T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im|
    · have h := hC₂ T hT (ρ : ℂ).im
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₂| * (1 + |(ρ : ℂ).im|) ^ 2 :=
        h.trans (mul_le_mul_of_nonneg_right (le_abs_self C₂) (by positivity))
      rw [if_pos hγ, mul_one]
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₂| * (1 + |(ρ : ℂ).im|) ^ 2) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = b * (1 + |(ρ : ℂ).im|) ^ 2 := by rw [hb]; ring
        _ ≤ a + b * (1 + |(ρ : ℂ).im|) ^ 2 := le_add_of_nonneg_left ha0
    · have h := hC₁ T hT (ρ : ℂ).im (not_lt.mp hγ)
      rw [← zero_eq hRH ρ] at h
      have h' : ‖Etr (Xtr T) ρ‖ ≤ |C₁| / T ^ 3 :=
        h.trans (div_le_div_of_nonneg_right (le_abs_self C₁) (by positivity))
      rw [if_neg hγ, mul_zero, mul_zero, add_zero]
      calc ‖Etr (Xtr T) ρ‖ * ‖BmolP D.L.P D.L.θ T ρ * (starRingEnd ℂ) (D.V T ρ)‖
          ≤ (|C₁| / T ^ 3) * (M * u) :=
            mul_le_mul h' hB (norm_nonneg _) ((norm_nonneg _).trans h')
        _ = a := by rw [ha]; ring
  have hs0 := (hD₀ T hT).1
  have hs2 := (hD₂ T hT).1
  have hs3 : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    refine Summable.of_nonneg_of_le (fun ρ => ?_) (fun ρ => ?_) hs2
    · have := w.h_nonneg ((ρ : ℂ).im / T)
      split_ifs <;> positivity
    · have h1 : 0 ≤ (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T) :=
        mul_nonneg (by positivity) (w.h_nonneg _)
      split_ifs
      · rw [mul_one]
      · rw [mul_zero]; exact h1
  have heq : ∀ ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)
        = a * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T))
          + b * ((Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)) := by
    intro ρ
    rw [pow_zero]
    ring
  have hsA := hs0.mul_left a
  have hsB := hs3.mul_left b
  have hsumm : Summable (fun ρ : Zeta23.zetaZeroConfig.carrier =>
      (Zeta23.zeroMult ρ : ℝ) * (a + b * ((1 + |(ρ : ℂ).im|) ^ 2
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0))) * w.h ((ρ : ℂ).im / T)) :=
    (hsA.add hsB).congr fun ρ => (heq ρ).symm
  have h1 := (norm_zsum_le w
    (F := fun s => Etr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
    (g := fun s : ℂ => a + b * ((1 + |s.im|) ^ 2
      * (if T ^ (5 / 4 : ℝ) < |s.im| then 1 else 0))) hF hsumm).2
  rw [tsum_congr heq, hsA.tsum_add hsB, tsum_mul_left, tsum_mul_left] at h1
  have h0 := (hD₀ T hT).2
  have h3 := hD₃ T hT
  have hT3 : 0 < T ^ 3 := by positivity
  have hA : a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ M * (|C₁| * |D₀|) := by
    have e : D₀ * T ^ (0 + 1) * Real.log T ≤ |D₀| * T * Real.log T := by
      rw [zero_add, pow_one]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self D₀) hT0.le) hlog0
    have huL : u * Real.log T ≤ T * T := mul_le_mul huT hlogT hlog0 hT0.le
    calc a * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 0 * w.h ((ρ : ℂ).im / T)
        ≤ a * (|D₀| * T * Real.log T) := mul_le_mul_of_nonneg_left (h0.trans e) ha0
      _ = M * (|C₁| * |D₀|) * ((u * Real.log T) / (T * T)) := by
          rw [ha]
          field_simp
      _ ≤ M * (|C₁| * |D₀|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one (by positivity)]
          exact huL
      _ = M * (|C₁| * |D₀|) := mul_one _
  have hBd : b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
      (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
        * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ M * (|C₂| * |D₃|) := by
    have e : D₃ / T ^ 1 ≤ |D₃| / T := by
      rw [pow_one]
      exact div_le_div_of_nonneg_right (le_abs_self D₃) hT0.le
    calc b * ∑' ρ : Zeta23.zetaZeroConfig.carrier,
          (Zeta23.zeroMult ρ : ℝ) * (1 + |(ρ : ℂ).im|) ^ 2 * w.h ((ρ : ℂ).im / T)
            * (if T ^ (5 / 4 : ℝ) < |(ρ : ℂ).im| then 1 else 0)
        ≤ b * (|D₃| / T) := mul_le_mul_of_nonneg_left (h3.trans e) hb0
      _ = M * (|C₂| * |D₃|) * (u / T) := by rw [hb]; ring
      _ ≤ M * (|C₂| * |D₃|) * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          rw [div_le_one hT0]
          exact huT
      _ = M * (|C₂| * |D₃|) := mul_one _
  unfold ZE
  exact h1.trans (add_le_add hA hBd)

theorem ZD_eq_tri (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = tri D T fun k m n => ccs D T k m n * Kx w.h T ((m:ℝ) * k / n) := by
  have hT0 : 0 < T := by linarith
  have hN : ∀ i ∈ D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)), 1 ≤ i.2.2 * i.2.1 ∧ 1 ≤ i.1 := by
    intro i hi
    obtain ⟨hp, hkm⟩ := Finset.mem_product.mp hi
    obtain ⟨hk, hm⟩ := Finset.mem_product.mp hkm
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero ?_ ?_), (mem_S D hT hp).1⟩
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hm).1
    · exact Nat.one_le_iff_ne_zero.mp (Finset.mem_Icc.mp hk).1
  have hfun : (fun s => Dtr (Xtr T) s * BmolP D.L.P D.L.θ T s * (starRingEnd ℂ) (D.V T s))
      = fun s => ∑ i ∈ D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)),
          (cc D T i.2.1 i.2.2 i.1 : ℂ) *
            (((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s))) :=
    funext (DBV_eq D T)
  unfold ZD
  rw [hfun, S1Aux.zsum_finset_sum w.h T (D.S T ×ˢ (Krange D.L.θ T ×ˢ Mrange (Xtr T)))
    (fun i => (cc D T i.2.1 i.2.2 i.1 : ℂ))
    (fun i s => ((i.2.2 * i.2.1 : ℕ) : ℂ) ^ (-s) * (starRingEnd ℂ) ((i.1 : ℂ) ^ (-s)))
    (fun i hi => (zsum_cpow_mul_conj hRH w hT0 (hN i hi).1 (hN i hi).2).1)]
  unfold tri
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_product]
  refine Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun m hm => ?_
  have hN' := hN (p, (k, m)) (Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hk, hm⟩⟩)
  have hmk : 1 ≤ m * k := hN'.1
  have hp1 : 1 ≤ p := hN'.2
  dsimp only
  rw [(zsum_cpow_mul_conj hRH w hT0 hmk hp1).2]
  unfold ccs
  push_cast
  ring

theorem ZD_eq (hRH : RiemannHypothesis) (w : Weight) {T : ℝ} (hT : 2 ≤ T) :
    ZD D w T = PoleV D w T + GamV D w T - PsV D w T := by
  have hT0 : 0 < T := by linarith
  rw [ZD_eq_tri D hRH w hT]
  unfold PoleV GamV PsV tri
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT hp).1
  have hp0 : (0 : ℝ) < p := by linarith
  have hx : 0 < (m : ℝ) * k / p := by positivity
  dsimp only
  rw [Kx_eq hRH w hT0 hx]
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = Real.sqrt ((m : ℝ) * k / p) := ⟨_, rfl⟩
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hx
  have hss : s * s * p = (m : ℝ) * k := by
    rw [hs, Real.mul_self_sqrt hx.le]
    field_simp
  have ha : Real.sqrt ((m : ℝ) * k * p) = s * p := by
    rw [show (m : ℝ) * k * p = (s * p) * (s * p) by rw [← hss]; ring]
    exact Real.sqrt_mul_self (by positivity)
  rw [← hs]
  unfold ccs
  rw [ha]
  have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs0.ne'
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by exact_mod_cast hp0.ne')
  have hssC : (m : ℂ) * k = (s : ℂ) * s * p := by exact_mod_cast hss.symm
  have e1 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (I / (2 * T)) * (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (I / (2 * T)) / (p : ℂ)) := by
    push_cast
    field_simp
  have e2 : ((cc D T k m p / (s * p) : ℝ) : ℂ) * (Hc w (-I / (2 * T)) / (s : ℂ))
      = (cc D T k m p : ℂ) * (Hc w (-I / (2 * T)) / ((m : ℂ) * k)) := by
    rw [hssC]
    push_cast
    field_simp
  linear_combination e1 + e2

end ShortRed

end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Split

section Src_Distinct67_WPD_Short_Gamma

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : NData)

theorem kappa_lt_gap (hD : D.h < 1 / 2) (κ : ℝ) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ T ≥ T₀, κ * (T ^ D.h + 1) < T := by
  refine ⟨4 * κ ^ 2 + 4, by nlinarith [sq_nonneg κ], fun T hT => ?_⟩
  have hT1 : 1 ≤ T := by nlinarith [sq_nonneg κ]
  have hT0 : 0 ≤ T := by linarith
  set s := Real.sqrt T with hs
  have hs2 : s ^ 2 = T := Real.sq_sqrt hT0
  have hs1 : 1 ≤ s := by rw [hs]; exact Real.one_le_sqrt.mpr hT1
  have hκs : 2 * |κ| < s := by
    rw [hs]
    refine (Real.lt_sqrt (by positivity)).mpr ?_
    rw [mul_pow, sq_abs]; linarith
  have hrp : T ^ D.h ≤ s := by
    rw [hs, Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hD.le
  have hrp0 : 0 ≤ T ^ D.h := Real.rpow_nonneg hT0 _
  calc κ * (T ^ D.h + 1) ≤ |κ| * (T ^ D.h + 1) :=
        mul_le_mul_of_nonneg_right (le_abs_self κ) (by positivity)
    _ ≤ |κ| * (2 * s) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg κ)
    _ = (2 * |κ|) * s := by ring
    _ < s * s := mul_lt_mul_of_pos_right hκs (by linarith)
    _ = T := by rw [← hs2]; ring

theorem fwd_hasSum (w : Weight) {T : ℝ} (hT : 0 < T) {k m n : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hn : 1 ≤ n) (hgap : w.kappa * ((n:ℝ) + 1) < T) :
    HasSum (fun ℓ : ℕ => ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ))
      (if m * k ∣ n then ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ)
        * ((T : ℂ) * w.k 0) else 0) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hnR : (0:ℝ) < n := by exact_mod_cast hn
  have hx : 0 < (m:ℝ) * k / n := by positivity
  have hmk : 0 < m * k := Nat.mul_pos hm hk
  have hpt : ∀ ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (Real.log ℓ)
      = if ℓ * (m * k) = n then ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0 := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · have hℓR : (0:ℝ) < ℓ := by exact_mod_cast hℓ
      have hN : 0 < ℓ * (m * k) := Nat.mul_pos hℓ hmk
      have hNR : (0:ℝ) < ((ℓ * (m * k) : ℕ) : ℝ) := by exact_mod_cast hN
      have hlog : Real.log ℓ + Real.log ((m:ℝ) * k / n)
          = Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n := by
        rw [← Real.log_mul hℓR.ne' hx.ne', ← Real.log_div hNR.ne' hnR.ne']
        congr 1
        push_cast
        ring
      unfold Fpk
      rw [hlog]
      split_ifs with h
      · rw [h, sub_self, mul_zero]
      · have hκ : w.kappa < |T * (Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n)| := by
          have hg := FejerPrimeMoments.integer_gap hn hN (fun e => h e.symm)
          rw [abs_mul, abs_of_pos hT, abs_sub_comm]
          calc w.kappa < T * (1 / ((n:ℝ) + 1)) := by
                rw [mul_one_div, lt_div_iff₀ (by positivity)]; exact hgap
            _ ≤ T * |Real.log n - Real.log ((ℓ * (m * k) : ℕ) : ℝ)| :=
                mul_le_mul_of_nonneg_left hg hT.le
        have hz : w.k (T * (Real.log ((ℓ * (m * k) : ℕ) : ℝ) - Real.log n)) = 0 :=
          TMA.Kernel.k_eq_zero_of_lt w.toHeightWeight hκ
        rw [hz, mul_zero, mul_zero]
  have hs := hasSum_single (f := fun ℓ : ℕ => if ℓ * (m * k) = n then
      ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0) (n / (m * k)) (fun ℓ hℓ => by
    rw [if_neg]
    intro h
    apply hℓ
    rw [← h, Nat.mul_div_cancel _ hmk])
  convert hs using 1
  · exact funext hpt
  · by_cases hd : m * k ∣ n
    · rw [if_pos hd, if_pos (Nat.div_mul_cancel hd)]
    · rw [if_neg hd, if_neg (fun h => hd (Dvd.intro_left _ h))]

theorem Forw_eq_tri (w : Weight) (T : ℝ) : D.Forw w T = tri D T fun k m n =>
    (((if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
      * (D.v T n / n) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) := by
  unfold NData.Forw tri forwCoef
  rw [mul_comm]
  simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
    Finset.sum_congr rfl fun m _ => ?_
  rw [mul_comm (D.v T n / (n : ℝ))]

theorem PsV_eq (w : Weight) (hD : D.h < 1 / 2) : ∃ T₀ : ℝ, ∀ T ≥ T₀,
    PsV D w T = ReflV D w T + D.Forw w T := by
  obtain ⟨T₀, hT₀1, hT₀⟩ := kappa_lt_gap D hD w.kappa
  refine ⟨max T₀ 2, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_right _ _).trans hT
  have hTT : T₀ ≤ T := (le_max_left _ _).trans hT
  have hT0 : 0 < T := by linarith
  rw [Forw_eq_tri D w T]
  unfold PsV ReflV tri
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m hm => ?_
  obtain ⟨hn1, hnT⟩ := mem_S D hT2 hn
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
  have hkR : (0:ℝ) < k := by exact_mod_cast hk1
  have hmR : (0:ℝ) < m := by exact_mod_cast hm1
  have hn1R : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnR : (0:ℝ) < n := by linarith
  have hx : 0 < (m:ℝ) * k / n := by positivity
  have hgap : w.kappa * ((n:ℝ) + 1) < T := by
    have h1 := hT₀ T hTT
    have h2 := w.kappa_pos
    nlinarith
  have hfw := fwd_hasSum w hT0 hk1 hm1 hn1 hgap
  have hR : ∀ ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) * Fpk w T ((m:ℝ) * k / n) (-Real.log ℓ)
      = ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
        ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ)))) := by
    intro ℓ
    rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
    · simp
    · have hℓR : (0:ℝ) < ℓ := by exact_mod_cast hℓ
      unfold Fpk
      rw [← div_div, Real.log_div hx.ne' hℓR.ne', neg_add_eq_sub]
  have hRs : Summable (fun ℓ : ℕ => ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
      ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))))) := by
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro ℓ hℓ
    rw [Finset.mem_range, not_lt] at hℓ
    have hℓ' : (m : ℝ) * k * Real.exp (w.kappa / T) < ℓ :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hℓ)
    have hnℓ : (ℓ : ℝ) ≤ (n : ℝ) * ℓ := le_mul_of_one_le_left (Nat.cast_nonneg _) hn1R
    have hnℓ' : (m : ℝ) * k * Real.exp (w.kappa / T) < (n : ℝ) * ℓ := hℓ'.trans_le hnℓ
    have hn0 : (0 : ℝ) < (n : ℝ) * ℓ := lt_trans (by positivity) hnℓ'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnℓ'
    simp only [hz, mul_zero]
  have hsplit : Pside w T ((m:ℝ) * k / n)
      = (if m * k ∣ n then ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ)
          * ((T : ℂ) * w.k 0) else 0)
        + ∑' ℓ : ℕ, ((Λ ℓ / Real.sqrt ℓ : ℝ) : ℂ) *
          ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n : ℝ) * ℓ)))) := by
    unfold Pside
    simp_rw [mul_add, hR]
    rw [hfw.summable.tsum_add hRs, hfw.tsum_eq]
  have hfwd : ccs D T k m n * (if m * k ∣ n then
        ((Λ (n / (m * k)) / Real.sqrt ((n / (m * k) : ℕ) : ℝ) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) else 0)
      = (((if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)
          * (D.v T n / n) : ℝ) : ℂ) * ((T : ℂ) * w.k 0) := by
    by_cases hd : m * k ∣ n
    · rw [if_pos hd, if_pos hd]
      set ℓ₀ := n / (m * k) with hℓ₀
      have hℓ : ℓ₀ * (m * k) = n := Nat.div_mul_cancel hd
      have hℓR' : (ℓ₀ : ℝ) * ((m : ℝ) * k) = n := by exact_mod_cast hℓ
      have hsq : Real.sqrt ((m:ℝ) * k * n) * Real.sqrt (ℓ₀ : ℝ) = n := by
        rw [← Real.sqrt_mul (by positivity)]
        have e : (m:ℝ) * k * n * ℓ₀ = (n:ℝ) * n := by
          calc (m:ℝ) * k * n * ℓ₀ = ((ℓ₀ : ℝ) * ((m : ℝ) * k)) * n := by ring
            _ = (n:ℝ) * n := by rw [hℓR']
        rw [e]
        exact Real.sqrt_mul_self hnR.le
      have hreal : cc D T k m n / Real.sqrt ((m:ℝ) * k * n) * (Λ ℓ₀ / Real.sqrt (ℓ₀ : ℝ))
          = bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ ℓ₀ * (D.v T n / n) := by
        rw [div_mul_div_comm, hsq]
        unfold cc
        ring
      unfold ccs
      rw [← mul_assoc, ← Complex.ofReal_mul, hreal]
    · rw [if_neg hd, if_neg hd, mul_zero, zero_mul, Complex.ofReal_zero, zero_mul]
  dsimp only
  rw [hsplit, mul_add, hfwd, add_comm]

theorem GamV_eq (w : Weight) {T : ℝ} (hT : 2 ≤ T) : GamV D w T = D.Gdiag w T + GoffV D w T := by
  have hdiag : D.Gdiag w T = tri D T fun k m n => if m * k = n then
      (((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m) * (D.v T n / n) : ℝ) : ℂ) * Gam w T 1 else 0 := by
    unfold NData.Gdiag tri diagCoef
    rw [mul_comm]
    simp only [Finset.mul_sum, Finset.sum_mul, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => ?_
    split_ifs
    · rw [mul_comm (D.v T n / (n : ℝ))]
    · rw [mul_zero, Complex.ofReal_zero, zero_mul]
  rw [hdiag]
  unfold GamV GoffV tri
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  dsimp only
  split_ifs with h
  · rw [add_zero]
    have hnR : (0:ℝ) < n := by exact_mod_cast (mem_S D hT hn).1
    have hmk : (m:ℝ) * k = n := by exact_mod_cast h
    have hx : (m:ℝ) * k / n = 1 := by rw [hmk, div_self hnR.ne']
    have hsq : Real.sqrt ((m:ℝ) * k * n) = n := by
      rw [hmk]; exact Real.sqrt_mul_self hnR.le
    rw [hx]
    unfold ccs cc
    rw [hsq]
    congr 2
    ring
  · rw [zero_add]

theorem far_sum (hD : D.h < 1 / 2) {T : ℝ} (hT : 2 ≤ T) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
      1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) ≤ 16 * T ^ (1/4 : ℝ) * T := by
  have hT1 : 1 ≤ T := by linarith
  have hT0 : 0 ≤ T := by linarith
  set q := T ^ (1/4 : ℝ) with hq
  have hq0 : 0 ≤ q := Real.rpow_nonneg hT0 _
  have hq4 : q ^ 4 = T := by
    rw [hq, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  have hq6 : q ^ 6 = Xtr T := by
    rw [hq, Xtr, ← Real.rpow_natCast, ← Real.rpow_mul hT0]; norm_num
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  have hSp : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ 2 * q := by
    have h1 : ∑ p ∈ D.S T, 1 / Real.sqrt p ≤ ∑ n ∈ Finset.Icc 1 ⌊ymol D.h T⌋₊, 1 / Real.sqrt n :=
      Finset.sum_le_sum_of_subset_of_nonneg (D.hS T hT) (fun _ _ _ => by positivity)
    refine h1.trans ((GammaAux.sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_)
    have := GammaAux.sqrt_rpow_le hT1 hD.le
    unfold ymol; linarith
  have hSk : ∑ k ∈ Krange D.L.θ T, 1 / Real.sqrt k ≤ 2 * q := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by unfold ymol; positivity)).trans ?_
    have := GammaAux.sqrt_rpow_le hT1 D.L.hθ'.le
    unfold ymol; linarith
  have hSm : ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m ≤ 4 * q ^ 3 := by
    refine (GammaAux.sum_inv_sqrt_floor_le (by rw [← hq6]; positivity)).trans ?_
    have h2 : Real.sqrt (2 * Xtr T) ≤ 2 * q ^ 3 := by
      rw [Real.sqrt_le_left (by positivity), ← hq6]
      nlinarith [pow_nonneg hq0 6]
    linarith
  calc (∑ p ∈ D.S T, 1 / Real.sqrt p) * ((∑ k ∈ Krange D.L.θ T, 1 / Real.sqrt k)
          * ∑ m ∈ Mrange (Xtr T), 1 / Real.sqrt m)
      ≤ (2 * q) * ((2 * q) * (4 * q ^ 3)) := by
        gcongr
    _ = 16 * q * q ^ 4 := by ring
    _ = 16 * q * T := by rw [hq4]

theorem near_sum {T M : ℝ} (hT : 0 < T) (hM : 0 ≤ M) :
    ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)) := by
  rw [Finset.sum_comm]
  have hk : ∀ k ∈ Krange D.L.θ T, ∑ p ∈ D.S T, ∑ m ∈ Mrange (Xtr T),
      (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      ≤ ∑ m ∈ Finset.Ioc 0 ⌊M / k⌋₊, ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := by
    intro k _
    rw [Finset.sum_comm]
    have hnn : ∀ m : ℕ, 0 ≤ ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := fun m =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
    calc ∑ m ∈ Mrange (Xtr T), ∑ p ∈ D.S T,
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
        = ∑ m ∈ Mrange (Xtr T), (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 else 0) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          split_ifs
          · rw [Finset.mul_sum]
          · simp
      _ = ∑ m ∈ (Mrange (Xtr T)).filter (fun m => m ∈ Finset.Ioc 0 ⌊M / k⌋₊),
            ((m*k:ℕ):ℝ)/T * ∑ p ∈ D.S T, (1:ℝ)/((p:ℝ)-(m*k:ℕ))^2 := (Finset.sum_filter _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun m hm => (Finset.mem_filter.mp hm).2)
            (fun m _ _ => hnn m)
  exact (Finset.sum_le_sum hk).trans (ReflectedPackets.gamma_spacing_sum (D.S T) ⌊ymol D.L.θ T⌋₊ hM hT)

theorem term_le (w : Weight) {T W CG M : ℝ} (hT : 0 < T) (hW : 0 ≤ W) (hCG : 0 ≤ CG)
    {k m p : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hp : 0 < p) (hpM : 2 * (p:ℝ) ≤ M) (hne : m * k ≠ p)
    (hcc : |cc D T k m p| ≤ W)
    (hG : ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ CG * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG / T) :
    ‖ccs D T k m p * Gam w T ((m:ℝ) * k / p)‖ ≤
      W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
  have hkR : (0:ℝ) < k := by exact_mod_cast hk
  have hmR : (0:ℝ) < m := by exact_mod_cast hm
  have hpR : (0:ℝ) < p := by exact_mod_cast hp
  have hdR : (0:ℝ) < (m:ℝ) * k := mul_pos hmR hkR
  have hdne : (p:ℝ) ≠ (m:ℝ) * k := by
    intro h; apply hne; exact_mod_cast h.symm
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hspos : 0 < Real.sqrt ((m:ℝ) * k * p) := Real.sqrt_pos.mpr (by positivity)
  have hB : 1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)) = 1 / Real.sqrt ((m:ℝ) * k * p) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity)]
    have : 0 < Real.sqrt (m:ℝ) := Real.sqrt_pos.mpr hmR
    have : 0 < Real.sqrt (k:ℝ) := Real.sqrt_pos.mpr hkR
    have : 0 < Real.sqrt (p:ℝ) := Real.sqrt_pos.mpr hpR
    field_simp
  have hccs : ‖ccs D T k m p‖ = |cc D T k m p| / Real.sqrt ((m:ℝ) * k * p) := by
    unfold ccs; rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hspos]
  rw [hB, norm_mul, hccs]
  set s := Real.sqrt ((m:ℝ) * k * p) with hs
  set ℓ := Real.log ((m:ℝ) * k / p) with hℓ
  have hden : 0 < 1 + T ^ 2 * ℓ ^ 2 := by positivity
  have h1 : |cc D T k m p| / s * ‖Gam w T ((m:ℝ) * k / p)‖
      ≤ W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T) := by
    have : |cc D T k m p| / s ≤ W / s := div_le_div_of_nonneg_right hcc hspos.le
    exact mul_le_mul this hG (norm_nonneg _) (div_nonneg hW hspos.le)
  refine h1.trans ?_
  have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
    split_ifs <;> positivity
  have hWC : 0 ≤ W * CG := mul_nonneg hW hCG
  have hc1 : 1 ≤ 1 / Real.log 2 ^ 2 + 1 := by
    have : 0 ≤ 1 / Real.log 2 ^ 2 := by positivity
    linarith
  by_cases hnear : (p:ℝ) ≤ 2 * ((m:ℝ) * k) ∧ (m:ℝ) * k ≤ 2 * p
  · have hgn := ReflectedPackets.gamma_near hdR hpR hT hnear.1 hnear.2 hdne
    rw [← Real.log_div hdR.ne' hpR.ne', ← hℓ, ← hs] at hgn
    have hmem : m ∈ Finset.Ioc 0 ⌊M / k⌋₊ := by
      refine Finset.mem_Ioc.mpr ⟨hm, Nat.le_floor ?_⟩
      rw [le_div_iff₀ hkR]; linarith [hnear.2]
    rw [if_pos hmem]
    have e1 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        = W * CG * (T / (s * (1 + (T * ℓ) ^ 2))) + W * CG / T * (1 / s) := by
      field_simp
    have e2 : W * CG * 8 * (((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2))
        = W * CG * (8 * ((m:ℝ) * k) / (T * ((p:ℝ) - (m:ℝ) * k) ^ 2)) := by
      push_cast; field_simp
    rw [e1, e2]
    have h3 : W * CG / T * (1 / s) ≤ W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      have : 0 ≤ W * CG / T * (1 / s) := by positivity
      calc W * CG / T * (1 / s) = 1 * (W * CG / T * (1 / s)) := by ring
        _ ≤ (1 / Real.log 2 ^ 2 + 1) * (W * CG / T * (1 / s)) := mul_le_mul_of_nonneg_right hc1 this
        _ = _ := by ring
    exact add_le_add (mul_le_mul_of_nonneg_left hgn hWC) h3
  · have hfar : Real.log 2 ≤ |ℓ| := by
      rcases not_and_or.mp hnear with h | h
      · push Not at h
        have hx : (m:ℝ) * k / p ≤ 1 / 2 := by
          rw [div_le_iff₀ hpR]; linarith
        have hl : ℓ ≤ Real.log (1 / 2) := Real.log_le_log (by positivity) hx
        rw [one_div, Real.log_inv] at hl
        exact le_trans (by linarith) (neg_le_abs ℓ)
      · push Not at h
        have hx : 2 ≤ (m:ℝ) * k / p := by
          rw [le_div_iff₀ hpR]; linarith
        have hl : Real.log 2 ≤ ℓ := Real.log_le_log (by norm_num) hx
        exact le_trans hl (le_abs_self ℓ)
    have hsq : Real.log 2 ^ 2 ≤ ℓ ^ 2 := by
      rw [← sq_abs ℓ]; exact pow_le_pow_left₀ hlog2.le hfar 2
    have hT2 : T ^ 2 * Real.log 2 ^ 2 ≤ 1 + T ^ 2 * ℓ ^ 2 := by nlinarith [sq_nonneg T]
    have h4 : CG * T / (1 + T ^ 2 * ℓ ^ 2) ≤ CG * (1 / Real.log 2 ^ 2) / T := by
      rw [div_le_iff₀ hden]
      have : CG * (1 / Real.log 2 ^ 2) / T * (1 + T ^ 2 * ℓ ^ 2)
          ≥ CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) :=
        mul_le_mul_of_nonneg_left hT2 (by positivity)
      have e : CG * (1 / Real.log 2 ^ 2) / T * (T ^ 2 * Real.log 2 ^ 2) = CG * T := by
        field_simp
      linarith
    have h5 : W / s * (CG * T / (1 + T ^ 2 * ℓ ^ 2) + CG / T)
        ≤ W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_nonneg hW hspos.le)
    have e3 : W / s * (CG * (1 / Real.log 2 ^ 2) / T + CG / T)
        = W * CG * (1 / Real.log 2 ^ 2 + 1) / T * (1 / s) := by
      field_simp
    have h6 : 0 ≤ W * CG * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := mul_nonneg (by positivity) hind0
    linarith

theorem norm_GoffV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖GoffV D w T‖ ≤ C * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
  obtain ⟨CG, TG, hG⟩ := norm_Gam_near w
  obtain ⟨MP, hMP1, hMP⟩ := D.L.exists_MP
  obtain ⟨Mf, hMf1, hMf⟩ : ∃ Mf : ℝ, 1 ≤ Mf ∧ ∀ T : ℝ, 2 ≤ T → ∀ n, |D.v T n| ≤ Mf :=
    ⟨max D.M 1, le_max_right _ _, fun T hT n => (D.hM.2 T hT n).trans (le_max_left _ _)⟩
  obtain ⟨T₂, hT₂1, hT₂⟩ := kappa_lt_gap D hD w.kappa
  set CG' := max CG 0 with hCG'
  have hCG'0 : 0 ≤ CG' := le_max_right _ _
  set c₀ : ℝ := 1 / Real.log 2 ^ 2 + 1 with hc₀
  have hc₀0 : 0 ≤ c₀ := by positivity
  refine ⟨MP * Mf * CG' * 3 * (1152 + 16 * c₀), max TG (max T₂ 3), fun T hT => ?_⟩
  have hTG : T ≥ TG := le_trans (le_max_left _ _) hT
  have hTb : max T₂ 3 ≤ T := le_trans (le_max_right _ _) hT
  have hT2' : T ≥ T₂ := le_trans (le_max_left _ _) hTb
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hTb
  have hT2 : 2 ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : 1 < T := by linarith
  set L := Real.log T with hL
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_log_iff_exp_le hT0]; linarith [Real.exp_one_lt_d9]
  set q := T ^ (1/4 : ℝ) with hq
  have hq1 : 1 ≤ q := Real.one_le_rpow hT1.le (by norm_num)
  have hX0 : 0 < Xtr T := by unfold Xtr; positivity
  set W := MP * (3 * L) * Mf with hW
  have hW0 : 0 ≤ W := by positivity
  set M := 2 * T ^ D.h with hM
  have hM0 : 0 ≤ M := by positivity

  have hpt : ∀ p ∈ D.S T, ∀ k ∈ Krange D.L.θ T, ∀ m ∈ Mrange (Xtr T),
      ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ ≤
      W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
      + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m))) := by
    intro p hp k hk m hm
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hind0 : 0 ≤ (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
        ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0) := by
      split_ifs <;> positivity
    by_cases hmk : m * k = p
    · rw [if_pos hmk, norm_zero]; positivity
    · rw [if_neg hmk]
      have hcc : |cc D T k m p| ≤ W := by
        unfold cc
        rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ _)]
        have hb := (abs_b_le' D) (fun x hx => (hMP x hx).1) hT1 hk
        have hv := hMf T hT2 p
        have hd : dco (Xtr T) m ≤ 3 * L :=
          (dco_le_log_two_mul hX0.le hm).trans (S1Aux.log_two_Xtr_le (by linarith))
        exact mul_le_mul (mul_le_mul hb hd (dco_nonneg _ _) (by linarith)) hv (abs_nonneg _)
          (by positivity)
      have hκ : w.kappa < T * |Real.log ((m:ℝ) * k / p)| := by
        have hN : 0 < m * k := by positivity
        have h1 : w.kappa * ((p:ℝ) + 1) < T := by
          have := hT₂ T hT2'
          have := w.kappa_pos
          nlinarith
        have := GammaAux.kappa_lt_mul_log hT0 (by omega) hN (Ne.symm hmk) h1
        rwa [Nat.cast_mul] at this
      have hxpos : 0 < (m:ℝ) * k / p := by
        have : (0:ℝ) < m := by exact_mod_cast hm1
        have : (0:ℝ) < k := by exact_mod_cast hk1
        have : (0:ℝ) < p := by exact_mod_cast hp1
        positivity
      have hGb := hG T hTG _ hxpos hκ
      have hGb' : ‖Gam w T ((m:ℝ) * k / p)‖
          ≤ CG' * T / (1 + T ^ 2 * Real.log ((m:ℝ) * k / p) ^ 2) + CG' / T := by
        refine hGb.trans (add_le_add ?_ ?_)
        · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hT0.le)
            (by positivity)
        · exact div_le_div_of_nonneg_right (le_max_left _ _) hT0.le
      have hpM : 2 * (p:ℝ) ≤ M := by rw [hM]; linarith
      exact term_le D w hT0 hW0 hCG'0 hk1 hm1 (by omega) hpM hmk hcc hGb'

  have hnear := near_sum D hT0 hM0
  have hfar := far_sum D hD hT2
  have hM2 : M ^ 2 / T ≤ 4 := by
    have h1 : (T ^ D.h) ^ 2 ≤ T := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hT0.le]
      calc T ^ (D.h * ((2:ℕ):ℝ)) ≤ T ^ (1:ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hT1.le (by push_cast; linarith)
        _ = T := Real.rpow_one T
    rw [div_le_iff₀ hT0, hM]; nlinarith
  have hlogK : 1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ) ≤ 2 * L := by
    rcases Nat.eq_zero_or_pos ⌊ymol D.L.θ T⌋₊ with h | h
    · rw [h]; simp; linarith
    · have hK : ((⌊ymol D.L.θ T⌋₊ : ℕ) : ℝ) ≤ T := by
        refine (Nat.floor_le (by unfold ymol; positivity)).trans ?_
        unfold ymol
        calc T ^ D.L.θ ≤ T ^ (1:ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hT1.le (D.L.hθ'.le.trans (by norm_num))
          _ = T := Real.rpow_one T
      have := Real.log_le_log (by exact_mod_cast h) hK
      linarith
  have hlogK0 : 0 ≤ 1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ) := by
    have := Real.log_natCast_nonneg ⌊ymol D.L.θ T⌋₊; linarith
  unfold GoffV tri
  calc ‖∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖
      ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          ‖(if m * k = p then (0:ℂ) else ccs D T k m p * Gam w T ((m:ℝ) * k / p))‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        exact norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (W * CG' * 8 * (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then
            ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0)
          + W * CG' * c₀ / T * (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) :=
        Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun k hk =>
          Finset.sum_le_sum fun m hm => hpt p hp k hk m hm
    _ = W * CG' * 8 * (∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (if m ∈ Finset.Ioc 0 ⌊M / k⌋₊ then ((m*k:ℕ):ℝ)/T * (1/((p:ℝ)-(m*k:ℕ))^2) else 0))
        + W * CG' * c₀ / T * (∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
          (1 / Real.sqrt p * (1 / Real.sqrt k * (1 / Real.sqrt m)))) := by
        simp only [Finset.sum_add_distrib, Finset.mul_sum]
    _ ≤ W * CG' * 8 * (18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)))
        + W * CG' * c₀ / T * (16 * q * T) := by
        gcongr
    _ ≤ W * CG' * 8 * (18 * 4 * (2 * L)) + W * CG' * c₀ / T * (16 * q * T) := by
        have hfac : 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)) ≤ 18 * 4 * (2 * L) := by
          calc 18 * M ^ 2 / T * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ))
              = 18 * (M ^ 2 / T) * (1 + Real.log (⌊ymol D.L.θ T⌋₊ : ℕ)) := by ring
            _ ≤ 18 * 4 * (2 * L) := by gcongr
        exact add_le_add_left (mul_le_mul_of_nonneg_left hfac (by positivity)) _
    _ = MP * Mf * CG' * 3 * (1152 * L ^ 2 + 16 * c₀ * (q * L)) := by
        rw [hW]; field_simp; ring
    _ ≤ MP * Mf * CG' * 3 * (1152 * (q * L ^ 3) + 16 * c₀ * (q * L ^ 3)) := by
        have hL2 : L ^ 2 ≤ q * L ^ 3 := by
          have h1 : L ^ 2 ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          have h2 : L ^ 3 ≤ q * L ^ 3 := by nlinarith [pow_pos (by linarith : (0:ℝ) < L) 3]
          linarith
        have hL3 : q * L ≤ q * L ^ 3 := by
          have : L ≤ L ^ 3 := by nlinarith [sq_nonneg L]
          exact mul_le_mul_of_nonneg_left this (by linarith)
        gcongr
    _ = MP * Mf * CG' * 3 * (1152 + 16 * c₀) * T ^ (1/4 : ℝ) * Real.log T ^ 3 := by
        rw [← hq, ← hL]; ring

end ShortRed

end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Gamma

section Src_Distinct67_WPD_Short_Poisson

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : NData)

theorem ReflV_eq (w : Weight) : ∃ T₀ : ℝ, ∀ T ≥ T₀, ReflV D w T = J0V D w T + JneV D w T := by
  obtain ⟨T₂, hT₂⟩ := Iterm1_eq_zero w
  refine ⟨max 2 T₂, fun T hT => ?_⟩
  have hT2 : 2 ≤ T := (le_max_left _ _).trans hT
  have hT1 : 1 ≤ T := by linarith
  have hTT₂ : T₂ ≤ T := (le_max_right _ _).trans hT
  have hT0 : 0 < T := by linarith
  unfold ReflV J0V JneV tri pois
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT2 hp).1
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hcore := PO.sum_tsum_poisson_split (M := Mrange (Xtr T)) (fun m => (dco (Xtr T) m : ℂ))
      (fun n => (Λ n : ℂ))
      (fun m n => ((1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) : ℝ) : ℂ)
        * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))))
      (fun n j => Iterm1 w T k (n * p) j) ?_ ?_ ?_
  · beta_reduce
    rw [← mul_add, ← hcore, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun m _ => ?_)
    rw [← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr (fun n => ?_)
    have hlog : (m : ℝ) * k / ((p : ℝ) * n) = (m : ℝ) * k / ((n * p : ℕ) : ℝ) := by
      push_cast; ring
    have hsq : Real.sqrt ((m : ℝ) * k * p) * Real.sqrt n
        = Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)) := by
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      push_cast
      ring
    have hreal : bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
          * (Λ n / Real.sqrt n)
        = D.v T p * (bcoefP D.L.P D.L.θ T k * (dco (Xtr T) m
          * (Λ n * (1 / Real.sqrt ((m : ℝ) * k * ((n * p : ℕ) : ℝ)))))) := by
      rw [div_mul_div_comm, hsq]
      ring
    rw [hlog]
    unfold ccs cc
    calc _ = ((bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * D.v T p / Real.sqrt ((m : ℝ) * k * p)
            * (Λ n / Real.sqrt n) : ℝ) : ℂ)
          * ((T : ℂ) * w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ)))) := by
          push_cast; ring
      _ = _ := by rw [hreal]; push_cast; ring
  ·
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    have hm0 : (0 : ℝ) < m := by exact_mod_cast hm1
    apply summable_of_ne_finset_zero
      (s := Finset.range (⌊(m : ℝ) * k * Real.exp (w.kappa / T)⌋₊ + 1))
    intro n hn
    rw [Finset.mem_range, not_lt] at hn
    have hn' : (m : ℝ) * k * Real.exp (w.kappa / T) < n :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast hn)
    have hnp : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    have hnp' : (m : ℝ) * k * Real.exp (w.kappa / T) < ((n * p : ℕ) : ℝ) := hn'.trans_le hnp
    have hn0 : (0 : ℝ) < ((n * p : ℕ) : ℝ) := lt_trans (by positivity) hnp'
    have hz : w.k (T * Real.log ((m : ℝ) * k / ((n * p : ℕ) : ℝ))) = 0 := by
      refine PO.bump_log_eq_zero (Bump.ofWeight w) hT0 (by positivity) (Or.inl ?_)
      rw [div_lt_iff₀ hn0, Real.exp_neg, lt_inv_mul_iff₀ (Real.exp_pos _), mul_comm]
      exact hnp'
    simp only [hz, mul_zero]
  · intro n hn
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h
        simp at hn
      · exact h
    exact S1main_inner w hT1 hk1 (n := n * p) (Nat.mul_pos hn1 hp1)
  · refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
    have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
    have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
    exact hT₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j

theorem norm_J0V_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖J0V D w T‖ ≤ C * T ^ (1/2 + D.L.θ) * Real.log T ^ 2 := by
  obtain ⟨C₀, T₀, hC₀, h₀⟩ := PoissonAux.zero_mode_pos w
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := (sums_k' D)
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D 1 one_pos
  refine ⟨C₀ * max Ck 0 * Cp, max (max 2 T₀) (max T₂ Tp), fun T hT => ?_⟩
  have hT2 : 2 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₀ : T₀ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hθ1 : D.L.θ ≤ 1 := D.L.hθ'.le.trans (by norm_num)
  have hs1 : D.h ≤ 1 := hD.le.trans (by norm_num)
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = C₀ * T ^ (1/2 : ℝ) * Real.log T ^ 2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hA]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.L.θ T,
      ‖∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ ≤ A / p := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkT : (k : ℝ) ≤ T := (le_of_mem_Krange hT0.le hk).trans (PoissonAux.rpow_le_self' hT1 hθ1)
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 hs1)
    have hppos : (0:ℝ) < p := by exact_mod_cast hp1
    have hzero : ∀ n ∉ Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1),
        (Λ n : ℂ) * Iterm1 w T k (n * p) 0 = 0 := by
      intro n hn
      rw [Finset.mem_range, not_lt] at hn
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt (by omega)
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      rw [h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) 0, mul_zero]
    rw [tsum_eq_sum hzero]
    refine (norm_sum_le _ _).trans ?_
    have hb := h₀ T hTT₀ k p hk1 hkT hp1 hpT' (Finset.range (⌊4 * (k : ℝ) * Xtr T⌋₊ + 1))
    have heq : ∀ n : ℕ, ‖(Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ = Λ n * ‖Iterm1 w T k (n * p) 0‖ := by
      intro n
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    simp only [heq]
    refine hb.trans (le_of_eq ?_)
    rw [hA, Lin1Aux.Xtr_eq hT0]
    field_simp

  have hks : ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| ≤ max Ck 0 * T ^ D.L.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
      ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ |D.v T p| / p * (A * (max Ck 0 * T ^ D.L.θ)) := by
    intro p hp
    have hppos : (0:ℝ) < p := by exact_mod_cast (mem_S D hT2 hp).1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖
        ≤ (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|) * (A / p) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  unfold J0V pois
  beta_reduce
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * Iterm1 w T k (n * p) 0‖ := norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| / p * (A * (max Ck 0 * T ^ D.L.θ)) := Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| / p) * (A * (max Ck 0 * T ^ D.L.θ)) := by rw [Finset.sum_mul]
    _ ≤ Cp * (A * (max Ck 0 * T ^ D.L.θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).1 (by positivity)
    _ = C₀ * max Ck 0 * Cp * T ^ (1/2 + D.L.θ) * Real.log T ^ 2 := by
        rw [hA, Real.rpow_add hT0]
        ring

theorem norm_JneV_sub_LsumV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖JneV D w T - LsumV D w T‖ ≤ C * T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = (1 / 2 - D.L.θ) / 2 := ⟨_, rfl⟩
  have hθ0 := D.L.hθ
  have hθ1 := D.L.hθ'
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hε1 : ε ≤ 1 / 2 := by rw [hε]; linarith
  obtain ⟨C₁, T₁, hC₁, h₁⟩ := PoissonAux.linearization_pos w hε0 hε1
  obtain ⟨T₂, h₂⟩ := Iterm1_eq_zero w
  obtain ⟨Ck, hCk⟩ := (sums_k' D)
  obtain ⟨Cp, Tp, hCp0, hTp2, hCp⟩ := sums_v D ε hε0
  refine ⟨4 * C₁ * max Ck 0 * Cp, max (max 4 T₁) (max T₂ Tp), fun T hT => ?_⟩
  have hT4 : 4 ≤ T := ((le_max_left _ _).trans (le_max_left _ _)).trans hT
  have hTT₁ : T₁ ≤ T := ((le_max_right _ _).trans (le_max_left _ _)).trans hT
  have hTT₂ : T₂ ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
  have hTTp : Tp ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
  have hT0 : 0 < T := by linarith
  have hT1 : 1 ≤ T := by linarith
  have hT2 : 2 ≤ T := by linarith
  have hCk0 : 0 ≤ max Ck 0 := le_max_right _ _
  have hL1 : 1 ≤ Real.log T := by
    have h4 : Real.log 4 ≤ Real.log T := Real.log_le_log (by norm_num) hT4
    have he : Real.exp 1 ≤ 4 := by linarith [Real.exp_one_lt_d9]
    have : 1 ≤ Real.log 4 := by
      rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) he
    linarith
  have hL0 : 0 ≤ Real.log T := by linarith
  have hsq2 : 2 ≤ T ^ (1/2 : ℝ) := by
    have h := Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 4) hT4 (by norm_num : (0:ℝ) ≤ 1/2)
    have h4 : (4:ℝ) ^ (1/2 : ℝ) = 2 := by
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    linarith
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ,
      Q = C₁ * T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T) := ⟨_, rfl⟩
  have hQ0 : 0 ≤ Q := by rw [hQ]; positivity

  have hpk : ∀ p ∈ D.S T, ∀ k ∈ Krange D.L.θ T,
      ‖(∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, if j = 0 then 0 else Lterm1 w T k (n * p) j‖
        ≤ Q * (p : ℝ) ^ (-(1 + ε)) := by
    intro p hp k hk
    obtain ⟨hp1, hpT⟩ := mem_S D hT2 hp
    have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
    have hkθ : (k : ℝ) ≤ T ^ D.L.θ := le_of_mem_Krange hT0.le hk
    have hkT : (k : ℝ) ≤ T :=
      hkθ.trans (PoissonAux.rpow_le_self' hT1 (D.L.hθ'.le.trans (by norm_num)))
    have hpT' : (p : ℝ) ≤ T := hpT.trans (PoissonAux.rpow_le_self' hT1 (hD.le.trans (by norm_num)))
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    have hppos : (0 : ℝ) < p := by exact_mod_cast hp1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hp1' : (1 : ℝ) ≤ p := by exact_mod_cast hp1
    have hp_half : (p : ℝ) ≤ T ^ (1/2 : ℝ) :=
      hpT.trans (Real.rpow_le_rpow_of_exponent_le hT1 hD.le)
    have hS : 2 ≤ (k : ℝ) * T / p := by
      rw [le_div_iff₀ hppos]
      nlinarith [mul_le_mul_of_nonneg_right hsq2 (by positivity : (0:ℝ) ≤ T ^ (1/2 : ℝ)),
        mul_le_mul_of_nonneg_right hk1' hT0.le,
        (show T ^ (1/2 : ℝ) * T ^ (1/2 : ℝ) = T by rw [← Real.rpow_add hT0]; norm_num)]
    have hB := h₁ T hTT₁ k p hk1 hkT hp1 hpT' hS
    have hnpos : ∀ n : ℕ, Λ n ≠ 0 → 1 ≤ n := by
      intro n hn
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hn
      · exact h
    have hI : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Iterm1 w T k (n * p) j) := fun n hn =>
      Lin1Aux.summable_ite_ne_zero
        (summable_Iterm1 w hT1 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1))
    have hL : ∀ n : ℕ, Λ n ≠ 0 →
        Summable (fun j : ℤ => if j = 0 then (0 : ℂ) else Lterm1 w T k (n * p) j) := fun n hn =>
      (tsum_Lterm1 w hT0 hk1 (n := n * p) (Nat.mul_pos (hnpos n hn) hp1)).1
    have hfin : ∃ N0 : ℕ, ∀ n, N0 < n → ∀ j, Iterm1 w T k (n * p) j = 0 := by
      refine ⟨⌊4 * (k : ℝ) * Xtr T⌋₊, fun n hn j => ?_⟩
      have h1 : 4 * (k : ℝ) * Xtr T < n := Nat.lt_of_floor_lt hn
      have h2 : (n : ℝ) ≤ ((n * p : ℕ) : ℝ) := by exact_mod_cast Nat.le_mul_of_pos_right n hp1
      exact h₂ T hTT₂ k (n * p) hk1 (h1.trans_le h2) j
    have hdiff := PoissonAux.tsum_sub_le_of_finite (lam := fun n => Λ n)
      (I := fun n j => Iterm1 w T k (n * p) j) (L := fun n j => Lterm1 w T k (n * p) j)
      (fun n => ArithmeticFunction.vonMangoldt_nonneg) hI hL hfin hB
    refine hdiff.trans ?_
    have hlogS : Real.log ((k:ℝ) * T / p) ≤ 2 * Real.log T := by
      have h1 : (k:ℝ) * T / p ≤ T * T := by
        rw [div_le_iff₀ hppos]
        nlinarith [mul_le_mul_of_nonneg_right hkT hT0.le,
          mul_le_mul_of_nonneg_left hp1' (by positivity : (0:ℝ) ≤ T * T)]
      have := Real.log_le_log (by positivity) h1
      rw [Real.log_mul hT0.ne' hT0.ne'] at this
      linarith
    have hlogS0 : 0 ≤ Real.log ((k:ℝ) * T / p) := Real.log_nonneg (by linarith)
    have hpow : ((k:ℝ) * T / p) ^ (1 + ε) = k * (k:ℝ) ^ ε * T ^ (1 + ε) * (p:ℝ) ^ (-(1 + ε)) := by
      rw [Real.div_rpow (by positivity) hppos.le, Real.mul_rpow hkpos.le hT0.le,
        Real.rpow_neg hppos.le, Real.rpow_add hkpos, Real.rpow_one]
      ring
    have hkε : (k:ℝ) ^ ε ≤ T ^ (D.L.θ * ε) := by
      rw [Real.rpow_mul hT0.le]
      exact Real.rpow_le_rpow hkpos.le hkθ hε0.le
    have hTT : T ^ (-(1/2):ℝ) * T ^ (1 + ε) = T ^ (1/2 + ε) := by
      rw [← Real.rpow_add hT0]; congr 1; ring
    have hkk : (k:ℝ) * (k:ℝ)⁻¹ = 1 := mul_inv_cancel₀ hkpos.ne'
    calc C₁ / k * T ^ (-(1/2):ℝ) * (1 + Real.log T) * ((k:ℝ) * T / p) ^ (1 + ε)
          * Real.log ((k:ℝ) * T / p)
        = C₁ * (k:ℝ) ^ ε * (T ^ (-(1/2):ℝ) * T ^ (1 + ε)) * (1 + Real.log T)
          * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hpow]
          linear_combination (C₁ * (k:ℝ) ^ ε * T ^ (-(1/2):ℝ) * T ^ (1 + ε) * (1 + Real.log T)
            * Real.log ((k:ℝ) * T / p) * (p:ℝ) ^ (-(1 + ε))) * hkk
      _ ≤ C₁ * T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * (1 + Real.log T) * (2 * Real.log T)
          * (p:ℝ) ^ (-(1 + ε)) := by
          rw [hTT]
          gcongr
      _ = Q * (p:ℝ) ^ (-(1 + ε)) := by rw [hQ]

  have hks : ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| ≤ max Ck 0 * T ^ D.L.θ :=
    (hCk T hT2).1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hT0.le _))
  have hp : ∀ p ∈ D.S T,
      ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖
        ≤ |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.L.θ)) := by
    intro p hp
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hk : ‖∑ k ∈ Krange D.L.θ T, ((bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j))‖
        ≤ (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|) * (Q * (p:ℝ) ^ (-(1 + ε))) := by
      rw [Finset.sum_mul]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
      rw [← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hpk p hp k hk) (abs_nonneg _)
    have hpe : 0 ≤ (p:ℝ) ^ (-(1 + ε)) := Real.rpow_nonneg (Nat.cast_nonneg p) _
    refine (mul_le_mul_of_nonneg_left (hk.trans (mul_le_mul_of_nonneg_right hks (by positivity)))
      (abs_nonneg _)).trans_eq ?_
    ring
  have hexp : D.L.θ * ε + (1/2 + ε) + D.L.θ ≤ 7/8 + D.L.θ/4 := by
    rw [hε]; nlinarith [sq_nonneg (D.L.θ - 1/2)]
  have hTe : T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * T ^ D.L.θ ≤ T ^ (7/8 + D.L.θ/4) := by
    rw [← Real.rpow_add hT0, ← Real.rpow_add hT0]
    exact Real.rpow_le_rpow_of_exponent_le hT1 hexp
  have hLL : (1 + Real.log T) * (2 * Real.log T) ≤ 4 * Real.log T ^ 2 := by nlinarith
  unfold JneV LsumV pois
  beta_reduce
  rw [← Finset.sum_sub_distrib]
  calc _ ≤ ∑ p ∈ D.S T, ‖(D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Iterm1 w T k (n * p) j)
        - (D.v T p : ℂ) * ∑ k ∈ Krange D.L.θ T, (bcoefP D.L.P D.L.θ T k : ℂ) *
          ∑' n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)‖ :=
        norm_sum_le _ _
    _ ≤ ∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε)) * (Q * (max Ck 0 * T ^ D.L.θ)) :=
        Finset.sum_le_sum hp
    _ = (∑ p ∈ D.S T, |D.v T p| * (p:ℝ) ^ (-(1 + ε))) * (Q * (max Ck 0 * T ^ D.L.θ)) := by
        rw [Finset.sum_mul]
    _ ≤ Cp * (Q * (max Ck 0 * T ^ D.L.θ)) :=
        mul_le_mul_of_nonneg_right (hCp T hTTp).2.1 (by positivity)
    _ = (C₁ * max Ck 0 * Cp) * (T ^ (D.L.θ * ε) * T ^ (1/2 + ε) * T ^ D.L.θ)
          * ((1 + Real.log T) * (2 * Real.log T)) := by
        rw [hQ]; ring
    _ ≤ (C₁ * max Ck 0 * Cp) * T ^ (7/8 + D.L.θ/4) * (4 * Real.log T ^ 2) := by
        gcongr
    _ = 4 * C₁ * max Ck 0 * Cp * T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 := by ring

theorem LsumV_eq_LinVp (w : Weight) {T : ℝ} (hT : 2 ≤ T) : LsumV D w T = D.LinVp w T := by
  have hT0 : 0 < T := by linarith
  unfold LsumV NData.LinVp pois
  beta_reduce
  refine Finset.sum_congr rfl (fun p hp => ?_)
  have hp1 : 1 ≤ p := (mem_S D hT hp).1
  congr 1
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk1 : 1 ≤ k := one_le_of_mem_Krange hk
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have hc0 : (fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)) 0 = 0 := by simp
  have h1 : ∑' M : ℕ, (acoefV k p M : ℂ) * wtwo w.h T ((M : ℝ) * p / k)
      = ∑' n : ℕ, ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k) := by
    rw [← tsum_divisors_mul (c := fun n : ℕ => ((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ))
      (W := fun M : ℕ => wtwo w.h T ((M : ℝ) * p / k)) hc0 (PoissonAux.summable_double w hT0 hk1 hp1)]
    refine tsum_congr fun m => ?_
    unfold acoefV
    rw [Complex.ofReal_sum]
  have h2 : ∀ n : ℕ, (Λ n : ℂ) * ∑' j : ℤ, (if j = 0 then 0 else Lterm1 w T k (n * p) j)
      = ((1 / (k : ℝ) : ℝ) : ℂ) * (((Λ n * Real.log ((n : ℝ) * p / k) : ℝ) : ℂ)
          * ∑' i : ℕ, wtwo w.h T ((((i + 1) * n : ℕ) : ℝ) * p / k)) := by
    intro n
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp
    · have hnp1 : 1 ≤ n * p := Nat.mul_pos hn hp1
      rw [(tsum_Lterm1 w hT0 hk1 hnp1).2]
      have e1 : ∀ i : ℕ, (((i + 1) * (n * p) : ℕ) : ℝ) / k = (((i + 1) * n : ℕ) : ℝ) * p / k := by
        intro i; push_cast; ring
      have e2 : Real.log (((n * p : ℕ) : ℝ) / k) = Real.log ((n : ℝ) * p / k) := by
        rw [Nat.cast_mul]
      simp only [e1, e2]
      push_cast
      ring
  rw [h1, tsum_congr h2, tsum_mul_left]
  push_cast
  ring

end ShortRed

end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Poisson

section Src_Distinct67_WPD_Short_Arith

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace S2

theorem mem_S (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) :
    1 ≤ n ∧ (n : ℝ) ≤ T ^ D.h :=
  BHB.Arith.Asm.mem_Krange (D.hS T hT hn)

theorem v_zero (D : NData) {T : ℝ} (hT : 2 ≤ T) : D.v T 0 = 0 :=
  D.hv T 0 fun h => by
    have := (mem_S D hT h).1
    omega

theorem v_eq_zero_of_gt (D : NData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) {n : ℕ}
    (hn : T ^ a < (n : ℝ)) : D.v T n = 0 :=
  D.hv T n fun hm => by
    have h1 := (mem_S D hT hm).2
    have h2 : T ^ D.h ≤ T ^ a := Real.rpow_le_rpow_of_exponent_le (by linarith) ha
    linarith

theorem acoefV_zero_right (k M : ℕ) : acoefV k 0 M = 0 := by
  unfold acoefV
  refine Finset.sum_eq_zero fun n _ => ?_
  simp

theorem AV_eq_sum_divisors (D : NData) (T : ℝ) (k u : ℕ) :
    D.AV T k u = ∑ d ∈ u.divisors, D.v T d * acoefV k d (u / d) := by
  unfold NData.AV
  rcases Nat.eq_zero_or_pos u with rfl | hu
  · rw [Nat.divisors_zero, Finset.sum_empty]
    refine Finset.sum_eq_zero fun p _ => ?_
    rw [if_pos (dvd_zero p), Nat.zero_div]
    unfold acoefV
    rw [Nat.divisors_zero, Finset.sum_empty, mul_zero]
  · rw [← Finset.sum_filter]
    refine Finset.sum_subset ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact Nat.mem_divisors.mpr ⟨hp.2, hu.ne'⟩
    · intro d hd hnot
      rw [D.hv T d, zero_mul]
      intro hS
      exact hnot (Finset.mem_filter.mpr ⟨hS, Nat.dvd_of_mem_divisors hd⟩)

theorem tsum_shift {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) (n : ℕ) :
    Summable (fun u : ℕ => (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) ∧
      ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
        ∑' u : ℕ, (BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h0 : ∀ u : ℕ, (BHB.Arith.Asm.shiftSeq 0 (acoefV k 0) u : ℂ) * W u = 0 := by
      intro u
      unfold BHB.Arith.Asm.shiftSeq
      split_ifs <;> simp [acoefV_zero_right]
    refine ⟨?_, ?_⟩
    · simp only [h0]
      exact summable_zero
    · simp only [h0, acoefV_zero_right, Complex.ofReal_zero, zero_mul, tsum_zero]
  · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hDB := BHB.Arith.Asm.DB_shiftSeq (by norm_num) (by positivity)
      (LowBand.ArithAux.DB_acoefV hk hn) hn
    have hc : (0 : ℝ) < 1 / (k * T) := by positivity
    refine ⟨?_, BHB.Arith.Asm.tsum_shiftSeq hn (acoefV k n) W⟩
    refine Summable.of_norm_bounded ((hDB.summable_decay hc).mul_left CW) fun u => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 := hW u
    have e : (u : ℝ) / (k * T) = 1 / (k * T) * u := by ring
    rw [e] at h1
    calc |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * ‖W u‖
        ≤ |BHB.Arith.Asm.shiftSeq n (acoefV k n) u| * (CW / (1 + 1 / (k * T) * u) ^ 2) :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
      _ = CW * (|BHB.Arith.Asm.shiftSeq n (acoefV k n) u| / (1 + 1 / (k * T) * u) ^ 2) := by ring

theorem reindex (D : NData) {T : ℝ} (hT : 0 < T) {k : ℕ} (hk : 1 ≤ k) (W : ℕ → ℂ) {CW : ℝ}
    (hW : ∀ u : ℕ, ‖W u‖ ≤ CW / (1 + (u:ℝ) / (k * T)) ^ 2) :
    ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n) =
      ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
  calc ∑ n ∈ D.S T, (D.v T n : ℂ) * ∑' M : ℕ, (acoefV k n M : ℂ) * W (M * n)
      = ∑ n ∈ D.S T, ∑' u : ℕ,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [(tsum_shift hT hk W hW n).2, tsum_mul_left]
    _ = ∑' u : ℕ, ∑ n ∈ D.S T,
          (D.v T n : ℂ) * ((BHB.Arith.Asm.shiftSeq n (acoefV k n) u : ℂ) * W u) :=
        (Summable.tsum_finsetSum fun n _ => (tsum_shift hT hk W hW n).1.mul_left _).symm
    _ = ∑' u : ℕ, (D.AV T k u : ℂ) * W u := by
        refine tsum_congr fun u => ?_
        unfold NData.AV
        rw [Complex.ofReal_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun n _ => ?_
        unfold BHB.Arith.Asm.shiftSeq
        split_ifs <;> push_cast <;> ring

def atom1 (D : NData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n / Mf

def atom2 (D : NData) (T Mf : ℝ) (n : ℕ) : ℝ := D.v T n * Real.log n / (Mf * Real.log T)

theorem DB_atom1 (D : NData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom1 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom1
    rw [v_zero D hT2, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 := D.hM.2 T hT2 n
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    unfold atom1
    rw [abs_div, abs_of_pos hMf0, div_le_iff₀ hMf0]
    nlinarith

theorem DB_atom2 (D : NData) {Mf : ℝ} (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) :
    BHB.Arith.DB 1 1 (atom2 D T Mf) := by
  have hT2 : (2 : ℝ) ≤ T := by linarith
  intro n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · unfold atom2
    rw [v_zero D hT2, zero_mul, zero_div, abs_zero, BHB.Arith.dtau_zero_right, mul_zero]
  · rw [BHB.Arith.dtau_one hn.ne', mul_one, one_mul, pow_one]
    have h1 : |D.v T n| ≤ Mf := by linarith [D.hM.2 T hT2 n]
    have h2 := Real.log_natCast_nonneg n
    have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
    have hL := LowBand.ArithAux.one_le_log hT
    have hpos : 0 < Mf * Real.log T := by positivity
    unfold atom2
    rw [abs_div, abs_mul, abs_of_nonneg h2, abs_of_pos hpos, div_le_iff₀ hpos]
    have h3 : |D.v T n| * Real.log n ≤ Mf * Real.log n := mul_le_mul_of_nonneg_right h1 h2
    have h4 : Mf * Real.log n * 1 ≤ Mf * Real.log n * Real.log T :=
      mul_le_mul_of_nonneg_left hL (mul_nonneg hMf0.le h2)
    nlinarith

theorem SuppLe_atom1 (D : NData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom1 D T Mf) := by
  intro n hn
  unfold atom1
  rw [v_eq_zero_of_gt D hT ha hn, zero_div]

theorem SuppLe_atom2 (D : NData) {T : ℝ} (hT : 2 ≤ T) {a : ℝ} (ha : D.h ≤ a) (Mf : ℝ) :
    BHB.Arith.SuppLe (T ^ a) (atom2 D T Mf) := by
  intro n hn
  unfold atom2
  rw [v_eq_zero_of_gt D hT ha hn, zero_mul, zero_div]

theorem AV_eq (D : NData) (T : ℝ) {Mf : ℝ} (hMf : Mf ≠ 0) {k : ℕ} (hk : 1 ≤ k) (hT : 1 < T) :
    (fun u => D.AV T k u) = fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
      + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
      - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u) := by
  funext u
  have hL : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  simp only [LowBand.ArithAux.seqA_zero_eq]
  rw [LowBand.ArithAux.sum_lin, AV_eq_sum_divisors D T k u]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.pos_of_mem_divisors hd).ne'
  rw [LowBand.ArithAux.acoefV_eq hk0 hd0]
  unfold atom1 atom2
  field_simp
  ring

def E1 (w : BHB.Weight) (D : NData) (T Mf : ℝ) (k : ℕ) (s : ℤ) : ℝ :=
  ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) k s‖
    + Real.log T * ‖BHB.Arith.Dev w.h T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) k s‖

def Esum (w : BHB.Weight) (D : NData) (T Mf : ℝ) (k : ℕ) : ℝ :=
  (1 / (k : ℝ)) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))

theorem Esum_nonneg (w : BHB.Weight) (D : NData) {T : ℝ} (hT : 1 ≤ T) (Mf : ℝ) (k : ℕ) :
    0 ≤ Esum w D T Mf k := by
  have hL := Real.log_nonneg hT
  unfold Esum E1
  positivity

theorem sum_Esum (w : BHB.Weight) (D : NData) (θ' T Mf : ℝ) :
    ∑ k ∈ Krange θ' T, Esum w D T Mf k
      = BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) 1
        + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) 1
        + (BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 1) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom2 D T Mf) [0] 0) (-1)
          + Real.log T * BHB.Arith.DevSum w.h θ' T (BHB.Arith.seqA (atom1 D T Mf) [0] 0) (-1)) := by
  unfold BHB.Arith.DevSum
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold Esum E1
  ring

theorem norm_inner_le (w : BHB.Weight) (D : NData) {MP Mf : ℝ}
    (hMP : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ MP) (hMf : D.M + 1 ≤ Mf) {T : ℝ} (hT : 3 ≤ T) {k : ℕ}
    (hk : k ∈ Krange D.L.θ T) :
    ‖((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) * (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
        - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ MP * Mf * Esum w D T Mf k := by
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
  have hθ1 : D.L.θ ≤ 1 := by linarith [D.L.hθ']
  obtain ⟨hlk0, hlkT⟩ := BHB.Arith.Asm.log_le_log_T hT1.le hθ1 hk
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1.le
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hF1 := DB_atom1 D hMf hT
  have hF2 := DB_atom2 D hMf hT
  have hS1 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 1) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) le_rfl
  have hS2 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom2 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF2 (by simp) (by simp) (by norm_num)
  have hS3 : BHB.Arith.DB 7 1 (BHB.Arith.seqA (atom1 D T Mf) [0] 0) :=
    BHB.Arith.DB_seqA hF1 (by simp) (by simp) (by norm_num)
  have hfun := AV_eq D T hMf0.ne' hk1 hT1
  have hDBa : BHB.Arith.DB 7 (|Mf| * (1 + |Real.log T| * 1 + |(-Real.log k)| * 1)) (D.AV T k) := by
    refine LowBand.ArithAux.DB_congr
      (((hS1.add (hS2.smul (Real.log T))).add (hS3.smul (-Real.log k))).smul Mf) fun n => ?_
    have := congrFun hfun n
    rw [this]
    ring
  have hdev : ∀ s : ℤ, s = 1 ∨ s = -1 →
      ‖BHB.Arith.Dev w.h T (D.AV T k) k s‖ ≤ Mf * E1 w D T Mf k s := by
    intro s hs
    have e : BHB.Arith.Dev w.h T (D.AV T k) k s
        = BHB.Arith.Dev w.h T (fun u => Mf * (BHB.Arith.seqA (atom1 D T Mf) [0] 1 u
          + Real.log T * BHB.Arith.seqA (atom2 D T Mf) [0] 0 u
          - Real.log k * BHB.Arith.seqA (atom1 D T Mf) [0] 0 u)) k s := by
      rw [← hfun]
    rw [e, LowBand.ArithAux.Dev_lin3 w hS1 hS2 hS3 hk1 hT0 hs, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hMf0]
    refine mul_le_mul_of_nonneg_left ?_ hMf0.le
    unfold E1
    refine (norm_sub_le _ _).trans ?_
    refine add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl ?_)) ?_
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hL0]
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hlk0]
      exact mul_le_mul_of_nonneg_right hlkT (norm_nonneg _)
  rw [BHB.Arith.Asm.tsum_wtwo_sub_tsum_wmean w hDBa hk1 hT0, norm_mul, Complex.norm_real,
    Real.norm_eq_abs]
  have hb : |bcoefP D.L.P D.L.θ T k / k| ≤ MP * (1 / (k : ℝ)) := by
    rw [abs_div, abs_of_pos hk0, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_right (abs_b_le D.L hMP hT1 hk) (by positivity)
  have h1 := hdev 1 (Or.inl rfl)
  have h2 := hdev (-1) (Or.inr rfl)
  have h3 : ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1)) := by
    rw [mul_add]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  unfold Esum
  calc |bcoefP D.L.P D.L.θ T k / k| *
        ‖BHB.Arith.Dev w.h T (D.AV T k) k 1 + BHB.Arith.Dev w.h T (D.AV T k) k (-1)‖
      ≤ (MP * (1 / (k : ℝ))) * (Mf * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) :=
        mul_le_mul hb h3 (norm_nonneg _) (le_trans (abs_nonneg _) hb)
    _ = MP * Mf * (1 / (k : ℝ) * (E1 w D T Mf k 1 + E1 w D T Mf k (-1))) := by ring

end S2

namespace NData
variable (D : NData)

theorem LinVp_eq_LinV (w : BHB.Weight) {T : ℝ} (hT : 1 < T) : D.LinVp w T = D.LinV w T := by
  unfold NData.LinVp NData.LinV
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
  obtain ⟨CW, hW⟩ := LowBand.ArithAux.wtwo_decay w (by linarith : (0 : ℝ) < T) hk1
  rw [← S2.reindex D (by linarith) hk1 _ hW, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Nat.cast_mul]
  ring

theorem dev_short (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖D.LinV w T - D.MainV w T‖ ≤ C * T := by
  obtain ⟨MP, hMP1, hMP⟩ := D.L.exists_MP
  have hMP' : ∀ x ∈ Set.Icc (0:ℝ) 1, |D.L.P x| ≤ MP := fun x hx => (hMP x hx).1
  set Mf : ℝ := D.M + 1 with hMfdef
  have hMf : D.M + 1 ≤ Mf := le_rfl
  have hθ0 : (0 : ℝ) < D.L.θ := D.L.hθ
  have hθ12 : D.L.θ < 1 / 2 := D.L.hθ'
  set θs : ℝ := max D.L.θ D.h with hθsdef
  have hθs0 : 0 < θs := lt_of_lt_of_le hθ0 (le_max_left _ _)
  have hθs1 : θs < 1 / 2 := max_lt hθ12 hD
  obtain ⟨C₁, T₁, hC₁⟩ := BHB.Arith.DevSum_seqA_le w hθs0 hθs1
  refine ⟨MP * Mf * (6 * |C₁|), max T₁ 3, fun T hT => ?_⟩
  have hT3 : 3 ≤ T := le_trans (le_max_right _ _) hT
  have hTT₁ : T ≥ T₁ := le_trans (le_max_left _ _) hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL1 := LowBand.ArithAux.one_le_log hT3
  have hL0 : (0 : ℝ) < Real.log T := by linarith
  have hMf0 : (0 : ℝ) < Mf := by linarith [D.hM.1]
  have hMP0 : (0 : ℝ) < MP := by linarith
  have hF1 := S2.DB_atom1 D hMf hT3
  have hF2 := S2.DB_atom2 D hMf hT3
  have hsF1 := S2.SuppLe_atom1 D hT2 (le_max_right D.L.θ D.h) Mf
  have hsF2 := S2.SuppLe_atom2 D hT2 (le_max_right D.L.θ D.h) Mf
  have hC₁T : C₁ * T / Real.log T ≤ |C₁| * T / Real.log T :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₁) hT0.le) hL0.le
  have hA : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 1) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 1 s hF1 hsF1 (by simp) (by simp) le_rfl hs).trans hC₁T
  have hB : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom2 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF2 hsF2 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hC : ∀ s : ℤ, s = 1 ∨ s = -1 →
      BHB.Arith.DevSum w.h θs T (BHB.Arith.seqA (S2.atom1 D T Mf) [0] 0) s ≤ |C₁| * T / Real.log T :=
    fun s hs => (hC₁ T hTT₁ _ [0] 0 s hF1 hsF1 (by simp) (by simp) (by norm_num) hs).trans hC₁T
  have hsub : Krange D.L.θ T ⊆ Krange θs T := by
    intro k hk
    unfold Krange at hk ⊢
    rw [Finset.mem_Icc] at hk ⊢
    refine ⟨hk.1, le_trans hk.2 (Nat.floor_le_floor ?_)⟩
    unfold ymol
    exact Real.rpow_le_rpow_of_exponent_le hT1.le (le_max_left _ _)
  have hdiff : D.LinV w T - D.MainV w T
      = ∑ k ∈ Krange D.L.θ T, ((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u)) := by
    unfold NData.LinV NData.MainV
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => (mul_sub _ _ _).symm
  rw [hdiff]
  refine (norm_sum_le _ _).trans ?_
  have hA1 := hA 1 (Or.inl rfl)
  have hA2 := hA (-1) (Or.inr rfl)
  have hB1 := mul_le_mul_of_nonneg_left (hB 1 (Or.inl rfl)) hL0.le
  have hB2 := mul_le_mul_of_nonneg_left (hB (-1) (Or.inr rfl)) hL0.le
  have hC1 := mul_le_mul_of_nonneg_left (hC 1 (Or.inl rfl)) hL0.le
  have hC2 := mul_le_mul_of_nonneg_left (hC (-1) (Or.inr rfl)) hL0.le
  have hK : |C₁| * T / Real.log T ≤ |C₁| * T := by
    rw [div_le_iff₀ hL0]
    exact le_mul_of_one_le_right (by positivity) hL1
  have hKL : Real.log T * (|C₁| * T / Real.log T) = |C₁| * T := by field_simp
  calc ∑ k ∈ Krange D.L.θ T, ‖((bcoefP D.L.P D.L.θ T k / k : ℝ) : ℂ) *
          (∑' u : ℕ, (D.AV T k u : ℂ) * wtwo w.h T ((u : ℝ) / k)
            - ∑' u : ℕ, (D.AV T k u : ℂ) * wmean w.h T ((u : ℝ) / k) (rmean k u))‖
      ≤ ∑ k ∈ Krange D.L.θ T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum fun k hk => S2.norm_inner_le w D hMP' hMf hT3 hk
    _ ≤ ∑ k ∈ Krange θs T, MP * Mf * S2.Esum w D T Mf k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ =>
          mul_nonneg (by positivity) (S2.Esum_nonneg w D hT1.le Mf k)
    _ = MP * Mf * (∑ k ∈ Krange θs T, S2.Esum w D T Mf k) := by rw [Finset.mul_sum]
    _ ≤ MP * Mf * (6 * |C₁| * T) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [S2.sum_Esum]
        nlinarith
    _ = MP * Mf * (6 * |C₁|) * T := by ring

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Arith

section Src_Distinct67_WPD_Short_Reduction

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

namespace ShortRed

variable (D : NData)

theorem norm_PoleV_le (w : Weight) (hD : D.h < 1 / 2) : ∃ C T₀ : ℝ, ∀ T ≥ T₀,
    ‖PoleV D w T‖ ≤ C * T ^ (1/2 + D.L.θ) * Real.log T := by
  obtain ⟨CH, TH, hH⟩ := norm_Hc_le w
  obtain ⟨Ck, hk⟩ := (sums_k' D)
  obtain ⟨Cp, Tp, hCp, hTp2, hp⟩ := sums_v D 1 one_pos
  refine ⟨54 * (CH * Cp * Ck), max (max TH Tp) 3, fun T hT => ?_⟩
  have hTH : TH ≤ T := (le_max_left _ _).trans ((le_max_left _ _).trans hT)
  have hTp : Tp ≤ T := (le_max_right _ _).trans ((le_max_left _ _).trans hT)
  have hT3 : 3 ≤ T := (le_max_right _ _).trans hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT0 : 0 < T := by linarith
  have hT1 : (1 : ℝ) ≤ T := by linarith
  have hL0 : 0 ≤ Real.log T := Real.log_nonneg hT1
  have hL1 : 1 ≤ Real.log T := by
    have he : Real.exp 1 ≤ T := by linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T := Real.log_le_log (Real.exp_pos 1) he
  obtain ⟨hH1, hH2⟩ := hH T hTH
  obtain ⟨hk1, hk2⟩ := hk T hT2
  obtain ⟨hp1, -, hp3⟩ := hp T hTp

  have hCHT : 0 ≤ CH / T := (norm_nonneg _).trans hH1
  have hCH : 0 ≤ CH := by
    by_contra hneg
    push Not at hneg
    have := div_neg_of_neg_of_pos hneg hT0
    linarith
  have hCk : 0 ≤ Ck := by
    have h0 : 0 ≤ Ck * T ^ D.L.θ := (Finset.sum_nonneg fun k _ => abs_nonneg _).trans hk1
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hT0 D.L.θ)
    linarith

  have hS : ‖PoleV D w T‖ ≤ ∑ p ∈ D.S T, ∑ k ∈ Krange D.L.θ T, ∑ m ∈ Mrange (Xtr T),
      (|D.v T p| / p * |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m
        + |D.v T p| * (|bcoefP D.L.P D.L.θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by
    unfold PoleV tri
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm => ?_)
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_S D hT2 hp).1
    have hcc : |cc D T k m p| = |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| := by
      unfold cc
      rw [abs_mul, abs_mul, abs_of_nonneg (dco_nonneg _ m)]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hcc]
    have e1 : ‖Hc w (I / (2 * T)) / (p : ℂ)‖ ≤ (CH / T) / p := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH1 (by positivity)
    have e2 : ‖Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖ ≤ (CH / T) / (m * k) := by
      rw [norm_div, norm_mul, Complex.norm_natCast, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hH2 (by positivity)
    have h0 : 0 ≤ |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (dco_nonneg _ m)) (abs_nonneg _)
    calc |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p|
          * ‖Hc w (I / (2 * T)) / (p : ℂ) + Hc w (-I / (2 * T)) / ((m : ℂ) * k)‖
        ≤ |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m * |D.v T p| * ((CH / T) / p + (CH / T) / (m * k)) :=
          mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add e1 e2)) h0
      _ = (|D.v T p| / p * |bcoefP D.L.P D.L.θ T k| * dco (Xtr T) m
            + |D.v T p| * (|bcoefP D.L.P D.L.θ T k| / k) * (dco (Xtr T) m / m)) * (CH / T) := by ring
  rw [SplitAux.triple_two] at hS

  have hl := S1Aux.log_two_Xtr_le hT2
  have hl0 := S1Aux.log_two_Xtr_nonneg hT1
  have hX0 := Xtr_pos hT0
  have hd1 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m ≤ 6 * Xtr T * Real.log T := by
    refine (sum_dco_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hd2 : ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m ≤ 12 * Real.log T ^ 2 := by
    refine (sum_dco_div_le (one_le_Xtr hT1)).trans ?_
    nlinarith
  have hdn1 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m :=
    Finset.sum_nonneg fun m _ => dco_nonneg _ m
  have hdn2 : 0 ≤ ∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m :=
    Finset.sum_nonneg fun m _ => div_nonneg (dco_nonneg _ m) (Nat.cast_nonneg _)
  have hbn1 : 0 ≤ ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| := Finset.sum_nonneg fun k _ => abs_nonneg _
  have hbn2 : 0 ≤ ∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k :=
    Finset.sum_nonneg fun k _ => div_nonneg (abs_nonneg _) (Nat.cast_nonneg _)
  have hA : (∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
      ≤ Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T) :=
    mul_le_mul (mul_le_mul hp1 hk1 hbn1 hCp) hd1 hdn1 (by positivity)
  have hB : (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k)
        * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)
      ≤ (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2) :=
    mul_le_mul (mul_le_mul hp3 hk2 hbn2 (by positivity)) hd2 hdn2 (by positivity)
  have hXe : Xtr T = T ^ (1 / 2 : ℝ) * T := by
    unfold Xtr
    rw [← Real.rpow_add_one hT0.ne']
    norm_num
  have key : (Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T)
      = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := by
    rw [hXe]
    field_simp
  have hsec : T ^ D.h * (Real.log T ^ 2 / T) ≤ 4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) := by
    have h1 : Real.log T ^ 2 / T ≤ 4 := by
      rw [div_le_iff₀ hT0]
      linarith [SplitAux.log_sq_le hT1]
    have h2 : T ^ D.h ≤ T ^ (1 / 2 : ℝ) * T ^ D.L.θ := by
      rw [← Real.rpow_add hT0]
      exact Real.rpow_le_rpow_of_exponent_le hT1 (by linarith [D.L.hθ])
    calc T ^ D.h * (Real.log T ^ 2 / T) ≤ (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * 4 :=
          mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = 4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) := by ring
  have hQ : 0 ≤ CH * Cp * Ck := by positivity
  calc ‖PoleV D w T‖
      ≤ ((∑ p ∈ D.S T, |D.v T p| / p) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k|)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m)
        + (∑ p ∈ D.S T, |D.v T p|) * (∑ k ∈ Krange D.L.θ T, |bcoefP D.L.P D.L.θ T k| / k)
          * (∑ m ∈ Mrange (Xtr T), dco (Xtr T) m / m)) * (CH / T) := hS
    _ ≤ (Cp * (Ck * T ^ D.L.θ) * (6 * Xtr T * Real.log T)
        + (Cp * T ^ D.h) * (Ck * Real.log T) * (12 * Real.log T ^ 2)) * (CH / T) :=
        mul_le_mul_of_nonneg_right (add_le_add hA hB) hCHT
    _ = 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (T ^ D.h * (Real.log T ^ 2 / T)) := key
    _ ≤ 6 * (CH * Cp * Ck) * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ) * Real.log T
        + 12 * (CH * Cp * Ck) * Real.log T * (4 * (T ^ (1 / 2 : ℝ) * T ^ D.L.θ)) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hsec (mul_nonneg (mul_nonneg (by norm_num) hQ) hL0))
    _ = 54 * (CH * Cp * Ck) * T ^ (1/2 + D.L.θ) * Real.log T := by
        rw [Real.rpow_add hT0]
        ring

end ShortRed

namespace NData
variable (D : NData)

theorem reduction_short (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2) :
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) := by
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = (1/2 - D.L.θ) / 8 := ⟨_, rfl⟩
  have hηpos : 0 < η := by rw [hη]; linarith [D.L.hθ, D.L.hθ']
  have hη1 : η < 1 / 4 := by rw [hη]; linarith [D.L.hθ, D.L.hθ']
  have hθh : D.L.θ + D.h < 1 := by
    calc D.L.θ + D.h < 1 / 2 + 1 / 2 := add_lt_add D.L.hθ' hD
      _ = 1 := by norm_num
  have hU5 : 3/4 + (D.L.θ + D.h)/2 - 2 < 1 - η := by
    have h1 : (D.L.θ + D.h) / 2 < 1 := by rw [div_lt_one two_pos]; exact hθh.trans one_lt_two
    generalize (D.L.θ + D.h) / 2 = X at h1 ⊢
    linarith
  obtain ⟨C1, T1, h1⟩ := ShortRed.norm_PoleV_le D w hD
  obtain ⟨C2, T2, h2⟩ := ShortRed.norm_GoffV_le D w hD
  obtain ⟨C3, T3, h3⟩ := ShortRed.norm_J0V_le D w hD
  obtain ⟨C4, T4, h4⟩ := ShortRed.norm_JneV_sub_LsumV_le D w hD
  obtain ⟨C5, T5, h5⟩ := ShortRed.norm_Zp_le D hRH w
  obtain ⟨C6, T6, h6⟩ := ShortRed.norm_ZE_le D hRH w
  obtain ⟨T7, h7⟩ := ShortRed.PsV_eq D w hD
  obtain ⟨T8, h8⟩ := ShortRed.ReflV_eq D w
  obtain ⟨U1, u1⟩ := eventually_rpow_log_le (a := 1/2 + D.L.θ) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 1
  obtain ⟨U2, u2⟩ := eventually_rpow_log_le (a := 1/4) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 3
  obtain ⟨U3, u3⟩ := eventually_rpow_log_le (a := 1/2 + D.L.θ) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 2
  obtain ⟨U4, u4⟩ := eventually_rpow_log_le (a := 7/8 + D.L.θ/4) (c := 1 - η)
    (by rw [hη]; linarith [D.L.hθ, D.L.hθ']) 2
  obtain ⟨U5, u5⟩ := eventually_rpow_log_le (a := 3/4 + (D.L.θ + D.h)/2 - 2) (c := 1 - η) hU5 1
  have ev : ∀ᶠ T in atTop, 2 ≤ T ∧ ‖ShortRed.PoleV D w T‖ ≤ C1 * T ^ (1/2 + D.L.θ) * Real.log T ∧
      ‖ShortRed.GoffV D w T‖ ≤ C2 * T ^ (1/4 : ℝ) * Real.log T ^ 3 ∧
      ‖ShortRed.J0V D w T‖ ≤ C3 * T ^ (1/2 + D.L.θ) * Real.log T ^ 2 ∧
      ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ C4 * T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 ∧
      ‖ShortRed.Zp D w T‖ ≤ C5 * T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T ∧ ‖ShortRed.ZE D w T‖ ≤ C6 ∧
      ShortRed.PsV D w T = ShortRed.ReflV D w T + D.Forw w T ∧
      ShortRed.ReflV D w T = ShortRed.J0V D w T + ShortRed.JneV D w T ∧
      T ^ (1/2 + D.L.θ) * Real.log T ^ 1 ≤ T ^ (1 - η) ∧ T ^ (1/4 : ℝ) * Real.log T ^ 3 ≤ T ^ (1 - η) ∧
      T ^ (1/2 + D.L.θ) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧ T ^ (7/8 + D.L.θ/4) * Real.log T ^ 2 ≤ T ^ (1 - η) ∧
      T ^ (3/4 + (D.L.θ + D.h)/2 - 2) * Real.log T ^ 1 ≤ T ^ (1 - η) := by
    refine (eventually_ge_atTop 2).and ?_
    refine (eventually_atTop.mpr ⟨T1, h1⟩).and ?_
    refine (eventually_atTop.mpr ⟨T2, h2⟩).and ?_
    refine (eventually_atTop.mpr ⟨T3, h3⟩).and ?_
    refine (eventually_atTop.mpr ⟨T4, h4⟩).and ?_
    refine (eventually_atTop.mpr ⟨T5, h5⟩).and ?_
    refine (eventually_atTop.mpr ⟨T6, h6⟩).and ?_
    refine (eventually_atTop.mpr ⟨T7, h7⟩).and ?_
    refine (eventually_atTop.mpr ⟨T8, h8⟩).and ?_
    refine (eventually_atTop.mpr ⟨U1, u1⟩).and ?_
    refine (eventually_atTop.mpr ⟨U2, u2⟩).and ?_
    refine (eventually_atTop.mpr ⟨U3, u3⟩).and ?_
    refine (eventually_atTop.mpr ⟨U4, u4⟩).and ?_
    exact eventually_atTop.mpr ⟨U5, u5⟩
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp ev
  refine ⟨|C1| + |C2| + |C3| + |C4| + |C5| + |C6|, η, T₀, hηpos, fun T hT => ?_⟩
  obtain ⟨hT2, e1, e2, e3, e4, e5, e6, q7, q8, v1, v2, v3, v4, v5⟩ := hT₀ T hT
  have hT0 : 0 < T := by linarith
  have hL : 0 ≤ Real.log T := Real.log_nonneg (by linarith)
  have hR : 1 ≤ T ^ (1 - η) := Real.one_le_rpow (by linarith) (by linarith)
  rw [pow_one] at v1 v5
  have hid : D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T) =
      -ShortRed.PoleV D w T - ShortRed.GoffV D w T + ShortRed.J0V D w T
        + (ShortRed.JneV D w T - ShortRed.LsumV D w T) + ShortRed.Zp D w T + ShortRed.ZE D w T := by
    rw [ShortRed.ZV_split D hRH w hT2, ShortRed.ZD_eq D hRH w hT2, q7, ShortRed.GamV_eq D w hT2, q8,
      ← ShortRed.LsumV_eq_LinVp D w hT2]
    ring
  rw [hid]
  refine (norm_six_le _ _ _ _ _ _).trans ?_
  have b1 : ‖ShortRed.PoleV D w T‖ ≤ |C1| * T ^ (1 - η) := by
    rw [mul_assoc] at e1; exact e1.trans (mul_le_abs_mul (by positivity) v1)
  have b2 : ‖ShortRed.GoffV D w T‖ ≤ |C2| * T ^ (1 - η) := by
    rw [mul_assoc] at e2; exact e2.trans (mul_le_abs_mul (by positivity) v2)
  have b3 : ‖ShortRed.J0V D w T‖ ≤ |C3| * T ^ (1 - η) := by
    rw [mul_assoc] at e3; exact e3.trans (mul_le_abs_mul (by positivity) v3)
  have b4 : ‖ShortRed.JneV D w T - ShortRed.LsumV D w T‖ ≤ |C4| * T ^ (1 - η) := by
    rw [mul_assoc] at e4; exact e4.trans (mul_le_abs_mul (by positivity) v4)
  have b5 : ‖ShortRed.Zp D w T‖ ≤ |C5| * T ^ (1 - η) := by
    rw [mul_assoc] at e5; exact e5.trans (mul_le_abs_mul (by positivity) v5)
  have b6 : ‖ShortRed.ZE D w T‖ ≤ |C6| * T ^ (1 - η) := by
    refine e6.trans ((le_abs_self C6).trans ?_)
    exact le_mul_of_one_le_right (abs_nonneg _) hR
  have hsum : (|C1| + |C2| + |C3| + |C4| + |C5| + |C6|) * T ^ (1 - η) = |C1| * T ^ (1 - η) +
      |C2| * T ^ (1 - η) + |C3| * T ^ (1 - η) + |C4| * T ^ (1 - η) + |C5| * T ^ (1 - η) +
      |C6| * T ^ (1 - η) := by ring
  rw [hsum]
  linarith

end NData

end Distinct67.WPD
end
end Src_Distinct67_WPD_Short_Reduction

section Src_Distinct67_WPD_Short_Main

namespace Distinct67.WPD.NData

example : ∀ (D : NData) (hRH : RiemannHypothesis) (w : BHB.Weight) (hD : D.h < 1 / 2),
    ∃ C η T₀ : ℝ, 0 < η ∧ ∀ T ≥ T₀,
      ‖D.ZV w T - (D.LinVp w T - D.Gdiag w T + D.Forw w T)‖ ≤ C * T ^ (1 - η) :=
  fun D => reduction_short D

example : ∀ (D : NData) (w : BHB.Weight) {T : ℝ} (hT : 1 < T), D.LinVp w T = D.LinV w T :=
  fun D => LinVp_eq_LinV D

example : ∀ (D : NData) (w : BHB.Weight) (hD : D.h < 1 / 2),
    ∃ C T₀ : ℝ, ∀ T ≥ T₀, ‖D.LinV w T - D.MainV w T‖ ≤ C * T :=
  fun D => dev_short D

end Distinct67.WPD.NData
end Src_Distinct67_WPD_Short_Main

section Src_Distinct67_WPD_LongRed_Rows

noncomputable section
open Filter Complex
open scoped BigOperators ArithmeticFunction Real

namespace Distinct67.WPD
open LowBand BHB BHB.Red

def sumRowsG (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (row : ℕ → ℕ → ℂ) : ℂ :=
  ∑ k ∈ Krange y T, ∑ n ∈ S, ((PrincipalBand.mollifier F (Real.log T) k * c n : ℝ) : ℂ) * row k n

def recipRow (w : BHB.Weight) (T : ℝ) (k n : ℕ) : ℂ :=
  ((T : ℂ) * w.k 0) * (((∑ m ∈ Mrange (Xtr T),
    if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0) / n : ℝ) : ℂ)

def Fm (L : LowBand.Data) (t : ℝ) : ℝ := L.P (1 - t / L.θ)

theorem bcoefP_eq_mollifier (L : LowBand.Data) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : 1 ≤ k) :
    bcoefP L.P L.θ T k = PrincipalBand.mollifier (Fm L) (Real.log T) k := by
  have hk₁ : (0:ℝ) < k := by exact_mod_cast hk
  have ht₀ : 0 < T := by linarith
  have ht : Real.log T ≠ 0 := (Real.log_pos hT).ne'
  have hθ : L.θ ≠ 0 := L.hθ.ne'
  have hid : Real.log (ymol L.θ T / k) / Real.log (ymol L.θ T) = 1 - Real.log k / Real.log T / L.θ := by
    rw [ymol, Real.log_div (Real.rpow_pos_of_pos ht₀ _).ne' hk₁.ne', Real.log_rpow ht₀]
    field_simp
  rw [PrincipalBand.mollifier, bcoefP, hid, Fm]

namespace L1

theorem Fm_bound (D : NData) : ∀ u ∈ Set.Icc 0 D.L.θ, |Fm D.L u| ≤ 1 := by
  intro u hu
  have hθ := D.L.hθ
  apply D.hPb
  constructor
  · have : u / D.L.θ ≤ 1 := (div_le_one hθ).mpr hu.2
    linarith
  · have : 0 ≤ u / D.L.θ := div_nonneg hu.1 hθ.le
    linarith

theorem abs_mollifier_le (D : NData) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) :
    |PrincipalBand.mollifier (Fm D.L) (Real.log T) k| ≤ 1 := by
  have hT₀ : 0 < T := by linarith
  have hL := Real.log_pos hT
  obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp hk
  have hk₀ : (0:ℝ) < k := by exact_mod_cast hk₁
  have hkT : (k:ℝ) ≤ T ^ D.L.θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp hk₂
    rwa [ymol] at h
  have h₀ : 0 ≤ Real.log k / Real.log T := div_nonneg (Real.log_natCast_nonneg k) hL.le
  have h₁ : Real.log k / Real.log T ≤ D.L.θ := by
    rw [div_le_iff₀ hL]
    have h := Real.log_le_log hk₀ hkT
    rw [Real.log_rpow hT₀] at h
    linarith
  rw [PrincipalBand.mollifier, abs_mul]
  exact mul_le_one₀ (by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n:=k)) (abs_nonneg _)
    (Fm_bound D _ ⟨h₀, h₁⟩)

theorem abs_bcoef_le (D : NData) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ Krange D.L.θ T) :
    |bcoefP D.L.P D.L.θ T k| ≤ 1 := by
  rw [bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1]
  exact abs_mollifier_le D hT hk

theorem sumRowsG_add (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n + r₂ k n) = sumRowsG F T y S c r₁ + sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_add, Finset.sum_add_distrib]

theorem sumRowsG_sub (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r₁ r₂ : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => r₁ k n - r₂ k n) = sumRowsG F T y S c r₁ - sumRowsG F T y S c r₂ := by
  simp only [sumRowsG, mul_sub, Finset.sum_sub_distrib]

theorem sumRowsG_neg (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) (r : ℕ → ℕ → ℂ) :
    sumRowsG F T y S c (fun k n => -r k n) = -sumRowsG F T y S c r := by
  simp only [sumRowsG, mul_neg, Finset.sum_neg_distrib]

theorem sumRowsG_congr (F : ℝ → ℝ) (T y : ℝ) (S : Finset ℕ) (c : ℕ → ℝ) {r₁ r₂ : ℕ → ℕ → ℂ}
    (h : ∀ k ∈ Krange y T, ∀ n ∈ S, r₁ k n = r₂ k n) :
    sumRowsG F T y S c r₁ = sumRowsG F T y S c r₂ :=
  Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => by rw [h k hk n hn]

theorem norm_sumRowsG_le (D : NData) {T : ℝ} (hT : 2 ≤ T) (r : ℕ → ℕ → ℂ) {g : ℕ → ℕ → ℝ}
    (hr : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ g k n) :
    ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) r‖ ≤ D.M * ∑ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, g k n := by
  have hT₁ : 1 < T := by linarith
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk => ?_)
  rw [Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hm := abs_mollifier_le D hT₁ hk
  have hv := D.hM.2 T hT n
  have hc : |PrincipalBand.mollifier (Fm D.L) (Real.log T) k| * |D.v T n| ≤ D.M :=
    (mul_le_mul hm hv (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  exact mul_le_mul hc (hr k hk n hn) (norm_nonneg _) D.hM.1

theorem sum_inv_S_le (D : NData) {T : ℝ} (hT : 2 ≤ T) :
    ∑ n ∈ D.S T, (1:ℝ) / n ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by
  have hS : D.S T ⊆ Finset.Icc 1 ⌊T ^ D.h⌋₊ := by
    have h := D.hS T hT
    simpa only [Krange, ymol] using h
  exact (Finset.sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)).trans
    (BHB.Arith.sum_Icc_one_div_le_one_add_log _)

theorem card_Krange_le {θ T : ℝ} (hT : 0 < T) : ((Krange θ T).card : ℝ) ≤ T ^ θ := by
  simp only [Krange, ymol, Nat.card_Icc, Nat.add_sub_cancel]
  exact Nat.floor_le (Real.rpow_pos_of_pos hT _).le

theorem n_le_rpow (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : (n:ℝ) ≤ T ^ D.h := by
  have h := (Finset.mem_Icc.mp (D.hS T hT hn)).2
  have h' := (Nat.le_floor_iff (by unfold ymol; positivity)).mp h
  rwa [ymol] at h'

theorem one_le_n (D : NData) {T : ℝ} (hT : 2 ≤ T) {n : ℕ} (hn : n ∈ D.S T) : 1 ≤ n :=
  (Finset.mem_Icc.mp (D.hS T hT hn)).1

theorem k_lt_n {θ T : ℝ} (hT : 0 < T) {k n : ℕ} (hk : k ∈ Krange θ T) (hn : T ^ θ < (n:ℝ)) : k < n := by
  have hkT : (k:ℝ) ≤ T ^ θ := by
    have h := (Nat.le_floor_iff (by unfold ymol; positivity)).mp (Finset.mem_Icc.mp hk).2
    rwa [ymol] at h
  exact_mod_cast hkT.trans_lt hn

theorem log_floor_le (D : NData) {T : ℝ} (hT : 1 ≤ T) (hL : 1 ≤ Real.log T) :
    1 + Real.log ⌊T ^ D.h⌋₊ ≤ 2 * Real.log T := by
  have hT₀ : 0 < T := by linarith
  have hMT : (⌊T ^ D.h⌋₊ : ℝ) ≤ T := (Nat.floor_le (Real.rpow_pos_of_pos hT₀ _).le).trans
    ((Real.rpow_le_rpow_of_exponent_le hT D.hh₁.le).trans_eq (Real.rpow_one T))
  by_cases hm : ⌊T ^ D.h⌋₊ = 0
  · rw [hm, Nat.cast_zero, Real.log_zero]; linarith
  · have := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hm) hMT
    linarith

theorem band_boundG (D : NData) {T B : ℝ} (hT : 2 ≤ T) (hB : 0 ≤ B) (r : ℕ → ℕ → ℂ)
    (hr : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T, ‖r k n‖ ≤ B / n) :
    ‖sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) r‖ ≤ T ^ D.L.θ * D.M * B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
  have hT₀ : 0 < T := by linarith
  apply (norm_sumRowsG_le D hT r hr).trans
  have hin : ∀ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, B / (n:ℝ) ≤ B * (1 + Real.log ⌊T ^ D.h⌋₊) := by
    intro k _
    simp_rw [div_eq_mul_one_div B]
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_inv_S_le D hT) hB
  have hlog : 0 ≤ 1 + Real.log ⌊T ^ D.h⌋₊ := by positivity [Real.log_natCast_nonneg ⌊T ^ D.h⌋₊]
  calc D.M * ∑ k ∈ Krange D.L.θ T, ∑ n ∈ D.S T, B / (n:ℝ)
      ≤ D.M * ∑ _k ∈ Krange D.L.θ T, B * (1 + Real.log ⌊T ^ D.h⌋₊) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hin) D.hM.1
    _ = D.M * ((Krange D.L.θ T).card * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ D.M * (T ^ D.L.θ * (B * (1 + Real.log ⌊T ^ D.h⌋₊))) := by
        gcongr
        · exact D.hM.1
        · exact card_Krange_le hT₀
    _ = _ := by ring

theorem sumRowsG_recip (w : BHB.Weight) {T : ℝ} (hT : 1 < T) (D : NData) :
    sumRowsG (Fm D.L) T D.L.θ (D.S T) (D.v T) (recipRow w T) = D.Forw w T := by
  let A : ℂ := (T : ℂ) * w.k 0
  let f : ℕ → ℕ → ℕ → ℝ := fun k m n => if m * k ∣ n then dco (Xtr T) m * Λ (n / (m * k)) else 0
  have hterm : ∀ k ∈ Krange D.L.θ T, ∀ n ∈ D.S T,
      ((PrincipalBand.mollifier (Fm D.L) (Real.log T) k * D.v T n : ℝ) : ℂ) * recipRow w T k n =
        A * ((D.v T n / n * ∑ m ∈ Mrange (Xtr T),
          (if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0) : ℝ) : ℂ) := by
    intro k hk n _
    have hb := bcoefP_eq_mollifier D.L hT (Finset.mem_Icc.mp hk).1
    have hs : (∑ m ∈ Mrange (Xtr T),
        (if m * k ∣ n then bcoefP D.L.P D.L.θ T k * dco (Xtr T) m * Λ (n / (m * k)) else 0)) =
        bcoefP D.L.P D.L.θ T k * ∑ m ∈ Mrange (Xtr T), f k m n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f]
      split_ifs <;> ring
    rw [hs, ← hb]
    unfold recipRow
    simp only [f]
    push_cast
    ring
  unfold NData.Forw
  rw [sumRowsG, Finset.sum_congr rfl fun k hk => Finset.sum_congr rfl fun n hn => hterm k hk n hn]
  simp_rw [← Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  unfold forwCoef
  push_cast
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]

end L1

end Distinct67.WPD
end
end Src_Distinct67_WPD_LongRed_Rows
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
