/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasEnergy
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.RadP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.RadN
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CompPlP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CompPlN
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CompPxP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CompReflP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertAqP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertAqN
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertPairPP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertPairNN
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertPairCC
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertPairPN
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertPairPD
public import Submission.CatalanMeasure.GenD.Signed.RouteI.GasCert.CertPairND

@[expose] public section

/-!
# Kernel checks of the gas energies of `capSource`

The heavy kernel checks live in `GasCert/` (per-slab literal equalities and
per-component `ballBox`/`pairBox` decides) so that no single file elaborates
past the verifier memory cap; this file only reassembles them.
-/

namespace CatalanMeasure.GenD.Signed.RouteI.GasEnergy

open CatalanMeasure.GenD.Signed.RouteI.CapSourceData

theorem pts_okP : ptsPos.all (fun u => ptOK u.1.natAbs) = true := by decide +kernel
theorem pts_okN : ptsNeg.all (fun u => ptOK u.1.natAbs) = true := by decide +kernel
theorem tv_up302 : tvD Up * (PN * 12 ^ 305) < 2 ^ DW := by decide +kernel
theorem tv_un302 : tvD Un * (PN * 12 ^ 305) < 2 ^ DW := by decide +kernel

theorem tv_bd : tvOf (ptsOf LPq) ≤ 8175 * 2 ^ 72 ∧ tvOf (ptsOf LNq) ≤ 2069544 * 2 ^ 72 ∧
    tvOf (ptsOf LCq) ≤ 5402 * 2 ^ 72 ∧ tvOf (ptsOf LDq) ≤ 5402 * 2 ^ 72 := by decide +kernel
theorem lens : gasPosT.length = 427 ∧ gasNegT.length = 277 ∧ col0.length = 628 := by decide +kernel
theorem sums_eq : PsumZ paT = sumP paT ∧ PsumZ naT = sumP naT := by decide +kernel
theorem box_scal : qBox (sumP gasPosT) (sumP row0) 63489562168082 = true ∧
    qBox (sumP gasNegT) (sumP row0) 36510437831917 = true ∧
    qBox cPn (sumP row0) 36510437831917 = true ∧
    qBox cNn (58 * sumP row0) 54868872512909 = true ∧
    qBox (cPn ^ 2 * SminZ paT) (cPd ^ 2 * 10 ^ 17) 6880564215755 = true ∧
    qBox (cNn ^ 2 * SmaxZ naT) (cNd ^ 2 * 10 ^ 17) 43657136919364 = true ∧
    qBox (cNn * SlinZ naT) (cNd * 10 ^ 17) 53351287497253 = true ∧
    qBox L2c (2 ^ 96) 69314718055994 = true := by decide +kernel
theorem box_tail : ballBox tailB 1 1 52250827 2 = true ∧ 0 < (Bl.sub (Bl.ofZ 1) qB).1 ∧
    2 * (Bl.sub (Bl.ofZ 1) qB).2 ≤ (Bl.sub (Bl.ofZ 1) qB).1.toNat := by decide +kernel


theorem ballBox_mono {b : Bl} {n d c e e' : ℤ} (h : ballBox b n d c e = true) (he : e ≤ e') :
    ballBox b n d c e' = true := by
  unfold ballBox at h ⊢
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h ⊢
  refine ⟨h.1, h.2.trans ?_⟩
  have hd : (0:ℤ) ≤ d * ((PN : ℤ)) := by
    have hPN : (0:ℤ) < (PN : ℤ) := by exact_mod_cast PN_pos
    have hd0 : (0:ℤ) < d := h.1
    positivity
  have hmul := mul_le_mul_of_nonneg_right he hd
  calc _ ≤ e * d * (PN : ℤ) := le_rfl
    _ ≤ e' * d * (PN : ℤ) := by
        rw [mul_assoc, mul_assoc]
        exact hmul

set_option maxRecDepth 100000 in
theorem box_pos : boxPos (-853339519112) (-39541675682036) 23239019394290 (-3944317782559) 12610 = true := by
  simp only [boxPos, Bool.and_eq_true]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [RadP]; decide +kernel
  · exact ballBox_mono CompPlP (by norm_num)
  · exact ballBox_mono CompReflP (by norm_num)
  · exact CompPxP
  · exact ballBox_mono aqP_cert (by norm_num)

set_option maxRecDepth 100000 in
theorem box_neg : boxNeg 1357201154218 29512640381580 (-5869925662132) 10 = true := by
  simp only [boxNeg, Bool.and_eq_true]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [RadN]; decide +kernel
  · exact ballBox_mono CompPlN (by norm_num)
  · exact ballBox_mono aqN_cert (by norm_num)

theorem box_PP : pairBox rPP (qZ ptsPos ptsPos) 1 (-38127071184047) 22 = true := pairPP_cert
theorem box_NN : pairBox rNN (qZ ptsNeg ptsNeg) 1 (-5279775554619) 12 = true := pairNN_cert
theorem box_CC : pairBox rCC (qZ ptsC ptsC) 1 (-147373193059940) 26 = true := pairCC_cert
theorem box_PN : pairBox rPN (qZ ptsPos ptsNeg) 1 40455650519263 2 = true := pairPN_cert
theorem box_PD : pairBox rPD (qZ ptsPos ptsDl) 2 (-5925935229336) 6 = true := pairPD_cert
theorem box_ND : pairBox rND (qZ ptsNeg ptsDl) 2 51466727869199 1 = true := pairND_cert

end CatalanMeasure.GenD.Signed.RouteI.GasEnergy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
