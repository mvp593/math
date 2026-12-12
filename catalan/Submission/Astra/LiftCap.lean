/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.All
import Submission.Astra.LiftSqP0
import Submission.Astra.LiftSqN0
import Submission.Astra.LiftSqP1
import Submission.Astra.LiftSqN1
set_option maxRecDepth 100000
set_option Elab.async false
set_option maxHeartbeats 2400000
namespace Astra.Lift
open CatalanMeasure.GenD.Signed.RouteI.RowCert

open CatalanMeasure.GenD.Signed.RouteI.FreeRowCap0
open CatalanMeasure.GenD.Signed.RouteI.MarkedPilot
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
open CatalanMeasure.GenD.Signed.RouteI.CapFields
open CatalanMeasure.GenD.Signed.RouteI.CapFields.CapSource
open CatalanMeasure.GenD.Signed.RouteI.CapSourceData
open CatalanMeasure.Signed.ChebSquare
open CatalanMeasure.GenD.Signed.Davis.CircleCheb
open Set
open CatalanMeasure.GenD.Signed.RouteI.RowCertMoved

open CatalanMeasure.GenD.Signed.RouteI.OrdHf

noncomputable def liftP0 : RowCertMv Sign.pos (Ioo (0 : ℝ) 1) ((-2579740254 / 1000000000 - 6497 / 100000000) : ℝ) (fun t => hMov0 (sgOf Sign.pos * t) + mv (sgOf Sign.pos * t)) where
  dP := dPc
  hdP := by norm_num [dPc]
  hdom := fun t ht => ⟨ht.1, ht.2.le⟩
  cr := 1
  hcr := by norm_num
  wl := 0
  Go := GoP
  Gs := GsP
  Gq := GqP
  Gc := GcP
  qR := qRP
  qO := qOP
  q0 := qC0P
  qC := qCTP
  LF := LFP
  LT := LTP
  cD := cDP
  cF := cFP
  cT := cTP
  cl := clP
  cH := addZ cHP0 dbP
  r := Astra.Lift.rMP0
  q := Astra.Lift.qMP0
  K := 167
  m := 16383
  lgs := 15
  lgq := 14
  c := Astra.Lift.cMP0
  Lq := (-21776484962337950565 / 73786976294838206464)
  eD := (12441036745 / 1125899906842624)
  eF := 9 / 10 ^ 10
  eT := 1 / 10 ^ 10
  eR := (7 / 125000000)
  eA := (3 / 1000000000)
  eE := (9783 / 5000000000)
  eH := 161 / ((dPc : ℕ) : ℝ) + 65 / ((dPc : ℕ) : ℝ)
  bindO := fun F => by
    have := bind_two_pos gasPos_ev sOP cnOP F
    simpa [sgOf, GoP] using this
  bindQ := fun F => by
    have := bind_chain_neg gasNeg_ev sQP cnQP F
    simpa [sgOf, opp, GqP] using this
  bindC := fun F => by
    have := bind_chain_pos col_ev sCP cnCP F
    simpa [sgOf, GcP] using this
  keyO := keyB_real kOP
  keyQ := keyB_real kQP
  posS := posB_real pSP
  chkR := chkRP
  chkO := chkOP
  chkC := chkCP
  hLq := hLqP
  hRf := hRf_pos (fun F => by simpa [sgOf, GoP] using bind_two_pos gasPos_ev sOP cnOP F) (keyB_real kOP)
  hLog := hLogP
  hRad := fun t ht => (hRadP t ht).trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eRP0
    push_cast at e ⊢
    linarith)
  hDir := hDirFP
  hF := hFP
  hT := hTP
  hH := hHP0.add changeP
  hAux := auxP_le.trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eAP0
    push_cast at e
    linarith)
  hE := by
    simp only [if_true]
    refine eref_cap.trans ?_
    have e := (Rat.cast_le (K := ℝ)).2 eEP0
    push_cast at e
    linarith
  hs := Astra.Lift.sLenP0
  hq := Astra.Lift.qLenP0
  hgs := by norm_num
  hgq := by norm_num
  hK := Astra.Lift.sqP0
  hb := Astra.Lift.sqbP0
  hc := Astra.Lift.sqcP0
  hfin := by
    obtain ⟨e1, e2⟩ := Astra.Lift.sqrP0
    rw [e1, e2]
    norm_num [Astra.Lift.cMP0, dPc, kappa]


noncomputable def liftN0 : RowCertMv Sign.neg (Ioc (0 : ℝ) 1) ((-2579740254 / 1000000000 - 6497 / 100000000) : ℝ) (fun t => hMov0 (sgOf Sign.neg * t) + mv (sgOf Sign.neg * t)) where
  dP := dPc
  hdP := by norm_num [dPc]
  hdom := fun t ht => ht
  cr := 2
  hcr := by norm_num
  wl := 0
  Go := GoN
  Gs := GsN
  Gq := GqN
  Gc := GcN
  qR := qRN
  qO := qON
  q0 := qC0N
  qC := qCTN
  LF := LFN
  LT := LTN
  cD := cDN
  cF := cFN
  cT := cTN
  cl := clN
  cH := addZ cHN0 dbN
  r := Astra.Lift.rMN0
  q := Astra.Lift.qMN0
  K := 167
  m := 16383
  lgs := 15
  lgq := 14
  c := Astra.Lift.cMN0
  Lq := (-233412854896680293853 / 590295810358705651712)
  eD := (12903603511 / 1125899906842624)
  eF := 9 / 10 ^ 10
  eT := 1 / 10 ^ 10
  eR := (19 / 10000000)
  eA := (9 / 1000000000)
  eE := (0 / 1)
  eH := 161 / ((dPc : ℕ) : ℝ) + 65 / ((dPc : ℕ) : ℝ)
  bindO := fun F => by
    have := bind_two_neg gasNeg_ev sON cnON F
    simpa [sgOf, GoN] using this
  bindQ := fun F => by
    have := bind_chain_pos gasPos_ev sQN cnQN F
    simpa [sgOf, opp, GqN] using this
  bindC := fun F => by
    have := bind_chain_neg col_ev sCN cnCN F
    simpa [sgOf, GcN] using this
  keyO := keyB_real kON
  keyQ := keyB_real kQN
  posS := posB_real pSN
  chkR := chkRN
  chkO := chkON
  chkC := chkCN
  hLq := hLqN
  hRf := hRf_neg _
  hLog := hLogN
  hRad := fun t ht => (hRadN t ht).trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eRN0
    push_cast at e ⊢
    linarith)
  hDir := hDirFN
  hF := hFN
  hT := hTN
  hH := hHN0.add changeN
  hAux := auxN_le.trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eAN0
    push_cast at e
    linarith)
  hE := by
    simp
  hs := Astra.Lift.sLenN0
  hq := Astra.Lift.qLenN0
  hgs := by norm_num
  hgq := by norm_num
  hK := Astra.Lift.sqN0
  hb := Astra.Lift.sqbN0
  hc := Astra.Lift.sqcN0
  hfin := by
    obtain ⟨e1, e2⟩ := Astra.Lift.sqrN0
    rw [e1, e2]
    norm_num [Astra.Lift.cMN0, dPc, kappa]

theorem free0 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    (hMov0 x + mv x) ≤ (-2579740254 / 1000000000 - 6497 / 100000000 : ℝ) :=
  movedRowCap_of_checks (fun x => hMov0 x + mv x) liftP0 liftN0
#print axioms free0

noncomputable def liftP1 : RowCertMv Sign.pos (Ioo (0 : ℝ) 1) ((-2574009165 / 1000000000 - 6497 / 100000000) : ℝ) (fun t => hMov1 (sgOf Sign.pos * t) + mv (sgOf Sign.pos * t)) where
  dP := dPc
  hdP := by norm_num [dPc]
  hdom := fun t ht => ⟨ht.1, ht.2.le⟩
  cr := 1
  hcr := by norm_num
  wl := 0
  Go := GoP
  Gs := GsP
  Gq := GqP
  Gc := GcP
  qR := qRP
  qO := qOP
  q0 := qC0P
  qC := qCTP
  LF := LFP
  LT := LTP
  cD := cDP
  cF := cFP
  cT := cTP
  cl := clP
  cH := addZ cHP1 dbP
  r := Astra.Lift.rMP1
  q := Astra.Lift.qMP1
  K := 167
  m := 16383
  lgs := 15
  lgq := 14
  c := Astra.Lift.cMP1
  Lq := (-21776484962337950565 / 73786976294838206464)
  eD := (12441036745 / 1125899906842624)
  eF := 9 / 10 ^ 10
  eT := 1 / 10 ^ 10
  eR := (7 / 125000000)
  eA := (3 / 1000000000)
  eE := (9783 / 5000000000)
  eH := 161 / ((dPc : ℕ) : ℝ) + 65 / ((dPc : ℕ) : ℝ)
  bindO := fun F => by
    have := bind_two_pos gasPos_ev sOP cnOP F
    simpa [sgOf, GoP] using this
  bindQ := fun F => by
    have := bind_chain_neg gasNeg_ev sQP cnQP F
    simpa [sgOf, opp, GqP] using this
  bindC := fun F => by
    have := bind_chain_pos col_ev sCP cnCP F
    simpa [sgOf, GcP] using this
  keyO := keyB_real kOP
  keyQ := keyB_real kQP
  posS := posB_real pSP
  chkR := chkRP
  chkO := chkOP
  chkC := chkCP
  hLq := hLqP
  hRf := hRf_pos (fun F => by simpa [sgOf, GoP] using bind_two_pos gasPos_ev sOP cnOP F) (keyB_real kOP)
  hLog := hLogP
  hRad := fun t ht => (hRadP t ht).trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eRP1
    push_cast at e ⊢
    linarith)
  hDir := hDirFP
  hF := hFP
  hT := hTP
  hH := hHP1.add changeP
  hAux := auxP_le.trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eAP1
    push_cast at e
    linarith)
  hE := by
    simp only [if_true]
    refine eref_cap.trans ?_
    have e := (Rat.cast_le (K := ℝ)).2 eEP1
    push_cast at e
    linarith
  hs := Astra.Lift.sLenP1
  hq := Astra.Lift.qLenP1
  hgs := by norm_num
  hgq := by norm_num
  hK := Astra.Lift.sqP1
  hb := Astra.Lift.sqbP1
  hc := Astra.Lift.sqcP1
  hfin := by
    obtain ⟨e1, e2⟩ := Astra.Lift.sqrP1
    rw [e1, e2]
    norm_num [Astra.Lift.cMP1, dPc, kappa]


noncomputable def liftN1 : RowCertMv Sign.neg (Ioc (0 : ℝ) 1) ((-2574009165 / 1000000000 - 6497 / 100000000) : ℝ) (fun t => hMov1 (sgOf Sign.neg * t) + mv (sgOf Sign.neg * t)) where
  dP := dPc
  hdP := by norm_num [dPc]
  hdom := fun t ht => ht
  cr := 2
  hcr := by norm_num
  wl := 0
  Go := GoN
  Gs := GsN
  Gq := GqN
  Gc := GcN
  qR := qRN
  qO := qON
  q0 := qC0N
  qC := qCTN
  LF := LFN
  LT := LTN
  cD := cDN
  cF := cFN
  cT := cTN
  cl := clN
  cH := addZ cHN1 dbN
  r := Astra.Lift.rMN1
  q := Astra.Lift.qMN1
  K := 167
  m := 16383
  lgs := 15
  lgq := 14
  c := Astra.Lift.cMN1
  Lq := (-233412854896680293853 / 590295810358705651712)
  eD := (12903603511 / 1125899906842624)
  eF := 9 / 10 ^ 10
  eT := 1 / 10 ^ 10
  eR := (19 / 10000000)
  eA := (9 / 1000000000)
  eE := (0 / 1)
  eH := 161 / ((dPc : ℕ) : ℝ) + 65 / ((dPc : ℕ) : ℝ)
  bindO := fun F => by
    have := bind_two_neg gasNeg_ev sON cnON F
    simpa [sgOf, GoN] using this
  bindQ := fun F => by
    have := bind_chain_pos gasPos_ev sQN cnQN F
    simpa [sgOf, opp, GqN] using this
  bindC := fun F => by
    have := bind_chain_neg col_ev sCN cnCN F
    simpa [sgOf, GcN] using this
  keyO := keyB_real kON
  keyQ := keyB_real kQN
  posS := posB_real pSN
  chkR := chkRN
  chkO := chkON
  chkC := chkCN
  hLq := hLqN
  hRf := hRf_neg _
  hLog := hLogN
  hRad := fun t ht => (hRadN t ht).trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eRN1
    push_cast at e ⊢
    linarith)
  hDir := hDirFN
  hF := hFN
  hT := hTN
  hH := hHN1.add changeN
  hAux := auxN_le.trans (by
    have e := (Rat.cast_le (K := ℝ)).2 eAN1
    push_cast at e
    linarith)
  hE := by
    simp
  hs := Astra.Lift.sLenN1
  hq := Astra.Lift.qLenN1
  hgs := by norm_num
  hgq := by norm_num
  hK := Astra.Lift.sqN1
  hb := Astra.Lift.sqbN1
  hc := Astra.Lift.sqcN1
  hfin := by
    obtain ⟨e1, e2⟩ := Astra.Lift.sqrN1
    rw [e1, e2]
    norm_num [Astra.Lift.cMN1, dPc, kappa]

theorem free1 : ∀ x ∈ CapSource.rowDom, capSource.freeRow Trunc.exact 0 x +
    (hMov1 x + mv x) ≤ (-2574009165 / 1000000000 - 6497 / 100000000 : ℝ) :=
  movedRowCap_of_checks (fun x => hMov1 x + mv x) liftP1 liftN1
#print axioms free1
end Astra.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
