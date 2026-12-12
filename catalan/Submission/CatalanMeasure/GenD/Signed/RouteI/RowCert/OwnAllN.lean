/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnFinN
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.DirVN
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnN0
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnN1
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnN2
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnN3

@[expose] public section

set_option Elab.async false
set_option maxRecDepth 100000
set_option autoImplicit false

namespace CatalanMeasure.GenD.Signed.RouteI.RowCert

open CatalanMeasure.GenD.Signed.RouteI.FreeRowCap0
open CatalanMeasure.GenD.Signed.RouteI.MarkedPilot
open CatalanMeasure.GenD.Signed.RouteI.MarkedSourceTail
open CatalanMeasure.GenD.Signed.RouteI.CapFields
open CatalanMeasure.GenD.Signed.RouteI.CapFields.CapSource
open CatalanMeasure.GenD.Signed.RouteI.CapSourceData
open CatalanMeasure.Signed.ChebSquare
open CatalanMeasure.GenD.Signed.Davis.CircleCheb
open Set

def EAllN : List Ent := ((EMM0 ++ EMM1))
theorem esumN : (EAllN.map fun e => |e.1|).sum ≤ 3900838476838327919823493073245331380935 := by
  decide +kernel -- kcost: 277 absolute values
theorem alenN : AoN.length ≤ 277 := by
  decide +kernel -- kcost: one filter of 1626
theorem preN : OwnPre pOwN qLN DzoN e1N e2N dlN ggN AoN EAllN accN9 := by
  have h0 : OwnPre (pO DoN BoN CoN 64 128 6 7) qLN DzoN e1N e2N dlN ggN (AoN.take 0) [] 0 := OwnPre.base _ _ _ _ _ _ _ _
  have h1 : OwnPre (pO DoN BoN CoN 64 128 6 7) qLN DzoN e1N e2N dlN ggN (AoN.take 140) ([] ++ EMM0) accN4 := OwnPre.step (a := 0) (n := 140) h0 ownNM0
  have h2 : OwnPre (pO DoN BoN CoN 64 128 6 7) qLN DzoN e1N e2N dlN ggN (AoN.take 277) (([] ++ EMM0) ++ EMM1) accN9 := OwnPre.step (a := 140) (n := 137) h1 ownNM1
  rw [List.take_of_length_le alenN] at h2
  exact h2
theorem hDirFN : Close dPc (fun t => pint (GoN.map segR) fun y => Real.log |t - YCell.physX y|) cDN (12903603511 / 1125899906842624) :=
  hDirN preN esumN hVN

end CatalanMeasure.GenD.Signed.RouteI.RowCert
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
