/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnFinP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.DirVP
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP0
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP1
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP2
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP3
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP4
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP5
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP6
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP7
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP8
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP9
public import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.OwnP10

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

def EAllP : List Ent := (((EPM0 ++ EPM1) ++ EPM2) ++ EPM3)
theorem esumP : (EAllP.map fun e => |e.1|).sum ≤ 13738551238933200232784319445618147403 := by
  decide +kernel -- kcost: 428 absolute values
theorem alenP : AoP.length ≤ 428 := by
  decide +kernel -- kcost: one filter of 596
theorem preP : OwnPre pOwP qLP DzoP e1P e2P dlP ggP AoP EAllP accP30 := by
  have h0 : OwnPre (pO DoP BoP CoP 64 256 6 8) qLP DzoP e1P e2P dlP ggP (AoP.take 0) [] 0 := OwnPre.base _ _ _ _ _ _ _ _
  have h1 : OwnPre (pO DoP BoP CoP 64 256 6 8) qLP DzoP e1P e2P dlP ggP (AoP.take 112) ([] ++ EPM0) accP7 := OwnPre.step (a := 0) (n := 112) h0 ownPM0
  have h2 : OwnPre (pO DoP BoP CoP 64 256 6 8) qLP DzoP e1P e2P dlP ggP (AoP.take 224) (([] ++ EPM0) ++ EPM1) accP15 := OwnPre.step (a := 112) (n := 112) h1 ownPM1
  have h3 : OwnPre (pO DoP BoP CoP 64 256 6 8) qLP DzoP e1P e2P dlP ggP (AoP.take 336) ((([] ++ EPM0) ++ EPM1) ++ EPM2) accP23 := OwnPre.step (a := 224) (n := 112) h2 ownPM2
  have h4 : OwnPre (pO DoP BoP CoP 64 256 6 8) qLP DzoP e1P e2P dlP ggP (AoP.take 428) (((([] ++ EPM0) ++ EPM1) ++ EPM2) ++ EPM3) accP30 := OwnPre.step (a := 336) (n := 92) h3 ownPM3
  rw [List.take_of_length_le alenP] at h4
  exact h4
theorem hDirFP : Close dPc (fun t => pint (GoP.map segR) fun y => Real.log |t - YCell.physX y|) cDP (12441036745 / 1125899906842624) :=
  hDirP preP esumP hVP

end CatalanMeasure.GenD.Signed.RouteI.RowCert
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
