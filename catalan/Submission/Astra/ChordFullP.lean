/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordCoverP0
import Submission.Astra.ChordCoverP1
import Submission.Astra.ChordCoverP2
import Submission.Astra.ChordCoverP3
import Submission.Astra.ChordRadial
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
set_option Elab.async false
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert T4Instance FreeRowCap0 CapFields CapSourceData
  CatalanMeasure.Signed.ChebSquare RowCertMoved
noncomputable section
theorem fullP : ∀ x ∈ Icc (((1/1000):ℚ):ℝ) (((1/1):ℚ):ℝ), (fun x : ℝ => CP.Phi x + reward x) x ≤ 0 := by
  have q0 := okP0
  have q1 := glue okP1 q0
  have q2 := glue okP2 q1
  have q3 := glue okP3 q2
  have q4 := glue okP4 q3
  have q5 := glue okP5 q4
  have q6 := glue okP6 q5
  have q7 := glue okP7 q6
  have q8 := glue okP8 q7
  have q9 := glue okP9 q8
  have q10 := glue okP10 q9
  have q11 := glue okP11 q10
  have q12 := glue okP12 q11
  have q13 := glue okP13 q12
  have q14 := glue okP14 q13
  have q15 := glue okP15 q14
  have q16 := glue okP16 q15
  have q17 := glue okP17 q16
  have q18 := glue okP18 q17
  have q19 := glue okP19 q18
  have q20 := glue okP20 q19
  have q21 := glue okP21 q20
  have q22 := glue okP22 q21
  have q23 := glue okP23 q22
  have q24 := glue okP24 q23
  have q25 := glue okP25 q24
  have q26 := glue okP26 q25
  have q27 := glue okP27 q26
  have q28 := glue okP28 q27
  have q29 := glue okP29 q28
  have q30 := glue okP30 q29
  have q31 := glue okP31 q30
  have q32 := glue okP32 q31
  have q33 := glue okP33 q32
  have q34 := glue okP34 q33
  have q35 := glue okP35 q34
  have q36 := glue okP36 q35
  have q37 := glue okP37 q36
  have q38 := glue okP38 q37
  have q39 := glue okP39 q38
  have q40 := glue okP40 q39
  have q41 := glue okP41 q40
  have q42 := glue okP42 q41
  have q43 := glue okP43 q42
  have q44 := glue okP44 q43
  have q45 := glue okP45 q44
  have q46 := glue okP46 q45
  have q47 := glue okP47 q46
  have q48 := glue okP48 q47
  have q49 := glue okP49 q48
  have q50 := glue okP50 q49
  have q51 := glue okP51 q50
  have q52 := glue okP52 q51
  have q53 := glue okP53 q52
  have q54 := glue okP54 q53
  have q55 := glue okP55 q54
  have q56 := glue okP56 q55
  have q57 := glue okP57 q56
  have q58 := glue okP58 q57
  have q59 := glue okP59 q58
  have q60 := glue okP60 q59
  have q61 := glue okP61 q60
  have q62 := glue okP62 q61
  have q63 := glue okP63 q62
  have q64 := glue okP64 q63
  have q65 := glue okP65 q64
  have q66 := glue okP66 q65
  have q67 := glue okP67 q66
  have q68 := glue okP68 q67
  have q69 := glue okP69 q68
  have q70 := glue okP70 q69
  have q71 := glue okP71 q70
  have q72 := glue okP72 q71
  have q73 := glue okP73 q72
  have q74 := glue okP74 q73
  have q75 := glue okP75 q74
  have q76 := glue okP76 q75
  have q77 := glue okP77 q76
  have q78 := glue okP78 q77
  have q79 := glue okP79 q78
  exact q79
open MarkedSourceTail
theorem paidP : ∀ t ∈ Ioo (0 : ℝ) 1, capSource.radialA (Trunc.finite 384) Sign.pos (sgOf Sign.pos * t) + reward t -
    39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ)) : ℝ) * Real.log t ≤
    rawSum clP 0 (2 * t - 1) / ((dPc : ℕ) : ℝ) + (((0 : ℚ) : ℝ) + ((errS RP2 16 : ℚ) : ℝ)) :=
  with_pos (fun x => reward x) RowCert.radP rfl CP (dP := dPc) (by norm_num [dPc]) (cl := clP) (x0 := (1 / 1000)) (Bud := 0) rfl rfl rfl rfl rfl rfl
    (fun t ht => (add_le_of_nonpos_right (start_P t ht)).trans (smallP t ht)) (fun t ht => by simpa using fullP t (by simpa using ht)) (fun t ht => ⟨ht.1, ht.2.le⟩)

#print axioms paidP
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
