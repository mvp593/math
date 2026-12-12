/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ChordCoverN0
import Submission.Astra.ChordCoverN1
import Submission.Astra.ChordCoverN2
import Submission.Astra.ChordCoverN3
import Submission.Astra.ChordRadial
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2600000
set_option Elab.async false
namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert T4Instance FreeRowCap0 CapFields CapSourceData
  CatalanMeasure.Signed.ChebSquare RowCertMoved
noncomputable section
theorem fullN : ∀ x ∈ Icc (((1/1000):ℚ):ℝ) (((1/1):ℚ):ℝ), (fun x : ℝ => CN.Phi x + reward (-x)) x ≤ 0 := by
  have q0 := okN0
  have q1 := glue okN1 q0
  have q2 := glue okN2 q1
  have q3 := glue okN3 q2
  have q4 := glue okN4 q3
  have q5 := glue okN5 q4
  have q6 := glue okN6 q5
  have q7 := glue okN7 q6
  have q8 := glue okN8 q7
  have q9 := glue okN9 q8
  have q10 := glue okN10 q9
  have q11 := glue okN11 q10
  have q12 := glue okN12 q11
  have q13 := glue okN13 q12
  have q14 := glue okN14 q13
  have q15 := glue okN15 q14
  have q16 := glue okN16 q15
  have q17 := glue okN17 q16
  have q18 := glue okN18 q17
  have q19 := glue okN19 q18
  have q20 := glue okN20 q19
  have q21 := glue okN21 q20
  have q22 := glue okN22 q21
  have q23 := glue okN23 q22
  have q24 := glue okN24 q23
  have q25 := glue okN25 q24
  have q26 := glue okN26 q25
  have q27 := glue okN27 q26
  have q28 := glue okN28 q27
  have q29 := glue okN29 q28
  have q30 := glue okN30 q29
  have q31 := glue okN31 q30
  have q32 := glue okN32 q31
  have q33 := glue okN33 q32
  have q34 := glue okN34 q33
  have q35 := glue okN35 q34
  have q36 := glue okN36 q35
  have q37 := glue okN37 q36
  have q38 := glue okN38 q37
  have q39 := glue okN39 q38
  have q40 := glue okN40 q39
  have q41 := glue okN41 q40
  have q42 := glue okN42 q41
  have q43 := glue okN43 q42
  have q44 := glue okN44 q43
  have q45 := glue okN45 q44
  have q46 := glue okN46 q45
  have q47 := glue okN47 q46
  have q48 := glue okN48 q47
  have q49 := glue okN49 q48
  have q50 := glue okN50 q49
  have q51 := glue okN51 q50
  have q52 := glue okN52 q51
  have q53 := glue okN53 q52
  have q54 := glue okN54 q53
  have q55 := glue okN55 q54
  have q56 := glue okN56 q55
  have q57 := glue okN57 q56
  have q58 := glue okN58 q57
  have q59 := glue okN59 q58
  have q60 := glue okN60 q59
  have q61 := glue okN61 q60
  have q62 := glue okN62 q61
  have q63 := glue okN63 q62
  have q64 := glue okN64 q63
  have q65 := glue okN65 q64
  have q66 := glue okN66 q65
  have q67 := glue okN67 q66
  have q68 := glue okN68 q67
  have q69 := glue okN69 q68
  have q70 := glue okN70 q69
  have q71 := glue okN71 q70
  have q72 := glue okN72 q71
  have q73 := glue okN73 q72
  have q74 := glue okN74 q73
  have q75 := glue okN75 q74
  have q76 := glue okN76 q75
  have q77 := glue okN77 q76
  have q78 := glue okN78 q77
  have q79 := glue okN79 q78
  exact q79
open MarkedSourceTail
theorem paidN : ∀ t ∈ Ioc (0 : ℝ) 1, capSource.radialA (Trunc.finite 384) Sign.neg (sgOf Sign.neg * t) + reward (-t) -
    39 / 29 * Real.log (1 + t ^ 2) + (((0 : ℚ)) : ℝ) * Real.log t ≤
    rawSum clN 0 (2 * t - 1) / ((dPc : ℕ) : ℝ) + (((0 : ℚ) : ℝ) + ((errN RN2 Tm224 : ℚ) : ℝ)) :=
  with_neg (fun x => reward (-x)) RowCert.radN rfl RowCert.rnN RowCert.fbN RowCert.dmN RowCert.tmN CN (dP := dPc) (by norm_num [dPc]) (cl := clN) (x0 := (1 / 1000)) (Bud := 0) rfl rfl rfl rfl rfl rfl
    (fun t ht => (add_le_of_nonpos_right (start_N t ht)).trans (smallN t ht)) (fun t ht => by simpa using fullN t (by simpa using ht)) (fun t ht => ht)

#print axioms paidN
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
