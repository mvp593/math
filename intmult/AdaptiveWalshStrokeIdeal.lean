/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeQuery
import AdaptiveWalshStrokeFreeQ

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private horner numerator phase from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 1024
variable {k h : ℕ} (x : RationalRows k h)

def chargedQ (r : Lookup.ChargedRow k) : RationalRows k h := fun w b z =>
  (scheduledChargedEntries k).foldl (fun a e =>
    a + if e.2 = b then queryQ r e.1 x w b z else 0) 0

theorem charged_exact (r : Lookup.ChargedRow k) :
    chargedQ x r = delivery (.inl r,walshRectangleAtCoefficientWord k (.inl r)) x := by
  funext w b z
  simp only [chargedQ,query_exact,scheduledChargedDescriptor_readback,zero_add]

def pencilQ : RationalRows k h :=
  (freeList k).foldl (fun a f => a + freeQ x f)
    ((chargedList k).foldl (fun a r => a + chargedQ x r)
      (fun w b z => ((walshQueryCount k : ℚ) / 2) * x w b z))

theorem pencil_exact : pencilQ x = walshSharedShiftedCount x := by
  rw [← scheduledDescriptorFilm_delivery]
  simp only [pencilQ,free_exact,charged_exact,walshRectangleDescriptorFilm,walshRectangleSchedule,
    List.foldl_map,List.foldl_append,freeList,chargedList]

def numeratorQ (f : ℕ → ℚ) (d : ℕ) : RationalRows k h :=
  (scheduledDescending d).foldl (fun src n w b z => pencilQ src w b z + f n * x w b z)
    (fun w b z => f d * x w b z)

theorem numerator_exact (f : ℕ → ℚ) (d : ℕ) : numeratorQ x f d = horner x f d := by
  unfold numeratorQ
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [scheduledDescending,List.foldl_append,List.foldl_map,List.foldl_cons,List.foldl_nil]
    rw [ih (fun n => f (n+1)),horner]
    simp only [pencil_exact]

def predictorQ : RationalRows k h := fun w b z =>
  ((-1 : ℚ) ^ (phase k b).val / ((walshWindowDegree k).factorial : ℚ)) *
    numeratorQ x (fun i => ((numerator k).coeff i : ℚ)) (walshWindowDegree k) w b z

theorem predictor_exact : predictorQ x = walshFilmPredictor x := by
  funext w b z
  unfold predictorQ walshFilmPredictor
  rw [numerator_exact]

#print axioms pencil_exact
#print axioms predictor_exact
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
