/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexContributions
import AdaptiveWalshFlexQueryRead
import AdaptiveWalshFlexFreeRead

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Film
open private p queries_eq queryWeight from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section
set_option maxHeartbeats 360000
variable {P : Parent} (x : P.Bank) (v : View P)

theorem undo_push : Gauge.changeRows (extract v (read (Gauge.push x))) = extract v (read x) := by
  funext w b y
  simp only [Gauge.changeRows,Film.extract,Gauge.push,liftRows,read_write,Equiv.symm_apply_apply]

theorem charged_read (i : Film.Index P.k) (q : Query P.k) (y : Addr (A P.k) (H P.k P.s)) :
    chargedTerm x i q v v.w v.b y =
      if q.2 = v.b then
        if v.w ∈ chargedEndpoint (rowAt i) then
          ∑ u, if u ∈ chargedEndpoint (rowAt i) then
            (queryWeight P.k v.b (q.1.cast (queries_eq P.k)) *
              hermiteFractionValue (walshRectangleAtCoefficientWord P.k (.inl (rowAt i)))) *
            Film.Port.action P.k q.1 v.w u (extract v (read x) u v.b) y else 0
        else 0
      else 0 := by
  unfold chargedTerm Gauge.changeRows entryQ
  split
  · rw [Film.Port.query_read,undo_push]
  · rfl

theorem free_read (f : Rect P.k) (y : Addr (A P.k) (H P.k P.s)) :
    freeTerm x f v v.w v.b y =
      if v.w ∈ bitTargets f.val then
        ∑ j : Fin (p P.k+1), ∑ u, if u ∈ bitSources f.val then
          (queryWeight P.k v.b (j.cast (queries_eq P.k)) *
            hermiteFractionValue (walshRectangleAtCoefficientWord P.k (.inr f))) *
          Film.Port.action P.k j v.w u (extract v (read x) u v.b) y else 0
      else 0 := by
  unfold freeTerm Gauge.changeRows
  rw [Film.Port.free_read,undo_push]

#print axioms charged_read
#print axioms free_read
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
