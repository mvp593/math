/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPhysical

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip Staff
open OAI.Computability.NearSquareRoot KernelPass BinaryQuery
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private walshDictionarySize walshGeometrySplit from AdaptiveWalshBinaryLabelCharts
open private p queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 510000
variable {X : Type} {r : Regime X} {m b : X → ℕ}

theorem duplex (v : (i : X) → BitLabel (2*m i) (b i))
    (len : r.Has (fun i => tally (dim (m i) (b i))))
    (u : VectorAt r (n:=fun i => dim (m i) (b i)) (fun i => direction (v i))) :
    Duplex r (d:=fun i => walshDictionarySize (m i) (b i)) (n:=fun i => dim (m i) (b i))
      (fun i => (walshGeneratedLabelMaps (m i) (b i) (v i)).1) ∧
    Duplex r (d:=fun i => walshDictionarySize (m i) (b i)) (n:=fun i => dim (m i) (b i))
      (fun i => (walshGeneratedLabelMaps (m i) (b i) (v i)).2) := by
  constructor
  · intro x
    rw [geometry_iff (m:=m) (b:=b)]
    refine ⟨fun h => (h.head u).tail u len,fun h => ?_⟩
    have z := (h.tail u len).head u
    change SplitAt r (n:=fun i => dim (m i) (b i)) (fun i => (walshFirstLabelChart (direction (v i))).symm
      (walshFirstLabelChart (direction (v i)) (walshGeometrySplit (m i) (b i) (x i)))) at z
    simpa only [LinearEquiv.symm_apply_apply] using z
  · intro x
    rw [geometry_iff (m:=m) (b:=b)]
    refine ⟨fun h => (h.tail u len).head u,fun h => ?_⟩
    have z := (h.head u).tail u len
    change SplitAt r (n:=fun i => dim (m i) (b i)) (fun i => (walshSecondLabelChart (direction (v i))).symm
      (walshSecondLabelChart (direction (v i)) (walshGeometrySplit (m i) (b i) (x i)))) at z
    simpa only [LinearEquiv.symm_apply_apply] using z

abbrev extentD (k : ℕ) := walshDictionarySize (walshHalfLabels k) (walshAlphabetExponent k)
abbrev tailD (k : ℕ) := extentD k - 1
abbrev axesD (k : ℕ) := Arity (p k+1) (tailD k)

variable {P : X → Parent}

theorem sizes (e : Environment r P) :
    r.Has (fun i => tally (p (P i).k)) ∧ r.Has (fun i => tally (tailD (P i).k)) ∧
    r.Has (fun i => tally (extentD (P i).k)) := by
  have t : r.Has (fun i => tally (tailD (P i).k)) := by
    simp only [tailD,extentD,walshDictionarySize,Nat.add_sub_cancel_left]
    exact e.atWidth (Mint.labelLength.times Mint.letters)
  refine ⟨?_,t,?_⟩
  · have q : r.Has (fun i => tally (walshQueryCount (P i).k)) := e.atWidth Mint.queries
    simp only [← queries_eq,tally,List.replicate_succ] at q
    have pair : r.Has (fun i => ((),tally (p (P i).k))) := q
    exact pair.ez Easy.snd
  · exact e.atWidth ((Realizes.fix 1).plus (Mint.labelLength.times Mint.letters))

theorem charged_iff (e : Environment r P) (j : (i : X) → Fin (p (P i).k+1))
    (v : (i : X) → WalshFilmLabel (P i).k) (hj : r.Has (fun i => tally (j i).val))
    (hv : r.Has (fun i => Gather.key (v i))) (x : (i : X) → Bits (axesD (P i).k)) :
    VectorAt r x ↔ PhysicalAt r (d:=fun i => extentD (P i).k) (m:=fun i => p (P i).k)
      (fun i => walshGeneratedChargedChart _ _ _ (j i) (v i) (x i)) := by
  obtain ⟨m,n,_⟩ := sizes e
  obtain ⟨a,b⟩ := duplex (m:=fun i => walshHalfLabels (P i).k) (b:=fun i => walshAlphabetExponent (P i).k)
    v n (direction_has e (v:=v) hv)
  exact physical_iff (m:=fun i => p (P i).k) (n:=fun i => tailD (P i).k) (d:=fun i => extentD (P i).k)
    x m n j hj _ _ a b

#print axioms charged_iff
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
