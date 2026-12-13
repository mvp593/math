/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFeature

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private fieldWord from AdaptiveWalshTapeQuadraticPhase
open private walshDictionarySize walshGeometrySplit walshDictionarySuccessor from AdaptiveWalshBinaryLabelCharts
noncomputable section
set_option maxHeartbeats 450000
variable {X : Type} {r : Regime X} {n m b : X → ℕ}

def SplitAt (r : Regime X) {n : X → ℕ} (x : (i : X) → WalshSplitSpace (n i)) :=
  BitAt r (fun i => (x i).1) ∧ VectorAt r (n:=n) (fun i => (x i).2)

variable {x : (i : X) → WalshSplitSpace (n i)} {u : (i : X) → Bits (n i)}

theorem SplitAt.head (h : SplitAt r x) (a : VectorAt r u) :
    SplitAt r (n:=n) (fun i => walshHeadShear (u i) (x i)) := ⟨h.1.add (a.dot h.2),h.2⟩

theorem SplitAt.tail (h : SplitAt r x) (a : VectorAt r u) (len : r.Has (fun i => tally (n i))) :
    SplitAt r (n:=n) (fun i => walshTailShear (u i) (x i)) := ⟨h.1,h.2.add (h.1.scale a len) len⟩

private theorem splitWord (m b : ℕ) (z : Bits (walshDictionarySize m b)) :
    fieldWord z = (((walshGeometrySplit m b z).1 == 1) :: fieldWord (walshGeometrySplit m b z).2) := by
  unfold fieldWord
  have e : walshDictionarySize m b = dim m b + 1 := by unfold dim walshDictionarySize; omega
  rw [List.ofFn_congr e,List.ofFn_succ]; rfl

theorem geometry_iff (x : (i : X) → Bits (walshDictionarySize (m i) (b i))) :
    VectorAt r x ↔ SplitAt r (n:=fun i => dim (m i) (b i)) (fun i => walshGeometrySplit (m i) (b i) (x i)) := by
  unfold VectorAt
  simp only [splitWord]
  let y i := walshGeometrySplit (m i) (b i) (x i)
  constructor
  · intro h
    have pair : r.Has (fun i => ((y i).1 == 1,fieldWord (y i).2)) := h
    exact ⟨pair.ez Easy.fst,pair.ez Easy.snd⟩
  · rintro ⟨a,h⟩
    unfold BitAt at a
    unfold VectorAt at h
    exact a.pair h

theorem geometry_inv {x : (i : X) → WalshSplitSpace (dim (m i) (b i))} (h : SplitAt r x) :
    VectorAt r (n:=fun i => walshDictionarySize (m i) (b i))
      (fun i => (walshGeometrySplit (m i) (b i)).symm (x i)) := by
  rw [geometry_iff (m:=m) (b:=b)]
  simpa only [LinearEquiv.apply_symm_apply] using h

#print axioms SplitAt.head
#print axioms SplitAt.tail
#print axioms geometry_iff
#print axioms geometry_inv
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
