/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexInsert

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip Staff
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice
open private walshFeatureIndex from AdaptiveWalshRectangleSystem
open private walshDictionarySize walshGeometrySplit walshDictionarySuccessor from AdaptiveWalshBinaryLabelCharts
noncomputable section
set_option maxHeartbeats 450000
variable {X : Type} {r : Regime X} {P : X → Parent}

abbrev dim (m b : ℕ) := walshDictionarySize m b - 1

def direction {m b : ℕ} (v : BitLabel (2*m) b) : Bits (dim m b) :=
  (walshGeometrySplit m b (walshRoutingFeature fun i => walshLetterIndex b (v i))).2

private def test (z : (List Tally × Tally) × Tally) :=
  let p := Staff.quot (z.2,z.1.2)
  Gauss.eqb (Iter.pick [] (z.1.1,p.1),p.2)

private theorem test_poly : Poly test := by unfold test; dsimp only; fun_prop

private theorem test_eq {m b : ℕ} (v : BitLabel (2*m) b) (j : Fin (dim m b)) :
    test ((List.ofFn (fun i => tally (walshLetterIndex b (v i)).val),tally (2^b)),tally j.val) =
      (direction v j == 1) := by
  let l := 2*m
  let q := 2^b
  let t : Fin (l*q) := ⟨j.val,by have h := j.isLt; unfold dim walshDictionarySize at h; unfold l q; omega⟩
  let a := finProdFinEquiv.symm t
  have e : walshFeatureIndex l q ((walshDictionarySuccessor m b).symm j.succ) = .inr a := by
    have eq : (walshDictionarySuccessor m b).symm j.succ = Fin.natAdd 1 t := by
      apply Fin.ext; change j.val+1 = 1+t.val; exact Nat.add_comm _ _
    rw [eq,walshFeatureIndex,Equiv.trans_apply,finSumFinEquiv_symm_apply_natAdd]; rfl
  change _ = (walshRoutingFeature (fun i => walshLetterIndex b (v i)) ((walshDictionarySuccessor m b).symm j.succ) == 1)
  unfold walshRoutingFeature
  rw [e]
  simp only [test,Staff.quot_r]
  change Gauss.eqb (Iter.pick [] (List.ofFn (fun i => tally (walshLetterIndex b (v i)).val),tally a.1.val),tally a.2.val) = _
  rw [Iter.entry]
  simp only [Gauss.eqb,tally_length,Fin.ext_iff]
  split <;> simp_all

theorem direction_has (b : Environment r P) {v : (i : X) → WalshFilmLabel (P i).k}
    (key : r.Has (fun i => Gather.key (v i))) :
    VectorAt r (n:=fun i => dim (walshHalfLabels (P i).k) (walshAlphabetExponent (P i).k)) (fun i => direction (v i)) := by
  have len : r.Has (fun i => tally (2*walshHalfLabels (P i).k)) := b.atWidth Mint.labelLength
  have q : r.Has (fun i => tally (2^walshAlphabetExponent (P i).k)) := b.atWidth Mint.letters
  have size : r.Has (fun i => tally (dim (walshHalfLabels (P i).k) (walshAlphabetExponent (P i).k))) := by
    simp only [dim,walshDictionarySize,Nat.add_sub_cancel_left]
    exact b.atWidth (Mint.labelLength.times Mint.letters)
  have digits : r.Has (fun i => List.ofFn fun j => tally (walshLetterIndex _ (v i j)).val) := by
    have h := (len.pair (q.pair key)).thenDo Digits.unpack_poly
    have eq i := Digits.unpack_eq _ _ (fun j => walshLetterIndex _ (v i j))
    simp_rw [← eq]
    exact h
  apply vectorBy size
  intro I s j a z hz
  have h := ((a.get (digits.pair q)).pair hz).thenDo test_poly
  simp only [test_eq] at h
  exact h

#print axioms direction_has
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
