/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeElemCount
import AdaptiveNativeElemGrade
import AdaptiveNativeElemEval
import AdaptiveNativeElemPascal
import AdaptiveNativeElemSize
import AdaptiveNativeElemFinal
import AdaptiveNativeElemIds
import AdaptiveNativeElemWindow
import AdaptiveNativeGoodSign

namespace AdaptiveTape.NativePairLoop.Path.Formula
open OAI.LinearAlgebra.FiniteFourier
open NativeGood Final
noncomputable section
set_option maxHeartbeats 1000000

variable {m : ℕ}

def predictor (β : Fin m → ZMod 2) (start : ℤ) (g : ℕ) :=
  renumber 0 (window (indicators β) (Nat.clog 2 m) ((start : ZMod 2) - ∑ j, β j) start g)

theorem predictor_bounds (β : Fin m → ZMod 2) (start : ℤ) (g : ℕ) :
    (predictor β start g).valid ∧ (predictor β start g).grade ≤ max 1 g ∧
    (predictor β start g).treeSize ≤
      10 * (g + 1)^2 * (4 * (8 * (g + 1)) ^ Nat.clog 2 m + 1) := by
  have ha : ∀ f ∈ indicators β, f.valid ∧ f.grade = 1 ∧ f.AllGradesLe 1 := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    unfold indicator; split <;> exact ⟨trivial,rfl,le_rfl⟩
  have hs : ∀ f ∈ indicators β, f.treeSize ≤ 3 := by
    intro f hf
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
    exact (indicator_leaves_valid_grade_treeSize _ _).2.2
  let phase := (start : ZMod 2) - ∑ j, β j
  have he := elem_properties (Nat.clog 2 m) _ ha
  have hv := window_valid_grade (phase := phase) (start := start) (g := g)
    (fun j _ => ⟨(he j).1,(he j).2.1⟩)
  unfold predictor
  rw [grade_window_renumber,treeSize_window_renumber]
  exact ⟨valid_window_renumber _ _ _ _ _ _ hv.1,hv.2,
    window_treeSize_le (fun _ hj => elem_treeSize_le hj hs)⟩

theorem predictor_eval {K : Type*} [CommRing K] (sign β : Fin m → ZMod 2)
    (x : ℕ → ℤ) (hx : ∀ i : Fin m, x (i.val+1) = ((sign i).val : ℤ))
    (start : ℤ) (g : ℕ) :
    eval (fun j => (x j : K)) (predictor β start g) =
      (binaryPredictorValue ((start : ZMod 2) - ∑ j, β j) (shiftedCount sign β) start g : K) := by
  obtain ⟨hb,hs,_⟩ := indicators_main sign β x hx
  unfold predictor; rw [eval_renumber]
  apply eval_window_commring
  · intro j
    rw [eval_elem x _ _ j (by simpa [indicators] using (Nat.le_pow_clog (by decide : 1 < 2) m)) hb,
      hs,Int.toNat_natCast]
  · exact fun i => signedBinomial_pascal_int _ i _

/-- Every coefficient tuple, including a bad row, evaluates to the actual
integer predictor used by `compactSlice`. No factorial is inverted. -/
theorem predictor_shift {F K : Type*} [Field F] [CommRing K] (project : F →+ ZMod 2)
    (node : Fin m → F) (sign : Fin m → ZMod 2) (c : Fin (6 * Nat.clog 2 m) → F)
    (x : ℕ → ℤ) (hx : ∀ i : Fin m, x (i.val+1) = ((sign i).val : ℤ)) :
    let radius := Nat.sqrt (m * (6 * Nat.clog 2 m)) + 1
    eval (fun j => (x j : K)) (predictor (predictorShift project node c)
      (((m/2 : ℕ) : ℤ) - 2*(radius : ℤ)) (4*radius)) = (compactValue project node sign c : K) :=
  predictor_eval sign _ x hx _ _

#print axioms predictor_bounds
#print axioms predictor_shift
end
end AdaptiveTape.NativePairLoop.Path.Formula
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
