/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SpectralSwap
import OAI.LinearAlgebra.FiniteFourier.PrimeWindowRepair
import Mathlib.Algebra.BigOperators.Fin

/-! Spectral analysis on the **suffix** of a native pencil.  No assumption
that a query has already been diagonalised: the input is a family of
physical involutions with disjoint slot comparisons. -/
namespace AdaptiveTape.NativeFourier
open OAI.LinearAlgebra.FiniteFourier
noncomputable section
variable {m S : ℕ} {K L : Type} [Field K] [Field L]

structure Swaps (m S : ℕ) where
  Q : Fin m → Fin S → Fin S
  invol : ∀ j, Function.Involutive (Q j)
  disjoint : ∀ i j, i ≠ j → SwapSpectator (Q i) (Q j)

namespace Swaps
variable (D : Swaps m S)

def ops := (List.finRange m).map D.Q

def sign (d : Fin S) : Fin m → ZMod 2 := fun j => if D.Q j d < d then 1 else 0

theorem sign_eq (d : Fin S) (j : Fin m) :
    (-1 : K) ^ (D.sign d j).val = swapSpectrumSign (D.Q j) d := by
  by_cases h : D.Q j d < d <;> simp [sign,swapSpectrumSign,h,show (1 : ZMod 2).val = 1 by decide]

theorem invol_ops : ∀ s ∈ D.ops, Function.Involutive s := by
  intro s h
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
  exact D.invol j

theorem disjoint_ops : D.ops.Pairwise (fun s t => SwapSpectator t s) := by
  apply List.pairwise_map.mpr
  exact (List.nodup_finRange m).imp (fun {i j} h => D.disjoint j i (Ne.symm h))

private theorem natural (f : K →+ L) (l : List (Fin S → Fin S)) (x : Fin S → K) :
    simultaneousSwapSpectrum l (f ∘ x) = f ∘ simultaneousSwapSpectrum l x := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    funext d
    simp only [simultaneousSwapSpectrum,ih,swapSpectrum,Function.comp_apply]
    split_ifs <;> simp

private theorem plus (l : List (Fin S → Fin S)) (x y : Fin S → K) :
    simultaneousSwapSpectrum l (x+y) = simultaneousSwapSpectrum l x + simultaneousSwapSpectrum l y := by
  induction l with
  | nil => rfl
  | cons s l ih =>
    funext d
    simp only [simultaneousSwapSpectrum,ih,swapSpectrum,Pi.add_apply]
    split_ifs <;> abel

/-- A single frequency of the simultaneous swap spectrum. -/
def read (d : Fin S) : (Fin S → K) →ₗ[K] K where
  toFun x := simultaneousSwapSpectrum D.ops x d
  map_add' x y := congrFun (plus D.ops x y) d
  map_smul' c x := congrFun (natural (AddMonoidHom.mulLeft c) D.ops x) d

theorem read_map (f : K →+ L) (x : Fin S → K) (d : Fin S) :
    D.read d (f ∘ x) = f (D.read d x) := congrFun (natural f D.ops x) d

theorem faithful (two : (2 : K) ≠ 0) (x y : Fin S → K)
    (h : ∀ d, D.read d x = D.read d y) : x = y := by
  have he : simultaneousSwapSpectrum D.ops x = simultaneousSwapSpectrum D.ops y := funext h
  simpa only [simultaneousSwapSpectrum_leftInverse _ D.invol_ops two] using
    congrArg (simultaneousSwapSpectrumInverse D.ops) he

private theorem commute_tail (j : Fin m) (l : List (Fin m)) (hj : j ∉ l) (x : Fin S → K) :
    simultaneousSwapSpectrum (l.map D.Q) (x ∘ D.Q j) =
    simultaneousSwapSpectrum (l.map D.Q) x ∘ D.Q j := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    simp only [List.mem_cons,not_or] at hj
    have h := D.disjoint i j (Ne.symm hj.1)
    simp only [List.map_cons,simultaneousSwapSpectrum,ih hj.2]
    exact swapSpectrum_comp_spectator _ _ h.commute h.low h.high _

private theorem one_diagonal (j : Fin m) (l : List (Fin m)) (hl : l.Nodup) (hj : j ∈ l)
    (x : Fin S → K) (d : Fin S) :
    simultaneousSwapSpectrum (l.map D.Q) (x ∘ D.Q j) d =
      swapSpectrumSign (D.Q j) d * simultaneousSwapSpectrum (l.map D.Q) x d := by
  induction l generalizing d with
  | nil => simp at hj
  | cons i l ih =>
    obtain ⟨hi,hl⟩ := List.nodup_cons.mp hl
    simp only [List.map_cons,simultaneousSwapSpectrum]
    rcases List.mem_cons.mp hj with rfl | hj
    · rw [D.commute_tail _ _ hi]
      exact swapSpectrum_diagonal _ (D.invol _) _ _
    · rw [show simultaneousSwapSpectrum (l.map D.Q) (x ∘ D.Q j) =
          fun d => swapSpectrumSign (D.Q j) d * simultaneousSwapSpectrum (l.map D.Q) x d
          from funext (ih hl hj)]
      have h := D.disjoint j i (by rintro rfl; contradiction)
      exact swapSpectrum_mul_invariant _ _ _ (swapSpectrumSign_comp_spectator _ _ h.high) _

theorem read_query (j : Fin m) (x : Fin S → K) (d : Fin S) :
    D.read d (x ∘ D.Q j) = (-1 : K) ^ (D.sign d j).val * D.read d x := by
  rw [D.sign_eq]
  exact D.one_diagonal j _ (List.nodup_finRange m) (List.mem_finRange _) x d

private theorem prod_eq (l : List (Fin m)) (d : Fin S) :
    (swapSignProduct (l.map D.Q) d : K) =
    (l.map (fun j => (-1 : K) ^ (D.sign d j).val)).prod := by
  induction l with
  | nil => rfl
  | cons i l ih => simp only [List.map_cons,List.prod_cons,swapSignProduct,D.sign_eq,ih]

/-- Product of the physical queries, in list order. -/
def target (x : Fin S → K) := applySwapList D.ops x

theorem read_target (hζ : IsPrimitiveRoot (-1 : K) 2) (x : Fin S → K) (d : Fin S) :
    D.read d (D.target x) = countQueryProduct hζ (D.sign d) * D.read d x := by
  change simultaneousSwapSpectrum D.ops (applySwapList D.ops x) d = _
  rw [simultaneousSwapSpectrum_diagonal D.ops D.invol_ops D.disjoint_ops, countQueryProduct,
    Fin.prod_univ_def]
  exact congrArg (fun t => t * D.read d x) (D.prod_eq (List.finRange m) d)

#print axioms read_query
#print axioms read_target
#print axioms faithful
end Swaps
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
