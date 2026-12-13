/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPivot

/-! Polynomial tape generation of the exact Gaussian elimination program.
The matrix never grows. Only the polynomially many emitted gates accumulate. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Gauss
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot KernelPass KernelColumn
open private reduceRows from AdaptiveWalshXorElimination
noncomputable section
set_option maxHeartbeats 480000

abbrev State := Rows × List Op
abbrev Job := List Tally × State

def advance (p : State × Tally) : State :=
  let w := step (p.1.1,p.2)
  (applyOps (w,p.1.1),p.1.2 ++ w)

@[fun_prop] theorem advance_poly : Poly advance := by unfold advance; dsimp only; fun_prop

def reduce (p : Job) := p.1.foldl (fun m j => advance (m,j)) p.2

attribute [local irreducible] step applyOps

private theorem budget (l : List Tally) (m : State) (C d N : ℕ)
    (h : ∀ p, size (step p) ≤ C*(size p+1)^d)
    (bound : ∀ j ∈ l, size m.1 + size j + 1 ≤ N) :
    size (reduce (l,m)) ≤ size m + l.length * (C*(N+1)^d) := by
  induction l generalizing m with
  | nil => simp [reduce]
  | cons j l ih =>
    let w := step (m.1,j)
    have hm : size (advance (m,j)).1 ≤ size m.1 := by
      dsimp only [advance]
      exact applyOps_size _ _
    have hw : size w ≤ C*(N+1)^d := by
      apply (h (m.1,j)).trans
      apply Nat.mul_le_mul_left
      apply Nat.pow_le_pow_left
      rw [size_prod]; exact Nat.succ_le_succ (bound j List.mem_cons_self)
    have inc : size (advance (m,j)) ≤ size m + C*(N+1)^d := by
      rw [size_prod (advance (m,j)),size_prod m]
      change size (advance (m,j)).1 + size (m.2 ++ w) + 1 ≤ _
      have := size_append_right m.2 w
      omega
    have tail := ih (advance (m,j)) (fun k hk => by
      have := bound k (List.mem_cons_of_mem j hk); omega)
    rw [List.length_cons,Nat.succ_mul]
    exact tail.trans (by omega)

@[fun_prop] theorem reduce_poly : Poly reduce := by
  obtain ⟨d,C,h⟩ := step_poly.length
  let base := Dom.base (size : Job → ℕ)
  obtain ⟨e,B,cap⟩ := base.add (base.mul ((Dom.const _ C).mul ((base.add (Dom.const _ 1)).pow d)))
  apply Poly.fold_left advance_poly B e
  intro p l hl
  have b : size p.2 ≤ size p := by rw [size_prod p]; omega
  have len : l.length ≤ size p := hl.length_le.trans ((duration p.1).le.trans (by rw [size_prod p]; omega))
  have fit j (hj : j ∈ l) : size p.2.1 + size j + 1 ≤ size p := by
    have := size_bel (hl.subset hj)
    rw [size_prod p,size_prod p.2]; omega
  exact (budget l p.2 C d (size p) h fit).trans ((Nat.add_le_add b (Nat.mul_le_mul_right _ len)).trans (cap p))

def compile (m : Rows) := (reduce (numbers m,m,[])).2
@[fun_prop] theorem compile_poly : Poly compile := by unfold compile; fun_prop

private theorem partialRun {a : ℕ} (M : BinaryMatrix a) (k : ℕ) (hk : k ≤ a) :
    reduce ((List.range k).map tally,walshQuadraticRows M,[]) =
    (walshQuadraticRows (reduceRows M k hk).1,(reduceRows M k hk).2.map op) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ,List.map_append,reduce,List.foldl_append]
    change advance (reduce ((List.range k).map tally,walshQuadraticRows M,[]),tally k) = _
    rw [ih (by omega),advance,reduceRows]
    simp only [step_eq _ (⟨k,hk⟩ : Fin a),applyOps_eq,List.map_append]

theorem compile_eq {a : ℕ} (M : BinaryMatrix a) :
    compile (walshQuadraticRows M) = (walshCompileXor M).map op := by
  have line : numbers (walshQuadraticRows M) = (List.range a).map tally := by
    rw [walshQuadraticRows,nums]
    apply List.ext_getElem <;> simp
  rw [compile,line,partialRun M a le_rfl]; rfl

#print axioms compile_poly
#print axioms compile_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Gauss
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
