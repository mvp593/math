/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceReferenceReflection

namespace Quartic.SourceReferenceReflection

/-- Independent symbolic expressions for binding printed formulas to the
expanded targets in the ideal certificate. -/
inductive Expr where
  | const (c : Coeff)
  | t | s | f
  | add (p q : Expr)
  | mul (p q : Expr)
  | neg (p : Expr)

instance : Add Expr := ⟨Expr.add⟩
instance : Mul Expr := ⟨Expr.mul⟩
instance : Neg Expr := ⟨Expr.neg⟩
instance : Sub Expr := ⟨fun p q => p + -q⟩
instance (n : ℕ) : OfNat Expr n := ⟨Expr.const n⟩

private def exprPow (p : Expr) : ℕ → Expr
  | 0 => 1
  | n + 1 => exprPow p n * p

instance : Pow Expr ℕ := ⟨exprPow⟩

noncomputable def Expr.eval (T S F : SourceField) : Expr → SourceField
  | .const c => toField c
  | .t => T
  | .s => S
  | .f => F
  | .add p q => p.eval T S F + q.eval T S F
  | .mul p q => p.eval T S F * q.eval T S F
  | .neg p => -p.eval T S F

def Expr.compile : Expr → Terms
  | .const c => [((0, 0, 0), c)]
  | .t => [((1, 0, 0), 1)]
  | .s => [((0, 1, 0), 1)]
  | .f => [((0, 0, 1), 1)]
  | .add p q => Sparse.collect monoLE (p.compile ++ q.compile)
  | .mul p q => Sparse.collect monoLE (Sparse.mul monoMul p.compile q.compile)
  | .neg p => Sparse.mul monoMul [((0, 0, 0), -1)] p.compile

private theorem monoEval_add (T S F : SourceField) (i j : Mono) :
    monoEval T S F (monoMul i j) = monoEval T S F i * monoEval T S F j := by
  simp only [monoEval, monoMul, pow_add]
  ac_rfl

private theorem termEval_append (p q : Terms) (T S F : SourceField) :
    termEval T S F (p ++ q) = termEval T S F p + termEval T S F q := by
  simp [termEval]

private theorem termEval_mul (p q : Terms) (T S F : SourceField) :
    termEval T S F (Sparse.mul monoMul p q) = termEval T S F p * termEval T S F q := by
  exact Sparse.eval_mul toField.toRingHom (monoEval T S F) monoMul (monoEval_add T S F) p q

private theorem termEval_collect (p : Terms) (T S F : SourceField) :
    termEval T S F (Sparse.collect monoLE p) = termEval T S F p := by
  simp [termEval]

@[simp] theorem Expr.eval_compile (p : Expr) (T S F : SourceField) :
    termEval T S F p.compile = p.eval T S F := by
  induction p <;>
    simp_all [Expr.compile, Expr.eval, termEval_append, termEval_mul, termEval_collect, monoEval]

@[simp] theorem Expr.eval_add (p q : Expr) (T S F : SourceField) :
    (p + q).eval T S F = p.eval T S F + q.eval T S F := rfl

@[simp] theorem Expr.eval_mul (p q : Expr) (T S F : SourceField) :
    (p * q).eval T S F = p.eval T S F * q.eval T S F := rfl

@[simp] theorem Expr.eval_sub (p q : Expr) (T S F : SourceField) :
    (p - q).eval T S F = p.eval T S F - q.eval T S F := by
  change p.eval T S F + -q.eval T S F = _
  exact (sub_eq_add_neg _ _).symm

@[simp] theorem Expr.eval_const (q : Coeff) (T S F : SourceField) :
    (Expr.const q).eval T S F = toField q := rfl

@[simp] theorem Expr.eval_nat (n : ℕ) (T S F : SourceField) :
    (Expr.const n).eval T S F = (n : SourceField) := by
  change toField (n : Coeff) = _
  exact map_natCast toField n

@[simp] theorem Expr.eval_pow (p : Expr) (n : ℕ) (T S F : SourceField) :
    (p ^ n).eval T S F = p.eval T S F ^ n := by
  induction n with
  | zero => change toField (1 : Coeff) = _; simp
  | succ n ih =>
    change (p ^ n * p).eval T S F = _
    rw [eval_mul, ih, pow_succ]

/-- A check of the expanded target gives evaluation equality with the
independently supplied expression. -/
theorem eval_eq_of_checkExpr (p : Terms) (q : Expr)
    (h : Sparse.check monoLE monoHash 5 p q.compile = true) (T S F : SourceField) :
    termEval T S F p = q.eval T S F := by
  rw [← Expr.eval_compile]
  exact Sparse.eval_eq_of_check toField.toRingHom (monoEval T S F) monoLE monoHash 5 _ _ h

end Quartic.SourceReferenceReflection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
