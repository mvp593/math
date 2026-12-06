/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceBasicCharts
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Sparse identities in the three reference variables `(T,S,f)`. The
coefficient algebra is computable; its map to the actual source field is
proved separately, so the finite validation does not require field computation. -/
namespace Quartic.SourceReferenceReflection

abbrev Coeff := QuadraticAlgebra ℚ 2 0
abbrev Mono := ℕ × ℕ × ℕ
abbrev Terms := List (Mono × Coeff)

noncomputable def toField : Coeff →ₐ[ℚ] SourceField :=
  QuadraticAlgebra.lift ⟨sourceRho, by simp [← pow_two, sourceRho_sq, Algebra.smul_def]⟩

@[simp] theorem toField_mk (a b : ℚ) : toField ⟨a, b⟩ = sourcePair a b := by
  change a • (1 : SourceField) + b • sourceRho = sourcePair a b
  simp [sourcePair, Algebra.smul_def]

def monoMul (a b : Mono) : Mono := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)

def monoLE (a b : Mono) : Bool :=
  if a.1 != b.1 then a.1 < b.1
  else if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else a.2.2 ≤ b.2.2

def monoHash (a : Mono) : ℕ := a.1 + 13 * a.2.1 + 169 * a.2.2

def monoEval {R : Type*} [CommMonoid R] (T S f : R) (a : Mono) : R :=
  T ^ a.1 * S ^ a.2.1 * f ^ a.2.2

private theorem monoEval_mul {R : Type*} [CommMonoid R] (T S f : R) (a b : Mono) :
    monoEval T S f (monoMul a b) = monoEval T S f a * monoEval T S f b := by
  simp only [monoEval, monoMul, pow_add]
  ac_rfl

noncomputable def termEval (T S f : SourceField) (p : Terms) : SourceField :=
  Sparse.eval toField.toRingHom (monoEval T S f) p

@[simp] theorem termEval_nil (T S f : SourceField) : termEval T S f [] = 0 := rfl

@[simp] theorem termEval_cons (T S f : SourceField) (a : Mono) (q : Coeff) (p : Terms) :
    termEval T S f ((a,q) :: p) = toField q * monoEval T S f a + termEval T S f p := rfl

def checkIdeal (P Q Q' U V : Terms) : Bool :=
  Sparse.check monoLE monoHash 5 P (Sparse.mul monoMul U Q ++ Sparse.mul monoMul V Q')

/-- If the coefficient check accepts, the target evaluates to the named
linear combination. In particular it holds at every common zero. -/
theorem eval_of_checkIdeal (P Q Q' U V : Terms) (h : checkIdeal P Q Q' U V = true)
    (T S f : SourceField) :
    termEval T S f P = termEval T S f U * termEval T S f Q +
      termEval T S f V * termEval T S f Q' := by
  unfold termEval
  rw [Sparse.eval_eq_of_check toField.toRingHom (monoEval T S f) monoLE monoHash 5 _ _ h,
    Sparse.eval_append, Sparse.eval_mul _ _ _ (monoEval_mul T S f),
    Sparse.eval_mul _ _ _ (monoEval_mul T S f)]

end Quartic.SourceReferenceReflection
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
