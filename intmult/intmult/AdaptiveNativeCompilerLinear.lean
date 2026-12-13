/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler
import AdaptiveNativeProgramLinearity

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-! ## Linearity of token actions from `Compiler.emit` -/

theorem tokAct_emit_add (a : Compiler l) (w : ℕ) (tk : Tok)
    (y z : Fin l.n → ZMod M) :
    tokAct (M := M) a.emit w tk (y + z)
      = tokAct (M := M) a.emit w tk y + tokAct (M := M) a.emit w tk z :=
  runOperators_add (M := M) w (a.emit tk) y z

theorem tokAct_emit_smul (a : Compiler l) (w : ℕ) (tk : Tok) (c : ZMod M)
    (y : Fin l.n → ZMod M) :
    tokAct (M := M) a.emit w tk (c • y) = c • tokAct (M := M) a.emit w tk y :=
  runOperators_smul (M := M) w (a.emit tk) c y

theorem tokAct_emit_zero (a : Compiler l) (w : ℕ) (tk : Tok) :
    tokAct (M := M) a.emit w tk 0 = 0 :=
  runOperators_zero (M := M) w (a.emit tk)

/-! ## Linearity of `evalOps` (single token path) -/

theorem evalOps_emit_add (a : Compiler l) (w : ℕ) (path : List Tok)
    (y z : Fin l.n → ZMod M) :
    evalOps (tokAct (M := M) a.emit w) (y + z) path
      = evalOps (tokAct (M := M) a.emit w) y path
        + evalOps (tokAct (M := M) a.emit w) z path := by
  induction path generalizing y z with
  | nil => rfl
  | cons tk path ih =>
      show evalOps (tokAct (M := M) a.emit w)
          (tokAct (M := M) a.emit w tk (y + z)) path
        = evalOps (tokAct (M := M) a.emit w)
            (tokAct (M := M) a.emit w tk y) path
          + evalOps (tokAct (M := M) a.emit w)
            (tokAct (M := M) a.emit w tk z) path
      rw [tokAct_emit_add, ih]

theorem evalOps_emit_smul (a : Compiler l) (w : ℕ) (path : List Tok)
    (c : ZMod M) (y : Fin l.n → ZMod M) :
    evalOps (tokAct (M := M) a.emit w) (c • y) path
      = c • evalOps (tokAct (M := M) a.emit w) y path := by
  induction path generalizing y with
  | nil => rfl
  | cons tk path ih =>
      show evalOps (tokAct (M := M) a.emit w)
          (tokAct (M := M) a.emit w tk (c • y)) path
        = c • evalOps (tokAct (M := M) a.emit w)
            (tokAct (M := M) a.emit w tk y) path
      rw [tokAct_emit_smul, ih]

theorem evalOps_emit_zero (a : Compiler l) (w : ℕ) (path : List Tok) :
    evalOps (tokAct (M := M) a.emit w) (0 : Fin l.n → ZMod M) path = 0 := by
  have h := evalOps_emit_smul (M := M) a w path (0 : ZMod M) 0
  simpa using h

/-- Linear-map packaging of `evalOps (tokAct a.emit w) · path`. -/
def evalOpsLinearMap (a : Compiler l) (w : ℕ) (path : List Tok) :
    (Fin l.n → ZMod M) →ₗ[ZMod M] (Fin l.n → ZMod M) where
  toFun := fun y => evalOps (tokAct (M := M) a.emit w) y path
  map_add' := evalOps_emit_add (M := M) a w path
  map_smul' := by
    intro c y
    simpa [smul_eq_mul] using evalOps_emit_smul (M := M) a w path c y

theorem evalOpsLinearMap_apply (a : Compiler l) (w : ℕ) (path : List Tok)
    (y : Fin l.n → ZMod M) :
    evalOpsLinearMap (M := M) a w path y
      = evalOps (tokAct (M := M) a.emit w) y path := rfl

/-- `evalOps` decomposes over the single-supported pieces of its input. -/
theorem evalOps_emit_eq_sum_single (a : Compiler l) (w : ℕ) (path : List Tok)
    (y : Fin l.n → ZMod M) :
    evalOps (tokAct (M := M) a.emit w) y path
      = ∑ i : Fin l.n,
          evalOps (tokAct (M := M) a.emit w) (Pi.single i (y i)) path := by
  have hdecomp : y = ∑ i : Fin l.n, Pi.single i (y i) := by
    funext j
    simp [Finset.sum_apply]
  conv_lhs => rw [hdecomp]
  rw [← evalOpsLinearMap_apply (M := M) a w path]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

/-! ## Linearity of `evalPaths` for a general list of token paths -/

theorem evalPaths_emit_add (a : Compiler l) (w : ℕ) (ps : List (List Tok))
    (y z : Fin l.n → ZMod M) :
    evalPaths (tokAct (M := M) a.emit w) (y + z) ps
      = evalPaths (tokAct (M := M) a.emit w) y ps
        + evalPaths (tokAct (M := M) a.emit w) z ps := by
  induction ps with
  | nil => simp [evalPaths]
  | cons p ps ih =>
      show evalOps (tokAct (M := M) a.emit w) (y + z) p
          + evalPaths (tokAct (M := M) a.emit w) (y + z) ps
        = (evalOps (tokAct (M := M) a.emit w) y p
            + evalPaths (tokAct (M := M) a.emit w) y ps)
          + (evalOps (tokAct (M := M) a.emit w) z p
            + evalPaths (tokAct (M := M) a.emit w) z ps)
      rw [evalOps_emit_add, ih]
      abel

theorem evalPaths_emit_smul (a : Compiler l) (w : ℕ) (ps : List (List Tok))
    (c : ZMod M) (y : Fin l.n → ZMod M) :
    evalPaths (tokAct (M := M) a.emit w) (c • y) ps
      = c • evalPaths (tokAct (M := M) a.emit w) y ps := by
  induction ps with
  | nil => simp [evalPaths]
  | cons p ps ih =>
      show evalOps (tokAct (M := M) a.emit w) (c • y) p
          + evalPaths (tokAct (M := M) a.emit w) (c • y) ps
        = c • (evalOps (tokAct (M := M) a.emit w) y p
            + evalPaths (tokAct (M := M) a.emit w) y ps)
      rw [evalOps_emit_smul, ih, smul_add]

theorem evalPaths_emit_zero (a : Compiler l) (w : ℕ) (ps : List (List Tok)) :
    evalPaths (tokAct (M := M) a.emit w) (0 : Fin l.n → ZMod M) ps = 0 := by
  have h := evalPaths_emit_smul (M := M) a w ps (0 : ZMod M) 0
  simpa using h

/-- Linear-map packaging of `evalPaths (tokAct a.emit w) · ps` for an
arbitrary (not necessarily formula-generated) list `ps` of token paths. -/
def evalPathsLinearMap (a : Compiler l) (w : ℕ) (ps : List (List Tok)) :
    (Fin l.n → ZMod M) →ₗ[ZMod M] (Fin l.n → ZMod M) where
  toFun := fun y => evalPaths (tokAct (M := M) a.emit w) y ps
  map_add' := evalPaths_emit_add (M := M) a w ps
  map_smul' := by
    intro c y
    simpa [smul_eq_mul] using evalPaths_emit_smul (M := M) a w ps c y

theorem evalPathsLinearMap_apply (a : Compiler l) (w : ℕ) (ps : List (List Tok))
    (y : Fin l.n → ZMod M) :
    evalPathsLinearMap (M := M) a w ps y
      = evalPaths (tokAct (M := M) a.emit w) y ps := rfl

/-- **Single-input decomposition for general path lists:** `evalPaths`
of `y` is the sum of its values on the single-supported pieces
`Pi.single i (y i)` of `y`.  Applies to every `ps : List (List Tok)`,
in particular (but not only) to formula paths `f.paths s q`. -/
theorem evalPaths_emit_eq_sum_single (a : Compiler l) (w : ℕ)
    (ps : List (List Tok)) (y : Fin l.n → ZMod M) :
    evalPaths (tokAct (M := M) a.emit w) y ps
      = ∑ i : Fin l.n,
          evalPaths (tokAct (M := M) a.emit w) (Pi.single i (y i)) ps := by
  have hdecomp : y = ∑ i : Fin l.n, Pi.single i (y i) := by
    funext j
    simp [Finset.sum_apply]
  conv_lhs => rw [hdecomp]
  rw [← evalPathsLinearMap_apply (M := M) a w ps]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ => rfl

#print axioms tokAct_emit_add
#print axioms evalOps_emit_add
#print axioms evalOps_emit_smul
#print axioms evalOpsLinearMap
#print axioms evalOps_emit_eq_sum_single
#print axioms evalPaths_emit_add
#print axioms evalPaths_emit_smul
#print axioms evalPathsLinearMap
#print axioms evalPaths_emit_eq_sum_single

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
