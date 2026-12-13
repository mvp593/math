/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativeSumExec

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-! ## Linearity of `contrib` / `runPairs` at the bank level -/

theorem contrib_add_point {K : Type*} [Field K] {P b S : ℕ}
    (s₁ s₂ : TBank P b S K) (p : Fin P) (h : Fin b) (r : Fin S) :
    ∀ pairs : List (Pair b K),
      contrib (fun p' h' r' => s₁ p' h' r' + s₂ p' h' r') p h r pairs
        = contrib s₁ p h r pairs + contrib s₂ p h r pairs := by
  intro pairs
  induction pairs with
  | nil => simp [contrib]
  | cons e rest ih =>
      obtain ⟨h₁, h₂, c⟩ := e
      by_cases hh : h₂ = h <;> simp [contrib, hh, ih] <;> ring

theorem contrib_smul_point {K : Type*} [Field K] {P b S : ℕ} (a : K)
    (s : TBank P b S K) (p : Fin P) (h : Fin b) (r : Fin S) :
    ∀ pairs : List (Pair b K),
      contrib (fun p' h' r' => a * s p' h' r') p h r pairs
        = a * contrib s p h r pairs := by
  intro pairs
  induction pairs with
  | nil => simp [contrib]
  | cons e rest ih =>
      obtain ⟨h₁, h₂, c⟩ := e
      by_cases hh : h₂ = h <;> simp [contrib, hh, ih] <;> ring

theorem runPairs_zero_add_point {K : Type*} [Field K] {P b S : ℕ}
    (s₁ s₂ : TBank P b S K) (pairs : List (Pair b K)) (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs (fun p' h' r' => s₁ p' h' r' + s₂ p' h' r') (fun _ _ _ => 0) pairs p h r
      = runPairs s₁ (fun _ _ _ => 0) pairs p h r
        + runPairs s₂ (fun _ _ _ => 0) pairs p h r := by
  rw [runPairs_apply, runPairs_apply, runPairs_apply,
    contrib_add_point s₁ s₂ p h r pairs]
  simp

theorem runPairs_zero_smul_point {K : Type*} [Field K] {P b S : ℕ} (a : K)
    (s : TBank P b S K) (pairs : List (Pair b K)) (p : Fin P) (h : Fin b) (r : Fin S) :
    runPairs (fun p' h' r' => a * s p' h' r') (fun _ _ _ => 0) pairs p h r
      = a * runPairs s (fun _ _ _ => 0) pairs p h r := by
  rw [runPairs_apply, runPairs_apply, contrib_smul_point a s p h r pairs]
  simp [mul_add]

/-- Flattening a pointwise sum / scalar multiple of banks. -/
theorem toFlat_add_point {K : Type*} [Field K] {P b S : ℕ}
    (s₁ s₂ : TBank P b S K) (i : Fin (P * b * S)) :
    toFlat (fun p h r => s₁ p h r + s₂ p h r) i = toFlat s₁ i + toFlat s₂ i := rfl

theorem toFlat_smul_point {K : Type*} [Field K] {P b S : ℕ} (a : K)
    (s : TBank P b S K) (i : Fin (P * b * S)) :
    toFlat (fun p h r => a * s p h r) i = a * toFlat s i := rfl

/-! ## Each flat operator is linear -/

theorem operator_add (c : Control) (hc : Legal l c) (t : ℕ)
    (y z : Fin l.n → ZMod M) :
    operator (M := M) c hc t (y + z)
      = operator (M := M) c hc t y + operator (M := M) c hc t z := by
  funext j
  have hbank : ∀ p h r,
      runPairs
          (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
            (y + z) (Fin.cast (shape_volume hc) q)))
          (fun _ _ _ => 0) (decodedOf (M := M) c hc) p h r
        = runPairs
            (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
              y (Fin.cast (shape_volume hc) q)))
            (fun _ _ _ => 0) (decodedOf (M := M) c hc) p h r
          + runPairs
            (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
              z (Fin.cast (shape_volume hc) q)))
            (fun _ _ _ => 0) (decodedOf (M := M) c hc) p h r := by
    intro p h r
    have hsrc : (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
            (y + z) (Fin.cast (shape_volume hc) q)) : TBank _ _ _ (ZMod M))
        = fun p' h' r' =>
            ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
              y (Fin.cast (shape_volume hc) q)) p' h' r'
            + ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
              z (Fin.cast (shape_volume hc) q)) p' h' r' := by
      funext p' h' r'
      simp [ofFlat, Pi.add_apply]
    rw [hsrc]
    exact runPairs_zero_add_point _ _ _ p h r
  unfold operator
  simp only [Pi.add_apply]
  rw [← toFlat_add_point]
  congr 1
  funext p h r
  exact hbank p h r

theorem operator_smul (c : Control) (hc : Legal l c) (t : ℕ) (a : ZMod M)
    (y : Fin l.n → ZMod M) :
    operator (M := M) c hc t (a • y) = a • operator (M := M) c hc t y := by
  funext j
  have hbank : ∀ p h r,
      runPairs
          (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
            (a • y) (Fin.cast (shape_volume hc) q)))
          (fun _ _ _ => 0) (decodedOf (M := M) c hc) p h r
        = a * runPairs
            (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
              y (Fin.cast (shape_volume hc) q)))
            (fun _ _ _ => 0) (decodedOf (M := M) c hc) p h r := by
    intro p h r
    have hsrc : (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
            (a • y) (Fin.cast (shape_volume hc) q)) : TBank _ _ _ (ZMod M))
        = fun p' h' r' => a *
            ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
              y (Fin.cast (shape_volume hc) q)) p' h' r' := by
      funext p' h' r'
      simp [ofFlat, Pi.smul_apply, smul_eq_mul]
    rw [hsrc]
    exact runPairs_zero_smul_point a _ _ p h r
  unfold operator
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← toFlat_smul_point]
  congr 1
  funext p h r
  exact hbank p h r

theorem operator_zero (c : Control) (hc : Legal l c) (t : ℕ) :
    operator (M := M) c hc t 0 = 0 := by
  have h := operator_smul (M := M) c hc t (0 : ZMod M) 0
  simpa using h

/-- **Linear-map packaging of one operator.** -/
def operatorLinearMap (c : Control) (hc : Legal l c) (t : ℕ) :
    (Fin l.n → ZMod M) →ₗ[ZMod M] (Fin l.n → ZMod M) where
  toFun := operator (M := M) c hc t
  map_add' := operator_add c hc t
  map_smul' := by
    intro a y
    simpa [smul_eq_mul] using operator_smul (M := M) c hc t a y

theorem operatorLinearMap_apply (c : Control) (hc : Legal l c) (t : ℕ)
    (y : Fin l.n → ZMod M) :
    operatorLinearMap (M := M) c hc t y = operator (M := M) c hc t y := rfl

/-! ## Iterated operators: `runOperators` is linear -/

theorem runOperators_add (t : ℕ) (cs : List {c : Control // Legal l c})
    (y z : Fin l.n → ZMod M) :
    runOperators (M := M) t cs (y + z)
      = runOperators (M := M) t cs y + runOperators (M := M) t cs z := by
  induction cs generalizing y z with
  | nil => rfl
  | cons cc cs ih =>
      show runOperators (M := M) t cs (operator (M := M) cc.1 cc.2 t (y + z))
          = runOperators (M := M) t cs (operator (M := M) cc.1 cc.2 t y)
            + runOperators (M := M) t cs (operator (M := M) cc.1 cc.2 t z)
      rw [operator_add, ih]

theorem runOperators_smul (t : ℕ) (cs : List {c : Control // Legal l c})
    (a : ZMod M) (y : Fin l.n → ZMod M) :
    runOperators (M := M) t cs (a • y) = a • runOperators (M := M) t cs y := by
  induction cs generalizing y with
  | nil => rfl
  | cons cc cs ih =>
      show runOperators (M := M) t cs (operator (M := M) cc.1 cc.2 t (a • y))
          = a • runOperators (M := M) t cs (operator (M := M) cc.1 cc.2 t y)
      rw [operator_smul, ih]

theorem runOperators_zero (t : ℕ) (cs : List {c : Control // Legal l c}) :
    runOperators (M := M) t cs 0 = 0 := by
  have h := runOperators_smul (M := M) t cs (0 : ZMod M) 0
  simpa using h

/-- **Linear-map packaging of `runOperators`.** -/
def runOperatorsLinearMap (t : ℕ) (cs : List {c : Control // Legal l c}) :
    (Fin l.n → ZMod M) →ₗ[ZMod M] (Fin l.n → ZMod M) where
  toFun := runOperators (M := M) t cs
  map_add' := runOperators_add (M := M) t cs
  map_smul' := by
    intro a y
    simpa [smul_eq_mul] using runOperators_smul (M := M) t cs a y

theorem runOperatorsLinearMap_apply (t : ℕ) (cs : List {c : Control // Legal l c})
    (y : Fin l.n → ZMod M) :
    runOperatorsLinearMap (M := M) t cs y = runOperators (M := M) t cs y := rfl

/-! ## Arbitrary ordered sums of program paths are linear -/

/-- The flat map of an arbitrary ordered list of paths, exactly as it
appears on the right-hand side of `Program.exact`:
`y ↦ ∑ p ∈ paths, runOperators t p y` (ordered `List.sum`). -/
def programPathSum (t : ℕ) (paths : List (List {c : Control // Legal l c}))
    (y : Fin l.n → ZMod M) : Fin l.n → ZMod M :=
  (paths.map fun p => runOperators (M := M) t p y).sum

theorem programPathSum_add (t : ℕ) (paths : List (List {c : Control // Legal l c}))
    (y z : Fin l.n → ZMod M) :
    programPathSum (M := M) t paths (y + z)
      = programPathSum (M := M) t paths y + programPathSum (M := M) t paths z := by
  induction paths with
  | nil => simp [programPathSum]
  | cons p paths ih =>
      show runOperators (M := M) t p (y + z) + programPathSum (M := M) t paths (y + z)
          = (runOperators (M := M) t p y + programPathSum (M := M) t paths y)
            + (runOperators (M := M) t p z + programPathSum (M := M) t paths z)
      rw [runOperators_add, ih]
      abel

theorem programPathSum_smul (t : ℕ) (paths : List (List {c : Control // Legal l c}))
    (a : ZMod M) (y : Fin l.n → ZMod M) :
    programPathSum (M := M) t paths (a • y) = a • programPathSum (M := M) t paths y := by
  induction paths with
  | nil => simp [programPathSum]
  | cons p paths ih =>
      show runOperators (M := M) t p (a • y) + programPathSum (M := M) t paths (a • y)
          = a • (runOperators (M := M) t p y + programPathSum (M := M) t paths y)
      rw [runOperators_smul, ih, smul_add]

theorem programPathSum_zero (t : ℕ) (paths : List (List {c : Control // Legal l c})) :
    programPathSum (M := M) t paths 0 = 0 := by
  have h := programPathSum_smul (M := M) t paths (0 : ZMod M) 0
  simpa using h

/-- **Linear-map packaging of an arbitrary ordered sum of program paths.** -/
def programPathSumLinearMap (t : ℕ) (paths : List (List {c : Control // Legal l c})) :
    (Fin l.n → ZMod M) →ₗ[ZMod M] (Fin l.n → ZMod M) where
  toFun := programPathSum (M := M) t paths
  map_add' := programPathSum_add (M := M) t paths
  map_smul' := by
    intro a y
    simpa [smul_eq_mul] using programPathSum_smul (M := M) t paths a y

theorem programPathSumLinearMap_apply (t : ℕ)
    (paths : List (List {c : Control // Legal l c})) (y : Fin l.n → ZMod M) :
    programPathSumLinearMap (M := M) t paths y = programPathSum (M := M) t paths y := rfl

/-- Specialisation to a `Program`: its flat output map (the right-hand
side of `Program.exact`) is linear in the flat input. -/
def programLinearMap (a : Program) (t : ℕ) :
    (Fin a.l.n → ZMod M) →ₗ[ZMod M] (Fin a.l.n → ZMod M) :=
  programPathSumLinearMap (M := M) (l := a.l) t a.paths

theorem programLinearMap_apply (a : Program) (t : ℕ) (y : Fin a.l.n → ZMod M) :
    programLinearMap (M := M) a t y
      = (a.paths.map fun p => runOperators (M := M) t p y).sum := rfl

/-- Single-supported-input check, enabled by linearity: the path-sum map
of `y` is the sum of its values on the single-supported pieces of `y`.
Hence clock/path action may be checked on inputs `Pi.single i a`. -/
theorem programPathSum_eq_sum_single (t : ℕ)
    (paths : List (List {c : Control // Legal l c})) (y : Fin l.n → ZMod M) :
    programPathSum (M := M) t paths y
      = ∑ i : Fin l.n, programPathSum (M := M) t paths (Pi.single i (y i)) := by
  have hdecomp : y = ∑ i : Fin l.n, Pi.single i (y i) := by
    funext j
    simp [Finset.sum_apply]
  conv_lhs => rw [hdecomp]
  rw [← programPathSumLinearMap_apply (M := M) t paths]
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rfl

#print axioms operator_add
#print axioms operator_smul
#print axioms operatorLinearMap
#print axioms runOperators_add
#print axioms runOperatorsLinearMap
#print axioms programPathSum_add
#print axioms programPathSumLinearMap
#print axioms programLinearMap
#print axioms programPathSum_eq_sum_single

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
