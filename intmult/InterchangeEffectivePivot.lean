/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeStar

/-! A deterministic first nonzero pivot for the only existential branch of
the pinned Gaussian star step. -/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace Interchange

open Matrix Matrix.TransvectionStruct Sum

def blockBool {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) : Bool :=
  (List.finRange r).all (fun i => decide (M (inl i) (inr ()) = 0)) &&
    (List.finRange r).all (fun i => decide (M (inr ()) (inl i) = 0))

theorem blockBool_spec {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    blockBool M = true ↔ IsTwoBlockDiagonal M := by
  constructor
  · intro h
    have hb := (Bool.and_eq_true _ _).mp h
    have hleft : ∀ i, M (inl i) (inr ()) = 0 := by
      intro i
      have hi := (List.all_eq_true.mp hb.1) i (List.mem_finRange i)
      exact decide_eq_true_eq.mp hi
    have hright : ∀ i, M (inr ()) (inl i) = 0 := by
      intro i
      have hi := (List.all_eq_true.mp hb.2) i (List.mem_finRange i)
      exact decide_eq_true_eq.mp hi
    constructor
    · ext i j
      cases j
      exact hleft i
    · ext i j
      cases i
      exact hright j
  · intro h
    rcases h with ⟨hleft,hRight⟩
    have h₁ : ∀ i, M (inl i) (inr ()) = 0 := by
      intro i
      have hi := congrFun (congrFun hleft i) ()
      simpa [toBlocks₁₂] using hi
    have h₂ : ∀ i, M (inr ()) (inl i) = 0 := by
      intro i
      have hi := congrFun (congrFun hRight ()) i
      simpa [toBlocks₂₁] using hi
    simp [blockBool, h₁, h₂]

def firstNonzeroPivot {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    Option (Fin r) :=
  (List.finRange r).find? fun i =>
    decide (M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0)

private def clearLastColumn {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
  List.ofFn fun i : Fin r =>
    ⟨inl i, inr (), by simp, -M (inl i) (inr ()) / M (inr ()) (inr ())⟩

private def clearLastRow {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
  List.ofFn fun i : Fin r =>
    ⟨inr (), inl i, by simp, -M (inr ()) (inl i) / M (inr ()) (inr ())⟩

private theorem clear_nonzero_block {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : M (inr ()) (inr ()) ≠ 0) :
    IsTwoBlockDiagonal (((clearLastColumn M).map toMatrix).prod * M *
        ((clearLastRow M).map toMatrix).prod) := by
  have hL : (clearLastColumn M).map toMatrix = Pivot.listTransvecCol M := by
    simp [clearLastColumn, Pivot.listTransvecCol, Function.comp_def]
  have hR : (clearLastRow M).map toMatrix = Pivot.listTransvecRow M := by
    simp [clearLastRow, Pivot.listTransvecRow, Function.comp_def]
  rw [hL, hR]
  exact Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M hM

private theorem clearLastColumn_star {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) : IsStar (clearLastColumn M) := by
  right
  refine ⟨inr (), ?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rfl

private theorem clearLastRow_star {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) : IsStar (clearLastRow M) := by
  left
  refine ⟨inr (), ?_⟩
  intro a ha
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ha
  rfl

/-- Runtime result of the local Gaussian step. The nested lists are the
actual emitted left and right star batches; zero-pivot selection is by find?. -/
def pivotBatchOutput {r : ℕ} (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    List (List (TransvectionStruct (Fin r ⊕ Unit) ℚ)) ×
    List (List (TransvectionStruct (Fin r ⊕ Unit) ℚ)) :=
  if blockBool M then ([], [])
  else if hcorner : M (inr ()) (inr ()) ≠ 0 then
    ([clearLastColumn M], [clearLastRow M])
  else match firstNonzeroPivot M with
    | none => ([], [])
    | some i =>
      if hrow : M (inl i) (inr ()) ≠ 0 then
        let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inr (), inl i, by simp, 1⟩
        ([clearLastColumn (t.toMatrix * M), [t]],
          [clearLastRow (t.toMatrix * M)])
      else
        let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inl i, inr (), by simp, 1⟩
        ([clearLastColumn (M * t.toMatrix)],
          [[t], clearLastRow (M * t.toMatrix)])

theorem firstNonzeroPivot_spec {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (h : ∃ i : Fin r, M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0) :
    ∃ i, firstNonzeroPivot M = some i ∧
      (M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0) := by
  have hs : ((List.finRange r).find? (fun i =>
      decide (M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0))).isSome := by
    apply List.find?_isSome.mpr
    obtain ⟨i, hi⟩ := h
    exact ⟨i, List.mem_finRange _, by simpa using hi⟩
  cases hf : firstNonzeroPivot M with
  | none =>
    change (firstNonzeroPivot M).isSome at hs
    simp [hf] at hs
  | some i =>
    have hfind : (List.finRange r).find? (fun i =>
        decide (M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0)) = some i := by
      simpa [firstNonzeroPivot] using hf
    have hi : M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0 := by
      simpa using List.find?_some hfind
    exact ⟨i, rfl, hi⟩

private theorem pivot_nonzero_stars_explicit {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hM : M (inr ()) (inr ()) ≠ 0) :
    ∃ L R : List (TransvectionStruct (Fin r ⊕ Unit) ℚ),
      IsStar L ∧ IsStar R ∧
      IsTwoBlockDiagonal ((L.map toMatrix).prod * M * (R.map toMatrix).prod) := by
  let L : List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
    List.ofFn fun i : Fin r =>
      ⟨inl i, inr (), by simp, -M (inl i) (inr ()) / M (inr ()) (inr ())⟩
  let R : List (TransvectionStruct (Fin r ⊕ Unit) ℚ) :=
    List.ofFn fun i : Fin r =>
      ⟨inr (), inl i, by simp, -M (inr ()) (inl i) / M (inr ()) (inr ())⟩
  refine ⟨L, R, Or.inr ⟨inr (), ?_⟩, Or.inl ⟨inr (), ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rfl
  · intro a ha
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ha
    rfl
  · have hL : L.map toMatrix = Pivot.listTransvecCol M := by
      simp [L, Pivot.listTransvecCol, Function.comp_def]
    have hR : R.map toMatrix = Pivot.listTransvecRow M := by
      simp [R, Pivot.listTransvecRow, Function.comp_def]
    rw [hL, hR]
    exact Pivot.isTwoBlockDiagonal_listTransvecCol_mul_mul_listTransvecRow M hM

/-- In the zero-bottom-right case, the actual returned batches are built from
the first row/column entry found in `List.finRange`; no witness is chosen. -/
theorem zeroPivot_batches {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ)
    (hblock : ¬ IsTwoBlockDiagonal M) (hz : M (inr ()) (inr ()) = 0) :
    ∃ i, ∃ l r₀ : List (List (TransvectionStruct (Fin r ⊕ Unit) ℚ)),
      firstNonzeroPivot M = some i ∧
      (M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0) ∧
      (∀ s ∈ l, IsStar s) ∧ (∀ s ∈ r₀, IsStar s) ∧
      l.length + r₀.length ≤ 3 ∧
      IsTwoBlockDiagonal ((l.flatten.map toMatrix).prod * M *
        (r₀.flatten.map toMatrix).prod) := by
  have h : ∃ i : Fin r, M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0 := by
    contrapose! hblock
    constructor
    · ext i u
      cases u
      exact hblock i |>.1
    · ext u i
      cases u
      exact hblock i |>.2
  obtain ⟨i, hf, hi⟩ := firstNonzeroPivot_spec M h
  rcases hi with hrow | hcol
  · let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inr (), inl i, by simp, 1⟩
    have hp : (t.toMatrix * M) (inr ()) (inr ()) ≠ 0 := by
      simpa [t, hz] using hrow
    obtain ⟨l, r₀, hl, hr, hb⟩ := pivot_nonzero_stars_explicit _ hp
    refine ⟨i, [l, [t]], [r₀], hf, Or.inl hrow, ?_, ?_, by simp, ?_⟩
    · simp [hl, isStar_singleton]
    · simpa using hr
    · simpa [Matrix.mul_assoc] using hb
  · let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inl i, inr (), by simp, 1⟩
    have hp : (M * t.toMatrix) (inr ()) (inr ()) ≠ 0 := by
      simpa [t, hz] using hcol
    obtain ⟨l, r₀, hl, hr, hb⟩ := pivot_nonzero_stars_explicit _ hp
    refine ⟨i, [l], [[t], r₀], hf, Or.inr hcol, ?_, ?_, by simp, ?_⟩
    · simpa using hl
    · simp [hr, isStar_singleton]
    · simpa [Matrix.mul_assoc] using hb

theorem pivotBatchOutput_spec {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    let out := pivotBatchOutput M
    (∀ s ∈ out.1, IsStar s) ∧ (∀ s ∈ out.2, IsStar s) ∧
      out.1.length + out.2.length ≤ 3 ∧
      IsTwoBlockDiagonal ((out.1.flatten.map toMatrix).prod * M *
        (out.2.flatten.map toMatrix).prod) := by
  by_cases hblock : blockBool M = true
  · have hb : IsTwoBlockDiagonal M := blockBool_spec M |>.mp hblock
    simp [pivotBatchOutput, hblock, hb]
  · have hblockFalse : blockBool M = false := by
      cases h : blockBool M <;> simp_all
    by_cases hcorner : M (inr ()) (inr ()) ≠ 0
    · simp [pivotBatchOutput, hblockFalse, hcorner, clearLastColumn_star,
        clearLastRow_star, clear_nonzero_block M hcorner]
    · have hz : M (inr ()) (inr ()) = 0 := by
        by_contra hne
        exact hcorner hne
      have hnot : ¬ IsTwoBlockDiagonal M := fun hm => hblock (blockBool_spec M |>.mpr hm)
      have hcross : ∃ i : Fin r,
          M (inl i) (inr ()) ≠ 0 ∨ M (inr ()) (inl i) ≠ 0 := by
        contrapose! hnot
        constructor
        · ext i u
          cases u
          exact hnot i |>.1
        · ext u i
          cases u
          exact hnot i |>.2
      obtain ⟨i,hfind,hi⟩ := firstNonzeroPivot_spec M hcross
      by_cases hrow : M (inl i) (inr ()) ≠ 0
      · let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inr (), inl i, by simp, 1⟩
        have hp : (t.toMatrix * M) (inr ()) (inr ()) ≠ 0 := by
          simpa [t, hz] using hrow
        simp [pivotBatchOutput, hblockFalse, hcorner, hfind, hrow,
          clearLastColumn_star, clearLastRow_star, isStar_singleton]
        have hc := clear_nonzero_block (t.toMatrix * M) hp
        simpa [t, Matrix.mul_assoc] using hc
      · have hcol : M (inr ()) (inl i) ≠ 0 := hi.resolve_left hrow
        have hrowFalse : ¬ M (inl i) (inr ()) ≠ 0 := hrow
        let t : TransvectionStruct (Fin r ⊕ Unit) ℚ := ⟨inl i, inr (), by simp, 1⟩
        have hp : (M * t.toMatrix) (inr ()) (inr ()) ≠ 0 := by
          simpa [t, hz] using hcol
        simp [pivotBatchOutput, hblockFalse, hcorner, hfind, hrowFalse,
          clearLastColumn_star, clearLastRow_star, isStar_singleton]
        have hc := clear_nonzero_block (M * t.toMatrix) hp
        simpa [t, Matrix.mul_assoc] using hc

/-- Smallest nontrivial pivot witness: a 2×2 matrix whose top-right entry is
one and whose proposed bottom-right pivot is zero. -/
def samplePivotMatrix : Matrix (Fin 1 ⊕ Unit) (Fin 1 ⊕ Unit) ℚ
  | .inl _, .inl _ => 0
  | .inl _, .inr _ => 1
  | .inr _, .inl _ => 0
  | .inr _, .inr _ => 0

theorem samplePivot_found : firstNonzeroPivot samplePivotMatrix = some 0 := by
  have hrange : List.finRange 1 = [0] := by decide
  simp [firstNonzeroPivot, samplePivotMatrix, hrange]

theorem samplePivot_output_spec :
    let out := pivotBatchOutput samplePivotMatrix
    (∀ s ∈ out.1, IsStar s) ∧ (∀ s ∈ out.2, IsStar s) ∧
      out.1.length + out.2.length ≤ 3 ∧
      IsTwoBlockDiagonal ((out.1.flatten.map toMatrix).prod * samplePivotMatrix *
        (out.2.flatten.map toMatrix).prod) :=
  pivotBatchOutput_spec samplePivotMatrix

/-- The complete one-frame pivot ledger, with its zero-pivot repair taken
from `firstNonzeroPivot`. -/
theorem pivot_stars_find {r : ℕ}
    (M : Matrix (Fin r ⊕ Unit) (Fin r ⊕ Unit) ℚ) :
    ∃ L R : List (List (TransvectionStruct (Fin r ⊕ Unit) ℚ)),
      (∀ s ∈ L, IsStar s) ∧ (∀ s ∈ R, IsStar s) ∧ L.length + R.length ≤ 3 ∧
      IsTwoBlockDiagonal ((L.flatten.map toMatrix).prod * M *
        (R.flatten.map toMatrix).prod) := by
  by_cases hd : IsTwoBlockDiagonal M
  · exact ⟨[], [], by simp, by simp, by simp, by simpa using hd⟩
  by_cases hz : M (inr ()) (inr ()) = 0
  · obtain ⟨i,l,r₀,hfind,hi,hl,hr,hc,hb⟩ := zeroPivot_batches M hd hz
    exact ⟨l,r₀,hl,hr,hc,hb⟩
  · obtain ⟨l,r₀,hl,hr,hb⟩ := pivot_nonzero_stars_explicit M hz
    exact ⟨[l],[r₀],by simpa,by simpa,by simp,by simpa using hb⟩

/-- The explicit successor decomposition of finite indices, using the final
index for the `Unit` summand. -/
def finSuccSumUnit (r : ℕ) : Fin (r+1) ≃ Fin r ⊕ Unit where
  toFun i := if h : i.val < r then Sum.inl ⟨i.val,h⟩ else Sum.inr ()
  invFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr _ => ⟨r, by omega⟩
  left_inv i := by
    apply Fin.ext
    simp only [Equiv.coe_fn_mk]
    split_ifs <;> simp_all <;> omega
  right_inv x := by
    cases x with
    | inl i =>
      simp only [Equiv.coe_fn_mk]
      simp [i.isLt]
    | inr u =>
      simp only [Equiv.coe_fn_mk]
      simp

end Interchange
end NearSquareRoot
end Computability
end OAI
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
