/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilLayout
import AdaptiveNativePencilScalar
import AdaptiveNativePencilBounds

/-!
# Large-radix product over the sum occurrences of a pencil formula

For a phase-radix function `phaseRadix : ℕ → ℕ`, specified on positive
radices by `0 < phaseRadix b ≤ b` (the local tile of chapter 03 §2 /
completion-proof chapter 04 §3 works with at most `b0` enabled phase
coordinates for a clock digit of radix `b0`), define the *actual* product

  `largeRadixProd phaseRadix f = ∏ over sum occurrences (b * b * h)`,

`b` being the stage length of the sum node and `h = phaseRadix b`, by
structural recursion on the formula: leaves contribute `1`, products
multiply the two sub-products, and a sum node contributes the extra
factor `b * b * phaseRadix b`.  For a valid formula the product is
positive, and with `G = f.grade`,

  `Nat.clog 2 (largeRadixProd phaseRadix f)
      ≤ 3 * f.treeSize * Nat.clog 2 f.grade`,

because every node radix satisfies `b ≤ G ≤ 2 ^ Nat.clog 2 G`, each sum
occurrence contributes at most `(2 ^ Nat.clog 2 G) ^ 3`, and there are at
most `f.treeSize` occurrences counted with multiplicity along the tree
(the bound is proved with the uniform exponent `3 * f.treeSize`).
Validity gives `f.stageLen = f.grade` (existing lemma
`Formula.stageLen_eq_grade_of_valid`) and `0 < f.grade` (existing lemma
`Formula.grade_pos`).
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.NativePairLoop.Path

/-- Specification of a phase-radix function: at every positive radix `b`
it selects a positive number `h = phaseRadix b` of phase coordinates,
`0 < h ≤ b`. -/
def PhaseRadixSpec (phaseRadix : ℕ → ℕ) : Prop :=
  ∀ b : ℕ, 0 < b → 0 < phaseRadix b ∧ phaseRadix b ≤ b

/-- The actual product of `b * b * h` over all sum occurrences of `f`,
where `b` is the sum node's stage length (its radix) and
`h = phaseRadix b`, by structural recursion on `f`. -/
def largeRadixProd (phaseRadix : ℕ → ℕ) : Formula → ℕ
  | .leaf _ => 1
  | .prod u v => largeRadixProd phaseRadix u * largeRadixProd phaseRadix v
  | .sum _ b u v =>
      (b * b * phaseRadix b) *
        largeRadixProd phaseRadix u * largeRadixProd phaseRadix v

/-- At a sum node of a valid formula, the radix is positive and bounded
by the grade of the whole formula: validity gives
`b = max u.stageLen v.stageLen = max u.grade v.grade = grade (sum …)`. -/
theorem sum_radix_pos_le_grade {id b : ℕ} {u v : Formula}
    (hu : u.valid) (hv : v.valid)
    (hb : b = max u.stageLen v.stageLen) :
    0 < b ∧ b ≤ (Formula.sum id b u v).grade := by
  have hpos : 0 < u.stageLen := by
    rw [Formula.stageLen_eq_grade_of_valid u hu]
    exact Formula.grade_pos u
  constructor
  · rw [hb]; exact lt_of_lt_of_le hpos (le_max_left _ _)
  · simp only [Formula.grade]
    rw [hb, Formula.stageLen_eq_grade_of_valid u hu,
      Formula.stageLen_eq_grade_of_valid v hv]

/-- Positivity of the large-radix product for a valid formula. -/
theorem largeRadixProd_pos {phaseRadix : ℕ → ℕ} (hspec : PhaseRadixSpec phaseRadix)
    (f : Formula) (hf : f.valid) : 0 < largeRadixProd phaseRadix f := by
  induction f with
  | leaf _ => simp [largeRadixProd]
  | prod u v ihu ihv =>
    obtain ⟨hu, hv⟩ := hf
    simp only [largeRadixProd]
    exact Nat.mul_pos (ihu hu) (ihv hv)
  | sum id b u v ihu ihv =>
    obtain ⟨hu, hv, hb⟩ := hf
    obtain ⟨hbpos, -⟩ := sum_radix_pos_le_grade (id := id) hu hv hb
    obtain ⟨hhpos, -⟩ := hspec b hbpos
    simp only [largeRadixProd]
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hbpos hbpos) hhpos)
      (ihu hu)) (ihv hv)

/-- Uniform power bound: for every `G` above `f.grade`, the product is at
most `(2 ^ Nat.clog 2 G) ^ (3 * f.treeSize)`.  The induction keeps the
same `G` at every subtree, using `grade u ≤ grade f` at products and
sums. -/
theorem largeRadixProd_le_pow {phaseRadix : ℕ → ℕ} (hspec : PhaseRadixSpec phaseRadix)
    (f : Formula) (hf : f.valid) {G : ℕ} (hG : f.grade ≤ G) :
    largeRadixProd phaseRadix f ≤ (2 ^ Nat.clog 2 G) ^ (3 * f.treeSize) := by
  induction f with
  | leaf _ =>
    simp only [largeRadixProd]
    exact Nat.one_le_pow _ _ Nat.one_le_two_pow
  | prod u v ihu ihv =>
    obtain ⟨hu, hv⟩ := hf
    have hgu : u.grade ≤ G := by
      have h : u.grade + v.grade ≤ G := hG
      omega
    have hgv : v.grade ≤ G := by
      have h : u.grade + v.grade ≤ G := hG
      omega
    have hB : 1 ≤ 2 ^ Nat.clog 2 G := Nat.one_le_two_pow
    calc largeRadixProd phaseRadix (.prod u v)
        = largeRadixProd phaseRadix u * largeRadixProd phaseRadix v := rfl
      _ ≤ (2 ^ Nat.clog 2 G) ^ (3 * u.treeSize) *
            (2 ^ Nat.clog 2 G) ^ (3 * v.treeSize) :=
          Nat.mul_le_mul (ihu hu hgu) (ihv hv hgv)
      _ = (2 ^ Nat.clog 2 G) ^ (3 * u.treeSize + 3 * v.treeSize) := by
          rw [pow_add]
      _ ≤ (2 ^ Nat.clog 2 G) ^ (3 * (Formula.prod u v).treeSize) := by
          apply Nat.pow_le_pow_right hB
          simp only [Formula.treeSize]
          omega
  | sum id b u v ihu ihv =>
    obtain ⟨hu, hv, hb⟩ := hf
    have hgu : u.grade ≤ G := by
      have hle : u.grade ≤ (Formula.sum id b u v).grade := by
        simp only [Formula.grade]; exact le_max_left _ _
      exact le_trans hle hG
    have hgv : v.grade ≤ G := by
      have hle : v.grade ≤ (Formula.sum id b u v).grade := by
        simp only [Formula.grade]; exact le_max_right _ _
      exact le_trans hle hG
    obtain ⟨hbpos, hbgrade⟩ := sum_radix_pos_le_grade (id := id) hu hv hb
    obtain ⟨hhpos, hhle⟩ := hspec b hbpos
    have hbG : b ≤ 2 ^ Nat.clog 2 G :=
      le_trans (le_trans hbgrade hG) (Nat.le_pow_clog (by decide) G)
    have hfac : b * b * phaseRadix b ≤ (2 ^ Nat.clog 2 G) ^ 3 := by
      calc b * b * phaseRadix b ≤ b * b * b :=
            Nat.mul_le_mul_left _ hhle
        _ ≤ (2 ^ Nat.clog 2 G) * (2 ^ Nat.clog 2 G) * (2 ^ Nat.clog 2 G) :=
            Nat.mul_le_mul (Nat.mul_le_mul hbG hbG) hbG
        _ = (2 ^ Nat.clog 2 G) ^ 3 := by ring
    have hB : 1 ≤ 2 ^ Nat.clog 2 G := Nat.one_le_two_pow
    calc largeRadixProd phaseRadix (.sum id b u v)
        = (b * b * phaseRadix b) * largeRadixProd phaseRadix u *
            largeRadixProd phaseRadix v := rfl
      _ ≤ (2 ^ Nat.clog 2 G) ^ 3 * (2 ^ Nat.clog 2 G) ^ (3 * u.treeSize) *
            (2 ^ Nat.clog 2 G) ^ (3 * v.treeSize) :=
          Nat.mul_le_mul (Nat.mul_le_mul hfac (ihu hu hgu)) (ihv hv hgv)
      _ = (2 ^ Nat.clog 2 G) ^ (3 + 3 * u.treeSize + 3 * v.treeSize) := by
          rw [pow_add, pow_add]
      _ = (2 ^ Nat.clog 2 G) ^ (3 * (Formula.sum id b u v).treeSize) := by
          congr 2
          simp only [Formula.treeSize]
          ring

/-- The main clog bound: `Nat.clog 2` of the large-radix product is at
most `3 * f.treeSize * Nat.clog 2 f.grade`. -/
theorem largeRadixProd_clog_le {phaseRadix : ℕ → ℕ} (hspec : PhaseRadixSpec phaseRadix)
    (f : Formula) (hf : f.valid) :
    Nat.clog 2 (largeRadixProd phaseRadix f) ≤
      3 * f.treeSize * Nat.clog 2 f.grade := by
  have hle : largeRadixProd phaseRadix f ≤
      2 ^ (3 * f.treeSize * Nat.clog 2 f.grade) := by
    calc largeRadixProd phaseRadix f
        ≤ (2 ^ Nat.clog 2 f.grade) ^ (3 * f.treeSize) :=
          largeRadixProd_le_pow hspec f hf (le_refl _)
      _ = 2 ^ (3 * f.treeSize * Nat.clog 2 f.grade) := by
          rw [← pow_mul]
          congr 1
          ring
  exact Nat.clog_le_of_le_pow hle

/-- Package: for a valid formula and a specified phase radix, the actual
product of `b * b * h` over its sum occurrences is positive and its
binary ceiling logarithm is at most
`3 * f.treeSize * Nat.clog 2 f.grade`. -/
theorem largeRadixProd_pos_and_clog_le {phaseRadix : ℕ → ℕ}
    (hspec : PhaseRadixSpec phaseRadix) (f : Formula) (hf : f.valid) :
    0 < largeRadixProd phaseRadix f ∧
      Nat.clog 2 (largeRadixProd phaseRadix f) ≤
        3 * f.treeSize * Nat.clog 2 f.grade :=
  ⟨largeRadixProd_pos hspec f hf, largeRadixProd_clog_le hspec f hf⟩

#print axioms PhaseRadixSpec
#print axioms largeRadixProd
#print axioms sum_radix_pos_le_grade
#print axioms largeRadixProd_pos
#print axioms largeRadixProd_le_pow
#print axioms largeRadixProd_clog_le
#print axioms largeRadixProd_pos_and_clog_le

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
