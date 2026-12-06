/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessScalarPrepRows
import Quartic.SourceDetectorPowers

/-!
# Filling the detector-0 packed factor and product rows

The fill changes only coordinates 190–201. Given the already assigned trace
pair and nonzero inverse weight, it realizes indexed rows 160–173 and leaves
every other row unchanged.
-/

namespace Quartic.Detector
noncomputable section

/-! ## 1. The twelve stored coordinates and the fill -/

/-- The twelve stored coordinates of the packed block: the four packed factors
and the two packed products, in order. -/
def circuitCoord : Fin 12 → Fin 258 :=
  ![190, 191, 192, 193, 194, 195, 196, 197, 198, 199, 200, 201]

theorem circuitCoord_injective : Function.Injective circuitCoord := by decide +kernel

/-- The twelve coordinates carrying the packed block. -/
def circuitSupport : Finset (Fin 258) := Finset.univ.image circuitCoord

theorem mem_circuitSupport {j : Fin 258} :
    j ∈ circuitSupport ↔ ∃ k : Fin 12, circuitCoord k = j := by
  simp [circuitSupport]

theorem card_circuitSupport : circuitSupport.card = 12 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The packed block and the twenty-one preparation coordinates are disjoint. -/
theorem disjoint_circuitSupport_detectorPrepSupport :
    Disjoint circuitSupport detectorPrepSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Overwrite the packed block; every other coordinate is inherited from `x`. -/
def circuitFill (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 12, circuitCoord k = j then vals (Classical.choose h) else x j

theorem circuitFill_coord (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) (k : Fin 12) :
    circuitFill x vals (circuitCoord k) = vals k := by
  unfold circuitFill
  have h : ∃ k' : Fin 12, circuitCoord k' = circuitCoord k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := circuitCoord_injective (Classical.choose_spec h)
  rw [hk]

theorem circuitFill_off (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 12, circuitCoord k ≠ j) : circuitFill x vals j = x j := by
  unfold circuitFill
  rw [dite_eq_right (by rintro ⟨k, hk⟩; exact h k hk)]

/-- Agreement off the packed block. -/
theorem circuitFill_eq_self (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) {j : Fin 258}
    (h : j ∉ circuitSupport) : circuitFill x vals j = x j := by
  refine circuitFill_off x vals (fun k hk => h ?_)
  rw [← hk]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-! ## 2. The explicit factor, product and trace data -/

/-- The packed factor numerator of counter `k`: the v21 factor with the inverse
weight `x 143` cleared, read off the two factor rows of that counter
(`(161,162) (163,164) (165,166) (167,168)` of the authoritative table). -/
def packedNumerator (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  ![(x 86 * x 86 + 8 * x 87 * x 87 + x 129 * x 143 + x 142 * x 186 + x 143 * x 143
        + x 247 * x 255,
      2 * x 130 * x 143 + x 142 * x 187 - 4 * x 86 * x 87 + x 248 * x 255),
    (x 84 * x 143 + x 88 * x 88 + 8 * x 89 * x 89 + x 121 * x 142 + x 143 * x 143
        + x 249 * x 255,
      -2 * x 85 * x 143 - 4 * x 88 * x 89 + 2 * x 122 * x 142 + x 250 * x 255),
    (x 90 * x 90 + 8 * x 91 * x 91 + x 119 * x 142 + x 143 * x 143 + x 143 * x 188
        + x 251 * x 255,
      -4 * x 90 * x 91 + 2 * x 120 * x 142 + x 143 * x 189 + x 252 * x 255),
    (x 92 * x 92 + 8 * x 93 * x 93 + x 117 * x 142 + x 123 * x 143 + x 143 * x 143
        + x 253 * x 255,
      -4 * x 92 * x 93 + 2 * x 118 * x 142 + 2 * x 124 * x 143 + x 254 * x 255)] k

/-- The components of the packed numerator, written out (definitionally). -/
theorem packedNumerator_zero_fst (x : Fin 258 → ℚ) :
    (packedNumerator x 0).1 = x 86 * x 86 + 8 * x 87 * x 87 + x 129 * x 143
      + x 142 * x 186 + x 143 * x 143 + x 247 * x 255 := rfl

theorem packedNumerator_zero_snd (x : Fin 258 → ℚ) :
    (packedNumerator x 0).2 = 2 * x 130 * x 143 + x 142 * x 187 - 4 * x 86 * x 87
      + x 248 * x 255 := rfl

theorem packedNumerator_one_fst (x : Fin 258 → ℚ) :
    (packedNumerator x 1).1 = x 84 * x 143 + x 88 * x 88 + 8 * x 89 * x 89
      + x 121 * x 142 + x 143 * x 143 + x 249 * x 255 := rfl

theorem packedNumerator_one_snd (x : Fin 258 → ℚ) :
    (packedNumerator x 1).2 = -2 * x 85 * x 143 - 4 * x 88 * x 89 + 2 * x 122 * x 142
      + x 250 * x 255 := rfl

theorem packedNumerator_two_fst (x : Fin 258 → ℚ) :
    (packedNumerator x 2).1 = x 90 * x 90 + 8 * x 91 * x 91 + x 119 * x 142
      + x 143 * x 143 + x 143 * x 188 + x 251 * x 255 := rfl

theorem packedNumerator_two_snd (x : Fin 258 → ℚ) :
    (packedNumerator x 2).2 = -4 * x 90 * x 91 + 2 * x 120 * x 142 + x 143 * x 189
      + x 252 * x 255 := rfl

theorem packedNumerator_three_fst (x : Fin 258 → ℚ) :
    (packedNumerator x 3).1 = x 92 * x 92 + 8 * x 93 * x 93 + x 117 * x 142
      + x 123 * x 143 + x 143 * x 143 + x 253 * x 255 := rfl

theorem packedNumerator_three_snd (x : Fin 258 → ℚ) :
    (packedNumerator x 3).2 = -4 * x 92 * x 93 + 2 * x 118 * x 142 + 2 * x 124 * x 143
      + x 254 * x 255 := rfl

/-- Multiplication of packed pairs, i.e. of the quadratic presentation
`a + b√2`. -/
def pairMul (u v : ℚ × ℚ) : ℚ × ℚ :=
  (u.1 * v.1 + 2 * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Scaling of a packed pair. -/
def pairScale (s : ℚ) (u : ℚ × ℚ) : ℚ × ℚ := (s * u.1, s * u.2)

/-- The packed factor of counter `k`: its cleared numerator divided by the
inverse factor weight `x 143`. -/
def packedFactor (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  pairScale (1 / x 143) (packedNumerator x k)

/-- The first packed product: the product of the first two packed factors,
divided again by the inverse factor weight. -/
def midProductOne (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairScale (1 / x 143) (pairMul (packedFactor x 0) (packedFactor x 1))

/-- The second packed product. -/
def midProductTwo (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairScale (1 / x 143) (pairMul (packedFactor x 2) (midProductOne x))

/-- The product of all four packed factors, i.e. the stored trace pair of the
detector. -/
def packedTrace (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairScale (1 / x 143) (pairMul (packedFactor x 3) (midProductTwo x))

/-- The components of the packed factors, written out (definitionally). -/
theorem packedFactor_fst (x : Fin 258 → ℚ) (k : Fin 4) :
    (packedFactor x k).1 = (1 / x 143) * (packedNumerator x k).1 := rfl

theorem packedFactor_snd (x : Fin 258 → ℚ) (k : Fin 4) :
    (packedFactor x k).2 = (1 / x 143) * (packedNumerator x k).2 := rfl

/-- The components of the first packed product (definitionally). -/
theorem midProductOne_fst (x : Fin 258 → ℚ) :
    (midProductOne x).1 = (1 / x 143) * ((packedFactor x 0).1 * (packedFactor x 1).1
      + 2 * (packedFactor x 0).2 * (packedFactor x 1).2) := rfl

theorem midProductOne_snd (x : Fin 258 → ℚ) :
    (midProductOne x).2 = (1 / x 143) * ((packedFactor x 0).1 * (packedFactor x 1).2
      + (packedFactor x 0).2 * (packedFactor x 1).1) := rfl

/-- The components of the second packed product (definitionally). -/
theorem midProductTwo_fst (x : Fin 258 → ℚ) :
    (midProductTwo x).1 = (1 / x 143) * ((packedFactor x 2).1 * (midProductOne x).1
      + 2 * (packedFactor x 2).2 * (midProductOne x).2) := rfl

theorem midProductTwo_snd (x : Fin 258 → ℚ) :
    (midProductTwo x).2 = (1 / x 143) * ((packedFactor x 2).1 * (midProductOne x).2
      + (packedFactor x 2).2 * (midProductOne x).1) := rfl

/-- The components of the packed trace, i.e. of the product of all four factors
(definitionally). -/
theorem packedTrace_fst (x : Fin 258 → ℚ) :
    (packedTrace x).1 = (1 / x 143) * ((packedFactor x 3).1 * (midProductTwo x).1
      + 2 * (packedFactor x 3).2 * (midProductTwo x).2) := rfl

theorem packedTrace_snd (x : Fin 258 → ℚ) :
    (packedTrace x).2 = (1 / x 143) * ((packedFactor x 3).1 * (midProductTwo x).2
      + (packedFactor x 3).2 * (midProductTwo x).1) := rfl

/-- The twelve values assigned to the packed block. -/
def circuitVals (x : Fin 258 → ℚ) : Fin 12 → ℚ :=
  ![(packedFactor x 0).1, (packedFactor x 0).2, (packedFactor x 1).1,
    (packedFactor x 1).2, (packedFactor x 2).1, (packedFactor x 2).2,
    (packedFactor x 3).1, (packedFactor x 3).2, (midProductOne x).1,
    (midProductOne x).2, (midProductTwo x).1, (midProductTwo x).2]

/-- The packed-block assignment of `x`. -/
def circuitAssign (x : Fin 258 → ℚ) : Fin 258 → ℚ := circuitFill x (circuitVals x)

/-! ## 3. Reading the constructed coordinates back -/

section Values

variable (x : Fin 258 → ℚ)
theorem circuitAssign_190 : circuitAssign x 190 = (packedFactor x 0).1 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 0
theorem circuitAssign_191 : circuitAssign x 191 = (packedFactor x 0).2 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 1
theorem circuitAssign_192 : circuitAssign x 192 = (packedFactor x 1).1 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 2
theorem circuitAssign_193 : circuitAssign x 193 = (packedFactor x 1).2 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 3
theorem circuitAssign_194 : circuitAssign x 194 = (packedFactor x 2).1 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 4
theorem circuitAssign_195 : circuitAssign x 195 = (packedFactor x 2).2 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 5
theorem circuitAssign_196 : circuitAssign x 196 = (packedFactor x 3).1 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 6
theorem circuitAssign_197 : circuitAssign x 197 = (packedFactor x 3).2 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 7
theorem circuitAssign_198 : circuitAssign x 198 = (midProductOne x).1 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 8
theorem circuitAssign_199 : circuitAssign x 199 = (midProductOne x).2 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 9
theorem circuitAssign_200 : circuitAssign x 200 = (midProductTwo x).1 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 10
theorem circuitAssign_201 : circuitAssign x 201 = (midProductTwo x).2 := by
  simpa [circuitAssign, circuitCoord, circuitVals] using
    circuitFill_coord x (circuitVals x) 11

theorem circuitAssign_off_84 : circuitAssign x 84 = x 84 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_85 : circuitAssign x 85 = x 85 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_86 : circuitAssign x 86 = x 86 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_87 : circuitAssign x 87 = x 87 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_88 : circuitAssign x 88 = x 88 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_89 : circuitAssign x 89 = x 89 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_90 : circuitAssign x 90 = x 90 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_91 : circuitAssign x 91 = x 91 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_92 : circuitAssign x 92 = x 92 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_93 : circuitAssign x 93 = x 93 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_117 : circuitAssign x 117 = x 117 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_118 : circuitAssign x 118 = x 118 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_119 : circuitAssign x 119 = x 119 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_120 : circuitAssign x 120 = x 120 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_121 : circuitAssign x 121 = x 121 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_122 : circuitAssign x 122 = x 122 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_123 : circuitAssign x 123 = x 123 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_124 : circuitAssign x 124 = x 124 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_129 : circuitAssign x 129 = x 129 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_130 : circuitAssign x 130 = x 130 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_142 : circuitAssign x 142 = x 142 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_143 : circuitAssign x 143 = x 143 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_144 : circuitAssign x 144 = x 144 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_145 : circuitAssign x 145 = x 145 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_186 : circuitAssign x 186 = x 186 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_187 : circuitAssign x 187 = x 187 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_188 : circuitAssign x 188 = x 188 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_189 : circuitAssign x 189 = x 189 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_247 : circuitAssign x 247 = x 247 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_248 : circuitAssign x 248 = x 248 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_249 : circuitAssign x 249 = x 249 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_250 : circuitAssign x 250 = x 250 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_251 : circuitAssign x 251 = x 251 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_252 : circuitAssign x 252 = x 252 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_253 : circuitAssign x 253 = x 253 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_254 : circuitAssign x 254 = x 254 :=
  circuitFill_eq_self x _ (by decide +kernel)
theorem circuitAssign_off_255 : circuitAssign x 255 = x 255 :=
  circuitFill_eq_self x _ (by decide +kernel)



end Values

/-! ## 4. The field interpretation of the packed numerator -/

private theorem rat_pair (a : ℚ) : algebraMap ℚ SourceField a = sourcePair a 0 := by
  simp [sourcePair]

private theorem pair_ext {a b c d : ℚ} (h₁ : a = c) (h₂ : b = d) :
    sourcePair a b = sourcePair c d := by rw [h₁, h₂]

private theorem pair_inj' {a b c d : ℚ} (h : sourcePair a b = sourcePair c d) :
    a = c ∧ b = d := by
  have h' : sourcePair (a - c) (b - d) = 0 := by rw [← SourcePair.sub, h, sub_self]
  obtain ⟨h₁, h₂⟩ := (SourcePair.eq_zero (a - c) (b - d)).mp h'
  exact ⟨sub_eq_zero.mp h₁, sub_eq_zero.mp h₂⟩

private theorem pair_scale_rat (s a b : ℚ) :
    algebraMap ℚ SourceField s * sourcePair a b = sourcePair (s * a) (s * b) := by
  simp only [sourcePair, map_mul]; ring

/-- The pair presentations of the four selector coordinates (definitionally). -/
private theorem deepPair_zero (x : Fin 258 → ℚ) : deepPair x 0 = (x 247, x 248) := rfl
private theorem deepPair_one (x : Fin 258 → ℚ) : deepPair x 1 = (x 249, x 250) := rfl
private theorem deepPair_two (x : Fin 258 → ℚ) : deepPair x 2 = (x 251, x 252) := rfl
private theorem deepPair_three (x : Fin 258 → ℚ) : deepPair x 3 = (x 253, x 254) := rfl
private theorem middlePair_zero (x : Fin 258 → ℚ) : middlePair x 0 = (x 186, x 187) := rfl
private theorem middlePair_one (x : Fin 258 → ℚ) : middlePair x 1 = (x 121, 2 * x 122) := rfl
private theorem middlePair_two (x : Fin 258 → ℚ) : middlePair x 2 = (x 119, 2 * x 120) := rfl
private theorem middlePair_three (x : Fin 258 → ℚ) : middlePair x 3 = (x 117, 2 * x 118) := rfl
private theorem lowPair_zero (x : Fin 258 → ℚ) : lowPair x 0 = (x 129, 2 * x 130) := rfl
private theorem lowPair_one (x : Fin 258 → ℚ) : lowPair x 1 = (x 84, -(2 * x 85)) := rfl
private theorem lowPair_two (x : Fin 258 → ℚ) : lowPair x 2 = (x 188, x 189) := rfl
private theorem lowPair_three (x : Fin 258 → ℚ) : lowPair x 3 = (x 123, 2 * x 124) := rfl
private theorem altPair_zero (x : Fin 258 → ℚ) : altPair x 0 = (x 86, -(2 * x 87)) := rfl
private theorem altPair_one (x : Fin 258 → ℚ) : altPair x 1 = (x 88, -(2 * x 89)) := rfl
private theorem altPair_two (x : Fin 258 → ℚ) : altPair x 2 = (x 90, -(2 * x 91)) := rfl
private theorem altPair_three (x : Fin 258 → ℚ) : altPair x 3 = (x 92, -(2 * x 93)) := rfl

private theorem clearedFactor_pair_zero (x : Fin 258 → ℚ) :
    sourcePair (packedNumerator x 0).1 (packedNumerator x 0).2 =
      algebraMap ℚ SourceField (x 143 ^ 2)
        + algebraMap ℚ SourceField (x 255) * sourcePair (deepPair x 0).1 (deepPair x 0).2
        + algebraMap ℚ SourceField (x 142) * sourcePair (middlePair x 0).1 (middlePair x 0).2
        + algebraMap ℚ SourceField (x 143) * sourcePair (lowPair x 0).1 (lowPair x 0).2
        + (sourcePair (altPair x 0).1 (altPair x 0).2) ^ 2 := by
  rw [packedNumerator_zero_fst, packedNumerator_zero_snd,
    deepPair_zero, middlePair_zero, lowPair_zero, altPair_zero,
    rat_pair, pair_scale_rat, pair_scale_rat, pair_scale_rat, sourcePair_sq,
    SourcePair.add, SourcePair.add, SourcePair.add, SourcePair.add]
  refine pair_ext ?_ ?_ <;> ring

private theorem clearedFactor_pair_one (x : Fin 258 → ℚ) :
    sourcePair (packedNumerator x 1).1 (packedNumerator x 1).2 =
      algebraMap ℚ SourceField (x 143 ^ 2)
        + algebraMap ℚ SourceField (x 255) * sourcePair (deepPair x 1).1 (deepPair x 1).2
        + algebraMap ℚ SourceField (x 142) * sourcePair (middlePair x 1).1 (middlePair x 1).2
        + algebraMap ℚ SourceField (x 143) * sourcePair (lowPair x 1).1 (lowPair x 1).2
        + (sourcePair (altPair x 1).1 (altPair x 1).2) ^ 2 := by
  rw [packedNumerator_one_fst, packedNumerator_one_snd,
    deepPair_one, middlePair_one, lowPair_one, altPair_one,
    rat_pair, pair_scale_rat, pair_scale_rat, pair_scale_rat, sourcePair_sq,
    SourcePair.add, SourcePair.add, SourcePair.add, SourcePair.add]
  refine pair_ext ?_ ?_ <;> ring

private theorem clearedFactor_pair_two (x : Fin 258 → ℚ) :
    sourcePair (packedNumerator x 2).1 (packedNumerator x 2).2 =
      algebraMap ℚ SourceField (x 143 ^ 2)
        + algebraMap ℚ SourceField (x 255) * sourcePair (deepPair x 2).1 (deepPair x 2).2
        + algebraMap ℚ SourceField (x 142) * sourcePair (middlePair x 2).1 (middlePair x 2).2
        + algebraMap ℚ SourceField (x 143) * sourcePair (lowPair x 2).1 (lowPair x 2).2
        + (sourcePair (altPair x 2).1 (altPair x 2).2) ^ 2 := by
  rw [packedNumerator_two_fst, packedNumerator_two_snd,
    deepPair_two, middlePair_two, lowPair_two, altPair_two,
    rat_pair, pair_scale_rat, pair_scale_rat, pair_scale_rat, sourcePair_sq,
    SourcePair.add, SourcePair.add, SourcePair.add, SourcePair.add]
  refine pair_ext ?_ ?_ <;> ring

private theorem clearedFactor_pair_three (x : Fin 258 → ℚ) :
    sourcePair (packedNumerator x 3).1 (packedNumerator x 3).2 =
      algebraMap ℚ SourceField (x 143 ^ 2)
        + algebraMap ℚ SourceField (x 255) * sourcePair (deepPair x 3).1 (deepPair x 3).2
        + algebraMap ℚ SourceField (x 142) * sourcePair (middlePair x 3).1 (middlePair x 3).2
        + algebraMap ℚ SourceField (x 143) * sourcePair (lowPair x 3).1 (lowPair x 3).2
        + (sourcePair (altPair x 3).1 (altPair x 3).2) ^ 2 := by
  rw [packedNumerator_three_fst, packedNumerator_three_snd,
    deepPair_three, middlePair_three, lowPair_three, altPair_three,
    rat_pair, pair_scale_rat, pair_scale_rat, pair_scale_rat, sourcePair_sq,
    SourcePair.add, SourcePair.add, SourcePair.add, SourcePair.add]
  refine pair_ext ?_ ?_ <;> ring

/-- **The packed numerator is the cleared v21 factor.**  For each counter the
pair `packedNumerator x k` is exactly
`x 143 ^ 2 + x 255 * (deep k) + x 142 * (middle k) + x 143 * (low k) + (alt k) ^ 2`
in `SourceField`: the v21 factor with the inverse weight `x 143` not yet divided
out. -/
theorem packedNumerator_eq_clearedFactor (x : Fin 258 → ℚ) (k : Fin 4) :
    sourcePair (packedNumerator x k).1 (packedNumerator x k).2 =
      algebraMap ℚ SourceField (x 143 ^ 2)
        + algebraMap ℚ SourceField (x 255) * sourcePair (deepPair x k).1 (deepPair x k).2
        + algebraMap ℚ SourceField (x 142) * sourcePair (middlePair x k).1 (middlePair x k).2
        + algebraMap ℚ SourceField (x 143) * sourcePair (lowPair x k).1 (lowPair x k).2
        + (sourcePair (altPair x k).1 (altPair x k).2) ^ 2 := by
  have h0 := clearedFactor_pair_zero x
  have h1 := clearedFactor_pair_one x
  have h2 := clearedFactor_pair_two x
  have h3 := clearedFactor_pair_three x
  fin_cases k
  · exact h0
  · exact h1
  · exact h2
  · exact h3

/-! ## 5. The fourteen packed-block rows of the indexed table -/

/-- The fourteen packed-block rows of the indexed table: the eight stored factor
components `161`–`168`, the four stored product components `169`–`172` and the
two product-to-trace rows `173`–`174` (one-based source labels). -/
def circuitRows : Finset (Fin 230) :=
  {160, 161, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173}

theorem card_circuitRows : circuitRows.card = 14 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- **Kernel-reflected support check.**  No row of the authoritative table other
than the fourteen packed-block rows reads a block coordinate.  Filling the block
therefore preserves every other row literally. -/
theorem rowSupport_sourceRow_circuitRows_disjoint :
    ∀ i : Fin 230, i ∉ circuitRows →
      Disjoint (rowSupport (sourceRowAt i)) circuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Agreement off the packed block is agreement on the support of every row
which does not read a block coordinate. -/
theorem agree_on_rowSupport_circuit {z w : Fin 258 → ℚ}
    (h : ∀ j, j ∉ circuitSupport → z j = w j) {r : Raw 258}
    (hd : Disjoint (rowSupport r) circuitSupport) :
    ∀ j ∈ rowSupport r, z j = w j :=
  fun j hj => h j fun hc => (Finset.disjoint_left.mp hd) hj hc

/-- **Row-level replacement.**  Every row outside the packed block is *literally*
preserved by the fill — even though it is never re-derived. -/
theorem tableEval_circuitAssign_of_not_mem {c : ℚ} (x : Fin 258 → ℚ) {i : Fin 230}
    (hi : i ∉ circuitRows) :
    tableEval c (circuitAssign x) (sourceRowAt i) = tableEval c x (sourceRowAt i) :=
  tableEval_eq_of_agree c (sourceRowAt i)
    (agree_on_rowSupport_circuit (fun j _ => circuitFill_eq_self x _ ‹j ∉ circuitSupport›)
      (rowSupport_sourceRow_circuitRows_disjoint i hi))

/-! ### The fourteen rows as indexed table rows

Each conversion lemma turns the explicit polynomial equation of one source row
(cf. `Quartic/SourceDetectorFactorData.lean`, where the same rows are extracted
from `OldRows`) into the corresponding indexed-table evaluation. -/

/-- Source row `161`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow160 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 86 * y 86 + 8 * y 87 * y 87 + y 129 * y 143 + y 142 * y 186 + y 143 * y 143 - y 143 * y 190 + y 247 * y 255 = 0) : tableEval c y (sourceRowAt 160) = 0 := by
  change tableEval c y [(([86, 86],0),1), (([87, 87],0),8), (([129, 143],0),1), (([142, 186],0),1), (([143, 143],0),1), (([143, 190],0),-1), (([247, 255],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `162`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow161 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 86 * y 87 - 2 * y 130 * y 143 - y 142 * y 187 + y 143 * y 191 - y 248 * y 255 = 0) : tableEval c y (sourceRowAt 161) = 0 := by
  change tableEval c y [(([86, 87],0),4), (([130, 143],0),-2), (([142, 187],0),-1), (([143, 191],0),1), (([248, 255],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `163`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow162 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 84 * y 143 + y 88 * y 88 + 8 * y 89 * y 89 + y 121 * y 142 + y 143 * y 143 - y 143 * y 192 + y 249 * y 255 = 0) : tableEval c y (sourceRowAt 162) = 0 := by
  change tableEval c y [(([84, 143],0),1), (([88, 88],0),1), (([89, 89],0),8), (([121, 142],0),1), (([143, 143],0),1), (([143, 192],0),-1), (([249, 255],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `164`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow163 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 2 * y 85 * y 143 + 4 * y 88 * y 89 - 2 * y 122 * y 142 + y 143 * y 193 - y 250 * y 255 = 0) : tableEval c y (sourceRowAt 163) = 0 := by
  change tableEval c y [(([85, 143],0),2), (([88, 89],0),4), (([122, 142],0),-2), (([143, 193],0),1), (([250, 255],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `165`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow164 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 90 * y 90 + 8 * y 91 * y 91 + y 119 * y 142 + y 143 * y 143 + y 143 * y 188 - y 143 * y 194 + y 251 * y 255 = 0) : tableEval c y (sourceRowAt 164) = 0 := by
  change tableEval c y [(([90, 90],0),1), (([91, 91],0),8), (([119, 142],0),1), (([143, 143],0),1), (([143, 188],0),1), (([143, 194],0),-1), (([251, 255],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `166`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow165 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 90 * y 91 - 2 * y 120 * y 142 - y 143 * y 189 + y 143 * y 195 - y 252 * y 255 = 0) : tableEval c y (sourceRowAt 165) = 0 := by
  change tableEval c y [(([90, 91],0),4), (([120, 142],0),-2), (([143, 189],0),-1), (([143, 195],0),1), (([252, 255],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `167`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow166 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 92 * y 92 + 8 * y 93 * y 93 + y 117 * y 142 + y 123 * y 143 + y 143 * y 143 - y 143 * y 196 + y 253 * y 255 = 0) : tableEval c y (sourceRowAt 166) = 0 := by
  change tableEval c y [(([92, 92],0),1), (([93, 93],0),8), (([117, 142],0),1), (([123, 143],0),1), (([143, 143],0),1), (([143, 196],0),-1), (([253, 255],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `168`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow167 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 92 * y 93 - 2 * y 118 * y 142 - 2 * y 124 * y 143 + y 143 * y 197 - y 254 * y 255 = 0) : tableEval c y (sourceRowAt 167) = 0 := by
  change tableEval c y [(([92, 93],0),4), (([118, 142],0),-2), (([124, 143],0),-2), (([143, 197],0),1), (([254, 255],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `169`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow168 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 143 * y 198 - y 190 * y 192 - 2 * y 191 * y 193 = 0) : tableEval c y (sourceRowAt 168) = 0 := by
  change tableEval c y [(([143, 198],0),1), (([190, 192],0),-1), (([191, 193],0),-2)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `170`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow169 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 143 * y 199 - y 190 * y 193 - y 191 * y 192 = 0) : tableEval c y (sourceRowAt 169) = 0 := by
  change tableEval c y [(([143, 199],0),1), (([190, 193],0),-1), (([191, 192],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `171`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow170 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 143 * y 200 - y 194 * y 198 - 2 * y 195 * y 199 = 0) : tableEval c y (sourceRowAt 170) = 0 := by
  change tableEval c y [(([143, 200],0),1), (([194, 198],0),-1), (([195, 199],0),-2)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `172`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow171 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 143 * y 201 - y 194 * y 199 - y 195 * y 198 = 0) : tableEval c y (sourceRowAt 171) = 0 := by
  change tableEval c y [(([143, 201],0),1), (([194, 199],0),-1), (([195, 198],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `173`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow172 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 143 * y 144 - y 196 * y 200 - 2 * y 197 * y 201 = 0) : tableEval c y (sourceRowAt 172) = 0 := by
  change tableEval c y [(([143, 144],0),1), (([196, 200],0),-1), (([197, 201],0),-2)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `174`, as an explicit equation in the assignment. -/
theorem tableEval_sourceRow173 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 143 * y 145 - y 196 * y 201 - y 197 * y 200 = 0) : tableEval c y (sourceRowAt 173) = 0 := by
  change tableEval c y [(([143, 145],0),1), (([196, 201],0),-1), (([197, 200],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-! ### The rows hold at the constructed assignment -/

private theorem cancelInverseWeight {a : ℚ} (ha : a ≠ 0) (b : ℚ) :
    a * ((1 / a) * b) = b := by
  field_simp

/-- The explicit equation of source row `161` at the packed-block assignment. -/
theorem circuitEquation_160 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 86 * circuitAssign x 86 + 8 * circuitAssign x 87 * circuitAssign x 87 + circuitAssign x 129 * circuitAssign x 143 + circuitAssign x 142 * circuitAssign x 186 + circuitAssign x 143 * circuitAssign x 143 - circuitAssign x 143 * circuitAssign x 190 + circuitAssign x 247 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_86, circuitAssign_off_87, circuitAssign_off_129, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_off_186, circuitAssign_190, circuitAssign_off_247, circuitAssign_off_255, packedFactor_fst]
  rw [cancelInverseWeight h143, packedNumerator_zero_fst]
  ring

/-- The explicit equation of source row `162` at the packed-block assignment. -/
theorem circuitEquation_161 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    4 * circuitAssign x 86 * circuitAssign x 87 - 2 * circuitAssign x 130 * circuitAssign x 143 - circuitAssign x 142 * circuitAssign x 187 + circuitAssign x 143 * circuitAssign x 191 - circuitAssign x 248 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_86, circuitAssign_off_87, circuitAssign_off_130, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_off_187, circuitAssign_191, circuitAssign_off_248, circuitAssign_off_255, packedFactor_snd]
  rw [cancelInverseWeight h143, packedNumerator_zero_snd]
  ring

/-- The explicit equation of source row `163` at the packed-block assignment. -/
theorem circuitEquation_162 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 84 * circuitAssign x 143 + circuitAssign x 88 * circuitAssign x 88 + 8 * circuitAssign x 89 * circuitAssign x 89 + circuitAssign x 121 * circuitAssign x 142 + circuitAssign x 143 * circuitAssign x 143 - circuitAssign x 143 * circuitAssign x 192 + circuitAssign x 249 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_84, circuitAssign_off_88, circuitAssign_off_89, circuitAssign_off_121, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_192, circuitAssign_off_249, circuitAssign_off_255, packedFactor_fst]
  rw [cancelInverseWeight h143, packedNumerator_one_fst]
  ring

/-- The explicit equation of source row `164` at the packed-block assignment. -/
theorem circuitEquation_163 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    2 * circuitAssign x 85 * circuitAssign x 143 + 4 * circuitAssign x 88 * circuitAssign x 89 - 2 * circuitAssign x 122 * circuitAssign x 142 + circuitAssign x 143 * circuitAssign x 193 - circuitAssign x 250 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_85, circuitAssign_off_88, circuitAssign_off_89, circuitAssign_off_122, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_193, circuitAssign_off_250, circuitAssign_off_255, packedFactor_snd]
  rw [cancelInverseWeight h143, packedNumerator_one_snd]
  ring

/-- The explicit equation of source row `165` at the packed-block assignment. -/
theorem circuitEquation_164 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 90 * circuitAssign x 90 + 8 * circuitAssign x 91 * circuitAssign x 91 + circuitAssign x 119 * circuitAssign x 142 + circuitAssign x 143 * circuitAssign x 143 + circuitAssign x 143 * circuitAssign x 188 - circuitAssign x 143 * circuitAssign x 194 + circuitAssign x 251 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_90, circuitAssign_off_91, circuitAssign_off_119, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_off_188, circuitAssign_194, circuitAssign_off_251, circuitAssign_off_255, packedFactor_fst]
  rw [cancelInverseWeight h143, packedNumerator_two_fst]
  ring

/-- The explicit equation of source row `166` at the packed-block assignment. -/
theorem circuitEquation_165 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    4 * circuitAssign x 90 * circuitAssign x 91 - 2 * circuitAssign x 120 * circuitAssign x 142 - circuitAssign x 143 * circuitAssign x 189 + circuitAssign x 143 * circuitAssign x 195 - circuitAssign x 252 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_90, circuitAssign_off_91, circuitAssign_off_120, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_off_189, circuitAssign_195, circuitAssign_off_252, circuitAssign_off_255, packedFactor_snd]
  rw [cancelInverseWeight h143, packedNumerator_two_snd]
  ring

/-- The explicit equation of source row `167` at the packed-block assignment. -/
theorem circuitEquation_166 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 92 * circuitAssign x 92 + 8 * circuitAssign x 93 * circuitAssign x 93 + circuitAssign x 117 * circuitAssign x 142 + circuitAssign x 123 * circuitAssign x 143 + circuitAssign x 143 * circuitAssign x 143 - circuitAssign x 143 * circuitAssign x 196 + circuitAssign x 253 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_92, circuitAssign_off_93, circuitAssign_off_117, circuitAssign_off_123, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_196, circuitAssign_off_253, circuitAssign_off_255, packedFactor_fst]
  rw [cancelInverseWeight h143, packedNumerator_three_fst]
  ring

/-- The explicit equation of source row `168` at the packed-block assignment. -/
theorem circuitEquation_167 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    4 * circuitAssign x 92 * circuitAssign x 93 - 2 * circuitAssign x 118 * circuitAssign x 142 - 2 * circuitAssign x 124 * circuitAssign x 143 + circuitAssign x 143 * circuitAssign x 197 - circuitAssign x 254 * circuitAssign x 255 = 0 := by
  simp only [circuitAssign_off_92, circuitAssign_off_93, circuitAssign_off_118, circuitAssign_off_124, circuitAssign_off_142, circuitAssign_off_143, circuitAssign_197, circuitAssign_off_254, circuitAssign_off_255, packedFactor_snd]
  rw [cancelInverseWeight h143, packedNumerator_three_snd]
  ring

/-- The explicit equation of source row `169` at the packed-block assignment. -/
theorem circuitEquation_168 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 143 * circuitAssign x 198 - circuitAssign x 190 * circuitAssign x 192 - 2 * circuitAssign x 191 * circuitAssign x 193 = 0 := by
  simp only [circuitAssign_off_143, circuitAssign_190, circuitAssign_191, circuitAssign_192, circuitAssign_193, circuitAssign_198, midProductOne_fst]
  rw [cancelInverseWeight h143]
  ring

/-- The explicit equation of source row `170` at the packed-block assignment. -/
theorem circuitEquation_169 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 143 * circuitAssign x 199 - circuitAssign x 190 * circuitAssign x 193 - circuitAssign x 191 * circuitAssign x 192 = 0 := by
  simp only [circuitAssign_off_143, circuitAssign_190, circuitAssign_191, circuitAssign_192, circuitAssign_193, circuitAssign_199, midProductOne_snd]
  rw [cancelInverseWeight h143]
  ring

/-- The explicit equation of source row `171` at the packed-block assignment. -/
theorem circuitEquation_170 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 143 * circuitAssign x 200 - circuitAssign x 194 * circuitAssign x 198 - 2 * circuitAssign x 195 * circuitAssign x 199 = 0 := by
  simp only [circuitAssign_off_143, circuitAssign_194, circuitAssign_195, circuitAssign_198, circuitAssign_199, circuitAssign_200, midProductTwo_fst]
  rw [cancelInverseWeight h143]
  ring

/-- The explicit equation of source row `172` at the packed-block assignment. -/
theorem circuitEquation_171 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) :
    circuitAssign x 143 * circuitAssign x 201 - circuitAssign x 194 * circuitAssign x 199 - circuitAssign x 195 * circuitAssign x 198 = 0 := by
  simp only [circuitAssign_off_143, circuitAssign_194, circuitAssign_195, circuitAssign_198, circuitAssign_199, circuitAssign_201, midProductTwo_snd]
  rw [cancelInverseWeight h143]
  ring

/-- The explicit equation of source row `173` at the packed-block assignment. -/
theorem circuitEquation_172 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) (h144 : x 144 = (packedTrace x).1) :
    circuitAssign x 143 * circuitAssign x 144 - circuitAssign x 196 * circuitAssign x 200 - 2 * circuitAssign x 197 * circuitAssign x 201 = 0 := by
  simp only [circuitAssign_off_143, circuitAssign_off_144, circuitAssign_196, circuitAssign_197, circuitAssign_200, circuitAssign_201, h144, packedTrace_fst]
  rw [cancelInverseWeight h143]
  ring

/-- The explicit equation of source row `174` at the packed-block assignment. -/
theorem circuitEquation_173 {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0) (h145 : x 145 = (packedTrace x).2) :
    circuitAssign x 143 * circuitAssign x 145 - circuitAssign x 196 * circuitAssign x 201 - circuitAssign x 197 * circuitAssign x 200 = 0 := by
  simp only [circuitAssign_off_143, circuitAssign_off_145, circuitAssign_196, circuitAssign_197, circuitAssign_200, circuitAssign_201, h145, packedTrace_snd]
  rw [cancelInverseWeight h143]
  ring

/-- The constructed assignment solves every row of the packed block. -/
theorem tableEval_circuitAssign_of_mem {c : ℚ} {x : Fin 258 → ℚ}
    (h143 : x 143 ≠ 0) (h144 : x 144 = (packedTrace x).1)
    (h145 : x 145 = (packedTrace x).2) (i : Fin 230) (hi : i ∈ circuitRows) :
    tableEval c (circuitAssign x) (sourceRowAt i) = 0 := by
  have e160 := circuitEquation_160 h143
  have e161 := circuitEquation_161 h143
  have e162 := circuitEquation_162 h143
  have e163 := circuitEquation_163 h143
  have e164 := circuitEquation_164 h143
  have e165 := circuitEquation_165 h143
  have e166 := circuitEquation_166 h143
  have e167 := circuitEquation_167 h143
  have e168 := circuitEquation_168 h143
  have e169 := circuitEquation_169 h143
  have e170 := circuitEquation_170 h143
  have e171 := circuitEquation_171 h143
  have e172 := circuitEquation_172 h143 h144
  have e173 := circuitEquation_173 h143 h145
  rw [circuitRows,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableEval_sourceRow160 (circuitAssign x) e160
  · exact tableEval_sourceRow161 (circuitAssign x) e161
  · exact tableEval_sourceRow162 (circuitAssign x) e162
  · exact tableEval_sourceRow163 (circuitAssign x) e163
  · exact tableEval_sourceRow164 (circuitAssign x) e164
  · exact tableEval_sourceRow165 (circuitAssign x) e165
  · exact tableEval_sourceRow166 (circuitAssign x) e166
  · exact tableEval_sourceRow167 (circuitAssign x) e167
  · exact tableEval_sourceRow168 (circuitAssign x) e168
  · exact tableEval_sourceRow169 (circuitAssign x) e169
  · exact tableEval_sourceRow170 (circuitAssign x) e170
  · exact tableEval_sourceRow171 (circuitAssign x) e171
  · exact tableEval_sourceRow172 (circuitAssign x) e172
  · exact tableEval_sourceRow173 (circuitAssign x) e173

/-- **The packed block can be filled.**  Let `x` have nonzero inverse factor
weight, let its stored trace pair be the product of the four packed factors read
off `x` (`h144`, `h145`), and let every row outside the fourteen packed-block rows
vanish.  Then there is `y` with `OldRows c y` that agrees with `x` outside the
twelve coordinates `{190,…,201}`: the assignment carrying the four packed factors
and the two packed products built from the factor numerators.

No preparation row is touched (`disjoint_circuitSupport_detectorPrepSupport`), no
`OldRows` hypothesis is used on `x`, and the trace time `x 146` is untouched. -/
theorem exists_oldRows_of_circuitRest {c : ℚ} {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0)
    (h144 : x 144 = (packedTrace x).1) (h145 : x 145 = (packedTrace x).2)
    (hrest : ∀ i : Fin 230, i ∉ circuitRows → tableEval c x (sourceRowAt i) = 0) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧ (∀ j, j ∉ circuitSupport → y j = x j) := by
  refine ⟨circuitAssign x, (oldRows_iff_indexed c (circuitAssign x)).mpr ?_,
    fun j hj => circuitFill_eq_self x _ hj⟩
  intro i
  by_cases hi : i ∈ circuitRows
  · exact tableEval_circuitAssign_of_mem h143 h144 h145 i hi
  · rw [tableEval_circuitAssign_of_not_mem x hi]
    exact hrest i hi

/-- The converse extraction: a full witness agreeing with `x` off the packed
block satisfies every non-block row at `x`. -/
theorem circuitRest_of_exists {c : ℚ} {x : Fin 258 → ℚ}
    (h : ∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ circuitSupport → y j = x j) :
    ∀ i : Fin 230, i ∉ circuitRows → tableEval c x (sourceRowAt i) = 0 := by
  obtain ⟨y, hOld, hagree⟩ := h
  intro i hi
  have hd := rowSupport_sourceRow_circuitRows_disjoint i hi
  rw [← tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport_circuit hagree hd)]
  exact (oldRows_iff_indexed c y).mp hOld i

/-- **Row-level equivalence.**  On an assignment with nonzero inverse factor
weight whose stored trace pair is the product of the four packed factors,
existence of a full witness agreeing off the twelve packed-block coordinates is
*equivalent* to the vanishing of every non-block row. -/
theorem exists_oldRows_iff_circuitRest {c : ℚ} {x : Fin 258 → ℚ} (h143 : x 143 ≠ 0)
    (h144 : x 144 = (packedTrace x).1) (h145 : x 145 = (packedTrace x).2) :
    (∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ circuitSupport → y j = x j) ↔
      ∀ i : Fin 230, i ∉ circuitRows → tableEval c x (sourceRowAt i) = 0 :=
  ⟨circuitRest_of_exists, exists_oldRows_of_circuitRest h143 h144 h145⟩

end
end Quartic.Detector

namespace Quartic
open Detector

/-- The determinant-free packed fill removes fourteen more indexed rows from
 the witness requirement, at the cost of specifying the trace pair directly. -/
def SourceRowsCompleteBeforePreparationAndCircuit : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ detectorPrepRows → i ∉ scalarPrepRows → i ∉ circuitRows →
      tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (x 170) ∧ x 143 ≠ 0 ∧
    x 144 = (packedTrace x).1 ∧ x 145 = (packedTrace x).2

theorem card_preparationAndCircuitRows :
    ((detectorPrepRows ∪ scalarPrepRows) ∪ circuitRows).card = 34 := by
  set_option maxRecDepth 100000 in
  decide +kernel

theorem sourceRowsCompleteBeforePreparation_of_circuitRest
    (hrest : SourceRowsCompleteBeforePreparationAndCircuit) :
    SourceRowsCompleteBeforePreparation := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, h143, h144, h145⟩ := hrest q hq
  have hagree (j : Fin 258) (hj : j ∉ circuitSupport) : circuitAssign x j = x j :=
    circuitFill_eq_self x _ hj
  refine ⟨circuitAssign x, (hagree 0 (by decide +kernel)).trans hx, ?_, ?_, ?_⟩
  · intro i hd hs
    by_cases hi : i ∈ circuitRows
    · exact tableEval_circuitAssign_of_mem h143 h144 h145 i hi
    · rw [tableEval_circuitAssign_of_not_mem x hi]
      exact hrows i hd hs hi
  · intro i
    fin_cases i
    · change SourcePoleAdmissible (physicalPole (circuitAssign x) 0)
      rw [physicalPole_zero_congr (hagree 143 (by decide +kernel))
        (hagree 147 (by decide +kernel))]
      exact hp3 0
    · change SourcePoleAdmissible (physicalPole (circuitAssign x) 1)
      rw [physicalPole_one_congr (hagree 156 (by decide +kernel))
        (hagree 160 (by decide +kernel))]
      exact hp3 1
    · change SourcePoleAdmissible (physicalPole (circuitAssign x) 2)
      rw [physicalPole_two_congr (hagree 155 (by decide +kernel))
        (hagree 156 (by decide +kernel)) (hagree 230 (by decide +kernel))]
      exact hp3 2
  · rwa [hagree 170 (by decide +kernel)]

theorem P_defines_integers_of_preparationCircuitRest_and_unitFiber
    (hrest : SourceRowsCompleteBeforePreparationAndCircuit)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
    ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_preparationRest_and_unitFiber
    (sourceRowsCompleteBeforePreparation_of_circuitRest hrest) hpoles hunit q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
