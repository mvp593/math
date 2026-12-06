/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceCompletenessCombined

/-!
# Filling the detector-1 and detector-2 packed factor and product rows

`Quartic/SourceCompletenessDetectorCircuit.lean` fills the detector-0 packed
block at the coordinates `190`-`201`, realizing the fourteen indexed rows
`160`-`173` of the authoritative table.  The same packed presentation occurs
twice more in the table:

* detector 1: coordinates `202`-`213`, rows `174`-`187`, factor and product
  scale `x 156`, trace scale `x 156`;
* detector 2: coordinates `235`-`246`, rows `205`-`218`, factor scale
  `x 226`, trace scale `x 154` (the two factor and product rows of detector 2
  are not amplified, so their scale cancels against the stored factor scale).

For each block we prove

* the twelve stored coordinates are written and nothing else
  (`det1Fill_eq_self`, `det2Fill_eq_self`);
* the fourteen block rows hold at the constructed assignment, given only the
  nonzero scales and the two stored trace components
  (`tableEval_det1Assign_of_mem`, `tableEval_det2Assign_of_mem`);
* every other row of the table is preserved literally, because no other row
  reads a block coordinate (`rowSupport_sourceRow_det1Rows_disjoint`,
  `rowSupport_sourceRow_det2Rows_disjoint`, `tableEval_det1Assign_of_not_mem`,
  `tableEval_det2Assign_of_not_mem`);
* hence, on an assignment carrying the required scales and trace data,
  existence of a full witness agreeing off the block is *equivalent* to the
  vanishing of all non-block rows (`exists_oldRows_iff_det1Rest`,
  `exists_oldRows_iff_det2Rest`).

The three detector blocks have disjoint coordinate sets and read the packed
trace support only outside the blocks, so the three fills compose
(`exists_oldRows_iff_threeCircuitRest`) and the two new blocks can be removed
from the witness requirement (`sourceRowsCompleteBeforePreparationAndCircuit_of_otherDetectorCircuits`).
-/

namespace Quartic.Detector
noncomputable section

/-- Cancellation of a nonzero scale against its inverse. -/
private theorem cancelScale {a : ℚ} (ha : a ≠ 0) (b : ℚ) : a * ((1 / a) * b) = b := by
  field_simp


/-! ## The twelve `det1` coordinates and the fill -/

/-- The twelve stored coordinates of the `det1` packed block: the four
packed factors and the two packed products, in order. -/
def det1Coord : Fin 12 → Fin 258 :=
  ![202, 203, 204, 205, 206, 207, 208, 209, 210, 211, 212, 213]

theorem det1Coord_injective : Function.Injective det1Coord := by decide +kernel

/-- The twelve coordinates carrying the `det1` packed block. -/
def det1Support : Finset (Fin 258) := Finset.univ.image det1Coord

theorem mem_det1Support {j : Fin 258} :
    j ∈ det1Support ↔ ∃ k : Fin 12, det1Coord k = j := by
  simp [det1Support]

theorem card_det1Support : det1Support.card = 12 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Overwrite the packed block; every other coordinate is inherited from `x`. -/
def det1Fill (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 12, det1Coord k = j then vals (Classical.choose h) else x j

theorem det1Fill_coord (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) (k : Fin 12) :
    det1Fill x vals (det1Coord k) = vals k := by
  unfold det1Fill
  have h : ∃ k' : Fin 12, det1Coord k' = det1Coord k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := det1Coord_injective (Classical.choose_spec h)
  rw [hk]

theorem det1Fill_off (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 12, det1Coord k ≠ j) : det1Fill x vals j = x j := by
  unfold det1Fill
  rw [dite_eq_right (by rintro ⟨k, hk⟩; exact h k hk)]

/-- Agreement off the packed block. -/
theorem det1Fill_eq_self (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) {j : Fin 258}
    (h : j ∉ det1Support) : det1Fill x vals j = x j := by
  refine det1Fill_off x vals (fun k hk => h ?_)
  rw [← hk]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-! ## The explicit factor, product and trace data -/

/-- The packed factor numerator of counter `k`: the cleared factor read off
the two factor rows of that counter, each with the stored component solved
for. -/
def det1Numerator (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  ![(x 86 * x 86 + 8 * x 87 * x 87 + x 129 * x 156 + x 155 * x 186 + x 156 * x 156 + x 247 * x 256,
      - 4 * x 86 * x 87 + 2 * x 130 * x 156 + x 155 * x 187 + x 248 * x 256),
    (x 84 * x 156 + x 88 * x 88 + 8 * x 89 * x 89 + x 121 * x 155 + x 156 * x 156 + x 249 * x 256,
      - 2 * x 85 * x 156 - 4 * x 88 * x 89 + 2 * x 122 * x 155 + x 250 * x 256),
    (x 90 * x 90 + 8 * x 91 * x 91 + x 119 * x 155 + x 156 * x 156 + x 156 * x 188 + x 251 * x 256,
      - 4 * x 90 * x 91 + 2 * x 120 * x 155 + x 156 * x 189 + x 252 * x 256),
    (x 92 * x 92 + 8 * x 93 * x 93 + x 117 * x 155 + x 123 * x 156 + x 156 * x 156 + x 253 * x 256,
      - 4 * x 92 * x 93 + 2 * x 118 * x 155 + 2 * x 124 * x 156 + x 254 * x 256)] k

/-- The components of the packed numerator, written out (definitionally). -/
theorem det1Numerator_zero_fst (x : Fin 258 → ℚ) :
    (det1Numerator x 0).fst = x 86 * x 86 + 8 * x 87 * x 87 + x 129 * x 156 + x 155 * x 186 + x 156 * x 156 + x 247 * x 256 := rfl

theorem det1Numerator_zero_snd (x : Fin 258 → ℚ) :
    (det1Numerator x 0).snd = - 4 * x 86 * x 87 + 2 * x 130 * x 156 + x 155 * x 187 + x 248 * x 256 := rfl

theorem det1Numerator_one_fst (x : Fin 258 → ℚ) :
    (det1Numerator x 1).fst = x 84 * x 156 + x 88 * x 88 + 8 * x 89 * x 89 + x 121 * x 155 + x 156 * x 156 + x 249 * x 256 := rfl

theorem det1Numerator_one_snd (x : Fin 258 → ℚ) :
    (det1Numerator x 1).snd = - 2 * x 85 * x 156 - 4 * x 88 * x 89 + 2 * x 122 * x 155 + x 250 * x 256 := rfl

theorem det1Numerator_two_fst (x : Fin 258 → ℚ) :
    (det1Numerator x 2).fst = x 90 * x 90 + 8 * x 91 * x 91 + x 119 * x 155 + x 156 * x 156 + x 156 * x 188 + x 251 * x 256 := rfl

theorem det1Numerator_two_snd (x : Fin 258 → ℚ) :
    (det1Numerator x 2).snd = - 4 * x 90 * x 91 + 2 * x 120 * x 155 + x 156 * x 189 + x 252 * x 256 := rfl

theorem det1Numerator_three_fst (x : Fin 258 → ℚ) :
    (det1Numerator x 3).fst = x 92 * x 92 + 8 * x 93 * x 93 + x 117 * x 155 + x 123 * x 156 + x 156 * x 156 + x 253 * x 256 := rfl

theorem det1Numerator_three_snd (x : Fin 258 → ℚ) :
    (det1Numerator x 3).snd = - 4 * x 92 * x 93 + 2 * x 118 * x 155 + 2 * x 124 * x 156 + x 254 * x 256 := rfl

/-- The packed factor of counter `k`: its cleared numerator divided by the
scale `x 156`. -/
def det1Factor (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  pairScale (1 / x 156) (det1Numerator x k)

theorem det1Factor_fst (x : Fin 258 → ℚ) (k : Fin 4) :
    (det1Factor x k).1 = (1 / x 156) * (det1Numerator x k).1 := rfl

theorem det1Factor_snd (x : Fin 258 → ℚ) (k : Fin 4) :
    (det1Factor x k).2 = (1 / x 156) * (det1Numerator x k).2 := rfl

/-- The first packed product: the product of the first two packed factors. -/
def det1ProductOne (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairScale (1 / x 156) (pairMul (det1Factor x 0) (det1Factor x 1))

theorem det1ProductOne_fst (x : Fin 258 → ℚ) :
    (det1ProductOne x).1 = (1 / x 156) * (((det1Factor x 0).1 * (det1Factor x 1).1 + 2 * (det1Factor x 0).2 * (det1Factor x 1).2)) := rfl

theorem det1ProductOne_snd (x : Fin 258 → ℚ) :
    (det1ProductOne x).2 = (1 / x 156) * (((det1Factor x 0).1 * (det1Factor x 1).2 + (det1Factor x 0).2 * (det1Factor x 1).1)) := rfl

/-- The second packed product. -/
def det1ProductTwo (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairScale (1 / x 156) (pairMul (det1Factor x 2) (det1ProductOne x))

theorem det1ProductTwo_fst (x : Fin 258 → ℚ) :
    (det1ProductTwo x).1 = (1 / x 156) * (((det1Factor x 2).1 * (det1ProductOne x).1 + 2 * (det1Factor x 2).2 * (det1ProductOne x).2)) := rfl

theorem det1ProductTwo_snd (x : Fin 258 → ℚ) :
    (det1ProductTwo x).2 = (1 / x 156) * (((det1Factor x 2).1 * (det1ProductOne x).2 + (det1Factor x 2).2 * (det1ProductOne x).1)) := rfl

/-- The product of all four packed factors, i.e. the stored trace pair of
the detector. -/
def det1Trace (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairScale (1 / x 156) (pairMul (det1Factor x 3) (det1ProductTwo x))

theorem det1Trace_fst (x : Fin 258 → ℚ) :
    (det1Trace x).1 = (1 / x 156) * (((det1Factor x 3).1 * (det1ProductTwo x).1 + 2 * (det1Factor x 3).2 * (det1ProductTwo x).2)) := rfl

theorem det1Trace_snd (x : Fin 258 → ℚ) :
    (det1Trace x).2 = (1 / x 156) * (((det1Factor x 3).1 * (det1ProductTwo x).2 + (det1Factor x 3).2 * (det1ProductTwo x).1)) := rfl

/-- The twelve values assigned to the packed block. -/
def det1Vals (x : Fin 258 → ℚ) : Fin 12 → ℚ :=
  ![(det1Factor x 0).1, (det1Factor x 0).2, (det1Factor x 1).1,
    (det1Factor x 1).2, (det1Factor x 2).1, (det1Factor x 2).2,
    (det1Factor x 3).1, (det1Factor x 3).2, (det1ProductOne x).1,
    (det1ProductOne x).2, (det1ProductTwo x).1, (det1ProductTwo x).2]

/-- The packed-block assignment of `x`. -/
def det1Assign (x : Fin 258 → ℚ) : Fin 258 → ℚ := det1Fill x (det1Vals x)

/-! ## Reading the constructed coordinates back -/

section Values

variable (x : Fin 258 → ℚ)
theorem det1Assign_202 : det1Assign x 202 = (det1Factor x 0).1 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 0

theorem det1Assign_203 : det1Assign x 203 = (det1Factor x 0).2 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 1

theorem det1Assign_204 : det1Assign x 204 = (det1Factor x 1).1 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 2

theorem det1Assign_205 : det1Assign x 205 = (det1Factor x 1).2 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 3

theorem det1Assign_206 : det1Assign x 206 = (det1Factor x 2).1 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 4

theorem det1Assign_207 : det1Assign x 207 = (det1Factor x 2).2 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 5

theorem det1Assign_208 : det1Assign x 208 = (det1Factor x 3).1 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 6

theorem det1Assign_209 : det1Assign x 209 = (det1Factor x 3).2 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 7

theorem det1Assign_210 : det1Assign x 210 = (det1ProductOne x).1 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 8

theorem det1Assign_211 : det1Assign x 211 = (det1ProductOne x).2 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 9

theorem det1Assign_212 : det1Assign x 212 = (det1ProductTwo x).1 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 10

theorem det1Assign_213 : det1Assign x 213 = (det1ProductTwo x).2 := by
  simpa [det1Assign, det1Coord, det1Vals] using
    det1Fill_coord x (det1Vals x) 11

end Values

section Off

variable (x : Fin 258 → ℚ)
theorem det1Assign_off_84 : det1Assign x 84 = x 84 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_85 : det1Assign x 85 = x 85 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_86 : det1Assign x 86 = x 86 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_87 : det1Assign x 87 = x 87 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_88 : det1Assign x 88 = x 88 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_89 : det1Assign x 89 = x 89 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_90 : det1Assign x 90 = x 90 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_91 : det1Assign x 91 = x 91 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_92 : det1Assign x 92 = x 92 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_93 : det1Assign x 93 = x 93 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_117 : det1Assign x 117 = x 117 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_118 : det1Assign x 118 = x 118 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_119 : det1Assign x 119 = x 119 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_120 : det1Assign x 120 = x 120 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_121 : det1Assign x 121 = x 121 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_122 : det1Assign x 122 = x 122 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_123 : det1Assign x 123 = x 123 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_124 : det1Assign x 124 = x 124 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_129 : det1Assign x 129 = x 129 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_130 : det1Assign x 130 = x 130 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_155 : det1Assign x 155 = x 155 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_156 : det1Assign x 156 = x 156 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_157 : det1Assign x 157 = x 157 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_158 : det1Assign x 158 = x 158 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_186 : det1Assign x 186 = x 186 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_187 : det1Assign x 187 = x 187 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_188 : det1Assign x 188 = x 188 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_189 : det1Assign x 189 = x 189 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_247 : det1Assign x 247 = x 247 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_248 : det1Assign x 248 = x 248 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_249 : det1Assign x 249 = x 249 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_250 : det1Assign x 250 = x 250 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_251 : det1Assign x 251 = x 251 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_252 : det1Assign x 252 = x 252 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_253 : det1Assign x 253 = x 253 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_254 : det1Assign x 254 = x 254 :=
  det1Fill_eq_self x _ (by decide +kernel)

theorem det1Assign_off_256 : det1Assign x 256 = x 256 :=
  det1Fill_eq_self x _ (by decide +kernel)

end Off



/-! ## The twelve `det2` coordinates and the fill -/

/-- The twelve stored coordinates of the `det2` packed block: the four
packed factors and the two packed products, in order. -/
def det2Coord : Fin 12 → Fin 258 :=
  ![235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246]

theorem det2Coord_injective : Function.Injective det2Coord := by decide +kernel

/-- The twelve coordinates carrying the `det2` packed block. -/
def det2Support : Finset (Fin 258) := Finset.univ.image det2Coord

theorem mem_det2Support {j : Fin 258} :
    j ∈ det2Support ↔ ∃ k : Fin 12, det2Coord k = j := by
  simp [det2Support]

theorem card_det2Support : det2Support.card = 12 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Overwrite the packed block; every other coordinate is inherited from `x`. -/
def det2Fill (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) (j : Fin 258) : ℚ :=
  if h : ∃ k : Fin 12, det2Coord k = j then vals (Classical.choose h) else x j

theorem det2Fill_coord (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) (k : Fin 12) :
    det2Fill x vals (det2Coord k) = vals k := by
  unfold det2Fill
  have h : ∃ k' : Fin 12, det2Coord k' = det2Coord k := ⟨k, rfl⟩
  rw [dite_eq_left h]
  have hk : Classical.choose h = k := det2Coord_injective (Classical.choose_spec h)
  rw [hk]

theorem det2Fill_off (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) {j : Fin 258}
    (h : ∀ k : Fin 12, det2Coord k ≠ j) : det2Fill x vals j = x j := by
  unfold det2Fill
  rw [dite_eq_right (by rintro ⟨k, hk⟩; exact h k hk)]

/-- Agreement off the packed block. -/
theorem det2Fill_eq_self (x : Fin 258 → ℚ) (vals : Fin 12 → ℚ) {j : Fin 258}
    (h : j ∉ det2Support) : det2Fill x vals j = x j := by
  refine det2Fill_off x vals (fun k hk => h ?_)
  rw [← hk]
  exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, rfl⟩

/-! ## The explicit factor, product and trace data -/

/-- The packed factor numerator of counter `k`: the cleared factor read off
the two factor rows of that counter, each with the stored component solved
for. -/
def det2Numerator (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  ![(x 86 * x 86 + 8 * x 87 * x 87 + x 129 * x 225 + x 186 * x 224 + x 226 + x 247 * x 257,
      - 4 * x 86 * x 87 + 2 * x 130 * x 225 + x 187 * x 224 + x 248 * x 257),
    (x 84 * x 225 + x 88 * x 88 + 8 * x 89 * x 89 + x 121 * x 224 + x 226 + x 249 * x 257,
      - 2 * x 85 * x 225 - 4 * x 88 * x 89 + 2 * x 122 * x 224 + x 250 * x 257),
    (x 90 * x 90 + 8 * x 91 * x 91 + x 119 * x 224 + x 188 * x 225 + x 226 + x 251 * x 257,
      - 4 * x 90 * x 91 + 2 * x 120 * x 224 + x 189 * x 225 + x 252 * x 257),
    (x 92 * x 92 + 8 * x 93 * x 93 + x 117 * x 224 + x 123 * x 225 + x 226 + x 253 * x 257,
      - 4 * x 92 * x 93 + 2 * x 118 * x 224 + 2 * x 124 * x 225 + x 254 * x 257)] k

/-- The components of the packed numerator, written out (definitionally). -/
theorem det2Numerator_zero_fst (x : Fin 258 → ℚ) :
    (det2Numerator x 0).fst = x 86 * x 86 + 8 * x 87 * x 87 + x 129 * x 225 + x 186 * x 224 + x 226 + x 247 * x 257 := rfl

theorem det2Numerator_zero_snd (x : Fin 258 → ℚ) :
    (det2Numerator x 0).snd = - 4 * x 86 * x 87 + 2 * x 130 * x 225 + x 187 * x 224 + x 248 * x 257 := rfl

theorem det2Numerator_one_fst (x : Fin 258 → ℚ) :
    (det2Numerator x 1).fst = x 84 * x 225 + x 88 * x 88 + 8 * x 89 * x 89 + x 121 * x 224 + x 226 + x 249 * x 257 := rfl

theorem det2Numerator_one_snd (x : Fin 258 → ℚ) :
    (det2Numerator x 1).snd = - 2 * x 85 * x 225 - 4 * x 88 * x 89 + 2 * x 122 * x 224 + x 250 * x 257 := rfl

theorem det2Numerator_two_fst (x : Fin 258 → ℚ) :
    (det2Numerator x 2).fst = x 90 * x 90 + 8 * x 91 * x 91 + x 119 * x 224 + x 188 * x 225 + x 226 + x 251 * x 257 := rfl

theorem det2Numerator_two_snd (x : Fin 258 → ℚ) :
    (det2Numerator x 2).snd = - 4 * x 90 * x 91 + 2 * x 120 * x 224 + x 189 * x 225 + x 252 * x 257 := rfl

theorem det2Numerator_three_fst (x : Fin 258 → ℚ) :
    (det2Numerator x 3).fst = x 92 * x 92 + 8 * x 93 * x 93 + x 117 * x 224 + x 123 * x 225 + x 226 + x 253 * x 257 := rfl

theorem det2Numerator_three_snd (x : Fin 258 → ℚ) :
    (det2Numerator x 3).snd = - 4 * x 92 * x 93 + 2 * x 118 * x 224 + 2 * x 124 * x 225 + x 254 * x 257 := rfl

/-- The packed factor of counter `k`: its cleared numerator divided by the
scale `x 226`. -/
def det2Factor (x : Fin 258 → ℚ) (k : Fin 4) : ℚ × ℚ :=
  pairScale (1 / x 226) (det2Numerator x k)

theorem det2Factor_fst (x : Fin 258 → ℚ) (k : Fin 4) :
    (det2Factor x k).1 = (1 / x 226) * (det2Numerator x k).1 := rfl

theorem det2Factor_snd (x : Fin 258 → ℚ) (k : Fin 4) :
    (det2Factor x k).2 = (1 / x 226) * (det2Numerator x k).2 := rfl

/-- The first packed product: the product of the first two packed factors. -/
def det2ProductOne (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairMul (det2Factor x 0) (det2Factor x 1)

theorem det2ProductOne_fst (x : Fin 258 → ℚ) :
    (det2ProductOne x).1 = ((det2Factor x 0).1 * (det2Factor x 1).1 + 2 * (det2Factor x 0).2 * (det2Factor x 1).2) := rfl

theorem det2ProductOne_snd (x : Fin 258 → ℚ) :
    (det2ProductOne x).2 = ((det2Factor x 0).1 * (det2Factor x 1).2 + (det2Factor x 0).2 * (det2Factor x 1).1) := rfl

/-- The second packed product. -/
def det2ProductTwo (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairMul (det2Factor x 2) (det2ProductOne x)

theorem det2ProductTwo_fst (x : Fin 258 → ℚ) :
    (det2ProductTwo x).1 = ((det2Factor x 2).1 * (det2ProductOne x).1 + 2 * (det2Factor x 2).2 * (det2ProductOne x).2) := rfl

theorem det2ProductTwo_snd (x : Fin 258 → ℚ) :
    (det2ProductTwo x).2 = ((det2Factor x 2).1 * (det2ProductOne x).2 + (det2Factor x 2).2 * (det2ProductOne x).1) := rfl

/-- The product of all four packed factors, i.e. the stored trace pair of
the detector. -/
def det2Trace (x : Fin 258 → ℚ) : ℚ × ℚ :=
  pairScale (1 / x 154) (pairMul (det2Factor x 3) (det2ProductTwo x))

theorem det2Trace_fst (x : Fin 258 → ℚ) :
    (det2Trace x).1 = (1 / x 154) * (((det2Factor x 3).1 * (det2ProductTwo x).1 + 2 * (det2Factor x 3).2 * (det2ProductTwo x).2)) := rfl

theorem det2Trace_snd (x : Fin 258 → ℚ) :
    (det2Trace x).2 = (1 / x 154) * (((det2Factor x 3).1 * (det2ProductTwo x).2 + (det2Factor x 3).2 * (det2ProductTwo x).1)) := rfl

/-- The twelve values assigned to the packed block. -/
def det2Vals (x : Fin 258 → ℚ) : Fin 12 → ℚ :=
  ![(det2Factor x 0).1, (det2Factor x 0).2, (det2Factor x 1).1,
    (det2Factor x 1).2, (det2Factor x 2).1, (det2Factor x 2).2,
    (det2Factor x 3).1, (det2Factor x 3).2, (det2ProductOne x).1,
    (det2ProductOne x).2, (det2ProductTwo x).1, (det2ProductTwo x).2]

/-- The packed-block assignment of `x`. -/
def det2Assign (x : Fin 258 → ℚ) : Fin 258 → ℚ := det2Fill x (det2Vals x)

/-! ## Reading the constructed coordinates back -/

section Values

variable (x : Fin 258 → ℚ)
theorem det2Assign_235 : det2Assign x 235 = (det2Factor x 0).1 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 0

theorem det2Assign_236 : det2Assign x 236 = (det2Factor x 0).2 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 1

theorem det2Assign_237 : det2Assign x 237 = (det2Factor x 1).1 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 2

theorem det2Assign_238 : det2Assign x 238 = (det2Factor x 1).2 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 3

theorem det2Assign_239 : det2Assign x 239 = (det2Factor x 2).1 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 4

theorem det2Assign_240 : det2Assign x 240 = (det2Factor x 2).2 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 5

theorem det2Assign_241 : det2Assign x 241 = (det2Factor x 3).1 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 6

theorem det2Assign_242 : det2Assign x 242 = (det2Factor x 3).2 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 7

theorem det2Assign_243 : det2Assign x 243 = (det2ProductOne x).1 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 8

theorem det2Assign_244 : det2Assign x 244 = (det2ProductOne x).2 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 9

theorem det2Assign_245 : det2Assign x 245 = (det2ProductTwo x).1 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 10

theorem det2Assign_246 : det2Assign x 246 = (det2ProductTwo x).2 := by
  simpa [det2Assign, det2Coord, det2Vals] using
    det2Fill_coord x (det2Vals x) 11

end Values

section Off

variable (x : Fin 258 → ℚ)
theorem det2Assign_off_84 : det2Assign x 84 = x 84 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_85 : det2Assign x 85 = x 85 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_86 : det2Assign x 86 = x 86 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_87 : det2Assign x 87 = x 87 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_88 : det2Assign x 88 = x 88 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_89 : det2Assign x 89 = x 89 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_90 : det2Assign x 90 = x 90 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_91 : det2Assign x 91 = x 91 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_92 : det2Assign x 92 = x 92 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_93 : det2Assign x 93 = x 93 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_117 : det2Assign x 117 = x 117 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_118 : det2Assign x 118 = x 118 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_119 : det2Assign x 119 = x 119 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_120 : det2Assign x 120 = x 120 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_121 : det2Assign x 121 = x 121 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_122 : det2Assign x 122 = x 122 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_123 : det2Assign x 123 = x 123 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_124 : det2Assign x 124 = x 124 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_129 : det2Assign x 129 = x 129 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_130 : det2Assign x 130 = x 130 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_154 : det2Assign x 154 = x 154 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_186 : det2Assign x 186 = x 186 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_187 : det2Assign x 187 = x 187 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_188 : det2Assign x 188 = x 188 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_189 : det2Assign x 189 = x 189 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_224 : det2Assign x 224 = x 224 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_225 : det2Assign x 225 = x 225 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_226 : det2Assign x 226 = x 226 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_227 : det2Assign x 227 = x 227 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_228 : det2Assign x 228 = x 228 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_247 : det2Assign x 247 = x 247 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_248 : det2Assign x 248 = x 248 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_249 : det2Assign x 249 = x 249 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_250 : det2Assign x 250 = x 250 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_251 : det2Assign x 251 = x 251 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_252 : det2Assign x 252 = x 252 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_253 : det2Assign x 253 = x 253 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_254 : det2Assign x 254 = x 254 :=
  det2Fill_eq_self x _ (by decide +kernel)

theorem det2Assign_off_257 : det2Assign x 257 = x 257 :=
  det2Fill_eq_self x _ (by decide +kernel)

end Off

/-! ## The fourteen `det1` rows of the indexed table -/

/-- The fourteen `det1` rows of the indexed table: the eight stored factor
components, the four stored product components and the two
product-to-trace rows (one-based source labels `175`-`188`). -/
def det1Rows : Finset (Fin 230) :=
  {174, 175, 176, 177, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187}

theorem card_det1Rows : det1Rows.card = 14 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- **Kernel-reflected support check.**  No row of the authoritative table
other than the fourteen `det1` rows reads a `det1` block coordinate. -/
theorem rowSupport_sourceRow_det1Rows_disjoint :
    ∀ i : Fin 230, i ∉ det1Rows →
      Disjoint (rowSupport (sourceRowAt i)) det1Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- **Exact row locality, `det1`.**  The fourteen `det1` rows are exactly the
rows of the authoritative table that read a `det1` block coordinate. -/
theorem forall_mem_det1Rows_iff_not_disjoint :
    ∀ i : Fin 230,
      (i ∈ det1Rows ↔ ¬ Disjoint (rowSupport (sourceRowAt i)) det1Support) := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Pointwise form of the exact row locality of the `det1` block. -/
theorem mem_det1Rows_iff_not_disjoint (i : Fin 230) :
    i ∈ det1Rows ↔ ¬ Disjoint (rowSupport (sourceRowAt i)) det1Support :=
  forall_mem_det1Rows_iff_not_disjoint i

/-- Agreement off the packed block is agreement on the support of every row
which does not read a block coordinate. -/
theorem agree_on_rowSupport_det1 {z w : Fin 258 → ℚ}
    (h : ∀ j, j ∉ det1Support → z j = w j) {r : Raw 258}
    (hd : Disjoint (rowSupport r) det1Support) :
    ∀ j ∈ rowSupport r, z j = w j :=
  fun j hj => h j fun hc => (Finset.disjoint_left.mp hd) hj hc

/-- **Row-level replacement.**  Every row outside the `det1` block is
literally preserved by the fill. -/
theorem tableEval_det1Assign_of_not_mem {c : ℚ} (z : Fin 258 → ℚ) {i : Fin 230}
    (hi : i ∉ det1Rows) :
    tableEval c (det1Assign z) (sourceRowAt i) = tableEval c z (sourceRowAt i) :=
  tableEval_eq_of_agree c (sourceRowAt i)
    (agree_on_rowSupport_det1 (fun j hj => det1Fill_eq_self z _ hj)
      (rowSupport_sourceRow_det1Rows_disjoint i hi))

/-! ### The fourteen rows as indexed table rows -/

/-- Source row `175`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_174 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 86 * y 86 + 8 * y 87 * y 87 + y 129 * y 156 + y 155 * y 186 + y 156 * y 156 - y 156 * y 202 + y 247 * y 256 = 0) : tableEval c y (sourceRowAt 174) = 0 := by
  change tableEval c y [(([86, 86],0),1), (([87, 87],0),8), (([129, 156],0),1), (([155, 186],0),1), (([156, 156],0),1), (([156, 202],0),-1), (([247, 256],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `176`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_175 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 86 * y 87 - 2 * y 130 * y 156 - y 155 * y 187 + y 156 * y 203 - y 248 * y 256 = 0) : tableEval c y (sourceRowAt 175) = 0 := by
  change tableEval c y [(([86, 87],0),4), (([130, 156],0),-2), (([155, 187],0),-1), (([156, 203],0),1), (([248, 256],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `177`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_176 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 84 * y 156 + y 88 * y 88 + 8 * y 89 * y 89 + y 121 * y 155 + y 156 * y 156 - y 156 * y 204 + y 249 * y 256 = 0) : tableEval c y (sourceRowAt 176) = 0 := by
  change tableEval c y [(([84, 156],0),1), (([88, 88],0),1), (([89, 89],0),8), (([121, 155],0),1), (([156, 156],0),1), (([156, 204],0),-1), (([249, 256],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `178`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_177 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 2 * y 85 * y 156 + 4 * y 88 * y 89 - 2 * y 122 * y 155 + y 156 * y 205 - y 250 * y 256 = 0) : tableEval c y (sourceRowAt 177) = 0 := by
  change tableEval c y [(([85, 156],0),2), (([88, 89],0),4), (([122, 155],0),-2), (([156, 205],0),1), (([250, 256],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `179`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_178 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 90 * y 90 + 8 * y 91 * y 91 + y 119 * y 155 + y 156 * y 156 + y 156 * y 188 - y 156 * y 206 + y 251 * y 256 = 0) : tableEval c y (sourceRowAt 178) = 0 := by
  change tableEval c y [(([90, 90],0),1), (([91, 91],0),8), (([119, 155],0),1), (([156, 156],0),1), (([156, 188],0),1), (([156, 206],0),-1), (([251, 256],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `180`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_179 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 90 * y 91 - 2 * y 120 * y 155 - y 156 * y 189 + y 156 * y 207 - y 252 * y 256 = 0) : tableEval c y (sourceRowAt 179) = 0 := by
  change tableEval c y [(([90, 91],0),4), (([120, 155],0),-2), (([156, 189],0),-1), (([156, 207],0),1), (([252, 256],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `181`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_180 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 92 * y 92 + 8 * y 93 * y 93 + y 117 * y 155 + y 123 * y 156 + y 156 * y 156 - y 156 * y 208 + y 253 * y 256 = 0) : tableEval c y (sourceRowAt 180) = 0 := by
  change tableEval c y [(([92, 92],0),1), (([93, 93],0),8), (([117, 155],0),1), (([123, 156],0),1), (([156, 156],0),1), (([156, 208],0),-1), (([253, 256],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `182`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_181 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 92 * y 93 - 2 * y 118 * y 155 - 2 * y 124 * y 156 + y 156 * y 209 - y 254 * y 256 = 0) : tableEval c y (sourceRowAt 181) = 0 := by
  change tableEval c y [(([92, 93],0),4), (([118, 155],0),-2), (([124, 156],0),-2), (([156, 209],0),1), (([254, 256],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `183`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_182 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 156 * y 210 - y 202 * y 204 - 2 * y 203 * y 205 = 0) : tableEval c y (sourceRowAt 182) = 0 := by
  change tableEval c y [(([156, 210],0),1), (([202, 204],0),-1), (([203, 205],0),-2)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `184`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_183 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 156 * y 211 - y 202 * y 205 - y 203 * y 204 = 0) : tableEval c y (sourceRowAt 183) = 0 := by
  change tableEval c y [(([156, 211],0),1), (([202, 205],0),-1), (([203, 204],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `185`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_184 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 156 * y 212 - y 206 * y 210 - 2 * y 207 * y 211 = 0) : tableEval c y (sourceRowAt 184) = 0 := by
  change tableEval c y [(([156, 212],0),1), (([206, 210],0),-1), (([207, 211],0),-2)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `186`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_185 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 156 * y 213 - y 206 * y 211 - y 207 * y 210 = 0) : tableEval c y (sourceRowAt 185) = 0 := by
  change tableEval c y [(([156, 213],0),1), (([206, 211],0),-1), (([207, 210],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `187`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_186 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 156 * y 157 - y 208 * y 212 - 2 * y 209 * y 213 = 0) : tableEval c y (sourceRowAt 186) = 0 := by
  change tableEval c y [(([156, 157],0),1), (([208, 212],0),-1), (([209, 213],0),-2)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `188`, as an explicit equation in the assignment. -/
theorem tableEval_det1Row_187 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 156 * y 158 - y 208 * y 213 - y 209 * y 212 = 0) : tableEval c y (sourceRowAt 187) = 0 := by
  change tableEval c y [(([156, 158],0),1), (([208, 213],0),-1), (([209, 212],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-! ### The fourteen rows at the constructed assignment -/

/-- The explicit equation of source row `175` at the `det1` assignment. -/
theorem det1Equation_174 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 86 * det1Assign x 86 + 8 * det1Assign x 87 * det1Assign x 87 + det1Assign x 129 * det1Assign x 156 + det1Assign x 155 * det1Assign x 186 + det1Assign x 156 * det1Assign x 156 - det1Assign x 156 * det1Assign x 202 + det1Assign x 247 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_86, det1Assign_off_87, det1Assign_off_129, det1Assign_off_155, det1Assign_off_156, det1Assign_off_186, det1Assign_202, det1Assign_off_247, det1Assign_off_256, det1Factor_fst]
  rw [cancelScale h156, det1Numerator_zero_fst]
  ring

/-- The explicit equation of source row `176` at the `det1` assignment. -/
theorem det1Equation_175 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    4 * det1Assign x 86 * det1Assign x 87 - 2 * det1Assign x 130 * det1Assign x 156 - det1Assign x 155 * det1Assign x 187 + det1Assign x 156 * det1Assign x 203 - det1Assign x 248 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_86, det1Assign_off_87, det1Assign_off_130, det1Assign_off_155, det1Assign_off_156, det1Assign_off_187, det1Assign_203, det1Assign_off_248, det1Assign_off_256, det1Factor_snd]
  rw [cancelScale h156, det1Numerator_zero_snd]
  ring

/-- The explicit equation of source row `177` at the `det1` assignment. -/
theorem det1Equation_176 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 84 * det1Assign x 156 + det1Assign x 88 * det1Assign x 88 + 8 * det1Assign x 89 * det1Assign x 89 + det1Assign x 121 * det1Assign x 155 + det1Assign x 156 * det1Assign x 156 - det1Assign x 156 * det1Assign x 204 + det1Assign x 249 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_84, det1Assign_off_88, det1Assign_off_89, det1Assign_off_121, det1Assign_off_155, det1Assign_off_156, det1Assign_204, det1Assign_off_249, det1Assign_off_256, det1Factor_fst]
  rw [cancelScale h156, det1Numerator_one_fst]
  ring

/-- The explicit equation of source row `178` at the `det1` assignment. -/
theorem det1Equation_177 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    2 * det1Assign x 85 * det1Assign x 156 + 4 * det1Assign x 88 * det1Assign x 89 - 2 * det1Assign x 122 * det1Assign x 155 + det1Assign x 156 * det1Assign x 205 - det1Assign x 250 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_85, det1Assign_off_88, det1Assign_off_89, det1Assign_off_122, det1Assign_off_155, det1Assign_off_156, det1Assign_205, det1Assign_off_250, det1Assign_off_256, det1Factor_snd]
  rw [cancelScale h156, det1Numerator_one_snd]
  ring

/-- The explicit equation of source row `179` at the `det1` assignment. -/
theorem det1Equation_178 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 90 * det1Assign x 90 + 8 * det1Assign x 91 * det1Assign x 91 + det1Assign x 119 * det1Assign x 155 + det1Assign x 156 * det1Assign x 156 + det1Assign x 156 * det1Assign x 188 - det1Assign x 156 * det1Assign x 206 + det1Assign x 251 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_90, det1Assign_off_91, det1Assign_off_119, det1Assign_off_155, det1Assign_off_156, det1Assign_off_188, det1Assign_206, det1Assign_off_251, det1Assign_off_256, det1Factor_fst]
  rw [cancelScale h156, det1Numerator_two_fst]
  ring

/-- The explicit equation of source row `180` at the `det1` assignment. -/
theorem det1Equation_179 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    4 * det1Assign x 90 * det1Assign x 91 - 2 * det1Assign x 120 * det1Assign x 155 - det1Assign x 156 * det1Assign x 189 + det1Assign x 156 * det1Assign x 207 - det1Assign x 252 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_90, det1Assign_off_91, det1Assign_off_120, det1Assign_off_155, det1Assign_off_156, det1Assign_off_189, det1Assign_207, det1Assign_off_252, det1Assign_off_256, det1Factor_snd]
  rw [cancelScale h156, det1Numerator_two_snd]
  ring

/-- The explicit equation of source row `181` at the `det1` assignment. -/
theorem det1Equation_180 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 92 * det1Assign x 92 + 8 * det1Assign x 93 * det1Assign x 93 + det1Assign x 117 * det1Assign x 155 + det1Assign x 123 * det1Assign x 156 + det1Assign x 156 * det1Assign x 156 - det1Assign x 156 * det1Assign x 208 + det1Assign x 253 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_92, det1Assign_off_93, det1Assign_off_117, det1Assign_off_123, det1Assign_off_155, det1Assign_off_156, det1Assign_208, det1Assign_off_253, det1Assign_off_256, det1Factor_fst]
  rw [cancelScale h156, det1Numerator_three_fst]
  ring

/-- The explicit equation of source row `182` at the `det1` assignment. -/
theorem det1Equation_181 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    4 * det1Assign x 92 * det1Assign x 93 - 2 * det1Assign x 118 * det1Assign x 155 - 2 * det1Assign x 124 * det1Assign x 156 + det1Assign x 156 * det1Assign x 209 - det1Assign x 254 * det1Assign x 256 = 0 := by
  simp only [det1Assign_off_92, det1Assign_off_93, det1Assign_off_118, det1Assign_off_124, det1Assign_off_155, det1Assign_off_156, det1Assign_209, det1Assign_off_254, det1Assign_off_256, det1Factor_snd]
  rw [cancelScale h156, det1Numerator_three_snd]
  ring

/-- The explicit equation of source row `183` at the `det1` assignment. -/
theorem det1Equation_182 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 156 * det1Assign x 210 - det1Assign x 202 * det1Assign x 204 - 2 * det1Assign x 203 * det1Assign x 205 = 0 := by
  simp only [det1Assign_off_156, det1Assign_202, det1Assign_203, det1Assign_204, det1Assign_205, det1Assign_210, det1ProductOne_fst, det1Factor_fst, det1Factor_snd]
  rw [cancelScale h156]
  ring

/-- The explicit equation of source row `184` at the `det1` assignment. -/
theorem det1Equation_183 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 156 * det1Assign x 211 - det1Assign x 202 * det1Assign x 205 - det1Assign x 203 * det1Assign x 204 = 0 := by
  simp only [det1Assign_off_156, det1Assign_202, det1Assign_203, det1Assign_204, det1Assign_205, det1Assign_211, det1ProductOne_snd, det1Factor_fst, det1Factor_snd]
  rw [cancelScale h156]
  ring

/-- The explicit equation of source row `185` at the `det1` assignment. -/
theorem det1Equation_184 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 156 * det1Assign x 212 - det1Assign x 206 * det1Assign x 210 - 2 * det1Assign x 207 * det1Assign x 211 = 0 := by
  simp only [det1Assign_off_156, det1Assign_206, det1Assign_207, det1Assign_210, det1Assign_211, det1Assign_212, det1ProductTwo_fst, det1Factor_fst, det1Factor_snd, det1ProductOne_fst, det1ProductOne_snd]
  rw [cancelScale h156]
  ring

/-- The explicit equation of source row `186` at the `det1` assignment. -/
theorem det1Equation_185 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) :
    det1Assign x 156 * det1Assign x 213 - det1Assign x 206 * det1Assign x 211 - det1Assign x 207 * det1Assign x 210 = 0 := by
  simp only [det1Assign_off_156, det1Assign_206, det1Assign_207, det1Assign_210, det1Assign_211, det1Assign_213, det1ProductTwo_snd, det1Factor_fst, det1Factor_snd, det1ProductOne_fst, det1ProductOne_snd]
  rw [cancelScale h156]
  ring

/-- The explicit equation of source row `187` at the `det1` assignment. -/
theorem det1Equation_186 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) (h157 : x 157 = (det1Trace x).1) :
    det1Assign x 156 * det1Assign x 157 - det1Assign x 208 * det1Assign x 212 - 2 * det1Assign x 209 * det1Assign x 213 = 0 := by
  simp only [det1Assign_off_156, det1Assign_off_157, det1Assign_208, det1Assign_209, det1Assign_212, det1Assign_213, det1Trace_fst, det1Factor_fst, det1Factor_snd, det1ProductTwo_fst, det1ProductTwo_snd, h157]
  rw [cancelScale h156]
  ring

/-- The explicit equation of source row `188` at the `det1` assignment. -/
theorem det1Equation_187 {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) (h158 : x 158 = (det1Trace x).2) :
    det1Assign x 156 * det1Assign x 158 - det1Assign x 208 * det1Assign x 213 - det1Assign x 209 * det1Assign x 212 = 0 := by
  simp only [det1Assign_off_156, det1Assign_off_158, det1Assign_208, det1Assign_209, det1Assign_212, det1Assign_213, det1Trace_snd, det1Factor_fst, det1Factor_snd, det1ProductTwo_fst, det1ProductTwo_snd, h158]
  rw [cancelScale h156]
  ring

/-- The constructed assignment solves every `det1` row of the table. -/
theorem tableEval_det1Assign_of_mem {c : ℚ} {x : Fin 258 → ℚ}
    (h156 : x 156 ≠ 0) (h157 : x 157 = (det1Trace x).1) (h158 : x 158 = (det1Trace x).2) (i : Fin 230) (hi : i ∈ det1Rows) :
    tableEval c (det1Assign x) (sourceRowAt i) = 0 := by
  have e174 := det1Equation_174 h156
  have e175 := det1Equation_175 h156
  have e176 := det1Equation_176 h156
  have e177 := det1Equation_177 h156
  have e178 := det1Equation_178 h156
  have e179 := det1Equation_179 h156
  have e180 := det1Equation_180 h156
  have e181 := det1Equation_181 h156
  have e182 := det1Equation_182 h156
  have e183 := det1Equation_183 h156
  have e184 := det1Equation_184 h156
  have e185 := det1Equation_185 h156
  have e186 := det1Equation_186 h156 h157
  have e187 := det1Equation_187 h156 h158
  simp only [det1Rows, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableEval_det1Row_174 (det1Assign x) e174
  · exact tableEval_det1Row_175 (det1Assign x) e175
  · exact tableEval_det1Row_176 (det1Assign x) e176
  · exact tableEval_det1Row_177 (det1Assign x) e177
  · exact tableEval_det1Row_178 (det1Assign x) e178
  · exact tableEval_det1Row_179 (det1Assign x) e179
  · exact tableEval_det1Row_180 (det1Assign x) e180
  · exact tableEval_det1Row_181 (det1Assign x) e181
  · exact tableEval_det1Row_182 (det1Assign x) e182
  · exact tableEval_det1Row_183 (det1Assign x) e183
  · exact tableEval_det1Row_184 (det1Assign x) e184
  · exact tableEval_det1Row_185 (det1Assign x) e185
  · exact tableEval_det1Row_186 (det1Assign x) e186
  · exact tableEval_det1Row_187 (det1Assign x) e187

/-- **The `det1` block can be filled.** -/
theorem exists_oldRows_of_det1Rest {c : ℚ} {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) (h157 : x 157 = (det1Trace x).1) (h158 : x 158 = (det1Trace x).2)
    (hrest : ∀ i : Fin 230, i ∉ det1Rows → tableEval c x (sourceRowAt i) = 0) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧ (∀ j, j ∉ det1Support → y j = x j) := by
  refine ⟨det1Assign x, (oldRows_iff_indexed c (det1Assign x)).mpr ?_,
    fun j hj => det1Fill_eq_self x _ hj⟩
  intro i
  by_cases hi : i ∈ det1Rows
  · exact tableEval_det1Assign_of_mem h156 h157 h158 i hi
  · rw [tableEval_det1Assign_of_not_mem x hi]
    exact hrest i hi

/-- The converse extraction for the `det1` block. -/
theorem det1Rest_of_exists {c : ℚ} {x : Fin 258 → ℚ}
    (h : ∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ det1Support → y j = x j) :
    ∀ i : Fin 230, i ∉ det1Rows → tableEval c x (sourceRowAt i) = 0 := by
  obtain ⟨y, hOld, hagree⟩ := h
  intro i hi
  have hd := rowSupport_sourceRow_det1Rows_disjoint i hi
  rw [← tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport_det1 hagree hd)]
  exact (oldRows_iff_indexed c y).mp hOld i

/-- **Row-level equivalence for the `det1` block.** -/
theorem exists_oldRows_iff_det1Rest {c : ℚ} {x : Fin 258 → ℚ} (h156 : x 156 ≠ 0) (h157 : x 157 = (det1Trace x).1) (h158 : x 158 = (det1Trace x).2) :
    (∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ det1Support → y j = x j) ↔
      ∀ i : Fin 230, i ∉ det1Rows → tableEval c x (sourceRowAt i) = 0 :=
  ⟨det1Rest_of_exists, exists_oldRows_of_det1Rest h156 h157 h158⟩

/-! ### What the packed trace pair reads -/

/-- The coordinates read by the `det1` packed trace pair. -/
def det1TraceSupport : Finset (Fin 258) :=
  {84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 117, 118, 119, 
   120, 121, 122, 123, 124, 129, 130, 155, 156, 186, 187, 188, 189, 
   247, 248, 249, 250, 251, 252, 253, 254, 256}

/-- The `det1` numerator only reads the trace support. -/
theorem det1Numerator_eq_of_agree {z w : Fin 258 → ℚ}
    (h : ∀ j ∈ det1TraceSupport, z j = w j) (k : Fin 4) :
    det1Numerator z k = det1Numerator w k := by
  have h84 := h 84 (by decide +kernel)
  have h85 := h 85 (by decide +kernel)
  have h86 := h 86 (by decide +kernel)
  have h87 := h 87 (by decide +kernel)
  have h88 := h 88 (by decide +kernel)
  have h89 := h 89 (by decide +kernel)
  have h90 := h 90 (by decide +kernel)
  have h91 := h 91 (by decide +kernel)
  have h92 := h 92 (by decide +kernel)
  have h93 := h 93 (by decide +kernel)
  have h117 := h 117 (by decide +kernel)
  have h118 := h 118 (by decide +kernel)
  have h119 := h 119 (by decide +kernel)
  have h120 := h 120 (by decide +kernel)
  have h121 := h 121 (by decide +kernel)
  have h122 := h 122 (by decide +kernel)
  have h123 := h 123 (by decide +kernel)
  have h124 := h 124 (by decide +kernel)
  have h129 := h 129 (by decide +kernel)
  have h130 := h 130 (by decide +kernel)
  have h155 := h 155 (by decide +kernel)
  have h156 := h 156 (by decide +kernel)
  have h186 := h 186 (by decide +kernel)
  have h187 := h 187 (by decide +kernel)
  have h188 := h 188 (by decide +kernel)
  have h189 := h 189 (by decide +kernel)
  have h247 := h 247 (by decide +kernel)
  have h248 := h 248 (by decide +kernel)
  have h249 := h 249 (by decide +kernel)
  have h250 := h 250 (by decide +kernel)
  have h251 := h 251 (by decide +kernel)
  have h252 := h 252 (by decide +kernel)
  have h253 := h 253 (by decide +kernel)
  have h254 := h 254 (by decide +kernel)
  have h256 := h 256 (by decide +kernel)
  fin_cases k
  · show det1Numerator z 0 = det1Numerator w 0
    refine Prod.ext ?_ ?_
    · simp only [det1Numerator_zero_fst, h86, h87, h129, h156, h155, h186, h247, h256]
    · simp only [det1Numerator_zero_snd, h86, h87, h130, h156, h155, h187, h248, h256]
  · show det1Numerator z 1 = det1Numerator w 1
    refine Prod.ext ?_ ?_
    · simp only [det1Numerator_one_fst, h84, h156, h88, h89, h121, h155, h249, h256]
    · simp only [det1Numerator_one_snd, h85, h156, h88, h89, h122, h155, h250, h256]
  · show det1Numerator z 2 = det1Numerator w 2
    refine Prod.ext ?_ ?_
    · simp only [det1Numerator_two_fst, h90, h91, h119, h155, h156, h188, h251, h256]
    · simp only [det1Numerator_two_snd, h90, h91, h120, h155, h156, h189, h252, h256]
  · show det1Numerator z 3 = det1Numerator w 3
    refine Prod.ext ?_ ?_
    · simp only [det1Numerator_three_fst, h92, h93, h117, h155, h123, h156, h253, h256]
    · simp only [det1Numerator_three_snd, h92, h93, h118, h155, h124, h156, h254, h256]

/-- The stored `det1` trace pair only reads the trace support. -/
theorem det1Trace_eq_of_agree {z w : Fin 258 → ℚ}
    (h : ∀ j ∈ det1TraceSupport, z j = w j) :
    det1Trace z = det1Trace w := by
  have h156 := h 156 (by decide +kernel)
  have h1 : det1Numerator z 0 = det1Numerator w 0 := det1Numerator_eq_of_agree h 0
  have h2 : det1Numerator z 1 = det1Numerator w 1 := det1Numerator_eq_of_agree h 1
  have h3 : det1Numerator z 2 = det1Numerator w 2 := det1Numerator_eq_of_agree h 2
  have h4 : det1Numerator z 3 = det1Numerator w 3 := det1Numerator_eq_of_agree h 3
  simp only [det1Trace, det1ProductTwo, det1ProductOne, det1Factor, pairScale, pairMul, h156, h1, h2, h3, h4]


/-! ## The fourteen `det2` rows of the indexed table -/

/-- The fourteen `det2` rows of the indexed table: the eight stored factor
components, the four stored product components and the two
product-to-trace rows (one-based source labels `206`-`219`). -/
def det2Rows : Finset (Fin 230) :=
  {205, 206, 207, 208, 209, 210, 211, 212, 213, 214, 215, 216, 217, 218}

theorem card_det2Rows : det2Rows.card = 14 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- **Kernel-reflected support check.**  No row of the authoritative table
other than the fourteen `det2` rows reads a `det2` block coordinate. -/
theorem rowSupport_sourceRow_det2Rows_disjoint :
    ∀ i : Fin 230, i ∉ det2Rows →
      Disjoint (rowSupport (sourceRowAt i)) det2Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- **Exact row locality, `det2`.**  The fourteen `det2` rows are exactly the
rows of the authoritative table that read a `det2` block coordinate. -/
theorem forall_mem_det2Rows_iff_not_disjoint :
    ∀ i : Fin 230,
      (i ∈ det2Rows ↔ ¬ Disjoint (rowSupport (sourceRowAt i)) det2Support) := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Pointwise form of the exact row locality of the `det2` block. -/
theorem mem_det2Rows_iff_not_disjoint (i : Fin 230) :
    i ∈ det2Rows ↔ ¬ Disjoint (rowSupport (sourceRowAt i)) det2Support :=
  forall_mem_det2Rows_iff_not_disjoint i

/-- Agreement off the packed block is agreement on the support of every row
which does not read a block coordinate. -/
theorem agree_on_rowSupport_det2 {z w : Fin 258 → ℚ}
    (h : ∀ j, j ∉ det2Support → z j = w j) {r : Raw 258}
    (hd : Disjoint (rowSupport r) det2Support) :
    ∀ j ∈ rowSupport r, z j = w j :=
  fun j hj => h j fun hc => (Finset.disjoint_left.mp hd) hj hc

/-- **Row-level replacement.**  Every row outside the `det2` block is
literally preserved by the fill. -/
theorem tableEval_det2Assign_of_not_mem {c : ℚ} (z : Fin 258 → ℚ) {i : Fin 230}
    (hi : i ∉ det2Rows) :
    tableEval c (det2Assign z) (sourceRowAt i) = tableEval c z (sourceRowAt i) :=
  tableEval_eq_of_agree c (sourceRowAt i)
    (agree_on_rowSupport_det2 (fun j hj => det2Fill_eq_self z _ hj)
      (rowSupport_sourceRow_det2Rows_disjoint i hi))

/-! ### The fourteen rows as indexed table rows -/

/-- Source row `206`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_205 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 86 * y 86 + 8 * y 87 * y 87 + y 129 * y 225 + y 186 * y 224 + y 226 - y 226 * y 235 + y 247 * y 257 = 0) : tableEval c y (sourceRowAt 205) = 0 := by
  change tableEval c y [(([86, 86],0),1), (([87, 87],0),8), (([129, 225],0),1), (([186, 224],0),1), (([226],0),1), (([226, 235],0),-1), (([247, 257],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `207`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_206 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 86 * y 87 - 2 * y 130 * y 225 - y 187 * y 224 + y 226 * y 236 - y 248 * y 257 = 0) : tableEval c y (sourceRowAt 206) = 0 := by
  change tableEval c y [(([86, 87],0),4), (([130, 225],0),-2), (([187, 224],0),-1), (([226, 236],0),1), (([248, 257],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `208`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_207 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 84 * y 225 + y 88 * y 88 + 8 * y 89 * y 89 + y 121 * y 224 + y 226 - y 226 * y 237 + y 249 * y 257 = 0) : tableEval c y (sourceRowAt 207) = 0 := by
  change tableEval c y [(([84, 225],0),1), (([88, 88],0),1), (([89, 89],0),8), (([121, 224],0),1), (([226],0),1), (([226, 237],0),-1), (([249, 257],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `209`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_208 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 2 * y 85 * y 225 + 4 * y 88 * y 89 - 2 * y 122 * y 224 + y 226 * y 238 - y 250 * y 257 = 0) : tableEval c y (sourceRowAt 208) = 0 := by
  change tableEval c y [(([85, 225],0),2), (([88, 89],0),4), (([122, 224],0),-2), (([226, 238],0),1), (([250, 257],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `210`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_209 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 90 * y 90 + 8 * y 91 * y 91 + y 119 * y 224 + y 188 * y 225 + y 226 - y 226 * y 239 + y 251 * y 257 = 0) : tableEval c y (sourceRowAt 209) = 0 := by
  change tableEval c y [(([90, 90],0),1), (([91, 91],0),8), (([119, 224],0),1), (([188, 225],0),1), (([226],0),1), (([226, 239],0),-1), (([251, 257],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `211`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_210 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 90 * y 91 - 2 * y 120 * y 224 - y 189 * y 225 + y 226 * y 240 - y 252 * y 257 = 0) : tableEval c y (sourceRowAt 210) = 0 := by
  change tableEval c y [(([90, 91],0),4), (([120, 224],0),-2), (([189, 225],0),-1), (([226, 240],0),1), (([252, 257],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `212`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_211 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 92 * y 92 + 8 * y 93 * y 93 + y 117 * y 224 + y 123 * y 225 + y 226 - y 226 * y 241 + y 253 * y 257 = 0) : tableEval c y (sourceRowAt 211) = 0 := by
  change tableEval c y [(([92, 92],0),1), (([93, 93],0),8), (([117, 224],0),1), (([123, 225],0),1), (([226],0),1), (([226, 241],0),-1), (([253, 257],0),1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `213`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_212 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : 4 * y 92 * y 93 - 2 * y 118 * y 224 - 2 * y 124 * y 225 + y 226 * y 242 - y 254 * y 257 = 0) : tableEval c y (sourceRowAt 212) = 0 := by
  change tableEval c y [(([92, 93],0),4), (([118, 224],0),-2), (([124, 225],0),-2), (([226, 242],0),1), (([254, 257],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `214`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_213 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 235 * y 237 + 2 * y 236 * y 238 - y 243 = 0) : tableEval c y (sourceRowAt 213) = 0 := by
  change tableEval c y [(([235, 237],0),1), (([236, 238],0),2), (([243],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `215`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_214 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 235 * y 238 + y 236 * y 237 - y 244 = 0) : tableEval c y (sourceRowAt 214) = 0 := by
  change tableEval c y [(([235, 238],0),1), (([236, 237],0),1), (([244],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `216`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_215 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 239 * y 243 + 2 * y 240 * y 244 - y 245 = 0) : tableEval c y (sourceRowAt 215) = 0 := by
  change tableEval c y [(([239, 243],0),1), (([240, 244],0),2), (([245],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `217`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_216 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 239 * y 244 + y 240 * y 243 - y 246 = 0) : tableEval c y (sourceRowAt 216) = 0 := by
  change tableEval c y [(([239, 244],0),1), (([240, 243],0),1), (([246],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `218`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_217 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 154 * y 227 - y 241 * y 245 - 2 * y 242 * y 246 = 0) : tableEval c y (sourceRowAt 217) = 0 := by
  change tableEval c y [(([154, 227],0),1), (([241, 245],0),-1), (([242, 246],0),-2)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-- Source row `219`, as an explicit equation in the assignment. -/
theorem tableEval_det2Row_218 {c : ℚ} (y : Fin 258 → ℚ)
    (hr : y 154 * y 228 - y 241 * y 246 - y 242 * y 245 = 0) : tableEval c y (sourceRowAt 218) = 0 := by
  change tableEval c y [(([154, 228],0),1), (([241, 246],0),-1), (([242, 245],0),-1)] = 0
  norm_num [tableEval, keyEval, Sparse.eval]
  linear_combination hr

/-! ### The fourteen rows at the constructed assignment -/

/-- The explicit equation of source row `206` at the `det2` assignment. -/
theorem det2Equation_205 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 86 * det2Assign x 86 + 8 * det2Assign x 87 * det2Assign x 87 + det2Assign x 129 * det2Assign x 225 + det2Assign x 186 * det2Assign x 224 + det2Assign x 226 - det2Assign x 226 * det2Assign x 235 + det2Assign x 247 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_86, det2Assign_off_87, det2Assign_off_129, det2Assign_off_186, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_235, det2Assign_off_247, det2Assign_off_257, det2Factor_fst]
  rw [cancelScale h226, det2Numerator_zero_fst]
  ring

/-- The explicit equation of source row `207` at the `det2` assignment. -/
theorem det2Equation_206 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    4 * det2Assign x 86 * det2Assign x 87 - 2 * det2Assign x 130 * det2Assign x 225 - det2Assign x 187 * det2Assign x 224 + det2Assign x 226 * det2Assign x 236 - det2Assign x 248 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_86, det2Assign_off_87, det2Assign_off_130, det2Assign_off_187, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_236, det2Assign_off_248, det2Assign_off_257, det2Factor_snd]
  rw [cancelScale h226, det2Numerator_zero_snd]
  ring

/-- The explicit equation of source row `208` at the `det2` assignment. -/
theorem det2Equation_207 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 84 * det2Assign x 225 + det2Assign x 88 * det2Assign x 88 + 8 * det2Assign x 89 * det2Assign x 89 + det2Assign x 121 * det2Assign x 224 + det2Assign x 226 - det2Assign x 226 * det2Assign x 237 + det2Assign x 249 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_84, det2Assign_off_88, det2Assign_off_89, det2Assign_off_121, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_237, det2Assign_off_249, det2Assign_off_257, det2Factor_fst]
  rw [cancelScale h226, det2Numerator_one_fst]
  ring

/-- The explicit equation of source row `209` at the `det2` assignment. -/
theorem det2Equation_208 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    2 * det2Assign x 85 * det2Assign x 225 + 4 * det2Assign x 88 * det2Assign x 89 - 2 * det2Assign x 122 * det2Assign x 224 + det2Assign x 226 * det2Assign x 238 - det2Assign x 250 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_85, det2Assign_off_88, det2Assign_off_89, det2Assign_off_122, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_238, det2Assign_off_250, det2Assign_off_257, det2Factor_snd]
  rw [cancelScale h226, det2Numerator_one_snd]
  ring

/-- The explicit equation of source row `210` at the `det2` assignment. -/
theorem det2Equation_209 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 90 * det2Assign x 90 + 8 * det2Assign x 91 * det2Assign x 91 + det2Assign x 119 * det2Assign x 224 + det2Assign x 188 * det2Assign x 225 + det2Assign x 226 - det2Assign x 226 * det2Assign x 239 + det2Assign x 251 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_90, det2Assign_off_91, det2Assign_off_119, det2Assign_off_188, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_239, det2Assign_off_251, det2Assign_off_257, det2Factor_fst]
  rw [cancelScale h226, det2Numerator_two_fst]
  ring

/-- The explicit equation of source row `211` at the `det2` assignment. -/
theorem det2Equation_210 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    4 * det2Assign x 90 * det2Assign x 91 - 2 * det2Assign x 120 * det2Assign x 224 - det2Assign x 189 * det2Assign x 225 + det2Assign x 226 * det2Assign x 240 - det2Assign x 252 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_90, det2Assign_off_91, det2Assign_off_120, det2Assign_off_189, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_240, det2Assign_off_252, det2Assign_off_257, det2Factor_snd]
  rw [cancelScale h226, det2Numerator_two_snd]
  ring

/-- The explicit equation of source row `212` at the `det2` assignment. -/
theorem det2Equation_211 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 92 * det2Assign x 92 + 8 * det2Assign x 93 * det2Assign x 93 + det2Assign x 117 * det2Assign x 224 + det2Assign x 123 * det2Assign x 225 + det2Assign x 226 - det2Assign x 226 * det2Assign x 241 + det2Assign x 253 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_92, det2Assign_off_93, det2Assign_off_117, det2Assign_off_123, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_241, det2Assign_off_253, det2Assign_off_257, det2Factor_fst]
  rw [cancelScale h226, det2Numerator_three_fst]
  ring

/-- The explicit equation of source row `213` at the `det2` assignment. -/
theorem det2Equation_212 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    4 * det2Assign x 92 * det2Assign x 93 - 2 * det2Assign x 118 * det2Assign x 224 - 2 * det2Assign x 124 * det2Assign x 225 + det2Assign x 226 * det2Assign x 242 - det2Assign x 254 * det2Assign x 257 = 0 := by
  simp only [det2Assign_off_92, det2Assign_off_93, det2Assign_off_118, det2Assign_off_124, det2Assign_off_224, det2Assign_off_225, det2Assign_off_226, det2Assign_242, det2Assign_off_254, det2Assign_off_257, det2Factor_snd]
  rw [cancelScale h226, det2Numerator_three_snd]
  ring

/-- The explicit equation of source row `214` at the `det2` assignment. -/
theorem det2Equation_213 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 235 * det2Assign x 237 + 2 * det2Assign x 236 * det2Assign x 238 - det2Assign x 243 = 0 := by
  simp only [det2Assign_235, det2Assign_236, det2Assign_237, det2Assign_238, det2Assign_243, det2ProductOne_fst, det2Factor_fst, det2Factor_snd]
  ring

/-- The explicit equation of source row `215` at the `det2` assignment. -/
theorem det2Equation_214 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 235 * det2Assign x 238 + det2Assign x 236 * det2Assign x 237 - det2Assign x 244 = 0 := by
  simp only [det2Assign_235, det2Assign_236, det2Assign_237, det2Assign_238, det2Assign_244, det2ProductOne_snd, det2Factor_fst, det2Factor_snd]
  ring

/-- The explicit equation of source row `216` at the `det2` assignment. -/
theorem det2Equation_215 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 239 * det2Assign x 243 + 2 * det2Assign x 240 * det2Assign x 244 - det2Assign x 245 = 0 := by
  simp only [det2Assign_239, det2Assign_240, det2Assign_243, det2Assign_244, det2Assign_245, det2ProductTwo_fst, det2Factor_fst, det2Factor_snd, det2ProductOne_fst, det2ProductOne_snd]
  ring

/-- The explicit equation of source row `217` at the `det2` assignment. -/
theorem det2Equation_216 {x : Fin 258 → ℚ} (h226 : x 226 ≠ 0) :
    det2Assign x 239 * det2Assign x 244 + det2Assign x 240 * det2Assign x 243 - det2Assign x 246 = 0 := by
  simp only [det2Assign_239, det2Assign_240, det2Assign_243, det2Assign_244, det2Assign_246, det2ProductTwo_snd, det2Factor_fst, det2Factor_snd, det2ProductOne_fst, det2ProductOne_snd]
  ring

/-- The explicit equation of source row `218` at the `det2` assignment. -/
theorem det2Equation_217 {x : Fin 258 → ℚ} (h154 : x 154 ≠ 0) (h226 : x 226 ≠ 0) (h227 : x 227 = (det2Trace x).1) :
    det2Assign x 154 * det2Assign x 227 - det2Assign x 241 * det2Assign x 245 - 2 * det2Assign x 242 * det2Assign x 246 = 0 := by
  simp only [det2Assign_off_154, det2Assign_off_227, det2Assign_241, det2Assign_242, det2Assign_245, det2Assign_246, det2Trace_fst, det2Factor_fst, det2Factor_snd, det2ProductTwo_fst, det2ProductTwo_snd, h227]
  rw [cancelScale h154]
  ring

/-- The explicit equation of source row `219` at the `det2` assignment. -/
theorem det2Equation_218 {x : Fin 258 → ℚ} (h154 : x 154 ≠ 0) (h226 : x 226 ≠ 0) (h228 : x 228 = (det2Trace x).2) :
    det2Assign x 154 * det2Assign x 228 - det2Assign x 241 * det2Assign x 246 - det2Assign x 242 * det2Assign x 245 = 0 := by
  simp only [det2Assign_off_154, det2Assign_off_228, det2Assign_241, det2Assign_242, det2Assign_245, det2Assign_246, det2Trace_snd, det2Factor_fst, det2Factor_snd, det2ProductTwo_fst, det2ProductTwo_snd, h228]
  rw [cancelScale h154]
  ring

/-- The constructed assignment solves every `det2` row of the table. -/
theorem tableEval_det2Assign_of_mem {c : ℚ} {x : Fin 258 → ℚ}
    (h154 : x 154 ≠ 0) (h226 : x 226 ≠ 0) (h227 : x 227 = (det2Trace x).1) (h228 : x 228 = (det2Trace x).2) (i : Fin 230) (hi : i ∈ det2Rows) :
    tableEval c (det2Assign x) (sourceRowAt i) = 0 := by
  have e205 := det2Equation_205 h226
  have e206 := det2Equation_206 h226
  have e207 := det2Equation_207 h226
  have e208 := det2Equation_208 h226
  have e209 := det2Equation_209 h226
  have e210 := det2Equation_210 h226
  have e211 := det2Equation_211 h226
  have e212 := det2Equation_212 h226
  have e213 := det2Equation_213 h226
  have e214 := det2Equation_214 h226
  have e215 := det2Equation_215 h226
  have e216 := det2Equation_216 h226
  have e217 := det2Equation_217 h154 h226 h227
  have e218 := det2Equation_218 h154 h226 h228
  simp only [det2Rows, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact tableEval_det2Row_205 (det2Assign x) e205
  · exact tableEval_det2Row_206 (det2Assign x) e206
  · exact tableEval_det2Row_207 (det2Assign x) e207
  · exact tableEval_det2Row_208 (det2Assign x) e208
  · exact tableEval_det2Row_209 (det2Assign x) e209
  · exact tableEval_det2Row_210 (det2Assign x) e210
  · exact tableEval_det2Row_211 (det2Assign x) e211
  · exact tableEval_det2Row_212 (det2Assign x) e212
  · exact tableEval_det2Row_213 (det2Assign x) e213
  · exact tableEval_det2Row_214 (det2Assign x) e214
  · exact tableEval_det2Row_215 (det2Assign x) e215
  · exact tableEval_det2Row_216 (det2Assign x) e216
  · exact tableEval_det2Row_217 (det2Assign x) e217
  · exact tableEval_det2Row_218 (det2Assign x) e218

/-- **The `det2` block can be filled.** -/
theorem exists_oldRows_of_det2Rest {c : ℚ} {x : Fin 258 → ℚ} (h154 : x 154 ≠ 0) (h226 : x 226 ≠ 0) (h227 : x 227 = (det2Trace x).1) (h228 : x 228 = (det2Trace x).2)
    (hrest : ∀ i : Fin 230, i ∉ det2Rows → tableEval c x (sourceRowAt i) = 0) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧ (∀ j, j ∉ det2Support → y j = x j) := by
  refine ⟨det2Assign x, (oldRows_iff_indexed c (det2Assign x)).mpr ?_,
    fun j hj => det2Fill_eq_self x _ hj⟩
  intro i
  by_cases hi : i ∈ det2Rows
  · exact tableEval_det2Assign_of_mem h154 h226 h227 h228 i hi
  · rw [tableEval_det2Assign_of_not_mem x hi]
    exact hrest i hi

/-- The converse extraction for the `det2` block. -/
theorem det2Rest_of_exists {c : ℚ} {x : Fin 258 → ℚ}
    (h : ∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ det2Support → y j = x j) :
    ∀ i : Fin 230, i ∉ det2Rows → tableEval c x (sourceRowAt i) = 0 := by
  obtain ⟨y, hOld, hagree⟩ := h
  intro i hi
  have hd := rowSupport_sourceRow_det2Rows_disjoint i hi
  rw [← tableEval_eq_of_agree c (sourceRowAt i) (agree_on_rowSupport_det2 hagree hd)]
  exact (oldRows_iff_indexed c y).mp hOld i

/-- **Row-level equivalence for the `det2` block.** -/
theorem exists_oldRows_iff_det2Rest {c : ℚ} {x : Fin 258 → ℚ} (h154 : x 154 ≠ 0) (h226 : x 226 ≠ 0) (h227 : x 227 = (det2Trace x).1) (h228 : x 228 = (det2Trace x).2) :
    (∃ y : Fin 258 → ℚ, OldRows c y ∧ ∀ j, j ∉ det2Support → y j = x j) ↔
      ∀ i : Fin 230, i ∉ det2Rows → tableEval c x (sourceRowAt i) = 0 :=
  ⟨det2Rest_of_exists, exists_oldRows_of_det2Rest h154 h226 h227 h228⟩

/-! ### What the packed trace pair reads -/

/-- The coordinates read by the `det2` packed trace pair. -/
def det2TraceSupport : Finset (Fin 258) :=
  {84, 85, 86, 87, 88, 89, 90, 91, 92, 93, 117, 118, 119, 
   120, 121, 122, 123, 124, 129, 130, 154, 186, 187, 188, 189, 224, 
   225, 226, 247, 248, 249, 250, 251, 252, 253, 254, 257}

/-- The `det2` numerator only reads the trace support. -/
theorem det2Numerator_eq_of_agree {z w : Fin 258 → ℚ}
    (h : ∀ j ∈ det2TraceSupport, z j = w j) (k : Fin 4) :
    det2Numerator z k = det2Numerator w k := by
  have h84 := h 84 (by decide +kernel)
  have h85 := h 85 (by decide +kernel)
  have h86 := h 86 (by decide +kernel)
  have h87 := h 87 (by decide +kernel)
  have h88 := h 88 (by decide +kernel)
  have h89 := h 89 (by decide +kernel)
  have h90 := h 90 (by decide +kernel)
  have h91 := h 91 (by decide +kernel)
  have h92 := h 92 (by decide +kernel)
  have h93 := h 93 (by decide +kernel)
  have h117 := h 117 (by decide +kernel)
  have h118 := h 118 (by decide +kernel)
  have h119 := h 119 (by decide +kernel)
  have h120 := h 120 (by decide +kernel)
  have h121 := h 121 (by decide +kernel)
  have h122 := h 122 (by decide +kernel)
  have h123 := h 123 (by decide +kernel)
  have h124 := h 124 (by decide +kernel)
  have h129 := h 129 (by decide +kernel)
  have h130 := h 130 (by decide +kernel)
  have h186 := h 186 (by decide +kernel)
  have h187 := h 187 (by decide +kernel)
  have h188 := h 188 (by decide +kernel)
  have h189 := h 189 (by decide +kernel)
  have h224 := h 224 (by decide +kernel)
  have h225 := h 225 (by decide +kernel)
  have h226 := h 226 (by decide +kernel)
  have h247 := h 247 (by decide +kernel)
  have h248 := h 248 (by decide +kernel)
  have h249 := h 249 (by decide +kernel)
  have h250 := h 250 (by decide +kernel)
  have h251 := h 251 (by decide +kernel)
  have h252 := h 252 (by decide +kernel)
  have h253 := h 253 (by decide +kernel)
  have h254 := h 254 (by decide +kernel)
  have h257 := h 257 (by decide +kernel)
  fin_cases k
  · show det2Numerator z 0 = det2Numerator w 0
    refine Prod.ext ?_ ?_
    · simp only [det2Numerator_zero_fst, h86, h87, h129, h225, h186, h224, h226, h247, h257]
    · simp only [det2Numerator_zero_snd, h86, h87, h130, h225, h187, h224, h248, h257]
  · show det2Numerator z 1 = det2Numerator w 1
    refine Prod.ext ?_ ?_
    · simp only [det2Numerator_one_fst, h84, h225, h88, h89, h121, h224, h226, h249, h257]
    · simp only [det2Numerator_one_snd, h85, h225, h88, h89, h122, h224, h250, h257]
  · show det2Numerator z 2 = det2Numerator w 2
    refine Prod.ext ?_ ?_
    · simp only [det2Numerator_two_fst, h90, h91, h119, h224, h188, h225, h226, h251, h257]
    · simp only [det2Numerator_two_snd, h90, h91, h120, h224, h189, h225, h252, h257]
  · show det2Numerator z 3 = det2Numerator w 3
    refine Prod.ext ?_ ?_
    · simp only [det2Numerator_three_fst, h92, h93, h117, h224, h123, h225, h226, h253, h257]
    · simp only [det2Numerator_three_snd, h92, h93, h118, h224, h124, h225, h254, h257]

/-- The stored `det2` trace pair only reads the trace support. -/
theorem det2Trace_eq_of_agree {z w : Fin 258 → ℚ}
    (h : ∀ j ∈ det2TraceSupport, z j = w j) :
    det2Trace z = det2Trace w := by
  have h154 := h 154 (by decide +kernel)
  have h226 := h 226 (by decide +kernel)
  have h1 : det2Numerator z 0 = det2Numerator w 0 := det2Numerator_eq_of_agree h 0
  have h2 : det2Numerator z 1 = det2Numerator w 1 := det2Numerator_eq_of_agree h 1
  have h3 : det2Numerator z 2 = det2Numerator w 2 := det2Numerator_eq_of_agree h 2
  have h4 : det2Numerator z 3 = det2Numerator w 3 := det2Numerator_eq_of_agree h 3
  simp only [det2Trace, det2ProductTwo, det2ProductOne, det2Factor, pairScale, pairMul, h154, h226, h1, h2, h3, h4]


/-! ## Composition of the three detector circuit blocks

The blocks occupy the disjoint coordinate sets `190`-`201`, `202`-`213` and
`235`-`246`, and each block row set is disjoint from the others.  The packed
trace pair and both new trace pairs read only coordinates outside the other two
blocks, so the three fills can be applied in sequence. -/

/-- The coordinates of the two remaining detector blocks. -/
def otherDetectorSupport : Finset (Fin 258) := det1Support ∪ det2Support

/-- The rows of the two remaining detector blocks. -/
def otherDetectorRows : Finset (Fin 230) := det1Rows ∪ det2Rows

theorem card_otherDetectorRows : otherDetectorRows.card = 28 := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The detector-1 block misses the detector-0 block. -/
theorem disjoint_det1Support_circuitSupport : Disjoint det1Support circuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The detector-2 block misses the detector-0 block. -/
theorem disjoint_det2Support_circuitSupport : Disjoint det2Support circuitSupport := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The two new blocks are disjoint from each other. -/
theorem disjoint_det1Support_det2Support : Disjoint det1Support det2Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The detector-1 trace pair does not read the detector-2 block. -/
theorem disjoint_det1TraceSupport_det2Support : Disjoint det1TraceSupport det2Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The detector-2 trace pair does not read the detector-1 block. -/
theorem disjoint_det2TraceSupport_det1Support : Disjoint det2TraceSupport det1Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The packed trace pair of detector 0 does not read the detector-1 block. -/
theorem disjoint_packedTraceSupport_det1Support :
    Disjoint packedTraceSupport det1Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- The packed trace pair of detector 0 does not read the detector-2 block. -/
theorem disjoint_packedTraceSupport_det2Support :
    Disjoint packedTraceSupport det2Support := by
  set_option maxRecDepth 100000 in
  decide +kernel

/-- Agreement off all three detector blocks is agreement on the support of a row
which reads none of them. -/
theorem agreement_three {z w : Fin 258 → ℚ}
    (h : ∀ j, j ∉ circuitSupport → j ∉ det1Support → j ∉ det2Support → z j = w j)
    {r : Raw 258} (h0 : Disjoint (rowSupport r) circuitSupport)
    (h1 : Disjoint (rowSupport r) det1Support)
    (h2 : Disjoint (rowSupport r) det2Support) :
    ∀ j ∈ rowSupport r, z j = w j :=
  fun j hj =>
    h j (fun hc => (Finset.disjoint_left.mp h0) hj hc)
      (fun hc => (Finset.disjoint_left.mp h1) hj hc)
      (fun hc => (Finset.disjoint_left.mp h2) hj hc)

/-- **The three detector blocks can all be filled.**  Let `x` carry the
nonzero scales and the three stored trace pairs, and let every row outside the
three block row sets vanish.  Then there is a full witness agreeing with `x`
off the thirty-six block coordinates. -/
theorem exists_oldRows_of_threeCircuitRest {c : ℚ} {x : Fin 258 → ℚ}
    (h143 : x 143 ≠ 0) (h144 : x 144 = (packedTrace x).1)
    (h145 : x 145 = (packedTrace x).2)
    (h156 : x 156 ≠ 0) (h157 : x 157 = (det1Trace x).1)
    (h158 : x 158 = (det1Trace x).2)
    (h154 : x 154 ≠ 0) (h226 : x 226 ≠ 0) (h227 : x 227 = (det2Trace x).1)
    (h228 : x 228 = (det2Trace x).2)
    (hrest : ∀ i : Fin 230, i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
      tableEval c x (sourceRowAt i) = 0) :
    ∃ y : Fin 258 → ℚ, OldRows c y ∧
      ∀ j, j ∉ circuitSupport → j ∉ det1Support → j ∉ det2Support → y j = x j := by
  have ha1 : ∀ j, j ∉ det1Support → det1Assign x j = x j := fun j hj =>
    det1Fill_eq_self x _ hj
  have ha21 : ∀ j, j ∉ det2Support → det2Assign (det1Assign x) j =
      det1Assign x j := fun j hj => det2Fill_eq_self (det1Assign x) _ hj
  have htr2 : det2Trace (det1Assign x) = det2Trace x :=
    det2Trace_eq_of_agree fun j hj =>
      ha1 j fun hc => (Finset.disjoint_left.mp disjoint_det2TraceSupport_det1Support) hj hc
  have h227' : det1Assign x 227 = (det2Trace (det1Assign x)).1 := by
    rw [ha1 227 (by decide +kernel), htr2]
    exact h227
  have h228' : det1Assign x 228 = (det2Trace (det1Assign x)).2 := by
    rw [ha1 228 (by decide +kernel), htr2]
    exact h228
  have h226' : det1Assign x 226 ≠ 0 := by
    rw [ha1 226 (by decide +kernel)]
    exact h226
  have h154' : det1Assign x 154 ≠ 0 := by
    rw [ha1 154 (by decide +kernel)]
    exact h154
  have h1 : ∀ i : Fin 230, i ∉ det2Rows → i ∉ circuitRows →
      tableEval c (det1Assign x) (sourceRowAt i) = 0 := by
    intro i h2 h0
    by_cases h1' : i ∈ det1Rows
    · exact tableEval_det1Assign_of_mem h156 h157 h158 i h1'
    · rw [tableEval_det1Assign_of_not_mem x h1']
      exact hrest i h0 h1' h2
  have h2 : ∀ i : Fin 230, i ∉ circuitRows →
      tableEval c (det2Assign (det1Assign x)) (sourceRowAt i) = 0 := by
    intro i h0
    by_cases h2' : i ∈ det2Rows
    · exact tableEval_det2Assign_of_mem h154' h226' h227' h228' i h2'
    · rw [tableEval_det2Assign_of_not_mem (det1Assign x) h2']
      exact h1 i h2' h0
  have htr : packedTrace (det2Assign (det1Assign x)) = packedTrace x := by
    rw [packedTrace_eq_of_agree (fun j hj =>
          ha21 j fun hc => (Finset.disjoint_left.mp disjoint_packedTraceSupport_det2Support) hj hc),
      packedTrace_eq_of_agree (fun j hj =>
          ha1 j fun hc => (Finset.disjoint_left.mp disjoint_packedTraceSupport_det1Support) hj hc)]
  have h143' : det2Assign (det1Assign x) 143 ≠ 0 := by
    rw [ha21 143 (by decide +kernel), ha1 143 (by decide +kernel)]
    exact h143
  have h144' : det2Assign (det1Assign x) 144 = (packedTrace (det2Assign (det1Assign x))).1 := by
    rw [ha21 144 (by decide +kernel), ha1 144 (by decide +kernel), htr]
    exact h144
  have h145' : det2Assign (det1Assign x) 145 = (packedTrace (det2Assign (det1Assign x))).2 := by
    rw [ha21 145 (by decide +kernel), ha1 145 (by decide +kernel), htr]
    exact h145
  obtain ⟨y, hOld, hag⟩ := exists_oldRows_of_circuitRest h143' h144' h145' h2
  refine ⟨y, hOld, ?_⟩
  intro j h0 h1' h2'
  refine (hag j h0).trans ?_
  rw [ha21 j h2', ha1 j h1']

/-- The extraction direction: a full witness agreeing off the three blocks
satisfies every row outside the three block row sets at `x`. -/
theorem threeCircuitRest_of_exists {c : ℚ} {x : Fin 258 → ℚ}
    (h : ∃ y : Fin 258 → ℚ, OldRows c y ∧
      ∀ j, j ∉ circuitSupport → j ∉ det1Support → j ∉ det2Support → y j = x j) :
    ∀ i : Fin 230, i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
      tableEval c x (sourceRowAt i) = 0 := by
  obtain ⟨y, hOld, hag⟩ := h
  intro i h0 h1 h2
  have hy := agreement_three hag (rowSupport_sourceRow_circuitRows_disjoint i h0)
    (rowSupport_sourceRow_det1Rows_disjoint i h1)
    (rowSupport_sourceRow_det2Rows_disjoint i h2)
  rw [← tableEval_eq_of_agree c (sourceRowAt i) hy]
  exact (oldRows_iff_indexed c y).mp hOld i

/-- **Row-level equivalence for the three detector blocks.**  On an assignment
carrying the nonzero scales and the three stored trace pairs, existence of a
full witness agreeing off the thirty-six block coordinates is *equivalent* to
the vanishing of every row outside the three block row sets.  No further
hypothesis is used, and in particular none of the block rows is assumed. -/
theorem exists_oldRows_iff_threeCircuitRest {c : ℚ} {x : Fin 258 → ℚ}
    (h143 : x 143 ≠ 0) (h144 : x 144 = (packedTrace x).1)
    (h145 : x 145 = (packedTrace x).2)
    (h156 : x 156 ≠ 0) (h157 : x 157 = (det1Trace x).1)
    (h158 : x 158 = (det1Trace x).2)
    (h154 : x 154 ≠ 0) (h226 : x 226 ≠ 0) (h227 : x 227 = (det2Trace x).1)
    (h228 : x 228 = (det2Trace x).2) :
    (∃ y : Fin 258 → ℚ, OldRows c y ∧
        ∀ j, j ∉ circuitSupport → j ∉ det1Support → j ∉ det2Support → y j = x j) ↔
      ∀ i : Fin 230, i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
        tableEval c x (sourceRowAt i) = 0 :=
  ⟨threeCircuitRest_of_exists,
    exists_oldRows_of_threeCircuitRest h143 h144 h145 h156 h157 h158 h154 h226 h227 h228⟩

end
end Quartic.Detector

namespace Quartic
open Detector

/-- Simultaneous witness requirement before the two preparation blocks, the
seventeen scalar and detector-0 circuit rows and the twenty-eight circuit rows
of detectors 1 and 2, at the cost of specifying the three stored trace pairs
and the two extra scales directly. -/
def SourceRowsCompleteBeforeOtherDetectorCircuits : Prop :=
  ∀ q : ℚ, RationalIsInteger q → ∃ x : Fin 258 → ℚ, x 0 = q ∧
    (∀ i : Fin 230, i ∉ circuitRows → i ∉ det1Rows → i ∉ det2Rows →
      tableEval (parameter : ℚ) x (sourceRowAt i) = 0) ∧
    (∀ i : Fin 3, SourcePoleAdmissible (physicalPole x i)) ∧
    SourcePoleAdmissible (x 170) ∧
    x 143 ≠ 0 ∧ x 144 = (packedTrace x).1 ∧ x 145 = (packedTrace x).2 ∧
    x 156 ≠ 0 ∧ x 157 = (det1Trace x).1 ∧ x 158 = (det1Trace x).2 ∧
    x 154 ≠ 0 ∧ x 226 ≠ 0 ∧ x 227 = (det2Trace x).1 ∧ x 228 = (det2Trace x).2

/-- The two new detector fills can be performed before the packed detector-0
fill: they move disjoint coordinates, keep the three poles, the time
coordinate `x 170` and the packed trace pair, and supply the twenty-eight rows
that the detector-0 reduction would otherwise require. -/
theorem sourceRowsCompleteBeforePreparationAndCircuit_of_otherDetectorCircuits
    (hrest : SourceRowsCompleteBeforeOtherDetectorCircuits) :
    SourceRowsCompleteBeforePreparationAndCircuit := by
  intro q hq
  obtain ⟨x, hx, hrows, hp3, hb, h143, h144, h145, h156, h157, h158, h154, h226,
    h227, h228⟩ := hrest q hq
  have ha1 : ∀ j, j ∉ det1Support → det1Assign x j = x j := fun j hj =>
    det1Fill_eq_self x _ hj
  have ha21 : ∀ j, j ∉ det2Support → det2Assign (det1Assign x) j =
      det1Assign x j := fun j hj => det2Fill_eq_self (det1Assign x) _ hj
  have htr2 : det2Trace (det1Assign x) = det2Trace x :=
    det2Trace_eq_of_agree fun j hj =>
      ha1 j fun hc => (Finset.disjoint_left.mp disjoint_det2TraceSupport_det1Support) hj hc
  have h227' : det1Assign x 227 = (det2Trace (det1Assign x)).1 := by
    rw [ha1 227 (by decide +kernel), htr2]
    exact h227
  have h228' : det1Assign x 228 = (det2Trace (det1Assign x)).2 := by
    rw [ha1 228 (by decide +kernel), htr2]
    exact h228
  have h226' : det1Assign x 226 ≠ 0 := by
    rw [ha1 226 (by decide +kernel)]
    exact h226
  have h154' : det1Assign x 154 ≠ 0 := by
    rw [ha1 154 (by decide +kernel)]
    exact h154
  have htr : packedTrace (det2Assign (det1Assign x)) = packedTrace x := by
    rw [packedTrace_eq_of_agree (fun j hj =>
          ha21 j fun hc => (Finset.disjoint_left.mp disjoint_packedTraceSupport_det2Support) hj hc),
      packedTrace_eq_of_agree (fun j hj =>
          ha1 j fun hc => (Finset.disjoint_left.mp disjoint_packedTraceSupport_det1Support) hj hc)]
  refine ⟨det2Assign (det1Assign x), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ha21 0 (by decide +kernel), ha1 0 (by decide +kernel)]
    exact hx
  · intro i hd hs hc
    by_cases h2 : i ∈ det2Rows
    · exact tableEval_det2Assign_of_mem h154' h226' h227' h228' i h2
    · rw [tableEval_det2Assign_of_not_mem (det1Assign x) h2]
      by_cases h1 : i ∈ det1Rows
      · exact tableEval_det1Assign_of_mem h156 h157 h158 i h1
      · rw [tableEval_det1Assign_of_not_mem x h1]
        exact hrows i hc h1 h2
  · intro i
    fin_cases i
    · change SourcePoleAdmissible (physicalPole (det2Assign (det1Assign x)) 0)
      rw [physicalPole_zero_congr (by rw [ha21 143 (by decide +kernel), ha1 143 (by decide +kernel)])
        (by rw [ha21 147 (by decide +kernel), ha1 147 (by decide +kernel)])]
      exact hp3 0
    · change SourcePoleAdmissible (physicalPole (det2Assign (det1Assign x)) 1)
      rw [physicalPole_one_congr (by rw [ha21 156 (by decide +kernel), ha1 156 (by decide +kernel)])
        (by rw [ha21 160 (by decide +kernel), ha1 160 (by decide +kernel)])]
      exact hp3 1
    · change SourcePoleAdmissible (physicalPole (det2Assign (det1Assign x)) 2)
      rw [physicalPole_two_congr (by rw [ha21 155 (by decide +kernel), ha1 155 (by decide +kernel)])
        (by rw [ha21 156 (by decide +kernel), ha1 156 (by decide +kernel)])
        (by rw [ha21 230 (by decide +kernel), ha1 230 (by decide +kernel)])]
      exact hp3 2
  · rwa [ha21 170 (by decide +kernel), ha1 170 (by decide +kernel)]
  · rwa [ha21 143 (by decide +kernel), ha1 143 (by decide +kernel)]
  · rw [ha21 144 (by decide +kernel), ha1 144 (by decide +kernel), htr]
    exact h144
  · rw [ha21 145 (by decide +kernel), ha1 145 (by decide +kernel), htr]
    exact h145

/-- The defining equivalence from the witness requirement with the two new
detector blocks, and the manuscript's (unsharpened) geometric estimate. -/
theorem P_defines_integers_of_otherDetectorCircuitRest_and_unitFiber
    (hrest : SourceRowsCompleteBeforeOtherDetectorCircuits)
    (hpoles : sourceSquarefreePoleRealizationResidual)
    (hunit : sourceModularUnitFiberInput ((210 : ℝ) ^ 300))
    (q : ℚ) : RationalIsInteger q ↔
      ∃ y : Fin 257 → ℚ, y input = q ∧ P.eval₂ (Int.castRingHom ℚ) y = 0 :=
  P_defines_integers_of_preparationCircuitRest_and_unitFiber
    (sourceRowsCompleteBeforePreparationAndCircuit_of_otherDetectorCircuits hrest) hpoles hunit q

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
