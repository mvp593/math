/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeRadix

/-!
# Preorder list of sum-node tiles

For a pencil formula, listing its sum occurrences in preorder as
`(id, b)` pairs (chapter 03 §2: each sum occurrence owns a private pair
of clocks of radix `b`, and chapter 04 §3: the associated local tile
works with at most `b * b * h` phase coordinates, `h = ph b`).  The
identifiers are exactly `Formula.sumIds` in preorder (`map Prod.fst`),
every radix of a valid formula is positive and bounded by the grade,
and the product of `b * ph b * b` over the list is the large-radix
product `largeRadixProd ph f`.
-/

namespace AdaptiveTape.NativeSite

open AdaptiveTape.NativePairLoop.Path
open AdaptiveTape.NativeLarge

/-- Sum occurrences of `f` in preorder, as `(id, b)` tile pairs. -/
def tiles : Formula → List (ℕ × ℕ)
  | .leaf _ => []
  | .prod u v => tiles u ++ tiles v
  | .sum id b u v => (id, b) :: (tiles u ++ tiles v)

/-- The identifiers of the tiles, in preorder, are exactly the sum ids. -/
theorem tiles_fst (f : Formula) : (tiles f).map Prod.fst = f.sumIds := by
  induction f with
  | leaf _ => rfl
  | prod u v hu hv => simp [tiles, Formula.sumIds, hu, hv]
  | sum id b u v hu hv => simp [tiles, Formula.sumIds, hu, hv]

/-- Every tile radix of a valid formula is positive and at most the grade. -/
theorem tiles_snd_pos_le_grade {f : Formula} (hf : f.valid) {p : ℕ × ℕ}
    (hp : p ∈ tiles f) : 0 < p.2 ∧ p.2 ≤ f.grade := by
  induction f with
  | leaf _ => simp [tiles] at hp
  | prod u v hu hv =>
    obtain ⟨hu', hv'⟩ := hf
    simp only [tiles, List.mem_append] at hp
    simp only [Formula.grade]
    rcases hp with hp | hp
    · obtain ⟨hpos, hle⟩ := hu hu' hp
      exact ⟨hpos, le_trans hle (by omega)⟩
    · obtain ⟨hpos, hle⟩ := hv hv' hp
      exact ⟨hpos, le_trans hle (by omega)⟩
  | sum id b u v hu hv =>
    obtain ⟨hu', hv', hb⟩ := hf
    have hgrade : (Formula.sum id b u v).grade = max u.grade v.grade := rfl
    simp only [tiles, List.mem_cons, List.mem_append] at hp
    rw [hgrade]
    rcases hp with rfl | hp | hp
    · obtain ⟨hpos, hle⟩ := sum_radix_pos_le_grade (id := id) hu' hv' hb
      exact ⟨hpos, hle⟩
    · obtain ⟨hpos, hle⟩ := hu hu' hp
      exact ⟨hpos, le_trans hle (le_max_left _ _)⟩
    · obtain ⟨hpos, hle⟩ := hv hv' hp
      exact ⟨hpos, le_trans hle (le_max_right _ _)⟩

/-- Every tile radix of a valid formula is positive. -/
theorem tiles_snd_pos {f : Formula} (hf : f.valid) {p : ℕ × ℕ}
    (hp : p ∈ tiles f) : 0 < p.2 :=
  (tiles_snd_pos_le_grade hf hp).1

/-- Every tile radix of a valid formula is at most the grade. -/
theorem tiles_snd_le_grade {f : Formula} (hf : f.valid) {p : ℕ × ℕ}
    (hp : p ∈ tiles f) : p.2 ≤ f.grade :=
  (tiles_snd_pos_le_grade hf hp).2

/-- The product of `b * ph b * b` over the tiles of `f` is the
large-radix product of `f`. -/
theorem tiles_prod_eq_largeRadixProd (ph : ℕ → ℕ) (f : Formula) :
    ((tiles f).map fun p => p.2 * ph p.2 * p.2).prod
      = largeRadixProd ph f := by
  induction f with
  | leaf _ => simp [tiles, largeRadixProd]
  | prod u v hu hv =>
    simp only [tiles, List.map_append, List.prod_append, largeRadixProd, hu, hv]
  | sum id b u v hu hv =>
    simp only [tiles, List.map_cons, List.map_append, List.prod_cons,
      List.prod_append, largeRadixProd, hu, hv]
    ring

/-- Package: identifiers are the sum ids, every radix is positive and
bounded by the grade, and the tile product is the large-radix product. -/
theorem tiles_spec (ph : ℕ → ℕ) {f : Formula} (hf : f.valid) :
    (tiles f).map Prod.fst = f.sumIds ∧
    (∀ p ∈ tiles f, 0 < p.2 ∧ p.2 ≤ f.grade) ∧
    ((tiles f).map fun p => p.2 * ph p.2 * p.2).prod
      = largeRadixProd ph f :=
  ⟨tiles_fst f, fun _ hp => tiles_snd_pos_le_grade hf hp,
    tiles_prod_eq_largeRadixProd ph f⟩

#print axioms tiles_fst
#print axioms tiles_snd_pos_le_grade
#print axioms tiles_snd_pos
#print axioms tiles_snd_le_grade
#print axioms tiles_prod_eq_largeRadixProd
#print axioms tiles_spec

end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
