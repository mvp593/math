/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockStreamSweep
import AdaptiveSignedClockStreamRead

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space

private theorem size_predecessor {A : Type*} [Codec A] (xs : List A) :
    size (predecessor xs) = size xs := by
  rw [predecessor_eq_rotate, List.rotate_eq_drop_append_take_mod]
  let n := (xs.length - 1) % xs.length
  have h := size_append_right (xs.take n) (xs.drop n)
  rw [List.take_append_drop] at h
  have h' := size_append_right (xs.drop n) (xs.take n)
  change size (xs.drop n ++ xs.take n) = size xs
  omega

private theorem size_map_preserved {A : Type*} [Codec A] (f : A → A)
    (hf : ∀ a, size (f a) = size a) (xs : List A) : size (xs.map f) = size xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [hf, ih]

private theorem size_flatten_le {A : Type*} [Codec A] (xs : List (List A)) :
    size xs.flatten ≤ size xs := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    have h := size_append_right a xs.flatten
    simp only [List.flatten_cons, size_cons]
    omega

private theorem size_zip_le {A B : Type*} [Codec A] [Codec B] (xs : List A) (ys : List B) :
    size (xs.zip ys) ≤ size xs + size ys := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    cases ys with
    | nil => simp
    | cons b ys =>
      have h := ih ys
      simp only [List.zip_cons_cons, size_cons, size_prod]
      omega

private theorem routed_volume (xs : Slabs Signed) :
    size (lands xs) ≤ size xs ∧ size (falls xs) ≤ size xs := by
  have h₁ : size (leftPass xs) = size xs := size_map_preserved _ size_predecessor xs
  have h₂ : size (rightPass xs) = size xs :=
    size_map_preserved _ (size_map_preserved _ size_predecessor) xs
  constructor
  · unfold lands
    exact (size_flatten_le _).trans ((size_flatten_le _).trans ((size_flatten_le _).trans h₁.le))
  · unfold falls
    exact (size_flatten_le _).trans ((size_flatten_le _).trans ((size_flatten_le _).trans h₂.le))

abbrev Aligned := {p : Wire // (lands p.2).length = (falls p.2).length ∧
  p.1.length = ((lands p.2).zip (falls p.2)).length}

def volume (p : Wire) : ℕ := size p + size (tick p)
def work (p : Wire) : ℕ :=
  ∑ j ∈ Finset.range (cells p).length, ((cells p)[j]?.map cellTime).getD 0

def peak (p : Wire) : ℕ := ((cells p).map cellPeak).foldr max 0

/-- Linear serialized I/O overhead, plus the sum of local arithmetic work
and only the largest individual arithmetic workspace. -/
theorem tick_volume_bounded : BoundedTask (fun p : Aligned => 9 * volume p.val + work p.val)
    (fun p => 12 * volume p.val + peak p.val)
    (fun p => send p.val) (fun p => send (tick p.val)) := by
  have charges (p : Aligned) :
      size (lands p.val.2, falls p.val.2) ≤ 2 * size p.val ∧
      size (p.val.1, (lands p.val.2).zip (falls p.val.2)) ≤ 2 * size p.val ∧
      size (cells p.val) ≤ 2 * size p.val := by
    obtain ⟨hl, hr⟩ := routed_volume p.val.2
    have hz := size_zip_le (lands p.val.2) (falls p.val.2)
    have hc := size_zip_le p.val.1 ((lands p.val.2).zip (falls p.val.2))
    simp only [cells, size_prod]
    omega
  exact tick_bounded.mono
    (fun p => by obtain ⟨h₁, h₂, h₃⟩ := charges p; unfold volume work; omega)
    (fun p => by obtain ⟨h₁, h₂, h₃⟩ := charges p; unfold volume peak; omega)

/-- The canonical wire is aligned by geometry, without an additional
per-instance pairing or routing premise. -/
def clockWire (g : Geometry) [NeZero g.side] (input : Bank g Signed)
    (header : Coord g → Header) : Aligned := by
  refine ⟨wire g input header, ?_⟩
  have h₁ : (lands (wire g input header).2).length = g.cells := by
    simp only [wire, lands, left_serialize, flat_serialize, List.length_ofFn]
  have h₂ : (falls (wire g input header).2).length = g.cells := by
    simp only [wire, falls, right_serialize, flat_serialize, List.length_ofFn]
  constructor
  · exact h₁.trans h₂.symm
  · simp only [List.length_zip, h₁, h₂, min_self]
    exact List.length_ofFn

/-- A single command uniformly over geometries, packed sources, and headers. -/
theorem packed_tick_bounded :
    let I := (g : {g : Geometry // g.side ≠ 0}) × Bank g.val Signed × (Coord g.val → Header)
    let enc (p : I) : Aligned :=
      letI : NeZero p.1.val.side := ⟨p.1.property⟩
      clockWire p.1.val p.2.1 p.2.2
    BoundedTask (fun p => 9 * volume (enc p).val + work (enc p).val)
      (fun p => 12 * volume (enc p).val + peak (enc p).val)
      (fun p => send (enc p).val) (fun p => send (tick (enc p).val)) :=
  tick_volume_bounded.on _

#print axioms tick_volume_bounded
#print axioms packed_tick_bounded

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
