/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean.Elab.Tactic.Omega

namespace AdaptiveTape

/-- Split a padded fragment into batch, label and row. All three indices are
    in range, and recombining them gives the original fragment. -/
theorem splitFragment (batches labels rows fragment : Nat)
    (labelsPositive : 0 < labels) (rowsPositive : 0 < rows)
    (inRange : fragment < batches * (labels * rows)) :
    let batch := fragment / (labels * rows)
    let withinBatch := fragment % (labels * rows)
    let label := withinBatch / rows
    let row := withinBatch % rows
    batch < batches ∧ label < labels ∧ row < rows ∧
      batch * (labels * rows) + label * rows + row = fragment := by
  dsimp only
  have batchPositive : 0 < labels * rows := Nat.mul_pos labelsPositive rowsPositive
  have withinRange := Nat.mod_lt fragment batchPositive
  refine ⟨(Nat.div_lt_iff_lt_mul batchPositive).mpr inRange,
    (Nat.div_lt_iff_lt_mul rowsPositive).mpr withinRange,
    Nat.mod_lt _ rowsPositive, ?_⟩
  have splitRow : fragment % (labels * rows) / rows * rows +
      fragment % (labels * rows) % rows = fragment % (labels * rows) := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod _ _
  rw [Nat.add_assoc, splitRow, Nat.mul_comm]
  exact Nat.div_add_mod _ _

/-- Decoding a recombined batch, label and row recovers those indices. -/
theorem joinFragment (labels rows batch label row : Nat)
    (rowsPositive : 0 < rows) (labelBound : label < labels) (rowBound : row < rows) :
    let fragment := batch * (labels * rows) + label * rows + row
    fragment / (labels * rows) = batch ∧
      (fragment % (labels * rows)) / rows = label ∧
      (fragment % (labels * rows)) % rows = row := by
  dsimp only
  have withinRange : label * rows + row < labels * rows := by
    have step : label + 1 ≤ labels := labelBound
    have upper := Nat.mul_le_mul_right rows step
    rw [Nat.add_mul, Nat.one_mul] at upper
    omega
  have labelsPositive : 0 < labels := by omega
  have batchPositive := Nat.mul_pos labelsPositive rowsPositive
  rw [Nat.add_assoc, Nat.mul_comm batch (labels * rows), Nat.mul_add_div batchPositive,
    Nat.mul_add_mod, Nat.div_eq_of_lt withinRange, Nat.add_zero,
    Nat.mod_eq_of_lt withinRange, Nat.mul_comm label rows, Nat.mul_add_div rowsPositive,
    Nat.mul_add_mod, Nat.div_eq_of_lt rowBound, Nat.add_zero, Nat.mod_eq_of_lt rowBound]
  exact ⟨rfl, rfl, rfl⟩

/-- A complete batch plus the optional padded last batch has less than twice
    the original size. The test in the routine uses its exact remainder. -/
theorem fragmentPadding (width batchWidth : Nat) (nonempty : 0 < batchWidth)
    (usable : batchWidth ≤ width) :
    let count := width / batchWidth + if width % batchWidth = 0 then 0 else 1
    width ≤ count * batchWidth ∧ count * batchWidth < 2 * width := by
  dsimp only
  have splitWidth := Nat.div_add_mod width batchWidth
  have remBound := Nat.mod_lt width nonempty
  by_cases aligned : width % batchWidth = 0
  · simp only [aligned, ite_true, Nat.add_zero] at splitWidth ⊢
    rw [Nat.mul_comm (width / batchWidth), splitWidth]
    omega
  · simp only [aligned, ite_false, Nat.add_mul, Nat.one_mul]
    rw [Nat.mul_comm (width / batchWidth)]
    omega

/-- Flat address in the original prefix-major stream. The fragment
coordinate is decoded from the batch, label and row of a padded bank. -/
def fragmentAddress (width labels rows suffix prefixIndex batch label row offset : Nat) : Nat :=
  (prefixIndex * width + (batch * (labels * rows) + label * rows + row)) * suffix + offset

/-- When the fragment is present, the gathered value for this coordinate
comes from within the original stream. Padded rows are handled separately. -/
theorem fragmentAddress_lt (prefixes width labels rows suffix prefixIndex batch label row offset : Nat)
    (pre : prefixIndex < prefixes) (tail : offset < suffix)
    (present : batch * (labels * rows) + label * rows + row < width) :
    fragmentAddress width labels rows suffix prefixIndex batch label row offset <
      prefixes * width * suffix := by
  have block : prefixIndex * width + (batch * (labels * rows) + label * rows + row) <
      prefixes * width := by
    have advance := Nat.mul_le_mul_right width (show prefixIndex + 1 ≤ prefixes from pre)
    rw [Nat.add_mul, Nat.one_mul] at advance
    omega
  have advance := Nat.mul_le_mul_right suffix
    (show prefixIndex * width + (batch * (labels * rows) + label * rows + row) + 1 ≤
      prefixes * width from block)
  rw [Nat.add_mul, Nat.one_mul] at advance
  unfold fragmentAddress
  omega

/-- Source address decoded as prefix, batch, label, row and suffix. -/
theorem decodeFragmentAddress (prefixes width batches labels rows suffix index : Nat)
    (positiveWidth : 0 < width) (positiveLabels : 0 < labels)
    (positiveRows : 0 < rows) (positiveSuffix : 0 < suffix)
    (cover : width ≤ batches * (labels * rows))
    (bound : index < prefixes * width * suffix) :
    let pre := index / suffix / width
    let frag := index / suffix % width
    let batch := frag / (labels * rows)
    let label := frag % (labels * rows) / rows
    let row := frag % (labels * rows) % rows
    pre < prefixes ∧ batch < batches ∧ label < labels ∧ row < rows ∧ index % suffix < suffix ∧
      fragmentAddress width labels rows suffix pre batch label row (index % suffix) = index := by
  dsimp only
  have block := (Nat.div_lt_iff_lt_mul positiveSuffix).mpr bound
  have pre := (Nat.div_lt_iff_lt_mul positiveWidth).mpr block
  have frag := Nat.mod_lt (index / suffix) positiveWidth
  obtain ⟨batch, label, row, joined⟩ := splitFragment batches labels rows
    (index / suffix % width) positiveLabels positiveRows (Nat.lt_of_lt_of_le frag cover)
  refine ⟨pre, batch, label, row, Nat.mod_lt _ positiveSuffix, ?_⟩
  unfold fragmentAddress
  rw [joined, Nat.mul_comm (index / suffix / width) width, Nat.div_add_mod,
    Nat.mul_comm (index / suffix) suffix, Nat.div_add_mod]

/-- Logical read from a gathered label bundle. Out-of-range fragment
coordinates in the last batch read as the supplied zero record. -/
def fragmentGather {A : Type} (read : Nat → A) (zero : A)
    (width labels rows suffix prefixIndex batch label row offset : Nat) : A :=
  if batch * (labels * rows) + label * rows + row < width then
    read (fragmentAddress width labels rows suffix prefixIndex batch label row offset)
  else zero

/-- Inverse merge selects the corresponding gathered value for each
original address. It never reads from the artificial padding. -/
theorem fragmentGather_restore {A : Type} (read : Nat → A) (zero : A)
    (prefixes width batches labels rows suffix index : Nat)
    (positiveWidth : 0 < width) (positiveLabels : 0 < labels)
    (positiveRows : 0 < rows) (positiveSuffix : 0 < suffix)
    (cover : width ≤ batches * (labels * rows))
    (bound : index < prefixes * width * suffix) :
    let pre := index / suffix / width
    let frag := index / suffix % width
    let batch := frag / (labels * rows)
    let label := frag % (labels * rows) / rows
    let row := frag % (labels * rows) % rows
    fragmentGather read zero width labels rows suffix pre batch label row (index % suffix) =
      read index := by
  dsimp only
  have frag := Nat.mod_lt (index / suffix) positiveWidth
  obtain ⟨_, _, _, joined⟩ := splitFragment batches labels rows
    (index / suffix % width) positiveLabels positiveRows (Nat.lt_of_lt_of_le frag cover)
  obtain ⟨_, _, _, _, _, address⟩ := decodeFragmentAddress prefixes width batches labels rows suffix
    index positiveWidth positiveLabels positiveRows positiveSuffix cover bound
  unfold fragmentGather
  simp only [joined, frag, ite_true, address]

/-- Padding incurs fewer than two input banks worth of entries and each
label bundle has at most a label's share of the original volume. -/
theorem fragmentBankVolumes (prefixes width labels rows suffix : Nat)
    (positive : 0 < labels * rows) (usable : labels * rows ≤ width)
    (nonempty : 0 < prefixes * suffix) :
    let batches := width / (labels * rows) + if width % (labels * rows) = 0 then 0 else 1
    let input := prefixes * width * suffix
    let bundle := prefixes * rows * suffix
    input ≤ batches * labels * bundle ∧ batches * labels * bundle < 2 * input ∧
      labels * bundle ≤ input := by
  let count := width / (labels * rows) + if width % (labels * rows) = 0 then 0 else 1
  obtain ⟨cover, padding⟩ := fragmentPadding width (labels * rows) positive usable
  have lower := Nat.mul_le_mul_right (prefixes * suffix) cover
  have upper := Nat.mul_lt_mul_of_pos_right padding nonempty
  have split := Nat.mul_le_mul_right (prefixes * suffix) usable
  change prefixes * width * suffix ≤ count * labels * (prefixes * rows * suffix) ∧
    count * labels * (prefixes * rows * suffix) < 2 * (prefixes * width * suffix) ∧
    labels * (prefixes * rows * suffix) ≤ prefixes * width * suffix
  exact ⟨by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using lower,
    by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using upper,
    by simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using split⟩

/-- The list records just the volumes of the currently resident material
    frames and of the active operand. Descriptor-only frames are omitted. -/
inductive ResidentVolumes : Nat → List Nat → Prop
  | active (volume : Nat) : ResidentVolumes volume [volume]
  | descriptor {parent child : Nat} {volumes : List Nat}
      (childBound : child ≤ parent) (descent : ResidentVolumes child volumes) :
      ResidentVolumes parent volumes
  | material {parent child : Nat} {volumes : List Nat}
      (childBound : 2 * child ≤ parent) (descent : ResidentVolumes child volumes) :
      ResidentVolumes parent (parent :: volumes)

/-- Under the two per-call invariants, deeply retained material still costs
    at most two top-level volumes before the common per-volume bank charge. -/
theorem ResidentVolumes.sum_le {volume : Nat} {volumes : List Nat}
    (descent : ResidentVolumes volume volumes) : volumes.foldr Nat.add 0 ≤ 2 * volume := by
  induction descent with
  | active volume =>
    change volume + 0 ≤ 2 * volume
    omega
  | descriptor childBound _ ih => omega
  | @material parent _ volumes childBound _ ih =>
    change parent + volumes.foldr Nat.add 0 ≤ 2 * parent
    omega

end AdaptiveTape

#print axioms AdaptiveTape.splitFragment
#print axioms AdaptiveTape.joinFragment
#print axioms AdaptiveTape.fragmentPadding
#print axioms AdaptiveTape.ResidentVolumes.sum_le

#print axioms AdaptiveTape.decodeFragmentAddress
#print axioms AdaptiveTape.fragmentBankVolumes

#print axioms AdaptiveTape.fragmentGather_restore
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
