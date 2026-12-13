/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveFragment

/-! # Native gather volume: linear bound on the materialized label output

The unfinished lane `.scratch/finish-wave/native-rate/NativeForwardRateGate.lean`
prices one stage's bundle (and still carries `sorry`s in the composed
clocks). This file is independent of it (that lane is not restarted or
edited) and proves the volume statement on the **actual materialized
output** of `AdaptiveNativeLiveFragment.forwardLabels` — the `send`
target of `forward_command_bounded`, stage (4)
`gatherGeneratedFragmentIntervals_bounded` — plus the accumulated
gather bank, which is the intermediate peak (stages only prepend
bundles, so the final bank dominates every partial bank).

Route: the checked exact-cover equation `forwardLabels_eq` expresses
every label as `((ctl dims), flatten over the P stock chunks of
gathered prefixes)` with keep `u = ctl.2.1.length`. By the checked
`fragmentHeader_gather_length` each gathered prefix has length exactly
`u`, and every gathered entry is either a stock-chunk record (length
`p.w`, checked `parentBank_uniform`) or a pad entry equal to the zero
record (length `p.w` under `hz`). Hence each label's bundle has
exactly `P * u` records of coded size `2*p.w + 1`, and

- per label: `size l ≤ P*u*(2*p.w+2) + (2*P + 2*u + 4)`;
- total output (q labels): `size (forwardLabels …) ≤
  q * (P*u*(2*p.w+2) + 2*P + 2*u + 5) + 1`;
- arena-linear form: under the conformance cover `q*u ≤ 2*W`
  (`ControlsConform`), the payload term `q * P*u*(2*p.w+2)` is
  `≤ 2 * P*W*(2*p.w+2)`, i.e. at most twice the explicit arena bound
  `P*W*(2*p.w+2)+1 ≥ size (parentBank p)` (checked
  `flatRows_size_le` + `stock_count_factor`). What remains outside the
  arena term is only the per-label header charge `q*(2*P + 2*u + 5)`.

No `sorry`, no new axioms. `q, u` stay parked controls
(`ControlsConform` hypotheses); generating them is §9, out of scope.
-/

namespace AdaptiveTape.NativeGatherVolume

open AdaptiveTape
open AdaptiveTape.NativeLiveFragment
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

noncomputable section

/-! ## §1. Elementary coded sizes -/

/-- A boolean list of length `n` has coded size `2*n + 1`. -/
theorem size_boolList (r : List Bool) : size r = 2 * r.length + 1 := by
  induction r with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [size_cons, ih, Nat.mul_succ, List.length_cons] <;> omega

/-- A tally has coded size `2 * length + 1` (any tally, not only
`tally n`). -/
theorem tally_length_eq (t : Tally) : tally t.length = t := by
  induction t with
  | nil => rfl
  | cons b ts ih => cases b <;> simp [ih]

theorem size_tally_any (t : Tally) : size t = 2 * t.length + 1 := by
  rw [← tally_length_eq t, size_tally, tally_length]

/-- Generic list-size bound from a per-entry bound. -/
theorem size_list_le {A : Type*} [Codec A] (l : List A) (a : ℕ)
    (h : ∀ x ∈ l, size x ≤ a) : size l ≤ l.length * (a + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hxs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [size_cons, List.length_cons, Nat.succ_mul]
    have hx : size x ≤ a := h x (by simp)
    omega

/-- Every entry of a gathered prefix comes from the source list or
the pad list. -/
theorem gatherPrefix_mem {A : Type*} (skip count : Tally)
    (xs zeroes : List A) {x : A}
    (hx : x ∈ gatherFragmentPrefix ((skip, count), (xs, zeroes))) :
    x ∈ xs ∨ x ∈ zeroes := by
  unfold gatherFragmentPrefix at hx
  simp only [cutLists] at hx
  have hx' := List.mem_of_mem_take hx
  rw [List.mem_append] at hx'
  rcases hx' with hx' | hx'
  · exact Or.inl (List.mem_of_mem_drop hx')
  · exact Or.inr hx'

/-- Entries of a stock chunk are parent-bank records. -/
theorem stockChunk_mem_parentBank (p : Packet) (b : ℕ) {row : List Record}
    (hrow : row ∈ stockChunks p b) {x : Record} (hx : x ∈ row) :
    x ∈ parentBank p := by
  unfold stockChunks at hrow
  obtain ⟨pre, _, rfl⟩ := List.mem_map.mp hrow
  unfold stockChunk at hx
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- Flattened length under a constant per-piece length. -/
theorem length_flatten_map_const {A : Type*} (rows : List (List A)) (f : List A → List A)
    (u : ℕ) (hf : ∀ row ∈ rows, (f row).length = u) :
    (rows.map f).flatten.length = rows.length * u := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have ih' := ih (fun r hr => hf r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      hf row (by simp), ih', Nat.succ_mul]
    omega

/-- The zero record has coded size `2*p.w + 1` under the width
hypothesis `ctl.2.2.1.length = p.w`. -/
theorem size_zeroOfControls (p : Packet) (ctl : ForwardControls)
    (hz : ctl.2.2.1.length = p.w) :
    size (zeroOfControls ctl) = 2 * p.w + 1 := by
  unfold zeroOfControls
  rw [size_boolList, List.length_replicate, hz]

/-- Explicit arena bound: `size (parentBank p) ≤ P*W*(2*p.w+2)+1`. -/
theorem size_parentBank_le (p : Packet) (b : ℕ) (hb : b ≤ p.n) :
    size (parentBank p) ≤
      prefixCount p * liveWidthStock p b * (2 * p.w + 2) + 1 := by
  have h := AdaptiveTape.NativePacketFlatRead.flatRows_size_le p
  rw [stock_count_factor p b hb] at h
  exact h

/-! ## §2. One materialized label, slice-charged by its own entries -/

/-- The gathered prefix for chunk `row` in label `j` (the exact body
appearing in `forwardLabels_eq`). -/
def labelPart (p : Packet) (b : ℕ) (ctl : ForwardControls) (j : ℕ)
    (row : List Record) : List Record :=
  let h := fragmentHeader
    ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
      zeroOfControls ctl)
  gatherFragmentPrefix (h.1, (row, h.2))

/-- **Per-label volume.** Every label of the actual forward output
`forwardLabels p b ctl` has coded size
`≤ P*u*(2*p.w+2) + (2*P + 2*u + 4)`, where `P = prefixCount p`,
`u = ctl.2.1.length`: the bundle payload is exactly the `P*u` visited
records (each a width-`p.w` record or the zero pad), plus the two
header tallies. The whole arena is never charged per label. -/
theorem forwardLabel_size_le (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl)
    (hz : ctl.2.2.1.length = p.w)
    (l : FlatFragmentLabel Record) (hl : l ∈ forwardLabels p b ctl) :
    size l ≤ prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
      (2 * prefixCount p + 2 * ctl.2.1.length + 5) := by
  rw [forwardLabels_eq p b hb ctl hconf] at hl
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
  show size ((ctl.2.2.2.1, ctl.2.1),
      ((stockChunks p b).map (labelPart p b ctl j)).flatten) ≤ _
  obtain ⟨hP, hw, hwT, hPT, hfit, hcover⟩ := hconf
  have hzero : size (zeroOfControls ctl) = 2 * p.w + 1 :=
    size_zeroOfControls p ctl hz
  have hpart_len : ∀ row ∈ stockChunks p b,
      (labelPart p b ctl j row).length = ctl.2.1.length := by
    intro row hrow
    have h := fragmentHeader_gather_length (tally (liveWidthStock p b))
      (tally (j * ctl.2.1.length)) ctl.2.1 (zeroOfControls ctl) row (by
        rw [tally_length]
        exact stockChunks_uniform p b hb row hrow)
    exact h
  have hpart_entry : ∀ row ∈ stockChunks p b, ∀ x ∈ labelPart p b ctl j row,
      size x ≤ 2 * p.w + 1 := by
    intro row hrow x hx
    set h := fragmentHeader
      ((tally (liveWidthStock p b), tally (j * ctl.2.1.length), ctl.2.1),
        zeroOfControls ctl) with hh
    have hx' : x ∈ gatherFragmentPrefix (h.1, (row, h.2)) := hx
    rcases gatherPrefix_mem h.1.1 h.1.2 row h.2 hx' with hxrow | hxpad
    · have hlen : x.length = p.w :=
        parentBank_uniform p x (stockChunk_mem_parentBank p b hrow hxrow)
      rw [size_boolList, hlen]
    · have hxz : x = zeroOfControls ctl := by
        have h2 : h.2 = List.replicate
            (fragmentHeaderCounts
              (tally (liveWidthStock p b), tally (j * ctl.2.1.length),
                ctl.2.1)).2.length (zeroOfControls ctl) := rfl
        rw [h2] at hxpad
        exact (List.mem_replicate.mp hxpad).2
      rw [hxz, hzero]
  have hmem : ∀ x ∈ ((stockChunks p b).map (labelPart p b ctl j)).flatten,
      size x ≤ 2 * p.w + 1 := by
    intro x hx
    rw [List.mem_flatten] at hx
    obtain ⟨xs, hxs, hx⟩ := hx
    obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hxs
    exact hpart_entry row hrow x hx
  have hsize := size_list_le (((stockChunks p b).map (labelPart p b ctl j)).flatten)
    (2 * p.w + 1) hmem
  have hlen := length_flatten_map_const (stockChunks p b) (labelPart p b ctl j)
    ctl.2.1.length hpart_len
  rw [hlen, stockChunks_length] at hsize
  have hP' : size ctl.2.2.2.1 = 2 * prefixCount p + 1 := by
    rw [size_tally_any, hP]
  have hu' : size ctl.2.1 = 2 * ctl.2.1.length + 1 := size_tally_any _
  have h2 : (2 * p.w + 1) + 1 = 2 * p.w + 2 := by ring
  rw [h2] at hsize
  have hpair : size ((ctl.2.2.2.1, ctl.2.1),
      ((stockChunks p b).map (labelPart p b ctl j)).flatten) =
      size ctl.2.2.2.1 + size ctl.2.1 +
        size (((stockChunks p b).map (labelPart p b ctl j)).flatten) + 2 := by
    show size (ctl.2.2.2.1, ctl.2.1) +
        size (((stockChunks p b).map (labelPart p b ctl j)).flatten) + 1 = _
    rw [size_prod]; ring
  calc size ((ctl.2.2.2.1, ctl.2.1),
          ((stockChunks p b).map (labelPart p b ctl j)).flatten)
      = (2 * prefixCount p + 1) + (2 * ctl.2.1.length + 1) +
          size (((stockChunks p b).map (labelPart p b ctl j)).flatten) + 2 := by
        rw [hpair, hP', hu']
    _ ≤ prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
          (2 * prefixCount p + 2 * ctl.2.1.length + 5) := by
        have step1 : (2 * prefixCount p + 1) + (2 * ctl.2.1.length + 1) +
            size (((stockChunks p b).map (labelPart p b ctl j)).flatten) + 2 ≤
            (2 * prefixCount p + 1) + (2 * ctl.2.1.length + 1) +
            (prefixCount p * ctl.2.1.length * (2 * p.w + 2) + 1) + 2 := by
          have h := Nat.add_le_add_left hsize
            ((2 * prefixCount p + 1) + (2 * ctl.2.1.length + 1))
          have h' := Nat.add_le_add_right h 2
          exact h'
        have step2 : (2 * prefixCount p + 1) + (2 * ctl.2.1.length + 1) +
            (prefixCount p * ctl.2.1.length * (2 * p.w + 2) + 1) + 2 =
            prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
            (2 * prefixCount p + 2 * ctl.2.1.length + 5) := by ring
        exact step2 ▸ step1

/-! ## §3. Total materialized output and arena-linear form -/

/-- The forward output has exactly `q = ctl.1.length` labels. -/
theorem forwardLabels_length (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl) :
    (forwardLabels p b ctl).length = ctl.1.length := by
  rw [forwardLabels_eq p b hb ctl hconf]
  simp

/-- **Total volume of one materialized label output.**
`size (forwardLabels p b ctl) ≤ q * (P*u*(2*p.w+2) + 2*P + 2*u + 5) + 1`
with `q = ctl.1.length`, `u = ctl.2.1.length`, `P = prefixCount p`. -/
theorem forwardLabels_size_le (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl)
    (hz : ctl.2.2.1.length = p.w) :
    size (forwardLabels p b ctl) ≤
      ctl.1.length * (prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
        (2 * prefixCount p + 2 * ctl.2.1.length + 6)) + 1 := by
  have h := size_list_le (forwardLabels p b ctl)
    (prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
      (2 * prefixCount p + 2 * ctl.2.1.length + 5))
    (fun l hl => forwardLabel_size_le p b hb ctl hconf hz l hl)
  rw [forwardLabels_length p b hb ctl hconf] at h
  have h2 : (prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
        (2 * prefixCount p + 2 * ctl.2.1.length + 5)) + 1 =
      prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
        (2 * prefixCount p + 2 * ctl.2.1.length + 6) := by ring
  rw [h2] at h
  exact h

/-- **Arena-linear total.** Under the conformance cover `q*u ≤ 2*W`,
the payload of the whole materialized output is at most twice the
explicit arena bound, and the whole output is

`size (forwardLabels …) ≤ q*(2*P + 2*u + 5) + 2*(P*W*(2*p.w+2) + 1) + 1`,

so besides the per-label header tallies the output volume is linear
in the actual arena `size (parentBank p) ≤ P*W*(2*p.w+2)+1` — not in
the number of labels alone, and with no whole-bank-per-stage factor.
-/
theorem forwardLabels_size_arena_le (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl)
    (hz : ctl.2.2.1.length = p.w) :
    size (forwardLabels p b ctl) ≤
      ctl.1.length * (2 * prefixCount p + 2 * ctl.2.1.length + 6) +
        2 * (prefixCount p * liveWidthStock p b * (2 * p.w + 2) + 1) + 1 := by
  have htot := forwardLabels_size_le p b hb ctl hconf hz
  obtain ⟨_, _, _, _, _, hcover⟩ := hconf
  have hpay : ctl.1.length * (prefixCount p * ctl.2.1.length * (2 * p.w + 2)) ≤
      2 * (prefixCount p * liveWidthStock p b * (2 * p.w + 2) + 1) := by
    calc ctl.1.length * (prefixCount p * ctl.2.1.length * (2 * p.w + 2))
        = prefixCount p * (ctl.1.length * ctl.2.1.length) * (2 * p.w + 2) := by ring
      _ ≤ prefixCount p * (2 * liveWidthStock p b) * (2 * p.w + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcover)
      _ ≤ 2 * (prefixCount p * liveWidthStock p b * (2 * p.w + 2) + 1) := by
          have heq : prefixCount p * (2 * liveWidthStock p b) * (2 * p.w + 2) =
              2 * (prefixCount p * liveWidthStock p b * (2 * p.w + 2)) := by ring
          rw [heq]; omega
  have hsplit : ctl.1.length * (prefixCount p * ctl.2.1.length * (2 * p.w + 2) +
        (2 * prefixCount p + 2 * ctl.2.1.length + 6)) =
      ctl.1.length * (prefixCount p * ctl.2.1.length * (2 * p.w + 2)) +
        ctl.1.length * (2 * prefixCount p + 2 * ctl.2.1.length + 6) := by ring
  rw [hsplit] at htot
  omega

/-! ## §4. Intermediate peak: the accumulated gather bank -/

/-- **Bank peak bound.** The accumulated bank after all `q` gather
stages, `(runStages gatherFragmentIntervalStage offsets
(forwardState …)).2.2`, is the peak materialized intermediate of the
§8 gather (each stage prepends one bundle). Its coded size is at most
the size of the final label output (headers only add), hence at most
the arena-linear bound of §3. -/
theorem gatherBank_size_le (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl)
    (hz : ctl.2.2.1.length = p.w) :
    size ((runStages gatherFragmentIntervalStage
        (fragmentOffsets (forwardInput p b ctl).1 (forwardInput p b ctl).2.2.1.1)
        (forwardInput p b ctl).2).2.2) ≤
      ctl.1.length * (2 * prefixCount p + 2 * ctl.2.1.length + 6) +
        2 * (prefixCount p * liveWidthStock p b * (2 * p.w + 2) + 1) + 1 := by
  have hlabels := forwardLabels_size_arena_le p b hb ctl hconf hz
  have heq := orderedFlatFragmentBank_size (ctl.2.2.2.1, ctl.2.1)
    ((runStages gatherFragmentIntervalStage
        (fragmentOffsets (forwardInput p b ctl).1 (forwardInput p b ctl).2.2.1.1)
        (forwardInput p b ctl).2).2.2)
  have hdef : forwardLabels p b ctl =
      orderedFlatFragmentBank (ctl.2.2.2.1, ctl.2.1)
        ((runStages gatherFragmentIntervalStage
            (fragmentOffsets (forwardInput p b ctl).1 (forwardInput p b ctl).2.2.1.1)
            (forwardInput p b ctl).2).2.2) := rfl
  rw [hdef, heq] at hlabels
  omega

#print axioms forwardLabel_size_le
#print axioms forwardLabels_size_le
#print axioms forwardLabels_size_arena_le
#print axioms gatherBank_size_le

end

end AdaptiveTape.NativeGatherVolume
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
