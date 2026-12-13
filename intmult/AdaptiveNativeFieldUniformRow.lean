/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeLiveFieldStep
import OAI.Computability.IntegerMultiplication.Code.Fold
import OAI.Computability.NearSquareRoot.PrecisionCartesian

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Uniform field kernel over changing compact templates

`NativeLiveSignedJoin.alignedMap_bounded` fixes one template `(p, a)` and
extracts per-record constants `C, e` *after* fixing it, so the template
enters the constants, not the data.  This file removes that fixing:

* one kernel `uniformKernel tpl r := liveFieldCombine (tpl, r)`
  (`liveFieldCombine = (acc + a•src) - rect` over `F_{value p}`, from
  `liveFieldStep`/`fpSubRecord`) with the template as an ordinary input
  argument;
* **one** clock `a` and constants `C, e`, uniform over *all* templates and
  records, with the explicit per-row bound
  `a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e`
  (`recordWidth r := size r`, the encoded size of the aligned triple);
* the lift to a whole aligned bank `rs` by `Cartesian.broadcastLeft`
  (template broadcast as actual data, charged
  `(rs.length + 1) * size tpl + size rs`) followed by `Computes.mapping`
  under the *pair* kernel.  The bank clock is the broadcast charge plus
  `costSum (rowClock tpl) rs` — a sum of per-row bounds.  No `Poly` of the
  bank and no gather/segment clocks are used or re-derived here.

Exact guarantee: intermediates only.  For every template `(p, a)` with
`0 < value p` and every already-aligned encoded record triple, the kernel
computes exactly the `liveFieldCombine` output (see `uniformKernel_value`)
within the displayed per-row polynomial in `size tpl + recordWidth r`.
This does not claim any sharp rate for the full multiplication gate; it
only meters the field kernel uniformly so a caller may sum per-row costs.
-/

namespace AdaptiveTape.NativeFieldUniformRow

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open AdaptiveTape.NativeLiveFieldStep

noncomputable section

/-- Compact field template `(p, a)`: modulus word and pivot word. -/
abbrev FieldTemplate := Word × Word

/-- One aligned encoded record: accumulator, source and rectangle streams
at one common ordinal. -/
abbrev AlignedRecord := List Word × List Word × List Word

/-- Encoded width of one aligned record (its serialized `size`). -/
def recordWidth (r : AlignedRecord) : ℕ := size r

/-- The uniform field kernel: template and record are both actual data.
Exactly `liveFieldCombine (p, a, acc, src, rect)`. -/
def uniformKernel (tpl : FieldTemplate) (r : AlignedRecord) : List Word :=
  liveFieldCombine (tpl.1, tpl.2, r.1, r.2.1, r.2.2)

/-- The kernel on pairs, the domain the uniform clock is extracted on. -/
def uniformKernelPair (s : FieldTemplate × AlignedRecord) : List Word :=
  uniformKernel s.1 s.2

theorem uniformKernel_length (tpl : FieldTemplate) (r : AlignedRecord) :
    (uniformKernel tpl r).length = r.1.length ∧
      ∀ i (hi : i < (uniformKernel tpl r).length),
        ((uniformKernel tpl r)[i]'hi).length = tpl.1.length :=
  liveFieldCombine_length (tpl.1, tpl.2, r.1, r.2.1, r.2.2)

/-- Exact per-coordinate value: `((acc + a•src) % p + (p - rect % p)) % p`,
zero-padding missing `src`/`rect` coordinates (inherited verbatim from
`liveFieldCombine_value`). -/
theorem uniformKernel_value (tpl : FieldTemplate) (r : AlignedRecord)
    (hp : 0 < value tpl.1) (i : ℕ) (hi : i < (uniformKernel tpl r).length) :
    value ((uniformKernel tpl r)[i]'hi)
      = ((value (r.1[i]?.getD [])
          + (value tpl.2 * value (r.2.1[i]?.getD [])) % value tpl.1) % value tpl.1
          + (value tpl.1 - value (r.2.2[i]?.getD []) % value tpl.1)) % value tpl.1 :=
  liveFieldCombine_value (tpl.1, tpl.2, r.1, r.2.1, r.2.2) hp i hi

theorem uniformKernelPair_poly : Poly uniformKernelPair := by
  have harr : Poly (fun s : FieldTemplate × AlignedRecord =>
      (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2) : FieldTemplate × AlignedRecord →
        LiveFieldCombineInput) := by fun_prop
  have h : Poly (fun s : FieldTemplate × AlignedRecord =>
      liveFieldCombine (s.1.1, s.1.2, s.2.1, s.2.2.1, s.2.2.2)) :=
    harr.compose liveFieldCombine_poly
  exact h

/-- **One uniform clock.**  There exist a single clock `a` and constants
`C, e` — fixed once, before any template or record is chosen — such that
`a` computes the pair kernel and every per-row cost satisfies
`a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e`. -/
theorem uniformKernel_clock :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      ∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e := by
  obtain ⟨a, ⟨e, C, ha⟩, hcomp⟩ := uniformKernelPair_poly
  refine ⟨a, C * 2 ^ e, e, hcomp, fun tpl r => ?_⟩
  have hle : size (tpl, r) + 1 ≤ 2 * (size tpl + recordWidth r + 1) := by
    simp only [size_prod, recordWidth]
    omega
  calc a (tpl, r) ≤ C * (size (tpl, r) + 1) ^ e := ha (tpl, r)
    _ ≤ C * (2 * (size tpl + recordWidth r + 1)) ^ e :=
        Nat.mul_le_mul_left C (Nat.pow_le_pow_left hle e)
    _ = (C * 2 ^ e) * (size tpl + recordWidth r + 1) ^ e := by
        rw [mul_pow]; ring

/-- The per-row clock as a function of the record at a fixed template. -/
def rowClock (a : FieldTemplate × AlignedRecord → ℕ) (tpl : FieldTemplate)
    (r : AlignedRecord) : ℕ :=
  a (tpl, r)

/-- **One uniform bounded command, template as data.**  The single-row
kernel is a `BoundedTask` on the pair input `(tpl, r)` whose time is the
explicit per-row polynomial `C * (size tpl + recordWidth r + 1)^e` — the
template is priced through `size tpl`, never absorbed into constants
chosen after fixing it. -/
theorem uniformKernel_bounded :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (fun s : FieldTemplate × AlignedRecord =>
          C * (size s.1 + recordWidth s.2 + 1) ^ e)
        (fun s : FieldTemplate × AlignedRecord =>
          size s + C * (size s.1 + recordWidth s.2 + 1) ^ e)
        (fun s => send s) (fun s => send (uniformKernel s.1 s.2)) := by
  obtain ⟨a, C, e, hcomp, hbound⟩ := uniformKernel_clock
  refine ⟨a, C, e, hcomp, hbound, ?_⟩
  have htask := OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time hcomp
  refine htask.mono (fun s => hbound s.1 s.2) (fun s => ?_)
  exact Nat.add_le_add_left (hbound s.1 s.2) _

/-- Bank clock: broadcast charge `(length + 1) * size tpl + size rs`, plus
the mapped-input scan `size (broadcast)`, plus the sum of per-row clocks.
`size (broadcast) = size rs + length * (size tpl + 1)` by
`Cartesian.size_pair_row`.  No polynomial in `size (tpl, rs)` appears. -/
def bankClock (a : FieldTemplate × AlignedRecord → ℕ)
    (s : FieldTemplate × List AlignedRecord) : ℕ :=
  ((s.2.length + 1) * size s.1 + size s.2)
    + (size s.2 + s.2.length * (size s.1 + 1)
      + costSum (rowClock a s.1) s.2)

/-- **Uniform bank lift.**  Broadcasting the template as data and mapping
the pair kernel computes `rs.map (uniformKernel tpl)` at the bank clock
above: the record-dependent part of the cost is exactly
`costSum (rowClock a tpl) rs`, the sum of the per-row uniform bounds. -/
theorem uniformBank_computes :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      Computes (bankClock a)
        (fun s : FieldTemplate × List AlignedRecord =>
          s.2.map (uniformKernel s.1)) := by
  obtain ⟨a, C, e, hcomp, hbound⟩ := uniformKernel_clock
  refine ⟨a, C, e, hcomp, hbound, ?_⟩
  have hmap : Computes (fun l : List (FieldTemplate × AlignedRecord) =>
        size l + costSum a l)
      (List.map uniformKernelPair) :=
    hcomp.mapping
  have hcomp2 := hmap.comp
    (Cartesian.broadcastLeft (X := FieldTemplate) (Y := AlignedRecord))
  refine hcomp2.conform (fun s => ?_) (fun s => rfl) (fun s => ?_)
  · -- budget: broadcast charge + mapped scan + summed per-row clocks
    show ((s.2.length + 1) * size s.1 + size s.2)
        + (size (s.2.map fun y => (s.1, y))
          + costSum a (s.2.map fun y => (s.1, y)))
      = bankClock a s
    rw [Cartesian.size_pair_row]
    simp only [bankClock, costSum, List.map_map, Function.comp_def]
    rfl
  · show send ((List.map uniformKernelPair ∘ fun s => s.2.map fun y => (s.1, y)) s)
      = send (s.2.map (uniformKernel s.1))
    congr 1
    simp only [Function.comp_apply, List.map_map]
    rfl

/-- The bank clock is at most twice the sum of the broadcast/stream scan
and the summed per-row clocks, plus one scan of the record list. -/
theorem bankClock_le (a : FieldTemplate × AlignedRecord → ℕ)
    (s : FieldTemplate × List AlignedRecord) :
    bankClock a s
      ≤ 2 * (size s.2 + (s.2.length + 1) * size s.1 + costSum (rowClock a s.1) s.2)
        + s.2.length := by
  simp only [bankClock]
  have h1 : s.2.length * (size s.1 + 1) ≤ (s.2.length + 1) * size s.1 + s.2.length := by
    have hpos : 0 < size s.1 := size_pos s.1
    nlinarith [Nat.mul_le_mul_left s.2.length hpos]
  omega

/-- Summed per-row explicit bound: the record part of the bank cost is
bounded by the sum of the uniform per-row polynomials — still no
polynomial in the whole bank. -/
theorem uniformBank_costSum_le :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      ∀ (tpl : FieldTemplate) (rs : List AlignedRecord),
        costSum (rowClock a tpl) rs
          ≤ costSum (fun r => C * (size tpl + recordWidth r + 1) ^ e) rs := by
  obtain ⟨a, C, e, hcomp, hbound⟩ := uniformKernel_clock
  refine ⟨a, C, e, hcomp, fun tpl rs => ?_⟩
  exact costSum_le (fun r _ => hbound tpl r)

/-- **Bank `BoundedTask`.**  One uniform command on input `(tpl, rs)`
(template as data) outputs `(rs.map (uniformKernel tpl))`; time is the
bank clock (broadcast + scan + `costSum` of per-row uniform bounds) and
space is input size plus time, via `BoundedTask.of_time`. -/
theorem uniformBank_bounded :
    ∃ (a : FieldTemplate × AlignedRecord → ℕ) (C e : ℕ),
      Computes a uniformKernelPair ∧
      (∀ (tpl : FieldTemplate) (r : AlignedRecord),
        a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (bankClock a)
        (fun s : FieldTemplate × List AlignedRecord =>
          size s + bankClock a s)
        (fun s => send s)
        (fun s => send (s.2.map (uniformKernel s.1))) := by
  obtain ⟨a, C, e, hcomp, hbound, hbank⟩ := uniformBank_computes
  exact ⟨a, C, e, hcomp, hbound,
    OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time hbank⟩

#print axioms uniformKernel_clock
#print axioms uniformKernel_bounded
#print axioms uniformBank_computes
#print axioms uniformBank_bounded

end

end AdaptiveTape.NativeFieldUniformRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
