/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeBasicWire
import AdaptiveNativeStrokeSharedRows
import AdaptiveNativeAstraMintList

/-! # Generic `Dom`/`Fits` for gate ordinal tickets (chapters 03–04)

For an arbitrary gate `g` (all of `p k f m` varying, nothing hardcoded),
`g.calls` has length at most one, and the single possible call is either
an axis slot, whose `axisIndex` rank is `< hammingReserve p k` (by
`axisIndex.isLt`), or a pair slot `j : Fin m`, with `j.val < m`.  Hence at
width `w = hammingReserve p k` every ordinal ticket
`BasicWire.ordinal w s` has codec size bounded by an explicit affine
combination of `w` and `m`, and the whole list `g.calls.map (ordinal w)`
has size bounded by that bound plus a constant.

Consequently, for any gate family `g i` over an index type with
`Dom R (fun i => hammingReserve (p i) (k i))` and `Dom R m`, the ordinal
lists satisfy `Dom R` and `Fits R V` for every volume gauge `V` — exactly
the `slots` hypothesis shape consumed by `Shape.issueList`
(`AdaptiveNativeStrokeIssueList`), which asks for `Fits` over
`Σ i, D i` with `D i` the gate type.  The list version below is
`Fits.mapped` applied to the sigma version.  Gate opcodes are those of
`StrokeFanWireSlim40.gateCode`, via `BasicWire.tickets_eq`.

Namespace `AdaptiveTape.StrokeMinor.OrdinalFitsSlim46`.  No downstream
imports; no `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.OrdinalFitsSlim46

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable {p k f m : ℕ}

/-- **Calls length**: every gate makes at most one paid call
(`Gate.calls` is `[.inl a]`, `[.inr j]`, or `[]`). -/
theorem calls_length_le_one (g : Gate p k (2 ^ f) m) : g.calls.length ≤ 1 := by
  cases g <;> simp [Gate.calls]

/-- **Ordinal size bound**: at width `hammingReserve p k`, every slot
ordinal has size at most `6 * hammingReserve p k + 4 * m + 3`.  The axis
case uses `(axisIndex p k a).isLt : (axisIndex p k a).val < hammingReserve p k`;
the pair case uses `j.isLt : j.val < m`. -/
theorem ordinal_size_le (s : Slot p k m) :
    size (BasicWire.ordinal (hammingReserve p k) s) ≤
      6 * hammingReserve p k + 4 * m + 3 := by
  cases s with
  | inl a =>
    have h := (axisIndex p k a).isLt
    simp only [BasicWire.ordinal, size_prod, size_tally, tally_length]
    omega
  | inr j =>
    have h := j.isLt
    simp only [BasicWire.ordinal, size_prod, size_tally, tally_length]
    omega

variable {I : Type} {R V p' k' f' m' : I → ℕ}
  {g : ∀ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i)}

/-- Per-gate size bound for the ordinal ticket list at width
`hammingReserve (p' i) (k' i)`: length at most one times the uniform
per-slot bound, plus the list overhead. -/
theorem ordinalList_size_le (i : I) :
    size ((g i).calls.map
        (BasicWire.ordinal (hammingReserve (p' i) (k' i)))) ≤
      6 * hammingReserve (p' i) (k' i) + 4 * m' i + 5 := by
  have hb := sizeList ((g i).calls.map
      (BasicWire.ordinal (hammingReserve (p' i) (k' i))))
    (B := 6 * hammingReserve (p' i) (k' i) + 4 * m' i + 3) (by
      intro x hx
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      exact ordinal_size_le s)
  rw [List.length_map] at hb
  have hlen := calls_length_le_one (g i)
  have hmul : (g i).calls.length *
      (6 * hammingReserve (p' i) (k' i) + 4 * m' i + 3 + 1) ≤
      1 * (6 * hammingReserve (p' i) (k' i) + 4 * m' i + 3 + 1) :=
    Nat.mul_le_mul_right _ hlen
  omega

/-- The affine bound is `Dom R` from `Dom R` of the width
`hammingReserve (p' ·) (k' ·)` and of `m'`. -/
theorem ordinalBound_dom
    (hw : Dom R (fun i => hammingReserve (p' i) (k' i))) (hm : Dom R m') :
    Dom R (fun i => 6 * hammingReserve (p' i) (k' i) + 4 * m' i + 5) :=
  (((Dom.const R 6).mul hw).add ((Dom.const R 4).mul hm)).add (Dom.const R 5)

/-- **Generic `Dom`**: the ordinal ticket lists of an arbitrary gate
family are `Dom R` given `Dom R` of width and of `m`. -/
theorem ordinalList_dom
    (hw : Dom R (fun i => hammingReserve (p' i) (k' i))) (hm : Dom R m') :
    Dom R (fun i => size ((g i).calls.map
      (BasicWire.ordinal (hammingReserve (p' i) (k' i))))) :=
  (ordinalBound_dom hw hm).mono (fun i => ordinalList_size_le i)

/-- **Generic `Fits`**: the ordinal ticket lists of an arbitrary gate
family satisfy `Fits R V` for every volume gauge `V`, given `Dom R` of
the width `hammingReserve (p' ·) (k' ·)` and of `m'`. -/
theorem ordinalList_fits
    (hw : Dom R (fun i => hammingReserve (p' i) (k' i))) (hm : Dom R m') :
    Fits R V (fun i => (g i).calls.map
      (BasicWire.ordinal (hammingReserve (p' i) (k' i)))) :=
  (Cost.small V (ordinalBound_dom hw hm)).mono
    (fun i => ordinalList_size_le i)

/-- **Sigma `Fits` (the `IssueList` slot shape)**: over
`Σ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i)` with gauges pulled back
along `Sigma.fst`, the ordinal tickets fit — this is exactly the `ht`
hypothesis of `Shape.issueList` with `slots i g = g.calls.map (ordinal …)`. -/
theorem ordinalList_fits_sigma
    (hw : Dom R (fun i => hammingReserve (p' i) (k' i))) (hm : Dom R m') :
    Fits (fun j : Σ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i) => R j.1)
      (fun j : Σ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i) => V j.1)
      (fun j : Σ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i) =>
        j.2.calls.map (BasicWire.ordinal (hammingReserve (p' j.1) (k' j.1)))) :=
  ordinalList_fits (R := fun j : Σ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i) => R j.1)
    (V := fun j : Σ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i) => V j.1)
    (g := fun j : Σ i, Gate (p' i) (k' i) (2 ^ (f' i)) (m' i) => j.2)
    (hw.map Sigma.fst) (hm.map Sigma.fst)

/-- **List `Fits`**: for a gate list per index with `Dom R` length, the
mapped ordinal ticket lists (one per gate) satisfy `Fits R V`, by
`Fits.mapped` from the sigma version. -/
theorem ordinalList_fits_list
    (l : ∀ i, List (Gate (p' i) (k' i) (2 ^ (f' i)) (m' i)))
    (len : Dom R (fun i => (l i).length))
    (hw : Dom R (fun i => hammingReserve (p' i) (k' i))) (hm : Dom R m') :
    Fits R V (fun i => (l i).map (fun g =>
      g.calls.map (BasicWire.ordinal (hammingReserve (p' i) (k' i))))) :=
  Fits.mapped l _ len (ordinalList_fits_sigma hw hm)

/-- **Priced gate-control expansion at width `hammingReserve p k`**:
the basic ticket wire applied to the `StrokeFanWireSlim40.gateCode` of
an arbitrary gate is exactly its ordinal call list
(`BasicWire.tickets_eq`). -/
theorem tickets_width_eq (g : Gate p k (2 ^ f) m) :
    BasicWire.tickets
        ((tally (hammingReserve p k), tally m),
          StrokeFanWireSlim40.gateCode g) =
      g.calls.map (BasicWire.ordinal (hammingReserve p k)) :=
  BasicWire.tickets_eq _ g

/-- The ticket-wire outputs of a gate family at width
`hammingReserve (p' ·) (k' ·)` satisfy `Fits R V`, by rewriting with
`tickets_width_eq` and applying the generic ordinal `Fits`. -/
theorem tickets_fits
    (hw : Dom R (fun i => hammingReserve (p' i) (k' i))) (hm : Dom R m') :
    Fits R V (fun i => BasicWire.tickets
      ((tally (hammingReserve (p' i) (k' i)), tally (m' i)),
        StrokeFanWireSlim40.gateCode (g i))) := by
  simpa only [tickets_width_eq] using ordinalList_fits (g := g) hw hm

#print axioms calls_length_le_one
#print axioms ordinal_size_le
#print axioms ordinalList_size_le
#print axioms ordinalBound_dom
#print axioms ordinalList_dom
#print axioms ordinalList_fits
#print axioms ordinalList_fits_sigma
#print axioms ordinalList_fits_list
#print axioms tickets_width_eq
#print axioms tickets_fits

end
end AdaptiveTape.StrokeMinor.OrdinalFitsSlim46
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
