/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeSelect
import AdaptiveNativePolyAt

/-! # Compact tally-rank control for `StrokeMinor.grow` source selection

Chapters 03-04 abstraction: a demand list `l : List D` is turned into
tally controls `(tally (rank (src d)).val, tag d)` and a ranked source
bank `List.ofFn (fun i => source (rank.symm i))`.  The effective tape
command `AdaptiveNativeStrokeSelect.select` then returns, for every
demand `d`, exactly `(tag d, source (src d))` — the source selected by
the rank of `src d`, e.g. the pivot row/column source consumed by a
`grow` step.  All parameters (`n`, the equiv `rank`, `src`, `tag`,
`source`, `l`, and the default) vary freely; nothing is hardcoded.

`select_rank_eq` is the exact equation.  `select_fast_varying` lifts it
through `select_fast` to a `Fast` wrapper over arbitrary varying
contexts: if the controls and the ranked source bank are `Fast` from
the context family and the size budget of `select_fast` holds, then the
selected output family is `Fast` from the same context. -/
namespace AdaptiveTape.StrokeMinorCases

open AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Code

/-- **Exact rank selection.**  With controls
`l.map (fun d => (tally (rank (src d)).val, tag d))` and ranked inputs
`List.ofFn (fun i => source (rank.symm i))`, the selection command
returns `l.map (fun d => (tag d, source (src d)))`, for arbitrary
`rank : A ≃ Fin n` and arbitrary `l : List D`. -/
theorem select_rank_eq {A D X Y : Type} [Inhabited Y] {n : ℕ}
    (rank : A ≃ Fin n) (src : D → A) (tag : D → X) (source : A → Y)
    (l : List D) (dflt : Y) :
    StrokeSelect.select dflt
        (l.map (fun d => (tally (rank (src d)).val, tag d)),
          List.ofFn (fun i => source (rank.symm i))) =
      l.map (fun d => (tag d, source (src d))) := by
  unfold StrokeSelect.select
  rw [List.map_map]
  apply List.map_congr_left
  intro d _
  -- The tally rank is in range: `(rank (src d)).val < n = inputs.length`.
  have hlt : (tally (rank (src d)).val).length <
      (List.ofFn (fun i => source (rank.symm i))).length := by
    simp only [tally_length, List.length_ofFn]
    exact (rank (src d)).isLt
  have hlen : (rank (src d)).val <
      (List.ofFn (fun i => source (rank.symm i))).length := by
    simpa using (rank (src d)).isLt
  -- `Iter.pick` at a valid tally rank reads the bank at that rank.
  have hget : (List.ofFn (fun i => source (rank.symm i)))[(rank (src d)).val]'hlen =
      source (src d) := by
    rw [List.getElem_ofFn]
    have h2 : (⟨(rank (src d)).val, (rank (src d)).isLt⟩ : Fin n) = rank (src d) :=
      Fin.ext rfl
    rw [h2, Equiv.symm_apply_apply]
  have hpick : Iter.pick dflt
        (List.ofFn (fun i => source (rank.symm i)), tally (rank (src d)).val) =
      (List.ofFn (fun i => source (rank.symm i)))[(rank (src d)).val]'hlen := by
    have h := Iter.search (List.ofFn (fun i => source (rank.symm i))) dflt
      (tally (rank (src d)).val).length hlt
    simp only [tally_length] at h
    exact h
  show (tag d, Iter.pick dflt
      (List.ofFn (fun i => source (rank.symm i)), tally (rank (src d)).val)) =
    (tag d, source (src d))
  rw [hpick, hget]

/-- The number of controls (hence selected outputs) is `l.length`. -/
theorem select_rank_length {A D X Y : Type} [Inhabited Y] {n : ℕ}
    (rank : A ≃ Fin n) (src : D → A) (tag : D → X) (source : A → Y)
    (l : List D) (dflt : Y) :
    (StrokeSelect.select dflt
        (l.map (fun d => (tally (rank (src d)).val, tag d)),
          List.ofFn (fun i => source (rank.symm i)))).length = l.length := by
  rw [select_rank_eq rank src tag source l dflt, List.length_map]

/-- **Fast wrapper over varying contexts.**  For each context `i` the
rank equiv, size `n i`, demand list, and the `src`/`tag`/`source` maps
may all differ.  If the tally controls and the ranked source bank are
`Fast` from the context family `x`, and the `select_fast` size budget
holds for those families, then the selected output
`(tag i d, source i (src i d))` per demand is `Fast` from `x`. -/
theorem select_fast_varying {J W D A X Y : Type}
    [Codec W] [Codec X] [Codec Y] [Inhabited X] [Inhabited Y]
    {R N : J → ℕ} {x : J → W} {n : J → ℕ}
    {rank : ∀ i, A ≃ Fin (n i)} {src : ∀ i, D → A} {tag : ∀ i, D → X}
    {source : ∀ i, A → Y} {l : J → List D} (dflt : Y)
    (hctrl : Fast R N x
      (fun i => (l i).map (fun d => (tally (rank i (src i d)).val, tag i d))))
    (hsrc : Fast R N x
      (fun i => List.ofFn (fun k => source i ((rank i).symm k))))
    (hc : Cost R N (fun i =>
      (((l i).map (fun d => (tally (rank i (src i d)).val, tag i d))).length + 1) *
        (size ((l i).map (fun d => (tally (rank i (src i d)).val, tag i d))) +
          size (List.ofFn (fun k => source i ((rank i).symm k))) + 1))) :
    Fast R N x (fun i => (l i).map (fun d => (tag i d, source i (src i d)))) := by
  have hpair := hctrl.pair hsrc
  have hsel := StrokeSelect.select_fast (dflt) hc
  exact (hpair.thenDo hsel).eq (fun i => select_rank_eq (rank i) (src i) (tag i)
    (source i) (l i) dflt)

#print axioms select_rank_eq
#print axioms select_rank_length
#print axioms select_fast_varying

end AdaptiveTape.StrokeMinorCases
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
