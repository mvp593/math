/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI

/-! # Preservation of `Good` by one native-pair step, and iterated source
preservation for `runStages step` over a list of legal factors.

One step keeps the source pair `x.1` (prefix word and tile bank) untouched
and replaces only the destination records `x.2` by
`liveFieldStream (x.1.1, f.1, x.2, aligned, [])`.
`AdaptiveNativePairedValue.liveFieldStream_paired_lengths` says this stream
has the same number of records as `x.2`, the `z`-th output record has the
length of the `z`-th incoming destination record, and every output word has
length `x.1.1.length ≤ i.w`.  Hence `RecordBound i.k i.w` (length `≤ i.k`,
word lengths `≤ i.w`) and the exact record length `i.k` are inherited from
the incoming destination records, while the source-side fields of `Good`
are unchanged because the source pair is definitionally unchanged. -/

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open NativePairStage NativeDigitTile NativeTileBroadcast NativeTileSizes NativeLiveFieldStep

/-- **One step preserves `Good`.** For a legal factor `f` and a good state
`x`, the paired step `step (f, x)` is again good: the source pair is kept,
and the new destination records inherit length `i.k` and word length
`≤ i.w` from the old records via `liveFieldStream_paired_lengths`. -/
theorem step_preserves (i : Shape) (f : Factor) (x : State)
    (hf : legal i f) (hg : Good i x) : Good i (step (f, x)) := by
  have hlen := liveFieldStream_paired_lengths x.1.1 f.1 x.2
    ((x.1.2.map (fun t => tile (f.2, t))).flatten.flatten)
  refine ⟨hg.hp, ?_, ?_, ?_, hg.htiles, hg.prefixes, hg.digits, hg.blocks⟩
  · show (liveFieldStream (x.1.1, f.1, x.2,
      (x.1.2.map (fun t => tile (f.2, t))).flatten.flatten, [])).length
      = i.P * i.b * i.S
    rw [hlen.1]; exact hg.hd
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨hrec, hword⟩ := hlen.2 z hz
    have hzacc : z < x.2.length := hlen.1 ▸ hz
    have hmem : x.2[z]'hzacc ∈ x.2 := List.getElem_mem hzacc
    have hbound := hg.hdst _ hmem
    refine ⟨?_, ?_⟩
    · show ((liveFieldStream (x.1.1, f.1, x.2,
        (x.1.2.map (fun t => tile (f.2, t))).flatten.flatten, []))[z]'hz).length ≤ i.k
      rw [hrec]; exact hbound.1
    · intro wd hwd
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hwd
      show (((liveFieldStream (x.1.1, f.1, x.2,
        (x.1.2.map (fun t => tile (f.2, t))).flatten.flatten, []))[z]'hz)[j]'hj).length ≤ i.w
      rw [hword j hj]; exact hg.hp
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
    obtain ⟨hrec, -⟩ := hlen.2 z hz
    have hzacc : z < x.2.length := hlen.1 ▸ hz
    have hmem : x.2[z]'hzacc ∈ x.2 := List.getElem_mem hzacc
    show ((liveFieldStream (x.1.1, f.1, x.2,
      (x.1.2.map (fun t => tile (f.2, t))).flatten.flatten, []))[z]'hz).length = i.k
    rw [hrec]; exact hg.full _ hmem

/-- The pair step in the curried form used by `runStages`:
`fun f x => step (f, x)`. -/
abbrev stepFun : Factor → State → State := fun f x => step (f, x)

/-- **Invariant for a run of legal factors.** Starting from a good state,
`runStages stepFun fs x` is good whenever every factor in `fs` is legal. -/
theorem runStages_good (i : Shape) (fs : List Factor) (x : State)
    (hleg : ∀ f ∈ fs, legal i f) (hg : Good i x) :
    Good i (runStages stepFun fs x) := by
  induction fs generalizing x with
  | nil => exact hg
  | cons f fs ih =>
    have hf : legal i f := hleg f (by simp)
    have htail : ∀ g ∈ fs, legal i g :=
      fun g hg' => hleg g (List.mem_cons_of_mem f hg')
    exact ih _ htail (step_preserves i f x hf hg)

/-- **Source preservation for one step** (definitional): a step keeps the
source pair `x.1 = (prefix word, tile bank)` exactly. -/
theorem step_fst (f : Factor) (x : State) : (step (f, x)).1 = x.1 := rfl

/-- **Source preservation for a run.** Running any list of factors keeps
the source pair of the initial state exactly: the prefix word and the tile
bank are immutable spectators of the whole loop. -/
theorem runStages_source_fst (fs : List Factor) (x : State) :
    (runStages stepFun fs x).1 = x.1 := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih => exact ih _

/-- **Validity of the whole run.** A list of legal factors run from a good
state is a `ValidStages` run for the legality-and-goodness predicate. -/
theorem runStages_valid (i : Shape) (fs : List Factor) (x : State)
    (hleg : ∀ f ∈ fs, legal i f) (hg : Good i x) :
    ValidStages (fun f x => legal i f ∧ Good i x) stepFun fs x := by
  induction fs generalizing x with
  | nil => trivial
  | cons f fs ih =>
    have hf : legal i f := hleg f (by simp)
    have htail : ∀ g ∈ fs, legal i g :=
      fun g hg' => hleg g (List.mem_cons_of_mem f hg')
    exact ⟨⟨hf, hg⟩, ih _ htail (step_preserves i f x hf hg)⟩

/-- Combined conclusion: the final state of a legal run is good and its
source pair is the initial source pair. -/
theorem runStages_good_source (i : Shape) (fs : List Factor) (x : State)
    (hleg : ∀ f ∈ fs, legal i f) (hg : Good i x) :
    Good i (runStages stepFun fs x) ∧ (runStages stepFun fs x).1 = x.1 :=
  ⟨runStages_good i fs x hleg hg, runStages_source_fst fs x⟩

#print axioms step_preserves
#print axioms runStages_good
#print axioms runStages_source_fst
#print axioms runStages_valid
#print axioms runStages_good_source

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
