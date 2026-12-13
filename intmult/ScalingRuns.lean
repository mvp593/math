/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingPad
import OAI.Computability.IntegerMultiplication.Code.Chunk

/-! Load an ordered stream into the tagged, padded banks used by modular scaling. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

/-- A row tag, a unary prefix length, and the padding records for that row. -/
abbrev ScalingRun (A : Type*) := List Bool × Tally × List A

private def runLengths (plan : List (ScalingRun A)) : List Tally :=
  plan.map (fun d => d.2.1)

private def splitRuns (input : List (ScalingRun A) × List A) :
    List (ScalingRun A) × List (List A) :=
  (input.1, (Piecework.segment (runLengths input.1) input.2).1)

private theorem segment_length (counts : List Tally) (xs : List A) :
    (Piecework.segment counts xs).1.length = counts.length := by
  induction counts generalizing xs with
  | nil => rfl
  | cons _ _ ih => simp [Piecework.segment, ih]

private theorem easySplitRuns [Codec A] : Easy (splitRuns (A := A)) := by
  have lengths : Easy (runLengths (A := A)) :=
    (Easy.snd.compose Easy.fst).mapping
  exact Easy.fst.pair
    ((Piecework.easySegment (Easy.fst.compose lengths) Easy.snd).compose Easy.fst)

private def joinRun (p : ScalingRun A × List A) : TaggedRow (List (Bool × A)) :=
  (p.1.1, p.2.map (fun a => (true, a)) ++ p.1.2.2.map (fun a => (false, a)))

private theorem easyJoinRun [Codec A] : Easy (joinRun (A := A)) := by
  have live : Easy (fun a : A => (true, a)) := (Easy.const true).pair Easy.identity
  have pad : Easy (fun a : A => (false, a)) := (Easy.const false).pair Easy.identity
  have raw : Easy (fun p : ScalingRun A × List A => p.2.map (fun a => (true, a))) :=
    Easy.snd.compose live.mapping
  have fake : Easy (fun p : ScalingRun A × List A => p.1.2.2.map (fun a => (false, a))) :=
    (Easy.fst.compose (Easy.snd.compose Easy.snd)).compose pad.mapping
  exact (Easy.fst.compose Easy.fst).pair ((raw.pair fake).compose Easy.append)

/-- Read consecutive raw prefixes in descriptor order, attach their row tags,
and append the explicitly encoded padding records. -/
def prepareScalingRuns (input : List (ScalingRun A) × List A) :
    List (TaggedRow (List (Bool × A))) :=
  let runs := splitRuns input
  (runs.1.zip runs.2).map joinRun

theorem easyPrepareScalingRuns [Codec A] : Easy (prepareScalingRuns (A := A)) := by
  let equal (input : List (ScalingRun A) × List A) :
      {p : List (ScalingRun A) × List (List A) // p.1.length = p.2.length} :=
    ⟨splitRuns input, by simp [splitRuns, segment_length, runLengths]⟩
  have split : Easy (splitRuns (A := A)) := easySplitRuns
  obtain ⟨C, bound⟩ := split.length
  have zipped : Easy (fun input : List (ScalingRun A) × List A =>
      (splitRuns input).1.zip (splitRuns input).2) := by
    refine Easy.of_bound (Task.compose (p := send) split (zip_spec.on equal)) (1 + C) ?_
    intro input
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left (bound input) _
  exact zipped.compose easyJoinRun.mapping

/-- If the raw stream is the concatenation of the specified runs, splitting
with their unary lengths recovers every run, including zero-length runs. -/
theorem prepareScalingRuns_prescribed (runs : List (List Bool × List A × List A)) :
    prepareScalingRuns
      (runs.map (fun r => (r.1, tally r.2.1.length, r.2.2)), (runs.map (fun r => r.2.1)).flatten) =
      runs.map (fun r => (r.1, r.2.1.map (fun a => (true, a)) ++ r.2.2.map (fun a => (false, a)))) := by
  let chunks := runs.map (fun r => r.2.1)
  let plan := runs.map (fun r => (r.1, tally r.2.1.length, r.2.2))
  have counts : runLengths plan = chunks.map (tally ∘ List.length) := by
    simp [runLengths, plan, chunks, List.map_map, Function.comp_def]
  change (((plan, (Piecework.segment (runLengths plan) chunks.flatten).1).1.zip
    (Piecework.segment (runLengths plan) chunks.flatten).1)).map joinRun = _
  rw [counts, Piecework.prescribed]
  simp only [plan, chunks]
  clear counts plan chunks
  induction runs with
  | nil => rfl
  | cons r rest ih => simp [List.zip_cons_cons, joinRun, ih]

/-- Raw records accompanied by a route whose cuts and tags describe the
required scaling layout. The layout certificate is used only in the proof. -/
structure RoutedScalingInput (A : Type*) where
  modulus : ℕ
  multiplier : ℕ
  height : ℕ
  positive : 0 < multiplier
  fits : multiplier ≤ 2 ^ height
  coprime : modulus.Coprime multiplier
  records : Fin modulus → A
  dummy : A
  plan : List (ScalingRun A)
  layout : List.Perm (prepareScalingRuns (plan, (List.finRange modulus).map records))
    (tagRows height
      (paddedScaleRows modulus multiplier height (records ∘ (scaledAddressEquiv coprime).symm) dummy))

def RoutedScalingInput.encoded (p : RoutedScalingInput A) : Tally × List (ScalingRun A) × List A :=
  (tally p.height, p.plan, (List.finRange p.modulus).map p.records)

private def RoutedScalingInput.prepare (p : RoutedScalingInput A) : PreparedScalingBank A where
  modulus := p.modulus
  multiplier := p.multiplier
  height := p.height
  positive := p.positive
  fits := p.fits
  coprime := p.coprime
  records := p.records
  dummy := p.dummy
  taggedRuns := prepareScalingRuns p.encoded.2
  layout := p.layout

/-- One fixed command reads the raw stream, prepares its runs, and writes the
exact modular permutation. Its budget is measured before preparing the runs. -/
theorem routedScaling_bounded [Codec A] :
    BoundedTask
      (fun p : RoutedScalingInput A => (p.height + 1) * (size p.encoded + 1))
      (fun p => size p.encoded) (fun p => send p.encoded)
      (fun p => send ((List.finRange p.modulus).map (p.records ∘ (scaledAddressEquiv p.coprime).symm))) := by
  have build : Easy (fun p : Tally × List (ScalingRun A) × List A =>
      (p.1, prepareScalingRuns p.2)) := easyPrepareScalingRuns.right
  obtain ⟨C, buildSize⟩ := build.length
  let volume (p : RoutedScalingInput A) := size p.encoded
  let budget (p : RoutedScalingInput A) := (p.height + 1) * (volume p + 1)
  let loaded (p : RoutedScalingInput A) : Tally × List (TaggedRow (List (Bool × A))) :=
    (tally p.height, p.prepare.taggedRuns)
  have load : BoundedTask budget volume (fun p => send p.encoded) (fun p => send (loaded p)) := by
    refine (BoundedTask.of_time (build.on RoutedScalingInput.encoded)).bound 1 2 ?_ ?_
    · intro p
      have le : volume p + 1 ≤ budget p :=
        Nat.le_mul_of_pos_left (volume p + 1) (Nat.succ_pos p.height)
      change volume p + 1 ≤ 1 * (budget p + 1)
      omega
    · intro p
      change volume p + volume p + 1 ≤ 2 * (volume p + 1)
      omega
  have scale : BoundedTask budget volume (fun p => send (loaded p))
      (fun p => send ((List.finRange p.modulus).map (p.records ∘ (scaledAddressEquiv p.coprime).symm))) := by
    refine (preparedScaling_bounded.on RoutedScalingInput.prepare).bound (C + 2) (C + 1) ?_ ?_
    · intro p
      have bound : size (loaded p) ≤ C * volume p := buildSize p.encoded
      have prod := Nat.mul_le_mul_left (p.height + 1) (show size (loaded p) + 1 ≤
          (C + 1) * (volume p + 1) by
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
        omega)
      change (p.height + 1) * (size (loaded p) + 1) + 1 ≤ (C + 2) * (budget p + 1)
      have order : (p.height + 1) * ((C + 1) * (volume p + 1)) = (C + 1) * budget p := by
        dsimp only [budget]
        ac_rfl
      rw [order] at prod
      calc
        _ ≤ (C + 1) * budget p + 1 := Nat.add_le_add_right prod 1
        _ ≤ _ := by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
    · intro p
      have bound : size (loaded p) ≤ C * volume p := buildSize p.encoded
      change size (loaded p) + 1 ≤ (C + 1) * (volume p + 1)
      simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
  refine (load.compose scale).bound 2 1 ?_ ?_
  · intro p
    change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · intro p
    simp [volume]

#print axioms prepareScalingRuns_prescribed
#print axioms routedScaling_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
