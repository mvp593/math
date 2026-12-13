/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeGatherStagePrice

/-! Adapted from ChartBatch's interval schedule. The only per-record zero
charge now uses the number of records, not the serialized bit volume. -/
namespace AdaptiveTape.NativeGatherSweep
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def fragmentGatherStageCost {A : Type*} [Codec A] (offset : Tally)
    (s : FragmentGatherState A) : ℕ :=
  size s.1.2 + (size s.2.1.2 + 11) * s.1.2.length + size (offset, s)

/-- Retain the original input and prepend the gathered bundle to the
completed banks, all within the same tape procedure. -/
theorem gatherFragmentIntervalStage_bounded {A : Type*} [Codec A] :
    let I := {p : Tally × FragmentGatherState A // fragmentGatherStageValid p.1 p.2}
    BoundedTask (fun p : I => fragmentGatherStageCost p.val.1 p.val.2)
      (fun p => fragmentGatherStageCost p.val.1 p.val.2)
      (fun p => send p.val) (fun p => send (gatherFragmentIntervalStage p.val.1 p.val.2)) := by
  intro I
  let rows (p : I) := Classical.choose p.property
  have valid (p : I) := Classical.choose_spec p.property
  let live (p : I) := p.val.2
  let input (p : I) := (((live p).1.1.2, p.val.1, (live p).2.1.1), (live p).2.1.2)
  let bank (p : I) := (live p).1
  let work (p : I) := (input p, bank p)
  let out (p : I) := (rows p).flatMap (fun row =>
    gatherFragmentPrefix ((fragmentHeader (input p)).1, (row, (fragmentHeader (input p)).2)))
  let budget (p : I) := size (bank p).2 + (size (live p).2.1.2 + 11) * (bank p).2.length
  have tallyEq (t : Tally) : tally t.length = t := by
    induction t with
    | nil => rfl
    | cons u ts ih => cases u; simp [ih]
  have scan := (NativeGatherStagePrice.gatherFlatFragmentInterval_recordCount_bounded (A := A)).on (fun p : I =>
    ⟨(((bank p).1.2.length, rows p), p.val.1, (live p).2.1.1, (live p).2.1.2),
      (valid p).2⟩)
  have scan' : BoundedTask budget budget (fun p => send (work p)) (fun p => send (out p)) :=
    scan.conform (fun p => by
        have eq : (bank p).2 = (rows p).flatten := congrArg Prod.snd (valid p).1
        change size (rows p).flatten + (size (live p).2.1.2 + 11) * (rows p).flatten.length = budget p
        unfold budget
        rw [eq])
      (fun p => by
        have eq : (bank p).2 = (rows p).flatten := congrArg Prod.snd (valid p).1
        change size (rows p).flatten + (size (live p).2.1.2 + 11) * (rows p).flatten.length = budget p
        unfold budget
        rw [eq])
      (fun p => by
        change send ((((tally (bank p).1.2.length, p.val.1, (live p).2.1.1), (live p).2.1.2),
          ((tally (rows p).length, tally (bank p).1.2.length), (rows p).flatten))) = _
        rw [tallyEq]
        congr 1
        exact congrArg (fun b => (input p, b)) (valid p).1.symm)
      (fun p => by simp only [out, input, bank, tallyEq])
  have arrange : Easy (fun p : Tally × FragmentGatherState A =>
      (((((p.2.1.1.2, p.1, p.2.2.1.1), p.2.2.1.2), p.2.1), p.2))) := by fun_prop
  have prep := BoundedTask.of_time (arrange.on (fun p : I => p.val))
  have run := prep.compose (boundedTask_left scan' (fun p => send (live p)))
  have attach : Easy (fun p : List A × FragmentGatherState A =>
      (p.2.1, p.2.2.1, p.1 :: p.2.2.2)) := by fun_prop
  have finish := BoundedTask.of_time (attach.on (fun p : I => (out p, live p)))
  have aligned (p : I) :
      (Piecework.segment (List.replicate (bank p).1.1.length (bank p).1.2) (bank p).2).1 =
        rows p := by
    have ticks : (bank p).1.1.length = (rows p).length := by
      have eq := congrArg (fun b : (Tally × Tally) × List A => b.1.1.length) (valid p).1
      exact eq.trans (tally_length _)
    have payload : (bank p).2 = (rows p).flatten := congrArg Prod.snd (valid p).1
    have lengths : List.replicate (rows p).length (bank p).1.2 =
        (rows p).map (fun row => tally row.length) := by
      rw [← List.map_const]
      apply List.map_congr_left
      intro row mem
      change (bank p).1.2 = tally row.length
      rw [(valid p).2.2.2.1 row mem, tallyEq]
    rw [ticks, lengths, payload, segmentPrefixBlocks_exact]
  have finish' := finish.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change send ((live p).1, (live p).2.1, out p :: (live p).2.2) =
        send (gatherFragmentIntervalStage p.val.1 p.val.2)
      unfold gatherFragmentIntervalStage fragmentIntervalBundle
      rw [show (Piecework.segment (List.replicate (live p).1.1.1.length (live p).1.1.2)
        (live p).1.2).1 = rows p from aligned p])
  obtain ⟨_, C, execute⟩ := scan'
  have outSize (p : I) : size (out p) ≤ C * (budget p + 1) := by
    let empty : Deck := fun _ => []
    obtain ⟨_, _, trace⟩ := execute p [] empty 0 (by intro i; rfl)
    have final := trace.finish 0
    have h : (send (out p)).count ≤ C * (budget p + 1) := by
      simpa [letters, empty, Tree.spell_length] using final
    exact h
  refine (run.compose finish').bound (C + 5) (2 * C + 8) ?_ ?_
  all_goals
    intro p
    have parked : size (live p) ≤ size p.val := by
      change size p.val.2 ≤ _
      rw [size_prod p.val]
      omega
    have attachSize : size (out p, live p) = size (out p) + size (live p) + 1 := size_prod _
    have pay : fragmentGatherStageCost p.val.1 p.val.2 = budget p + size p.val := rfl
    have product := Nat.mul_le_mul_left C
      (show budget p + 1 ≤ budget p + size p.val + 1 by omega)
    have output := outSize p
    rw [pay]
    first
    | change size p.val + budget p + size (out p, live p) + 1 ≤ _
      rw [attachSize, Nat.add_mul C 5]
      omega
    | change max (max (size p.val + size p.val) (budget p + size (live p)))
        (size (out p, live p) + size (out p, live p)) + 1 ≤ _
      rw [attachSize, Nat.add_mul (2 * C) 8, Nat.mul_assoc]
      omega


#print axioms gatherFragmentIntervalStage_bounded

/-- An offset schedule runs against the same bank. The cap pays for the
live source, accumulated bundles and one gather's temporary work. -/
theorem gatherFragmentIntervalStages_bounded {A : Type*} [Codec A] :
    let I := {p : ℕ × List Tally × FragmentGatherState A //
      (∀ d ∈ p.2.1, fragmentGatherStageValid d p.2.2) ∧
      StageBudget fragmentGatherStageCost p.1 gatherFragmentIntervalStage p.2.1 p.2.2}
    BoundedTask (fun p : I => (p.val.1 + 1) * p.val.2.1.length + size p.val.2.1)
      (fun p => p.val.1 + size p.val.2.1)
      (fun p => send p.val.2) (fun p => send (runStages gatherFragmentIntervalStage p.val.2.1 p.val.2.2)) := by
  intro I
  let ok (_ : Unit) := fragmentGatherStageValid (A := A)
  let cost (_ : Unit) := fragmentGatherStageCost (A := A)
  let J := {p : Unit × Tally × FragmentGatherState A // ok p.1 p.2.1 p.2.2}
  have one : BoundedTask (fun p : J => cost p.val.1 p.val.2.1 p.val.2.2)
      (fun p => cost p.val.1 p.val.2.1 p.val.2.2) (fun p => send p.val.2)
      (fun p => send (gatherFragmentIntervalStage p.val.2.1 p.val.2.2)) :=
    (gatherFragmentIntervalStage_bounded (A := A)).on (fun p : J => ⟨p.val.2, p.property⟩)
  have valid (ds : List Tally) (s : FragmentGatherState A)
      (okAll : ∀ d ∈ ds, fragmentGatherStageValid d s) :
      ValidStages (ok ()) gatherFragmentIntervalStage ds s := by
    induction ds generalizing s with
    | nil => trivial
    | cons d ds ih =>
      exact ⟨okAll d (by simp), ih _ (fun e mem => okAll e (List.mem_cons_of_mem d mem))⟩
  exact (runStages_bounded_budget ok gatherFragmentIntervalStage cost one).on (fun p : I =>
    ⟨((), p.val), valid _ _ p.property.1, p.property.2⟩)

#print axioms gatherFragmentIntervalStages_bounded

def fragmentGatherBase {A : Type*} [Codec A] (s : FragmentGatherState A) : ℕ :=
  size s.1.2 + (size s.2.1.2 + 11) * s.1.2.length + size s.1 + size s.2.1 + 3

private theorem fragmentGatherStageCost_eq {A : Type*} [Codec A]
    (d : Tally) (s : FragmentGatherState A) :
    fragmentGatherStageCost d s = fragmentGatherBase s + size d + size s.2.2 := by
  simp only [fragmentGatherStageCost, fragmentGatherBase, size_prod]
  omega

private theorem fragmentGatherStateSize_le {A : Type*} [Codec A] (s : FragmentGatherState A) :
    size s ≤ fragmentGatherBase s + size s.2.2 := by
  simp only [fragmentGatherBase, size_prod]
  omega

/-- Bound the growth of the completed bank independently of its current
size, by running the same gather with an empty accumulator. -/
theorem fragmentGatherStage_growth {A : Type*} [Codec A] :
    ∃ C : ℕ, ∀ (d : Tally) (s : FragmentGatherState A), fragmentGatherStageValid d s →
      size (gatherFragmentIntervalStage d s).2.2 ≤
        size s.2.2 + (C + 1) * (fragmentGatherBase s + size d + 2) := by
  obtain ⟨_, C, execute⟩ := gatherFragmentIntervalStage_bounded (A := A)
  refine ⟨C, fun d s valid => ?_⟩
  let emptyState : FragmentGatherState A := (s.1, s.2.1, [])
  let tape : Deck := fun _ => []
  obtain ⟨_, _, trace⟩ := execute ⟨(d, emptyState), valid⟩ [] tape 0 (by intro i; rfl)
  let out := gatherFragmentIntervalStage d emptyState
  have final := trace.finish 0
  have bounded : (send out).count ≤ C * (fragmentGatherStageCost d emptyState + 1) := by
    simpa [letters, tape, Tree.spell_length] using final
  have bank : size out.2.2 ≤ size out := by
    simp only [size_prod]
    omega
  have cost : fragmentGatherStageCost d emptyState + 1 = fragmentGatherBase s + size d + 2 := by
    rw [fragmentGatherStageCost_eq]
    rfl
  have amount : size out.2.2 ≤ C * (fragmentGatherBase s + size d + 2) := by
    change size out ≤ _ at bounded
    rw [cost] at bounded
    exact bank.trans bounded
  have common : (gatherFragmentIntervalStage d s).2.2 =
      out.2.2.headD [] :: s.2.2 := rfl
  have outList : out.2.2 = [out.2.2.headD []] := rfl
  rw [outList, size_cons] at amount
  rw [common, size_cons]
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- The accumulated output and one gather's workspace fit a common cap
which is linear in the schedule length for a fixed per-stage charge. -/
theorem fragmentGatherStages_budget {A : Type*} [Codec A] :
    ∃ C : ℕ, ∀ (ds : List Tally) (s : FragmentGatherState A) (D : ℕ),
      (∀ d ∈ ds, fragmentGatherStageValid d s ∧ size d ≤ D) →
      StageBudget fragmentGatherStageCost
        (fragmentGatherBase s + size s.2.2 + (C + 1) * (fragmentGatherBase s + D + 2) * ds.length)
        gatherFragmentIntervalStage ds s := by
  obtain ⟨C, growth⟩ := fragmentGatherStage_growth (A := A)
  refine ⟨C, ?_⟩
  have schedule (ds : List Tally) (s : FragmentGatherState A) (D cap : ℕ)
      (valid : ∀ d ∈ ds, fragmentGatherStageValid d s ∧ size d ≤ D)
      (room : fragmentGatherBase s + size s.2.2 +
        (C + 1) * (fragmentGatherBase s + D + 2) * ds.length ≤ cap) :
      StageBudget fragmentGatherStageCost cap gatherFragmentIntervalStage ds s := by
    induction ds generalizing s with
    | nil => exact (fragmentGatherStateSize_le s).trans (by simp at room; omega)
    | cons d ds ih =>
      have hd := valid d (by simp)
      let next := gatherFragmentIntervalStage d s
      have unchanged : fragmentGatherBase next = fragmentGatherBase s := rfl
      have increase := growth d s hd.1
      have head := Nat.mul_le_mul_left (C + 1)
        (show fragmentGatherBase s + size d + 2 ≤ fragmentGatherBase s + D + 2 by omega)
      rw [List.length_cons, Nat.mul_succ] at room
      refine ⟨(fragmentGatherStateSize_le s).trans (by omega), ?_, ih next ?_ ?_⟩
      · rw [fragmentGatherStageCost_eq]
        omega
      · exact fun e mem => valid e (List.mem_cons_of_mem d mem)
      · rw [unchanged]
        change size next.2.2 ≤ _ at increase
        omega
  exact fun ds s D valid => schedule ds s D _ valid le_rfl

#print axioms fragmentGatherStage_growth
#print axioms fragmentGatherStages_budget

/-- Generate the label offsets and gather every bundle on one tape
program. The input holds the count and source state, with no offset list. -/
theorem gatherGeneratedFragmentIntervals_bounded {A : Type*} [Codec A] :
    ∃ C : ℕ,
    let I := {p : Tally × FragmentGatherState A //
      ∃ rs : List (List A),
        p.2.1 = ((tally rs.length, p.2.1.1.2), rs.flatten) ∧
        0 < p.2.1.1.2.length ∧ 0 < rs.length ∧
        (∀ r ∈ rs, r.length = p.2.1.1.2.length) ∧
        p.2.2.1.1.length ≤ p.2.1.1.2.length ∧
        p.1.length * p.2.2.1.1.length ≤ 2 * p.2.1.1.2.length}
    let offsets (p : I) := fragmentOffsets p.val.1 p.val.2.2.1.1
    let setup (p : I) := (p.val.1.length + 1) *
      (2 * (p.val.1.length + 1) * p.val.2.2.1.1.length + 5)
    let base (p : I) := fragmentGatherBase p.val.2
    let cap (p : I) := base p + size p.val.2.2.2 +
      (C + 1) * (base p + (4 * p.val.2.1.1.2.length + 1) + 2) * (offsets p).length
    BoundedTask
      (fun p : I => size p.val + (setup p + 1) * (p.val.1.length + 1) +
        (cap p + 1) * (offsets p).length + size (offsets p))
      (fun p => size p.val + setup p + cap p + size (offsets p))
      (fun p => send p.val) (fun p => send (runStages gatherFragmentIntervalStage (offsets p) p.val.2)) := by
  obtain ⟨C, capProof⟩ := fragmentGatherStages_budget (A := A)
  refine ⟨C, ?_⟩
  intro I offsets setup base cap
  have admissible (p : I) : ∀ d ∈ offsets p,
      fragmentGatherStageValid d p.val.2 ∧ size d ≤ 4 * p.val.2.1.1.2.length + 1 := by
    obtain ⟨rs, bank, positive, nonempty, uniform, keep, padded⟩ := p.property
    exact fragmentOffsets_gather_valid p.val.1 p.val.2 rs bank positive nonempty uniform keep padded
  have layout : Easy (fun p : Tally × FragmentGatherState A => ((p.1, p.2.2.1.1), p.2)) := by
    fun_prop
  have frame := BoundedTask.of_time (layout.on (fun p : I => p.val))
  have emit := boundedTask_left (fragmentOffsets_bounded.on (fun p : I => (p.val.1, p.val.2.2.1.1)))
    (fun p => send p.val.2)
  have pass := (gatherFragmentIntervalStages_bounded (A := A)).on (fun p : I =>
    ⟨(cap p, offsets p, p.val.2), (fun d mem => (admissible p d mem).1),
      capProof (offsets p) p.val.2 _ (admissible p)⟩)
  refine ((frame.compose emit).compose pass).bound 1 3 ?_ ?_
  · intro p
    change size p.val + (setup p + 1) * (p.val.1.length + 1) +
      ((cap p + 1) * (offsets p).length + size (offsets p)) + 1 ≤ _
    simp only [Nat.one_mul]
    omega
  · intro p
    have saved : size p.val.2 ≤ size p.val := by
      rw [size_prod p.val]
      omega
    change max (max (size p.val + size p.val) (setup p + size p.val.2))
      (cap p + size (offsets p)) + 1 ≤ _
    omega

#print axioms gatherGeneratedFragmentIntervals_bounded
end AdaptiveTape.NativeGatherSweep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
