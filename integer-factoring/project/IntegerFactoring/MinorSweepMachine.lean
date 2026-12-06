/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.MinorSweep
import ToTuring.Lib.List1b
import ToTuring.Lib.Nat2
import ToTuring.Closure.Fold

namespace IntegerFactoring

open Groundwork

private theorem taskStep_polyT {α : Type} [Enc α] (visit : α → List Nat → Option Nat)
    (hv : PolyT (fun p : α × List Nat => visit p.1 p.2)) :
    PolyT (fun p : α × MinorSelectionTask × List MinorSelectionTask =>
      minorSweepStep (visit p.1) (.inl (p.2.1 :: p.2.2))) := by
  let P := α × MinorSelectionTask × List MinorSelectionTask
  let Q := P × Nat × List Nat
  let rest (p : P) : MinorSweepState := .inl p.2.2
  let chosen (p : P) := p.2.1.2.2.reverse
  let next (q : Q) : MinorSweepState :=
    let k := q.1.2.1.1
    let kept := q.1.2.1.2.2
    .inl ((k, q.2.2, kept) :: (k - 1, q.2.2, q.2.1 :: kept) :: q.1.2.2)
  have hrest : PolyT rest := by unfold rest; fun_prop
  have hchosen : PolyT chosen := by unfold chosen; fun_prop
  have hvisit : PolyT (fun p : P => visit p.1 (chosen p)) :=
    PolyT.comp hv (PolyT.prodMk (PolyT.fst PolyT.id') hchosen)
  have hdone : PolyT (fun p : P => bif (visit p.1 (chosen p)).isSome then
      (.inr (chosen p) : MinorSweepState) else rest p) :=
    PolyT.cond' (PolyT.optionIsSome hvisit) (PolyT.inr' hchosen) hrest
  have hp := PolyT.id' (α := P)
  have htask := PolyT.fst (PolyT.snd hp)
  have hcolumns := PolyT.fst (PolyT.snd htask)
  have hq := PolyT.id' (α := Q)
  have htaskQ := PolyT.comp htask (PolyT.fst hq)
  have hk := PolyT.fst htaskQ
  have hkept := PolyT.snd (PolyT.snd htaskQ)
  have ha := PolyT.fst (PolyT.snd hq)
  have hrem := PolyT.snd (PolyT.snd hq)
  have hprune := PolyT.prodMk hk (PolyT.prodMk hrem hkept)
  have hkeep := PolyT.prodMk (PolyT.sub hk (PolyT.const 1)) (PolyT.prodMk hrem (PolyT.cons' ha hkept))
  have htail := PolyT.snd (PolyT.snd (PolyT.fst hq))
  have hnext : PolyT next := PolyT.inl' (PolyT.cons' hprune (PolyT.cons' hkeep htail))
  have hm := PolyT.listCases (l := fun p : P => p.2.1.2.1)
    (f := fun q a rem => next (q, a, rem))
    hcolumns hrest hnext
  have hzero : PolyT (fun p : P => decide (p.2.1.1 = 0)) :=
    PolyT.decide_eq (PolyT.fst htask) (PolyT.const 0)
  apply (PolyT.ite' hzero hdone hm).congr
  rintro ⟨ctx, ⟨k, remaining, kept⟩, pending⟩
  cases k with
  | zero =>
    cases h : visit ctx kept.reverse <;> simp [minorSweepStep, chosen, rest, h]
  | succ k =>
    cases remaining <;> simp [minorSweepStep, next, rest]

private theorem minorSweepStep_polyT {α : Type} [Enc α] (visit : α → List Nat → Option Nat)
    (hv : PolyT (fun p : α × List Nat => visit p.1 p.2)) :
    PolyT (fun p : α × MinorSweepState => minorSweepStep (visit p.1) p.2) := by
  let P := α × MinorSweepState
  let Q := P × List MinorSelectionTask
  let R := Q × MinorSelectionTask × List MinorSelectionTask
  have hleft : PolyT (fun q : Q => minorSweepStep (visit q.1.1) (.inl q.2)) := by
    have hr := PolyT.id' (α := R)
    have hi : PolyT (fun q : R => (q.1.1.1, q.2.1, q.2.2)) :=
      PolyT.prodMk (PolyT.fst (PolyT.fst (PolyT.fst hr))) (PolyT.snd hr)
    have hstep : PolyT (fun q : R =>
        minorSweepStep (visit q.1.1.1) (.inl (q.2.1 :: q.2.2))) :=
      PolyT.comp (taskStep_polyT visit hv) hi
    have h := PolyT.listCases (l := fun q : Q => q.2)
      (f := fun q task rem => minorSweepStep (visit q.1.1) (.inl (task :: rem)))
      (PolyT.snd PolyT.id') (PolyT.const (.inl [] : MinorSweepState)) hstep
    exact h.congr (fun q => by cases q.2 <;> rfl)
  have hright : PolyT (fun q : P × List Nat => (.inr q.2 : MinorSweepState)) :=
    PolyT.inr' (PolyT.snd PolyT.id')
  apply (PolyT.sumElim (f := fun p pending => minorSweepStep (visit p.1) (.inl pending))
    (g := fun _ selected => .inr selected) (PolyT.snd PolyT.id') hleft hright).congr
  intro p
  cases p.2 <;> rfl

private def sweepStateFits (J K : Nat) : MinorSweepState → Prop
  | .inl pending => pending.length ≤ K ∧ ∀ t ∈ pending, len t ≤ J
  | .inr selected => len selected ≤ J

private theorem len_reversed (l : List Nat) : len l.reverse = len l := by
  simp only [len_list, List.map_reverse, List.sum_reverse]

private theorem step_fits {J K : Nat} (visit : List Nat → Option Nat) {s : MinorSweepState}
    (hs : sweepStateFits J K s) : sweepStateFits J (K + 1) (minorSweepStep visit s) := by
  rcases s with pending | hit
  · rcases pending with _ | ⟨⟨k, remaining, chosen⟩, rest⟩
    · simp [sweepStateFits, minorSweepStep]
    · obtain ⟨hcount, hwidth⟩ := hs
      have ht := hwidth (k, remaining, chosen) List.mem_cons_self
      have hr : ∀ t ∈ rest, len t ≤ J := fun t hm => hwidth t (List.mem_cons_of_mem _ hm)
      have hrest : sweepStateFits J (K + 1) (.inl rest) :=
        ⟨by simp only [List.length_cons] at hcount; omega, hr⟩
      cases k with
      | zero =>
        cases he : visit chosen.reverse with
        | none => simpa only [minorSweepStep, he, Option.isSome_none, Bool.false_eq_true, if_false] using hrest
        | some a =>
          simp only [minorSweepStep, he, Option.isSome_some, if_true, sweepStateFits, len_reversed]
          simp only [len_pair] at ht
          omega
      | succ k =>
        cases remaining with
        | nil => exact hrest
        | cons a restCols =>
          change sweepStateFits J (K + 1)
            (.inl ((k + 1, restCols, chosen) :: (k, restCols, a :: chosen) :: rest))
          refine ⟨?_, ?_⟩
          · simp only [List.length_cons] at hcount ⊢
            omega
          · intro task htask
            simp only [List.mem_cons] at htask
            rcases htask with rfl | rfl | htask
            · simp only [len_pair, len_cons] at ht ⊢
              omega
            · have hk : len k ≤ len (k + 1) := len_nat_mono (Nat.le_succ _)
              simp only [len_pair, len_cons] at ht ⊢
              omega
            · exact hr task htask
  · exact hs

private theorem fold_fits {J K : Nat} (visit : List Nat → Option Nat) (slots : List Unit)
    {s : MinorSweepState} (hs : sweepStateFits J K s) :
    sweepStateFits J (K + slots.length) (slots.foldl (fun t _ => minorSweepStep visit t) s) := by
  induction slots generalizing K s with
  | nil => simpa using hs
  | cons _ slots ih =>
    simpa only [List.foldl_cons, List.length_cons, Nat.add_assoc, Nat.add_comm slots.length 1] using
      ih (step_fits visit hs)

private theorem len_tasks (J : Nat) (tasks : List MinorSelectionTask)
    (h : ∀ t ∈ tasks, len t ≤ J) : len tasks ≤ tasks.length * (J + 2) + 2 := by
  induction tasks with
  | nil => rw [len_nil]; simp
  | cons t tasks ih =>
    have ht := h t List.mem_cons_self
    have hs := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem len_sweep_prefix {α : Type} [Enc α] (visit : α → List Nat → Option Nat)
    (p : α × Nat × List Nat × List Unit) (i : Nat) :
    let s := (p.2.2.2.take i).foldl (fun t _ => minorSweepStep (visit p.1) t)
      (.inl [(p.2.1, p.2.2.1, [])])
    len s ≤ (len p + 1) * (len p + 8) + 5 := by
  let L := len p
  let ticks := p.2.2.2.take i
  let task : MinorSelectionTask := (p.2.1, p.2.2.1, [])
  let s := ticks.foldl (fun t _ => minorSweepStep (visit p.1) t) (.inl [task])
  change len s ≤ (L + 1) * (L + 8) + 5
  have hp : len p.2.1 + len p.2.2.1 ≤ L ∧ len p.2.2.2 ≤ L := by
    rcases p with ⟨ctx, dim, columns, fuel⟩
    simp only [L, Prod.fst, Prod.snd, len_pair]
    omega
  have ht : len task ≤ L + 6 := by
    simp only [task, len_pair, len_nil]
    omega
  have hi : sweepStateFits (L + 6) 1 (.inl [task]) := by
    simpa [sweepStateFits] using ht
  have hs := fold_fits (visit p.1) ticks hi
  change sweepStateFits (L + 6) (1 + ticks.length) s at hs
  have hK : 1 + ticks.length ≤ L + 1 := by
    have hlen := (List.length_take_le' i p.2.2.2).trans (length_le_len _)
    change ticks.length ≤ len p.2.2.2 at hlen
    omega
  cases he : s with
  | inl pending =>
    simp only [he] at hs ⊢
    obtain ⟨hcount, htasks⟩ := hs
    have hlength := len_tasks (L + 6) pending htasks
    rw [len_inl]
    exact Nat.le_trans (Nat.add_le_add_right hlength 3)
      (Nat.add_le_add_right (Nat.mul_le_mul_right (L + 8) (hcount.trans hK)) 5)
  | inr selected =>
    simp only [he] at hs ⊢
    have hsize : len selected ≤ L + 6 := hs
    have hprod : L + 8 ≤ (L + 1) * (L + 8) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    rw [len_inr]
    omega

/-- The number of machine iterations is bounded by the length of the
supplied unary word even for inputs whose fuel is insufficient. -/
theorem minorSweep_polyT {α : Type} [Enc α] (visit : α → List Nat → Option Nat)
    (hv : PolyT (fun p : α × List Nat => visit p.1 p.2)) :
    PolyT (fun p : α × Nat × List Nat × List Unit => minorSweep (visit p.1) p.2.1 p.2.2.1 p.2.2.2) := by
  let P := α × Nat × List Nat × List Unit
  let Q := P × MinorSweepState × Unit
  let start (p : P) : MinorSweepState := .inl [(p.2.1, p.2.2.1, [])]
  let step (p : P) (s : MinorSweepState) (_ : Unit) := minorSweepStep (visit p.1) s
  have hq := PolyT.id' (α := Q)
  have hi : PolyT (fun q : Q => (q.1.1, q.2.1)) :=
    PolyT.prodMk (PolyT.fst (PolyT.fst hq)) (PolyT.fst (PolyT.snd hq))
  have hstep : PolyT (fun q : Q => step q.1 q.2.1 q.2.2) :=
    PolyT.comp (minorSweepStep_polyT visit hv) hi
  have hfold := PolyT.foldl (l := fun p : P => p.2.2.2) (a := start) (g := step)
    (by fun_prop) (by unfold start; fun_prop) hstep
    ⟨_, (((PB.id'.add (PB.const 1)).mul (PB.id'.add (PB.const 8))).add (PB.const 5)),
      len_sweep_prefix visit⟩
  unfold minorSweep
  have hhit : PolyT (fun q : P × List Nat => visit q.1.1 q.2) :=
    PolyT.comp hv (PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.snd PolyT.id'))
  exact PolyT.sumElim (f := fun _ _ => none) (g := fun p => visit p.1)
    hfold (PolyT.const (none : Option Nat)) hhit

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
