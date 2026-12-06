/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean

namespace IntegerFactoring

abbrev Perturbation := (Nat × Nat) × (Nat × Nat)
abbrev CandidateAnswer := Sum Nat Nat
abbrev TargetAnswers := Sum Nat (List (Nat × Nat))

def cartesian {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs.foldr (fun x rest => ys.map (fun y => (x, y)) ++ rest) []

theorem length_cartesian {α β : Type} (xs : List α) (ys : List β) :
    (cartesian xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [cartesian]
  | cons x xs ih =>
    change ((ys.map (fun y => (x, y))) ++ cartesian xs ys).length = (xs.length + 1) * ys.length
    rw [List.length_append, List.length_map, ih, Nat.succ_mul, Nat.add_comm]

theorem mem_cartesian {α β : Type} {xs : List α} {ys : List β} {x : α} {y : β} :
    (x, y) ∈ cartesian xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  induction xs with
  | nil => simp [cartesian]
  | cons z zs ih =>
    have hm : (x, y) ∈ ys.map (fun v => (z, v)) ↔ x = z ∧ y ∈ ys := by
      simp only [List.mem_map, Prod.mk.injEq]
      constructor
      · rintro ⟨v, hv, hz, rfl⟩
        exact ⟨hz.symm, hv⟩
      · rintro ⟨rfl, hy⟩
        exact ⟨y, hy, rfl, rfl⟩
    change (x, y) ∈ ys.map (fun v => (z, v)) ++ cartesian zs ys ↔ x ∈ z :: zs ∧ y ∈ ys
    rw [List.mem_append, hm, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun h => ⟨Or.inl h.1, h.2⟩) (fun h => ⟨Or.inr h.1, h.2⟩),
      fun h => h.1.elim (fun hz => Or.inl ⟨hz, h.2⟩) (fun hs => Or.inr ⟨hs, h.2⟩)⟩

/-- Independent pair perturbations in the two fields, in lexicographic order. -/
def coefficientBox (a b c d : List Nat) : List Perturbation :=
  cartesian (cartesian a b) (cartesian c d)

theorem coefficientBox_length (a b c d : List Nat) :
    (coefficientBox a b c d).length = (a.length * b.length) * (c.length * d.length) := by
  simp only [coefficientBox, length_cartesian]

theorem coefficientBox_mem {a b c d : List Nat} {v : Perturbation} :
    v ∈ coefficientBox a b c d ↔
      (v.1.1 ∈ a ∧ v.1.2 ∈ b) ∧ (v.2.1 ∈ c ∧ v.2.2 ∈ d) := by
  obtain ⟨⟨i, j⟩, ⟨k, l⟩⟩ := v
  simp only [coefficientBox, mem_cartesian]

/-- The two fields use one narrow and one wide coordinate each. -/
theorem coefficientBox_length_le (a b c d : List Nat) (L₀ U A : Nat)
    (ha : a.length ≤ 2 * L₀ ^ 2 * U) (hb : b.length ≤ 2 * L₀ ^ 2 * U * A)
    (hc : c.length ≤ 2 * L₀ ^ 2 * U) (hd : d.length ≤ 2 * L₀ ^ 2 * U * A) :
    (coefficientBox a b c d).length ≤ 16 * L₀ ^ 8 * U ^ 4 * A ^ 2 := by
  rw [coefficientBox_length]
  calc
    (a.length * b.length) * (c.length * d.length) ≤
        (2 * L₀ ^ 2 * U * (2 * L₀ ^ 2 * U * A)) *
          (2 * L₀ ^ 2 * U * (2 * L₀ ^ 2 * U * A)) :=
      Nat.mul_le_mul (Nat.mul_le_mul ha hb) (Nat.mul_le_mul hc hd)
    _ = 16 * L₀ ^ 8 * U ^ 4 * A ^ 2 := by
      rw [show (16 : Nat) = 2 * 2 * 2 * 2 by decide]
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
      ac_rfl

/-- Check candidates in order, with the number actually visited. -/
def scanCandidates {α β : Type} (visit : α → Option β) : List α → Option β × Nat
  | [] => (none, 0)
  | a :: rest =>
    match visit a with
    | some answer => (some answer, 1)
    | none =>
      let next := scanCandidates visit rest
      (next.1, next.2 + 1)

theorem scanCandidates_attempts_le {α β : Type} (visit : α → Option β) (candidates : List α) :
    (scanCandidates visit candidates).2 ≤ candidates.length := by
  induction candidates with
  | nil => exact Nat.le_refl _
  | cons a rest ih =>
    cases h : visit a <;> simp only [scanCandidates, h, List.length_cons] <;> omega

theorem scanCandidates_source {α β : Type} {visit : α → Option β} {candidates : List α}
    {out : β} (h : (scanCandidates visit candidates).1 = some out) :
    ∃ a ∈ candidates, visit a = some out := by
  induction candidates with
  | nil => simp [scanCandidates] at h
  | cons a rest ih =>
    cases hv : visit a with
    | none =>
      obtain ⟨z, hz, hvisit⟩ := ih (by simpa [scanCandidates, hv] using h)
      exact ⟨z, List.mem_cons.mpr (Or.inr hz), hvisit⟩
    | some x =>
      have hx : x = out := by simpa [scanCandidates, hv] using h
      exact ⟨a, List.mem_cons.mpr (Or.inl rfl), hx ▸ hv⟩

theorem scanCandidates_of_hit {α β : Type} {visit : α → Option β} {candidates : List α}
    {a : α} (ha : a ∈ candidates) (hv : visit a ≠ none) :
    (scanCandidates visit candidates).1 ≠ none := by
  induction candidates with
  | nil => cases ha
  | cons b rest ih =>
    cases hb : visit b with
    | some d => simp [scanCandidates, hb]
    | none =>
      rcases List.mem_cons.mp ha with rfl | hrest
      · exact (hv hb).elim
      · simpa [scanCandidates, hb] using ih hrest

theorem scanCandidates_result {α β : Type} (visit : α → Option β) (candidates : List α) :
    (scanCandidates visit candidates).1 = (candidates.filterMap visit).head? := by
  induction candidates with
  | nil => rfl
  | cons a rest ih => cases h : visit a <;> simp [scanCandidates, List.filterMap, h, ih]

/-- Sweep the target bases. Return immediately on a divisor or retain one
verified exponent per target for a later saturation call. -/
def collectTargets (visit : Nat → Option CandidateAnswer) : List Nat → TargetAnswers
  | [] => Sum.inr []
  | a :: rest =>
    match visit a with
    | none => collectTargets visit rest
    | some (Sum.inl d) => Sum.inl d
    | some (Sum.inr e) =>
      match collectTargets visit rest with
      | Sum.inl d => Sum.inl d
      | Sum.inr es => Sum.inr ((a, e) :: es)

theorem collectTargets_divisor_source {visit : Nat → Option CandidateAnswer} {targets : List Nat}
    {d : Nat} (h : collectTargets visit targets = .inl d) :
    ∃ a ∈ targets, visit a = some (.inl d) := by
  induction targets with
  | nil => simp [collectTargets] at h
  | cons a rest ih =>
    cases hv : visit a with
    | none =>
      obtain ⟨b, hb, he⟩ := ih (by simpa [collectTargets, hv] using h)
      exact ⟨b, List.mem_cons.mpr (Or.inr hb), he⟩
    | some r =>
      cases r with
      | inl r =>
        have he : r = d := by simpa [collectTargets, hv] using h
        exact ⟨a, List.mem_cons.mpr (Or.inl rfl), he ▸ hv⟩
      | inr e =>
        cases hc : collectTargets visit rest with
        | inr es => simp [collectTargets, hv, hc] at h
        | inl d' =>
          have hd : d' = d := by simpa [collectTargets, hv, hc] using h
          obtain ⟨b, hb, he⟩ := ih (hd ▸ hc)
          exact ⟨b, List.mem_cons.mpr (Or.inr hb), he⟩

theorem collectTargets_order_iff {visit : Nat → Option CandidateAnswer} {targets : List Nat}
    {records : List (Nat × Nat)} (h : collectTargets visit targets = .inr records)
    (a e : Nat) :
    (a, e) ∈ records ↔ a ∈ targets ∧ visit a = some (.inr e) := by
  induction targets generalizing records with
  | nil =>
    have hr : records = [] := by simpa [collectTargets] using h.symm
    simp [hr]
  | cons b rest ih =>
    cases hv : visit b with
    | none =>
      have hrest := ih (by simpa [collectTargets, hv] using h)
      rw [hrest, List.mem_cons]
      constructor
      · exact fun h => ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | hm, hs⟩
        · rw [hv] at hs
          cases hs
        · exact ⟨hm, hs⟩
    | some out =>
      cases out with
      | inl d => simp [collectTargets, hv] at h
      | inr j =>
        cases hr : collectTargets visit rest with
        | inl d => simp [collectTargets, hv, hr] at h
        | inr es =>
          have heq : (b, j) :: es = records := by simpa [collectTargets, hv, hr] using h
          rw [← heq, List.mem_cons, ih hr, List.mem_cons]
          constructor
          · rintro (h | h)
            · cases h
              exact ⟨Or.inl rfl, hv⟩
            · exact ⟨Or.inr h.1, h.2⟩
          · rintro ⟨rfl | hm, hs⟩
            · rw [hv] at hs
              cases hs
              exact Or.inl rfl
            · exact Or.inr ⟨hm, hs⟩

theorem collectTargets_of_divisor_hit {visit : Nat → Option CandidateAnswer} {targets : List Nat}
    {a d : Nat} (ha : a ∈ targets) (hd : visit a = some (Sum.inl d)) :
    ∃ found, collectTargets visit targets = Sum.inl found := by
  induction targets with
  | nil => cases ha
  | cons b rest ih =>
    rcases List.mem_cons.mp ha with rfl | hrest
    · exact ⟨d, by simp [collectTargets, hd]⟩
    · obtain ⟨found, hf⟩ := ih hrest
      cases hb : visit b with
      | none => exact ⟨found, by simp [collectTargets, hb, hf]⟩
      | some r =>
        cases r with
        | inl d' => exact ⟨d', by simp [collectTargets, hb]⟩
        | inr e => exact ⟨found, by simp [collectTargets, hb, hf]⟩

def replyDivisor (reply : Nat × Option CandidateAnswer) : Option Nat :=
  match reply.2 with
  | some (Sum.inl d) => some d
  | _ => none

def replyRecord (reply : Nat × Option CandidateAnswer) : Option (Nat × Nat) :=
  match reply.2 with
  | some (Sum.inr e) => some (reply.1, e)
  | _ => none

/-- Fold-friendly presentation of target selection on a list of evaluated
replies. It returns the same first divisor or list of records as the sweep. -/
def collectReplies (replies : List (Nat × Option CandidateAnswer)) : TargetAnswers :=
  match (replies.filterMap replyDivisor).head? with
  | some d => Sum.inl d
  | none => Sum.inr (replies.filterMap replyRecord)

theorem collectTargets_eq_collectReplies (visit : Nat → Option CandidateAnswer)
    (targets : List Nat) :
    collectTargets visit targets = collectReplies (targets.map fun a => (a, visit a)) := by
  induction targets with
  | nil => rfl
  | cons a rest ih =>
    cases hv : visit a with
    | none => simpa [collectTargets, collectReplies, List.filterMap, replyDivisor, replyRecord, hv] using ih
    | some r =>
      cases r with
      | inl d => simp [collectTargets, collectReplies, List.filterMap, replyDivisor, hv]
      | inr e =>
        simp only [collectTargets, hv, ih, collectReplies, List.map_cons, List.filterMap,
          replyDivisor, replyRecord]
        cases ((rest.map fun b => (b, visit b)).filterMap replyDivisor).head? <;> rfl

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
