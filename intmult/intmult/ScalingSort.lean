/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.IntegerMultiplication.Code.Filter
import BoundedStages

/-! A stable binary partition on encoded rows, with the consumed tag bit
removed as part of the partition. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot (VisitsAtMost)
open OAI.Computability.NearSquareRoot.Space
open TapeDeck

abbrev TaggedRow (A : Type*) := List Bool × A

variable {A : Type*}

private def peel : List Bool → Bool × List Bool
  | [] => (false, [])
  | bit :: rest => (bit, rest)

private def peelRow (r : TaggedRow A) : Bool × TaggedRow A :=
  ((peel r.1).1, (peel r.1).2, r.2)

private theorem easyPeelRow [Codec A] : Easy (peelRow (A := A)) := by
  have eq : peel = (fun l => l.casesOn (false, []) (fun b rest => (b, rest))) := by
    funext l
    cases l <;> rfl
  have drop : Easy peel := by
    rw [eq]
    exact Easy.listCase (false, []) (Easy.identity : Easy (fun r : Bool × List Bool => r))
  have tag : Easy (fun r : TaggedRow A => peel r.1) := Easy.fst.compose drop
  exact tag.fstCompose.pair (tag.sndCompose.pair Easy.snd)

/-- Read the least significant remaining tag bit and keep order within each
of the two classes. An exhausted tag contributes the bit zero. -/
def radixPass (rows : List (TaggedRow A)) : List (TaggedRow A) :=
  let keyed := rows.map peelRow
  Ribbon.read false keyed ++ Ribbon.read true keyed

private theorem easyRadixPass [Codec A] : Easy (radixPass (A := A)) :=
  let keyed := easyPeelRow.mapping
  ((Ribbon.easyRead false keyed).pair (Ribbon.easyRead true keyed)).compose Easy.append

private theorem read_cons (b : Bool) (r : Bool × TaggedRow A) (l : List (Bool × TaggedRow A)) :
    Ribbon.read b (r :: l) = if r.1 = b then r.2 :: Ribbon.read b l else Ribbon.read b l := by
  by_cases h : r.1 = b <;> simp [Ribbon.read, Ribbon.keep, h]

private theorem size_peelRow [Codec A] (r : TaggedRow A) : size (peelRow r).2 ≤ size r := by
  rcases r with ⟨bits, row⟩
  cases bits with
  | nil => simp [peelRow, peel]
  | cons b rest =>
    simp [peelRow, peel]
    omega

theorem radixPass_size_le [Codec A] (rows : List (TaggedRow A)) :
    size (radixPass rows) ≤ size rows := by
  have sizes : size (Ribbon.read false (rows.map peelRow)) +
      size (Ribbon.read true (rows.map peelRow)) ≤ size rows + 1 := by
    induction rows with
    | nil => simp [Ribbon.read]
    | cons r rows ih =>
      have sizeRow := size_peelRow r
      simp only [List.map_cons, read_cons, size_cons]
      cases (peelRow r).1 <;> simp only [Bool.false_eq_true, Bool.true_eq_false,
        ite_false, ite_true, size_cons] <;> omega
  dsimp [radixPass]
  have sizeAppend := size_append_right (Ribbon.read false (rows.map peelRow))
    (Ribbon.read true (rows.map peelRow))
  omega

private theorem read_eq_filter (b : Bool) (rows : List (TaggedRow A)) :
    Ribbon.read b (rows.map peelRow) =
      (rows.filter (fun r => (peelRow r).1 == b)).map (fun r => (peelRow r).2) := by
  induction rows with
  | nil => rfl
  | cons r rows ih =>
    rw [List.map_cons, read_cons, ih]
    cases h : (peelRow r).1 <;> cases b <;> simp [h]

theorem radixPass_stable (rows : List (TaggedRow A)) :
    radixPass rows = ((rows.filter (fun r => (peel r.1).1 == false)) ++
      (rows.filter (fun r => (peel r.1).1 == true))).map
      (fun r => ((peel r.1).2, r.2)) := by
  simp only [radixPass, read_eq_filter, List.map_append, peelRow]

/-- A single fixed bench command partitions rows of any size. The bounds
include live data and return stack use over every bounded parked deck. -/
theorem radixPass_bounded [Codec A] :
    BoundedTask size size (send : List (TaggedRow A) → Tree) (fun rows => send (radixPass rows)) := by
  apply (BoundedTask.of_time easyRadixPass).bound 1 2
  · simp
  · intro rows
    change size rows + size rows + 1 ≤ 2 * (size rows + 1)
    omega

/-- A unary clock counts the remaining passes. -/
def radixPasses : List Unit → List (TaggedRow A) → List (TaggedRow A)
  | [], rows => rows
  | () :: ticks, rows => radixPasses ticks (radixPass rows)

theorem radixPasses_size_le [Codec A] (ticks : List Unit) (rows : List (TaggedRow A)) :
    size (radixPasses ticks rows) ≤ size rows := by
  induction ticks generalizing rows with
  | nil => exact le_rfl
  | cons tick ticks ih =>
    cases tick
    exact (ih _).trans (radixPass_size_le rows)

theorem untagged_size_le [Codec A] (rows : List (TaggedRow A)) :
    size (rows.map Prod.snd) ≤ size rows := by
  induction rows with
  | nil => exact le_rfl
  | cons row rows ih =>
    simp only [List.map_cons, size_cons, size_prod]
    omega

private def radixLoop (partition : Cmd) : Cmd :=
  splitRoot 1 (fun _ => .pass)
    (splitRoot 1 (fun _ => partition.join (.again 0)) .pass)

/-- A fixed stack command runs every requested pass. It reuses the same
scratch space for each pass and consumes the clock as it goes. -/
theorem radixPasses_bounded [Codec A] :
    BoundedTask
      (fun p : List Unit × List (TaggedRow A) => (size p.2 + 1) * p.1.length + size p.1)
      (fun p => size p.2 + size p.1)
      send (fun p => send (radixPasses p.1 p.2)) := by
  obtain ⟨partition, C, hpass⟩ := radixPass_bounded (A := A)
  let loop := radixLoop partition
  refine ⟨splitRoot 0 (fun _ => .pass) ((move 0 1 2).join (.tie loop)),
    C + 100, fun ⟨ticks, rows⟩ env r base hr => ?_⟩
  let v := size rows
  let w := size ticks
  let depth := (C + 100) * (v + w + 1)
  let cap := base + depth
  let budget := (C + 16) * (v + 1)
  have cv : C * (v + 1) ≤ C * (v + w + 1) := Nat.mul_le_mul_left _ (by omega)
  have depthMany : C * (v + 1) + (w + v + 1) + 42 * w + 2 ≤ depth := by
    dsimp [depth]
    rw [Nat.add_mul, Nat.mul_add 100, Nat.mul_add 100]
    omega
  have one : 1 ≤ depth := by omega
  have hloop : ∀ (t : List Unit) (rs : List (TaggedRow A)), size t ≤ w → size rs ≤ v →
      BoundedFits (loop :: env) loop (pile 1 (send t) (pile 0 (send rs) r))
        (pile 0 (send (radixPasses t rs)) r) (budget * t.length + 5) cap depth := by
    intro t
    induction t with
    | nil =>
      intro rs _ hrs
      have hs : ∀ j, (letters (pile 0 (send rs) r) j).length ≤ base + size rs :=
        pile_add _ _ _ _ hr
      have h := bit_bounded (b := false) (leaf := fun _ => .pass)
        (pair := splitRoot 1 (fun _ => partition.join (.again 0)) .pass)
        (fun j => (pile_add 1 (.atom false) _ _ hs j).trans
        (show base + size rs + 1 ≤ cap by dsimp [cap]; omega)) one
        ((BoundedFits.of_fits (Fits.pass (env := loop :: env) (pile 0 (send rs) r))
          (fun j => by have := hs j; dsimp [cap]; omega) one) :
          BoundedFits (loop :: env) .pass _ _ 1 cap depth)
      simpa [loop, radixLoop, radixPasses] using h
    | cons tick t ih =>
      cases tick
      intro rs ht hrs
      have ht' : size t ≤ w := by
        rw [size_cons] at ht
        omega
      have hrPass := hpass rs (loop :: env) (pile 1 (send t) r)
        (base + size t) (pile_add _ _ _ _ hr)
      have hmul := Nat.mul_le_mul_left C (show size rs + 1 ≤ v + 1 by omega)
      have reserve : C * (size rs + 1) + 1 ≤ depth :=
        (Nat.add_le_add_right hmul 1).trans (by omega)
      rw [pile_comm 0 _ r 1 _ (by decide), pile_comm 0 _ r 1 _ (by decide)] at hrPass
      have htail := (ih (radixPass rs) ht' ((radixPass_size_le rs).trans hrs)).again0
      have capPass : base + size t + C * (size rs + 1) ≤ cap :=
        (Nat.add_le_add (Nat.add_le_add_left ht' base) hmul).trans (by dsimp [cap]; omega)
      have step := (hrPass.mono le_rfl capPass le_rfl).join htail reserve
      have startShort : ∀ j, (letters (pile 1 (.atom false)
          (pile 1 (send t) (pile 0 (send rs) r))) j).length ≤ cap := by
        intro j
        refine (pile_add _ _ _ _ (pile_add _ _ _ _ (pile_add _ _ _ _ hr)) j).trans ?_
        change base + size rs + size t + 1 ≤ cap
        dsimp [cap]
        omega
      have startLong : ∀ j, (letters (pile 1 (send (() :: t))
          (pile 0 (send rs) r)) j).length ≤ cap := by
        intro j
        refine (pile_add _ _ _ _ (pile_add _ _ _ _ hr) j).trans ?_
        change base + size rs + size (() :: t) ≤ cap
        exact (Nat.add_le_add (Nat.add_le_add_left hrs base) ht).trans (by dsimp [cap]; omega)
      have scan := pair_bounded (leaf := fun _ => .pass) startLong one
        (bit_bounded (leaf := fun _ => partition.join (.again 0)) (pair := .pass) startShort one step)
      refine scan.mono ?_ le_rfl le_rfl
      have stepBudget : C * (v + 1) + 11 ≤ budget := by
        dsimp [budget]
        rw [Nat.add_mul, Nat.mul_add 16, Nat.mul_one]
        omega
      have hcharge := (Nat.add_le_add_right hmul 11).trans stepBudget
      simp only [List.length_cons, Nat.mul_add, Nat.mul_one] at hcharge ⊢
      omega
  have setup := fits_move (i := 0) (u := 2) (j := 1) (by decide) (by decide)
    (send ticks) env (pile 0 (send rows) r)
  have ready := (hloop ticks rows le_rfl le_rfl).tie
  have setupB := BoundedFits.of_fits setup (cap := cap) (depth := 42 * w)
    (fun j => by
      have parked := pile_add 0 (send rows) r base hr
      have initial := pile_add 0 (send ticks) (pile 0 (send rows) r) (base + v) parked j
      refine (Nat.add_le_add_right initial (42 * w)).trans ?_
      change base + v + w + 42 * w ≤ cap
      dsimp [cap]
      omega) (by rfl)
  have first := pair_bounded (leaf := fun _ => .pass)
    (fun j => (pile_add 0 (send (ticks, rows)) r base hr j).trans
      (show base + (send (ticks, rows)).count ≤ cap by
        change base + (w + v + 1) ≤ cap
        dsimp [cap]
        omega)) one (setupB.join ready (by omega))
  refine first.mono ?_ le_rfl le_rfl
  change 42 * w + (budget * ticks.length + 5 + 1) + 2 + 4 ≤
    (C + 100) * ((v + 1) * ticks.length + w + 1)
  have runCost : budget * ticks.length ≤ (C + 100) * ((v + 1) * ticks.length) := by
    rw [show budget = (C + 16) * (v + 1) by rfl, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.add_mul C 100 w]
  omega

private def digit (b : Bool) : ℕ := if b then 1 else 0

/-- Numerical value of a tag stored least significant bit first. -/
def radixTag : List Bool → ℕ
  | [] => 0
  | b :: bs => digit b + 2 * radixTag bs

theorem radixTag_lt_pow (bits : List Bool) : radixTag bits < 2 ^ bits.length := by
  induction bits with
  | nil => decide
  | cons bit rest ih =>
    rw [radixTag, List.length_cons, Nat.pow_succ, Nat.mul_comm (2 ^ rest.length) 2]
    cases bit with
    | false =>
      change 0 + 2 * radixTag rest < 2 * 2 ^ rest.length
      omega
    | true =>
      change 1 + 2 * radixTag rest < 2 * 2 ^ rest.length
      omega

theorem radixTag_append (bits rest : List Bool) :
    radixTag (bits ++ rest) = radixTag bits + 2 ^ bits.length * radixTag rest := by
  induction bits with
  | nil => simp [radixTag]
  | cons b bits ih =>
    simp only [List.cons_append, radixTag, ih, List.length_cons, Nat.pow_succ, Nat.mul_add]
    rw [Nat.mul_comm (2 ^ bits.length) 2, Nat.mul_assoc]
    omega

private theorem radixTag_peel (bs : List Bool) :
    radixTag bs % 2 = digit (peel bs).1 ∧ radixTag bs / 2 = radixTag (peel bs).2 := by
  cases bs with
  | nil => decide
  | cons b rest =>
    cases b with
    | false => simp [radixTag, peel, digit]
    | true =>
      simp [radixTag, peel, digit]
      omega

private def radixInvariant (k : ℕ) (rows : List (TaggedRow (ℕ × A))) : Prop :=
  (∀ r ∈ rows, r.2.1 / 2 ^ k = radixTag r.1) ∧
    rows.Pairwise (fun r s => r.2.1 % 2 ^ k ≤ s.2.1 % 2 ^ k)

private theorem radixInvariant_step {k : ℕ} {rows : List (TaggedRow (ℕ × A))}
    (h : radixInvariant k rows) : radixInvariant (k + 1) (radixPass rows) := by
  let bucket (b : Bool) := rows.filter (fun r => (peel r.1).1 == b)
  let drop (r : TaggedRow (ℕ × A)) := ((peel r.1).2, r.2)
  have memBucket (b : Bool) (r : TaggedRow (ℕ × A)) :
      r ∈ bucket b → r ∈ rows ∧ (peel r.1).1 = b := by simp [bucket]
  have remain (r : TaggedRow (ℕ × A)) (hr : r ∈ rows) :
      r.2.1 / 2 ^ (k + 1) = radixTag (drop r).1 := by
    rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul, h.1 r hr, (radixTag_peel r.1).2]
  have key (b : Bool) (r : TaggedRow (ℕ × A)) (hr : r ∈ bucket b) :
      r.2.1 % 2 ^ (k + 1) = r.2.1 % 2 ^ k + 2 ^ k * digit b := by
    obtain ⟨inside, bit⟩ := memBucket b r hr
    rw [Nat.mod_pow_succ, h.1 r inside, (radixTag_peel r.1).1, bit]
  rw [radixInvariant, radixPass_stable]
  change (∀ r ∈ (bucket false ++ bucket true).map drop, _) ∧
    ((bucket false ++ bucket true).map drop).Pairwise _
  constructor
  · intro r hr
    rcases List.mem_map.mp hr with ⟨s, hs, rfl⟩
    rcases List.mem_append.mp hs with h₀ | h₁
    · exact remain s (memBucket false s h₀).1
    · exact remain s (memBucket true s h₁).1
  · rw [List.pairwise_map, List.pairwise_append]
    have ordered (b : Bool) : (bucket b).Pairwise
        (fun r s => r.2.1 % 2 ^ (k + 1) ≤ s.2.1 % 2 ^ (k + 1)) := by
      apply (h.2.filter (fun r => (peel r.1).1 == b)).imp_of_mem
      intro r s hr hs hrs
      rw [key b r hr, key b s hs]
      exact Nat.add_le_add_right hrs _
    refine ⟨ordered false, ordered true, fun r hr s hs => ?_⟩
    change r.2.1 % 2 ^ (k + 1) ≤ s.2.1 % 2 ^ (k + 1)
    rw [key false r hr, key true s hs]
    have small := Nat.mod_lt r.2.1 (Nat.pow_pos (n := k) (by decide : 0 < (2 : ℕ)))
    simp [digit]
    omega

/-- Attach each input tag's value as a ghost field in the payload. -/
def radixKeys (rows : List (TaggedRow A)) : List (TaggedRow (ℕ × A)) :=
  rows.map (fun r => (r.1, radixTag r.1, r.2))

private theorem radixPasses_map_payload {B : Type*} (f : A → B) (ticks : List Unit)
    (rows : List (TaggedRow A)) :
    (radixPasses ticks rows).map (fun r => (r.1, f r.2)) =
      radixPasses ticks (rows.map (fun r => (r.1, f r.2))) := by
  induction ticks generalizing rows with
  | nil => rfl
  | cons tick ticks ih =>
    cases tick
    rw [radixPasses, radixPasses, ih]
    congr 1
    simp [radixPass_stable, List.filter_map, List.map_map, Function.comp_def]

/-- The recorded keys are used only in the proof. Erasing them commutes with
the loop that executes on the actual rows. -/
theorem radixPasses_forget_keys (ticks : List Unit) (rows : List (TaggedRow A)) :
    (radixPasses ticks (radixKeys rows)).map (fun r => (r.1, r.2.2)) =
      radixPasses ticks rows := by
  rw [radixPasses_map_payload]
  simp [radixKeys, List.map_map, Function.comp_def]

private theorem radixInvariant_loop (ticks : List Unit) (k : ℕ)
    (rows : List (TaggedRow (ℕ × A))) (h : radixInvariant k rows) :
    radixInvariant (k + ticks.length) (radixPasses ticks rows) := by
  induction ticks generalizing k rows with
  | nil => simpa [radixPasses] using h
  | cons tick ticks ih =>
    cases tick
    rw [radixPasses, List.length_cons, show k + (ticks.length + 1) = k + 1 + ticks.length by omega]
    exact ih (k + 1) (radixPass rows) (radixInvariant_step h)

private theorem radixPass_payload_perm (rows : List (TaggedRow A)) :
    List.Perm ((radixPass rows).map Prod.snd) (rows.map Prod.snd) := by
  have eq (r : TaggedRow A) : ((peel r.1).1 == true) = !((peel r.1).1 == false) := by
    cases (peel r.1).1 <;> rfl
  simpa [radixPass_stable, List.map_map, Function.comp_def, eq] using
    (List.filter_append_perm (fun r : TaggedRow A => (peel r.1).1 == false) rows).map Prod.snd

theorem radixPasses_payload_perm (ticks : List Unit) (rows : List (TaggedRow A)) :
    List.Perm ((radixPasses ticks rows).map Prod.snd) (rows.map Prod.snd) := by
  induction ticks generalizing rows with
  | nil => exact .rfl
  | cons tick ticks ih =>
    cases tick
    exact (ih (radixPass rows)).trans (radixPass_payload_perm rows)

private theorem radixInvariant_keys (rows : List (TaggedRow A)) :
    radixInvariant 0 (radixKeys rows) := by
  constructor
  · intro p hp
    rcases List.mem_map.mp hp with ⟨q, _, rfl⟩
    simp
  · have trivial (l : List (TaggedRow (ℕ × A))) : l.Pairwise (fun _ _ => True) := by
      induction l <;> simp_all
    exact (trivial _).imp (fun _ => Nat.le_of_eq ((Nat.mod_one _).trans (Nat.mod_one _).symm))

/-- Running the partition loop for enough bits sorts the retained original keys. -/
theorem radixPasses_keys_sorted (ticks : List Unit) (rows : List (TaggedRow A))
    (fits : ∀ r ∈ rows, radixTag r.1 < 2 ^ ticks.length) :
    (radixPasses ticks (radixKeys rows)).Pairwise (fun r s => r.2.1 ≤ s.2.1) := by
  have h := radixInvariant_loop ticks 0 (radixKeys rows) (radixInvariant_keys rows)
  have hs (r : TaggedRow (ℕ × A)) (hr : r ∈ radixPasses ticks (radixKeys rows)) :
      r.2.1 < 2 ^ ticks.length := by
    have inside : r.2 ∈ (radixKeys rows).map Prod.snd :=
      (radixPasses_payload_perm ticks (radixKeys rows)).mem_iff.mp
        (List.mem_map_of_mem hr)
    rcases List.mem_map.mp inside with ⟨p, hp, eq⟩
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    rw [← eq]
    exact fits q hq
  have sorted := h.2
  rw [Nat.zero_add] at sorted
  exact sorted.imp_of_mem (fun hr hs' k =>
    (Nat.mod_eq_of_lt (hs _ hr)) ▸ (Nat.mod_eq_of_lt (hs _ hs')) ▸ k)

/-- Associate each original tag value with the row that carries it. -/
def taggedPayloads (rows : List (TaggedRow A)) : List (ℕ × A) :=
  (radixKeys rows).map Prod.snd

/-- What the source tags must describe in order to produce a specified output list. -/
def indexedPayloads (rows : List A) : List (ℕ × A) := rows.zipIdx.map Prod.swap

private theorem indexedPayloads_get {rows : List A} {p : ℕ × A}
    (h : p ∈ indexedPayloads rows) : rows[p.1]? = some p.2 := by
  rcases List.mem_map.mp h with ⟨⟨a, i⟩, hin, rfl⟩
  exact List.mk_mem_zipIdx_iff_getElem?.mp hin

theorem mem_indexedPayloads {rows : List A} {key : ℕ} {row : A} :
    (key, row) ∈ indexedPayloads rows ↔ rows[key]? = some row := by
  refine ⟨indexedPayloads_get, fun h => ?_⟩
  exact List.mem_map_of_mem (f := Prod.swap) (List.mk_mem_zipIdx_iff_getElem?.mpr h)

/-- A valid collection of tags determines the exact ordered result of the
physical radix passes, including the payload attached to each position. -/
theorem radixPasses_eq_of_indexed (ticks : Tally) (input : List (TaggedRow A)) (rows : List A)
    (perm : List.Perm (taggedPayloads input) (indexedPayloads rows))
    (width : rows.length ≤ 2 ^ ticks.length) :
    (radixPasses ticks input).map Prod.snd = rows := by
  have bounded (r : TaggedRow A) (hr : r ∈ input) : radixTag r.1 < 2 ^ ticks.length := by
    have tagMem : (radixTag r.1, r.2) ∈ taggedPayloads input :=
      List.mem_map_of_mem (List.mem_map_of_mem hr)
    have item := indexedPayloads_get (perm.mem_iff.mp tagMem)
    apply Nat.lt_of_lt_of_le _ width
    exact (List.getElem?_eq_some_iff.mp item).choose
  let output := radixPasses ticks (radixKeys input)
  have equivalent : List.Perm (output.map Prod.snd) (indexedPayloads rows) :=
    (radixPasses_payload_perm ticks (radixKeys input)).trans perm
  have ordered : (output.map Prod.snd).Pairwise (fun (p q : ℕ × A) => p.1 ≤ q.1) :=
    List.pairwise_map.mpr (radixPasses_keys_sorted ticks input bounded)
  have canonical : (indexedPayloads rows).Pairwise (fun (p q : ℕ × A) => p.1 ≤ q.1) := by
    rw [indexedPayloads, List.pairwise_map, List.pairwise_iff_getElem]
    intro j k hj hk lt
    simp only [Prod.swap, List.getElem_zipIdx]
    omega
  have result := List.Perm.eq_of_pairwise (le := fun (p q : ℕ × A) => p.1 ≤ q.1)
    (fun p q hp hq pq qp => by
      have key := Nat.le_antisymm pq qp
      have left := indexedPayloads_get (equivalent.mem_iff.mp hp)
      have right := indexedPayloads_get hq
      rw [key, right] at left
      exact Prod.ext key (Option.some.inj left.symm)) ordered canonical equivalent
  rw [← radixPasses_forget_keys]
  change (output.map (fun r => (r.1, r.2.2))).map Prod.snd = rows
  rw [List.map_map, show Prod.snd ∘ (fun (r : TaggedRow (ℕ × A)) => (r.1, r.2.2)) = Prod.snd ∘ Prod.snd from rfl,
    ← List.map_map, result]
  simpa only [indexedPayloads, List.map_map, Function.comp_def, Prod.swap] using List.zipIdx_map_fst 0 rows

/-- Release the loop as a single finite deterministic multitape machine.
The time includes loading conventions and copying the entire encoded output. -/
theorem radixPasses_tape {B : Type} [Codec B] :
    ∃ (X Q I : Type) (_ : Finite X) (_ : Finite Q) (_ : Finite I)
      (sym : Ltr → X) (blank : X) (inp out : I) (start : Q) (machine : TM.Rule X Q I)
      (C K : ℕ),
      Function.Injective sym ∧ (∀ a, sym a ≠ blank) ∧ inp ≠ out ∧
      ∀ (ticks : List Unit) (rows : List (TaggedRow B)),
        let input := (send (ticks, rows)).spell
        let output := (send (radixPasses ticks rows)).spell
        ∃ (load : I → TM.Tape X) (done : TM.Config X Q I) (time : ℕ),
          load inp = TM.Tape.loaded blank (input.map sym) ∧
          (∀ i, i ≠ inp → load i = TM.Tape.loaded blank []) ∧
          Trace (TM.advance machine) ⟨start, load⟩ time done ∧ TM.advance machine done = none ∧
          TM.whole blank (output.map sym) (done.tape out) ∧
          time ≤ (2 * C + 1) * ((size rows + 1) * (ticks.length + 1) + size ticks + 1) ∧
          VisitsAtMost machine ⟨start, load⟩ time (K * (4 * (C * (size rows + size ticks + 1)) + 5)) := by
  obtain ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K, inject, separate,
    distinct, execute⟩ := releaseBoundedTask (radixPasses_bounded (A := B))
  refine ⟨X, Q, I, fX, fQ, fI, sym, blank, inp, out, start, machine, C, K,
    inject, separate, distinct, fun ticks rows => ?_⟩
  obtain ⟨load, done, n, loaded, blanked, execution, stopped, written, timeBound, visits⟩ :=
    execute (ticks, rows)
  refine ⟨load, done, n, loaded, blanked, execution, stopped, written, ?_, visits⟩
  have outSize := radixPasses_size_le ticks rows
  change n ≤ 2 * (C * ((size rows + 1) * ticks.length + size ticks + 1)) + 1 +
    size (radixPasses ticks rows) at timeBound
  simp only [Nat.mul_add, Nat.mul_one, Nat.add_mul, Nat.one_mul, Nat.mul_assoc] at timeBound ⊢
  omega

#print axioms radixPass_size_le
#print axioms radixPass_stable
#print axioms radixPass_bounded
#print axioms radixPasses_bounded
#print axioms radixPasses_payload_perm
#print axioms radixPasses_keys_sorted
#print axioms radixPasses_forget_keys
#print axioms radixPasses_eq_of_indexed
#print axioms radixPasses_tape

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
