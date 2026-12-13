/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartSchedule

namespace AdaptiveTape.InterchangeNativeChartRegroup

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication.Loom
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeFrameExec
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeChartLayout

/-- Broadcast a common header by copying it once per matrix, with cost
linear in the original stream and the actual header copies. -/
theorem chartHeaderCopies_bounded {H A : Type} [Codec H] [Codec A] (zero : H) (dummy : A) :
    let I := H × List A
    let budget (p : I) := size p + (p.2.length + 1) * (size p.1 + 1)
    BoundedTask budget budget (send : I → Tree)
      (fun p => send (p.2.map (fun row => (p.1, row)))) := by
  let I := H × List A
  let budget (p : I) := size p + (p.2.length + 1) * (size p.1 + 1)
  let packed (p : I) := (List.replicate p.2.length p.1, p.2)
  have prepare : Easy (fun p : I => ((ruler p.2, p.1), p.2)) := by fun_prop
  have repeatHeader := (generate.on (fun p : I => (ruler p.2, p.1))).left (fun p => send p.2)
  have emit : Task (fun p : I => size p + (p.2.length + 1) * size p.1)
      send (fun p => send (packed p)) := by
    refine (Task.compose prepare repeatHeader).conform ?_ (fun _ => rfl) ?_
    · intro p; rw [ruler_length]
    · intro p
      change send (List.replicate (ruler p.2).length p.1, p.2) = send (packed p)
      rw [ruler_length]
  let join (p : List H × List A) := (cutLists (ruler p.2, zipSafe zero dummy p)).1
  have joinEasy : Easy join := (easy_cut (Easy.snd.ruler.pair (Easy.zipSafe zero dummy))).fstCompose
  have joined (p : I) : join (packed p) = p.2.map (fun row => (p.1, row)) := by
    have len : (packed p).1.length = p.2.length := List.length_replicate
    have keep : ((packed p).1.zip p.2).length = p.2.length := by simp [len]
    have zipCopies (h : H) (rows : List A) :
        (List.replicate rows.length h).zip rows = rows.map (fun row => (h, row)) := by
      induction rows with
      | nil => rfl
      | cons row rows ih => simp [List.replicate_succ, ih]
    change (cutLists (ruler p.2, zipSafe zero dummy (packed p))).1 = _
    simp only [cutLists, ruler_length, zipSafe]
    rw [List.zip_append len, ← keep, List.take_left]
    exact zipCopies _ _
  obtain ⟨C, produced⟩ := emit.sizeBound
  have run := emit.compose ((joinEasy.on packed).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (joined p)))
  refine (BoundedTask.of_time run).bound (C + 3) (C + 4) ?_ ?_
  all_goals
    intro p
    have paid : size p + (p.2.length + 1) * size p.1 ≤ budget p := by
      dsimp [budget]
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have resident := (produced p).trans (Nat.add_le_add_left (Nat.mul_le_mul_left C (Nat.add_le_add_right paid 1)) _)
    change size (packed p) ≤ size p + C * (budget p + 1) at resident
    have small : size p ≤ budget p := by dsimp [budget]; omega
    first
    | change size p + (p.2.length + 1) * size p.1 + size (packed p) + 1 ≤ (C + 3) * (budget p + 1)
      rw [Nat.add_mul C]
      omega
    | change size p + (size p + (p.2.length + 1) * size p.1 + size (packed p)) + 1 ≤ (C + 4) * (budget p + 1)
      rw [Nat.add_mul C]
      omega

abbrev CompleteCharts (A : Type) := {p : OrdinalChartHeader × List (List (List A)) //
  ∀ rows ∈ p.2, rows.length = 2 ^ p.1.1.length}

def completeChartBudget {A : Type} [Codec A] (p : CompleteCharts A) : ℕ :=
  size p.val + (p.val.2.length + 1) * (size p.val.1 + 1) +
    size (p.val.2.map (fun r => (p.val.1,r))) +
    size (p.val.2.map (fun r => prepareOrdinalRows (p.val.1,r))) +
    (p.val.2.map (fun r => size (p.val.1,r) + rowInputBudget Prod.fst p.val.1)).sum

private theorem sumIndexed {A : Type} (f : A → ℕ) (l : List A) :
    (∑ j ∈ Finset.range l.length, (l[j]?.map f).getD 0) = (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rw [ih]
    omega

/-- Prepare each complete spectator matrix with the common ordinal header.
The row label is restarted for each spectator, not for the whole flat bank. -/
theorem prepareCompleteCharts_task {A : Type} [Codec A] :
    BoundedTask (completeChartBudget (A := A)) completeChartBudget
      (fun p => send p.val)
      (fun p => send (p.val.2.map (fun rows => prepareOrdinalRows (p.val.1, rows)))) := by
  let I := CompleteCharts A
  let P := {p : OrdinalChartBank A // p.2.length = 2 ^ p.1.1.length}
  let rows (p : I) : List P := p.val.2.attach.map (fun r => ⟨(p.val.1, r.val), p.property _ r.property⟩)
  let encode (p : P) := p.val
  let out (p : P) := prepareOrdinalRows p.val
  let cost (p : P) := size p.val + rowInputBudget Prod.fst p.val.1
  let W (p : I) := ((rows p).map cost).sum
  have room : ∀ p r, r ∈ rows p → cost r ≤ W p := by
    intro p r hr
    exact List.single_le_sum (fun _ _ => Nat.zero_le _) (cost r) (List.mem_map_of_mem hr)
  have run := boundedRowMapEncoded rows encode out cost cost W
    ((prepareOrdinalRows_bounded (A := A)).on (fun p : (i : I) × Fin (rows i).length => (rows p.1)[p.2.val])) room
  have hf := (chartHeaderCopies_bounded (([], [], []) : OrdinalChartHeader) ([] : List (List A))).on
    (fun p : I => p.val)
  have inputEq (p : I) : p.val.2.map (fun r => (p.val.1,r)) = (rows p).map encode := by
    simp [rows, encode, List.map_map]
  have outputEq (p : I) : (rows p).map out = p.val.2.map (fun r => prepareOrdinalRows (p.val.1,r)) := by
    simp [rows, out, List.map_map]
  have setup := hf.conform
    (output' := fun p => send ((rows p).map encode)) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun p => congrArg send (inputEq p))
  have all := (setup.compose run).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := fun p => send (p.val.2.map (fun r => prepareOrdinalRows (p.val.1,r))))
    (fun p => congrArg send (outputEq p))
  have sumEq (p : I) : W p =
      (p.val.2.map (fun r => size (p.val.1,r) + rowInputBudget Prod.fst p.val.1)).sum := by
    simp [W, rows, cost, List.map_map]
  refine all.mono ?_ ?_
  · intro p
    change size p.val + (p.val.2.length + 1) * (size p.val.1 + 1) +
      (size ((rows p).map encode) + size ((rows p).map out) +
      (∑ j ∈ Finset.range (rows p).length, (((rows p)[j]?).map cost).getD 0)) ≤ _
    rw [sumIndexed, ← inputEq, outputEq]
    change _ + (_ + _ + W p) ≤ _
    rw [sumEq]
    unfold completeChartBudget
    omega
  · intro p
    change max (size p.val + (p.val.2.length + 1) * (size p.val.1 + 1))
      (size ((rows p).map encode) + size ((rows p).map out) + W p) ≤ _
    rw [← inputEq, outputEq, sumEq]
    unfold completeChartBudget
    exact max_le (by omega) (by omega)

/-- Dense spectator charts pay for preparation linearly in their encoded
matrix volume, with only a common header-dependent factor. -/
theorem completeChartBudget_le {A : Type} [Codec A] (p : CompleteCharts A)
    (shape : ℕ) (header : size p.val.1 + 1 ≤ shape * (p.val.1.2.1.length + 1))
    (dense : ∀ rows ∈ p.val.2, ∀ row ∈ rows, 2 ^ p.val.1.2.1.length ≤ row.length) :
    completeChartBudget p ≤ (8 * shape + 9) * size p.val.2 + 2 * (size p.val.1 + 1) := by
  let h := p.val.1
  let K := 2 * shape + 1
  have aux (ls : List (List (List A)))
      (count : ∀ rows ∈ ls, rows.length = 2 ^ h.1.length)
      (full : ∀ rows ∈ ls, ∀ row ∈ rows, 2 ^ h.2.1.length ≤ row.length) :
      (ls.length * (size h + 1) + size (ls.map (fun r => (h,r))) +
        size (ls.map (fun r => prepareOrdinalRows (h,r))) +
        (ls.map (fun r => size (h,r) + rowInputBudget Prod.fst h)).sum) ≤
        (4 * K + 4) * size ls := by
    induction ls with
    | nil => simp only [List.length_nil, Nat.zero_mul, List.map_nil, List.sum_nil, Nat.add_zero, Nat.zero_add, size_nil]; omega
    | cons r rs ih =>
      have c := ordinalChartBank_preparation_le (h,r) shape header (count r (by simp)) (full r (by simp))
      have out := prepareOrdinalRows_size_le (h,r) shape header (full r (by simp))
      have tail := ih (fun r hr => count r (List.mem_cons_of_mem _ hr))
        (fun r hr => full r (List.mem_cons_of_mem _ hr))
      change size (h,r) + rowInputBudget Prod.fst h ≤ K * size r at c
      change size (prepareOrdinalRows (h,r)) ≤ K * size r at out
      have head : size h + 1 ≤ K * size r := by
        change size h + size r + 1 + rowInputBudget Prod.fst h ≤ K * size r at c
        omega
      simp only [List.length_cons, List.map_cons, size_cons, List.sum_cons, Nat.succ_mul (rs.length)]
      rw [show (4 * K + 4) * (size r + size rs + 1) =
        (4 * K + 4) * size rs + 4 * (K * size r) + 4 * size r + (4 * K + 4) by ring]
      omega
  have bound := aux p.val.2 p.property dense
  unfold completeChartBudget
  have sz : size p.val = size h + size p.val.2 + 1 := rfl
  rw [sz, Nat.succ_mul]
  change _ ≤ (4 * (2 * shape + 1) + 4) * size p.val.2 at bound
  dsimp only [h] at bound ⊢
  rw [show 4 * (2 * shape + 1) + 4 = 8 * shape + 8 by omega] at bound
  have m : (8 * shape + 9) * size p.val.2 = (8 * shape + 8) * size p.val.2 + size p.val.2 := by ring
  rw [m]
  omega

open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.MultiplierWorkDraft

/-- Each spectator matrix of the actual transposed bank is complete. -/
noncomputable def nativeCompleteCharts (sched : List (ChartFraction × Tally)) (s : Slice) :
    CompleteCharts (List Tally) :=
  ⟨(chartHeader sched s, nativeChartMatrices s), by
    intro rows hr
    obtain ⟨key, rfl⟩ := (Series.elements (spectator s) (chartRows s (nativeResidues s)) rows).mp hr
    exact keyBank_complete sched s (nativeResidues s) key⟩

set_option maxHeartbeats 500000 in
/-- Physical ordinal preparation on every actual spectator matrix, once a
common coefficient schedule has been attached. -/
theorem nativePrepareCharts_task {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → List (ChartFraction × Tally)) :
    let budget (i : WidePacket cutoff) := completeChartBudget (nativeCompleteCharts (sched i) (G.slot i)) +
      (Tree.fork (G.regime.header i) (G.childHeader i)).count
    BoundedTask budget budget
      (fun i => Tree.fork (.fork (G.regime.header i) (G.childHeader i))
        (send (chartHeader (sched i) (G.slot i), nativeChartMatrices (G.slot i))))
      (fun i => Tree.fork (.fork (G.regime.header i) (G.childHeader i))
        (send ((spectator (G.slot i)).tab (fun key => prepareOrdinalRows
           (keyBank (sched i) (G.slot i) (nativeResidues (G.slot i)) key))))) := by
  have h := prepareCompleteCharts_task (A := List Tally)
  have run := (h.on (fun i => nativeCompleteCharts (sched i) (G.slot i))).right
    (fun i => Tree.fork (G.regime.header i) (G.childHeader i))
  refine run.conform (fun i => Nat.add_comm _ _) (fun _ => rfl) (fun _ => rfl) ?_
  intro i
  change Tree.fork _ (send ((nativeChartMatrices (G.slot i)).map
    (fun rows => prepareOrdinalRows (chartHeader (sched i) (G.slot i), rows)))) = _
  rw [nativeChartMatrices, Series.map_tab]
  rfl

open OAI.Computability.NearSquareRoot.InterchangeBeadConvert

private theorem nativeResidues_size_le (s : Slice) (x : PacketAddress s.child) :
    size (nativeResidues s x) ≤ 4 * s.child.w + 1 := by
  have aux (bits : List Bool) : size (bits.map bitTally) ≤ 4 * bits.length + 1 := by
    induction bits with
    | nil => simp
    | cons b rest ih =>
      have hb : size (bitTally b) ≤ 3 := by cases b <;> decide
      simp only [List.map_cons, size_cons, List.length_cons]
      omega
  unfold nativeResidues
  simpa only [s.child.exactWidth] using aux (s.child.bits x)

private theorem tab_size_le {X A : Type} [Codec A] (s : Series X) (f : X → A) (n : ℕ)
    (h : ∀ x, size (f x) ≤ n) : size (s.tab f) ≤ s.count * (n+1) + 1 := by
  have bound := stripe_size s (fun x => send (f x)) n h
  rw [stripe_eq'] at bound
  exact bound

/-- Materializing the two levels of chart delimiters costs at most a constant
multiple of the original live packet volume. -/
theorem nativeChartMatrices_size_le (s : Slice) :
    size (nativeChartMatrices s) ≤ 8 * (s.child.rows.count * (s.child.w+1) + 1) := by
  let H := 2 ^ s.width
  have hp : 1 ≤ H := Nat.two_pow_pos _
  have row (key : SlotKey s) (l : Wing s) :
      size (chartEntry s (nativeResidues s) key l) ≤ H * (4*s.child.w+2)+1 := by
    unfold chartEntry
    have h := tab_size_le (OAI.Computability.IntegerMultiplication.Adic.line 2 s.width)
      (fun r => nativeResidues s (chartAddress s (key,(l,r)))) (4*s.child.w+1)
      (fun r => nativeResidues_size_le s _)
    rw [line_count] at h
    exact h
  have matrix (key : SlotKey s) :
      size (chartRows s (nativeResidues s) key) ≤ H * (H * (4*s.child.w+2)+2)+1 := by
    unfold chartRows
    have h := tab_size_le (OAI.Computability.IntegerMultiplication.Adic.line 2 s.width)
      (chartEntry s (nativeResidues s) key) (H * (4*s.child.w+2)+1) (row key)
    rw [line_count] at h
    exact h
  have bound := tab_size_le (spectator s) (chartRows s (nativeResidues s))
    (H * (H * (4*s.child.w+2)+2)+1) matrix
  have inner : H * (H * (4*s.child.w+2)+2)+2 ≤ H*H*(8*(s.child.w+1)) := by
    have hh : H ≤ H*H := Nat.le_mul_of_pos_right _ hp
    have hh' : 1 ≤ H*H := Nat.mul_pos hp hp
    nlinarith
  unfold nativeChartMatrices
  refine bound.trans ?_
  have h := Nat.mul_le_mul_left (spectator s).count inner
  rw [slotChart_factor]
  change _ ≤ 8 * ((spectator s).count * (H*H) * (s.child.w+1) + 1)
  calc
    _ ≤ (spectator s).count * (H*H*(8*(s.child.w+1))) + 1 := Nat.add_le_add_right h 1
    _ ≤ _ := by ring_nf; omega

/-- The preparation budget on the real packet is linear in the live record
volume, with the explicit coefficient-header factor. -/
theorem nativeCompleteChartBudget_le (sched : List (ChartFraction × Tally)) (s : Slice) :
    completeChartBudget (nativeCompleteCharts sched s) ≤
      (8 * (size (chartHeader sched s) + 1) + 9) *
        (8 * (s.child.rows.count * (s.child.w+1) + 1)) + 2 * (size (chartHeader sched s)+1) := by
  let p := nativeCompleteCharts sched s
  let shape := size (chartHeader sched s) + 1
  have header : size p.val.1 + 1 ≤ shape * (p.val.1.2.1.length + 1) := by
    change shape ≤ shape * ((chartHeader sched s).2.1.length + 1)
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  have dense : ∀ rows ∈ p.val.2, ∀ row ∈ rows, 2 ^ p.val.1.2.1.length ≤ row.length := by
    intro rows hr row hm
    obtain ⟨key, rfl⟩ := (Series.elements (spectator s) (chartRows s (nativeResidues s)) rows).mp hr
    exact keyBank_dense sched s (nativeResidues s) key row hm
  have h := completeChartBudget_le p shape header dense
  exact h.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (nativeChartMatrices_size_le s)) _)

/-- Execute the nested segmentation with a linear bound in the stream and
actual row-schedule copies, instead of a polynomial in total input size. -/
theorem segmentMatrices_bounded {A : Type} [Codec A] :
    let I := MatrixSchedule × List A
    let mid (p : I) := (p.1.2, (Piecework.segment p.1.1 p.2).1)
    let budget (p : I) := size p + size (mid p) +
      ((mid p).2.length + 1) * (size (mid p).1 + 1) +
      size ((mid p).2.map (fun r => ((mid p).1,r)))
    BoundedTask budget budget (send : I → Tree) (fun p => send (segmentMatrices p)) := by
  intro I mid budget
  have cut : Easy (fun q : List Tally × List A => (Piecework.segment q.1 q.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  have prep : Easy (fun p : I => (p.1.1, p.2)) := by fun_prop
  have second : Easy (fun p : I => p.1.2) := by fun_prop
  have first : Easy mid := second.pair (prep.compose cut)
  have fan := (chartHeaderCopies_bounded ([] : List Tally) ([] : List A)).on mid
  have finish := BoundedTask.of_time (cut.mapping.on (fun p : I =>
    (mid p).2.map (fun r => ((mid p).1,r))))
  have run := ((BoundedTask.of_time first).compose fan).compose finish
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := fun p => send (segmentMatrices p)) (fun p => ?_)).bound 1 2 ?_ ?_
  · unfold segmentMatrices polyPush
    simp [mid, List.map_map, Function.comp_def]
  · intro p
    dsimp only [budget]
    omega
  · intro p
    change max (max (size p + size p) (size (mid p) +
      ((mid p).2.length + 1) * (size (mid p).1 + 1)))
      (size ((mid p).2.map (fun r => ((mid p).1,r))) +
        size ((mid p).2.map (fun r => ((mid p).1,r)))) + 1 ≤ 2 * (budget p + 1)
    dsimp only [budget]
    omega

/-- The unary matrix schedules themselves occupy only linear live-bank volume. -/
theorem nativeMatrixSchedule_size_le (s : Slice) (positive : 0 < (spectator s).count) :
    size (matrixSchedule (room s.before) (room s.gap) (room s.suffix) s.width) ≤
      11 * (s.child.rows.count + 1) := by
  have rep (n k : ℕ) : size (List.replicate n (tally k)) = n * (2*k+2)+1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, size_cons, ih, size_tally, tally_length, Nat.succ_mul n]; omega
  let H := 2 ^ s.width
  let P := (spectator s).count
  have hp : 1 ≤ H := Nat.two_pow_pos _
  have hpp : 1 ≤ P := positive
  unfold matrixSchedule
  rw [← spectator_count, size_prod]
  simp only [rep]
  rw [slotChart_factor]
  change P * (2*(H*H)+2)+1 + (H*(2*H+2)+1)+1 ≤ 11*(P*(H*H)+1)
  have h1 : P ≤ P*(H*H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hp)
  have h2 : H ≤ H*H := Nat.le_mul_of_pos_right _ hp
  have h3 : H*H ≤ P*(H*H) := Nat.le_mul_of_pos_left _ hpp
  nlinarith

private theorem flatten_size_le {A : Type} [Codec A] (xs : List (List A)) :
    size xs.flatten ≤ size xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h := size_append_right x xs.flatten
    simp only [List.flatten_cons, size_cons]
    omega

private theorem map_flatten_size_le {A : Type} [Codec A] (xs : List (List (List A))) :
    size (xs.map List.flatten) ≤ size xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, size_cons]
    have h := flatten_size_le x
    omega

/-- The explicit nested segmentation budget is linear in live packet volume,
including all spectator copies of the inner row schedule. -/
theorem nativeSegmentBudget_le (s : Slice) (positive : 0 < (spectator s).count) :
    let p := (matrixSchedule (room s.before) (room s.gap) (room s.suffix) s.width,
      (chart s).tab (fun x => nativeResidues s (chartAddress s x)))
    let mid := (p.1.2, (Piecework.segment p.1.1 p.2).1)
    size p + size mid + (mid.2.length+1)*(size mid.1+1) +
      size (mid.2.map (fun r => (mid.1,r))) ≤ 80*(s.child.rows.count*(s.child.w+1)+1) := by
  intro p mid
  let N := s.child.rows.count
  let V := N*(s.child.w+1)+1
  let H := 2 ^ s.width
  let P := (spectator s).count
  have hN : N = P*(H*H) := slotChart_factor s
  have hp : 1 ≤ H := Nat.two_pow_pos _
  have hpp : 1 ≤ P := positive
  have hPN : P ≤ N := hN ▸ Nat.le_mul_of_pos_right P (Nat.mul_pos hp hp)
  have hV : N+1 ≤ V := Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) 1
  have schedule := nativeMatrixSchedule_size_le s positive
  change size p.1 ≤ 11*(N+1) at schedule
  have matrices := nativeChartMatrices_size_le s
  let ls := (nativeChartMatrices s).map List.flatten
  have lsize : size ls ≤ 8*V := (map_flatten_size_le _).trans matrices
  have flat : p.2 = ls.flatten := by
    change (chart s).tab (fun x => nativeResidues s (chartAddress s x)) = _
    rw [chart_tab]
    have he : ls = (spectator s).tab (fun key => (chartRows s (nativeResidues s) key).flatten) :=
      Series.map_tab _ _ _
    rw [he]
  have flatSize : size p.2 ≤ 8*V := flat ▸ (flatten_size_le ls).trans lsize
  have split : mid.2 = ls := by
    change (Piecework.segment (matrixSchedule _ _ _ _).1 p.2).1 = _
    unfold p matrixSchedule
    rw [← spectator_count, nativeChartMatrices_segment]
  have midSize : size mid.2 ≤ 8*V := split ▸ lsize
  have len : mid.2.length = P := by
    rw [split]
    simp only [ls, List.length_map, nativeChartMatrices, Series.card, P]
  have rep (n k : ℕ) : size (List.replicate n (tally k)) = n*(2*k+2)+1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ, size_cons, ih, size_tally, tally_length, Nat.succ_mul n]; omega
  have inner : size mid.1 = H*(2*H+2)+1 := rep _ _
  have cp : (mid.2.length+1)*(size mid.1+1) ≤ 12*(N+1) := by
    rw [len, inner, hN]
    have hh : H ≤ H*H := Nat.le_mul_of_pos_right _ hp
    have a : H*H ≤ P*(H*H) := Nat.le_mul_of_pos_left _ hpp
    have b : P*H ≤ P*(H*H) := Nat.mul_le_mul_left _ hh
    have c : P ≤ P*(H*H) := Nat.le_mul_of_pos_right _ (Nat.mul_pos hp hp)
    nlinarith
  have fan (h : List Tally) (rows : List (List (List Tally))) :
      size (rows.map (fun r => (h,r))) = size rows + rows.length*(size h+1) := by
    induction rows with
    | nil => simp
    | cons r rs ih => simp only [List.map_cons, size_cons, size_prod, ih, List.length_cons, Nat.succ_mul rs.length]; omega
  have cost : mid.2.length*(size mid.1+1) ≤ 12*(N+1) :=
    (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans cp
  have eqp : size p = size p.1 + size p.2 + 1 := rfl
  have eqmid : size mid = size mid.1 + size mid.2 + 1 := rfl
  rw [eqp, eqmid, fan]
  change _ ≤ 80*V
  have head : size mid.1 ≤ size p.1 := by
    change size p.1.2 ≤ size p.1
    rw [size_prod]; omega
  omega

/-- The physical segmentation, with the uniform linear budget on actual
native packet slices. -/
theorem nativeSegmentTask :
    let I := {s : Slice // 0 < (spectator s).count}
    let V (s : I) := s.val.child.rows.count * (s.val.child.w+1)+1
    BoundedTask V V
      (fun s => send (matrixSchedule (room s.val.before) (room s.val.gap) (room s.val.suffix) s.val.width,
        (chart s.val).tab (fun x => nativeResidues s.val (chartAddress s.val x))))
      (fun s => send (nativeChartMatrices s.val)) := by
  intro I V
  let input (s : I) := (matrixSchedule (room s.val.before) (room s.val.gap) (room s.val.suffix) s.val.width,
    (chart s.val).tab (fun x => nativeResidues s.val (chartAddress s.val x)))
  have run := (segmentMatrices_bounded (A := List Tally)).on input
  have run' := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := fun s => send (nativeChartMatrices s.val))
    (fun s => congrArg send (segmentMatrices_native s.val))
  refine run'.bound 80 80 ?_ ?_
  all_goals
    intro s
    have h := nativeSegmentBudget_le s.val s.property
    dsimp only [input] at ⊢
    dsimp only at h ⊢
    change _ ≤ 80 * V s at h
    omega

/-- Charge the physical prefix preparation for the input, the segmented
blocks, the generated inner schedule, and its actual copies. -/
def prefixPrepBudget {A : Type} [Codec A] (p : PrefixTransposeInput A) : ℕ :=
  let blocks := (Piecework.segment p.2.1 p.2.2).1
  let inner := List.replicate p.1.2.2.length p.1.2.1
  10 * (size p + size blocks + size inner +
    (blocks.length+1)*(size (p.1.1,inner)+1) + 1)

/-- Generate the common inner row schedule just once, then broadcast it
along the physical prefix blocks. -/
theorem prepPrefixTranspose_bounded {A : Type} [Codec A] :
    BoundedTask (prefixPrepBudget (A := A)) prefixPrepBudget send (send ∘ prepPrefixTranspose) := by
  let I := PrefixTransposeInput A
  let mid (p : I) := (p.1, (Piecework.segment p.2.1 p.2.2).1)
  have split : Easy (fun p : I => (Piecework.segment p.2.1 p.2.2).1) :=
    (Piecework.easySegment (by fun_prop) (by fun_prop)).fstCompose
  have first : Easy mid := Easy.fst.pair split
  have arrange : Easy (fun p : (Tally × (Tally × Tally)) × List (List A) =>
    ((p.1.2.2,p.1.2.1),(p.1.1,p.2))) := by fun_prop
  let inner (p : I) := List.replicate p.1.2.2.length p.1.2.1
  have emit := (BoundedTask.of_time ((generate (X := Tally)).on
    (fun p : I => (p.1.2.2,p.1.2.1)))).left (fun p => send (p.1.1,(mid p).2))
  have swap : Easy (fun p : List Tally × (Tally × List (List A)) => ((p.2.1,p.1),p.2.2)) := by fun_prop
  let packed (p : I) := ((p.1.1,inner p),(mid p).2)
  have fan := (chartHeaderCopies_bounded (([],[]) : Tally × List Tally) ([] : List A)).on packed
  have cut : Easy (fun q : (Tally × List Tally) × List A =>
    (q.1.1,(Piecework.segment q.1.2 q.2).1)) :=
    (by
      have a : Easy (fun q : (Tally × List Tally) × List A => q.1.1) := by fun_prop
      exact a.pair ((Piecework.easySegment (by fun_prop) (by fun_prop)).fstCompose))
  have finish := BoundedTask.of_time (cut.mapping.on (fun p : I =>
    (packed p).2.map (fun r => ((packed p).1,r))))
  have a := (BoundedTask.of_time first).compose (BoundedTask.of_time (arrange.on mid))
  have b := emit.compose (BoundedTask.of_time (swap.on (fun p : I => (inner p,p.1.1,(mid p).2))))
  have run := ((a.compose b).compose fan).compose finish
  have run' := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := send ∘ prepPrefixTranspose) (fun p => by
      simp [prepPrefixTranspose, polyPush, packed, inner, mid, fill_eq, List.map_map, Function.comp_def])
  refine run'.mono ?_ ?_
  all_goals
    intro p
    have rep (n : ℕ) (t : Tally) : size (List.replicate n t) = n*(size t+1)+1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul n]; omega
    have fanSize (h : Tally × List Tally) (rs : List (List A)) :
        size (rs.map (fun r => (h,r))) = size rs + rs.length*(size h+1) := by
      induction rs with
      | nil => simp
      | cons r rs ih => simp only [List.map_cons,size_cons,size_prod,ih,List.length_cons,Nat.succ_mul rs.length]; omega
    have cs {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    simp only [prefixPrepBudget, packed, mid, inner, Tree.count, cs, sp, fanSize, size_prod, rep, max_le_iff]
    repeat' apply And.intro
    all_goals (ring_nf; omega)

open UniformBlock

/-- The cost of prefix preparation is linear in the live flat stream when
there is at least one prefix, including replication of the inner schedule. -/
theorem prefixPrepBudget_le {A : Type} [Codec A] (p : PrefixInput A) (pos : 0 < p.val.1) :
    prefixPrepBudget (prefixInput p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2) ≤
      400 * (size p.val.2.2.2 + 1) := by
  let P := p.val.1
  let w := p.val.2.1
  let R := p.val.2.2.1
  let H := 2 ^ w
  let flat := p.val.2.2.2
  let N := P*(H*R)
  have len : flat.length = N := p.property.2
  have hp : 1 ≤ P := pos
  have hr : 1 ≤ R := p.property.1
  have hh : 1 ≤ H := Nat.two_pow_pos _
  have hw : w+1 ≤ H := Nat.lt_two_pow_self
  have hHR : 1 ≤ H*R := Nat.mul_pos hh hr
  have hN : H*R ≤ N := Nat.le_mul_of_pos_left _ hp
  have hP : P ≤ N := Nat.le_mul_of_pos_right _ hHR
  have hH : H ≤ H*R := Nat.le_mul_of_pos_right _ hr
  have hR : R ≤ H*R := Nat.le_mul_of_pos_left _ hh
  have hPH : P*H ≤ N := by unfold N; exact Nat.mul_le_mul_left _ hH
  have hPw : P*w ≤ N := (Nat.mul_le_mul_left P (by omega : w ≤ H)).trans hPH
  have pay : N ≤ size flat := by rw [← len]; exact (duration flat).le
  have sizeBlock (xs : List (List A)) : size xs = size xs.flatten + 2*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h := size_append_right x xs.flatten
      simp only [List.flatten_cons, List.length_cons,size_cons]
      omega
  have sb : size (blocks (H*R) P flat) = size flat + 2*P := by
    rw [sizeBlock, blocks_flatten len, blocks_length]
  have rep (n k : ℕ) : size (List.replicate n (tally k)) = n*(2*k+2)+1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,size_cons,ih,size_tally,tally_length,Nat.succ_mul n]; omega
  change prefixPrepBudget (prefixInput P w R flat) ≤ _
  unfold prefixPrepBudget prefixInput prefixSchedule
  have seg : Piecework.segment (List.replicate P (tally (2^w*R))) flat = (blocks (H*R) P flat,[]) := segment_blocks len
  simp only [seg, tally_length, blocks_length, size_prod, size_tally, rep, sb]
  have hPN : P*(H*R) = N := rfl
  have c : (P+1)*(2*w+1+(H*(2*R+2)+1)+1+1) ≤ 20*N := by
    have eq : (P+1)*(2*w+1+(H*(2*R+2)+1)+1+1) =
      2*(P*w)+4*P+2*N+2*(P*H)+2*w+4+2*(H*R)+2*H := by unfold N; ring
    rw [eq]
    omega
  have a : P*(2*(H*R)+2) = 2*N+2*P := by unfold N; ring
  have d : H*(2*R+2) = 2*(H*R)+2*H := by ring
  change _ ≤ 400*(size flat+1)
  have c' : (P+1)*(2*w+1+(H*(2*R+2)+1)+1+1) ≤ 20*N := c
  rw [d] at c'
  change 10 * ((2*w+1+(2*R+1+(2*H+1)+1)+1 +
    (P*(2*(H*R)+2)+1+size flat+1)+1) + (size flat+2*P) +
    (H*(2*R+2)+1) + (P+1)*(2*w+1+(H*(2*R+2)+1)+1+1)+1) ≤ _
  rw [a,d]
  omega

/-- Transposing a complete rectangle costs at most its flat encoded size
plus the original row delimiters. -/
theorem transposeFirst_size_le {A : Type} [Codec A] (w R : ℕ) (flat : List A)
    (full : flat.length = 2^w*R) :
    size (FirstTranspose.transposeFirst w R flat) ≤ size flat + 2*2^w := by
  let rows := blocks R (2^w) flat
  let atRow (r : Fin (2^w)) := rows[r.val]'(by rw [blocks_length]; exact r.isLt)
  have same : List.ofFn atRow = rows := by
    apply List.ext_getElem
    · rw [List.length_ofFn, blocks_length]
    · intro j hj hk
      simp [atRow]
  have perm : (bitReversedRows w atRow).Perm rows := by
    rw [bitReversedRows_eq_ofFn, ← same]
    exact Equiv.Perm.ofFn_comp_perm _ _
  have sizeEq : size (bitReversedRows w atRow) = size rows := by
    rw [← costSum_le_length_size, ← costSum_le_length_size rows, perm.length_eq]
    rw [show costSum size (bitReversedRows w atRow) = costSum size rows from (perm.map size).sum_eq]
  have h := (columnOrder_size_le atRow).trans sizeEq.le
  have sb (xs : List (List A)) : size xs = size xs.flatten + 2*xs.length := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have hx := size_append_right x xs.flatten
      simp only [List.flatten_cons,List.length_cons,size_cons]
      omega
  rw [sb rows, blocks_flatten full, blocks_length] at h
  rw [FirstTranspose.transposeFirst_blocks]
  change size (columnOrder w atRow) ≤ _
  simp only [size_cons,size_nil] at h
  omega

/-- Prefix transposition retains a linear-size flat stream even across
all separate prefix rectangles. -/
theorem transposeAtPrefix_size_le {A : Type} [Codec A] (p : PrefixInput A) :
    size (transposeAtPrefix p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2) ≤ 3*size p.val.2.2.2 := by
  let w := p.val.2.1
  let R := p.val.2.2.1
  let H := 2^w
  let flat := p.val.2.2.2
  let xs := blocks (H*R) p.val.1 flat
  have aux (ls : List (List A)) (h : ∀ r ∈ ls, r.length = H*R) :
      size (ls.map (FirstTranspose.transposeFirst w R)).flatten ≤ size ls.flatten + 2*H*ls.length := by
    induction ls with
    | nil => simp
    | cons r rs ih =>
      have hr := transposeFirst_size_le w R r (h r (by simp))
      have ht := ih (fun r hr => h r (List.mem_cons_of_mem _ hr))
      have eq := size_append_right r rs.flatten
      have eq' := size_append_right (FirstTranspose.transposeFirst w R r)
        ((rs.map (FirstTranspose.transposeFirst w R)).flatten)
      simp only [List.map_cons,List.flatten_cons,List.length_cons,Nat.mul_succ]
      omega
  have bound := aux xs (blocks_rows p.property.2)
  rw [blocks_flatten p.property.2, blocks_length] at bound
  have hH : H ≤ H*R := Nat.le_mul_of_pos_right _ p.property.1
  have hN : H*p.val.1 ≤ flat.length := by
    rw [p.property.2, Nat.mul_comm H]
    exact Nat.mul_le_mul_left _ hH
  have hsize := (duration flat).le
  unfold transposeAtPrefix
  change size (xs.map (FirstTranspose.transposeFirst w R)).flatten ≤ 3*size flat
  have eq : 2*H*p.val.1 = 2*(H*p.val.1) := by ring
  rw [eq] at bound
  change size (xs.map (FirstTranspose.transposeFirst w R)).flatten ≤ size flat + 2*(H*p.val.1) at bound
  omega

/-- The complete packed scan is linear in live encoded volume, with a
quadratic factor in the number of bits being transposed. -/
theorem prefixRectBudget_le {A : Type} [Codec A] (p : PrefixRectIndex A) :
    prefixRectBudget p ≤ 84 * (p.val.2.1+1)^2 * (size p.val.2.2.2+1) := by
  let w := p.val.2.1
  let R := p.val.2.2.1
  let H := 2^w
  let flat := p.val.2.2.2
  let xs := blocks (H*R) p.val.1 flat
  let K := (w+1)*(2*(2*w+8)+1)
  have inputEq : (prefixRectPack p).map (fun q => q.val.1) =
      xs.map (fun row => (tally w, blocks R H row)) := by
    simp [prefixRectPack, FirstTranspose.rectArg, List.map_map, Function.comp_def, xs, H, w, R, flat]
  have outputEq : (prefixRectPack p).map prefixRectOutput =
      xs.map (fun row => [FirstTranspose.transposeFirst w R row]) := by
    unfold prefixRectPack
    simp only [List.map_map, Function.comp_def]
    change xs.attach.map _ = _
    refine (List.map_congr_left (fun x _ => ?_)).trans List.attach_map_val
    change [columnOrder (tally w).length (fun r : Fin (2^(tally w).length) =>
      (blocks R (2^(tally w).length) x.val)[r.val]'(by rw [blocks_length]; exact r.isLt))] = _
    rw [← FirstTranspose.transposeFirst_blocks, tally_length]
  have costEq : ((prefixRectPack p).map
      (fun q => (q.val.1.1.length+1)*prefixRectPrice q)).sum =
      K * (xs.map (fun row => size (blocks R H row))).sum := by
    simp [prefixRectPack, prefixRectPrice, FirstTranspose.rectArg, List.map_map, Function.comp_def,
      xs, H, w, R, flat, K, List.sum_map_mul_left, Nat.mul_assoc]
  have sb (ys : List (List A)) : size ys = size ys.flatten + 2*ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have e := size_append_right y ys.flatten
      simp only [List.flatten_cons, List.length_cons,size_cons]
      omega
  have aux (ys : List (List A)) (hy : ∀ row ∈ ys, row.length = H*R) :
      size (ys.map (fun row => (tally w, blocks R H row))) ≤
          size ys.flatten + (2*w+2*H+4)*ys.length ∧
      size (ys.map (fun row => [FirstTranspose.transposeFirst w R row])) ≤
          size ys.flatten + (2*H+4)*ys.length ∧
      (ys.map (fun row => size (blocks R H row))).sum ≤
          size ys.flatten + (2*H+1)*ys.length := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hy0 := hy y (by simp)
      have b := sb (blocks R H y)
      rw [blocks_flatten hy0, blocks_length] at b
      have t : size (FirstTranspose.transposeFirst w R y) ≤ size y + 2*H :=
        transposeFirst_size_le w R y hy0
      have ⟨i, o, c⟩ := ih (fun row hr => hy row (List.mem_cons_of_mem _ hr))
      have e := size_append_right y ys.flatten
      simp only [List.map_cons, List.sum_cons, List.flatten_cons, List.length_cons,
        size_cons, size_nil, size_prod, size_tally, tally_length, Nat.mul_succ]
      dsimp only [H] at b t i o c ⊢
      omega
  have ⟨i, o, c⟩ := aux xs (blocks_rows p.property.2)
  have e : xs.flatten = flat := blocks_flatten p.property.2
  have l : xs.length = p.val.1 := blocks_length _ _ _
  rw [e,l] at i o c
  have hvol : H*p.val.1 ≤ size flat := by
    refine (Nat.mul_comm H p.val.1 ▸ Nat.mul_le_mul_left p.val.1
      (Nat.le_mul_of_pos_right H p.property.1)).trans ?_
    exact p.property.2.ge.trans (duration flat).le
  have hw : w+1 ≤ H := Nat.lt_two_pow_self
  have hp : p.val.1 ≤ H*p.val.1 := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)
  have hwp : w*p.val.1 ≤ H*p.val.1 := Nat.mul_le_mul_right _ (by omega)
  have I : size ((prefixRectPack p).map (fun q => q.val.1)) ≤ 9*size flat := by
    rw [inputEq]
    simp only [Nat.add_mul, Nat.mul_assoc] at i
    omega
  have O : size ((prefixRectPack p).map prefixRectOutput) ≤ 7*size flat := by
    rw [outputEq]
    simp only [Nat.add_mul, Nat.mul_assoc] at o
    omega
  have C : (xs.map (fun row => size (blocks R H row))).sum ≤ 4*size flat := by
    simp only [Nat.add_mul, Nat.mul_assoc] at c
    omega
  have hk : K ≤ 17*(w+1)^2 := by
    calc
      K ≤ (w+1)*(17*(w+1)) := Nat.mul_le_mul_left _ (by omega)
      _ = _ := by ring
  unfold prefixRectBudget
  rw [costEq]
  have hcost := Nat.mul_le_mul hk C
  have hbase : 1 ≤ (w+1)^2 := Nat.pow_pos (Nat.succ_pos _)
  have hfixed := Nat.mul_le_mul_right (size flat) hbase
  -- Use a common geometry factor for the two encoded lists and the scan.
  calc
    _ ≤ 16*size flat + (17*(w+1)^2)*(4*size flat) := by omega
    _ ≤ _ := by
      have h₁ := Nat.mul_le_mul_left 16 hfixed
      have h₂ : (w+1)^2 * size flat ≤ (w+1)^2 * (size flat+1) :=
        Nat.mul_le_mul_left _ (Nat.le_succ _)
      change _ ≤ 84 * (w+1)^2 * (size flat+1)
      rw [show (17*(w+1)^2)*(4*size flat) = 68*((w+1)^2*size flat) by ring,
        Nat.mul_assoc]
      rw [Nat.one_mul] at h₁
      omega

theorem transposePrefixInput_bounded {A : Type} [Codec A] :
    ∃ (t s : PrefixInput A → ℕ),
      BoundedTask t s (fun p => send (prefixInput p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2))
        (fun p => send (transposeAtPrefix p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2)) := by
  have h := transposeAtPrefix_bounded (A := A)
  have prep := prepPrefixTranspose_bounded (A := A)
  let input (p : PrefixInput A) := prefixInput p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2
  exact ⟨_, _, (prep.on input).compose h⟩

/-- A nonempty prefix schedule funds both preparation and the physical scan. -/
theorem transposePrefixInput_volume_bounded {A : Type} [Codec A] :
    let budget (q : {p : PrefixInput A // 0 < p.val.1}) :=
      (400 + 84 * (q.val.val.2.1+1)^2) * (size q.val.val.2.2.2+1)
    BoundedTask budget budget
      (fun q => send (prefixInput q.val.val.1 q.val.val.2.1 q.val.val.2.2.1 q.val.val.2.2.2))
      (fun q => send (transposeAtPrefix q.val.val.1 q.val.val.2.1 q.val.val.2.2.1 q.val.val.2.2.2)) := by
  intro budget
  let I := {p : PrefixInput A // 0 < p.val.1}
  let input (q : I) := prefixInput q.val.val.1 q.val.val.2.1 q.val.val.2.2.1 q.val.val.2.2.2
  have prep := (prepPrefixTranspose_bounded (A := A)).on input
  have run := (transposeAtPrefix_bounded (A := A)).on (fun q : I => q.val)
  have bound (q : I) : prefixPrepBudget (input q) + prefixRectBudget q.val ≤ budget q := by
    have h₁ := prefixPrepBudget_le q.val q.property
    have h₂ := prefixRectBudget_le q.val
    simpa only [budget, input, Nat.add_mul] using Nat.add_le_add h₁ h₂
  exact (prep.compose run).mono bound (fun q =>
    (max_le_iff.mpr ⟨Nat.le_add_right .., Nat.le_add_left ..⟩).trans (bound q))

theorem prefixSchedule_size_le {A : Type} [Codec A] (p : PrefixInput A) (pos : 0 < p.val.1) :
    size (prefixSchedule p.val.1 p.val.2.1 p.val.2.2.1) ≤ 10 * (size p.val.2.2.2+1) := by
  let P := p.val.1
  let w := p.val.2.1
  let R := p.val.2.2.1
  let H := 2^w
  let N := P*(H*R)
  have hr : 0 < R := p.property.1
  have hh : 0 < H := Nat.two_pow_pos _
  have hrect : H*R ≤ N := Nat.le_mul_of_pos_left _ pos
  have hH := (Nat.le_mul_of_pos_right H hr).trans hrect
  have hR := (Nat.le_mul_of_pos_left R hh).trans hrect
  have hp : P ≤ N := Nat.le_mul_of_pos_right _ (Nat.mul_pos hh hr)
  have hw : w < H := Nat.lt_two_pow_self
  have vol : N ≤ size p.val.2.2.2 := p.property.2.ge.trans (duration _).le
  have rep (n k : ℕ) : size (List.replicate n (tally k)) = n*(2*k+2)+1 := by
    induction n with
    | zero => simp
    | succ n ih => rw [List.replicate_succ,size_cons,ih,size_tally,tally_length,Nat.succ_mul n]; omega
  change size (prefixSchedule P w R) ≤ _
  simp only [prefixSchedule, size_prod, size_tally, tally_length, rep]
  have e : P * (2*(H*R)+2) = 2*N + 2*P := by unfold N; ring
  change 2*w+1+(2*R+1+(2*H+1)+1)+1+(P*(2*(H*R)+2)+1)+1 ≤ _
  rw [e]
  omega

abbrev LiveSpectatorInput (A : Type) := {p : SpectatorInput A // 0 < p.val.1}

def spectatorTransposeBudget {A : Type} [Codec A] (p : LiveSpectatorInput A) : ℕ :=
  (1760 + 336 * (p.val.val.2.2.2.1+1)^2) * (size p.val.val.2.2.2.2+1)

/-- The generated schedules are consumed by two prefix transposes, in order.
The second schedule remains parked during the first transpose. -/
theorem spectatorTransposeTask {A : Type} [Codec A] :
    BoundedTask (spectatorTransposeBudget (A := A)) spectatorTransposeBudget
      (fun q => let p := q.val
        send (spectatorSchedules p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1, p.val.2.2.2.2))
      (fun q => let p := q.val
        send (transposeSpectator p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1 p.val.2.2.2.2)) := by
  let I := LiveSpectatorInput A
  let first (q : I) : {p : PrefixInput A // 0 < p.val.1} :=
    let p := q.val
    ⟨⟨(p.val.1, p.val.2.2.2.1,
      p.val.2.1 * (2 ^ p.val.2.2.2.1 * p.val.2.2.1), p.val.2.2.2.2),
      Nat.mul_pos p.property.1 (Nat.mul_pos (Nat.two_pow_pos _) p.property.2.1), p.property.2.2⟩,
      q.property⟩
  let mid (q : I) := transposeAtPrefix (first q).val.val.1 (first q).val.val.2.1
    (first q).val.val.2.2.1 (first q).val.val.2.2.2
  let second (q : I) : {p : PrefixInput A // 0 < p.val.1} :=
    let p := q.val
    ⟨⟨(p.val.1 * p.val.2.1, p.val.2.2.2.1, p.val.2.2.1 * 2 ^ p.val.2.2.2.1, mid q),
      Nat.mul_pos p.property.2.1 (Nat.two_pow_pos _),
      (transposeAtPrefix_length (first q).val.property.2).trans (by dsimp [first]; ring)⟩,
      Nat.mul_pos q.property p.property.1⟩
  let setup (q : I) := let p := q.val
    (spectatorSchedules p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1, p.val.2.2.2.2)
  let turn (q : I) := (mid q, (setup q).1.2)
  have prep : Easy (fun p : (PrefixSchedule × PrefixSchedule) × List A =>
      ((p.1.1.1, (p.1.1.2, p.2)), p.1.2)) := by fun_prop
  have prep₂ : Easy (fun p : List A × PrefixSchedule => (p.2.1, (p.2.2, p.1))) := by fun_prop
  have h := transposePrefixInput_volume_bounded (A := A)
  have a := BoundedTask.of_time (prep.on setup)
  have b := (h.on first).left (fun q => send (setup q).1.2)
  have c := BoundedTask.of_time (prep₂.on turn)
  have d := c.compose (h.on second)
  refine ((a.compose b).compose d).mono ?_ ?_
  all_goals
    intro q
    let V := size q.val.val.2.2.2.2 + 1
    let F := 400 + 84 * (q.val.val.2.2.2.1+1)^2
    have midSize : size (mid q) ≤ 3 * size q.val.val.2.2.2.2 := transposeAtPrefix_size_le (first q).val
    have h₁ : size (setup q).1.1 ≤ 10*V := prefixSchedule_size_le (first q).val (first q).property
    have h₂ : size (setup q).1.2 ≤ 10*(size (mid q)+1) :=
      prefixSchedule_size_le (second q).val (second q).property
    have h₃ : F * (size (mid q)+1) ≤ 3*(F*V) := by
      rw [← Nat.mul_left_comm F]
      apply Nat.mul_le_mul_left
      dsimp [V]
      omega
    have e : spectatorTransposeBudget q = 160 * V + 4*(F*V) := by
      unfold spectatorTransposeBudget V F
      ring
    have vh : size q.val.val.2.2.2.2 + 1 = V := rfl
    have fit₁ : size (setup q) ≤ 45*V := by
      change (size (setup q).1.1 + size (setup q).1.2 + 1) + size q.val.val.2.2.2.2 + 1 ≤ _
      omega
    have fit₂ : size (turn q) ≤ 35*V := by
      change size (mid q) + size (setup q).1.2 + 1 ≤ _
      omega
    first
    | change (size (setup q) + F*V) + (size (turn q) + F*(size (mid q)+1)) ≤ _
      rw [e]
      omega
    | change max (max (size (setup q) + size (setup q)) (F*V + size (setup q).1.2))
        (max (size (turn q) + size (turn q)) (F*(size (mid q)+1))) ≤ _
      rw [e]
      simp only [max_le_iff]
      omega

noncomputable def nativeChartTransposeBudget {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) : ℕ :=
  nativeScheduleBudget G i +
    (1760 + 336 * ((G.slot i).width+1)^2) * (size (nativeFlat (G.slot i))+1) +
    (G.regime.header i).count + (G.childHeader i).count + 1

/-- Starting with the live native bank, generate its geometry schedules and
execute the physical rearrangement into chart order. Both headers survive. -/
theorem nativeChartTransposeTask {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    BoundedTask (nativeChartTransposeBudget G) (nativeChartTransposeBudget G) G.bankInit
      (fun i => .fork (.fork (G.regime.header i) (G.childHeader i))
        (send ((chart (G.slot i)).tab (fun x => nativeResidues (G.slot i) (chartAddress (G.slot i) x))))) := by
  have sched := nativeScheduleTask G
  let idx (i : WidePacket cutoff) : LiveSpectatorInput (List Tally) :=
    ⟨nativeSpectatorInput G i, by
      let p := (G.slot i).child
      have hs : solid (p.P ++ p.G ++ p.B) := fun d hd => (p.admissible d hd).1
      rw [solid_cat, solid_cat] at hs
      exact wide _ hs.1.1⟩
  have tr := spectatorTransposeTask (A := List Tally)
  have run := sched.compose ((tr.on idx).right
    (fun i => .fork (G.regime.header i) (G.childHeader i)))
  refine (run.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  · intro i
    simp only [nativeChartTransposeBudget, spectatorTransposeBudget, idx, nativeSpectatorInput, Tree.count]
    omega
  · intro i
    simp only [nativeChartTransposeBudget, spectatorTransposeBudget, idx, nativeSpectatorInput, Tree.count, max_le_iff]
    omega
  intro i
  change Tree.fork _ (send (transposeSpectator (room (G.slot i).before) (room (G.slot i).gap)
    (room (G.slot i).suffix) (G.slot i).width (nativeFlat (G.slot i)))) = _
  rw [nativeSpectator_eq_chart]

/-- Size of the original bank, before adding the matrix delimiters. -/
theorem nativeFlat_size_le (s : Slice) :
    size (nativeFlat s) ≤ 4 * (s.child.rows.count * (s.child.w+1) + 1) := by
  unfold nativeFlat
  refine (tab_size_le _ _ _ (nativeResidues_size_le s)).trans ?_
  have h := Nat.mul_le_mul_left s.child.rows.count (show 4*s.child.w+1+1 ≤ 4*(s.child.w+1) by omega)
  calc
    _ ≤ s.child.rows.count * (4*(s.child.w+1)) + 1 := Nat.add_le_add_right h _
    _ ≤ _ := by ring_nf; omega

noncomputable def nativeChartMatricesBudget {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) : ℕ :=
  let s := G.slot i
  nativeChartTransposeBudget G i + 7300 * (s.child.rows.count * (s.child.w+1) + 1) +
    15 * ((G.regime.header i).count + (G.childHeader i).count + 1)

/-- From the unmodified parent-stage and child headers and the live native
bank, produce the complete ordered matrices without supplied row boundaries. -/
theorem nativeChartMatricesTask {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    BoundedTask (nativeChartMatricesBudget G) (nativeChartMatricesBudget G) G.bankInit
      (fun i => .fork (.fork (G.regime.header i) (G.childHeader i))
        (send (nativeChartMatrices (G.slot i)))) := by
  let q (i : WidePacket cutoff) : {q : ℕ × Tape × Tape × Tape //
      solid q.2.1 ∧ solid q.2.2.1 ∧ solid q.2.2.2} :=
    ⟨((G.slot i).width, (G.slot i).before, (G.slot i).gap, (G.slot i).suffix), by
      let p := (G.slot i).child
      have hs : solid (p.P ++ p.G ++ p.B) := fun d hd => (p.admissible d hd).1
      rw [solid_cat, solid_cat] at hs
      simpa only [p, Slice.child] using (And.intro hs.1.1 (And.intro hs.1.2 hs.2))⟩
  have tr := nativeChartTransposeTask G
  have h := matrixSchedule_task
  let H (i : WidePacket cutoff) := G.regime.header i
  let D := G.childHeader
  let flat (i : WidePacket cutoff) := (chart (G.slot i)).tab
    (fun x => nativeResidues (G.slot i) (chartAddress (G.slot i) x))
  let R (i : WidePacket cutoff) := send (flat i)
  have copy := (BoundedTask.of_time ((Task.copy D).right H)).left R
  have arrange : Easy (fun p : (Tree × (Tree × Tree)) × Tree =>
      ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by fun_prop
  have rearrange := BoundedTask.of_time (arrange.on (fun i => ((H i, D i, D i), R i)))
  have produce := ((h.on q).left R).right (fun i => .fork (H i) (D i))
  let idx (i : WidePacket cutoff) : {s : Slice // 0 < (spectator s).count} :=
    ⟨G.slot i, by
      rw [spectator_count]
      exact Nat.mul_pos (Nat.mul_pos (wide _ (q i).property.1)
        (wide _ (q i).property.2.1)) (wide _ (q i).property.2.2)⟩
  have split := (nativeSegmentTask.on idx).right (fun i => .fork (H i) (D i))
  have pipeline := ((tr.compose copy).compose rearrange).compose (produce.compose split)
  refine pipeline.mono ?_ ?_
  all_goals
    intro i
    let s := G.slot i
    let V := s.child.rows.count * (s.child.w+1) + 1
    have vol : s.child.rows.count + 1 ≤ V := Nat.add_le_add_right
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) 1
    have flatSize : (R i).count ≤ 13 * V := by
      change size (flat i) ≤ _
      let ls := (nativeChartMatrices s).map List.flatten
      have eq : flat i = ls.flatten := by
        change (chart s).tab (fun x => nativeResidues s (chartAddress s x)) = _
        rw [chart_tab]
        have he : ls = (spectator s).tab (fun key => (chartRows s (nativeResidues s) key).flatten) :=
          Series.map_tab _ _ _
        rw [he]
      rw [eq]
      exact ((flatten_size_le ls).trans ((map_flatten_size_le _).trans
        (nativeChartMatrices_size_le s))).trans (Nat.mul_le_mul_right _ (by decide))
    have geom : room s.before * room s.gap * room s.suffix * (2^s.width * 2^s.width) = s.child.rows.count := by
      rw [slotChart_factor, spectator_count]
    have sz : size ((H i, D i, D i), R i) =
        (H i).count + ((D i).count + (D i).count + 1) + 1 + (R i).count + 1 := rfl
    have cs : (send ((H i, D i, D i), R i)).count = size ((H i, D i, D i), R i) := rfl
    have sendBound : (send ((H i, D i, D i), R i)).count ≤
        (H i).count + 2*(D i).count + 13*V + 3 := by rw [cs, sz]; omega
    unfold nativeChartMatricesBudget
    simp only [cs, sz, Tree.count, max_le_iff, q, idx]
    dsimp only [s, V, H, D] at *
    rw [geom]
    omega

/-- Schedule generation, both transposes, and nested segmentation are charged
only to the actual child volume, wing width, and the two live headers. -/
theorem nativeChartMatricesBudget_le {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) :
    let s := G.slot i
    (nativeChartMatricesBudget G i) ≤
      (116140 + 1680 * (s.width+1)^2) * (s.child.rows.count * (s.child.w+1) + 1) +
      26 * ((G.regime.header i).count + (G.childHeader i).count + 1) := by
  let s := G.slot i
  let V := s.child.rows.count * (s.child.w+1) + 1
  let F := 1760 + 336 * (s.width+1)^2
  have vol : (nativeFlat s).length + 1 ≤ V := by
    unfold nativeFlat
    rw [Series.card]
    exact Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) 1
  have flat : size (nativeFlat s) ≤ 4*V := nativeFlat_size_le s
  have rows : (G.rows i).count = size (nativeFlat s) := by rw [nativeFlat_present]; rfl
  have h₁ := Nat.mul_le_mul_left 100000 vol
  have h₂ : F * (size (nativeFlat s)+1) ≤ F * (5*V) := by
    apply Nat.mul_le_mul_left
    have v : 1 ≤ V := Nat.succ_pos _
    omega
  have factor : (116140 + 1680 * (s.width+1)^2) * V = 107340*V + F*(5*V) := by
    unfold F
    ring
  change _ ≤ (116140 + 1680 * (s.width+1)^2)*V + _
  rw [factor]
  unfold nativeChartMatricesBudget nativeChartTransposeBudget nativeScheduleBudget
  change 100000 * ((nativeFlat s).length+1) + 10*(_ + _ + (G.rows i).count + 1) +
    F*(size (nativeFlat s)+1) + _ + _ + 1 + 7300*V + 15*(_ + _ + 1) ≤ _
  rw [rows]
  omega

abbrev ChartCoefficientSchedule := List (ChartFraction × Tally)

set_option maxHeartbeats 600000 in
/-- Read both ordinal widths from the actual child description. The coefficient
producer consumes a copy of the two headers, never a supplied schedule. -/
theorem nativeAttachChartHeader_task {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → ChartCoefficientSchedule) (t u : WidePacket cutoff → ℕ)
    (producer : BoundedTask t u (fun i => .fork (G.regime.header i) (G.childHeader i))
      (fun i => send (sched i))) :
    let budget (i : WidePacket cutoff) := t i + u i + 12 *
      ((G.regime.header i).count + (G.childHeader i).count + size (sched i) +
        size (nativeChartMatrices (G.slot i)) + 1)
    BoundedTask budget budget
      (fun i => .fork (.fork (G.regime.header i) (G.childHeader i))
        (send (nativeChartMatrices (G.slot i))))
      (fun i => .fork (.fork (G.regime.header i) (G.childHeader i))
        (send (chartHeader (sched i) (G.slot i), nativeChartMatrices (G.slot i)))) := by
  intro budget
  let I := WidePacket cutoff
  let s (i : I) := G.slot i
  let h (i : I) := G.regime.header i
  let d (i : I) : Header := (tally (s i).width, shape (s i).before, shape (s i).gap, shape (s i).suffix)
  let m (i : I) := nativeChartMatrices (s i)
  let parked (i : I) := Tree.fork (h i) (G.childHeader i)
  let tagged (i : I) := (((h i, d i), sched i), m i)
  have dup := (BoundedTask.of_time (Task.copy parked)).left (fun i => send (m i))
  have emit := (producer.right parked).left (fun i => send (m i))
  have attach : Easy (fun p : ((Tree × Header) × ChartCoefficientSchedule) × List (List (List (List Tally))) =>
    (p.1.1, ((p.1.1.2.1, p.1.1.2.1, p.1.2), p.2))) := by fun_prop
  have attachTask := BoundedTask.of_time (attach.on tagged)
  have dt (i : I) : G.childHeader i = send (d i) := rfl
  have it (i : I) : Tree.fork (Tree.fork (parked i) (send (sched i))) (send (m i)) = send (tagged i) := by
    change Tree.fork (Tree.fork (Tree.fork (h i) (G.childHeader i)) (send (sched i))) (send (m i)) = _
    rw [dt]
    rfl
  have ot (i : I) : send ((tagged i).1.1, (((d i).1, (d i).1, sched i), m i)) =
      Tree.fork (parked i) (send (chartHeader (sched i) (s i), m i)) := by
    change Tree.fork (Tree.fork (h i) (send (d i))) _ = Tree.fork (Tree.fork (h i) (G.childHeader i)) _
    rw [dt]
    rfl
  have run := (dup.compose emit).compose (attachTask.conform (fun _ => rfl) (fun _ => rfl) it ot)
  refine run.mono ?_ ?_
  all_goals
    intro i
    have dh : size (d i) = (G.childHeader i).count := rfl
    have enc : size (tagged i) = (h i).count + size (d i) + size (sched i) + size (m i) + 3 := by
      change (h i).count + size (d i) + 1 + size (sched i) + 1 + size (m i) + 1 = _
      omega
    have cs {X : Type} [Codec X] (a : X) : (send a).count = size a := rfl
    simp only [budget, enc, cs, parked, Tree.count, max_le_iff, dh, h, m, s]
    omega

set_option maxHeartbeats 600000 in
/-- End-to-end ordinal preparation from the live native bank, parameterized
by the executable coefficient producer and its own resource bounds. -/
theorem nativeOrdinalCharts_task {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → ChartCoefficientSchedule) (t u : WidePacket cutoff → ℕ)
    (producer : BoundedTask t u (fun i => .fork (G.regime.header i) (G.childHeader i))
      (fun i => send (sched i))) :
    let budget (i : WidePacket cutoff) := nativeChartMatricesBudget G i + (t i + u i + 12 *
      ((G.regime.header i).count + (G.childHeader i).count + size (sched i) +
        size (nativeChartMatrices (G.slot i)) + 1)) +
      (completeChartBudget (nativeCompleteCharts (sched i) (G.slot i)) +
        (Tree.fork (G.regime.header i) (G.childHeader i)).count)
    BoundedTask budget budget G.bankInit
      (fun i => Tree.fork (.fork (G.regime.header i) (G.childHeader i))
        (send ((spectator (G.slot i)).tab (fun key => prepareOrdinalRows
           (keyBank (sched i) (G.slot i) (nativeResidues (G.slot i)) key))))) := by
  intro budget
  have matrices := nativeChartMatricesTask G
  have attach := nativeAttachChartHeader_task G sched t u producer
  have prepare := nativePrepareCharts_task G sched
  have run := (matrices.compose attach).compose prepare
  refine run.mono (fun _ => le_rfl) ?_
  intro i
  simp only [max_le_iff]
  exact ⟨⟨(Nat.le_add_right ..).trans (Nat.le_add_right ..),
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)⟩, Nat.le_add_left ..⟩

open OAI.Computability.IntegerMultiplication.Bits (Word)

abbrev OrdinalChartRow (A : Type) := ChartRow (Word × ChartCoefficientSchedule) A

abbrev OrdinalChartBatch (A : Type) := {p : List (List (OrdinalChartRow A)) × ℕ //
  ∀ rs ∈ p.1, ∀ r ∈ rs, 2 ^ r.1.1.length ≤ r.2.length ∧
    size r.1 + 1 ≤ p.2 * (r.1.1.length + 1)}

/-- Execute each ordinal translation in a nested live bank, retaining the
spectator boundaries. All matrices use one command; work sums over actual
matrix sizes and workspace is reusable. -/
theorem ordinalChartBatch_task {A : Type} [Codec A] :
    ∃ degree : ℕ,
      let budget (p : OrdinalChartBatch A) :=
        (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 5) * size p.val.1
      BoundedTask budget budget (fun p => send p.val.1)
        (fun p => send (p.val.1.map (List.map (ChartRow.translate chartOrdinalShift)))) := by
  obtain ⟨degree, localRun⟩ := ordinalChartRows_payload_bounded (A := A)
  refine ⟨degree, ?_⟩
  intro budget
  let I := OrdinalChartBatch A
  let P := {p : List (OrdinalChartRow A) × ℕ //
    ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧ size r.1 + 1 ≤ p.2 * (r.1.1.length + 1)}
  let rows (p : I) : List P := p.val.1.attach.map (fun rs => ⟨(rs.val,p.val.2), p.property _ rs.property⟩)
  let enc (p : P) := p.val.1
  let out (p : P) := p.val.1.map (ChartRow.translate chartOrdinalShift)
  let K (k : ℕ) := k ^ degree * (degree.factorial * 2 ^ degree) + 3
  let cost (p : P) := K p.val.2 * size p.val.1
  let W (p : I) := ((rows p).map cost).sum
  have cap (p : I) (r : P) (hr : r ∈ rows p) : cost r ≤ W p :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hr)
  have run := boundedRowMapEncoded rows enc out cost cost W
    (localRun.on (fun x : (i : I) × Fin (rows i).length => (rows x.1)[x.2.val])) cap
  have en (p : I) : (rows p).map enc = p.val.1 := by
    simp only [rows, enc, List.map_map, Function.comp_def]
    exact (List.attach_map_val (f := id)).trans (List.map_id _)
  have ou (p : I) : (rows p).map out = p.val.1.map (List.map (ChartRow.translate chartOrdinalShift)) := by
    simp only [rows, out, List.map_map, Function.comp_def, List.attach_map_val]
  have resident (rs : List (List (OrdinalChartRow A))) :
      size (rs.map (List.map (ChartRow.translate chartOrdinalShift))) ≤ size rs := by
    induction rs with
    | nil => simp
    | cons r rs ih =>
      have head := ChartRow.batch_size_le chartOrdinalShift r
      simp only [List.map_cons, size_cons]
      omega
  have sumBound (p : I) : W p ≤ K p.val.2 * size p.val.1 := by
    have h := costSum_le_length_size p.val.1
    change p.val.1.length + (p.val.1.map size).sum + 1 = size p.val.1 at h
    have eq : W p = K p.val.2 * (p.val.1.map size).sum := by
      simp only [W, rows, cost, List.map_map, Function.comp_def, List.attach_map_val, List.sum_map_mul_left]
    rw [eq]
    exact Nat.mul_le_mul_left _ (by omega)
  refine (run.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (en p)) (fun p => congrArg send (ou p))
  · intro p
    rw [sumIndexed, en, ou]
    have h := resident p.val.1
    have c := sumBound p
    change _ + W p ≤ (K p.val.2+2)*size p.val.1
    rw [Nat.add_mul]
    omega
  · intro p
    rw [en, ou]
    have h := resident p.val.1
    have c := sumBound p
    change _ + W p ≤ (K p.val.2+2)*size p.val.1
    rw [Nat.add_mul]
    omega

noncomputable def nativeOrdinalChartBatch (sched : ChartCoefficientSchedule) (s : Slice) :
    OrdinalChartBatch (List Tally) :=
  ⟨((spectator s).tab (fun key => prepareOrdinalRows (keyBank sched s (nativeResidues s) key)),
    2 * (size (chartHeader sched s) + 1)), by
      intro rs hrs
      obtain ⟨key, rfl⟩ := (Series.elements _ _ _).mp hrs
      exact keyBank_admissible sched s (nativeResidues s) key⟩

theorem nativeOrdinalChartBatch_size_le (sched : ChartCoefficientSchedule) (s : Slice) :
    size (nativeOrdinalChartBatch sched s).val.1 ≤ completeChartBudget (nativeCompleteCharts sched s) := by
  have eq : (nativeOrdinalChartBatch sched s).val.1 =
      (nativeCompleteCharts sched s).val.2.map (fun r => prepareOrdinalRows (chartHeader sched s,r)) := by
    change _ = (nativeChartMatrices s).map _
    rw [nativeChartMatrices, Series.map_tab]
    rfl
  rw [eq]
  let p := nativeCompleteCharts sched s
  change size (p.val.2.map (fun r => prepareOrdinalRows (p.val.1,r))) ≤ completeChartBudget p
  unfold completeChartBudget
  omega

/-- Apply the physical ordinal shifts to the actual spectator bank, with both
stage headers parked and the row admissibility derived from the chart layout. -/
theorem nativeOrdinalShift_task {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → ChartCoefficientSchedule) :
    ∃ degree : ℕ,
      let p (i : WidePacket cutoff) := nativeOrdinalChartBatch (sched i) (G.slot i)
      let H (i : WidePacket cutoff) := Tree.fork (G.regime.header i) (G.childHeader i)
      let budget (i : WidePacket cutoff) :=
        ((p i).val.2 ^ degree * (degree.factorial * 2 ^ degree) + 5) *
          completeChartBudget (nativeCompleteCharts (sched i) (G.slot i)) + (H i).count
      BoundedTask budget budget (fun i => .fork (H i) (send (p i).val.1))
        (fun i => .fork (H i) (send ((p i).val.1.map (List.map (ChartRow.translate chartOrdinalShift))))) := by
  obtain ⟨degree, run⟩ := ordinalChartBatch_task (A := List Tally)
  refine ⟨degree, ?_⟩
  intro p H budget
  refine ((run.on p).right H).mono ?_ ?_
  · intro i
    exact (Nat.add_comm _ _).le.trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (nativeOrdinalChartBatch_size_le (sched i) (G.slot i))) _)
  · intro i
    exact Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (nativeOrdinalChartBatch_size_le (sched i) (G.slot i))) _

noncomputable def nativeSourceChartOutput {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → ChartCoefficientSchedule) (i : WidePacket cutoff) : Tree :=
  .fork (.fork (G.regime.header i) (G.childHeader i))
    (send ((nativeOrdinalChartBatch (sched i) (G.slot i)).val.1.map
      (List.map (ChartRow.translate chartOrdinalShift))))

noncomputable def nativeSourceChartBudget {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → ChartCoefficientSchedule) (t u : WidePacket cutoff → ℕ)
    (degree : ℕ) (i : WidePacket cutoff) : ℕ :=
  let s := G.slot i
  let shape := size (chartHeader (sched i) s) + 1
  let volume := s.child.rows.count * (s.child.w + 1) + 1
  let headers := (G.regime.header i).count + (G.childHeader i).count + 1
  t i + u i + (116236 + 1680 * (s.width+1)^2) * volume +
    40 * headers + 12 * size (sched i) +
    ((2*shape)^degree * (degree.factorial * 2^degree) + 6) *
      ((8*shape+9)*(8*volume) + 2*shape)

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency true in
/-- The complete source chart is a call-free tape operation once an executable
coefficient producer from the live geometry headers is supplied. -/
theorem nativeSourceChart_task {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → ChartCoefficientSchedule) (t u : WidePacket cutoff → ℕ)
    (producer : BoundedTask t u (fun i => .fork (G.regime.header i) (G.childHeader i))
      (fun i => send (sched i))) :
    ∃ degree : ℕ, BoundedTask (nativeSourceChartBudget G sched t u degree)
      (nativeSourceChartBudget G sched t u degree) G.bankInit (nativeSourceChartOutput G sched) := by
  obtain ⟨degree, shift⟩ := nativeOrdinalShift_task G sched
  refine ⟨degree, ?_⟩
  have run := (nativeOrdinalCharts_task G sched t u producer).compose shift
  have pay (i : WidePacket cutoff) :
    let s := G.slot i
    let H := (Tree.fork (G.regime.header i) (G.childHeader i)).count
    let S := size (sched i)
    let B := completeChartBudget (nativeCompleteCharts (sched i) s)
    let K := (2*(size (chartHeader (sched i) s)+1))^degree * (degree.factorial * 2^degree) + 5
    (nativeChartMatricesBudget G i + (t i + u i + 12*(H+S+size (nativeChartMatrices s))) + (B+H)) +
        (K*B+H) ≤ nativeSourceChartBudget G sched t u degree i := by
    intro s H S B K
    let V := s.child.rows.count * (s.child.w+1) + 1
    let F := 116140 + 1680 * (s.width+1)^2
    let shape := size (chartHeader (sched i) s)+1
    let cap := (8*shape+9)*(8*V) + 2*shape
    have matrices : nativeChartMatricesBudget G i ≤ F*V + 26*H := nativeChartMatricesBudget_le G i
    have m : size (nativeChartMatrices s) ≤ 8*V := nativeChartMatrices_size_le s
    have chart : B ≤ cap := nativeCompleteChartBudget_le (sched i) s
    have charts := Nat.mul_le_mul_left K chart
    have e : 116236 + 1680 * (s.width+1)^2 = 96+F := by unfold F; omega
    change _ ≤ t i + u i + (116236 + 1680 * (s.width+1)^2)*V + 40*H + 12*S + (K+1)*cap
    rw [e, Nat.add_mul 96, Nat.add_mul K, Nat.one_mul]
    omega
  refine run.mono ?_ ?_
  all_goals
    intro i
    let s := G.slot i
    let H := (Tree.fork (G.regime.header i) (G.childHeader i)).count
    let S := size (sched i)
    let M := size (nativeChartMatrices s)
    let B := completeChartBudget (nativeCompleteCharts (sched i) s)
    let K := (2*(size (chartHeader (sched i) s)+1))^degree * (degree.factorial * 2^degree) + 5
    let R := nativeChartMatricesBudget G i
    let C := t i + u i + 12*(H+S+M)
    have h : R + C + (B+H) + (K*B+H) ≤ _ := pay i
    have eq : (G.regime.header i).count + (G.childHeader i).count + S + M + 1 = H+S+M := by
      dsimp only [H, Tree.count]
      omega
    first
    | change R + (t i + u i + 12*_) + (B+H) + (K*B+H) ≤ _
      rw [eq]
      exact h
    | change max (R + (t i + u i + 12*_) + (B+H)) (K*B+H) ≤ _
      rw [eq]
      exact max_le ((Nat.le_add_right ..).trans h) ((Nat.le_add_left ..).trans h)

/-- Lift the checked source chart into the native frame stage interface. -/
noncomputable def nativeSourceChartStage {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (sched : WidePacket cutoff → ChartCoefficientSchedule) (t u : WidePacket cutoff → ℕ)
    (producer : BoundedTask t u (fun i => .fork (G.regime.header i) (G.childHeader i))
      (fun i => send (sched i))) :
    FrameStage (WidePacket cutoff) G.bankInit (nativeSourceChartOutput G sched) :=
  FrameStage.ofBoundedTask (Classical.choose_spec (nativeSourceChart_task G sched t u producer))

open OAI.Computability.NearSquareRoot (AdaptivePacketDirect.volume)

/-- The slotted bank does not increase the number or bit width of its live
records. The extra unit is paid by the parent description. -/
theorem nativeChartVolume_le {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) :
    (G.slot i).child.rows.count * ((G.slot i).child.w+1) + 1 ≤ AdaptivePacketDirect.volume i.val := by
  rw [(G.slot i).childRows]
  change i.val.rows.count * (i.val.w+1) + 1 ≤ AdaptivePacketDirect.volume i.val
  exact Nat.add_le_add_left (Tree.count_pos _) _

/-- Both retained headers are uniformly funded by the parent packet. -/
theorem nativeChartHeaders_le_volume {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    ∃ C : ℕ, ∀ i : WidePacket cutoff,
      (G.regime.header i).count + (G.childHeader i).count + 1 ≤ C * AdaptivePacketDirect.volume i.val := by
  obtain ⟨B, child⟩ := Slice.childVolume
  obtain ⟨C, headerCap⟩ := stageHeaderCost_le_volume cutoff parameter G.fragment G.realizes
  have header (i : WidePacket cutoff) : (G.regime.header i).count ≤
      stageHeaderCost cutoff parameter G.fragment G.realizes i := by
    change size (mkStageHeader parameter G.fragment i) ≤ _
    unfold stageHeaderCost
    exact Nat.le_add_left _ _
  refine ⟨C+2*B, fun i => ?_⟩
  have ch := child (G.slot i)
  change AdaptivePacketDirect.volume (G.slot i).child + 1 ≤ B*(AdaptivePacketDirect.volume i.val+1) at ch
  have hd : (G.childHeader i).count ≤ AdaptivePacketDirect.volume (G.slot i).child := Nat.le_add_left _ _
  have hv : 1 ≤ AdaptivePacketDirect.volume i.val := (nativeChartVolume_le G i).trans' (Nat.succ_pos _)
  have hB := (Nat.mul_le_mul_left B (show AdaptivePacketDirect.volume i.val+1 ≤
    2*AdaptivePacketDirect.volume i.val by omega))
  have hC := (header i).trans (headerCap i)
  rw [Nat.mul_left_comm B 2] at hB
  rw [Nat.add_mul, Nat.mul_assoc]
  omega

/-- Charge the physical source-chart pipeline to parent volume. The remaining
non-volume inputs are the coefficient producer's own work/space and the explicit
shape factor of the generated chart header. -/
theorem nativeSourceChartBudget_parent {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    ∃ C : ℕ, ∀ (sched : WidePacket cutoff → ChartCoefficientSchedule) (t u : WidePacket cutoff → ℕ)
      (degree : ℕ) (i : WidePacket cutoff),
      let s := G.slot i
      let shape := size (chartHeader (sched i) s) + 1
      nativeSourceChartBudget G sched t u degree i ≤ t i + u i +
        (116236 + 1680*(s.width+1)^2 + 40*C + 12*shape +
          ((2*shape)^degree * (degree.factorial * 2^degree) + 6) *
            (8*(8*shape+9) + 2*shape)) * AdaptivePacketDirect.volume i.val := by
  obtain ⟨C, hc⟩ := nativeChartHeaders_le_volume G
  refine ⟨C, ?_⟩
  intro sched t u degree i s shape
  let P := AdaptivePacketDirect.volume i.val
  let V := s.child.rows.count * (s.child.w+1) + 1
  let F := 116236 + 1680*(s.width+1)^2
  let K := (2*shape)^degree * (degree.factorial * 2^degree) + 6
  have vol : V ≤ P := nativeChartVolume_le G i
  have ppos : 0 < P := (Nat.succ_pos _).trans_le vol
  have hmat := Nat.mul_le_mul_left F vol
  have hc_i : (G.regime.header i).count + (G.childHeader i).count + 1 ≤ C*P := hc i
  have hhead := Nat.mul_le_mul_left 40 hc_i
  have hs : size (sched i) ≤ shape := by
    change _ ≤ size (chartHeader (sched i) s)+1
    simp only [chartHeader, size_prod]
    omega
  have hs' := Nat.mul_le_mul_left 12 (hs.trans (Nat.le_mul_of_pos_right shape ppos))
  have hm := Nat.mul_le_mul_left (8*shape+9) (Nat.mul_le_mul_left 8 vol)
  have hz := Nat.le_mul_of_pos_right (2*shape) ppos
  have htotal := Nat.mul_le_mul_left K (Nat.add_le_add hm hz)
  have e : (8*(8*shape+9) + 2*shape) * P = (8*shape+9)*(8*P) + (2*shape)*P := by ring
  change t i + u i + F*V + 40*((G.regime.header i).count + (G.childHeader i).count + 1) +
    12*size (sched i) + K*((8*shape+9)*(8*V) + 2*shape) ≤
    t i + u i + (F + 40*C + 12*shape + K*(8*(8*shape+9)+2*shape))*P
  have re : (F + 40*C + 12*shape + K*(8*(8*shape+9)+2*shape))*P =
      F*P + 40*(C*P) + 12*(shape*P) + K*((8*(8*shape+9)+2*shape)*P) := by ring
  calc
    _ ≤ t i + u i + (F*P + 40*(C*P) + 12*(shape*P) + K*((8*shape+9)*(8*P) + 2*shape*P)) := by
      omega
    _ = _ := by rw [re, e]

private theorem chartTab_finRange {X Y : Type} (s : Series X) (f : X → Y) :
    s.tab f = (List.finRange s.count).map (fun j => f (s.follow j)) := by
  apply List.ext_getElem
  · simp
  · intro j hj hk
    rw [Series.get s f (⟨j, by simpa using hj⟩ : Fin s.count) hj, Series.index_symm]
    simp

/-- The shift actually read by the row indexed by the destination wing. -/
def nativeOrdinalDisplacement (sched : ChartCoefficientSchedule) (s : Slice)
    (k : ℕ) : Word :=
  let h := chartHeader sched s
  chartOrdinalShift (h.2.1, OAI.Computability.IntegerMultiplication.Bits.phrase h.1.length k, h.2.2)

open OAI.Computability.IntegerMultiplication.Bits (value value_lt) in
/-- Exact address read by the native ordinal pass. The spectator and row
coordinates stay fixed; the source wing is the live modularly shifted column. -/
theorem nativeOrdinalPass_read (sched : ChartCoefficientSchedule) (s : Slice) (key : SlotKey s)
    (k j : Fin (OAI.Computability.IntegerMultiplication.Adic.line 2 s.width).count) :
    let W := OAI.Computability.IntegerMultiplication.Adic.line 2 s.width
    let h := chartHeader sched s
    let d := nativeOrdinalDisplacement sched s k.val
    ((ordinalChartPass h (chartRows s (nativeResidues s) key))[k.val]!)[j.val]! =
      nativeResidues s (chartAddress s (key, (W.follow k,
        W.follow ⟨(j.val + value d) % W.count, Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)⟩))) := by
  intro W h d
  let rows := chartRows s (nativeResidues s) key
  have length : rows.length = W.count := by
    rw [chartRows_length, line_count]
  have lenHeader : rows.length = 2^h.1.length := by
    rw [chartRows_length, chartHeader_rowOrdinal]
  let idx : Fin rows.length := Fin.cast length.symm k
  have row := ordinalChartPass_get h rows lenHeader idx
  change (ordinalChartPass h rows)[k.val]! = translateSlot (d, rows[k.val]'idx.isLt) at row
  have get : rows[k.val]'idx.isLt = chartEntry s (nativeResidues s) key (W.follow k) := by
    change (W.tab (fun l => chartEntry s (nativeResidues s) key l))[k.val]'idx.isLt = _
    rw [Series.get W _ k idx.isLt, Series.index_symm]
  rw [row, get, chartEntry, chartTab_finRange]
  have fits := value_lt d
  have wd : d.length = s.width := by
    change (chartOrdinalShift _).length = _
    exact (chartRationalShift_spec h.2.1 _).1.trans (chartHeader_width sched s)
  rw [wd] at fits
  have exactCount : W.count = 2^s.width := line_count ..
  exact translateSlot_address _ d (exactCount.symm ▸ fits.le) j

/-- Unlike the prepared descriptors, the shifted payload itself occupies no
more space than the original spectator matrices. -/
theorem nativeOrdinalPass_size (sched : ChartCoefficientSchedule) (s : Slice) :
    size ((nativeOrdinalChartBatch sched s).val.1.map (List.map (ChartRow.translate chartOrdinalShift))) =
      size (nativeChartMatrices s) := by
  let f := chartRows s (nativeResidues s)
  let h := chartHeader sched s
  change size (((spectator s).tab (fun key => prepareOrdinalRows (h,f key))).map
    (List.map (ChartRow.translate chartOrdinalShift))) = size ((spectator s).tab f)
  rw [Series.map_tab]
  have aux (keys : List (SlotKey s)) :
      size (keys.map (fun key => ordinalChartPass h (f key))) = size (keys.map f) := by
    induction keys with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.map_cons, size_cons, ih]
      have len : (f k).length = 2^h.1.length := keyBank_complete sched s (nativeResidues s) k
      rw [ordinalChartPass_size h (f k) len]
  exact aux (spectator s).explore

end AdaptiveTape.InterchangeNativeChartRegroup

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.chartHeaderCopies_bounded
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.prepareCompleteCharts_task
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativePrepareCharts_task
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.completeChartBudget_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartMatrices_size_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeCompleteChartBudget_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.segmentMatrices_bounded
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeMatrixSchedule_size_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeSegmentTask

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartMatricesTask
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartMatricesBudget_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeAttachChartHeader_task
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeOrdinalCharts_task
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.ordinalChartBatch_task
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeOrdinalShift_task
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeSourceChartStage
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartHeaders_le_volume
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartVolume_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeSourceChartBudget_parent
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeOrdinalPass_read
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeOrdinalPass_size

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartTransposeTask
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.transposeAtPrefix_size_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.prefixRectBudget_le
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.transposePrefixInput_volume_bounded
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.spectatorTransposeTask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
