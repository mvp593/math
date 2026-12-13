/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeExceptional
import AdaptiveWalshChargedWireCommand
import ScalingRunWords
import ChartBatch
import OAI.Computability.NearSquareRoot.BoundedProduct
import OAI.Computability.IntegerMultiplication.Staff.Nat

/-! # Runtime charged-row producer

Enumerate binary support words from the unary header. For each admitted
support, enumerate exactly the binary assignment codes of width `b * |S|`.
The emitted row ABI is the header plus the two packed words consumed by
`walshChargedWireEmit`. -/

namespace AdaptiveTape




open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot.Space





abbrev WalshChargedHeader := WalshChargedWireHeader
abbrev WalshChargedSupportInput := WalshChargedHeader × Word

private def supportWeight (p : WalshChargedSupportInput) : ℕ := p.2.count true
private def supportLimit (p : WalshChargedSupportInput) : ℕ := p.1.2.2.length
private def assignmentWidth (p : WalshChargedSupportInput) : ℕ :=
  p.1.2.1.length * supportWeight p

private def activeBitsTally (p : WalshChargedSupportInput) : Tally :=
  (p.2.filter id).map (fun _ => ())

private theorem activeBitsTally_poly : Poly activeBitsTally := by
  have filter : Poly (List.filter id) := Poly.filter id (by fun_prop)
  have filtered : Poly (fun p : WalshChargedSupportInput => p.2.filter id) :=
    (Easy.snd (X := WalshChargedHeader) (Y := Word)).poly.compose filter
  have unit : Poly (fun _ : Bool => ()) := by fun_prop
  have unitMap : Poly (fun xs : Word => xs.map (fun _ => ())) :=
    Poly.maps (fun _ : Bool => ()) unit
  exact filtered.compose unitMap

private theorem activeBitsTally_length (bits : Word) :
    ((bits.filter id).map (fun _ => ())).length = bits.count true := by
  have countFilter : (bits.filter id).length = bits.count true := by
    induction bits with
    | nil => rfl
    | cons bit bits ih => cases bit <;> simp [ih]
  simp [countFilter]

private def tallyStrictLt (p : Tally × Tally) : Bool :=
  !(cutLists p).2.isEmpty

private theorem tallyStrictLt_easy : Easy tallyStrictLt := by
  have cut : Easy (cutLists (X := Unit)) := easy_cut Easy.identity
  have pick : Easy (fun p : Tally × Tally =>
      Iter.pick false (p.2.map (fun _ => true), ([] : Tally))) := by
    have pack : Easy (fun p : Tally × Tally =>
        (p.2.map (fun _ => true), ([] : Tally))) := by fun_prop
    exact pack.compose (Iter.facile false)
  have eq : (fun p => Iter.pick false ((cutLists p).2.map (fun _ => true),
      ([] : Tally))) = tallyStrictLt := by
    funext p
    unfold tallyStrictLt
    cases (cutLists p).2 <;> rfl
  rw [← eq]
  exact cut.compose pick

private theorem tallyStrictLt_eq (x y : Tally) :
    tallyStrictLt (x,y) = decide (x.length < y.length) := by
  by_cases h : x.length < y.length
  · have hd : y.drop x.length ≠ [] := fun he => (Nat.not_le_of_lt h) (List.drop_eq_nil_iff.mp he)
    simp [tallyStrictLt, cutLists, h, List.isEmpty_eq_false_iff.mpr hd]
  · simp [tallyStrictLt, cutLists, h, List.drop_eq_nil_of_le (Nat.le_of_not_lt h)]

private def tallyNotLt (p : Tally × Tally) : Bool :=
  bif tallyStrictLt p then false else true

private theorem tallyNotLt_poly : Poly tallyNotLt :=
  Poly.choose tallyStrictLt_easy.poly (Easy.const false).poly (Easy.const true).poly

private def supportFitsHeader (p : WalshChargedSupportInput) : Bool :=
  tallyNotLt (p.1.2.2, activeBitsTally p)

private theorem supportFitsHeader_poly : Poly supportFitsHeader := by
  have left : Poly (fun p : WalshChargedSupportInput => p.1.2.2) := by fun_prop
  have shape : Poly (fun p : WalshChargedSupportInput =>
      (p.1.2.2, activeBitsTally p)) := left.pair activeBitsTally_poly
  exact shape.compose tallyNotLt_poly

@[simp] private theorem supportFitsHeader_eq (p : WalshChargedSupportInput) :
    supportFitsHeader p = decide (p.2.count true ≤ p.1.2.2.length) := by
  unfold supportFitsHeader
  unfold tallyNotLt
  rw [tallyStrictLt_eq]
  rw [show (activeBitsTally p).length = p.2.count true by
    exact activeBitsTally_length p.2]
  by_cases h : p.2.count true ≤ p.1.2.2.length
  · simp [h, Nat.not_lt.mpr h]
  · have h' : p.1.2.2.length < p.2.count true := Nat.lt_of_not_ge h
    simp [h, h']

private def assignmentWidthTally (p : WalshChargedSupportInput) : Tally :=
  ((activeBitsTally p).map (fun _ => p.1.2.1)).flatten

private theorem assignmentWidthTally_poly : Poly assignmentWidthTally := by
  have width : Poly (fun p : WalshChargedSupportInput => p.1.2.1) := by fun_prop
  have prepare : Poly (fun p : WalshChargedSupportInput => (activeBitsTally p, p.1.2.1)) :=
    activeBitsTally_poly.pair width
  have copied : Poly (fun p : Tally × Tally => (p.1.map fun _ => p.2).flatten) :=
    (Packed.chamber (X := Tally)).compose Easy.flatten.poly
  exact prepare.compose copied

@[simp] private theorem assignmentWidthTally_length (p : WalshChargedSupportInput) :
    (assignmentWidthTally p).length = assignmentWidth p := by
  have flatLen (n : ℕ) :
      (List.replicate n p.1.2.1).flatten.length = n * p.1.2.1.length := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
      rw [Nat.succ_mul]
      omega
  rw [assignmentWidthTally, show
    (activeBitsTally p).map (fun _ => p.1.2.1) =
      List.replicate (activeBitsTally p).length p.1.2.1 by simp]
  rw [flatLen]
  change ((p.2.filter id).map (fun _ => ())).length * p.1.2.1.length = _
  rw [activeBitsTally_length p.2]
  simp [assignmentWidth, supportWeight, Nat.mul_comm]

/-- Construct the width tally by copying the supplied unary letter width once
per active support bit. `Packed.chamber` pays for the replicated rows and
`Easy.flatten` joins them into the single unary extent consumed by the binary
assignment enumerator. -/
theorem walshChargedAssignmentWidth_bounded :
    ∃ C d : ℕ,
      let prepTime (p : WalshChargedSupportInput) := C * (size p + 1)^d
      let genTime (p : WalshChargedSupportInput) :=
        12 * (assignmentWidth p + 1) * 2^(assignmentWidth p)
      BoundedTask (fun p => prepTime p + genTime p)
        (fun p => max ((send p).count + prepTime p)
          ((send (assignmentWidthTally p)).count + genTime p))
        (fun p => send p) (fun p => send (scalingRunWords (assignmentWidth p))) := by
  obtain ⟨_, ⟨d, C, hbound⟩, prepareTask⟩ := assignmentWidthTally_poly
  let prepare := BoundedTask.of_time (prepareTask.mono hbound)
  let generate := BoundedTask.of_time
    (scalingRunWords_task.on (fun p : WalshChargedSupportInput => assignmentWidthTally p))
  have generate' : BoundedTask
      (fun p => 12 * (assignmentWidth p + 1) * 2^(assignmentWidth p))
      (fun p => (send (assignmentWidthTally p)).count +
        12 * (assignmentWidth p + 1) * 2^(assignmentWidth p))
      (fun p => send (assignmentWidthTally p))
      (fun p => send (scalingRunWords (assignmentWidth p))) := by
    exact generate.conform (fun p => by simp [assignmentWidthTally_length])
      (fun p => by simp [assignmentWidthTally_length]) (fun p => rfl)
      (fun p => by simp [assignmentWidthTally_length])
  refine ⟨C,d,?_⟩
  dsimp only
  exact (prepare.compose generate').conform
    (fun p => rfl) (fun p => by simp [prepare, BoundedTask.of_time])
    (fun p => rfl) (fun p => rfl)

private def assignmentWordBank (width : Tally) : List Word :=
  scalingRunWords width.length

private def assignmentBankTime (width : Tally) : ℕ :=
  12 * (width.length + 1) * 2^width.length

private def assignmentBankSpace (width : Tally) : ℕ :=
  (send width).count + assignmentBankTime width

private theorem mem_sum_values_le {α : Type} (f : α → ℕ) (xs : List α)
    {x : α} (hx : x ∈ xs) : f x ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, List.sum_cons]
    rcases hx with hxy | hmem
    · subst y
      exact Nat.le_add_right _ _
    · exact (ih hmem).trans (Nat.le_add_left _ _)

private def assignmentRowTime (C d : ℕ) (p : WalshChargedSupportInput) : ℕ :=
  C * (size p + 1)^d + 12 * (assignmentWidth p + 1) * 2^(assignmentWidth p)

private def assignmentRowSpace (C d : ℕ) (p : WalshChargedSupportInput) : ℕ :=
  max ((send p).count + C * (size p + 1)^d)
    ((send (assignmentWidthTally p)).count +
      12 * (assignmentWidth p + 1) * 2^(assignmentWidth p))

/-- Lift the support-specific width construction and binary enumeration across
an already admitted support list. Its exact table work is the sum of local
polynomial preparation and binary-word generation bounds. -/
theorem walshChargedAssignmentBanksOfSupports_bounded
    (rows : List WalshChargedSupportInput) :
    let output := rows.map (fun p => scalingRunWords (assignmentWidth p))
    ∃ C d : ℕ,
      BoundedTask
        (fun _ : Unit => size rows + size output +
          (∑ j ∈ Finset.range rows.length,
            ((rows[j]?.map (assignmentRowTime C d)).getD 0)))
        (fun _ => size rows + size output +
          (rows.map (fun p => assignmentRowSpace C d p)).sum)
        (fun _ => send rows) (fun _ => send output) := by
  intro output
  obtain ⟨C,d,one⟩ := walshChargedAssignmentWidth_bounded
  let ptime (p : WalshChargedSupportInput) := C * (size p + 1)^d
  let gtime (p : WalshChargedSupportInput) :=
    12 * (assignmentWidth p + 1) * 2^(assignmentWidth p)
  let stime (p : WalshChargedSupportInput) := assignmentRowSpace C d p
  have one' : BoundedTask (fun p => ptime p + gtime p) stime
      (fun p => send p) (fun p => send (scalingRunWords (assignmentWidth p))) := by
    simpa [ptime,gtime,stime,assignmentRowSpace] using one
  let input : Unit → List WalshChargedSupportInput := fun _ => rows
  let callInput (p : (i : Unit) × Fin (input i).length) := (input p.1)[p.2.val]
  let work := assignmentRowTime C d
  let room := (rows.map stime).sum
  have call : BoundedTask (fun p => work (callInput p))
      (fun p => stime (callInput p))
      (fun p => send (callInput p))
      (fun p => send (scalingRunWords (assignmentWidth (callInput p)))) := by
    simpa [work, assignmentRowTime, ptime, gtime] using one'.on callInput
  have fits : ∀ (i : Unit) (p : WalshChargedSupportInput), p ∈ input i → stime p ≤ room := by
    intro i p hp
    simpa [input, room] using mem_sum_values_le stime rows hp
  have mapped := boundedRowMapEncoded input id
    (fun p => scalingRunWords (assignmentWidth p)) work stime (fun _ => room) call fits
  refine ⟨C,d,?_⟩
  exact mapped.conform
    (fun i => by simp [input, output, work, assignmentRowTime, assignmentWidth])
    (fun i => by simp [input, output, room, stime, assignmentRowSpace])
    (fun i => by simp [input, List.map_id_fun])
    (fun i => by simp [input, output])

/-- Input-parametric version of the variable support-row dispatcher. This can
compose directly after the runtime header filter, rather than requiring a
statically supplied support list. -/
theorem walshChargedAssignmentBanksOfSupportStream_bounded
    {I : Type*} [Codec I] (rows : I → List WalshChargedSupportInput) :
    ∃ C d : ℕ,
      let output (i : I) := (rows i).map
        (fun p => scalingRunWords (assignmentWidth p))
      BoundedTask
        (fun i => size (rows i) + size (output i) +
          (∑ j ∈ Finset.range (rows i).length,
            (((rows i)[j]?.map (assignmentRowTime C d)).getD 0)))
        (fun i => size (rows i) + size (output i) +
          ((rows i).map (assignmentRowSpace C d)).sum)
        (fun i => send (rows i)) (fun i => send (output i)) := by
  obtain ⟨C,d,one⟩ := walshChargedAssignmentWidth_bounded
  let ptime (p : WalshChargedSupportInput) := C * (size p + 1)^d
  let gtime (p : WalshChargedSupportInput) :=
    12 * (assignmentWidth p + 1) * 2^(assignmentWidth p)
  let stime (p : WalshChargedSupportInput) := assignmentRowSpace C d p
  have one' : BoundedTask (fun p => ptime p + gtime p) stime
      (fun p => send p) (fun p => send (scalingRunWords (assignmentWidth p))) := by
    simpa [ptime,gtime,stime,assignmentRowSpace] using one
  let callInput (p : (i : I) × Fin (rows i).length) := (rows p.1)[p.2.val]
  let work := assignmentRowTime C d
  let room (i : I) := ((rows i).map stime).sum
  have call : BoundedTask (fun p => work (callInput p))
      (fun p => stime (callInput p))
      (fun p => send (callInput p))
      (fun p => send (scalingRunWords (assignmentWidth (callInput p)))) := by
    simpa [work, assignmentRowTime, ptime, gtime] using one'.on callInput
  have fits : ∀ (i : I) (p : WalshChargedSupportInput), p ∈ rows i →
      stime p ≤ room i := by
    intro i p hp
    simpa [room] using mem_sum_values_le stime (rows i) hp
  have mapped := boundedRowMapEncoded rows id
    (fun p => scalingRunWords (assignmentWidth p)) work stime room call fits
  refine ⟨C,d,?_⟩
  intro output
  exact mapped.conform
    (fun i => by simp [output, work, assignmentRowTime, assignmentWidth])
    (fun i => by
      change size (List.map id (rows i)) + size (output i) +
          ((rows i).map stime).sum =
        size (rows i) + size (output i) +
          ((rows i).map (assignmentRowSpace C d)).sum
      simp [List.map_id_fun, stime])
    (fun i => by simp [List.map_id_fun])
    (fun i => rfl)

/-- Materialize assignment-code banks for rows whose unary code widths have
already been supplied. This is the checked variable-width row dispatcher;
the caller pays separately to construct and align those unary widths. -/
theorem walshChargedAssignmentBanks_bounded (rows : List Tally) :
    let output := rows.map assignmentWordBank
    BoundedTask
      (fun _ : Unit => size rows + size output +
        (∑ j ∈ Finset.range rows.length,
          ((rows[j]?.map assignmentBankTime).getD 0)))
      (fun _ => size rows + size output + (rows.map assignmentBankSpace).sum)
      (fun _ => send rows) (fun _ => send output) := by
  let input : Unit → List Tally := fun _ => rows
  let generate := BoundedTask.of_time
    (scalingRunWords_task.on (fun p : (i : Unit) × Fin (input i).length =>
      (input p.1)[p.2.val]))
  have gen : BoundedTask
      (fun p : (i : Unit) × Fin (input i).length =>
        assignmentBankTime (input p.1)[p.2.val])
      (fun p => assignmentBankSpace (input p.1)[p.2.val])
      (fun p => send (input p.1)[p.2.val])
      (fun p => send (assignmentWordBank ((input p.1)[p.2.val]))) := by
    exact generate.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  have room : ∀ (i : Unit) (r : Tally), r ∈ input i →
      assignmentBankSpace r ≤ (rows.map assignmentBankSpace).sum := by
    intro i r hr
    simpa [input] using mem_sum_values_le assignmentBankSpace rows hr
  have mapped := boundedRowMapEncoded input id assignmentWordBank
    assignmentBankTime assignmentBankSpace
    (fun _ => (rows.map assignmentBankSpace).sum) gen room
  simpa [input, List.map_id_fun, assignmentWordBank] using mapped

/-- Generate all assignment code words for one runtime support mask. -/
def walshChargedAssignmentsForSupport (p : WalshChargedSupportInput) :
    List WalshChargedWireRuntimeDescriptor :=
  if supportWeight p ≤ supportLimit p then
    (scalingRunWords (assignmentWidth p)).map fun a => (p.1, (p.2, a))
  else []

/-- Generate support masks in binary order and flat-map their assignment
codes. This is the intended runtime producer from only `(L,b,t)`. -/
def walshChargedHeaderProducer (h : WalshChargedHeader) :
    List WalshChargedWireRuntimeDescriptor :=
  ((scalingRunWords h.1.length).filter fun s => decide (s.count true ≤ h.2.2.length)).flatMap
    fun s => walshChargedAssignmentsForSupport (h, s)

/-- The admitted support stream and its unary assignment widths. -/
def walshChargedAdmittedSupportWords (h : WalshChargedHeader) : List Word :=
  (scalingRunWords h.1.length).filter fun s => decide (s.count true ≤ h.2.2.length)

private def emitAdmittedSupportRow
    (p : WalshChargedHeader × Word) : List WalshChargedSupportInput :=
  bif supportFitsHeader p then [p] else []

private theorem emitAdmittedSupportRow_poly : Poly emitAdmittedSupportRow := by
  have keep : Easy (fun p : WalshChargedHeader × Word => [p]) := by fun_prop
  exact Poly.choose supportFitsHeader_poly keep.poly (Easy.const []).poly

/-- Filter a generated support bank against its runtime charge limit, retaining
the header in every admitted row. This is the executable row constructor used
before variable assignment widths are materialized. -/
def walshChargedAdmittedSupportInputs
    (p : WalshChargedHeader × List Word) : List WalshChargedSupportInput :=
  (polyPush emitAdmittedSupportRow p).flatten

theorem walshChargedAdmittedSupportInputs_poly :
    Poly walshChargedAdmittedSupportInputs := by
  change Poly (fun p : WalshChargedHeader × List Word =>
    (polyPush emitAdmittedSupportRow p).flatten)
  exact (Poly.push (([] : Tally), (([] : Tally), ([] : Tally))) ([] : Word)
    emitAdmittedSupportRow_poly).compose Easy.flatten.poly

/-- Runtime polynomial bound for attaching the runtime charge test to an
already generated support-word stream. -/
theorem walshChargedAdmittedSupportInputs_bounded :
    ∃ C d : ℕ,
      let budget (p : WalshChargedHeader × List Word) := C * (size p + 1)^d
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshChargedAdmittedSupportInputs p)) := by
  obtain ⟨_, ⟨d, C, hbound⟩, task⟩ := walshChargedAdmittedSupportInputs_poly
  refine ⟨C,d,?_⟩
  let budget (p : WalshChargedHeader × List Word) := C * (size p + 1)^d
  exact (BoundedTask.of_time (task.mono hbound)).conform
    (fun p => rfl) (fun p => by simp [size]) (fun p => rfl) (fun p => rfl)

private def admittedSupportInputsFromStream
    (p : List Word × (WalshChargedHeader × Tally)) :
      List WalshChargedSupportInput :=
  walshChargedAdmittedSupportInputs (p.2.1,p.1)

private theorem admittedSupportInputsFromStream_poly :
    Poly admittedSupportInputsFromStream := by
  have prep : Easy (fun p : List Word × (WalshChargedHeader × Tally) =>
      (p.2.1,p.1)) := by
    fun_prop
  exact prep.poly.compose walshChargedAdmittedSupportInputs_poly

private theorem admittedSupportInputsFromStream_bounded :
    ∃ C d : ℕ,
      let budget (p : List Word × (WalshChargedHeader × Tally)) :=
        C * (size p + 1)^d
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (admittedSupportInputsFromStream p)) := by
  obtain ⟨_, ⟨d,C,hbound⟩, task⟩ := admittedSupportInputsFromStream_poly
  refine ⟨C,d,?_⟩
  let budget (p : List Word × (WalshChargedHeader × Tally)) :=
    C * (size p + 1)^d
  exact (BoundedTask.of_time (task.mono hbound)).conform
    (fun p => rfl) (fun p => by simp [size]) (fun p => rfl) (fun p => rfl)

private theorem walshChargedAdmittedSupportInputs_map
    (h : WalshChargedHeader) (supports : List Word) :
    walshChargedAdmittedSupportInputs (h,supports) =
      (supports.filter (fun s => decide (s.count true ≤ h.2.2.length))).map
        (fun s => (h,s)) := by
  induction supports with
  | nil => rfl
  | cons s supports ih =>
    change emitAdmittedSupportRow (h,s) ++
      walshChargedAdmittedSupportInputs (h,supports) = _
    rw [ih]
    by_cases hs : s.count true ≤ h.2.2.length
    · simp [emitAdmittedSupportRow, supportFitsHeader_eq, hs]
    · simp [emitAdmittedSupportRow, supportFitsHeader_eq, hs]

/-- The executable support filter agrees exactly with the admitted masks in
binary enumeration order. -/
theorem walshChargedAdmittedSupportInputs_eq (h : WalshChargedHeader) :
    walshChargedAdmittedSupportInputs (h, scalingRunWords h.1.length) =
      (walshChargedAdmittedSupportWords h).map (fun s => (h,s)) := by
  rw [walshChargedAdmittedSupportInputs_map]
  rfl

def walshChargedAdmittedAssignmentWidths (h : WalshChargedHeader) : List Tally :=
  (walshChargedAdmittedSupportWords h).map
    (fun s => tally (h.2.1.length * s.count true))

def walshChargedAdmittedAssignmentBanks (h : WalshChargedHeader) : List (List Word) :=
  (walshChargedAdmittedAssignmentWidths h).map assignmentWordBank

/-- The row-driven dispatcher emits the same assignment-code banks as the
specification's admitted support list. -/
theorem walshChargedAdmittedSupportInputs_assignmentBanks
    (h : WalshChargedHeader) :
    (walshChargedAdmittedSupportInputs
      (h, scalingRunWords h.1.length)).map
        (fun p => scalingRunWords (assignmentWidth p)) =
      walshChargedAdmittedAssignmentBanks h := by
  rw [walshChargedAdmittedSupportInputs_eq]
  simp [walshChargedAdmittedAssignmentBanks, walshChargedAdmittedAssignmentWidths,
    assignmentWidth, assignmentWordBank, supportWeight]

/-- Reattach the support masks after per-row binary assignment enumeration. -/
def walshChargedDescriptorRowsFromBanks (h : WalshChargedHeader)
    (banks : List (List Word)) : List WalshChargedWireRuntimeDescriptor :=
  (walshChargedAdmittedSupportWords h).zip banks |>.flatMap fun row =>
    row.2.map fun a => (h, (row.1, a))

/-- Reattach runtime support descriptors to assignment banks without
regenerating or filtering the support stream. -/
private def walshChargedTagAssignment
    (q : WalshChargedSupportInput × Word) : WalshChargedWireRuntimeDescriptor :=
  Prod.mk q.1.1 (Prod.mk q.1.2 q.2 : Word × Word)

private theorem walshChargedTagAssignment_easy : Easy walshChargedTagAssignment := by
  unfold walshChargedTagAssignment
  fun_prop

private theorem walshChargedTrimZip_eq_zip
    {X Y : Type} (xs : List X) (ys : List Y) (c : X) (d : Y)
    (h : xs.length = ys.length) :
    (cutLists (ruler xs, zipSafe c d (xs, ys))).1 = xs.zip ys := by
  have hzip : (xs ++ List.replicate ys.length c).zip
      (ys ++ List.replicate xs.length d) =
      xs.zip ys ++ (List.replicate ys.length c).zip
        (List.replicate xs.length d) := by
    exact List.zip_append h
  rw [cutLists, ruler_length, zipSafe, hzip]
  change (xs.zip ys ++ (List.replicate ys.length c).zip
    (List.replicate xs.length d)).take xs.length = xs.zip ys
  have hzlen : (xs.zip ys).length = xs.length := by simp [h]
  rw [← hzlen]
  exact List.take_append_length

def walshChargedReattachDescriptorBanks
    (p : List WalshChargedSupportInput × List (List Word)) :
      List WalshChargedWireRuntimeDescriptor :=
  ((cutLists (ruler p.1,
      zipSafe (([],([],[])),([] : Word)) ([] : List Word) p)).1.map
    (fun row => Code.polyPush walshChargedTagAssignment row)).flatten

theorem walshChargedReattachDescriptorBanks_eq_zip
    (rows : List WalshChargedSupportInput) (banks : List (List Word))
    (h : rows.length = banks.length) :
    walshChargedReattachDescriptorBanks (rows,banks) =
      (rows.zip banks).flatMap fun row => Code.polyPush walshChargedTagAssignment row := by
  unfold walshChargedReattachDescriptorBanks
  rw [walshChargedTrimZip_eq_zip rows banks _ _ h]
  rfl

theorem walshChargedReattachDescriptorBanks_poly :
    Poly walshChargedReattachDescriptorBanks := by
  have tagOne := walshChargedTagAssignment_easy
  have tag : Poly (fun row : WalshChargedSupportInput × List Word =>
      Code.polyPush walshChargedTagAssignment row) := by
    exact Poly.push (A := WalshChargedSupportInput) (S := Word)
        (T := WalshChargedWireRuntimeDescriptor)
        (a := ((([] : Tally), (([] : Tally), ([] : Tally))), ([] : Word)))
        (b := ([] : Word))
        (f := walshChargedTagAssignment) tagOne.poly
  let rowFn := fun row : WalshChargedSupportInput × List Word =>
    Code.polyPush walshChargedTagAssignment row
  have rows : Poly (fun rs : List (WalshChargedSupportInput × List Word) =>
      rs.map rowFn) := Poly.maps rowFn tag
  have trim : Easy (fun p : List WalshChargedSupportInput × List (List Word) =>
      (cutLists (ruler p.1,
        zipSafe (([],([],[])),([] : Word)) ([] : List Word) p)).1) :=
    (easy_cut ((Easy.fst.ruler).pair
      (Easy.zipSafe (([],([],[])),([] : Word)) ([] : List Word)))).fstCompose
  exact trim.poly
    |>.compose rows
    |>.compose Easy.flatten.poly

/-- The descriptor-reattachment pass is polynomial in its paired table size,
with the postprocessing ledger charged after both tables are resident. -/
theorem walshChargedReattachDescriptorBanks_bounded :
    ∃ C d : ℕ,
      let budget (p : List WalshChargedSupportInput × List (List Word)) :=
        C * (size p + 1)^d
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshChargedReattachDescriptorBanks p)) := by
  obtain ⟨_,⟨d,C,hbound⟩,task⟩ := walshChargedReattachDescriptorBanks_poly
  refine ⟨C,d,?_⟩
  let budget (p : List WalshChargedSupportInput × List (List Word)) :=
    C * (size p + 1)^d
  exact (BoundedTask.of_time (task.mono hbound)).conform
    (fun _ => rfl) (fun p => by simp [size]) (fun _ => rfl) (fun _ => rfl)

/-- Reattach support identities to variable-width assignment banks produced
for the same ordered support stream. The only extra passes are the two input
copies, pair reordering, and the bounded descriptor tagging pass. -/
theorem walshChargedDescriptorRowsFromSupports_bounded
    {I : Type*} [Codec I] (rows : I → List WalshChargedSupportInput) :
    ∃ time space,
      BoundedTask time space (fun i => send (rows i))
        (fun i => send (walshChargedReattachDescriptorBanks
          (rows i, (rows i).map fun p => scalingRunWords (assignmentWidth p)))) := by
  obtain ⟨C,d,dispatch⟩ := walshChargedAssignmentBanksOfSupportStream_bounded
    (fun p : List WalshChargedSupportInput × List WalshChargedSupportInput => p.1)
  let duplicate (xs : List WalshChargedSupportInput) := (xs,xs)
  have duplicateEasy : Easy duplicate := by fun_prop
  let duplicateTask := BoundedTask.of_time
    ((duplicateEasy : Computes size duplicate).on rows)
  let kept := BoundedTask.left dispatch (fun p => send p.2)
  have kept' : BoundedTask
      (fun p : List WalshChargedSupportInput × List WalshChargedSupportInput =>
        size p.1 + size (p.1.map (fun q => scalingRunWords (assignmentWidth q))) +
          (∑ j ∈ Finset.range p.1.length,
            ((p.1[j]?.map (assignmentRowTime C d)).getD 0)))
      (fun p => size p.1 + size (p.1.map (fun q => scalingRunWords (assignmentWidth q))) +
          ((p.1.map (assignmentRowSpace C d)).sum + (send p.2).count))
      (fun p => send p) (fun p => send
        (p.1.map (fun q => scalingRunWords (assignmentWidth q)), p.2)) := by
    exact kept.conform (fun _ => rfl) (fun p => by simp [duplicate]; omega)
      (fun _ => by simp [send_prod]) (fun _ => by simp [send_prod])
  have swapEasy : Easy (fun p : List (List Word) × List WalshChargedSupportInput =>
      (p.2,p.1)) := by fun_prop
  let swapTask := BoundedTask.of_time (swapEasy : Computes size
    (fun p : List (List Word) × List WalshChargedSupportInput => (p.2,p.1)))
  obtain ⟨R,e,reattach⟩ := walshChargedReattachDescriptorBanks_bounded
  let duplicateRows := fun i : I => (rows i, rows i)
  let keptFromRows := kept'.on duplicateRows
  let total := duplicateTask.compose keptFromRows
  let reattach' := reattach.on
    (fun p : List (List Word) × List WalshChargedSupportInput => (p.2,p.1))
  let finish := (swapTask.compose reattach').on
    (fun i : I => ((rows i).map fun p => scalingRunWords (assignmentWidth p), rows i))
  let final := total.compose finish
  exact ⟨_,_,final⟩

theorem walshChargedHeaderProducer_fromAssignmentBanks (h : WalshChargedHeader) :
    walshChargedDescriptorRowsFromBanks h (walshChargedAdmittedAssignmentBanks h) =
      walshChargedHeaderProducer h := by
  let ss := walshChargedAdmittedSupportWords h
  let f (s : Word) := scalingRunWords (h.2.1.length * s.count true)
  have zipMap (xs : List Word) : xs.zip (xs.map f) = xs.map (fun s => (s, f s)) := by
    induction xs with
    | nil => simp
    | cons s xs ih => simp [ih]
  have banks : walshChargedAdmittedAssignmentBanks h = ss.map f := by
    simp [walshChargedAdmittedAssignmentBanks, walshChargedAdmittedAssignmentWidths,
      assignmentWordBank, ss, f, tally_length]
  have valid (s : Word) (hs : s ∈ ss) : s.count true ≤ h.2.2.length := by
    have hs' := List.mem_filter.mp hs
    exact of_decide_eq_true hs'.2
  have align (xs : List Word) (hx : ∀ s ∈ xs, s.count true ≤ h.2.2.length) :
      (xs.map (fun s => (s, f s))).flatMap
          (fun row => row.2.map (fun a => (h, (row.1, a)))) =
        xs.flatMap (fun s => walshChargedAssignmentsForSupport (h,s)) := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      have hs := hx s (by simp)
      have htail : ∀ z ∈ xs, z.count true ≤ h.2.2.length := by
        intro z hz
        exact hx z (by simp [hz])
      simp only [List.map_cons, List.flatMap_cons]
      have one : (f s).map (fun a => (h, (s, a))) =
          walshChargedAssignmentsForSupport (h,s) := by
        simp [walshChargedAssignmentsForSupport, assignmentWidth, supportWeight,
          supportLimit, f, hs]
      rw [one, ih htail]
  unfold walshChargedDescriptorRowsFromBanks
  rw [banks, zipMap]
  change (ss.map (fun s => (s, f s))).flatMap
      (fun row => row.2.map (fun a => (h, (row.1, a)))) = _
  unfold walshChargedHeaderProducer
  have hvalid : ∀ s ∈ ss, s.count true ≤ h.2.2.length := by
    intro s hs
    exact valid s hs
  rw [align ss hvalid]
  rfl

theorem walshChargedReattachDescriptorBanks_eq_rowsFromBanks
    (h : WalshChargedHeader) (ss : List Word) (banks : List (List Word))
    (hss : ss = walshChargedAdmittedSupportWords h)
    (hlen : ss.length = banks.length) :
    walshChargedReattachDescriptorBanks (ss.map fun s => (h,s), banks) =
      walshChargedDescriptorRowsFromBanks h banks := by
  subst ss
  have zipMap (xs : List Word) (ys : List (List Word))
      (heq : xs.length = ys.length) :
      (xs.map (fun s => (h,s))).zip ys =
        (xs.zip ys).map (fun row => ((h,row.1),row.2)) := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp at heq ⊢
    | cons s xs ih =>
      cases ys with
      | nil => simp at heq
      | cons b ys =>
        simp only [List.map_cons, List.zip_cons_cons]
        congr 1
        exact ih ys (by simpa using heq)
  rw [walshChargedReattachDescriptorBanks_eq_zip]
  · rw [zipMap (walshChargedAdmittedSupportWords h) banks hlen]
    rw [List.flatMap_map]
    unfold walshChargedDescriptorRowsFromBanks
    rfl
  · simp [hlen]

theorem walshChargedReattachAdmittedHeader_correct (h : WalshChargedHeader) :
    walshChargedReattachDescriptorBanks
      (walshChargedAdmittedSupportInputs (h, scalingRunWords h.1.length),
        (walshChargedAdmittedSupportInputs
          (h, scalingRunWords h.1.length)).map
            (fun p => scalingRunWords (assignmentWidth p))) =
      walshChargedHeaderProducer h := by
  let ss := walshChargedAdmittedSupportWords h
  let rows := walshChargedAdmittedSupportInputs (h, scalingRunWords h.1.length)
  let banks := rows.map (fun p => scalingRunWords (assignmentWidth p))
  have rowsEq : rows = ss.map (fun s => (h,s)) := by
    exact walshChargedAdmittedSupportInputs_eq h
  have sameLength : ss.length = banks.length := by
    simp [banks, rowsEq]
  have attached := walshChargedReattachDescriptorBanks_eq_rowsFromBanks
    h ss banks rfl sameLength
  change walshChargedReattachDescriptorBanks (rows,banks) = _
  rw [rowsEq]
  rw [attached]
  have bankSpec : banks = walshChargedAdmittedAssignmentBanks h := by
    exact walshChargedAdmittedSupportInputs_assignmentBanks h
  rw [bankSpec]
  exact walshChargedHeaderProducer_fromAssignmentBanks h

theorem walshChargedAssignmentsForSupport_length (p : WalshChargedSupportInput) :
    (walshChargedAssignmentsForSupport p).length ≤
      2 ^ (p.1.2.1.length * p.1.2.2.length) := by
  unfold walshChargedAssignmentsForSupport assignmentWidth supportWeight supportLimit
  split_ifs with h
  · simp only [List.length_map, scalingRunWords_length, if_pos h]
    exact Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.mul_le_mul_left _ h)
  · simp

theorem walshChargedHeaderProducer_length_le (h : WalshChargedHeader) :
    (walshChargedHeaderProducer h).length ≤
      2^h.1.length * 2^(h.2.1.length * h.2.2.length) := by
  unfold walshChargedHeaderProducer
  have each (s : Word) :
      (walshChargedAssignmentsForSupport (h,s)).length ≤
        2^(h.2.1.length * h.2.2.length) := by
    exact walshChargedAssignmentsForSupport_length (h,s)
  have flat (xs : List Word) :
      (xs.flatMap fun s => walshChargedAssignmentsForSupport (h,s)).length ≤
        xs.length * 2^(h.2.1.length * h.2.2.length) := by
    induction xs with
    | nil => simp
    | cons s xs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_cons]
      calc
        (walshChargedAssignmentsForSupport (h,s)).length +
            (xs.flatMap fun s => walshChargedAssignmentsForSupport (h,s)).length ≤
            2^(h.2.1.length * h.2.2.length) +
              xs.length * 2^(h.2.1.length * h.2.2.length) := Nat.add_le_add (each s) ih
        _ = (xs.length + 1) * 2^(h.2.1.length * h.2.2.length) := by
          rw [Nat.succ_mul, Nat.add_comm]
  have hlen := flat ((scalingRunWords h.1.length).filter
    (fun s => decide (s.count true ≤ h.2.2.length)))
  calc
    _ ≤ ((scalingRunWords h.1.length).filter
        (fun s => decide (s.count true ≤ h.2.2.length))).length *
        2^(h.2.1.length * h.2.2.length) := hlen
    _ ≤ (scalingRunWords h.1.length).length *
        2^(h.2.1.length * h.2.2.length) := by
      exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)
    _ = 2^h.1.length * 2^(h.2.1.length * h.2.2.length) := by simp

/-- The support table generator has the standard pinned binary-word runtime
budget. -/
theorem walshChargedSupportWords_bounded :
    BoundedTask (fun h : WalshChargedHeader => 24 * (h.1.length+1) * 2^h.1.length)
      (fun h => 48 * (h.1.length+1) * 2^h.1.length)
      (fun h => send (tally h.1.length))
      (fun h => send (scalingRunWords h.1.length)) := by
  let raw := BoundedTask.of_time
    (scalingRunWords_task.on (fun h : WalshChargedHeader => tally h.1.length))
  have raw' : BoundedTask
      (fun h : WalshChargedHeader => 12 * (h.1.length + 1) * 2^h.1.length)
      (fun h => (send (tally h.1.length)).count + 12 * (h.1.length + 1) * 2^h.1.length)
      (fun h => send (tally h.1.length))
      (fun h => send (scalingRunWords h.1.length)) := by
    exact raw.conform (fun h => by simp [tally_length])
      (fun h => by simp [tally_length]) (fun _ => rfl) (fun h => by simp [tally_length])
  refine raw'.mono ?_ ?_
  · intro h
    simpa only [Nat.mul_assoc] using
      (Nat.mul_le_mul_right ((h.1.length + 1) * 2^h.1.length)
        (show 12 ≤ 24 by decide))
  · intro h
    have hp : 0 < 2^h.1.length := Nat.two_pow_pos _
    have hl : 1 ≤ h.1.length + 1 := by omega
    have hs : (send (tally h.1.length)).count ≤
        2 * (h.1.length + 1) * 2^h.1.length := by
      change size (tally h.1.length) ≤ _
      rw [size_tally, tally_length]
      have hp' : 1 ≤ 2^h.1.length := Nat.one_le_two_pow
      nlinarith
    nlinarith

/-- Generate supports from the unary header while retaining exactly the
header/height spectator expected by the admission scan. -/
theorem walshChargedAdmittedSupportRows_bounded :
    ∃ time space,
      BoundedTask time space (fun h : WalshChargedHeader => send h)
        (fun h => send (walshChargedAdmittedSupportInputs
          (h, scalingRunWords h.1.length))) := by
  obtain ⟨C,d,admission⟩ := admittedSupportInputsFromStream_bounded
  let generate := BoundedTask.left walshChargedSupportWords_bounded
    (fun h => send (h,ruler h.1))
  let scan := admission.on (fun h : WalshChargedHeader =>
    (scalingRunWords h.1.length,(h,ruler h.1)))
  let middle := generate.compose scan
  let source (h : WalshChargedHeader) :=
    (ruler h.1,(h,ruler h.1))
  have heightEasy : Easy (fun h : WalshChargedHeader => ruler h.1) :=
    Easy.ruler Easy.fst
  have sourceEasy : Easy source := by
    exact heightEasy.pair (Easy.identity.pair heightEasy)
  let prepare := BoundedTask.of_time (sourceEasy : Computes size source)
  have prepare' : BoundedTask size
      (fun h : WalshChargedHeader => (send h).count + size h)
      (fun h : WalshChargedHeader => send h)
      (fun h : WalshChargedHeader =>
        (send (tally h.1.length)).fork (send (h,ruler h.1))) := by
    exact prepare.conform (fun h => rfl) (fun h => rfl) (fun h => rfl)
      (fun h => by
        have hr : ruler h.1 = tally h.1.length := by
          rw [ruler, List.map_const']
          rfl
        change send (ruler h.1, (h,ruler h.1)) = _
        rw [hr]
        simp [send_prod])
  let total := prepare'.compose middle
  exact ⟨_,_,total⟩

/-- Emit the exact descriptor list from the unary `(L,b,t)` header. This
composes binary support generation, the runtime charge scan, variable-width
assignment enumeration, and checked descriptor reattachment. -/
theorem walshChargedHeaderProducer_bounded :
    ∃ time space,
      BoundedTask time space (fun h : WalshChargedHeader => send h)
        (fun h => send (walshChargedHeaderProducer h)) := by
  obtain ⟨t,s,rowsTask⟩ := walshChargedAdmittedSupportRows_bounded
  let rows (h : WalshChargedHeader) :=
    walshChargedAdmittedSupportInputs (h, scalingRunWords h.1.length)
  obtain ⟨t',s',finish⟩ := walshChargedDescriptorRowsFromSupports_bounded rows
  have total := rowsTask.compose finish
  refine ⟨_,_,total.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro h
  exact congrArg send (walshChargedReattachAdmittedHeader_correct h)

/-- Produce the flattened, header-retaining wire-row stream directly from
the unary geometry header. -/
theorem walshChargedHeaderWireStream_bounded :
    ∃ time space,
      BoundedTask time space (fun h : WalshChargedHeader => send h)
        (fun h => send
          (walshChargedWireEmitBatch (walshChargedHeaderProducer h))) := by
  obtain ⟨t₁,s₁,producer⟩ := walshChargedHeaderProducer_bounded
  obtain ⟨C,d,emit⟩ := walshChargedWireEmitBatch_bounded
  exact ⟨_,_,producer.compose (emit.on walshChargedHeaderProducer)⟩

/-- Compose ordered charged-row generation with the variable-width binary
assignment banks. The per-row enumerator sees precisely the support masks
that passed the runtime charge filter. -/
theorem walshChargedHeaderAssignmentBanks_bounded :
    ∃ time space,
      BoundedTask time space (fun h : WalshChargedHeader => send h)
        (fun h => send ((walshChargedAdmittedSupportInputs
          (h, scalingRunWords h.1.length)).map
            (fun p => scalingRunWords (assignmentWidth p)))) := by
  let rows (h : WalshChargedHeader) :=
    walshChargedAdmittedSupportInputs (h, scalingRunWords h.1.length)
  obtain ⟨t₁,s₁,generate⟩ := walshChargedAdmittedSupportRows_bounded
  obtain ⟨C,d,dispatch⟩ := walshChargedAssignmentBanksOfSupportStream_bounded rows
  let total := generate.compose dispatch
  exact ⟨_,_,total⟩

#print axioms walshChargedAssignmentsForSupport_length
#print axioms walshChargedHeaderProducer_length_le
#print axioms assignmentWidthTally_poly
#print axioms assignmentWidthTally_length
#print axioms walshChargedAssignmentWidth_bounded
#print axioms walshChargedAssignmentBanksOfSupports_bounded
#print axioms walshChargedSupportWords_bounded
#print axioms walshChargedAssignmentBanks_bounded
#print axioms walshChargedHeaderProducer_fromAssignmentBanks
#print axioms walshChargedReattachDescriptorBanks_poly
#print axioms walshChargedReattachDescriptorBanks_bounded
#print axioms walshChargedReattachDescriptorBanks_eq_zip
#print axioms walshChargedReattachDescriptorBanks_eq_rowsFromBanks
#print axioms walshChargedDescriptorRowsFromSupports_bounded
#print axioms walshChargedReattachAdmittedHeader_correct
#print axioms walshChargedHeaderProducer_bounded
#print axioms walshChargedHeaderWireStream_bounded
#print axioms walshChargedAdmittedSupportInputs_assignmentBanks
#print axioms walshChargedAdmittedSupportInputs_poly
#print axioms walshChargedAdmittedSupportInputs_eq
#print axioms walshChargedAdmittedSupportInputs_bounded
#print axioms admittedSupportInputsFromStream_poly
#print axioms admittedSupportInputsFromStream_bounded
#print axioms walshChargedAdmittedSupportRows_bounded
#print axioms walshChargedAssignmentBanksOfSupportStream_bounded
#print axioms walshChargedHeaderAssignmentBanks_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
