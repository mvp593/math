/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingParameters
import ScalingRoute
import ScalingRunWords

/-! Restore the run order after inverting the padded modular transpose. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

private abbrev runIndexTag := phrase

private theorem radixTag_value (w : Word) : radixTag w = value w := by
  induction w with
  | nil => rfl
  | cons bit rest ih =>
    cases bit <;> simp only [radixTag, value, ih] <;> rfl

private theorem radixTag_runIndexTag {h q : ℕ} (bound : q < 2 ^ h) :
    radixTag (runIndexTag h q) = q := (radixTag_value _).trans (value_phrase bound)

private def inverseTagPairs (M a h : ℕ) : List (TaggedRow (List Bool)) :=
  List.ofFn fun q : Fin (2 ^ h) =>
    (reversedRowTag h (if q.val < a then runResidue M a q.val else q.val), runIndexTag h q.val)

/-- The run labels in bit-reversed row order. The labels can be arranged
without inspecting any data records or performing a modular inversion. -/
def inverseScalingRunTags (M a h : ℕ) : List (List Bool) :=
  (radixPasses (tally h) (inverseTagPairs M a h)).map Prod.snd

/-- Sort run labels into the order expected by the inverse transpose. -/
def generatedInverseRunTags (p : RunTagHeader) : List Word :=
  (radixPasses p.1 (scalingRunTagPairs p)).map Prod.snd

theorem generatedInverseRunTags_spec {M a h : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (aWord dWord : Word) (divisor : value aWord = a) (remainder : value dWord = M % a) :
    generatedInverseRunTags (tally h, aWord, dWord) = inverseScalingRunTags M a h := by
  have pairs : scalingRunTagPairs (tally h, aWord, dWord) = inverseTagPairs M a h := by
    rw [scalingRunTagPairs_spec positive fits aWord dWord divisor remainder]
    apply List.ext_getElem
    · simp [inverseTagPairs]
    · intro i left right
      simp [inverseTagPairs]
  exact congrArg (fun rows => (radixPasses (tally h) rows).map Prod.snd) pairs

/-- A fixed command generates the inverse labels from the height and two
small binary words. Both resources are bounded by the row count times a fixed
polynomial in the encoded header size. -/
theorem generatedInverseRunTags_bounded :
    ∃ degree : ℕ, BoundedTask
      (fun p : RunTagHeader => 2 ^ p.1.length * (size p + 1) ^ degree)
      (fun p => 2 ^ p.1.length * (size p + 1) ^ degree)
      send (fun p => send (generatedInverseRunTags p)) := by
  obtain ⟨degree, tags⟩ := scalingRunTagPairs_task
  let small (p : RunTagHeader) := 2 ^ p.1.length * (size p + 1) ^ (degree + 1)
  let budget (p : RunTagHeader) := (size p + 1) * small p
  let packed (p : RunTagHeader) := (p.1, scalingRunTagPairs p)
  let sorted (p : RunTagHeader) := radixPasses p.1 (scalingRunTagPairs p)
  refine ⟨degree + 2, ?_⟩
  have prepare : Easy (fun p : RunTagHeader => (p.1, p)) := by fun_prop
  have emit : Task (fun p => size p + (size p.1 + small p)) (send : RunTagHeader → Tree)
      (fun p => send (packed p)) :=
    Task.compose prepare (tags.right (fun p => send p.1))
  have budget_eq (p : RunTagHeader) :
      budget p = 2 ^ p.1.length * (size p + 1) ^ (degree + 2) := by
    rw [show degree + 2 = (degree + 1) + 1 by rfl, Nat.pow_succ]
    dsimp only [budget, small]
    ac_rfl
  have small_le (p : RunTagHeader) : small p ≤ budget p :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have input_small (p : RunTagHeader) : size p + 1 ≤ small p := by
    change size p + 1 ≤ 2 ^ p.1.length * (size p + 1) ^ (degree + 1)
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.two_pow_pos _) (Nat.pow_pos (Nat.succ_pos _)))
  have input_le (p : RunTagHeader) : size p + 1 ≤ budget p :=
    (input_small p).trans (small_le p)
  have tall (p : RunTagHeader) : size p.1 ≤ size p := by rw [size_prod]; omega
  have setup : BoundedTask budget budget (send : RunTagHeader → Tree) (fun p => send (packed p)) :=
    (BoundedTask.of_time emit).bound 3 4
      (fun p => by
        have := small_le p
        have := input_le p
        have := tall p
        change size p + (size p.1 + small p) + 1 ≤ 3 * (budget p + 1)
        omega)
      (fun p => by
        have := small_le p
        have := input_le p
        have := tall p
        change size p + (size p + (size p.1 + small p)) + 1 ≤ 4 * (budget p + 1)
        omega)
  obtain ⟨C, outputSize⟩ := tags.sizeBound
  have scanSize (p : RunTagHeader) : size (scalingRunTagPairs p) + 1 ≤
      size p + C * (small p + 1) + 1 := Nat.succ_le_succ (outputSize p)
  have pairBound (p : RunTagHeader) : size (scalingRunTagPairs p) + 1 ≤
      size p + C * (budget p + 1) + 1 :=
    (scanSize p).trans (Nat.add_le_add_right (Nat.add_le_add_left
      (Nat.mul_le_mul_left C (Nat.add_le_add_right (small_le p) 1)) _) _)
  have sort : BoundedTask budget budget (fun p => send (packed p)) (fun p => send (sorted p)) := by
    refine (radixPasses_bounded.on packed).bound (2 * C + 3) (2 * C + 2) ?_ ?_
    · intro p
      have height : p.1.length ≤ size p := by
        have h := tall p
        rw [size_tally] at h
        omega
      have enough := input_le p
      have hs := input_small p
      have scanned : size (scalingRunTagPairs p) + 1 ≤ (2 * C + 1) * small p := by
        have bound := scanSize p
        have room := Nat.mul_le_mul_left C (show small p + 1 ≤ 2 * small p by omega)
        rw [← Nat.mul_assoc, Nat.mul_comm C 2] at room
        rw [Nat.add_mul, Nat.one_mul]
        omega
      have steps : (size (scalingRunTagPairs p) + 1) * p.1.length ≤
          (2 * C + 1) * budget p := by
        calc
          _ ≤ ((2 * C + 1) * small p) * (size p + 1) :=
            Nat.mul_le_mul scanned (by omega)
          _ = _ := by dsimp only [budget]; ac_rfl
      have clock := tall p
      change (size (scalingRunTagPairs p) + 1) * p.1.length + size p.1 + 1 ≤
        (2 * C + 3) * (budget p + 1)
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.two_mul] at steps ⊢
      omega
    · intro p
      have room := input_le p
      have stage := pairBound p
      have clock := tall p
      change size (scalingRunTagPairs p) + size p.1 + 1 ≤ (2 * C + 2) * (budget p + 1)
      rw [Nat.add_mul, Nat.mul_assoc, Nat.two_mul]
      omega
  have dropKeys : Easy (List.map Prod.snd : List (TaggedRow Word) → List Word) := by fun_prop
  have finishSize (p : RunTagHeader) : size (sorted p) + 1 ≤ (C + 2) * (budget p + 1) := by
    have stage := pairBound p
    have small : size (sorted p) ≤ size (scalingRunTagPairs p) :=
      radixPasses_size_le p.1 (scalingRunTagPairs p)
    have input := input_le p
    rw [Nat.add_mul]
    omega
  have finish : BoundedTask budget budget (fun p => send (sorted p))
      (fun p => send (generatedInverseRunTags p)) := by
    refine (BoundedTask.of_time (dropKeys.on sorted)).bound (C + 2) (2 * (C + 2)) finishSize ?_
    intro p
    have room := finishSize p
    change size (sorted p) + size (sorted p) + 1 ≤ 2 * (C + 2) * (budget p + 1)
    rw [Nat.mul_assoc, Nat.two_mul]
    omega
  have whole := (setup.compose sort).compose finish
  refine (whole.bound 3 1 (fun p => by omega) (fun p => by simp)).conform budget_eq budget_eq
    (fun _ => rfl) (fun _ => rfl)

/-- Generate the inverse labels directly from the binary modulus and
multiplier. The division is charged to the padding volume. -/
theorem binaryInverseRunTags_bounded [Codec A] :
    ∃ degree : ℕ, BoundedTask
      (fun p : InversePaddingSource A => p.routeVolume +
        2 ^ p.height * (size (inverseRunHeader p.binaryEncoded.1) + 1) ^ degree)
      (fun p => p.routeVolume +
        2 ^ p.height * (size (inverseRunHeader p.binaryEncoded.1) + 1) ^ degree)
      (fun p => send p.binaryEncoded.1)
      (fun p => send (inverseScalingRunTags p.modulus p.multiplier p.height)) := by
  let I := InversePaddingSource A
  let header (p : I) := inverseRunHeader p.binaryEncoded.1
  obtain ⟨degree, labels⟩ := generatedInverseRunTags_bounded
  let cost (p : I) := 2 ^ p.height * (size (header p) + 1) ^ degree
  let budget (p : I) := p.routeVolume + cost p
  refine ⟨degree, ?_⟩
  have setup : BoundedTask budget budget (fun p => send p.binaryEncoded.1)
      (fun p => send (header p)) := by
    refine (BoundedTask.of_time inverseRunHeader_task).bound 1 14 ?_ ?_
    · intro p
      simp [budget]
    · intro p
      have input := p.binaryEncoded_size
      rw [size_prod] at input
      change size p.binaryEncoded.1 + p.routeVolume + 1 ≤ 14 * (budget p + 1)
      dsimp only [budget]
      omega
  have run : BoundedTask cost cost (fun p => send (header p))
      (fun p => send (inverseScalingRunTags p.modulus p.multiplier p.height)) := by
    have h (p : I) : (header p).1 = tally p.height := (inverseRunHeader_spec p).1
    refine (labels.on header).conform (fun p => by simp [cost, h p])
      (fun p => by simp [cost, h p]) (fun _ => rfl) (fun p => ?_)
    obtain ⟨_, divisor, remainder⟩ := inverseRunHeader_spec p
    have eq : header p = (tally p.height, (header p).2) := Prod.ext (h p) rfl
    rw [show generatedInverseRunTags (header p) =
        generatedInverseRunTags (tally p.height, (header p).2) from congrArg _ eq]
    rw [generatedInverseRunTags_spec p.positive p.fits _ _ divisor remainder]
  refine (setup.compose run).bound 2 1 ?_ ?_
  · intro p
    change budget p + cost p + 1 ≤ 2 * (budget p + 1)
    dsimp only [budget]
    omega
  · intro p
    change max (budget p) (cost p) + 1 ≤ 1 * (budget p + 1)
    rw [Nat.one_mul, max_eq_left (Nat.le_add_left (cost p) p.routeVolume)]

private theorem inverseScalingRunTags_eq {M a h : ℕ} (fits : a ≤ 2 ^ h) (cop : M.Coprime a) :
    inverseScalingRunTags M a h =
      bitReversedRows h (fun r => runIndexTag h ((scalingRunOrder fits cop).symm r).val) := by
  let order := scalingRunOrder fits cop
  let tags (r : Fin (2 ^ h)) := runIndexTag h (order.symm r).val
  have pairs : inverseTagPairs M a h =
      List.ofFn ((fun r : Fin (2 ^ h) => (reversedRowTag h r.val, tags r)) ∘ order) := by
    unfold inverseTagPairs
    congr 1
    funext q
    simp [tags, order, scalingRunOrder_val]
  have perm : (inverseTagPairs M a h).Perm (tagRows h tags) := by
    rw [pairs]
    exact Equiv.Perm.ofFn_comp_perm order _
  have payloadPerm : (taggedPayloads (inverseTagPairs M a h)).Perm
      (taggedPayloads (tagRows h tags)) := by
    unfold taggedPayloads radixKeys
    exact (perm.map _).map _
  apply radixPasses_eq_of_indexed (tally h) _ _
  · exact payloadPerm.trans (tagRows_payloads_perm tags)
  · rw [bitReversedRows_length, tally_length]

private theorem zip_ofFn {B : Type*} {n : ℕ} (f : Fin n → A) (g : Fin n → B) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_zip, List.getElem_ofFn]

private theorem indexedPayloads_ofFn {n : ℕ} (f : Fin n → A) :
    indexedPayloads (List.ofFn f) = List.ofFn (fun i => (i.val, f i)) := by
  apply List.ext_getElem
  · simp [indexedPayloads]
  · intro i hi hj
    simp [indexedPayloads, Prod.swap, List.getElem_zipIdx]

private theorem inverseScalingRunTags_perm {M a h : ℕ} (fits : a ≤ 2 ^ h) (cop : M.Coprime a)
    (rows : Fin (2 ^ h) → List A) :
    (taggedPayloads ((inverseScalingRunTags M a h).zip (bitReversedRows h rows))).Perm
      (indexedPayloads (List.ofFn (rows ∘ scalingRunOrder fits cop))) := by
  let order := scalingRunOrder fits cop
  let qAt := (bitReversedPosition h).symm.trans order.symm
  let tagRow (q : Fin (2 ^ h)) := (runIndexTag h q.val, rows (order q))
  have zip : (inverseScalingRunTags M a h).zip (bitReversedRows h rows) =
      List.ofFn (tagRow ∘ qAt) := by
    rw [inverseScalingRunTags_eq fits cop, bitReversedRows_eq_ofFn, bitReversedRows_eq_ofFn, zip_ofFn]
    congr 1
    funext i
    simp [tagRow, qAt, order, Function.comp_def]
  have perm : ((inverseScalingRunTags M a h).zip (bitReversedRows h rows)).Perm (List.ofFn tagRow) := by
    rw [zip]
    exact Equiv.Perm.ofFn_comp_perm qAt _
  have payload : taggedPayloads (List.ofFn tagRow) =
      indexedPayloads (List.ofFn (rows ∘ order)) := by
    rw [indexedPayloads_ofFn]
    have tagValue (q : Fin (2 ^ h)) := radixTag_runIndexTag q.isLt
    simp only [taggedPayloads, radixKeys, List.map_ofFn, Function.comp_def, tagRow, tagValue]
  rw [← payload]
  unfold taggedPayloads radixKeys
  exact (perm.map _).map _

structure InverseScalingSource (A : Type*) extends InversePaddingSource A where
  coprime : modulus.Coprime multiplier

def InverseScalingSource.encoded (p : InverseScalingSource A) :
    (Tally × List (ScalingRun A) × List A) × Tally × List (List Bool) :=
  (p.toInversePaddingSource.encoded, tally p.height, inverseScalingRunTags p.modulus p.multiplier p.height)

private def InverseScalingSource.recovered (p : InverseScalingSource A) : List (List (Bool × A)) :=
  bitReversedRows p.height p.rows

private def InverseScalingSource.sortInput (p : InverseScalingSource A) :
    Tally × List (TaggedRow (List (Bool × A))) := (tally p.height, (p.encoded.2.2.zip p.recovered))

private def InverseScalingSource.sorted (p : InverseScalingSource A) : List (TaggedRow (List (Bool × A))) :=
  radixPasses (tally p.height) p.sortInput.2

private def readSortedRuns (tagged : List (TaggedRow (List (Bool × A)))) : List A :=
  (tagged.map (fun r => Ribbon.read true r.2)).flatten

private theorem readSortedRuns_spec (p : InverseScalingSource A) :
    readSortedRuns p.sorted = (List.finRange p.modulus).map (p.dest ∘ scaledAddressEquiv p.coprime) := by
  have sorted := radixPasses_eq_of_indexed (tally p.height) p.sortInput.2
    (List.ofFn (p.rows ∘ scalingRunOrder p.fits p.coprime))
    (inverseScalingRunTags_perm p.fits p.coprime p.rows) (by simp)
  unfold readSortedRuns
  rw [show p.sorted.map (fun r => Ribbon.read true r.2) = (p.sorted.map Prod.snd).map (Ribbon.read true) by
    rw [List.map_map]; rfl]
  rw [InverseScalingSource.sorted, sorted]
  exact readScalingRuns p.positive p.fits p.coprime p.dest p.dummy

private def InverseScalingSource.withRecovered (p : InverseScalingSource A) :
    List (List (Bool × A)) × Tally × List (List Bool) := (p.recovered, p.encoded.2)

private def attachRunTags (x : List (List (Bool × A)) × Tally × List (List Bool)) :
    Tally × List (TaggedRow (List (Bool × A))) :=
  (x.2.1, (cutLists (ruler x.2.2, zipSafe [] [] (x.2.2, x.1))).1)

private theorem easyAttachRunTags [Codec A] : Easy (attachRunTags (A := A)) := by
  have reorder : Easy (fun x : List (List (Bool × A)) × Tally × List (List Bool) =>
      (x.2.2, x.1)) := by fun_prop
  have zipped := easy_zipSafe [] [] reorder
  have trimmed := (easy_cut (reorder.fstCompose.ruler.pair zipped)).fstCompose
  exact (Easy.snd.compose Easy.fst).pair trimmed

private theorem attachRunTags_spec (p : InverseScalingSource A) :
    attachRunTags p.withRecovered = p.sortInput := by
  let tags := p.encoded.2.2
  let rows := p.recovered
  have h : tags.length = rows.length := by
    change (inverseScalingRunTags p.modulus p.multiplier p.height).length =
      (bitReversedRows p.height p.rows).length
    rw [inverseScalingRunTags_eq p.fits p.coprime, bitReversedRows_length, bitReversedRows_length]
  change (tally p.height, (cutLists (ruler tags, zipSafe [] [] (tags, rows))).1) =
    (tally p.height, tags.zip rows)
  congr 1
  simp only [cutLists, ruler_length, zipSafe]
  rw [List.zip_append h]
  have len : (tags.zip rows).length = tags.length := by simp [h]
  rw [← len]
  simp

private theorem easyReadSortedRuns [Codec A] : Easy (readSortedRuns (A := A)) :=
  (Ribbon.easyRead true Easy.snd).mapping.compose Easy.flatten

/-- The complete inverse permutation for an input-supplied canonical route.
The same finite tape command restores padding, inverts the transpose, sorts
the recovered rows back to source order and removes the dummy records. -/
theorem canonicalInverseScaling_bounded [Codec A] :
    BoundedTask (fun p : InverseScalingSource A => (p.height + 1) * (size p.encoded + 1))
      (fun p => size p.encoded) (fun p => send p.encoded)
      (fun p => send ((List.finRange p.modulus).map (p.dest ∘ scaledAddressEquiv p.coprime))) := by
  let volume (p : InverseScalingSource A) := size p.encoded
  let budget (p : InverseScalingSource A) := (p.height + 1) * (volume p + 1)
  have scan (p : InverseScalingSource A) : volume p + 1 ≤ budget p :=
    Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have scanned (p : InverseScalingSource A) (k : ℕ) : k * (volume p + 1) ≤ k * (budget p + 1) :=
    Nat.mul_le_mul_left _ ((scan p).trans (Nat.le_succ _))
  have parts (p : InverseScalingSource A) : size p.encoded.1 + size p.encoded.2 + 1 = volume p :=
    (size_prod p.encoded).symm
  have undo : BoundedTask budget volume (fun p => send p.encoded)
      (fun p => send p.withRecovered) := by
    have stage := boundedTask_left ((inversePaddingTranspose_bounded (A := A)).on
      InverseScalingSource.toInversePaddingSource) (fun p => send p.encoded.2)
    refine stage.mono ?_ ?_
    · intro p
      change (p.height + 1) * (size p.encoded.1 + 1) ≤ (p.height + 1) * (volume p + 1)
      have small := parts p
      exact Nat.mul_le_mul_left _ (by omega)
    · intro p
      have small := parts p
      change size p.encoded.1 + size p.encoded.2 ≤ volume p
      omega
  obtain ⟨C, sizeRows⟩ := inversePadding_recovered_size (A := A)
  have joinedSize (p : InverseScalingSource A) : size p.withRecovered ≤ (C + 2) * volume p := by
    have maxRows : size p.recovered ≤ C * size p.encoded.1 :=
      sizeRows p.toInversePaddingSource
    have small := parts p
    have bound := Nat.mul_le_mul_left C (show size p.encoded.1 ≤ volume p by omega)
    change size p.recovered + size p.encoded.2 + 1 ≤ (C + 2) * volume p
    rw [Nat.add_mul, Nat.two_mul]
    omega
  have tagSize (p : InverseScalingSource A) : size p.withRecovered + 1 ≤ (C + 3) * (volume p + 1) := by
    calc
      _ ≤ (C + 2) * volume p + 1 := Nat.add_le_add_right (joinedSize p) 1
      _ ≤ _ := by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]; omega
  have tag : BoundedTask budget volume (fun p => send p.withRecovered) (fun p => send p.sortInput) := by
    have step := (BoundedTask.of_time ((easyAttachRunTags (A := A)).on InverseScalingSource.withRecovered)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun p => congrArg send (attachRunTags_spec p))
    refine step.bound (C + 3) (2 * (C + 3)) ?_ ?_
    · intro p
      exact (tagSize p).trans (scanned p _)
    · intro p
      change size p.withRecovered + size p.withRecovered + 1 ≤ 2 * (C + 3) * (volume p + 1)
      have room := tagSize p
      rw [Nat.mul_assoc, Nat.two_mul]
      omega
  obtain ⟨D, sizeTagged⟩ := (easyAttachRunTags (A := A)).length
  let K := D * (C + 2) + 1
  have sortSize (p : InverseScalingSource A) : size p.sortInput + 1 ≤ K * (volume p + 1) := by
    have small := sizeTagged p.withRecovered
    rw [attachRunTags_spec p] at small
    have bound := small.trans (Nat.mul_le_mul_left D (joinedSize p))
    rw [← Nat.mul_assoc] at bound
    calc
      _ ≤ (D * (C + 2)) * volume p + 1 := Nat.add_le_add_right bound 1
      _ ≤ _ := by
        dsimp only [K]
        simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
        omega
  have sort : BoundedTask budget volume (fun p => send p.sortInput) (fun p => send p.sorted) := by
    refine (radixPasses_bounded.on InverseScalingSource.sortInput).bound (K + 1) K ?_ ?_
    · intro p
      let inTape := p.sortInput
      have rows : size inTape.2 + 1 ≤ size inTape + 1 := by rw [size_prod]; omega
      have clock : size inTape.1 + 1 ≤ size inTape + 1 := by rw [size_prod]; omega
      have scans := Nat.mul_le_mul_right p.height rows
      have step : (size inTape.2 + 1) * p.height + size inTape.1 + 1 ≤
          (p.height + 1) * (size inTape + 1) := by
        calc
          _ ≤ (size inTape + 1) * p.height + (size inTape + 1) := by omega
          _ = _ := by rw [← Nat.mul_succ, Nat.mul_comm]
      have price := Nat.mul_le_mul_left (p.height + 1) (sortSize p)
      have order : (p.height + 1) * (K * (volume p + 1)) = K * budget p := by
        dsimp only [budget]; ac_rfl
      rw [order] at price
      change (size inTape.2 + 1) * (tally p.height).length + size inTape.1 + 1 ≤ (K + 1) * (budget p + 1)
      rw [tally_length]
      exact (step.trans price).trans (by simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega)
    · intro p
      have bound := sortSize p
      rw [size_prod] at bound
      omega
  have sortedSize (p : InverseScalingSource A) : size p.sorted + 1 ≤ K * (volume p + 1) := by
    have small := radixPasses_size_le (tally p.height) p.sortInput.2
    have bound := sortSize p
    rw [size_prod] at bound
    change size p.sorted ≤ size p.sortInput.2 at small
    omega
  have trim : BoundedTask budget volume (fun p => send p.sorted)
      (fun p => send ((List.finRange p.modulus).map (p.dest ∘ scaledAddressEquiv p.coprime))) := by
    have step := (BoundedTask.of_time ((easyReadSortedRuns (A := A)).on InverseScalingSource.sorted)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => congrArg send (readSortedRuns_spec p))
    refine step.bound K (2 * K) (fun p => (sortedSize p).trans (scanned p _)) ?_
    intro p
    change size p.sorted + size p.sorted + 1 ≤ 2 * K * (volume p + 1)
    have room := sortedSize p
    rw [Nat.mul_assoc, Nat.two_mul]
    omega
  refine (((undo.compose tag).compose sort).compose trim).bound 4 1 ?_ ?_
  · intro p
    change budget p + budget p + budget p + budget p + 1 ≤ 4 * (budget p + 1)
    omega
  · intro p
    change max (max (max (volume p) (volume p)) (volume p)) (volume p) + 1 ≤ 1 * (volume p + 1)
    simp

/-- Input with the run tags and unary column counts, before the padding
route is generated. -/
def InverseScalingSource.unaryEncoded (p : InverseScalingSource A) :=
  (p.toInversePaddingSource.unaryEncoded, p.encoded.2)

def InverseScalingSource.unaryVolume [Codec A] (p : InverseScalingSource A) : ℕ :=
  p.toInversePaddingSource.routeVolume + size p.encoded.2

/-- Generate the inverse padding route and run the complete inverse modular
permutation, using the supplied run tags. -/
theorem canonicalInverseScaling_unary_bounded [Codec A] :
    BoundedTask (fun p : InverseScalingSource A => (p.height + 1) * (p.unaryVolume + 1))
      (fun p => p.unaryVolume) (fun p => send p.unaryEncoded)
      (fun p => send ((List.finRange p.modulus).map (p.dest ∘ scaledAddressEquiv p.coprime))) := by
  let I := InverseScalingSource A
  let volume (p : I) := p.unaryVolume
  let budget (p : I) := (p.height + 1) * (volume p + 1)
  have sourceSize (p : I) : size p.unaryEncoded ≤ volume p + 1 := by
    rw [InverseScalingSource.unaryEncoded, size_prod]
    exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.le_add_right _ _) _) 1
  have prepare : Task (fun p : I => p.toInversePaddingSource.routeVolume)
      (fun p => send p.unaryEncoded) (fun p => send p.encoded) :=
    (inversePaddingRoute_task.on InverseScalingSource.toInversePaddingSource).left
      (fun p => send p.encoded.2)
  have build : BoundedTask budget volume (fun p : I => send p.unaryEncoded)
      (fun p => send p.encoded) := by
    refine (BoundedTask.of_time prepare).bound 1 2 ?_ ?_
    · intro p
      have enough : volume p + 1 ≤ budget p := Nat.le_mul_of_pos_left _ (Nat.succ_pos p.height)
      exact (Nat.add_le_add_right (Nat.le_add_right _ _) 1).trans (enough.trans (by simp))
    · intro p
      have input := sourceSize p
      have gen : p.toInversePaddingSource.routeVolume ≤ volume p := Nat.le_add_right _ _
      change size p.unaryEncoded + p.toInversePaddingSource.routeVolume + 1 ≤ 2 * (volume p + 1)
      omega
  obtain ⟨C, built⟩ := prepare.sizeBound
  have packed (p : I) : size p.encoded + 1 ≤ (C + 2) * (volume p + 1) := by
    have routeTime := Nat.mul_le_mul_left C
      (Nat.add_le_add_right (Nat.le_add_right p.toInversePaddingSource.routeVolume (size p.encoded.2)) 1)
    have finish := built p
    change size p.encoded ≤ size p.unaryEncoded + C * (p.toInversePaddingSource.routeVolume + 1) at finish
    change _ ≤ C * (volume p + 1) at routeTime
    rw [Nat.add_mul, Nat.two_mul]
    have input := sourceSize p
    omega
  have inverse : BoundedTask budget volume (fun p : I => send p.encoded)
      (fun p => send ((List.finRange p.modulus).map (p.dest ∘ scaledAddressEquiv p.coprime))) := by
    refine canonicalInverseScaling_bounded.bound (C + 2) (C + 2) ?_ packed
    intro p
    have cap := Nat.mul_le_mul_left (p.height + 1) (packed p)
    have order : (p.height + 1) * ((C + 2) * (volume p + 1)) = (C + 2) * budget p := by
      dsimp only [budget]
      ac_rfl
    rw [order] at cap
    calc
      _ ≤ (C + 2) * budget p + 1 := Nat.add_le_add_right cap 1
      _ ≤ _ := by rw [Nat.mul_add, Nat.mul_one]; omega
  refine (build.compose inverse).bound 2 1 ?_ ?_
  · intro p
    change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · intro p
    simp [volume]

/-- Binary modulus and multiplier, unary height, the raw records, and run tags. -/
def InverseScalingSource.binaryEncoded (p : InverseScalingSource A) :=
  (p.toInversePaddingSource.binaryEncoded, p.encoded.2)

/-- Generate the inverse padding route from compact parameters and run the
inverse modular permutation using the supplied run tags. -/
theorem canonicalInverseScaling_binary_bounded [Codec A] :
    BoundedTask (fun p : InverseScalingSource A => (p.height + 1) * (p.unaryVolume + 1))
      (fun p => p.unaryVolume) (fun p => send p.binaryEncoded)
      (fun p => send ((List.finRange p.modulus).map (p.dest ∘ scaledAddressEquiv p.coprime))) := by
  let I := InverseScalingSource A
  let volume (p : I) := p.unaryVolume
  let budget (p : I) := (p.height + 1) * (volume p + 1)
  have decode : Task (fun p : I => p.toInversePaddingSource.routeVolume)
      (fun p => send p.binaryEncoded) (fun p => send p.unaryEncoded) :=
    (inversePaddingCounts_task.on InverseScalingSource.toInversePaddingSource).left
      (fun p => send p.encoded.2)
  have setup : BoundedTask budget volume (fun p : I => send p.binaryEncoded)
      (fun p => send p.unaryEncoded) := by
    refine (BoundedTask.of_time decode).bound 1 15 ?_ ?_
    · intro p
      have room : volume p + 1 ≤ budget p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have stage : p.toInversePaddingSource.routeVolume ≤ volume p := Nat.le_add_right _ _
      change p.toInversePaddingSource.routeVolume + 1 ≤ 1 * (budget p + 1)
      rw [Nat.one_mul]
      exact (Nat.add_le_add_right stage 1).trans (room.trans (Nat.le_succ _))
    · intro p
      have sizeInput := p.toInversePaddingSource.binaryEncoded_size
      change size p.binaryEncoded + p.toInversePaddingSource.routeVolume + 1 ≤ 15 * (volume p + 1)
      rw [InverseScalingSource.binaryEncoded, size_prod]
      change size p.toInversePaddingSource.binaryEncoded + size p.encoded.2 + 1 +
        p.toInversePaddingSource.routeVolume + 1 ≤
          15 * (p.toInversePaddingSource.routeVolume + size p.encoded.2 + 1)
      omega
  refine (setup.compose canonicalInverseScaling_unary_bounded).bound 2 1 ?_ ?_
  · intro p
    change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · intro p
    simp [volume]

/-- The fixed inverse command with just the compact header and records on
input. Label generation contributes an explicit additional resource term. -/
theorem canonicalInverseScaling_compact_bounded [Codec A] :
    ∃ degree : ℕ, BoundedTask
      (fun p : InverseScalingSource A => (p.height + 1) * (p.unaryVolume + 1) +
        2 ^ p.height * (size (inverseRunHeader p.toInversePaddingSource.binaryEncoded.1) + 1) ^ degree)
      (fun p => p.unaryVolume +
        2 ^ p.height * (size (inverseRunHeader p.toInversePaddingSource.binaryEncoded.1) + 1) ^ degree)
      (fun p => send p.toInversePaddingSource.binaryEncoded)
      (fun p => send ((List.finRange p.modulus).map (p.dest ∘ scaledAddressEquiv p.coprime))) := by
  let I := InverseScalingSource A
  obtain ⟨degree, tags⟩ := binaryInverseRunTags_bounded (A := A)
  let raw (p : I) := p.toInversePaddingSource.binaryEncoded
  let labels (p : I) := inverseScalingRunTags p.modulus p.multiplier p.height
  let extra (p : I) := 2 ^ p.height * (size (inverseRunHeader (raw p).1) + 1) ^ degree
  let volume (p : I) := p.unaryVolume + extra p
  let budget (p : I) := (p.height + 1) * (p.unaryVolume + 1) + extra p
  let park (p : I) := (raw p, (raw p).1.2.2)
  refine ⟨degree, ?_⟩
  have raw_le (p : I) : size (raw p) ≤ 13 * (p.unaryVolume + 1) :=
    p.toInversePaddingSource.binaryEncoded_size.trans (Nat.mul_le_mul_left _
      (Nat.add_le_add_right (Nat.le_add_right _ _) 1))
  have prepare : Easy (fun x : (Word × Word × Tally) × A × List A => (x.1, x, x.1.2.2)) := by fun_prop
  have split := BoundedTask.of_time (prepare.on raw)
  have generate := boundedTask_left (tags.on InverseScalingSource.toInversePaddingSource)
    (fun p => send (park p))
  have repack : Easy (fun x : List Word × ((Word × Word × Tally) × A × List A) × Tally => (x.2.1, x.2.2, (x.1 : List Word))) := by fun_prop
  have pack := BoundedTask.of_time (repack.on (fun p : I => (labels p, park p)))
  have packed : BoundedTask budget volume (fun p => send (raw p)) (fun p => send p.binaryEncoded) := by
    have program := (split.compose generate).compose pack
    refine program.bound 45 56 ?_ ?_
    · intro p
      change size (raw p) + (p.toInversePaddingSource.routeVolume + extra p) +
        size (labels p, park p) + 1 ≤ 45 * (budget p + 1)
      have room : p.unaryVolume + 1 ≤ (p.height + 1) * (p.unaryVolume + 1) :=
        Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
      have rawSize := raw_le p
      have volumeEq : p.toInversePaddingSource.routeVolume + size p.encoded.2 = p.unaryVolume := rfl
      have labelSize : size (labels p) ≤ size p.encoded.2.2 := le_rfl
      simp only [size_prod] at rawSize volumeEq ⊢
      dsimp only [park, budget]
      omega
    · intro p
      change max (max (size (raw p) + size (raw p))
        (p.toInversePaddingSource.routeVolume + extra p + size (park p)))
        (size (labels p, park p) + size (labels p, park p)) + 1 ≤ 56 * (volume p + 1)
      have rawSize := raw_le p
      have volumeEq : p.toInversePaddingSource.routeVolume + size p.encoded.2 = p.unaryVolume := rfl
      have labelSize : size (labels p) ≤ size p.encoded.2.2 := le_rfl
      simp only [size_prod] at rawSize volumeEq ⊢
      dsimp only [park, volume]
      apply Nat.succ_le_of_lt
      rw [max_lt_iff, max_lt_iff]
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have finish := (canonicalInverseScaling_binary_bounded (A := A)).mono
    (fun p => Nat.le_add_right _ (extra p)) (fun p => Nat.le_add_right _ (extra p))
  refine (packed.compose finish).bound 2 1 (fun p => ?_) (fun p => ?_)
  · change budget p + budget p + 1 ≤ 2 * (budget p + 1)
    omega
  · change max (volume p) (volume p) + 1 ≤ 1 * (volume p + 1)
    simp

/-- When the padded bank has at least as many columns as rows, label
generation fits in the padded volume. -/
theorem canonicalInverseScaling_wide_bounded [Codec A] :
    BoundedTask
      (fun p : {p : InverseScalingSource A // 2 ^ p.height ≤ p.modulus / p.multiplier + 1} =>
        (p.val.height + 1) * (p.val.unaryVolume + 1))
      (fun p => p.val.unaryVolume)
      (fun p => send p.val.toInversePaddingSource.binaryEncoded)
      (fun p => send ((List.finRange p.val.modulus).map
        (p.val.dest ∘ scaledAddressEquiv p.val.coprime))) := by
  obtain ⟨degree, run⟩ := canonicalInverseScaling_compact_bounded (A := A)
  let C := 10 ^ degree * (degree.factorial * 2 ^ degree)
  refine (run.on Subtype.val).bound (C + 1) (C + 1) ?_ ?_
  · intro p
    have cost := inverseRunHeader_cost degree p.val.toInversePaddingSource p.property
    have volume : p.val.toInversePaddingSource.routeVolume ≤
        (p.val.height + 1) * (p.val.unaryVolume + 1) :=
      (Nat.le_add_right _ _).trans ((Nat.le_succ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have pay := cost.trans (Nat.mul_le_mul_left C volume)
    rw [Nat.add_mul C 1, Nat.one_mul, Nat.mul_add C]
    omega
  · intro p
    have cost := inverseRunHeader_cost degree p.val.toInversePaddingSource p.property
    have volume : p.val.toInversePaddingSource.routeVolume ≤ p.val.unaryVolume :=
      Nat.le_add_right _ _
    have pay := cost.trans (Nat.mul_le_mul_left C volume)
    rw [Nat.add_mul C 1, Nat.one_mul, Nat.mul_add C]
    omega

/-- A slot with modulus (2^f) satisfies the wide-bank condition once
its width is at least twice the height of the run bank. -/
theorem powerOfTwoScaling_wide {f h a : ℕ} (positive : 0 < a) (fits : a ≤ 2 ^ h)
    (width : 2 * h ≤ f) : 2 ^ h ≤ 2 ^ f / a + 1 := by
  have product : 2 ^ h * a ≤ 2 ^ f := by
    calc
      _ ≤ 2 ^ h * 2 ^ h := Nat.mul_le_mul_left _ fits
      _ = 2 ^ (2 * h) := by rw [Nat.two_mul, Nat.pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) width
  exact ((Nat.le_div_iff_mul_le positive).2 product).trans (Nat.le_succ _)

/-- Compact inverse routing specialized to the power-of-two slot modulus. -/
theorem canonicalInverseScaling_slot_bounded [Codec A] :
    BoundedTask
      (fun p : { p : InverseScalingSource A × ℕ //
          p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2 } =>
        (p.val.1.height + 1) * (p.val.1.unaryVolume + 1))
      (fun p => p.val.1.unaryVolume)
      (fun p => send p.val.1.toInversePaddingSource.binaryEncoded)
      (fun p => send ((List.finRange p.val.1.modulus).map
        (p.val.1.dest ∘ scaledAddressEquiv p.val.1.coprime))) := by
  let slot := { p : InverseScalingSource A × ℕ //
      p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2 }
  have wide (p : slot) : 2 ^ p.val.1.height ≤ p.val.1.modulus / p.val.1.multiplier + 1 := by
    rw [p.property.1]
    exact powerOfTwoScaling_wide p.val.1.positive p.val.1.fits p.property.2
  exact (canonicalInverseScaling_wide_bounded (A := A)).on
    (fun p : slot => ⟨p.val.1, wide p⟩)

/-- The generated metadata has one fixed-width label per row. -/
theorem InverseScalingSource.metadata_size (p : InverseScalingSource A) :
    size p.encoded.2 = 2 * p.height + 3 + 2 ^ p.height * (2 * p.height + 2) := by
  let tags := inverseScalingRunTags p.modulus p.multiplier p.height
  let rows := inverseTagPairs p.modulus p.multiplier p.height
  have perm : tags.Perm (rows.map Prod.snd) := radixPasses_payload_perm _ _
  have len : tags.length = 2 ^ p.height := by
    simpa [rows, inverseTagPairs] using perm.length_eq
  have width : ∀ w ∈ tags, size w = 2 * p.height + 1 := by
    intro w hw
    obtain ⟨row, hr, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hw)
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hr
    simp [size_word, phrase_length]
  have total (l : List Word) (h : ∀ w ∈ l, size w = 2 * p.height + 1) :
      size l = l.length * (2 * p.height + 2) + 1 := by
    induction l with
    | nil => simp
    | cons w l ih =>
      simp only [size_cons, List.length_cons, Nat.succ_mul, h w (by simp),
        ih (fun u hu => h u (List.mem_cons_of_mem _ hu))]
      omega
  change size (tally p.height, tags) = _
  rw [size_prod, size_tally, tally_length, total tags width, len]
  omega

#print axioms canonicalInverseScaling_slot_bounded
#print axioms canonicalInverseScaling_wide_bounded
#print axioms canonicalInverseScaling_compact_bounded
#print axioms inverseScalingRunTags_perm
#print axioms generatedInverseRunTags_spec
#print axioms generatedInverseRunTags_bounded
#print axioms binaryInverseRunTags_bounded
#print axioms readSortedRuns_spec
#print axioms canonicalInverseScaling_bounded
#print axioms canonicalInverseScaling_unary_bounded
#print axioms canonicalInverseScaling_binary_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
