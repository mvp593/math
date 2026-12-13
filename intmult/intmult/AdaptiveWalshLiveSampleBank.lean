/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshWireAssembly
import OAI.Computability.IntegerMultiplication.Grid.Value
import OAI.Computability.NearSquareRoot.PrecisionCartesian

/-!
# Fixed-point sample decoding from packed records

The repair solver consumes two banks of `walshShiftCount k` samples. This
file verifies the component values read from packed records. A separate
spectral conversion and row-layout proof must identify which records are
samples for a given repair pencil; positional reads alone do not do so.

One live sample is read from one record component word `w` by decoding the
balanced integer inside `w` (`Grid.pull`, the tape operation that inverts
`Dusk.trip` up to the centred representative) and writing it over the fixed
point denominator `2 ^ (fractionBits k)`.  The resulting fraction has exactly
the value of the encoded record component,

  `hermiteFractionValue (walshLiveSampleFraction …) = (Grid.aspect x).re / 2^p`,

which is the real part of `FixedPoint.value k x`. Missing rows fall back to
the neutral fraction; a repair use must justify any such padding.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve
open private CheckFamily liveCheckInput liveCheckArgs from AdaptiveWalshLiveRepairChecks

/-! ### The live fraction of one record component -/

/-- The positive word carrying the fixed point precision of `n.length` bits. -/
def walshLiveSampleDenominator (n : Tally) : Word := fill false n ++ [true]

theorem walshLiveSampleDenominator_easy : Easy walshLiveSampleDenominator := by
  unfold walshLiveSampleDenominator
  fun_prop

theorem walshLiveSampleDenominator_length (n : Tally) :
    (walshLiveSampleDenominator n).length = n.length + 1 := by
  simp [walshLiveSampleDenominator, fill_eq]

theorem walshLiveSampleDenominator_value (n : Tally) :
    Bits.value (walshLiveSampleDenominator n) = 2 ^ n.length := by
  unfold walshLiveSampleDenominator
  rw [Bits.value_append, fill_eq, Bits.zeroes, Nat.zero_add]
  simp

theorem walshLiveSampleDenominator_valid (n : Tally) :
    0 < Bits.value (walshLiveSampleDenominator n) := by
  rw [walshLiveSampleDenominator_value]
  positivity

/-- The live fraction of one record component word: the balanced integer read
off the word, over the fixed point denominator. -/
def walshLiveSampleFraction (den : Word) (w : Word) : HermiteFraction := (Grid.pull w,den)

theorem walshLiveSampleFraction_valid {den : Word} (hd : 0 < Bits.value den) (w : Word) :
    hermiteFractionValid (walshLiveSampleFraction den w) := hd

theorem walshLiveSampleFraction_value (n : Tally) (w : Word) :
    hermiteFractionValue (walshLiveSampleFraction (walshLiveSampleDenominator n) w) =
      (Grid.whole (Grid.pull w) : ℚ) / 2 ^ n.length := by
  unfold hermiteFractionValue walshLiveSampleFraction
  rw [walshLiveSampleDenominator_value]
  simp

/-- The balanced decoding of the stored component word is the encoded integer
component of the record. -/
theorem walshLiveSampleFraction_whole (k : ℕ) (x : Record k) :
    Grid.whole (Grid.pull (Dusk.mark x).1) = (Grid.aspect x).re := by
  have h : (Dusk.mark x).1 = Dusk.trip x.re := rfl
  rw [h, Grid.lifted]
  rfl

/-- The live sample of a scheduled record is the real part of its encoded
value. -/
theorem walshLiveSampleRecord_value (k : ℕ) (x : Record k) :
    hermiteFractionValue (walshLiveSampleFraction
        (walshLiveSampleDenominator (tally (fractionBits k))) (Dusk.mark x).1) =
      ((Grid.aspect x).re : ℚ) / 2 ^ fractionBits k := by
  rw [walshLiveSampleFraction_value, tally_length, walshLiveSampleFraction_whole]

/-- The same sample read as the real part of the fixed point value of the
record. -/
theorem walshLiveSampleRecord_meaning (k : ℕ) (x : Record k) :
    (FixedPoint.value k x).re = ((Grid.aspect x).re : ℝ) / 2 ^ fractionBits k := by
  have hb : ((2 : ℂ) ^ fractionBits k) =
      (((2 : ℝ) ^ fractionBits k : ℝ) : ℂ) := by
    push_cast
    ring
  unfold FixedPoint.value Grid.meaning
  rw [hb, Complex.div_ofReal_re]
  simp [Grid.toC]

theorem walshLiveSampleFraction_whole_im (k : ℕ) (x : Record k) :
    Grid.whole (Grid.pull (Dusk.mark x).2) = (Grid.aspect x).im := by
  have h : (Dusk.mark x).2 = Dusk.trip x.im := rfl
  rw [h, Grid.lifted]
  rfl

/-- The imaginary live sample of a scheduled record is its encoded component. -/
theorem walshLiveSampleRecord_value_im (k : ℕ) (x : Record k) :
    hermiteFractionValue (walshLiveSampleFraction
        (walshLiveSampleDenominator (tally (fractionBits k))) (Dusk.mark x).2) =
      ((Grid.aspect x).im : ℚ) / 2 ^ fractionBits k := by
  rw [walshLiveSampleFraction_value, tally_length, walshLiveSampleFraction_whole_im]

/-- The fixed point value of a record along the imaginary axis. -/
theorem walshLiveSampleRecord_meaning_im (k : ℕ) (x : Record k) :
    (FixedPoint.value k x).im = ((Grid.aspect x).im : ℝ) / 2 ^ fractionBits k := by
  have hb : ((2 : ℂ) ^ fractionBits k) =
      (((2 : ℝ) ^ fractionBits k : ℝ) : ℂ) := by
    push_cast
    ring
  unfold FixedPoint.value Grid.meaning
  rw [hb, Complex.div_ofReal_im]
  simp [Grid.toC]

/-- Real parts and live samples agree after the common decoding. -/
theorem walshLiveSampleRecord_meaning_value (k : ℕ) (x : Record k) :
    (FixedPoint.value k x).re = ((hermiteFractionValue (walshLiveSampleFraction
      (walshLiveSampleDenominator (tally (fractionBits k))) (Dusk.mark x).1) : ℚ) : ℝ) := by
  rw [walshLiveSampleRecord_meaning, walshLiveSampleRecord_value]
  push_cast
  rfl

/-- The live real sample of a scheduled record, in the units the repair solver
consumes: exactly the real part of the fixed point value of that record. -/
theorem walshLiveSampleRecord_value_real (k : ℕ) (x : Record k) :
    ((hermiteFractionValue (walshLiveSampleFraction
        (walshLiveSampleDenominator (tally (fractionBits k))) (Dusk.mark x).1) : ℚ) : ℝ) =
      (FixedPoint.value k x).re :=
  (walshLiveSampleRecord_meaning_value k x).symm

/-- The live imaginary sample of a scheduled record is exactly the imaginary
part of its fixed point value. -/
theorem walshLiveSampleRecord_value_real_im (k : ℕ) (x : Record k) :
    ((hermiteFractionValue (walshLiveSampleFraction
        (walshLiveSampleDenominator (tally (fractionBits k))) (Dusk.mark x).2) : ℚ) : ℝ) =
      (FixedPoint.value k x).im := by
  rw [walshLiveSampleRecord_value_im, walshLiveSampleRecord_meaning_im]
  push_cast
  rfl

/-! ### The live sample banks of the packed rows -/

/-- The stored component word of a live record pair. -/
def walshLiveSampleWord (part : Bool) (p : Dusk.Pair) : Word := bif part then p.1 else p.2

/-- The live sample bank of one component: one fraction per requested row, read
positionally off the live record bank.  Rows past the end of the record bank are
filled with the neutral fraction, exactly like the packed-row scan. -/
def walshLiveRowSamples (n : Tally) (den : Word) (part : Bool) (bank : List Dusk.Pair) :
    WalshSampleBank :=
  (cutLists (n,(bank.map (fun p => walshLiveSampleFraction den (walshLiveSampleWord part p)))
    ++ fill walshRepairPadSample n)).1

/-- The live sample banks of a scheduled record bank: the real and the
imaginary component read. -/
def walshLiveSampleBanks (p : (Tally × Word) × List Dusk.Pair) :
    WalshSampleBank × WalshSampleBank :=
  (walshLiveRowSamples p.1.1 p.1.2 true p.2,walshLiveRowSamples p.1.1 p.1.2 false p.2)

private theorem fill_length {α : Type*} (a : α) (s : Tally) :
    (fill a s).length = s.length := by
  rw [fill_eq,List.length_replicate]

theorem walshLiveRowSamples_eq_take (n : Tally) (den : Word) (part : Bool)
    (bank : List Dusk.Pair) :
    walshLiveRowSamples n den part bank =
      (bank.map (fun p => walshLiveSampleFraction den (walshLiveSampleWord part p))
        ++ fill walshRepairPadSample n).take n.length := rfl

theorem walshLiveRowSamples_length (n : Tally) (den : Word) (part : Bool)
    (bank : List Dusk.Pair) : (walshLiveRowSamples n den part bank).length = n.length := by
  rw [walshLiveRowSamples_eq_take,List.length_take,List.length_append,fill_length]
  omega

/-- The live read: an existing row reads its own record component, a missing row
reads the neutral fraction. -/
theorem walshLiveRowSamples_getElem?_lt (n : Tally) (den : Word) (part : Bool)
    (bank : List Dusk.Pair) {r : ℕ} (hr : r < n.length) :
    (walshLiveRowSamples n den part bank)[r]? =
      if hb : r < bank.length then
        some (walshLiveSampleFraction den (walshLiveSampleWord part (bank[r]'hb)))
      else some walshRepairPadSample := by
  rw [walshLiveRowSamples_eq_take,List.getElem?_take,ite_eq_left hr,List.getElem?_append,
    List.length_map,List.getElem?_map]
  by_cases hb : r < bank.length
  · rw [dite_eq_left hb,ite_eq_left hb,List.getElem?_eq_getElem hb]
    simp
  · rw [dite_eq_right hb,ite_eq_right hb,fill_eq,List.getElem?_replicate,
      ite_eq_left (Nat.lt_of_le_of_lt (Nat.sub_le r bank.length) hr)]

/-- Rows past the end of the scheduled bank are not read at all. -/
theorem walshLiveRowSamples_getElem?_ge (n : Tally) (den : Word) (part : Bool)
    (bank : List Dusk.Pair) {r : ℕ} (hr : n.length ≤ r) :
    (walshLiveRowSamples n den part bank)[r]? = none := by
  rw [walshLiveRowSamples_eq_take,List.getElem?_take,ite_eq_right (by omega)]

theorem walshLiveRowSamples_length_record (k : ℕ) (den : Word) (part : Bool)
    (bank : List Dusk.Pair) :
    (walshLiveRowSamples (tally (walshShiftCount k)) den part bank).length =
      walshShiftCount k := by
  rw [walshLiveRowSamples_length,tally_length]

/-- Every live row is a valid fraction as soon as the denominator word is. -/
theorem walshLiveRowSamples_valid (n : Tally) (den : Word) (part : Bool)
    (bank : List Dusk.Pair) (hd : 0 < Bits.value den) :
    ∀ q ∈ walshLiveRowSamples n den part bank, hermiteFractionValid q := by
  intro q hq
  obtain ⟨r, hr⟩ := List.mem_iff_getElem?.mp hq
  by_cases hlt : r < n.length
  · rw [walshLiveRowSamples_getElem?_lt n den part bank hlt] at hr
    by_cases hb : r < bank.length
    · rw [dite_eq_left hb] at hr
      simp only [Option.some.injEq] at hr
      rw [← hr]
      exact walshLiveSampleFraction_valid hd _
    · rw [dite_eq_right hb] at hr
      simp only [Option.some.injEq] at hr
      rw [← hr]
      simp [walshRepairPadSample,hermiteFractionZero,hermiteFractionValid]
  · rw [walshLiveRowSamples_getElem?_ge n den part bank (by omega)] at hr
    simp at hr

/-- The live gate given by the fixed point precision is positive. -/
theorem walshLiveRowSamples_valid_record (k : ℕ) (part : Bool) (bank : List Dusk.Pair) :
    ∀ q ∈ walshLiveRowSamples (tally (walshShiftCount k))
      (walshLiveSampleDenominator (tally (fractionBits k))) part bank, hermiteFractionValid q :=
  walshLiveRowSamples_valid _ _ _ _ (walshLiveSampleDenominator_valid _)

/-- The two live banks of a scheduled record bank are exactly the row counts the
repair solver consumes. -/
theorem walshLiveSampleBanks_length (p : (Tally × Word) × List Dusk.Pair) :
    (walshLiveSampleBanks p).1.length = p.1.1.length ∧
      (walshLiveSampleBanks p).2.length = p.1.1.length :=
  ⟨walshLiveRowSamples_length _ _ _ _,walshLiveRowSamples_length _ _ _ _⟩

/-- Scheduled form of the bank row counts. -/
theorem walshLiveSampleBanks_length_record (k : ℕ) (den : Word) (bank : List Dusk.Pair) :
    (walshLiveSampleBanks ((tally (walshShiftCount k),den),bank)).1.length =
        walshShiftCount k ∧
      (walshLiveSampleBanks ((tally (walshShiftCount k),den),bank)).2.length =
        walshShiftCount k :=
  ⟨walshLiveRowSamples_length_record k den true bank,
    walshLiveRowSamples_length_record k den false bank⟩

/-- The live real sample bank of a scheduled family of records carries, row by
row, the real parts of the fixed point values of those records. -/
theorem walshLiveRowSamples_value_record (k : ℕ)
    (x : Fin (walshShiftCount k) → Record k) :
    (walshLiveRowSamples (tally (walshShiftCount k))
        (walshLiveSampleDenominator (tally (fractionBits k))) true
        (List.ofFn fun j => Dusk.mark (x j))).map
        (fun q => (hermiteFractionValue q : ℝ)) =
      List.ofFn (fun j => (FixedPoint.value k (x j)).re) := by
  have htake : walshLiveRowSamples (tally (walshShiftCount k))
      (walshLiveSampleDenominator (tally (fractionBits k))) true
      (List.ofFn fun j : Fin (walshShiftCount k) => Dusk.mark (x j)) =
      List.ofFn (fun j : Fin (walshShiftCount k) => walshLiveSampleFraction
        (walshLiveSampleDenominator (tally (fractionBits k)))
        (Dusk.mark (x j)).1) := by
    rw [walshLiveRowSamples_eq_take,tally_length,List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp),List.map_ofFn]
    rfl
  rw [htake,List.map_ofFn,List.ofFn_inj]
  funext j
  exact walshLiveSampleRecord_value_real k (x j)

/-- The live imaginary sample bank of a scheduled family of records carries the
imaginary parts of the fixed point values of those records. -/
theorem walshLiveRowSamples_value_record_im (k : ℕ)
    (x : Fin (walshShiftCount k) → Record k) :
    (walshLiveRowSamples (tally (walshShiftCount k))
        (walshLiveSampleDenominator (tally (fractionBits k))) false
        (List.ofFn fun j => Dusk.mark (x j))).map
        (fun q => (hermiteFractionValue q : ℝ)) =
      List.ofFn (fun j => (FixedPoint.value k (x j)).im) := by
  have htake : walshLiveRowSamples (tally (walshShiftCount k))
      (walshLiveSampleDenominator (tally (fractionBits k))) false
      (List.ofFn fun j : Fin (walshShiftCount k) => Dusk.mark (x j)) =
      List.ofFn (fun j : Fin (walshShiftCount k) => walshLiveSampleFraction
        (walshLiveSampleDenominator (tally (fractionBits k)))
        (Dusk.mark (x j)).2) := by
    rw [walshLiveRowSamples_eq_take,tally_length,List.take_append_of_le_length (by simp),
      List.take_of_length_le (by simp),List.map_ofFn]
    rfl
  rw [htake,List.map_ofFn,List.ofFn_inj]
  funext j
  exact walshLiveSampleRecord_value_real_im k (x j)

/-! ### Bounded conversion of a selected prefix -/

abbrev WalshSampleInput := (Tally × Word) × List Dusk.Pair

/-- Cut before decoding, so the common denominator is copied only to records
in the requested prefix. -/
def walshSamplePrefix (p : WalshSampleInput) : List Dusk.Pair :=
  (cutLists (p.1.1,p.2)).1

private theorem walshSamplePrefix_easy : Easy walshSamplePrefix := by
  exact (easy_cut (show Easy (fun p : WalshSampleInput => (p.1.1,p.2)) by fun_prop)).fstCompose

private theorem walshLiveRowSamples_prefix (p : WalshSampleInput) (part : Bool) :
    walshLiveRowSamples p.1.1 p.1.2 part (walshSamplePrefix p) =
      walshLiveRowSamples p.1.1 p.1.2 part p.2 := by
  simp only [walshLiveRowSamples_eq_take, walshSamplePrefix, cutLists,
    List.map_take, List.take_append, List.take_take, min_self, List.length_take,
    List.length_map]
  have h : p.1.1.length - min p.1.1.length p.2.length = p.1.1.length - p.2.length := by omega
  rw [h]

private def walshSampleMapped (p : WalshSampleInput) : List (Word × Dusk.Pair) :=
  (walshSamplePrefix p).map (fun r => (p.1.2,r))

private def walshSampleWordPair (p : Word × Dusk.Pair) : HermiteFraction × HermiteFraction :=
  (walshLiveSampleFraction p.1 p.2.1,walshLiveSampleFraction p.1 p.2.2)

private theorem walshSampleWordPair_easy : Easy walshSampleWordPair := by
  unfold walshSampleWordPair walshLiveSampleFraction
  fun_prop

private def walshSamplePad (p : Tally × List (HermiteFraction × HermiteFraction)) :
    WalshSampleBank × WalshSampleBank :=
  ((cutLists (p.1,p.2.map Prod.fst ++ fill walshRepairPadSample p.1)).1,
   (cutLists (p.1,p.2.map Prod.snd ++ fill walshRepairPadSample p.1)).1)

private theorem walshSamplePad_easy : Easy walshSamplePad := by
  let I := Tally × List (HermiteFraction × HermiteFraction)
  have real : Easy (fun p : I => (p.1,p.2.map Prod.fst ++ fill walshRepairPadSample p.1)) := by fun_prop
  have imag : Easy (fun p : I => (p.1,p.2.map Prod.snd ++ fill walshRepairPadSample p.1)) := by fun_prop
  exact (easy_cut real).fstCompose.pair (easy_cut imag).fstCompose

private theorem walshSamplePad_eq (p : WalshSampleInput) :
    walshSamplePad (p.1.1,(walshSampleMapped p).map walshSampleWordPair) =
      walshLiveSampleBanks p := by
  simp only [walshSamplePad,walshSampleMapped,walshSampleWordPair,List.map_map,
    Function.comp_def,walshLiveSampleBanks,← walshLiveRowSamples_prefix p]
  rfl

/-- Actual tape command for a packed bank already in the selected sample
order. The explicit work budget charges one scan of the input and denominator
copies only for the consumed prefix, not its tail. -/
def walshLiveSampleBudget (p : WalshSampleInput) : ℕ :=
  size p + ((walshSamplePrefix p).length+1)*size p.1.2 + size (walshSamplePrefix p) +
  2 * size p.1.1 + size (walshSampleMapped p) +
  size (p.1.1,(walshSampleMapped p).map walshSampleWordPair)

theorem walshLiveSampleBanks_bounded :
    BoundedTask walshLiveSampleBudget (fun p => size p + walshLiveSampleBudget p)
      (send : WalshSampleInput → Tree) (fun p => send (walshLiveSampleBanks p)) := by
  let prep (p : WalshSampleInput) := (p.1.1,(p.1.2,walshSamplePrefix p))
  have prepEasy : Easy prep := by
    unfold prep
    exact (by fun_prop : Easy (fun p : WalshSampleInput => p.1.1)).pair
      ((by fun_prop : Easy (fun p : WalshSampleInput => p.1.2)).pair walshSamplePrefix_easy)
  have spread := (Cartesian.broadcastLeft (X := Word) (Y := Dusk.Pair)).on (fun p => (prep p).2)
  have convert := walshSampleWordPair_easy.mapping.on walshSampleMapped
  let pad (p : WalshSampleInput) := (p.1.1,(walshSampleMapped p).map walshSampleWordPair)
  have run := ((Task.compose prepEasy (spread.right (fun p => send p.1.1))).compose
    (convert.right (fun p => send p.1.1))).compose (walshSamplePad_easy.on pad)
  refine ((BoundedTask.of_time run).mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun p => congrArg send (walshSamplePad_eq p))
  all_goals
    intro p
    simp only [prep, pad, walshLiveSampleBudget]
    have hr : (send p.1.1).count = size p.1.1 := rfl
    have hp : (send p).count = size p := rfl
    omega

/-! ### The wire assembly on live record-bank samples -/

/-- Repair assembly specialized to positional reads. Its input already
contains the sample words, so this discharges only the two row-count
hypotheses, not the tape computation or spectral correctness of the reads. -/
theorem walshWireAssembly_live_bounded {I : Type} (k n : I → ℕ)
    (e : ∀ i, WalshPieceEndpoints (k i)) (sign : ∀ i, Fin (walshQueryCount (k i)) → ZMod 2)
    (den : I → Word) (bank : I → List Dusk.Pair) (wire : I → Header.Wire)
    (records : I → Tree) :
    ∃ time space : I → ℕ,
      BoundedTask time space
        (fun i => .fork (send ((wire i, liveCheckInput ⟨k i, sign i,
          walshLiveRowSamples (tally (walshShiftCount (k i))) (den i) true (bank i),
          walshLiveRowSamples (tally (walshShiftCount (k i))) (den i) false (bank i)⟩),
          ((tally (k i), walshPieceEndpointWords (k i) (e i)), tally (n i)))) (records i))
        (fun i => .fork (send (walshPieceSeedOut (wire i) (k i) (walshSignWord (sign i))
          (walshLiveRepairChecks (sign i)
            (walshLiveRowSamples (tally (walshShiftCount (k i))) (den i) true (bank i))
            (walshLiveRowSamples (tally (walshShiftCount (k i))) (den i) false (bank i)))
          (List.ofFn (walshPieceRecordCoeff (k i) (e i) (n i))))) (records i)) := by
  let a : I → WalshSampleBank := fun i =>
    walshLiveRowSamples (tally (walshShiftCount (k i))) (den i) true (bank i)
  let b : I → WalshSampleBank := fun i =>
    walshLiveRowSamples (tally (walshShiftCount (k i))) (den i) false (bank i)
  exact walshWireAssembly_bounded k n e sign a b wire records
    (fun i => walshLiveRowSamples_length_record (k i) (den i) true (bank i))
    (fun i => walshLiveRowSamples_length_record (k i) (den i) false (bank i))

#print axioms walshLiveSampleDenominator_value
#print axioms walshLiveSampleRecord_value
#print axioms walshLiveSampleRecord_meaning
#print axioms walshLiveSampleRecord_meaning_value
#print axioms walshLiveRowSamples_getElem?_lt
#print axioms walshLiveRowSamples_getElem?_ge
#print axioms walshLiveSampleRecord_value_im
#print axioms walshLiveSampleRecord_meaning_im
#print axioms walshLiveSampleRecord_value_real
#print axioms walshLiveSampleRecord_value_real_im
#print axioms walshLiveRowSamples_length_record
#print axioms walshLiveRowSamples_valid
#print axioms walshLiveRowSamples_valid_record
#print axioms walshLiveSampleBanks_length_record
#print axioms walshLiveRowSamples_value_record
#print axioms walshLiveRowSamples_value_record_im
#print axioms walshLiveSampleBanks_bounded
#print axioms walshLiveSampleDenominator_easy
#print axioms walshWireAssembly_live_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
