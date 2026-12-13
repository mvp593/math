/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSampleSizing
import SampleTraversal
import OAI.Computability.NearSquareRoot.PrecisionDigitInput
import OAI.Computability.NearSquareRoot.BoundedProgram

/-! The outer interpolation wrapper computes its parameters from the measured
binary input width on the same fixed machine at every width. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open Code Bits Brief Carry Staff Strip

private theorem clog_succ_sub_one (n : ℕ) : Nat.clog 2 (n + 1) - 1 = Nat.log 2 n := by
  by_cases hn : n = 0
  · simp [hn]
  have hlow : Nat.log 2 n < Nat.clog 2 (n + 1) :=
    Nat.lt_clog_iff_pow_lt (by decide) |>.mpr
      (Nat.lt_succ_of_le (Nat.pow_log_le_self 2 hn))
  have hhigh : Nat.clog 2 (n + 1) ≤ Nat.log 2 n + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self (by decide) n)
  omega

private theorem realize_log {I : Type} {r : Regime I} {a : I → ℕ} (aFigure : Figure r a) :
    Realizes r (fun i => Nat.log 2 (a i)) := by
  have rounded := (aFigure.added (Figure.natural 1)).short_log
  simpa only [clog_succ_sub_one] using rounded.minused (Realizes.fix 1)

private theorem sampleSplit_figure {I : Type} (n : I → ℕ) :
    Figure (city n) (sampleSplitCount ∘ n) := by
  have kn := realize_log ((Figure.natural (r := city n) 2).added (guide_city n).amount_)
  have e := (realize_log (Figure.of_spoken kn)).dividing (Realizes.fix 5)
  exact (Figure.natural 2).repeated e

private theorem sampleLimb_figure {I : Type} (n : I → ℕ) :
    Figure (city n) (sampleLimbWidth ∘ n) := by
  have split := sampleSplit_figure n
  exact (((guide_city n).amount_.added split).subtracted (Figure.natural 1)).quotients split

private theorem sampleNodeHeight_figure {I : Type} (n : I → ℕ) :
    Figure (city n) (fun i => Nat.clog 2 (2 * sampleSplitCount (n i))) :=
  Figure.of_spoken (((Figure.natural 2).multiplied (sampleSplit_figure n)).short_log)

private theorem sampleOperandWidth_figure {I : Type} (n : I → ℕ) :
    Figure (city n) (fun i => interpolationOperandWidth (sampleLimbWidth (n i))
      (sampleSplitCount (n i))) :=
  (sampleLimb_figure n).added ((sampleSplit_figure n).multiplied (sampleNodeHeight_figure n))

private theorem unary_from_measured_width {I : Type} {n f : I → ℕ} (figure : Figure (city n) f)
    (B : ℕ) (fits : ∀ i, f i ≤ B * (n i + 1)) :
    Carries (measure n) (journals n).header (fun i => send (tally (f i))) := by
  obtain ⟨words, hwords, hval⟩ := figure
  have wordTask := Regime.Small.cooked (wealthy n) hwords
  have binary := wordTask.times (here n) 8 (fun i => by
    have below := Param.load_below (n i)
    have amount := Param.amount_l (n i)
    change ((Param.load (n i) : ℕ) : ℝ) ≤ (8 : ℝ) * ((n i : ℝ) + 1)
    exact_mod_cast (by omega : Param.load (n i) ≤ 8 * (n i + 1)))
  obtain ⟨K, hK⟩ := binary.out
  have convert := rice.on words
  simp only [hval] at convert
  apply binary.sequence
  refine ⟨here n, _, convert, K + B + 1, fun i => ?_⟩
  have hw := hK i
  change (size (words i) : ℝ) ≤ (K : ℝ) * measure n i at hw
  have hv : (f i : ℝ) ≤ (B : ℝ) * measure n i := by exact_mod_cast fits i
  push_cast
  nlinarith only [hw, hv, here n i]

theorem sampleSplitCount_le (n : ℕ) : sampleSplitCount n ≤ 2 + n := by
  calc
    sampleSplitCount n ≤ (sampleSplitCount n) ^ 5 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (sampleSplitCount_pos n)
        (show (1 : ℕ) ≤ 5 by decide)
    _ ≤ sampleLogWidth n := (sampleSplitCount_fifthRoot n).1
    _ ≤ 2 + n := Nat.log_le_self _ _

private theorem limbWidth_le (n : ℕ) : sampleLimbWidth n ≤ 2 * (n + 1) := by
  have hcount := sampleSplitCount_le n
  have hprod := (sampleLimbWidth_padding n).2
  have hlimb : sampleLimbWidth n ≤ sampleSplitCount n * sampleLimbWidth n :=
    Nat.le_mul_of_pos_left _ (sampleSplitCount_pos n)
  omega

private theorem operandWidth_le (n : ℕ) :
    interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) ≤ 4 * (n + 1) := by
  have hle := sampleOperandWidth_mul_split_le n
  have hwidth : interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) ≤
      sampleSplitCount n * interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n) :=
    Nat.le_mul_of_pos_left _ (sampleSplitCount_pos n)
  omega

/-- A fixed header command produces the selected limb count and width, along
with the operand width used by every raw sample call. The command reads its
input width in binary and includes the time to write the three unary outputs. -/
theorem sampleWidths_from_header {I : Type} (n : I → ℕ) :
    Carries (measure n) (journals n).header (fun i => send
      (tally (sampleSplitCount (n i)), (tally (sampleLimbWidth (n i)),
        tally (interpolationOperandWidth (sampleLimbWidth (n i)) (sampleSplitCount (n i)))))) := by
  have split := unary_from_measured_width (sampleSplit_figure n) 2 (fun i => by
    have h := sampleSplitCount_le (n i)
    dsimp only [Function.comp_apply]
    omega)
  have limb := unary_from_measured_width (sampleLimb_figure n) 2 (fun i => limbWidth_le (n i))
  have operand := unary_from_measured_width (sampleOperandWidth_figure n) 4 (fun i => operandWidth_le (n i))
  exact split.twice (limb.twice operand)

/-- Carry the measured input width to the reconstruction pass together with
the original operands. The width tally is generated on tape. -/
theorem inputWithWidth_bounded {I : Type} {n : I → ℕ} (x y : I → Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i) :
    OAI.Computability.NearSquareRoot.Space.BoundedTask (fun i => n i + 1)
      (fun i => 5 * (n i + 1)) (fun i => send (x i, y i))
      (fun i => send (tally (n i), (x i, y i))) := by
  have width := unary_from_measured_width (guide_city n).amount_ 1 (fun i => by omega)
  have prepare := (Brief.launch x y hx hy).chain
    (width.first (Brief.smallWords x y hx hy))
  have run := prepare.runs.release
  have task := run.conform (b' := fun i => n i + 1)
    (fun i => by
      rw [show Brief.measure n i = ((n i + 1 : ℕ) : ℝ) by simp [Brief.measure]]
      exact Nat.ceil_natCast _) (fun _ => rfl) (fun _ => rfl)
  apply (OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time task).mono (fun _ => le_rfl)
  intro i
  change size (x i, y i) + (n i + 1) ≤ 5 * (n i + 1)
  simp only [size_prod, size_word, hx, hy]
  omega

/-- The exact width parameter words passed to the sample wrapper. -/
def sampleWidthWords (n : ℕ) : Tally × (Tally × Tally) :=
  (tally (sampleSplitCount n), (tally (sampleLimbWidth n),
    tally (interpolationOperandWidth (sampleLimbWidth n) (sampleSplitCount n))))

/-- Little-endian fixed-width limbs, including the top limb with its zero padding. -/
noncomputable def selectedSampleDigits (n : ℕ) (x : Word) : List Word :=
  List.ofFn (Lea.crop (sampleLimbWidth n) (sampleSplitCount n) x.reverse)

private theorem littleEndianValue_words (u : ℕ) (xs : List Word)
    (h : ∀ w ∈ xs, w.length = u) :
    littleEndianValue (2 ^ u) (xs.map value) = value xs.flatten := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp)
    have hxs : ∀ w ∈ xs, w.length = u := fun w hw => h w (by simp [hw])
    simp only [List.map_cons, littleEndianValue, List.flatten_cons, value_append, hx, ih hxs]

theorem selectedSampleDigits_spec (n : ℕ) (x : Word) (hx : x.length = n) :
    (selectedSampleDigits n x).length = sampleSplitCount n ∧
      (∀ w ∈ selectedSampleDigits n x, w.length = sampleLimbWidth n) ∧
      littleEndianValue (2 ^ sampleLimbWidth n) ((selectedSampleDigits n x).map value) = bitValue x := by
  let u := sampleLimbWidth n
  let r := sampleSplitCount n
  have widths : ∀ w ∈ selectedSampleDigits n x, w.length = u := by
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    exact (Lea.crop_ u r x.reverse).1 i
  refine ⟨List.length_ofFn, widths, ?_⟩
  have hfit : value x.reverse < 2 ^ (r * u) := by
    have hlen : x.reverse.length ≤ r * u := by
      rw [List.length_reverse, hx]
      exact (sampleLimbWidth_padding n).1
    exact (value_lt _).trans_le (Nat.pow_le_pow_right (by decide) hlen)
  rw [littleEndianValue_words u _ widths]
  change value (Lea.parcel (Lea.crop u r x.reverse)) = bitValue x
  rw [(Lea.crop_ u r x.reverse).2, sized_low, Nat.mod_eq_of_lt hfit, endianness]

/-- The outer wrapper measures either operand, prepares the size words, and
reverses, pads and cuts both operands in linear time and space. The same tape
command accepts every width in the family. -/
theorem selectedSampleInput_carries {I : Type} {n : I → ℕ} (x y : I → Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i) :
    Carries (measure n) (fun i => send (x i, y i))
      (fun i => send (sampleWidthWords (n i),
        (selectedSampleDigits (n i) (x i), selectedSampleDigits (n i) (y i)))) := by
  let r i := sampleSplitCount (n i)
  let u i := sampleLimbWidth (n i)
  let widths i := sampleWidthWords (n i)
  let rulerInput i := (tally (r i), tally (u i))
  let rulers i := List.replicate (r i) (tally (u i))
  have sizes : Carries (measure n) (journals n).header (fun i => send (widths i)) :=
    sampleWidths_from_header n
  have selectPair : Easy (fun p : Tally × (Tally × Tally) => (p.1, p.2.1)) := by fun_prop
  have pair : Carries (measure n) (journals n).header (fun i => send (rulerInput i)) :=
    sizes.chain (Carries.func (y := widths) (here n) sizes.out _ selectPair)
  have gen := (generate (X := Tally)).on rulerInput
  simp only [rulerInput, tally_length] at gen
  have tallies : Carries (measure n) (journals n).header (fun i => send (rulers i)) := by
    apply pair.sequence
    refine ⟨here n, _, gen, 12, fun i => ?_⟩
    rw [size_tally, tally_length]
    have hr := sampleSplitCount_le (n i)
    have hu := limbWidth_le (n i)
    have hru := (sampleLimbWidth_padding (n i)).2.le
    dsimp only [r, u] at *
    unfold Brief.measure
    norm_cast
    nlinarith only [hr, hu, hru]
  have flat := tallies.chain (Carries.func (y := rulers) (here n) tallies.out _ Easy.flatten)
  have header := sizes.twice (tallies.twice flat)
  have prepared := (Brief.launch x y hx hy).chain
    (header.first (Brief.smallWords x y hx hy))
  let p i := ((widths i, (rulers i, (rulers i).flatten)), (x i, y i))
  let parse (z : ((Tally × (Tally × Tally)) × (List Tally × Tally)) × (Word × Word)) :=
    (z.1.1, (Lea.saw (z.1.2, z.2.1.reverse), Lea.saw (z.1.2, z.2.2.reverse)))
  have easyParse : Easy parse := by
    dsimp [parse]
    fun_prop
  have run := prepared.chain (Carries.func (y := p) (here n) prepared.out parse easyParse)
  have flatten (i : I) : (rulers i).flatten = tally (r i * u i) := by
    simp [rulers, tally]
  have parsed (i : I) : parse (p i) = (widths i,
      (selectedSampleDigits (n i) (x i), selectedSampleDigits (n i) (y i))) := by
    dsimp only [parse, p]
    rw [flatten, Lea.sawn, Lea.sawn]
    rfl
  simpa only [parsed, Function.comp_def, widths] using run

/-- Resource-bounded form of the front-end task for direct composition with
the runtime sample sweep. The command and its constant are uniform in `n`. -/
theorem selectedSampleInput_bounded {I : Type} {n : I → ℕ} (x y : I → Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i) :
    OAI.Computability.NearSquareRoot.Space.BoundedTask (fun i => n i + 1)
      (fun i => 5 * (n i + 1)) (fun i => send (x i, y i))
      (fun i => send (sampleWidthWords (n i),
        (selectedSampleDigits (n i) (x i), selectedSampleDigits (n i) (y i)))) := by
  have run := (selectedSampleInput_carries x y hx hy).runs.release
  have task := run.conform (b' := fun i => n i + 1)
    (fun i => by
      rw [show Brief.measure n i = ((n i + 1 : ℕ) : ℝ) by simp [Brief.measure]]
      exact Nat.ceil_natCast _) (fun _ => rfl) (fun _ => rfl)
  apply (OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time task).mono (fun _ => le_rfl)
  intro i
  change size (x i, y i) + (n i + 1) ≤ 5 * (n i + 1)
  simp only [size_prod, size_word, hx, hy]
  omega

private def sampleNodeArguments (n : ℕ) : Tally × Tally :=
  (tally (Nat.clog 2 (2 * sampleSplitCount n)), tally (2 * sampleSplitCount n - 1))

private theorem sampleNodeArguments_from_header {I : Type} (n : I → ℕ) :
    Carries (measure n) (journals n).header (fun i => send (sampleNodeArguments (n i))) := by
  have height := unary_from_measured_width (sampleNodeHeight_figure n) 4 (fun i => by
    have hr := sampleSplitCount_le (n i)
    have hp := sampleSplitCount_pos (n i)
    have hh := clog_succ_sub_one (2 * sampleSplitCount (n i) - 1)
    have hl := Nat.log_le_self 2 (2 * sampleSplitCount (n i) - 1)
    rw [show 2 * sampleSplitCount (n i) - 1 + 1 = 2 * sampleSplitCount (n i) by omega] at hh
    omega)
  have twiceSplit := (Figure.natural (r := city n) 2).multiplied (sampleSplit_figure n)
  have countFigure := twiceSplit.subtracted (Figure.natural 1)
  have count := unary_from_measured_width countFigure 4 (fun i => by
    have hr := sampleSplitCount_le (n i)
    dsimp only [Function.comp_apply]
    omega)
  exact height.twice count

/-- The ordered nodes generated using the selected sample count. -/
def selectedSampleNodes (n : ℕ) : List Word := sharedSampleNodeWordPrefix (sampleNodeArguments n)

theorem selectedSampleNodes_eq_prefix (n : ℕ) :
    selectedSampleNodes n =
      (scalingRunWords (Nat.clog 2 (2 * sampleSplitCount n))).take (2 * sampleSplitCount n - 1) := by
  simp only [selectedSampleNodes, sharedSampleNodeWordPrefix, sampleNodeArguments, tally_length]

theorem selectedSampleNodes_values (n : ℕ) :
    (selectedSampleNodes n).map value = List.range (2 * sampleSplitCount n - 1) := by
  simpa only [selectedSampleNodes_eq_prefix]
    using sharedSampleCandidatePrefix_values (sampleSplitCount n) (sampleSplitCount_pos n)

/-- Generate the ordered samples' node table from the binary width on tape.
The clock charges the padded enumeration and the truncation scan. -/
theorem selectedSampleNodes_from_header {I : Type} (n : I → ℕ) :
    Carries (measure n) (journals n).header (fun i => send (selectedSampleNodes (n i))) := by
  apply (sampleNodeArguments_from_header n).sequence
  have generateNodes := sharedSampleNodeWordPrefix_computes.on (fun i => sampleNodeArguments (n i))
  refine ⟨here n, _, generateNodes, 240, fun i => ?_⟩
  let r := sampleSplitCount (n i)
  let h := Nat.clog 2 (2 * r)
  have hr := sampleSplitCount_le (n i)
  have hrPos : 0 < r := sampleSplitCount_pos (n i)
  have hh : r * h ≤ 2 + n i := by
    have hpad : r ^ 2 * h ≤ 2 + n i := sampleSplitCount_padding_le (n i)
    have hrs : r ≤ r ^ 2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right hrPos (show (1 : ℕ) ≤ 2 by decide)
    exact (Nat.mul_le_mul_right h hrs).trans hpad
  have hp : 2 ^ h ≤ 4 * r := (sharedSampleNodeCandidateCount_lt r hrPos).le
  have hwork : (h + 1) * 2 ^ h ≤ 8 * (n i + 2) := by
    calc
      _ ≤ (h + 1) * (4 * r) := Nat.mul_le_mul_left _ hp
      _ = 4 * (r * h + r) := by ring
      _ ≤ _ := by dsimp only [r] at *; omega
  have hspace : (2 * h + 2) * 2 ^ h = 2 * ((h + 1) * 2 ^ h) := by ring
  simp only [sampleNodeArguments, tally_length]
  change ((12 * (h + 1) * 2 ^ h + size (scalingRunWords h, tally (2 * r - 1)) : ℕ) : ℝ)
    + 1 ≤
    (240 : ℝ) * ((n i : ℝ) + 1)
  rw [size_prod, scalingRunWords_size, size_tally, tally_length, hspace]
  norm_cast
  rw [Nat.mul_assoc 12]
  dsimp only [r] at *
  omega

/-- Prepare one digit bank, the common sample width, and the ordered node
table on one machine. The width and node table are computed from the input. -/
theorem selectedSampleBank_bounded {I : Type} {n : I → ℕ} (x y : I → Word)
    (hx : ∀ i, (x i).length = n i) (hy : ∀ i, (y i).length = n i) :
    OAI.Computability.NearSquareRoot.Space.BoundedTask (fun i => n i + 1)
      (fun i => 5 * (n i + 1)) (fun i => send (x i, y i))
      (fun i => send (selectedSampleNodes (n i), (sampleWidthWords (n i),
        (selectedSampleDigits (n i) (x i), selectedSampleDigits (n i) (y i))))) := by
  let withInput i := (selectedSampleNodes (n i), (x i, y i))
  have nodesWithInput : Carries (measure n) (fun i => send (x i, y i))
      (fun i => send (withInput i)) :=
    (Brief.launch x y hx hy).chain
      ((selectedSampleNodes_from_header n).first (Brief.smallWords x y hx hy))
  have nodes := nodesWithInput.chain
    (Carries.func (y := withInput) (here n) nodesWithInput.out _ Easy.fst)
  have run := (nodes.twice (selectedSampleInput_carries x y hx hy)).runs.release
  have task := run.conform (b' := fun i => n i + 1)
    (fun i => by
      rw [show Brief.measure n i = ((n i + 1 : ℕ) : ℝ) by simp [Brief.measure]]
      exact Nat.ceil_natCast _) (fun _ => rfl) (fun _ => rfl)
  apply (OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time task).mono (fun _ => le_rfl)
  intro i
  change size (x i, y i) + (n i + 1) ≤ 5 * (n i + 1)
  simp only [size_prod, size_word, hx, hy]
  omega

end AdaptiveTape

#print axioms AdaptiveTape.sampleWidths_from_header
#print axioms AdaptiveTape.inputWithWidth_bounded
#print axioms AdaptiveTape.selectedSampleDigits_spec
#print axioms AdaptiveTape.selectedSampleInput_carries
#print axioms AdaptiveTape.selectedSampleInput_bounded
#print axioms AdaptiveTape.selectedSampleNodes_values
#print axioms AdaptiveTape.selectedSampleNodes_from_header
#print axioms AdaptiveTape.selectedSampleBank_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
