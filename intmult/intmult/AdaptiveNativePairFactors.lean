/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePairLoopABI
import AdaptiveNativeClockWrap

/-! Clock-wrap pair factors for the native pair loop: the `Poly` generator of
the ascending-input / successor-with-wrap enumeration, its legality, and its
decode to `AdaptiveNativeClockWrap.clockWrap` over `ZMod P`. -/
namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Code.Iter
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativeDigitOrdinal

/-- The unit word: value `1`, length `1`. -/
def wordOne : Word := [true]

theorem wordOne_value : value wordOne = 1 := rfl
theorem wordOne_length : wordOne.length = 1 := rfl

/-- Successor tallies with wrap: `[tally 1, …, tally (b-1), tally 0]` for
`tally b`, i.e. `(lineup t).tail ++ [tally 0]`. -/
def succList (t : Tally) : List Tally := (lineup t).tail ++ [tally 0]

/-- The clock-wrap factors: input digits ascend `0, 1, …, b-1` (from
`lineup (tally b)`), output is successor with wrap to `0`, coefficient word
`wordOne`. Built with `lock` (zipFair + map). -/
def clockWrapFactors (t : Tally) : List Factor :=
  lock (fun p => (wordOne, p.1, p.2)) (tally 0) (tally 0) (lineup t, succList t)

/-- `List.tail` is `Easy`. -/
theorem easy_tail {α : Type*} [Codec α] : Easy (List.tail : List α → List α) := by
  suffices h : (List.tail : List α → List α) =
      (fun l => List.casesOn l ([] : List α) (fun _ xs => xs)) from h ▸
        Easy.listCase ([] : List α)
          (Easy.snd : Easy (fun p : α × List α => p.2))
  funext l
  cases l <;> rfl

/-- `succList` is `Poly`. -/
theorem poly_succList : Poly succList :=
  ((poly_line.compose easy_tail.poly).app
    (OAI.Computability.IntegerMultiplication.Code.Poly.const
      (([tally 0] : List Tally))))

/-- `clockWrapFactors` is a `Poly` generator of `List Factor`. -/
theorem poly_clockWrapFactors : Poly clockWrapFactors := by
  unfold clockWrapFactors
  have hpair : Poly (fun t : Tally => (lineup t, succList t)) := poly_line.pair poly_succList
  have hF : Easy (fun p : Tally × Tally => (wordOne, p.1, p.2)) := by fun_prop
  exact OAI.Computability.IntegerMultiplication.Code.Poly.compose hpair
    (easy_lock _ hF (tally 0) (tally 0)).poly

/-- Successor-with-wrap tallies over `tally b` are `tally ((i+1) % b)` for
`i` ascending in `finRange b`. -/
theorem succList_tally {b : ℕ} (hb : 0 < b) :
    succList (tally b)
      = (List.finRange b).map (fun i => tally ((i.val + 1) % b)) := by
  have hlen : (lineup (tally b)).length = b := by simp [lined]
  have htail : (lineup (tally b)).tail.length = b - 1 := by
    simp [List.length_tail, hlen]
  have hslen : (succList (tally b)).length = b := by
    simp [succList, htail]
    omega
  apply List.ext_getElem
  · rw [hslen]; simp
  · intro i hi1 hi2
    have hi : i < b := by
      have := hi2
      simp only [List.length_map, List.length_finRange] at this
      exact this
    have hi1' : i < (succList (tally b)).length := hi1
    have hib' : i < b := hslen ▸ hi1'
    by_cases hcase : i < b - 1
    · have h1 : (succList (tally b))[i]'(hi1') = tally (i + 1) := by
        show ((lineup (tally b)).tail ++ [tally 0])[i]'(by
          simp only [List.length_append, htail]; omega) = tally (i + 1)
        rw [List.getElem_append_left
          (show i < (lineup (tally b)).tail.length from by rw [htail]; exact hcase)]
        show (lineup (tally b)).tail[i]'(by rw [htail]; exact hcase) = tally (i + 1)
        rw [List.getElem_tail]
        show (lineup (tally b))[i + 1]'(by rw [hlen]; omega) = tally (i + 1)
        simp [lined]
      rw [h1]
      show tally (i + 1)
        = ((List.finRange b).map (fun i => tally ((i.val + 1) % b)))[i]'(by
            simp only [List.length_map, List.length_finRange]; exact hi)
      rw [List.getElem_map, List.getElem_finRange]
      show tally (i + 1) = tally ((i + 1) % b)
      congr 1
      rw [Nat.mod_eq_of_lt (by omega : i + 1 < b)]
    · have hib : i = b - 1 := by omega
      have h1 : (succList (tally b))[i]'(hi1') = tally 0 := by
        show ((lineup (tally b)).tail ++ [tally 0])[i]'(by
          simp only [List.length_append, htail, List.length_cons, List.length_nil]
          omega) = tally 0
        rw [List.getElem_append_right]
        · simp [htail, hib]
        · rw [htail]; omega
      rw [h1]
      show tally 0
        = ((List.finRange b).map (fun i => tally ((i.val + 1) % b)))[i]'(by
            simp only [List.length_map, List.length_finRange]; exact hi)
      rw [List.getElem_map, List.getElem_finRange]
      show tally 0 = tally ((i + 1) % b)
      congr 1
      have hbi : i + 1 = b := by omega
      rw [hbi, Nat.mod_self]

/-- The generated factors, enumerated over ascending input digits:
`(wordOne, tally i, tally ((i+1) % b))` for `i : Fin b` in `finRange` order. -/
theorem clockWrapFactors_eq {b : ℕ} (hb : 0 < b) :
    clockWrapFactors (tally b)
      = (List.finRange b).map
          (fun i => (wordOne, tally i.val, tally ((i.val + 1) % b))) := by
  have hline : lineup (tally b) = (List.finRange b).map (fun i => tally i.val) := by
    simp [lined, List.ofFn_eq_map]
  unfold clockWrapFactors lock
  rw [hline, succList_tally hb, fair]
  simp [List.map_map]

theorem clockWrapFactors_length {b : ℕ} (hb : 0 < b) :
    (clockWrapFactors (tally b)).length = b := by
  rw [clockWrapFactors_eq hb]
  simp

/-- Every generated factor is legal for any shape with this `b` whose width
`w` accommodates `wordOne` (i.e. `1 ≤ w`). -/
theorem clockWrapFactors_legal {b : ℕ} (hb : 0 < b) (i : Shape)
    (hib : i.b = b) (hw : wordOne.length ≤ i.w) (f : Factor)
    (hf : f ∈ clockWrapFactors (tally b)) : legal i f := by
  rw [clockWrapFactors_eq hb, List.mem_map] at hf
  obtain ⟨j, _, rfl⟩ := hf
  refine ⟨by simpa [wordOne_length] using hw, ?_, ?_⟩
  · simp only [tally_length, hib]
    exact j.isLt
  · simp only [tally_length, hib]
    exact Nat.mod_lt _ hb

/-- Decode a factor to a digit pair over a field `K`: input/output digits are
the tally lengths (mod `b`, identity on legal factors), coefficient is the
word value cast into `K`. -/
def decodeClockFactor {b : ℕ} (hb : 0 < b) (K : Type*) [Field K] (f : Factor) :
    AdaptiveNativeDigitOrdinal.Pair b K :=
  (⟨f.2.1.length % b, Nat.mod_lt _ hb⟩, ⟨f.2.2.length % b, Nat.mod_lt _ hb⟩,
    (value f.1 : K))

/-- Decoding the generated factors gives exactly `clockWrap` over `K`. -/
theorem decode_clockWrapFactors {b : ℕ} [NeZero b] (K : Type*) [Field K] :
    (clockWrapFactors (tally b)).map (decodeClockFactor (NeZero.pos b) K)
      = AdaptiveNativeClockWrap.clockWrap (K := K) (b := b) := by
  have hb : 0 < b := NeZero.pos b
  rw [clockWrapFactors_eq hb]
  unfold AdaptiveNativeClockWrap.clockWrap decodeClockFactor
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply, wordOne_value, Nat.cast_one]
  congr 1
  · congr 1
    simp [Nat.mod_eq_of_lt i.isLt]
  · congr 1
    congr 1
    simp

/-- Specialization to `ZMod P` for prime `P`: decoding the generated factors
gives `clockWrap` over `ZMod P`. -/
theorem decode_clockWrapFactors_zmod {b P : ℕ} [NeZero b] [Fact P.Prime] :
    (clockWrapFactors (tally b)).map (decodeClockFactor (NeZero.pos b) (ZMod P))
      = AdaptiveNativeClockWrap.clockWrap (K := ZMod P) (b := b) :=
  decode_clockWrapFactors (ZMod P)

#print axioms poly_clockWrapFactors
#print axioms poly_succList
#print axioms clockWrapFactors_eq
#print axioms clockWrapFactors_legal
#print axioms decode_clockWrapFactors
#print axioms decode_clockWrapFactors_zmod

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
