/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFlatIndex
import AdaptiveNativePairFactors

/-! # Action output is the clock wrap

If an `Action`'s factor list is the clock-wrap generator
`clockWrapFactors (tally a.i.b)`, then:

* `a.fs.length = a.i.b`;
* `decodedFactors a.factors = AdaptiveNativeClockWrap.clockWrap` over
  `ZMod M` (for `M = value a.p` prime), because on legal factors
  `decodeFactor` agrees with `decodeClockFactor`;
* hence at every word coordinate `t < a.i.k`, every output digit `h`
  receives the source digit `clockPred h`: `a.out` at `t` is exactly the
  cyclic clock wrap of `a.src` at `t`.
-/
namespace AdaptiveTape.NativePairLoop

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal

noncomputable section

variable {M : ℕ} [Fact M.Prime]

/-- On a legal factor, the attached decoding `decodeFactor` (digits are the
tally lengths themselves) agrees with `decodeClockFactor` (digits are the
tally lengths mod `b`): legality says the lengths are already `< b`. -/
theorem decodeFactor_eq_decodeClockFactor {i : Shape}
    (hf : {f : Factor // legal i f}) :
    decodeFactor (M := M) hf = decodeClockFactor i.hb (ZMod M) hf.1 := by
  unfold decodeFactor decodeClockFactor
  have h1 : hf.1.2.1.length < i.b := hf.2.2.1
  have h2 : hf.1.2.2.length < i.b := hf.2.2.2
  simp only [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

/-- If `a.fs = clockWrapFactors (tally a.i.b)`, then `a.fs.length = a.i.b`. -/
theorem Action.fs_length_clockWrap (a : Action)
    (hfs : a.fs = clockWrapFactors (tally a.i.b)) :
    a.fs.length = a.i.b := by
  rw [hfs]
  exact clockWrapFactors_length a.i.hb

/-- The decoded annotated factors of a clock-wrap action are exactly the
`clockWrap` pair list over `ZMod M`. -/
theorem Action.decodedFactors_clockWrap (a : Action) [NeZero a.i.b]
    (hfs : a.fs = clockWrapFactors (tally a.i.b)) :
    decodedFactors (M := M) a.factors
      = AdaptiveNativeClockWrap.clockWrap (K := ZMod M) (b := a.i.b) := by
  have h1 : decodedFactors (M := M) a.factors
      = a.factors.map (fun hf => decodeClockFactor a.i.hb (ZMod M) hf.1) := by
    unfold decodedFactors
    exact List.map_congr_left (fun hf _ => decodeFactor_eq_decodeClockFactor hf)
  have h2 : a.factors.map (fun hf => decodeClockFactor a.i.hb (ZMod M) hf.1)
      = (a.factors.map Subtype.val).map (decodeClockFactor a.i.hb (ZMod M)) := by
    rw [List.map_map]
    rfl
  rw [h1, h2, a.factors_map_val, hfs]
  exact decode_clockWrapFactors_zmod

/-- **Clock-wrap readback of `Action.out`.** If `a.fs` is the clock-wrap
factor list and `value a.p = M` is prime, then at every word coordinate
`t < a.i.k`, the destination bank of `a.out` at output digit `h` is the
source bank of `a.src` at the predecessor digit `clockPred h`. -/
theorem Action.dstBank_out_clockWrap (a : Action) [NeZero a.i.b]
    (hval : value a.p = M)
    (hfs : a.fs = clockWrapFactors (tally a.i.b))
    {t : ℕ} (ht : t < a.i.k) (p : Fin a.i.P) (h : Fin a.i.b) (r : Fin a.i.S) :
    @dstBank M a.i.P a.i.b a.i.S a.out t p h r =
      @srcBank M a.i.P a.i.b a.i.S a.src t p
        (AdaptiveNativeClockWrap.clockPred h) r := by
  rw [a.dstBank_out_eq_runPairs hval ht, a.decodedFactors_clockWrap hfs]
  exact AdaptiveNativeClockWrap.runPairs_clockWrap_zero _ _ _ _

#print axioms decodeFactor_eq_decodeClockFactor
#print axioms Action.fs_length_clockWrap
#print axioms Action.decodedFactors_clockWrap
#print axioms Action.dstBank_out_clockWrap

end

end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
