/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativePhysicalInput

/-! # Actual `Stock.Acts` for the stage parameters `(Plan.run l).params`

`RunData.params` is the `Stock` of `(p, half)` read off the actual
`Repair.Data` banks `buildBanks`, whose `p`/`half` fields are definitionally
`stagePrimeWord parameter i.val.n` / `stageHalfMint parameter i.val.n`
(`AdaptiveNativeMakeBanks.buildBanks`, via `AdaptiveNativeMakeRun.Values.banks`
and `AdaptiveNativeProjected.projectedRun`, used by
`AdaptiveNativeFourierPlan.Plan.run`).  The same word pair therefore already
sits, in tally form, inside the parked stage header carried by
`c.radices.metaStock`: `hdrVal c.radices i = mkStageHeader parameter _
i = stageWire i _ _ (mkStageParams parameter i.val.n _)`, whose
second parameter entry is `tally (stagePrime parameter i.val.n)`
(`AdaptiveInterchangePivotHeader.mkStageParams`), and
`stagePrimeWord parameter n = born (stagePrime parameter n)`.

Hence a single uniform `Easy` function of the meta wire
(`q ↦ (born q.1.2.2.1.length, halfMint (born q.1.2.2.1.length))`, where
`halfMint` is `NativePairLoop.Path.halfMint`, built from `easy_add` for
`w ↦ add (w, [true])` and `easy_cut` for the right shift) sends every
`metaStock.get i` to `(Plan.run l).params.get i`.  `Stock.route` then gives
the actual `Stock.Acts`, with no assumed command.  The modulus/half
content of the resulting pair is `stageMint_modulus_half_all`
(`AdaptiveNativeStageMint`), discharged for a `Clock` by
`clock_arity_ge_fourteen` (`AdaptiveNativeMakeArity`); see
`params_stageMint_spec` below. -/

namespace AdaptiveTape.NativeFourier.Batch

open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLiveFrame.Radices.Stock
open NativeLabelWire InterchangeFrameExec InterchangePivotHeader
open AdaptiveNativeStagePrime AdaptiveTape.NativeMergeDims

noncomputable section
set_option maxHeartbeats 400000
set_option synthInstance.maxSize 512

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)
variable {cutoff parameter : ℕ} {c : Clock cutoff parameter}
variable (l : (i : WidePacket cutoff) → Plan c i)

/-- The right shift underlying `halfMint` is `Easy`: it is the second
component of `cutLists (([()], w))` (`Path.halfShift_eq_cutLists`). -/
theorem halfShift_easy :
    Easy (fun w : Word => AdaptiveTape.NativePairLoop.Path.halfShift w) := by
  have heq : (fun w : Word => AdaptiveTape.NativePairLoop.Path.halfShift w) =
      fun w : Word => (cutLists (([()] : Tally), w)).2 :=
    funext AdaptiveTape.NativePairLoop.Path.halfShift_eq_cutLists
  rw [heq]
  exact ((by fun_prop : Easy (fun w : Word => (([()] : Tally), w))).compose
    (easy_cut (X := Bool) Easy.identity)).sndCompose

/-- The half-inverse mint is `Easy`: `add (w, [true])` (`easy_add`) followed
by the right shift. -/
theorem halfMint_easy :
    Easy (fun w : Word => AdaptiveTape.NativePairLoop.Path.halfMint w) := by
  have hadd : Easy (fun w : Word => Bits.add (w, [true])) :=
    easy_add (by fun_prop : Easy (fun w : Word => (w, [true])))
  exact hadd.compose halfShift_easy

/-- The uniform extraction of the stage `(p, half)` pair from a meta wire
is `Easy`: project the second stage-parameter tally `q.1.2.2.1`, convert
tally length to the binary word by `Carry.easy_chart` (`born`), and mint
the half. -/
theorem params_easy : Easy (fun q : Meta =>
    (OAI.Computability.IntegerMultiplication.Carry.born q.1.2.2.1.length,
     AdaptiveTape.NativePairLoop.Path.halfMint
       (OAI.Computability.IntegerMultiplication.Carry.born
         q.1.2.2.1.length))) := by
  have hborn : Easy (fun q : Meta =>
      OAI.Computability.IntegerMultiplication.Carry.born q.1.2.2.1.length) :=
    (show Easy (fun q : Meta => q.1.2.2.1) by fun_prop).compose
      OAI.Computability.IntegerMultiplication.Carry.easy_chart
  exact hborn.pair (hborn.compose halfMint_easy)

/-- The actual parameter stock of `Plan.run l`: at every packet its value
is definitionally the stage prime/half word pair (from `buildBanks`). -/
theorem params_get (i : WidePacket cutoff) :
    (Plan.run l).params.get i =
      (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n,
       AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n) :=
  rfl

/-- The meta wire at `i` carries `tally (stagePrime parameter i.val.n)` as
its second stage parameter, definitionally. -/
theorem meta_tally_prime (i : WidePacket cutoff) :
    (hdrVal c.radices i).2.2.1 =
      tally (OAI.Computability.NearSquareRoot.AdaptiveTape.stagePrime
        parameter i.val.n) :=
  rfl

/-- The modulus/half specification of the actual `(Plan.run l).params`
pair, from `stageMint_modulus_half_all` discharged by the clock's arity
bound `clock_arity_ge_fourteen` and `40000 ≤ parameter`. -/
theorem params_stageMint_spec (i : WidePacket cutoff) :
    (value ((Plan.run l).params.get i).1).Prime ∧
      (2 : ZMod (value ((Plan.run l).params.get i).1))
        * AdaptiveTape.NativeFieldZmod.wordValZ
            (value ((Plan.run l).params.get i).1)
            ((Plan.run l).params.get i).2 = 1 ∧
      2 ≤ stageMintWidth parameter i.val.n ∧
      ((Plan.run l).params.get i).1.length
        ≤ stageMintWidth parameter i.val.n ∧
      ((Plan.run l).params.get i).2.length
        ≤ stageMintWidth parameter i.val.n ∧
      stageMintWidth parameter i.val.n
        ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter i.val.n + 2)
          + 2 := by
  rw [params_get l i]
  exact stageMint_modulus_half_all (le_trans (by norm_num : 14 ≤ 40000) c.large)
    (clock_arity_ge_fourteen c) i

/-- **Actual stage-parameter production:** from `c.radices.metaStock` one
`Easy` extraction (project the parked tally prime, binary-convert with
`born`, mint the half) reaches exactly `(Plan.run l).params` at every
packet, hence `Stock.Acts` by `Stock.route`. -/
theorem params_acts : c.radices.metaStock.Acts (Plan.run l).params := by
  refine Stock.route c.radices.metaStock (Plan.run l).params _ params_easy ?_
  intro i
  show (OAI.Computability.IntegerMultiplication.Carry.born
        (c.radices.metaStock.get i).1.2.2.1.length,
      AdaptiveTape.NativePairLoop.Path.halfMint
        (OAI.Computability.IntegerMultiplication.Carry.born
          (c.radices.metaStock.get i).1.2.2.1.length)) =
    (Plan.run l).params.get i
  rw [params_get l i]
  show (OAI.Computability.IntegerMultiplication.Carry.born
        (hdrVal c.radices i).2.2.1.length,
      AdaptiveTape.NativePairLoop.Path.halfMint
        (OAI.Computability.IntegerMultiplication.Carry.born
          (hdrVal c.radices i).2.2.1.length)) = _
  rw [meta_tally_prime i, tally_length]
  rfl

#print axioms halfShift_easy
#print axioms halfMint_easy
#print axioms params_easy
#print axioms params_stageMint_spec
#print axioms params_acts

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
