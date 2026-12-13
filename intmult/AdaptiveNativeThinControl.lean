/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeThinPath
import AdaptiveNativeThinParams
import AdaptiveNativeStageHeader
import AdaptiveNativeAstraChartMint

/-! # Thin control tallies generated from the actual meta stock

No advice: the three tallies below are fixed projections of the meta wire
`q = (hdrVal D i, marks …)`, where `hdrVal D i = mkStageHeader parameter _
i = stageWire i _ _ (mkStageParams parameter i.val.n _)`
(`AdaptiveInterchangePivotHeader`, via `AdaptiveNativeStageHeader`'s
packed-header form).  Hence, definitionally at every packet `i` of the
actual Ready clock `H.clock`:

* `q.1.2.1 = tally (stageArity parameter i.val.n)`, and
  `(ThinRun.B H i).m = Layout.m (job i) = interchangeArity parameter
  (pad i.1).n = interchangeArity parameter i.val.n` (pad preserves `n`);
* `q.1.2.2.1 = tally (stagePrime parameter i.val.n)` (ThinParams'
  `meta_tally_prime`), and `Batch.modulus parameter i =
  value (stagePrimeWord parameter i.val.n) = framePrime parameter
  i.val.n = stagePrime parameter i.val.n`;
* `q.1.1.1 = tally i.val.n`, the packet width `n`.

Each projection is `Easy`, so `Stock.route` turns the pointwise equalities
into actual `Stock.Acts` from `H.clock.radices.metaStock`, with no assumed
command and no advice.

Compact parameters: the packet width `n` above is obtained directly.
`P` (resp. `C * S`) for the physical batch are `cols * pre` (resp.
`capacity m * (tail * w)`) on the job; `pre = room P` is the second header
component's room, but `cols`, `capacity m` (a factorial power) and the
tail width are not projections of the meta wire, so they are not claimed
here — see the file-final remark. -/

namespace AdaptiveTape.NativeFourier.Batch

open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLiveFrame.Radices.Stock
open InterchangeFrameExec InterchangePivotHeader

noncomputable section
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 512

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)
variable {cutoff parameter : ℕ}

/-- The `m` tally projected from a meta wire: first stage parameter. -/
def tallyM (q : Meta) : Tally := q.1.2.1

/-- The `p` tally projected from a meta wire: second stage parameter. -/
def tallyP (q : Meta) : Tally := q.1.2.2.1

/-- The packet-width `n` tally projected from a meta wire: header head. -/
def tallyN (q : Meta) : Tally := q.1.1.1.1

theorem tallyM_easy : Easy tallyM :=
  show Easy (fun q : Meta => q.1.2.1) by fun_prop

theorem tallyP_easy : Easy tallyP :=
  show Easy (fun q : Meta => q.1.2.2.1) by fun_prop

theorem tallyN_easy : Easy tallyN :=
  show Easy (fun q : Meta => q.1.1.1.1) by fun_prop

variable (H : Ready cutoff parameter) (i : WidePacket cutoff)

/-- At the actual packet, the projected first tally is `tally m` for
`m = (ThinRun.B H i).m`, definitionally. -/
theorem meta_tallyM : tallyM (H.clock.radices.metaStock.get i) =
    tally ((AdaptiveTape.NativeFourier.ThinRun.B H i).m) := rfl

/-- At the actual packet, the projected second tally is `tally p` for
`p = Batch.modulus parameter i`. -/
theorem meta_tallyP : tallyP (H.clock.radices.metaStock.get i) =
    tally (modulus parameter i) := by
  have hmod : OAI.Computability.NearSquareRoot.AdaptiveTape.stagePrime
        parameter i.val.n = modulus parameter i := by
    show OAI.Computability.NearSquareRoot.AdaptiveTape.stagePrime parameter i.val.n =
      value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)
    rw [AdaptiveNativeStagePrime.value_stagePrimeWord]
    rfl
  exact (meta_tally_prime (c := H.clock) i).trans (congrArg tally hmod)

/-- At the actual packet, the projected header head is `tally i.val.n`. -/
theorem meta_tallyN : tallyN (H.clock.radices.metaStock.get i) =
    tally i.val.n := rfl

/-- The scale dominates `2 + arity`, paying for either control tally. -/
theorem two_add_arity_le_scale (i : WidePacket cutoff) :
    2 + interchangeArity parameter i.val.n ≤ Entry.scale parameter i 100000 := by
  have h1 : (2 + interchangeArity parameter i.val.n) ≤
      (2 + interchangeArity parameter i.val.n) ^ 100000 := by
    calc (2 + interchangeArity parameter i.val.n)
        = (2 + interchangeArity parameter i.val.n) ^ 1 := (pow_one _).symm
      _ ≤ (2 + interchangeArity parameter i.val.n) ^ 100000 :=
          pow_le_pow_right₀ (by omega) (by norm_num)
  exact h1.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- The actual `tally m` stock on the Ready clock. -/
def mTallyStock (H : Ready cutoff parameter) : Stock cutoff parameter Tally where
  get i := tally ((AdaptiveTape.NativeFourier.ThinRun.B H i).m)
  paid := by
    refine ⟨3, fun i => ?_⟩
    have h := two_add_arity_le_scale (parameter := parameter) i
    have hm : (AdaptiveTape.NativeFourier.ThinRun.B H i).m =
        interchangeArity parameter i.val.n := rfl
    rw [size_tally, hm, tally_length]
    omega

/-- The actual `tally p` stock on the Ready clock, for
`p = Batch.modulus parameter i`. -/
def pTallyStock (H : Ready cutoff parameter) : Stock cutoff parameter Tally where
  get i := tally (modulus parameter i)
  paid := by
    refine ⟨3, fun i => ?_⟩
    have h := two_add_arity_le_scale (parameter := parameter) i
    have hp2 : modulus parameter i ≤ interchangeArity parameter i.val.n + 2 := by
      rw [show modulus parameter i =
          AdaptiveTape.NativeLedger.framePrime parameter i.val.n from
        AdaptiveNativeStagePrime.value_stagePrimeWord _ _]
      exact AdaptiveNativeStagePrime.framePrime_le_two_add_arity
        (clock_arity_ge_fourteen H.clock i)
    rw [size_tally, tally_length]
    omega

/-- **Actual generation of `tally m`:** from `H.clock.radices.metaStock`,
one `Easy` projection reaches `((ThinRun.B H i).m)`-tally at every packet,
with no advice. -/
theorem tallyM_acts : H.clock.radices.metaStock.Acts (mTallyStock (B := B) (n := n) (p := p) i H) :=
  Stock.route _ _ tallyM tallyM_easy (fun i => meta_tallyM H i)

/-- **Actual generation of `tally p`:** from `H.clock.radices.metaStock`,
one `Easy` projection reaches `(Batch.modulus parameter i)`-tally at every
packet, with no advice. -/
theorem tallyP_acts : H.clock.radices.metaStock.Acts (pTallyStock (B := B) (n := n) (p := p) i H) :=
  Stock.route _ _ tallyP tallyP_easy (fun i => meta_tallyP H i)

/-- Both control tallies together, on the actual Ready clock. -/
theorem tallyMP_acts :
    H.clock.radices.metaStock.Acts (mTallyStock (B := B) (n := n) (p := p) i H) ∧
      H.clock.radices.metaStock.Acts (pTallyStock (B := B) (n := n) (p := p) i H) :=
  ⟨tallyM_acts (B := B) H i, tallyP_acts (B := B) H i⟩

#print axioms tallyM_easy
#print axioms tallyP_easy
#print axioms tallyN_easy
#print axioms meta_tallyM
#print axioms meta_tallyP
#print axioms meta_tallyN
#print axioms tallyM_acts
#print axioms tallyP_acts
#print axioms tallyMP_acts

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
