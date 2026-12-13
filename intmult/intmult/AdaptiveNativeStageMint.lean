/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStagePrime
import AdaptiveNativeSceneInputs

/-! # Actual stage prime/half mint satisfying `Repair.Data` modulus+half fields

For `i : WidePacket cutoff`, the actual pair
`(stagePrimeWord parameter i.val.n, stageHalfMint parameter i.val.n)`
from `AdaptiveNativeStagePrime` is placed in a `Repair.Data` (with empty
buffers, which satisfy the buffer-only fields vacuously) at width
`w = Nat.clog 2 (interchangeArity parameter i.val.n + 2) + 2`.
The modulus+half hypotheses of `Repair.Data` are exactly
`prime : (value p).Prime`,
`inv : (2 : ZMod (value p)) * wordValZ (value p) half = 1`,
`hw : 2 ≤ w`, `hp : p.length ≤ w`, `hh : half.length ≤ w`;
these follow from `stagePrimeWord_spec` (under `14 ≤ interchangeArity`)
and `halfMint_inv` (oddness).  The width also meets, with equality, the
`hwidth` hypothesis of `repairable_log` used for `Repairable`. -/

namespace AdaptiveTape.NativeLiveFrame.Radices

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec
open AdaptiveTape.NativeFieldZmod

noncomputable section

/-- The width fitting both the stage prime word and its half mint, and
matching the `repairable_log` width bound. -/
def stageMintWidth (parameter n : ℕ) : ℕ :=
  Nat.clog 2 (interchangeArity parameter n + 2) + 2

/-- The actual stage pair satisfies the modulus+half hypotheses of
`Repair.Data` (prime, half-inverse, and length bounds at `stageMintWidth`),
and `stageMintWidth` meets the `Repairable` width bound. -/
theorem stageMint_modulus_half {cutoff parameter : ℕ} (i : WidePacket cutoff)
    (_hparameter : 14 ≤ parameter)
    (hA : 14 ≤ interchangeArity parameter i.val.n) :
    (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)).Prime ∧
      (2 : ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
        * wordValZ (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n))
            (AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n) = 1 ∧
      2 ≤ stageMintWidth parameter i.val.n ∧
      (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n).length
        ≤ stageMintWidth parameter i.val.n ∧
      (AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n).length
        ≤ stageMintWidth parameter i.val.n ∧
      stageMintWidth parameter i.val.n
        ≤ Nat.clog 2 (interchangeArity parameter i.val.n + 2) + 2 := by
  obtain ⟨hlenp, hlenh, hprime, _hgt, hodd, _hval⟩ :=
    AdaptiveNativeStagePrime.stagePrimeWord_spec parameter i.val.n hA
  have hinv :
      (2 : ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
        * wordValZ (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n))
            (AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n) = 1 := by
    simpa only [AdaptiveNativeStagePrime.stageHalfMint] using
      AdaptiveTape.NativePairLoop.Path.halfMint_inv
        (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n) hodd
  refine ⟨hprime, hinv, by unfold stageMintWidth; omega, ?_, ?_, le_rfl⟩
  · unfold stageMintWidth; omega
  · unfold stageMintWidth; exact hlenh

/-- Uniform form: for every wide packet at sufficiently large arity, the
actual stage pair satisfies the `Repair.Data` modulus+half hypotheses. -/
theorem stageMint_modulus_half_all {cutoff parameter : ℕ}
    (_hparameter : 14 ≤ parameter)
    (hA : ∀ i : WidePacket cutoff, 14 ≤ interchangeArity parameter i.val.n)
    (i : WidePacket cutoff) :
    (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)).Prime ∧
      (2 : ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
        * wordValZ (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n))
            (AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n) = 1 ∧
      2 ≤ stageMintWidth parameter i.val.n ∧
      (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n).length
        ≤ stageMintWidth parameter i.val.n ∧
      (AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n).length
        ≤ stageMintWidth parameter i.val.n ∧
      stageMintWidth parameter i.val.n
        ≤ Nat.clog 2 (interchangeArity parameter i.val.n + 2) + 2 :=
  stageMint_modulus_half i _hparameter (hA i)

/-- The actual stage pair, packaged as a `Repair.Data` with empty buffers
(the buffer fields hold vacuously).  Its `w` is `stageMintWidth`, so it
also supplies the width hypothesis of `repairable_log`. -/
def stageMintData {cutoff parameter : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ interchangeArity parameter i.val.n) : Repair.Data where
  p := AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n
  half := AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n
  px := []
  cube := []
  pz := []
  fz := []
  w := stageMintWidth parameter i.val.n
  prime := (stageMint_modulus_half i hparameter hA).1
  inv := (stageMint_modulus_half i hparameter hA).2.1
  hw := (stageMint_modulus_half i hparameter hA).2.2.1
  hp := (stageMint_modulus_half i hparameter hA).2.2.2.1
  hh := (stageMint_modulus_half i hparameter hA).2.2.2.2.1
  len := ⟨rfl, rfl, rfl⟩
  one := by simp
  short := by simp

/-- The packaged stage data meets the `repairable_log` width bound. -/
theorem stageMintData_width_le {cutoff parameter : ℕ} (i : WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ interchangeArity parameter i.val.n) :
    (stageMintData i hparameter hA).w
      ≤ Nat.clog 2 (interchangeArity parameter i.val.n + 2) + 2 :=
  (stageMint_modulus_half i hparameter hA).2.2.2.2.2

#print axioms stageMint_modulus_half
#print axioms stageMint_modulus_half_all
#print axioms stageMintData_width_le

end

end AdaptiveTape.NativeLiveFrame.Radices

namespace AdaptiveTape.SharedExecution.VisitSplice.Root

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeLabelWire AdaptiveTape.NativeMergeDims
  AdaptiveTape.NativeStrideGather AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.NativeFieldZmod

noncomputable section

/-- Root-namespace forwarding of the actual stage-mint modulus+half
specification (see `AdaptiveTape.NativeLiveFrame.Radices.stageMint_modulus_half`). -/
theorem stageMint_modulus_half {cutoff parameter : ℕ}
    (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
    (hparameter : 14 ≤ parameter)
    (hA : 14 ≤ AdaptiveTape.interchangeArity parameter i.val.n) :
    (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)).Prime ∧
      (2 : ZMod (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n)))
        * wordValZ (value (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n))
            (AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n) = 1 ∧
      2 ≤ AdaptiveTape.NativeLiveFrame.Radices.stageMintWidth parameter i.val.n ∧
      (AdaptiveNativeStagePrime.stagePrimeWord parameter i.val.n).length
        ≤ AdaptiveTape.NativeLiveFrame.Radices.stageMintWidth parameter i.val.n ∧
      (AdaptiveNativeStagePrime.stageHalfMint parameter i.val.n).length
        ≤ AdaptiveTape.NativeLiveFrame.Radices.stageMintWidth parameter i.val.n ∧
      AdaptiveTape.NativeLiveFrame.Radices.stageMintWidth parameter i.val.n
        ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter i.val.n + 2) + 2 :=
  AdaptiveTape.NativeLiveFrame.Radices.stageMint_modulus_half i hparameter hA

#print axioms stageMint_modulus_half

end

end AdaptiveTape.SharedExecution.VisitSplice.Root
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
