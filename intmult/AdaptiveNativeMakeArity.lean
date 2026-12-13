/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStageMint
import AdaptiveNativeShiftEntry

/-! # Arity at least 14 above a sufficiently large cutoff

For target `14`, `Nat.clog 2 14 = 4`, so the divergence lemma
`AdaptiveTape.interchangeArity_ge_of_width_ge` gives
`14 ≤ interchangeArity parameter n` whenever
`2 ^ ((2 ^ parameter * 4) ^ 2) ≤ n`.  Hence the same bound holds for
every `i : WidePacket cutoff` once `cutoff` is at least that threshold.
The `Clock` specialization follows because a clock's gate already
places its cutoff above `shiftGateCutoff parameter`, which dominates
the (larger) width threshold for target `65`. -/

namespace AdaptiveTape.NativeLiveFrame.Radices

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod
open AdaptiveTape.InterchangeFrameExec

/-- Explicit width threshold for arity at least `14` (target bound in
`interchangeArity_ge_of_width_ge`, using `Nat.clog 2 14 = 4`). -/
def arity14Threshold (parameter : ℕ) : ℕ :=
  2 ^ ((2 ^ parameter * 4) ^ 2)

/-- Above the explicit threshold `arity14Threshold parameter`, the
`interchangeArity` of every wide packet is at least `14`. -/
theorem arity_ge_fourteen_of_cutoff_ge {cutoff parameter : ℕ}
    (hcut : arity14Threshold parameter ≤ cutoff) (i : WidePacket cutoff) :
    14 ≤ AdaptiveTape.interchangeArity parameter i.val.n := by
  have hclog : Nat.clog 2 14 = 4 := by decide
  apply AdaptiveTape.interchangeArity_ge_of_width_ge
    (b := parameter) (w := i.val.n) (target := 14)
  rw [hclog]
  exact hcut.trans (le_of_lt i.2)

/-- Existential form: for every `parameter ≥ 40000` there is a cutoff
above which every wide packet has arity at least `14`. -/
theorem exists_cutoff_arity_ge_fourteen {parameter : ℕ}
    (_hpar : 40000 ≤ parameter) :
    ∃ cutoff : ℕ, ∀ i : WidePacket cutoff,
      14 ≤ AdaptiveTape.interchangeArity parameter i.val.n :=
  ⟨arity14Threshold parameter,
   fun i => arity_ge_fourteen_of_cutoff_ge le_rfl i⟩

/-- Above `shiftGateCutoff parameter` (the gate used by
`NativeLiveFrame.Clock`), every width has arity at least `65`, hence
at least `14`. -/
theorem arity_ge_fourteen_of_shiftGate {parameter : ℕ}
    {n : ℕ} (hn : AdaptiveTape.NativeShiftGuard.shiftGateCutoff parameter < n) :
    14 ≤ AdaptiveTape.interchangeArity parameter n := by
  have hclog65 : Nat.clog 2 65 = 7 := by decide
  have h65 : 65 ≤ AdaptiveTape.interchangeArity parameter n := by
    apply AdaptiveTape.interchangeArity_ge_of_width_ge
      (b := parameter) (w := n) (target := 65)
    rw [hclog65]
    exact (AdaptiveTape.NativeShiftGuard.arity_threshold_le_shiftGateCutoff
      parameter).trans (le_of_lt hn)
  omega

/-- Specialization to `NativeLiveFrame.Clock`: every wide packet of a
clock (whose gate is `shiftGateCutoff parameter ≤ cutoff` and whose
parameter is `≥ 40000`) has arity at least `14`. -/
theorem clock_arity_ge_fourteen {cutoff parameter : ℕ}
    (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter)
    (i : WidePacket cutoff) :
    14 ≤ AdaptiveTape.interchangeArity parameter i.val.n :=
  arity_ge_fourteen_of_shiftGate (c.gate.trans_lt i.2)

/-- Uniform `Clock` form: all wide packets of any clock have arity
at least `14`. -/
theorem clock_arity_ge_fourteen_all {cutoff parameter : ℕ}
    (c : AdaptiveTape.NativeLiveFrame.Clock cutoff parameter) :
    ∀ i : WidePacket cutoff,
      14 ≤ AdaptiveTape.interchangeArity parameter i.val.n :=
  fun i => clock_arity_ge_fourteen c i

/-- The hypotheses of `stageMint_modulus_half` are discharged for every
wide packet above `arity14Threshold parameter` when
`40000 ≤ parameter`: the arity bound is `arity_ge_fourteen_of_cutoff_ge`
and `14 ≤ parameter` follows from `40000 ≤ parameter`. -/
theorem stageMint_modulus_half_of_cutoff_ge {cutoff parameter : ℕ}
    (hpar : 40000 ≤ parameter) (hcut : arity14Threshold parameter ≤ cutoff) :
    ∀ i : WidePacket cutoff,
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
          ≤ Nat.clog 2 (AdaptiveTape.interchangeArity parameter i.val.n + 2) + 2 :=
  fun i => stageMint_modulus_half i (by omega)
    (arity_ge_fourteen_of_cutoff_ge hcut i)

#print axioms arity_ge_fourteen_of_cutoff_ge
#print axioms exists_cutoff_arity_ge_fourteen
#print axioms arity_ge_fourteen_of_shiftGate
#print axioms clock_arity_ge_fourteen
#print axioms clock_arity_ge_fourteen_all
#print axioms stageMint_modulus_half_of_cutoff_ge

end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
