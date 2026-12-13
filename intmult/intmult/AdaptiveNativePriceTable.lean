/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeShiftTable
import AdaptiveNativeCapacity

/-!
# Native price of the ordered shift table (completion-proof chapters 03–04)

Lift of `AdaptiveTape.NativeGood.table_task` from the arity subtype
`{m // 2 ≤ m}` to wide packets, at a `Ready` (cutoff, parameter) pair.

For a wide packet `i` the arity is `m = interchangeArity parameter i.1.n`
(chapter 03 §1: `d = clog₂ m`, `v = 6d`, `R = 2^(d·v)` rows, each row the
ordered list of `m` shift signs).  The only input is `send (tally m)` —
the arity tally; no packet descriptor is minted as advice (chapter 04 §2
charges descriptors separately, and this setup task never reads one).

The source task is priced by `C * (rows m + 1)^e₀` in time and space with
`rows m = largeR m`.  Uniformly over wide packets with `parameter ≥ e₀`,
this is absorbed by `Entry.allowance parameter i`, whose multiplier factor
is `(largeR m)^parameter` (chapter 04 §3: choose the machine parameter
after the setup polynomial degree).  No downstream or WalshVisit imports.
No input descriptor mint.
-/

namespace AdaptiveTape.NativePrice

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot
open AdaptiveTape.InterchangeFrameExec

noncomputable section

/-- The row count of chapter 03 §1 is the large-formula radix:
`rows m = 2^(d·(6d)) = largeR m` for `d = Nat.clog 2 m`. -/
theorem rows_eq_largeR (m : ℕ) :
    AdaptiveTape.NativeGood.rows m = AdaptiveTape.NativeLarge.largeR m := rfl

/-- `2 ≤ interchangeArity parameter n` for every width, since the arity
is `1 + 2^exp`. -/
theorem two_le_interchangeArity (parameter n : ℕ) :
    2 ≤ AdaptiveTape.interchangeArity parameter n := by
  unfold AdaptiveTape.interchangeArity
  have h : 1 ≤ 2 ^ AdaptiveTape.interchangeExponent parameter n :=
    Nat.one_le_pow _ _ (by decide)
  omega

/-- The allowance dominates `(largeR m)^parameter`: its multiplier factor
is exactly that power, and its scale factor is at least `1`. -/
theorem largeR_pow_le_allowance {cutoff parameter : ℕ} (i : WidePacket cutoff) :
    (AdaptiveTape.NativeLarge.largeR
        (AdaptiveTape.interchangeArity parameter i.1.n)) ^ parameter
      ≤ AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i := by
  have hmult : AdaptiveTape.NativeLiveFrame.Entry.multiplier parameter i.1.n
      = (AdaptiveTape.NativeLarge.largeR
          (AdaptiveTape.interchangeArity parameter i.1.n)) ^ parameter := rfl
  have hscale : 1 ≤ AdaptiveTape.NativeLiveFrame.Entry.scale parameter i 100000 :=
    Nat.one_le_iff_ne_zero.2 (by simp [AdaptiveTape.NativeLiveFrame.Entry.scale])
  unfold AdaptiveTape.NativeLiveFrame.Entry.allowance
  rw [← hmult]
  calc AdaptiveTape.NativeLiveFrame.Entry.multiplier parameter i.1.n
      = 1 * AdaptiveTape.NativeLiveFrame.Entry.multiplier parameter i.1.n := by ring
    _ ≤ AdaptiveTape.NativeLiveFrame.Entry.scale parameter i 100000
          * AdaptiveTape.NativeLiveFrame.Entry.multiplier parameter i.1.n :=
        Nat.mul_le_mul_right _ hscale

/-- **Uniform wide-packet table task at `Ready`.**  There is a fixed
cutoff exponent `e` (the degree of the source setup polynomial) such that
for every `parameter ≥ e` and every `Ready cutoff parameter`, the ordered
shift table at arity `interchangeArity parameter i.1.n` is produced from
the input `send (tally (interchangeArity parameter i.1.n))` alone, with
both time and space bounded by `Entry.allowance parameter i` (up to the
uniform constant absorbed by `BoundedTask.bound`). -/
theorem table_task_widePacket_ready :
    ∃ e : ℕ, ∀ (parameter cutoff : ℕ), e ≤ parameter →
      AdaptiveTape.NativeLiveFrame.Ready cutoff parameter →
      BoundedTask
        (fun i : WidePacket cutoff =>
          AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i)
        (fun i : WidePacket cutoff =>
          AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i)
        (fun i : WidePacket cutoff =>
          send (tally (AdaptiveTape.interchangeArity parameter i.1.n)))
        (fun i : WidePacket cutoff =>
          send (AdaptiveTape.NativeGood.table
            (AdaptiveTape.interchangeArity parameter i.1.n))) := by
  obtain ⟨C, e₀, hsrc⟩ := AdaptiveTape.NativeGood.table_task
  refine ⟨e₀, fun parameter cutoff hpar _hready => ?_⟩
  -- Reindex the arity-only task along `i ↦ ⟨interchangeArity parameter i.1.n, _⟩`.
  have htask := hsrc.on
    (fun i : WidePacket cutoff =>
      (⟨AdaptiveTape.interchangeArity parameter i.1.n,
        two_le_interchangeArity parameter i.1.n⟩ :
        AdaptiveTape.NativeGood.Query))
  -- Absorb `C * (largeR m + 1)^e₀` into a constant multiple of the allowance.
  set K := C * 2 ^ e₀ + 1 with hK
  have hbound : ∀ i : WidePacket cutoff,
      C * (AdaptiveTape.NativeGood.rows
            (AdaptiveTape.interchangeArity parameter i.1.n) + 1) ^ e₀ + 1
        ≤ K * (AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i + 1) := by
    intro i
    set m := AdaptiveTape.interchangeArity parameter i.1.n with hm
    set R := AdaptiveTape.NativeGood.rows m with hRdef
    have hR1 : 1 ≤ R := Nat.one_le_pow _ _ (by decide)
    have hRpar : R ^ e₀ ≤ R ^ parameter :=
      Nat.pow_le_pow_right hR1 hpar
    have hRallow : R ^ parameter
        ≤ AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i := by
      rw [hRdef, rows_eq_largeR]
      exact largeR_pow_le_allowance i
    have hpow : (R + 1) ^ e₀
        ≤ 2 ^ e₀ * AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i := by
      calc (R + 1) ^ e₀ ≤ (2 * R) ^ e₀ :=
            Nat.pow_le_pow_left (by omega) e₀
        _ = 2 ^ e₀ * R ^ e₀ := by rw [mul_pow]
        _ ≤ 2 ^ e₀ * AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i :=
            Nat.mul_le_mul_left _ (hRpar.trans hRallow)
    have hC : C * (R + 1) ^ e₀
        ≤ C * (2 ^ e₀ * AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i) :=
      Nat.mul_le_mul_left C hpow
    have heq : K * (AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i + 1)
        = C * (2 ^ e₀ * AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i)
          + (C * 2 ^ e₀
            + AdaptiveTape.NativeLiveFrame.Entry.allowance parameter i + 1) := by
      rw [hK]; ring
    rw [heq]
    omega
  have hpriced := htask.bound K K hbound hbound
  exact hpriced.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms rows_eq_largeR
#print axioms two_le_interchangeArity
#print axioms largeR_pow_le_allowance
#print axioms table_task_widePacket_ready

end
end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
