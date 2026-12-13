/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeExponent
import AdaptiveWidth

/-! # Base room for `(2^f)^d ≤ T` (slim44/base)

All parameters vary (`parameter`, `cutoff`, `d`, packet `i`); nothing is
hardcoded.  Notation, following chapters 03–04 and
`AdaptiveNativeStrokeExponent` (`StrokeExponent`):

* `Jb H i = H.clock.radices.job i` for `H : Ready cutoff parameter`,
  `i : WidePacket cutoff` (so `cutoff < i.1.n`);
* `src (Jb H i) = pad i.1`, hence `(src (Jb H i)).n = i.1.n` and
  `(src (Jb H i)).w = i.1.w + 1 > 0` definitionally;
* `m (Jb H i) = interchangeArity parameter i.1.n`,
  `slots = a + m + a`, `f = (n - frag) / slots`, `T = tail * w`.

**Proof.**  `StrokeExponent.f_mul_slots_le` gives `f * slots ≤ n`, and
`StrokeExponent.two_pow_n_le_T` gives `2^n ≤ T` (using `w = i.1.w+1 > 0`).
Hence, whenever `d ≤ slots`,
`(2^f)^d = 2^(f*d) ≤ 2^(f*slots) ≤ 2^n ≤ T`.
Since `slots = a + m + a ≥ m`, the pointwise sufficient (and, for this
route, exact) need on the arity is `d ≤ m (Jb H i)`; see
`pow_le_T_of_d_le_m` below.

**Exact eventual need on `m`.**  `m = interchangeArity parameter n` with
`n = i.1.n > cutoff`, and `AdaptiveTape.interchangeArity_ge_of_width_ge`
says `2^((2^parameter * clog₂ d)^2) ≤ n → d ≤ interchangeArity parameter n`.
So the explicit cutoff threshold `2^((2^parameter * clog₂ d)^2)` (chosen
before `cutoff`, after `parameter` and `d`) forces `d ≤ m` for every
packet in the band, with no largeness assumption on `parameter` itself.
The headline theorem is therefore true as stated:
`∀ d, ∀ᶠ parameter, ∀ᶠ cutoff, ∀ H : Ready cutoff parameter, ∀ i,
(2^f (Jb H i))^d ≤ T (Jb H i)`.

No gate/tally wire is produced here: this is the arithmetic room bound
that prices the base `2^f` before any `StrokeFanWireSlim40.gateCode`
gate expansion consumes it.  No downstream imports. -/
namespace AdaptiveTape.StrokeMinor.StrokeBaseRoomSlim44

open Filter
open AdaptiveTape.NativeAstraChart.Layout
open AdaptiveTape.NativeAstraChart.Slab.Wing
open AdaptiveTape.NativeLiveFrame
open AdaptiveTape.NativeSite.AstraMint.StrokeExponent

noncomputable section

/-- The job packet has the same width `n` as `i` (`pad` preserves `n`). -/
theorem job_n {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    (src (Jb H i)).n = i.1.n := rfl

/-- The job width is positive: `pad` sends `w` to `w + 1`. -/
theorem job_w_pos {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    0 < (src (Jb H i)).w :=
  Nat.succ_pos _

/-- The job arity is `interchangeArity parameter i.1.n`. -/
theorem job_m_eq {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    m (Jb H i) = AdaptiveTape.interchangeArity parameter i.1.n := rfl

/-- Lower bound on slots from `m`: `m ≤ a + m + a = slots`. -/
theorem m_le_slots {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    m (Jb H i) ≤ slots (Jb H i) := by
  unfold slots; omega

/-- **Pointwise room bound.**  The exact need on the slot count for the
`2^n ≤ T` route is `d ≤ slots`, already implied by `d ≤ m` since
`slots ≥ m`.  Then `(2^f)^d = 2^(f*d) ≤ 2^(f*slots) ≤ 2^n ≤ T`. -/
theorem pow_le_T_of_d_le_m {cutoff parameter : ℕ} (H : Ready cutoff parameter)
    (d : ℕ) (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
    (hd : d ≤ m (Jb H i)) :
    (2 ^ f (Jb H i)) ^ d ≤ T (Jb H i) := by
  have hslot : d ≤ slots (Jb H i) := hd.trans (m_le_slots H i)
  have hfd : f (Jb H i) * d ≤ (src (Jb H i)).n :=
    (Nat.mul_le_mul_left _ hslot).trans (f_mul_slots_le H i)
  calc (2 ^ f (Jb H i)) ^ d = 2 ^ (f (Jb H i) * d) := by rw [pow_mul]
    _ ≤ 2 ^ (src (Jb H i)).n :=
        Nat.pow_le_pow_right (by norm_num) hfd
    _ ≤ T (Jb H i) := two_pow_n_le_T H i (job_w_pos H i)

/-- **Headline:** for every `d`, eventually in `parameter`, eventually in
`cutoff`, every `H : Ready cutoff parameter` and every packet `i`,
`(2^f (Jb H i))^d ≤ T (Jb H i)`.  The cutoff threshold
`2^((2^parameter * clog₂ d)^2)` forces `d ≤ m` via
`interchangeArity_ge_of_width_ge`, since `i.1.n > cutoff`. -/
theorem eventually_pow_le_T (d : ℕ) :
    ∀ᶠ parameter in atTop, ∀ᶠ cutoff in atTop,
      ∀ H : Ready cutoff parameter,
        ∀ i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff,
          (2 ^ f (Jb H i)) ^ d ≤ T (Jb H i) := by
  apply Filter.Eventually.of_forall
  intro parameter
  filter_upwards [eventually_ge_atTop
    (2 ^ ((2 ^ parameter * Nat.clog 2 d) ^ 2))] with cutoff hcut H i
  apply pow_le_T_of_d_le_m H d i
  rw [job_m_eq H i]
  apply AdaptiveTape.interchangeArity_ge_of_width_ge
  exact hcut.trans i.2.le

#print axioms m_le_slots
#print axioms pow_le_T_of_d_le_m
#print axioms eventually_pow_le_T

end
end AdaptiveTape.StrokeMinor.StrokeBaseRoomSlim44
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
