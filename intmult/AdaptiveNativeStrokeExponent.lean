/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCapacity
import AdaptiveNativePadClock
import AdaptiveNativeAstraChartLayout
import AdaptiveNativeAstraChartWing
import AdaptiveNativeAstraMintCall
import AdaptiveNativeAstraMintSpeed
import AdaptiveNativeAstraPivotPhysical
import AdaptiveNativeGoodSlice
import AdaptiveNativeLiveFragment
import OAI.Computability.NearSquareRoot.PhysicalWalshMint
import OAI.Computability.IntegerMultiplication.Carry.Figure
import OAI.Computability.IntegerMultiplication.Staff.Nat

/-! # Stroke exponent `f (Jb H i)`: the true bound is by `log₂ T`, and
`2^e` is `Fast` from `Cost (2^e)` alone (chapters 03–04)

Notation (all varying): `parameter, cutoff, n`,
`m = interchangeArity parameter n`, `a = stageReserve parameter n`,
`slots = a + m + a`, `f = (n - frag) / slots`,
`R := rows m = 2^(6·(clog₂ m)²)`, `T = tail · w`,
`tail = 2^(n-frag) · room G · 2^n · room B`.

**Definitional check first.**  `f` is a quotient of the packet width
`n` by `slots`; definitionally `f · slots ≤ n` and `f ≤ n`, while
`R = rows m` depends only on `m = interchangeArity parameter n`.
No definitional bound of `f` by a polynomial in `R` exists: `n` is
an independent index component (packets of arbitrary width occur in
`WidePacket cutoff` for every `cutoff`, and `Ready` holds
eventually in `cutoff` at large `parameter` by `ready_eventually`,
so the index is genuinely unbounded in `n` at every fixed
`parameter`).  Hence pure `Dom (rows m) f` — and likewise pure
`Dom (rows m) (f·(card+2m))` — is **not** the right statement.
The true bound, proved below from `tailCount`'s definition, is

* `2^n ≤ T` (when `w ≥ 1`), so `n ≤ clog₂ T`, `f ≤ clog₂ T`, and
  `f·(a + 2m) ≤ clog₂ T · (a + 2m)`;
* `a = card (Axis p k)` at the pinned plan (`reserve_eq`) and `m`
  are `Dom` in `rows m` (slim15/domain: `card_dom`, `m_dom`);
  consequently `f` and `f·(card+2m)` are `Dom` in the pair scale
  `rows m + clog₂ T`.

**Drift improvement.**  slim15/drift assumed `Dom R e` (and `Dom R n`)
to make its regime gauge.  Here, from `Cost R N (2^e)` alone we
*derive* `Dom (overhead R N) e`: indeed
`2^e ≤ C·bill R N d` gives `e = clog₂(2^e) ≤ clog₂(C·bill)`, and
`clog₂` of a product is subadditive with
`clog₂(N+1) ≤ overhead` and `clog₂((R+1)^d) = d·clog₂(R+1) ≤
d·(overhead+1)`, so `e ≤ (C+d+1)·(overhead+1)²`.  The regime then
has header `send (tally e)` (gauge by `domTally`), `e` is
`Realizes` by header projection, `2^e` is a `Figure` by repeated
multiplication by the constant figure `2` (`Figure.repeated`/
`fires`: each step multiplies the already-minted word, geometric
work, the exponent tally is the header read once — no rereading of
any bulk input per step), and `Mint.tally` + `Fast.mint` give
`Fast R N (tally e) (tally (2^e))` under **only** `Cost R N (2^e)`.
The general `n^e` form drops `Dom R e` similarly (using `2 ≤ n`
pointwise to get `2^e ≤ n^e`), keeping only the exact gauge
hypothesis `Dom (overhead R N) n` (implied by slim15's `Dom R n`).

All parameters vary; nothing is hardcoded.  No downstream imports. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeExponent
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot Space PhysicalWalsh
open AdaptiveTape.NativeAstraChart.Layout
open AdaptiveTape.NativeAstraChart.Slab.Wing
open AdaptiveTape.NativeLiveFrame
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512

variable {cutoff parameter : ℕ} (H : Ready cutoff parameter)

/-- The actual physical job `Jb H i = H.clock.radices.job i`. -/
abbrev Jb (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :=
  H.clock.radices.job i

/-- `R = rows m` at the job. -/
abbrev RR (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :=
  AdaptiveTape.NativeGood.rows (m (Jb H i))

/-- `T = tail · w` at the job (`Slab.Wing.T`). -/
abbrev TT (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :=
  AdaptiveTape.NativeAstraChart.Slab.Wing.T (Jb H i)

theorem job_m (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    m (Jb H i) = AdaptiveTape.interchangeArity parameter (src (Jb H i)).n := rfl

theorem job_f (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    f (Jb H i) = ((src (Jb H i)).n - frag (Jb H i)) / slots (Jb H i) := rfl

theorem job_T (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    TT H i = tail (Jb H i) * (src (Jb H i)).w := rfl

theorem tail_eq (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    tail (Jb H i) =
      2 ^ ((src (Jb H i)).n - frag (Jb H i)) * room (src (Jb H i)).G *
        2 ^ (src (Jb H i)).n * room (src (Jb H i)).B := rfl

/-- `f · slots ≤ n - frag ≤ n`. -/
theorem f_mul_slots_le (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    f (Jb H i) * slots (Jb H i) ≤ (src (Jb H i)).n := by
  have h := Nat.div_mul_le_self ((src (Jb H i)).n - frag (Jb H i)) (slots (Jb H i))
  rw [job_f]
  exact h.trans (Nat.sub_le _ _)

/-- `slots ≥ 1` since `m ≥ 1 ⊆ slots`. -/
theorem slots_pos (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    0 < slots (Jb H i) := by
  have h := m_pos (Jb H i)
  unfold slots
  omega

/-- `f ≤ n`. -/
theorem f_le_n (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    f (Jb H i) ≤ (src (Jb H i)).n :=
  (Nat.le_mul_of_pos_right _ (slots_pos H i)).trans (f_mul_slots_le H i)

/-- Every tape with all entries `≥ 2` has `room ≥ 1`. -/
theorem room_ge_one {s : Tape} (hs : ∀ d ∈ s, 2 ≤ d) : 1 ≤ room s := by
  induction s with
  | nil => simp [room]
  | cons d t ih =>
    rw [room_cons]
    have hd : 2 ≤ d := hs d (by simp)
    have ht : 1 ≤ room t := ih (fun x hx => hs x (by simp [hx]))
    calc (1 : ℕ) ≤ room t := ht
      _ ≤ d * room t := Nat.le_mul_of_pos_left _ (by omega)

/-- `2^n ≤ tail`: the factor `2^n` is present in `tailCount`. -/
theorem two_pow_n_le_tail (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    2 ^ (src (Jb H i)).n ≤ tail (Jb H i) := by
  rw [tail_eq]
  have hG : 1 ≤ room (src (Jb H i)).G :=
    room_ge_one (fun d hd =>
      ((src (Jb H i)).admissible d (by simp [hd])).1)
  have hB : 1 ≤ room (src (Jb H i)).B :=
    room_ge_one (fun d hd =>
      ((src (Jb H i)).admissible d (by simp [hd])).1)
  have h1 : (1 : ℕ) ≤ 2 ^ ((src (Jb H i)).n - frag (Jb H i)) :=
    Nat.one_le_pow _ _ (by norm_num)
  calc 2 ^ (src (Jb H i)).n
      = 1 * 1 * 2 ^ (src (Jb H i)).n * 1 := by ring
    _ ≤ 2 ^ ((src (Jb H i)).n - frag (Jb H i)) * room (src (Jb H i)).G *
        2 ^ (src (Jb H i)).n * room (src (Jb H i)).B :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h1 hG) le_rfl) hB

/-- `2^n ≤ T` when `w ≥ 1`. -/
theorem two_pow_n_le_T (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
    (hw : 0 < (src (Jb H i)).w) :
    2 ^ (src (Jb H i)).n ≤ TT H i := by
  rw [job_T]
  exact (two_pow_n_le_tail H i).trans (Nat.le_mul_of_pos_right _ hw)

/-- `n ≤ clog₂ T`. -/
theorem n_le_clog_T (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
    (hw : 0 < (src (Jb H i)).w) :
    (src (Jb H i)).n ≤ Nat.clog 2 (TT H i) := by
  calc (src (Jb H i)).n = Nat.clog 2 (2 ^ (src (Jb H i)).n) := by
        rw [Nat.clog_pow]; norm_num
    _ ≤ Nat.clog 2 (TT H i) :=
        Nat.clog_mono_right 2 (two_pow_n_le_T H i hw)

/-- **True bound: `f ≤ clog₂ T`.** -/
theorem f_le_clog_T (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
    (hw : 0 < (src (Jb H i)).w) :
    f (Jb H i) ≤ Nat.clog 2 (TT H i) :=
  (f_le_n H i).trans (n_le_clog_T H i hw)

/-- **True bound: `f · (a + 2m) ≤ clog₂ T · (a + 2m)`.** -/
theorem f_times_le_clog (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
    (hw : 0 < (src (Jb H i)).w) :
    f (Jb H i) * (a (Jb H i) + 2 * m (Jb H i)) ≤
      Nat.clog 2 (TT H i) * (a (Jb H i) + 2 * m (Jb H i)) :=
  Nat.mul_le_mul_right _ (f_le_clog_T H i hw)

/-- `f · slots ≤ clog₂ T`. -/
theorem f_mul_slots_le_clog (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff)
    (hw : 0 < (src (Jb H i)).w) :
    f (Jb H i) * slots (Jb H i) ≤ Nat.clog 2 (TT H i) :=
  (f_mul_slots_le H i).trans (n_le_clog_T H i hw)

/-- `card (Axis p k) = a` at the pinned plan. -/
theorem card_axis_eq_a (i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff) :
    Fintype.card (AstraPivot.Axis (NativeFourier.Batch.modulus parameter i)
      (AstraPivot.Physical.k parameter i)) = a (Jb H i) := by
  rw [AstraPivot.Physical.reserve_eq H i]
  exact (Fintype.card_congr (AstraPivot.axisIndex _ _)).trans (Fintype.card_fin _)

/-- `m ≤ rows m` for `2 ≤ m`, hence `m` is `Dom` in `rows m`. -/
theorem m_le_rows {m : ℕ} (hm : 2 ≤ m) :
    m ≤ AdaptiveTape.NativeGood.rows m := by
  have hd : 1 ≤ Nat.clog 2 m := Nat.clog_pos (by norm_num) (by omega)
  calc m ≤ 2 ^ Nat.clog 2 m := Nat.le_pow_clog (by norm_num) m
    _ ≤ 2 ^ (Nat.clog 2 m * (6 * Nat.clog 2 m)) := by
        apply Nat.pow_le_pow_right (by norm_num)
        calc Nat.clog 2 m = Nat.clog 2 m * 1 := (mul_one _).symm
          _ ≤ Nat.clog 2 m * (6 * Nat.clog 2 m) :=
              Nat.mul_le_mul_left _ (by omega)

theorem m_dom_rows :
    Dom (fun i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff => RR H i)
      (fun i => m (Jb H i)) := by
  refine ⟨1, 1, fun i => ?_⟩
  calc m (Jb H i) ≤ RR H i := m_le_rows (NativeFourier.physicalArity H i)
    _ ≤ 1 * (RR H i + 1) ^ 1 := by simp

/-- **Replacement `Dom` bound:** `f` is `Dom` in `rows m + clog₂ T`. -/
theorem f_dom_pair (hw : ∀ i, 0 < (src (Jb H i)).w) :
    Dom (fun i : AdaptiveTape.InterchangeFrameExec.WidePacket cutoff =>
        RR H i + Nat.clog 2 (TT H i))
      (fun i => f (Jb H i)) := by
  refine ⟨1, 1, fun i => ?_⟩
  calc f (Jb H i) ≤ Nat.clog 2 (TT H i) := f_le_clog_T H i (hw i)
    _ ≤ RR H i + Nat.clog 2 (TT H i) := Nat.le_add_left _ _
    _ ≤ 1 * (RR H i + Nat.clog 2 (TT H i) + 1) ^ 1 := by simp

/-! ## Drift improvement: `Dom (overhead) e` derived from `Cost (2^e)` -/

variable {I : Type} {R N e : I → ℕ}

/-- `clog₂ x ≤ x` for all `x` (since `x ≤ 2^x`). -/
theorem clog_two_le_self (x : ℕ) : Nat.clog 2 x ≤ x :=
  Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le

/-- `clog₂ (a·b) ≤ clog₂ a + clog₂ b`. -/
theorem clog_mul_le (a b : ℕ) :
    Nat.clog 2 (a * b) ≤ Nat.clog 2 a + Nat.clog 2 b := by
  apply Nat.clog_le_of_le_pow
  calc a * b ≤ 2 ^ Nat.clog 2 a * 2 ^ Nat.clog 2 b :=
        Nat.mul_le_mul (Nat.le_pow_clog (by norm_num) a)
          (Nat.le_pow_clog (by norm_num) b)
    _ = 2 ^ (Nat.clog 2 a + Nat.clog 2 b) := (pow_add _ _ _).symm

/-- **Key derivation:** `Cost R N (2^e)` implies
`Dom (overhead R N) e`, with exponent `2`.  No `Dom e` is assumed:
`e = clog₂(2^e) ≤ clog₂(C·bill) ≤ C + overhead + d·(overhead+1)`. -/
theorem dom_overhead_exp_of_cost (hcost : Cost R N (fun i => 2 ^ e i)) :
    Dom (overhead R N) e := by
  obtain ⟨C, d, hC⟩ := hcost
  refine ⟨2, C + d + 1, fun i => ?_⟩
  have h2e : 2 ^ e i ≤ C * bill R N d i := hC i
  have he1 : e i ≤ Nat.clog 2 (C * bill R N d i) := by
    calc e i = Nat.clog 2 (2 ^ e i) := by rw [Nat.clog_pow]; norm_num
      _ ≤ Nat.clog 2 (C * bill R N d i) := Nat.clog_mono_right 2 h2e
  have hbill : bill R N d i = (N i + 1) * (R i + 1) ^ d := rfl
  have hclogbill : Nat.clog 2 (bill R N d i) ≤
      Nat.clog 2 (N i + 1) + d * Nat.clog 2 (R i + 1) := by
    rw [hbill]
    refine (clog_mul_le _ _).trans ?_
    have hpow : Nat.clog 2 ((R i + 1) ^ d) ≤ d * Nat.clog 2 (R i + 1) := by
      apply Nat.clog_le_of_le_pow
      calc (R i + 1) ^ d ≤ (2 ^ Nat.clog 2 (R i + 1)) ^ d :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) d
        _ = 2 ^ (d * Nat.clog 2 (R i + 1)) := by rw [← pow_mul]; ring_nf
    omega
  have hN : Nat.clog 2 (N i + 1) ≤ overhead R N i := by
    unfold overhead
    exact (Nat.clog_mono_right 2 (by omega : N i + 1 ≤ N i + 2)).trans
      (Nat.le_add_left _ _)
  have hR : Nat.clog 2 (R i + 1) ≤ overhead R N i + 1 := by
    have h1 : Nat.clog 2 (R i + 1) ≤ R i + 1 := clog_two_le_self _
    have h2 : R i ≤ overhead R N i := by unfold overhead; omega
    omega
  have hC' : Nat.clog 2 C ≤ C := clog_two_le_self _
  have hsum : e i ≤ C + overhead R N i + d * (overhead R N i + 1) := by
    calc e i ≤ Nat.clog 2 (C * bill R N d i) := he1
      _ ≤ Nat.clog 2 C + Nat.clog 2 (bill R N d i) := clog_mul_le _ _
      _ ≤ C + (Nat.clog 2 (N i + 1) + d * Nat.clog 2 (R i + 1)) :=
          Nat.add_le_add hC' hclogbill
      _ ≤ C + (overhead R N i + d * (overhead R N i + 1)) := by
          have hd' : d * Nat.clog 2 (R i + 1) ≤ d * (overhead R N i + 1) :=
            Nat.mul_le_mul_left d hR
          omega
      _ = C + overhead R N i + d * (overhead R N i + 1) := by ring
  have hX1 : overhead R N i + 1 ≤ (overhead R N i + 1) ^ 2 :=
    Nat.le_self_pow (by norm_num) _
  have hX2 : overhead R N i ≤ (overhead R N i + 1) ^ 2 :=
    (by omega : overhead R N i ≤ overhead R N i + 1).trans hX1
  calc e i ≤ C + overhead R N i + d * (overhead R N i + 1) := hsum
    _ ≤ C * (overhead R N i + 1) ^ 2 + (overhead R N i + 1) ^ 2 +
        d * (overhead R N i + 1) ^ 2 := by
        have hC1 : C ≤ C * (overhead R N i + 1) ^ 2 := by
          calc C = C * 1 := (mul_one _).symm
            _ ≤ C * (overhead R N i + 1) ^ 2 :=
                Nat.mul_le_mul_left C (Nat.one_le_pow _ _ (by omega))
        have hd' : d * (overhead R N i + 1) ≤ d * (overhead R N i + 1) ^ 2 :=
          Nat.mul_le_mul_left d hX1
        omega
    _ = (C + d + 1) * (overhead R N i + 1) ^ 2 := by ring

/-- Regime with scale `overhead R N` and header `send (tally e)`;
gauge from the derived `Dom (overhead) e`. -/
def expRegime (hcost : Cost R N (fun i => 2 ^ e i)) : Regime I where
  scale := overhead R N
  header := fun i => send (tally (e i))
  gauge := by
    have h := domTally (dom_overhead_exp_of_cost hcost)
    simpa only [show ∀ a : Tally, (send a).count = size a from fun a => rfl] using h

/-- `e` is `Realizes` in the exp regime (header projection). -/
theorem exp_realizes (hcost : Cost R N (fun i => 2 ^ e i)) :
    Realizes (expRegime (R := R) (N := N) hcost) e := by
  have hself : (expRegime (R := R) (N := N) hcost).Has (fun i => tally (e i)) :=
    Regime.self
  simpa only [Realizes, Staff.box, Function.comp_def] using hself

/-- `2^e` is a `Figure` in the exp regime by repeated multiplication
by the constant figure `2`: the exponent tally is read once (it is
the header); each multiplication step reads only the already-minted
word (heap-style doubling, geometric total work). -/
theorem exp_fig_two_pow (hcost : Cost R N (fun i => 2 ^ e i)) :
    Figure (expRegime (R := R) (N := N) hcost) (fun i => 2 ^ e i) :=
  (Figure.natural 2).repeated (exp_realizes hcost)

/-- **Drift-improved theorem:** under *only* `Cost R N (2^e)`,
`tally (2^e)` is `Fast R N` from `tally e`.  No `Dom e` hypothesis. -/
theorem two_pow_fast_of_cost (hcost : Cost R N (fun i => 2 ^ e i)) :
    Fast R N (fun i => tally (e i)) (fun i => tally (2 ^ e i)) :=
  Fast.mint (r := expRegime (R := R) (N := N) hcost) rfl (fun _ => rfl)
    (Mint.tally (exp_fig_two_pow hcost)) hcost.unary

/-- General base: under `2 ≤ n` pointwise, `Dom (overhead R N) n`
(the exact gauge hypothesis, implied by `Dom R n`), and
`Cost R N (n^e)` — **without** `Dom R e` — the tally power is
`Fast`.  `Dom (overhead) e` is derived from `Cost (2^e)`, which
follows from `Cost (n^e)` by `2^e ≤ n^e`. -/
theorem pow_fast_of_cost {n : I → ℕ}
    (hn2 : ∀ i, 2 ≤ n i) (hn : Dom (overhead R N) n)
    (hcost : Cost R N (fun i => (n i) ^ (e i))) :
    Fast R N (fun i => (tally (n i), tally (e i)))
      (fun i => tally ((n i) ^ (e i))) := by
  have hcost2 : Cost R N (fun i => 2 ^ e i) :=
    hcost.mono (fun i => Nat.pow_le_pow_left (hn2 i) _)
  have he : Dom (overhead R N) e := dom_overhead_exp_of_cost hcost2
  let r : Regime I :=
    { scale := overhead R N
      header := fun i => send (tally (n i), tally (e i))
      gauge := by
        have h := domPair (domTally hn) (domTally he)
        simpa only [show ∀ a : Tally × Tally, (send a).count = size a from
          fun a => rfl] using h }
  have hself : r.Has (fun i => (tally (n i), tally (e i))) := Regime.self
  have hnR : Realizes r n := by
    simpa only [Realizes, Staff.box, Function.comp_def] using hself.ez Easy.fst
  have heR : Realizes r e := by
    simpa only [Realizes, Staff.box, Function.comp_def] using hself.ez Easy.snd
  have hfig : Figure r (fun i => (n i) ^ (e i)) :=
    (Figure.of_spoken hnR).repeated heR
  exact Fast.mint (r := r) rfl (fun _ => rfl) (Mint.tally hfig) hcost.unary

#print axioms f_le_clog_T
#print axioms f_times_le_clog
#print axioms f_dom_pair
#print axioms two_pow_n_le_T
#print axioms card_axis_eq_a
#print axioms dom_overhead_exp_of_cost
#print axioms two_pow_fast_of_cost
#print axioms pow_fast_of_cost

end
end AdaptiveTape.NativeSite.AstraMint.StrokeExponent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
