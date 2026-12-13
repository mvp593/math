/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.FixedLayerEffectivePlans
import OAI.Computability.NearSquareRoot.FixedLayerEffectiveWalsh
import OAI.Computability.NearSquareRoot.FixedLayerClock
import OAI.Computability.NearSquareRoot.FixedCandidateClock
import SharpRate

/-! Compose directional row commands with the pinned CRT, product, and
carry passes on the same admitted input domain and tape arena. -/

namespace AdaptiveTape.RawPipeline

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open FixedCandidate FixedLayer FixedPoint DigitPacking ShortFourier.BatchWord
open Filter Asymptotics

open private depth_le logTerm from OAI.Computability.NearSquareRoot.FixedLayerClock

open Space SynchronizedLayers.ScheduleProgram SynchronizedPadding FixedLayerTickets in
/-- Install one checked chronological Walsh command at the raw multiplier's
row dispatcher. Both directions can use the same command certified on the
joint index of all admitted rows. -/
theorem effectiveWalshOfJointRows {P : Type} [Primcodable P] {I : P → Type}
    (n : ∀ p, I p → ℕ) (hv : ∀ p i, Directory (n p i)) (dir : ∀ p, I p → Bool)
    (hd : ∀ p i, 4 ≤ (box (n p i)).length) (arena clock : P → ℕ → ℕ)
    (t s : (Σ p, WalshRowInput n hv dir p) → ℕ)
    (y : ∀ p (e : WalshRowInput n hv dir p), Array (n p e.val.instanceIndex))
    (row : BoundedTask t s
      (fun z => .fork (send (phaseStageTicket (addressBits (n z.1 z.2.val.instanceIndex))
        (dir z.1 z.2.val.instanceIndex) z.2.val.position.val z.2.val.position.isLt)) (framed z.2.val.payload))
      (fun z => framed (y z.1 z.2)))
    (accuracy : ∀ p e, rowError (n p) (hv p) (dir p) (hd p) e.val (y p e))
    (timeFits : ∀ p e, t ⟨p, e⟩ ≤ clock p (n p e.val.instanceIndex))
    (spaceFits : ∀ p e, s ⟨p, e⟩ ≤ arena p (n p e.val.instanceIndex)) :
    EffectiveImplementsAt n hv dir hd arena clock .walsh := by
  refine ⟨y, EffectiveBoundedTask.Family.joint ?_, accuracy⟩
  apply (row.mono (fun z => timeFits z.1 z.2) (fun z => spaceFits z.1 z.2)).conform
    (fun _ => rfl) (fun _ => rfl) _ (fun _ => rfl)
  intro z
  change Tree.fork (send _) (framed z.2.val.payload) =
    Tree.fork (send (z.2.val.ticket (n z.1) (hv z.1) (dir z.1))) (framed z.2.val.payload)
  exact congrArg (fun ticket : Ticket => Tree.fork (send ticket) (framed z.2.val.payload))
    (FixedLayerTickets.header_at _ z.2.val.position).symm

/-- The raw product uses the supplied directional row commands for both
Fourier words. Each row contributes its stated clock and the complete
product reuses the common arena. -/
theorem effectiveRawOfRows {P : Type} [Primcodable P]
    (K : P → ℕ) (hK : ∀ p, 2 ≤ K p)
    (hv : ∀ p (i : LargeInput (K p)), Directory i.val.width)
    (hd : ∀ p (i : LargeInput (K p)), 4 ≤ (box i.val.width).length)
    (hk : ∀ p (i : LargeInput (K p)), 1024 ≤ addressBits i.val.width)
    (arena routeTick rowTick : P → ℕ → ℕ) (fit : ∀ p n, n ≤ arena p n)
    (room : ∀ p (i : LargeInput (K p)), arena p i.val.width ≤ rowTick p i.val.width)
    (phase : ∀ p (i : LargeInput (K p)), phaseClock i.val.width ≤ rowTick p i.val.width)
    (crt : EffectiveCRTAt K arena routeTick (fun p i => route (hv p i)))
    (undo : EffectiveCRTAt K arena routeTick (fun p i => afterInverseCRT (hv p i)))
    (perm : ∀ dir : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width)
      hv (fun _ _ => dir) hd arena rowTick .permutation)
    (walsh : ∀ dir : Bool, EffectiveImplementsAt (fun p (i : LargeInput (K p)) => i.val.width)
      hv (fun _ _ => dir) hd arena rowTick .walsh) :
    EffectiveBoundedTask.Family
      (fun p (i : LargeInput (K p)) =>
        i.val.width + productClock i.val.width + routeTick p i.val.width +
          2 * wordClock (rowTick p) i.val.width + arena p i.val.width)
      (fun p i => arena p i.val.width)
      (fun _ i => send i.val.operands) (fun _ i => send (Lea.answer i.val.operands)) := by
  obtain ⟨plans, forward, inverse⟩ :=
    effectivePlansAt K hK hv hd hk arena rowTick (fun p i => fit p i.val.width) room phase perm walsh
  let clocks (p : P) : Clocks := ⟨routeTick p, wordClock (rowTick p), wordClock (rowTick p)⟩
  let tick p n := (clocks p).total n + arena p n
  have transports : EffectiveTransportsAt K hv plans clocks arena := ⟨crt, undo, forward, inverse⟩
  have raw := effective_largeTask_atArena K hv plans clocks arena tick hK fit
    (fun _ _ => Nat.le_add_left ..) (fun _ _ => Nat.le_add_right ..) transports
  exact raw.conform (fun p i => by dsimp [tick, clocks, Clocks.total]; omega)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

private theorem rawWordDepth_eventually :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      ((3 * boxDepth (addressBits n) : ℕ) : ℝ) ≤ D * (1 + sharpLogWidth n) := by
  let b : ℝ := 5 + (Real.log 2)⁻¹
  let M : ℝ := 936230400 * (1 + (Real.log 2)⁻¹) + 117074160
  have hi : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (Real.log_nonneg (by norm_num))
  have hb : 1 ≤ b := by dsimp [b]; linarith
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hlb : 0 ≤ Real.log b := Real.log_nonneg hb
  refine ⟨M * (1 + Real.log b), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    sharpLogWidth_tendsto.eventually_ge_atTop 0] with n hn hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hln := Real.log_nonneg hn'
  have hbits := (addressBits_log_bounds hn).2
  rw [div_eq_mul_inv] at hbits
  have harg : (2 : ℝ) + addressBits n ≤ b * (1 + Real.log n) := by
    dsimp [b]
    nlinarith only [hbits, hi, hln]
  have hlog := Real.log_le_log (by positivity : 0 < (2 : ℝ) + addressBits n) harg
  rw [Real.log_mul (zero_lt_one.trans_le hb).ne' (by positivity : 0 < 1 + Real.log n).ne'] at hlog
  change Real.log (2 + (addressBits n : ℝ)) ≤ Real.log b + sharpLogWidth n at hlog
  calc
    _ ≤ M * logTerm (addressBits n) := depth_le _
    _ ≤ M * ((1 + Real.log b) * (1 + sharpLogWidth n)) := by
      apply mul_le_mul_of_nonneg_left _ hM
      unfold logTerm
      nlinarith only [hlog, mul_nonneg hlb hx]
    _ = _ := by ring

private theorem sharpPenalty_pays_logWidth :
    ∀ᶠ n : ℕ in atTop, sharpLogWidth n ≤ Real.exp (sharpPenalty (sharpLogWidth n)) := by
  have small := (isLittleO_iff.mp (isLittleO_log_rpow_rpow_atTop 1
    (by norm_num : 0 < (1 / 2 : ℝ)))) (show (0 : ℝ) < 1 by norm_num)
  have widthEventually := sharpLogWidth_tendsto.eventually (eventually_ge_atTop (1 : ℝ))
  filter_upwards [sharpLogWidth_tendsto.eventually small, widthEventually,
    (Real.tendsto_log_atTop.comp sharpLogWidth_tendsto).eventually_ge_atTop 1] with n hs hx hl
  let x := sharpLogWidth n
  have hxpos : 0 < x := zero_lt_one.trans_le hx
  have hs' : Real.log x ≤ x ^ (1 / 2 : ℝ) := by
    apply (le_abs_self _).trans
    simpa [x, Real.rpow_one, Real.norm_eq_abs,
      abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hs
  have hb : x ^ (1 / 2 : ℝ) ≤ x ^ (5 / 6 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)
  have hlpow : 1 ≤ Real.log x ^ (1 / 3 : ℝ) := Real.one_le_rpow hl (by norm_num)
  have hpen : Real.log x ≤ sharpPenalty x :=
    hs'.trans (hb.trans (le_mul_of_one_le_right (by positivity) hlpow))
  simpa only [Real.exp_log hxpos] using Real.exp_le_exp.mpr hpen

/-- The pinned chronological sweep charges a logarithmic number of rows in
the address width. That factor, the product passes and the arena allowance
all fit the sharp raw clock when the individual transport rows do. -/
theorem rawClockOfRows_sharp (routeTick rowTick arena : ℕ → ℕ) {C : ℝ} (hC : 0 < C)
    (route : ∀ᶠ n in atTop, (routeTick n : ℝ) ≤ sharpTime C n)
    (row : ∀ᶠ n in atTop, (rowTick n : ℝ) ≤ sharpTime C n)
    (space : ∀ᶠ n in atTop, (arena n : ℝ) ≤ sharpTime C n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop,
      ((n + productClock n + routeTick n + 2 * wordClock rowTick n + arena n : ℕ) : ℝ) ≤
        sharpTime D n := by
  obtain ⟨M, hM, hm⟩ := rawWordDepth_eventually
  obtain ⟨P, hP, hp⟩ := productClock_asymptotic (γ := 1 / 2) (by norm_num)
  let B := 3 + P + (2 + 4 * M) * C
  let D := B + (C + 1)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hD : 0 < D := by dsimp [D]; linarith
  refine ⟨D, hD, ?_⟩
  filter_upwards [hm, hp, route, row, space, sharpPenalty_pays_logWidth,
    sharpLogWidth_tendsto.eventually_ge_atTop 1, eventually_ge_atTop (1 : ℕ)]
    with n hcount hprod hroute hrow hspace hgain hx hn
  let p := sharpPenalty (sharpLogWidth n)
  let L := (n : ℝ) * (1 + Real.log n) ^ (1 / 2 : ℝ)
  let E := Real.exp ((C + 1) * p)
  have hp' : 0 ≤ p := by
    unfold p sharpPenalty
    exact mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)
      (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hnl : (n : ℝ) ≤ L := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast hn)]) (by norm_num))
  have hL : 0 ≤ L := (Nat.cast_nonneg n).trans hnl
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (by positivity) hp')
  have hLE := le_mul_of_one_le_right hL hE
  have hnc := hnl.trans hLE
  have hprod' : (productClock n : ℝ) ≤ P * (L * E) := by
    change (productClock n : ℝ) ≤ P * n * (1 + Real.log n) ^ (1 / 2 : ℝ) at hprod
    exact (by simpa only [L, mul_assoc] using hprod : (productClock n : ℝ) ≤ P * L).trans
      (mul_le_mul_of_nonneg_left hLE hP.le)
  have hEC : Real.exp (C * p) ≤ E :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hp')
  have envelope : sharpTime C n ≤ C * (L * E) := by
    unfold sharpTime
    simpa only [L, p, mul_assoc] using
      (mul_le_mul_of_nonneg_left hEC (mul_nonneg hC.le hL))
  let J : ℝ := ((3 * boxDepth (addressBits n) : ℕ) : ℝ)
  have hJ : J ≤ (2 * M) * Real.exp p := by
    refine hcount.trans ?_
    have bound : 1 + sharpLogWidth n ≤ 2 * Real.exp p := by
      change sharpLogWidth n ≤ Real.exp p at hgain
      linarith [Real.one_le_exp hp']
    simpa only [mul_assoc, mul_left_comm] using mul_le_mul_of_nonneg_left bound hM
  have hrows : J * rowTick n ≤ (2 * M * C) * (L * E) := by
    have ht : (rowTick n : ℝ) ≤ C * L * Real.exp (C * p) := by
      simpa only [sharpTime, L, p, mul_assoc] using hrow
    calc
      _ ≤ ((2 * M) * Real.exp p) * (C * L * Real.exp (C * p)) :=
        mul_le_mul hJ ht (Nat.cast_nonneg _) (by positivity)
      _ = _ := by
        have heq : E = Real.exp p * Real.exp (C * p) := by
          dsimp only [E]
          rw [← Real.exp_add]
          ring_nf
        rw [heq]
        ring
  have ht : ((n + productClock n + routeTick n + 2 * wordClock rowTick n + arena n : ℕ) : ℝ) ≤
      B * (L * E) := by
    have hr := hroute.trans envelope
    have ha := hspace.trans envelope
    unfold wordClock
    push_cast
    have hcast : J = 3 * (boxDepth (addressBits n) : ℝ) := by simp [J]
    rw [← hcast]
    dsimp only [B]
    linarith only [hnc, hprod', hr, ha, hrows]
  refine ht.trans ?_
  have hED : E ≤ Real.exp (D * p) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by dsimp [D]; linarith) hp')
  calc
    B * (L * E) ≤ D * (L * Real.exp (D * p)) :=
      mul_le_mul (by dsimp [D]; linarith) (mul_le_mul_of_nonneg_left hED hL)
        (by positivity) hD.le
    _ = sharpTime D n := by simp only [L, p, sharpTime, mul_assoc]

end AdaptiveTape.RawPipeline

#print axioms AdaptiveTape.RawPipeline.effectiveRawOfRows
#print axioms AdaptiveTape.RawPipeline.effectiveWalshOfJointRows
#print axioms AdaptiveTape.RawPipeline.rawClockOfRows_sharp
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
