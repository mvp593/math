/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveMaskBudgets
import AdaptiveSampleBudget
import AdaptiveRawAssembly
import OAI.Computability.NearSquareRoot.FixedLayerClock
import OAI.Computability.NearSquareRoot.SynchronizedPermutationBudgetPhysical

/-! Bounds for the resource functions charged by the emitted permutation passes. -/

namespace AdaptiveTape.MultiplierWorkDraft

open Filter Asymptotics
open OAI.Computability.NearSquareRoot
open FixedCandidate DigitPacking FixedLayer ShortFourier.BatchWord
open private sharpPenalty_pays_logWidth from AdaptiveRawAssembly

def rawArena (room : ℕ → ℕ) (n : ℕ) : ℕ := room n + n + n

def crtSweepClock (batchTick : ℕ → ℕ) (n : ℕ) : ℕ :=
  CRTStream.count n * (CRTBudget.batches (addressBits n) * batchTick n + n + n) + n

/-- Charge the Fourier scan for every entry in the generated switch directory,
plus the operand copies around each native call and a parked array. -/
def fourierRowClock (tick room : ℕ → ℕ) (n : ℕ) : ℕ :=
  rawArena room n + (SynchronizedPermutationBudget.order (addressBits n) ((box n).length / 4)).length *
    (tick n + n)

noncomputable def crtBatchClock (p : InterchangeProgram) (n : ℕ) : ℕ :=
  max (max (p.time (addressBits n)) (CRTBudget.volume n)) (p.crtMaskClock n)

open PhysicalWalsh.GatherProgram in
noncomputable def fourierBatchClock (p : InterchangeProgram) (n : ℕ) : ℕ :=
  max (max (p.time (addressBits n)) (nativeVolume (addressBits n))) (p.fourierMaskClock (addressBits n))

open PhysicalWalsh.GatherProgram in
noncomputable def permutationArena (p : InterchangeProgram) (n : ℕ) : ℕ :=
  max (max (p.space (addressBits n)) (nativeVolume (addressBits n)))
    (max (p.fourierMaskArena (addressBits n)) (max (CRTBudget.volume n) (p.crtMaskArena n)))

open PhysicalWalsh.GatherProgram in
/-- The allocated permutation arena has enough slack for the subsequent
Walsh rows within the raw multiplier's one-sixth-power space allowance. -/
theorem permutationArena_rate (p : InterchangeProgram) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (permutationArena p n : ℝ) ≤ C*n*(2+(addressBits n : ℝ))^(1/12 : ℝ) := by
  let C := max p.spaceConstant 4
  have hC : 4 ≤ C := le_max_right ..
  have hC₀ : 0 ≤ C := (by norm_num : (0 : ℝ) ≤ 4).trans hC
  refine ⟨C*9696, by positivity, ?_⟩
  filter_upwards [addressBits_tendsto_atTop.eventually p.spaceBound,
    addressBits_tendsto_atTop.eventually (p.rectangleInflation_subpower (by norm_num : 0 < (1/12 : ℝ))),
    eventually_ge_atTop (2 : ℕ)] with n hposition hinflation hn
  let a := (2+(addressBits n : ℝ))^(1/12 : ℝ)
  let V := CRTBudget.volume n
  have hV : (V : ℝ) ≤ 9696*n := by exact_mod_cast CRTBudget.volume_le_linear hn
  have one : 1 ≤ a := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) (addressBits n)]) (by norm_num)
  have hnative : nativeVolume (addressBits n) = V := rfl
  have hposition' : (p.space (addressBits n) : ℝ) ≤ C*V*a := by
    rw [hnative] at hposition
    exact hposition.trans (by gcongr; exact le_max_left ..)
  have hmask : (p.crtMaskArena n : ℝ) ≤ C*V*a := by
    unfold InterchangeProgram.crtMaskArena
    push_cast
    change (V : ℝ)*(2*(p.rectangleInflation (addressBits n) : ℝ)) ≤ C*V*a
    calc
      _ ≤ (V : ℝ)*(2*(2*a)) := by gcongr
      _ = 4*V*a := by ring
      _ ≤ _ := by gcongr
  have hsame : p.fourierMaskArena (addressBits n) = p.crtMaskArena n := rfl
  have hbase : (V : ℝ) ≤ C*V*a := by
    have hC₁ : 1 ≤ C := (by norm_num : (1 : ℝ) ≤ 4).trans hC
    calc
      (V : ℝ) = 1*V*1 := by ring
      _ ≤ _ := by gcongr
  have all : (permutationArena p n : ℝ) ≤ C*V*a := by
    simp only [permutationArena, hsame, hnative, Nat.cast_max, max_le_iff]
    exact ⟨⟨hposition', hbase⟩, hmask, hbase, hmask⟩
  apply all.trans
  calc
    C*V*a ≤ C*(9696*n)*a := by gcongr
    _ = _ := by simp only [a]; ring

#print axioms permutationArena_rate

private theorem addressScale_le_realLog {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) + addressBits n ≤ (5 + (Real.log 2)⁻¹) * (1 + Real.log n) := by
  have h := (addressBits_log_bounds hn).2
  rw [div_eq_mul_inv] at h
  have hln := Real.log_nonneg (show (1 : ℝ) ≤ n by exact_mod_cast (show 1 ≤ n by omega))
  have hi := inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  nlinarith only [h, hi, hln]

/-- The shift from binary address width to input width preserves the
penalty and pays a ceiling logarithm of the binary address width. -/
private theorem directoryGrowth :
    ∃ A : ℝ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
      adaptiveSharpTargetPenalty (Real.log (2 + (addressBits n : ℝ))) ≤
        4 * sharpPenalty (sharpLogWidth n) ∧
      (1 + (Nat.clog 2 (addressBits n+1) : ℝ)) ≤
        A * Real.exp (sharpPenalty (sharpLogWidth n)) := by
  let b : ℝ := 5 + (Real.log 2)⁻¹
  have hi := inv_nonneg.mpr (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  have hb : 0 < b := by dsimp [b]; positivity
  let A : ℝ := 1 + 3 * (1 + (Real.log 2)⁻¹)
  refine ⟨A, by dsimp [A]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℕ),
    sharpLogWidth_tendsto.eventually_ge_atTop (max 4 (Real.log b)),
    sharpPenalty_pays_logWidth] with n hn hx hgain
  let x := sharpLogWidth n
  let z := Real.log (2 + (addressBits n : ℝ))
  let E := Real.exp (sharpPenalty x)
  have hx4 : 4 ≤ x := (le_max_left ..).trans hx
  have hxlog : Real.log b ≤ x := (le_max_right ..).trans hx
  have hz : 0 ≤ z := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) (addressBits n)])
  have hzx : z ≤ 2*x := by
    have h := Real.log_le_log (by positivity : 0 < (2 : ℝ) + addressBits n)
      (addressScale_le_realLog hn)
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    rw [Real.log_mul hb.ne' (by linarith [Real.log_nonneg hn'] : 0 < 1 + Real.log n).ne'] at h
    change z ≤ Real.log b + x at h
    linarith
  have hx₁ : 1 ≤ x := by linarith
  have hxl : 0 ≤ Real.log x := Real.log_nonneg hx₁
  have hzl : 0 ≤ Real.log (2+z) := Real.log_nonneg (by linarith)
  have hlog : Real.log (2+z) ≤ 2 * Real.log x := by
    have h := Real.log_le_log (by linarith : 0 < 2+z) (show 2+z ≤ 4*x by linarith)
    rw [Real.log_mul (by norm_num : (4 : ℝ) ≠ 0) (by linarith : x ≠ 0)] at h
    linarith [Real.log_le_log (by norm_num : (0 : ℝ) < 4) hx4]
  have powBound {u v e : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u ≤ 2*v)
      (he : 0 ≤ e) (he' : e ≤ 1) : u^e ≤ 2*v^e := by
    calc
      _ ≤ (2*v)^e := Real.rpow_le_rpow hu huv he
      _ = (2:ℝ)^e*v^e := Real.mul_rpow (by norm_num) hv
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by simpa only [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) he')
        (Real.rpow_nonneg hv _)
  constructor
  · unfold adaptiveSharpTargetPenalty sharpPenalty
    change z ^ (5/6 : ℝ) * Real.log (2+z) ^ (1/3 : ℝ) ≤ _
    calc
      _ ≤ (2*x^(5/6 : ℝ))*(2*Real.log x^(1/3 : ℝ)) :=
        mul_le_mul (powBound hz (by linarith) hzx (by norm_num) (by norm_num))
          (powBound hzl hxl hlog (by norm_num) (by norm_num)) (by positivity) (by positivity)
      _ = _ := by ring
  · have hlogScale : logScale (addressBits n+1) ≤ 1+z := by
      unfold logScale z
      push_cast
      apply add_le_add_right
      exact Real.log_le_log (by positivity) (by linarith)
    have ceiling := clog_le_logScale (show 0 < addressBits n+1 by omega)
    have hclog : (Nat.clog 2 (addressBits n+1) : ℝ) ≤ (1 + (Real.log 2)⁻¹) * (1+z) := by
      have le : (Nat.clog 2 (addressBits n+1) : ℝ) ≤ ↑(max 1 (Nat.clog 2 (addressBits n+1))) := by
        exact_mod_cast le_max_right 1 (Nat.clog 2 (addressBits n+1))
      exact le.trans (ceiling.trans (mul_le_mul_of_nonneg_left hlogScale (by positivity)))
    have hE : 1 ≤ E := Real.one_le_exp (by unfold sharpPenalty; positivity)
    have hzE : 1+z ≤ 3*E := by change x ≤ E at hgain; linarith
    have h := hclog.trans (mul_le_mul_of_nonneg_left hzE (show 0 ≤ 1 + (Real.log 2)⁻¹ by positivity))
    dsimp only [A]
    nlinarith only [h, hE]

open PhysicalWalsh.GatherProgram in
private theorem batchClockRate (p : InterchangeProgram) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
      (crtBatchClock p n : ℝ) ≤ C * n * Real.sqrt (2 + addressBits n) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + addressBits n))) := by
  let C := 9696 * max 16 (max p.timeConstant p.packetTimeConstant)
  have hM : (16 : ℝ) ≤ max 16 (max p.timeConstant p.packetTimeConstant) := le_max_left ..
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCt : p.timeConstant ≤ max 16 (max p.timeConstant p.packetTimeConstant) :=
    (le_max_left ..).trans (le_max_right ..)
  have hCp : p.packetTimeConstant ≤ max 16 (max p.timeConstant p.packetTimeConstant) :=
    (le_max_right ..).trans (le_max_right ..)
  refine ⟨C, hC, ?_⟩
  filter_upwards [addressBits_tendsto_atTop.eventually p.timeBound,
    eventually_ge_atTop (2 : ℕ)] with n htime hn
  let k := addressBits n
  let V := CRTBudget.volume n
  let M := max 16 (max p.timeConstant p.packetTimeConstant)
  let S := Real.sqrt (2 + (k : ℝ))
  let z := Real.log (2 + (k : ℝ))
  let P := adaptiveSharpTargetPenalty z
  let E := Real.exp (C * P)
  have hP : 0 ≤ P := by
    have hz : 0 ≤ z := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have hlog : 0 ≤ Real.log (2 + z) := Real.log_nonneg (by linarith)
    unfold P adaptiveSharpTargetPenalty
    positivity
  have hS : 1 ≤ S := by
    simpa only [Real.sqrt_one] using
      Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 + k by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg hC hP)
  have hV : (V : ℝ) ≤ 9696*n := by exact_mod_cast CRTBudget.volume_le_linear hn
  have hMC : M ≤ C := by
    change M ≤ 9696 * M
    linarith [show (16 : ℝ) ≤ M from hM]
  have infl : (p.rectangleInflation k : ℝ) ≤ 2 * E :=
    (p.rectangleInflation_le_exp k).trans (by
      gcongr
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hCp.trans hMC) hP))
  have hrow : (SynchronizedPermutationBudget.rowFactor k (1/2) : ℝ) + 1 ≤ 4*S := by
    rw [show S = (2 + (k : ℝ)) ^ (1/2 : ℝ) by exact Real.sqrt_eq_rpow _]
    refine (SynchronizedPermutationBudget.row_factor_time k (by norm_num)).trans ?_
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have mask : (p.crtMaskClock n : ℝ) ≤ 16*V*S*E := by
    unfold InterchangeProgram.crtMaskClock InterchangeProgram.crtMaskArena
    push_cast
    change (V : ℝ)*(2*(p.rectangleInflation k : ℝ)) *
      ((SynchronizedPermutationBudget.rowFactor k (1/2) : ℝ)+1) ≤ _
    calc
      _ ≤ (V : ℝ)*(2*(2*E))*(4*S) := by gcongr
      _ = _ := by ring
  have hposition : (p.time k : ℝ) ≤ M*V*S*E := by
    change (p.time k : ℝ) ≤ p.timeConstant * V * S * Real.exp (p.timeConstant * P) at htime
    refine htime.trans ?_
    gcongr
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hCt.trans hMC) hP)
  have one : (V : ℝ) ≤ M*V*S*E := by
    calc
      _ = 1*(V : ℝ)*1*1 := by ring
      _ ≤ _ := by gcongr; linarith [show (16 : ℝ) ≤ M from hM]
  have ht : (crtBatchClock p n : ℝ) ≤ M*V*S*E := by
    simp only [crtBatchClock, Nat.cast_max, max_le_iff]
    exact ⟨⟨hposition, one⟩, mask.trans (by gcongr)⟩
  refine ht.trans ?_
  change M*V*S*E ≤ C*n*S*E
  calc
    _ ≤ M*(9696*n)*S*E := by gcongr
    _ = _ := by change _ = (9696*M)*n*S*E; ring

/-- After parking the input and the output, the shared permutation arena
still fits the space allowance used at the sample call sites. -/
theorem permutationRawArena_space (p : InterchangeProgram) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      (rawArena (permutationArena p) n : ℝ) ≤ K * n * (sampleLogWidth n : ℝ) ^ (1/6 : ℝ) := by
  obtain ⟨C, hC, hc⟩ := permutationArena_rate p
  refine ⟨6*C+2, by positivity, ?_⟩
  filter_upwards [hc, eventually_ge_atTop (2 : ℕ),
    sampleLogWidth_tendsto.eventually_ge_atTop 1] with n ha hn hlog
  let X := sampleLogWidth n
  have hl : DigitPacking.width n ≤ X+1 := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.le_add_left n 2).trans
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2+n)).le
  have hk : 2 + addressBits n ≤ 6 * X := by
    have h := addressBits_le hn
    omega
  have hX : (1 : ℝ) ≤ X := by exact_mod_cast hlog
  have bound : (2 + (addressBits n : ℝ))^(1/12 : ℝ) ≤ 6*(X:ℝ)^(1/6 : ℝ) := by
    calc
      _ ≤ (6*(X:ℝ))^(1/12 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (by exact_mod_cast hk) (by norm_num)
      _ = (6:ℝ)^(1/12 : ℝ)*(X:ℝ)^(1/12 : ℝ) := Real.mul_rpow (by norm_num) (by positivity)
      _ ≤ _ := by
        apply mul_le_mul _ _ (by positivity) (by norm_num)
        · simpa only [Real.rpow_one] using
            Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 6)
              (by norm_num : (1 / 12 : ℝ) ≤ 1)
        · exact Real.rpow_le_rpow_of_exponent_le hX (by norm_num)
  have hp : (permutationArena p n : ℝ) ≤ C*n*(6*(X:ℝ)^(1/6 : ℝ)) :=
    ha.trans (mul_le_mul_of_nonneg_left bound (by positivity))
  have hN : (n : ℝ) ≤ (n:ℝ)*(X:ℝ)^(1/6 : ℝ) :=
    le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hX (by norm_num))
  unfold rawArena
  push_cast
  change (permutationArena p n : ℝ) + n + n ≤ (6*C+2)*n*(X:ℝ)^(1/6 : ℝ)
  linarith only [hp, hN]

#print axioms permutationRawArena_space

set_option maxHeartbeats 800000 in
/-- The chronological CRT and Fourier schedules charge only a fixed power
of the logarithm of the address width, absorbed in the sharp penalty. -/
theorem permutationClocks_sharp (p : InterchangeProgram) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n : ℕ in atTop,
      (crtSweepClock (crtBatchClock p) n : ℝ) ≤ sharpTime D n ∧
      (fourierRowClock (fourierBatchClock p) (permutationArena p) n : ℝ) ≤ sharpTime D n ∧
      (rawArena (permutationArena p) n : ℝ) ≤ sharpTime D n ∧
      (phaseClock n : ℝ) ≤ sharpTime D n ∧
      (p.time (addressBits n) : ℝ) ≤ sharpTime D n := by
  obtain ⟨C, hC, hBatch⟩ := batchClockRate p
  obtain ⟨A, hA, hDirectory⟩ := directoryGrowth
  obtain ⟨K, hK, hArena⟩ := permutationArena_rate p
  obtain ⟨k₀, valid⟩ := CoprimeBox.eventually_valid
  let b : ℝ := 5 + (Real.log 2)⁻¹
  have hb : 0 < b := by
    dsimp [b]
    positivity
  let Q : ℝ := (41*1282 + 32*140^2)*A^3
  let B := Real.sqrt b * (Q*(C+1) + K + 3)
  let D := B + 4*C + 4
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  have hD : 0 < D := by dsimp [D, B]; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [hBatch, hDirectory, hArena, eventually_ge_atTop (2 : ℕ),
    addressBits_tendsto_atTop.eventually_ge_atTop k₀,
    addressBits_tendsto_atTop.eventually (CRTBudget.eventually_layout_room 0 0),
    addressBits_tendsto_atTop.eventually (SynchronizedPermutationBudget.eventually_room 0 0),
    sharpLogWidth_tendsto.eventually_ge_atTop 1] with n ht hg ha hn hv hc hf hx
  let k := addressBits n
  let L : ℝ := 1 + (Nat.clog 2 (k+1) : ℝ)
  let P := sharpPenalty (sharpLogWidth n)
  let E := Real.exp P
  let F := Real.exp (4*C*P)
  let W := (n : ℝ) * Real.sqrt (2+(k:ℝ)) * F
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)
    (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hE : 1 ≤ E := Real.one_le_exp hP
  have hF : 1 ≤ F := Real.one_le_exp (by positivity)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hnW : (n : ℝ) ≤ W := by
    have hs := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 + k by linarith [Nat.cast_nonneg (α := ℝ) k])
    rw [Real.sqrt_one] at hs
    calc
      (n : ℝ) = (n : ℝ)*1*1 := by ring
      _ ≤ _ := by unfold W; gcongr
  have hBatch' : (crtBatchClock p n : ℝ) ≤ C*W := by
    refine ht.trans ?_
    change C * n * Real.sqrt (2+k) *
      Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2+k))) ≤ C*W
    calc
      _ ≤ C * n * Real.sqrt (2+k) * F := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply Real.exp_le_exp.mpr
        have hg' := mul_le_mul_of_nonneg_left hg.1 hC
        change C * adaptiveSharpTargetPenalty (Real.log (2+k)) ≤ 4*C*P
        linarith only [hg']
      _ = _ := by unfold W; ring
  have hbase : ((crtBatchClock p n + n : ℕ) : ℝ) ≤ (C+1)*W := by
    push_cast
    linarith only [hBatch', hnW]
  have hroom : (rawArena (permutationArena p) n : ℝ) ≤ (K+2)*W := by
    have power : (2+(k:ℝ))^(1/12 : ℝ) ≤ Real.sqrt (2+(k:ℝ)) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
    have hA' : (permutationArena p n : ℝ) ≤ K*W := ha.trans (by unfold W; calc
        K * n * (2+(k:ℝ))^(1/12 : ℝ) ≤ K * n * Real.sqrt (2+(k:ℝ)) * F := by
          exact (mul_le_mul_of_nonneg_left power (by positivity)).trans
            (le_mul_of_one_le_right (by positivity) hF)
        _ = _ := by ring)
    unfold rawArena
    push_cast
    linarith only [hA', hnW]
  have hdir : Directory n := valid k hv
  have countCRT : ((CRTStream.count n + 1 : ℕ) : ℝ) *
      ((CRTBudget.batches k + 2 : ℕ) : ℝ) ≤ (41*1282)*L^3 := by
    have bound := CRTBudget.pass_count hdir hc.1
    dsimp only [L, k]
    exact_mod_cast bound
  have countFourier : ((SynchronizedPermutationBudget.order k ((box n).length/4)).length : ℝ) ≤
      (32*140^2)*L^2 := by
    have hd : (box n).length/4 ≤ k := (Nat.div_le_self ..).trans (CRTBudget.axis_count hdir)
    have bound := SynchronizedPermutationBudget.order_count hd hf.1
    dsimp only [L]
    exact_mod_cast bound
  have powBound : L^3 ≤ A^3 * E^3 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (zero_le_one.trans hL) hg.2 _
  have lePow : L ≤ L^3 := by
    simpa using (pow_le_pow_right₀ hL (show 1 ≤ (3 : ℕ) by decide))
  have crtCount : ((CRTStream.count n + 1 : ℕ) : ℝ) *
      ((CRTBudget.batches k + 2 : ℕ) : ℝ) ≤ Q*E^3 :=
    countCRT.trans (by
      calc
        _ ≤ (41*1282)*(A^3*E^3) := mul_le_mul_of_nonneg_left powBound (by norm_num)
        _ ≤ Q*E^3 := by unfold Q; nlinarith [show 0 ≤ A^3*E^3 by positivity])
  have fourierCount : ((SynchronizedPermutationBudget.order k ((box n).length/4)).length : ℝ) ≤ Q*E^3 :=
    countFourier.trans (by
      calc
        _ ≤ (32*140^2)*L^3 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by decide)) (by norm_num)
        _ ≤ (32*140^2)*(A^3*E^3) := mul_le_mul_of_nonneg_left powBound (by norm_num)
        _ ≤ Q*E^3 := by unfold Q; nlinarith [show 0 ≤ A^3*E^3 by positivity])
  have phaseCount : L ≤ Q*E^3 := lePow.trans (powBound.trans (by
    unfold Q
    nlinarith [show 0 ≤ A^3*E^3 by positivity]))
  have hnative : (p.time k : ℝ) ≤ (Q*E^3)*((C+1)*W) := by
    have hpos : (1 : ℝ) ≤ ((CRTStream.count n+1 : ℕ) : ℝ) *
        ((CRTBudget.batches k+2 : ℕ) : ℝ) := by
      apply one_le_mul_of_one_le_of_one_le <;> exact_mod_cast (by omega : 1 ≤ _)
    have ht' : (p.time k : ℝ) ≤ crtBatchClock p n :=
      (Nat.cast_le (α := ℝ)).mpr ((le_max_left ..).trans (le_max_left ..))
    exact (ht'.trans (hBatch'.trans (by nlinarith only [show 0 ≤ W by positivity]))).trans
      (le_mul_of_one_le_left (by positivity) (hpos.trans crtCount))
  have hCRT : (crtSweepClock (crtBatchClock p) n : ℝ) ≤ (Q*E^3)*((C+1)*W) := by
    let count := CRTStream.count n
    let batch := CRTBudget.batches k
    let tick := crtBatchClock p n
    have hcharge : count*(batch*tick+n+n)+n ≤ (count+1)*(batch+2)*(tick+n) := by
      calc
        _ ≤ count*((batch+2)*(tick+n))+(batch+2)*(tick+n) := by
          apply Nat.add_le_add
          · apply Nat.mul_le_mul_left
            calc
              batch*tick+n+n = batch*tick+2*n := by ring
              _ ≤ batch*(tick+n)+2*(tick+n) :=
                Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.le_add_right _ _))
                  (Nat.mul_le_mul_left _ (Nat.le_add_left _ _))
              _ = _ := by ring
          · exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
        _ = _ := by ring
    exact (show (crtSweepClock (crtBatchClock p) n : ℝ) ≤
        ((count+1 : ℕ) : ℝ)*((batch+2 : ℕ) : ℝ)*((tick+n : ℕ) : ℝ) by exact_mod_cast hcharge).trans
      (mul_le_mul crtCount hbase (Nat.cast_nonneg _) (by positivity))
  have hFourier : (fourierRowClock (fourierBatchClock p) (permutationArena p) n : ℝ) ≤
      (K+2)*W + (Q*E^3)*((C+1)*W) := by
    have eq : fourierBatchClock p n = crtBatchClock p n := rfl
    unfold fourierRowClock
    rw [eq]
    rw [Nat.cast_add, Nat.cast_mul]
    exact add_le_add hroom (mul_le_mul fourierCount hbase (Nat.cast_nonneg _) (by positivity))
  have hPhase : (phaseClock n : ℝ) ≤ W*(Q*E^3) := by
    unfold phaseClock
    push_cast
    rw [add_comm (Nat.clog 2 (k+1) : ℝ)]
    exact mul_le_mul hnW phaseCount (by positivity) (by positivity)
  let Lreal := (n : ℝ) * (1+Real.log n)^(1/2 : ℝ)
  let target := (Q*(C+1)+K+3)*(W*E^3)
  have htarget : target ≤ sharpTime D n := by
    have ha' : (2 : ℝ)+k ≤ b*(1+Real.log n) := addressScale_le_realLog hn
    have hW : W ≤ Real.sqrt b * Lreal * F := by
      have hln : 0 ≤ 1 + Real.log n := by
        have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
        linarith [Real.log_nonneg hn']
      unfold W
      calc
        _ ≤ n * Real.sqrt (b*(1+Real.log n))*F :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ha') (by positivity))
            (by positivity)
        _ = _ := by rw [Real.sqrt_mul hb.le, Real.sqrt_eq_rpow (1 + Real.log n)]; unfold Lreal; ring
    have hexp : F*E^3 ≤ Real.exp (D*P) := by
      dsimp only [E, F]
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hTD : 4*C+3 ≤ D := by
        dsimp only [D]
        linarith [show 0 ≤ B by dsimp [B]; positivity]
      norm_num
      convert mul_le_mul_of_nonneg_right hTD hP using 1
      ring
    have hBD : B ≤ D := by dsimp [D]; linarith
    calc
      target ≤ (Q*(C+1)+K+3)*((Real.sqrt b*Lreal*F)*E^3) := by unfold target; gcongr
      _ = B*Lreal*(F*E^3) := by unfold B; ring
      _ ≤ D*Lreal*Real.exp (D*P) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hBD (by unfold Lreal; positivity)) hexp
          (by positivity) (by unfold Lreal; positivity)
      _ = _ := by unfold sharpTime Lreal P; ring
  have hW : W ≤ W*E^3 := le_mul_of_one_le_right (by positivity) (one_le_pow₀ hE)
  have hT₀ : (K+2)*W ≤ (K+2)*(W*E^3) :=
    mul_le_mul_of_nonneg_left hW (by positivity)
  have hT₁ : (Q*E^3)*((C+1)*W) = (Q*(C+1))*(W*E^3) := by ring
  have hT₂ : W*(Q*E^3) ≤ (Q*(C+1))*(W*E^3) := by
    rw [show W*(Q*E^3) = Q*(W*E^3) by ring]
    gcongr
    nlinarith only [mul_nonneg hQ hC]
  refine ⟨hCRT.trans (le_trans ?_ htarget), hFourier.trans (le_trans ?_ htarget),
    hroom.trans (le_trans ?_ htarget), hPhase.trans (le_trans ?_ htarget),
    hnative.trans (le_trans ?_ htarget)⟩ <;>
    dsimp only [target] <;> nlinarith only [hT₀, hT₁, hT₂,
      mul_nonneg hK (show 0 ≤ W*E^3 by positivity), show 0 ≤ W*E^3 by positivity,
      mul_nonneg (mul_nonneg hQ (show 0 ≤ C+1 by positivity)) (show 0 ≤ W*E^3 by positivity)]

#print axioms permutationClocks_sharp

theorem sharpTime_le_of_const_le {C D : ℝ} (hC : 0 ≤ C) (hCD : C ≤ D) {n : ℕ}
    (hn : 1 ≤ n) (hx : 1 ≤ sharpLogWidth n) : sharpTime C n ≤ sharpTime D n := by
  let x := sharpLogWidth n
  have hP : 0 ≤ sharpPenalty x :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn']
  have hD : 0 ≤ D := hC.trans hCD
  unfold sharpTime
  apply mul_le_mul _ _ (Real.exp_nonneg _) (by positivity)
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCD (by positivity)) (Real.rpow_nonneg hb _)
  · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hCD hP)

/-- The sample call's space allowance fits within the base time scale. -/
theorem sharpBound_of_sampleSpace (arena : ℕ → ℕ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ᶠ n : ℕ in atTop, (arena n : ℝ) ≤ K*n*(sampleLogWidth n : ℝ)^(1/6 : ℝ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, (arena n : ℝ) ≤ sharpTime C n := by
  let b : ℝ := 5 + (Real.log 2)⁻¹
  have hb : 0 < b := by dsimp [b]; positivity
  let C := K * Real.sqrt (2*b) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C, hC, ?_⟩
  filter_upwards [h, eventually_ge_atTop (2 : ℕ), sharpLogWidth_tendsto.eventually_ge_atTop 1]
    with n ha hn hx
  let k := addressBits n
  let X := sampleLogWidth n
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hl : X ≤ DigitPacking.width n + 1 := by
    have hp : 2 + n ≤ 2 ^ (DigitPacking.width n + 1) := by
      rw [pow_succ]
      have h := Nat.le_pow_clog (by decide : 1 < 2) n
      change n ≤ 2 ^ DigitPacking.width n at h
      omega
    change Nat.log 2 (2+n) ≤ _
    exact (Nat.log_mono_right hp).trans_eq (Nat.log_pow (by decide : 1 < 2) _)
  have hX : (X : ℝ) ≤ 2*(2+(k:ℝ)) := by
    have bound := width_le_twice_addressBits hn
    exact_mod_cast (show X ≤ 2*(2+k) by omega)
  have hlog : 0 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn']
  have hbase : (X : ℝ) ^ (1/6 : ℝ) ≤
      Real.sqrt (2*b)*(1+Real.log n)^(1/2 : ℝ) := by
    calc
      _ ≤ (2*(2+(k:ℝ)))^(1/6 : ℝ) := Real.rpow_le_rpow (by positivity) hX (by norm_num)
      _ ≤ Real.sqrt (2*(2+(k:ℝ))) := by
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by norm_num)
      _ ≤ Real.sqrt ((2*b)*(1+Real.log n)) := Real.sqrt_le_sqrt (by
        have bound := mul_le_mul_of_nonneg_left (addressScale_le_realLog hn) (by norm_num : (0 : ℝ) ≤ 2)
        change 2*(2+(k:ℝ)) ≤ _
        linarith only [bound])
      _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (1+Real.log n)]
  have hP : 0 ≤ sharpPenalty (sharpLogWidth n) :=
    mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _) (Real.rpow_nonneg (Real.log_nonneg hx) _)
  refine ha.trans ?_
  calc
    _ ≤ K*n*(Real.sqrt (2*b)*(1+Real.log n)^(1/2 : ℝ)) :=
      mul_le_mul_of_nonneg_left hbase (by positivity)
    _ = (K*Real.sqrt (2*b))*n*(1+Real.log n)^(1/2 : ℝ) := by ring
    _ ≤ C*n*(1+Real.log n)^(1/2 : ℝ) := by
      gcongr
      dsimp [C]
      linarith
    _ ≤ sharpTime C n := le_mul_of_one_le_right (by positivity)
      (Real.one_le_exp (mul_nonneg hC.le hP))

#print axioms sharpBound_of_sampleSpace

/-- Charge the chronologically framed row, two position permutations
and full-film scans around the gathered Walsh command. -/
def walshFramedClock (p : InterchangeProgram) (tick : ℕ → ℕ) (n : ℕ) : ℕ :=
  let k := addressBits n
  let vol := PhysicalWalsh.Odd.volume k
  192*n + (p.time k + vol + tick n + 2*vol)

def walshFramedRoom (p : InterchangeProgram) (room : ℕ → ℕ) (n : ℕ) : ℕ :=
  let k := addressBits n
  let vol := PhysicalWalsh.Odd.volume k
  192*n + (max (p.space k + vol) (room n) + 402*vol + 1)

open PhysicalWalsh PhysicalWalsh.GatherProgram in
private theorem walshFilm_le_linear {n : ℕ} (hn : 2 ≤ n) :
    Odd.volume (addressBits n) ≤ 9696*n := by
  have scale (k : ℕ) : Odd.volume k ≤ nativeVolume k := by
    unfold Odd.volume nativeVolume
    apply Nat.mul_le_mul_left
    unfold FixedPoint.componentBits
    omega
  exact (scale _).trans (CRTBudget.volume_le_linear hn)

/-- The framing and position calls are paid by the already certified
native budgets. The supplied clock measures only gathered arithmetic. -/
theorem walshFramedClock_sharp (p : InterchangeProgram) (tick : ℕ → ℕ)
    {C : ℝ} (hC : 0 < C) (ht : ∀ᶠ n in atTop, (tick n : ℝ) ≤ sharpTime C n) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ n in atTop, (walshFramedClock p tick n : ℝ) ≤ sharpTime D n := by
  obtain ⟨B, hB, hpos⟩ := permutationClocks_sharp p
  let D := C+B+(192+3*9696)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D, hD, ?_⟩
  filter_upwards [ht, hpos, eventually_ge_atTop (2 : ℕ), sharpLogWidth_tendsto.eventually_ge_atTop 1]
    with n hTick hPos hn hx
  let P := sharpPenalty (sharpLogWidth n)
  let L := (n : ℝ) * (1 + Real.log n)^(1/2 : ℝ) * Real.exp (D*P)
  have hP : 0 ≤ P := mul_nonneg (Real.rpow_nonneg (zero_le_one.trans hx) _)
    (Real.rpow_nonneg (Real.log_nonneg hx) _)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hscale : 1 ≤ 1 + Real.log n := by linarith [Real.log_nonneg hn']
  have hnL : (n : ℝ) ≤ L :=
    (le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hscale (by norm_num : 0 ≤ (1/2 : ℝ)))).trans
      (le_mul_of_one_le_right (by positivity) (Real.one_le_exp (by positivity)))
  have step {X : ℝ} (hX : 0 ≤ X) (hXD : X ≤ D) : sharpTime X n ≤ X*L := by
    have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hXD hP)
    unfold sharpTime L
    calc
      _ ≤ X * n * (1 + Real.log n)^(1/2 : ℝ) * Real.exp (D*P) :=
        mul_le_mul_of_nonneg_left he (by positivity)
      _ = _ := by ring
  have g := hTick.trans (step hC.le (by dsimp [D]; linarith))
  have r := hPos.2.2.2.2.trans (step hB.le (by dsimp [D]; linarith))
  have v : (PhysicalWalsh.Odd.volume (addressBits n) : ℝ) ≤ 9696*L :=
    (by exact_mod_cast walshFilm_le_linear hn :
      (PhysicalWalsh.Odd.volume (addressBits n) : ℝ) ≤ 9696*n).trans
      (mul_le_mul_of_nonneg_left hnL (by norm_num))
  unfold walshFramedClock
  push_cast
  rw [show sharpTime D n = D*L by unfold sharpTime L P; ring]
  dsimp only [D]
  linarith only [g, r, v, hnL]

/-- The framed grouped pass reuses the same physical position arena.
The supplied space bound measures only gathered arithmetic. -/
theorem walshFramedRoom_space (p : InterchangeProgram) (room : ℕ → ℕ)
    {S : ℝ} (hS : 0 ≤ S) (hs : ∀ᶠ n in atTop, (room n : ℝ) ≤
      S*n*(sampleLogWidth n : ℝ)^(1/6 : ℝ)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n in atTop,
      (rawArena (walshFramedRoom p room) n : ℝ) ≤ D*n*(sampleLogWidth n : ℝ)^(1/6 : ℝ) := by
  obtain ⟨B, hB, hbase⟩ := permutationRawArena_space p
  refine ⟨B+S+194+(403*9696+1), by positivity, ?_⟩
  filter_upwards [hs, hbase, eventually_ge_atTop (2 : ℕ),
    sampleLogWidth_tendsto.eventually_ge_atTop 1] with n hg hb hn hx
  let L := (n : ℝ)*(sampleLogWidth n : ℝ)^(1/6 : ℝ)
  have hx' : (1 : ℝ) ≤ sampleLogWidth n := by exact_mod_cast hx
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hnL : (n : ℝ) ≤ L := le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hx' (by norm_num))
  have hL : 1 ≤ L := hn'.trans hnL
  have hr : (p.space (addressBits n) : ℝ) ≤ B*L := by
    have h₁ : p.space (addressBits n) ≤ permutationArena p n :=
      (le_max_left ..).trans (le_max_left ..)
    have h₂ : permutationArena p n ≤ rawArena (permutationArena p) n := by
      unfold rawArena
      omega
    have h₃ : (p.space (addressBits n) : ℝ) ≤ rawArena (permutationArena p) n := by
      exact_mod_cast h₁.trans h₂
    exact h₃.trans (by simpa only [L, mul_assoc] using hb)
  have v : (PhysicalWalsh.Odd.volume (addressBits n) : ℝ) ≤ 9696*L :=
    (by exact_mod_cast walshFilm_le_linear hn :
      (PhysicalWalsh.Odd.volume (addressBits n) : ℝ) ≤ 9696*n).trans
      (mul_le_mul_of_nonneg_left hnL (by norm_num))
  change (room n : ℝ) ≤ S*n*(sampleLogWidth n : ℝ)^(1/6 : ℝ) at hg
  have hg' : (room n : ℝ) ≤ S*L := by simpa only [L, mul_assoc] using hg
  unfold rawArena walshFramedRoom
  push_cast only [Nat.cast_add, Nat.cast_mul, Nat.cast_max, Nat.cast_ofNat, Nat.cast_one]
  have hmax : max ((p.space (addressBits n) : ℝ) + PhysicalWalsh.Odd.volume (addressBits n))
      (room n : ℝ) ≤ (B+S+9696)*L := max_le
    (by linarith only [hr, v, mul_nonneg hS (zero_le_one.trans hL)])
    (by linarith only [hg', mul_nonneg hB (zero_le_one.trans hL), show 0 ≤ L from zero_le_one.trans hL])
  calc
    _ ≤ (B+S+194+(403*9696+1))*L := by linarith only [hmax, v, hnL, hL]
    _ = _ := by simp only [L, mul_assoc]

#print axioms walshFramedClock_sharp
#print axioms walshFramedRoom_space

end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
