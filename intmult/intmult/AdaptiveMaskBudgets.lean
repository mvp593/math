/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveControlledMask
import OAI.Computability.NearSquareRoot.FixedCandidateCRTKernelCases
import OAI.Computability.NearSquareRoot.SynchronizedPermutationSweepEffectiveChoice

/-! The adaptive mask budget on the CRT directory's emitted sites. -/

namespace AdaptiveTape.MultiplierWorkDraft

open Filter Asymptotics
open OAI.Computability.IntegerMultiplication Code Strip Packed Loom
open OAI.Computability.NearSquareRoot Controlled InterchangeROMBinary Space
open FixedCandidate DigitPacking FixedPoint SynchronizedPermutationBudget

theorem InterchangeProgram.rectangleInflation_pos (p : InterchangeProgram) (k : ℕ) :
    0 < p.rectangleInflation k := by
  unfold InterchangeProgram.rectangleInflation
  have h := (Real.exp_pos _).trans_le (Nat.le_ceil
    (Real.exp (p.packetTimeConstant * adaptiveSharpTargetPenalty (Real.log (2 + k)))))
  exact_mod_cast h

theorem InterchangeProgram.rectangleInflation_mono (p : InterchangeProgram) :
    Monotone p.rectangleInflation := by
  intro h k hk
  have hh : 0 ≤ Real.log (2 + (h : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) h])
  have hlog : Real.log (2 + (h : ℝ)) ≤ Real.log (2 + (k : ℝ)) :=
    Real.log_le_log (by positivity) (by exact_mod_cast Nat.add_le_add_left hk 2)
  have hs : 0 ≤ Real.log (2 + Real.log (2 + (h : ℝ))) := Real.log_nonneg (by linarith)
  have hlog₂ : Real.log (2 + Real.log (2 + (h : ℝ))) ≤
      Real.log (2 + Real.log (2 + (k : ℝ))) :=
    Real.log_le_log (by linarith) (by linarith)
  apply Nat.ceil_mono
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ p.packetTimeConstant_pos.le
  unfold adaptiveSharpTargetPenalty
  exact mul_le_mul (Real.rpow_le_rpow hh hlog (by norm_num))
    (Real.rpow_le_rpow hs hlog₂ (by norm_num)) (Real.rpow_nonneg hs _)
    (Real.rpow_nonneg (hh.trans hlog) _)

/-- The integer allowance loses at most a constant in the sharp clock. -/
theorem InterchangeProgram.rectangleInflation_le_exp (p : InterchangeProgram) (k : ℕ) :
    (p.rectangleInflation k : ℝ) ≤
      2 * Real.exp (p.packetTimeConstant * adaptiveSharpTargetPenalty (Real.log (2 + k))) := by
  let z := Real.log (2 + (k : ℝ))
  have hz : 0 ≤ z := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hlog : 0 ≤ Real.log (2+z) := Real.log_nonneg (by linarith)
  have hpen : 0 ≤ adaptiveSharpTargetPenalty z :=
    mul_nonneg (Real.rpow_nonneg hz _) (Real.rpow_nonneg hlog _)
  let a := Real.exp (p.packetTimeConstant * adaptiveSharpTargetPenalty z)
  have ha : 1 ≤ a := Real.one_le_exp (mul_nonneg p.packetTimeConstant_pos.le hpen)
  change (⌈a⌉₊ : ℝ) ≤ 2*a
  exact (Nat.ceil_lt_add_one (by positivity : 0 ≤ a)).le.trans (by linarith)

/-- The same allowance in the arena is eventually smaller than any
positive power of the address width. -/
theorem InterchangeProgram.rectangleInflation_subpower (p : InterchangeProgram)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (p.rectangleInflation k : ℝ) ≤ 2*(2+(k:ℝ))^ε := by
  let x (k : ℕ) := Real.log (2 + (k : ℝ))
  have hx : Tendsto x atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop)
  have hshift : Tendsto (fun k => 2 + x k) atTop atTop :=
    tendsto_atTop_add_const_left _ 2 hx
  have small := (isLittleO_iff.mp (sharpPenalty_isLittleO.const_mul_left p.packetTimeConstant))
    (show 0 < ε/2 by positivity)
  filter_upwards [hshift.eventually small, (tendsto_atTop.1 hx) 2] with k hk h2
  have hx₀ : 0 ≤ x k := by linarith
  have hy : 0 ≤ 2 + x k := by positivity
  have hlog : 0 ≤ Real.log (2 + x k) := Real.log_nonneg (by linarith)
  have hmajor : adaptiveSharpTargetPenalty (x k) ≤ sharpPenalty (2 + x k) := by
    unfold adaptiveSharpTargetPenalty sharpPenalty
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hx₀ (by linarith) (by norm_num))
      (Real.rpow_nonneg hlog _)
  have hpos : 0 ≤ p.packetTimeConstant * sharpPenalty (2 + x k) := by
    unfold sharpPenalty
    exact mul_nonneg p.packetTimeConstant_pos.le (mul_nonneg (Real.rpow_nonneg hy _) (Real.rpow_nonneg hlog _))
  have hbound : p.packetTimeConstant * sharpPenalty (2 + x k) ≤ ε/2*(2 + x k) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hy, abs_of_nonneg hpos] using hk
  have hexp : p.packetTimeConstant * adaptiveSharpTargetPenalty (x k) ≤ ε * x k :=
    (mul_le_mul_of_nonneg_left hmajor p.packetTimeConstant_pos.le).trans
      (hbound.trans (by nlinarith))
  have hbase : 0 < 2 + (k:ℝ) := by positivity
  rw [Real.rpow_def_of_pos hbase, mul_comm (x k) ε]
  exact (p.rectangleInflation_le_exp k).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by positivity))

#print axioms InterchangeProgram.rectangleInflation_subpower

private theorem packedPayloadFits (p : InterchangeProgram) {k h low w : ℕ}
    (width : h ≤ k) (payload : 2*k+8 ≤ w) :
    (2^low*w + 1 + (header h [] [] []).count) * p.rectangleInflation h ≤
      2^low*(w*(2*p.rectangleInflation k)) := by
  have headerSize : (header h [] [] []).count = 2*h+7 := by
    change size ((tally h, ([] : List Tally), ([] : List Tally), ([] : List Tally))) = _
    simp [size_tally, tally_length]
  have headerFits : 1 + (header h [] [] []).count ≤ w := by
    rw [headerSize]
    omega
  calc
    _ ≤ (2^low*w + 2^low*w) * p.rectangleInflation k := by
      apply Nat.mul_le_mul
      · exact (Nat.add_assoc ..).le.trans (Nat.add_le_add_left
          (headerFits.trans (Nat.le_mul_of_pos_left _ (by positivity))) _)
      · exact p.rectangleInflation_mono width
    _ = _ := by ring

/-- Charge the mask's proof allowance to the exact data volume of the CRT batch. -/
noncomputable def InterchangeProgram.crtMaskArena (p : InterchangeProgram) (n : ℕ) : ℕ :=
  CRTBudget.volume n * (2 * p.rectangleInflation (addressBits n))

noncomputable def InterchangeProgram.crtMaskClock (p : InterchangeProgram) (n : ℕ) : ℕ :=
  p.crtMaskArena n * (rowFactor (addressBits n) (1/2) + 1)

open CRTStream CRTKernel in
/-- One threshold covers all selected batches of either direction. The
packed stripe and the rectangle header are charged by the declared arena. -/
theorem InterchangeProgram.crtMasksOnSites (p : InterchangeProgram) (inv : Bool) :
    ∃ K, ∀ {Y : Type} (pick : Y → Site 0 inv), (∀ y, K ≤ (pick y).k) →
      BoundedTask (fun y => p.crtMaskClock (pick y).n) (fun y => p.crtMaskArena (pick y).n)
        (fun y => .fork (send (pick y).actual.seed) (group Site.actual Site.u (placed Site.actual Site.f) (pick y)))
        (group Site.actual Site.u (switched Site.actual Site.f) ∘ pick) := by
  let X := Site 0 inv
  let m (x : X) := x.filmWidth * (2 * p.rectangleInflation x.k)
  have pos (x : X) : 0 < m x := Nat.mul_pos (by dsimp [Site.filmWidth]; positivity) (by
    have := p.rectangleInflation_pos x.k
    omega)
  have len (x : X) : (x.u).count ≤ m x := by
    simp only [Site.u, Series.count_natural, m]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (p.rectangleInflation_pos x.k))
  have width (x : X) : Packed.cap x.actual.b (x.actual.G - 1) 0 ≤ x.k := by
    have h : x.k/16 + 2*((x.actual.b+1)*Controlled.guardWidth x.k) + _ ≤ x.k :=
      x.admission.prepare_fits
    have g : 0 < Controlled.guardWidth x.k := x.admission.guard_pos
    change Packed.cap x.actual.b (Controlled.guardWidth x.k - 1) 0 ≤ x.k
    simp only [Packed.cap, Packed.width, Nat.add_zero,
      Nat.sub_add_cancel (Nat.succ_le_of_lt g)]
    omega
  have fit (x : X) : (2^x.actual.low*x.u.count + 1 +
      (header (Packed.cap x.actual.b (x.actual.G-1) 0) [] [] []).count) *
        p.rectangleInflation (Packed.cap x.actual.b (x.actual.G-1) 0) ≤ 2^x.actual.low*m x := by
    simp only [Site.u, Series.count_natural, m]
    apply packedPayloadFits p (width x)
    simp only [Site.filmWidth, componentBits]
    omega
  obtain ⟨D, run⟩ := p.crtGroupedMask Site.actual Site.u Site.f Site.sizeDom m pos len fit
  obtain ⟨K, low⟩ := eventually_atTop.mp (Controlled.eventually_clog_fits (16*D))
  refine ⟨max K 1, fun {Y} pick large => ?_⟩
  have reserve (y : Y) : payloadBits D (pick y).actual.k ≤ (pick y).actual.low := by
    have lo := low _ ((le_max_left ..).trans (large y))
    rw [Site.actual_k]
    change payloadBits D (pick y).k ≤ (pick y).k/16
    unfold payloadBits
    rw [Nat.mul_assoc] at lo
    omega
  have high (y : Y) : rowFactor (pick y).k (1/2) ≤ 2^(pick y).actual.A := by
    have hr := (pick y).admission.prefix_room
    have hp : payloadBits 2 (pick y).k ≤ (pick y).actual.A := (Nat.le_add_left ..).trans hr
    exact (row_factor_high ((le_max_right ..).trans (large y)) (by norm_num)).trans
      (Nat.pow_le_pow_right (by decide) hp)
  have rate (y : Y) : 2*Spindle.modes
      (fun x : X => Packed.cap x.actual.b (x.actual.G-1) 0) (τ := 1/2) (pick y) ≤ rowFactor (pick y).k (1/2) := by
    simpa only [Spindle.modes, Nat.cast_add, Nat.cast_one] using row_rate (width (pick y)) (by norm_num : 0 ≤ (1/2 : ℝ))
  have run' := run pick (fun y => rowFactor (pick y).k (1/2)) reserve rate high
  have volume (x : X) : 2^(x.actual.high+x.actual.low)*m x = p.crtMaskArena x.n := by
    have hk : x.actual.high+x.actual.low = x.k := x.actual_k
    rw [hk, InterchangeProgram.crtMaskArena, ← x.volume_eq]
    unfold CRTKernel.volume
    rw [x.actual_k]
    simp only [Site.u, Series.count_natural, m]
    exact (Nat.mul_assoc ..).symm
  exact run'.conform (fun y => by dsimp only; rw [volume]; rfl) (fun y => volume (pick y))
    (fun _ => rfl) (fun _ => rfl)

#print axioms InterchangeProgram.crtMasksOnSites

open PhysicalWalsh.GatherProgram in
noncomputable def InterchangeProgram.fourierMaskArena (p : InterchangeProgram) (k : ℕ) : ℕ :=
  nativeVolume k * (2 * p.rectangleInflation k)

noncomputable def InterchangeProgram.fourierMaskClock (p : InterchangeProgram) (k : ℕ) : ℕ :=
  p.fourierMaskArena k * (rowFactor k (1/2) + 1)

open Adic Benes.PackedBatchHeader PassPoint Controlled.PermutationLayout PhysicalWalsh.GatherProgram in
/-- The middle command for the Fourier batch acts on the actual placed
records. Its selector reads the generated descriptor for each prefix. -/
theorem InterchangeProgram.fourierMasksOnInputs (p : InterchangeProgram) :
    ∃ D, ∀ {Y : Type} (pick : Y → PassPoint.Input), (∀ y, D ≤ (pick y).1.D) →
      BoundedTask (fun y => p.fourierMaskClock (pick y).1.k) (fun y => p.fourierMaskArena (pick y).1.k)
        (fun y => .fork (send (pick y).1.descriptor) (cloth charts grain placedPayload (pick y)))
        (fun y => cloth charts grain switchedPayload (pick y)) := by
  let point (s : PassPoint.Input) := s.1
  let r := regime point
  let A s := (point s).high
  let H s := guardWidth (point s).k-1
  let i s := (point s).count
  let B s := (point s).suffix
  let ctrl s := (point s).placement.flag
  let m s := (grain s).count * (2 * p.rectangleInflation (point s).k)
  have supplied : r.Has (fun s =>
      ((tally (point s).k, tally (A s), tally (H s), tally (i s), tally (B s)),
        (point s).descriptor.2) : PassPoint.Input → PlacedHeader) := by
    convert available point using 1
    funext s
    exact (congrArg (fun y : PlacedHeader => (y.1,(point s).descriptor.2)) (geometry (point s))).symm
  obtain ⟨_, hA, _, _, hB, hc, shape, _⟩ := geometryHas (fun s => (point s).k) A H i B
    (fun s => (point s).descriptor.2) supplied
  have pos (s : PassPoint.Input) : 0 < m s :=
    Nat.mul_pos (by simp [grain]) (Nat.mul_pos (by decide) (p.rectangleInflation_pos _))
  have len (s : PassPoint.Input) : (grain s).count ≤ m s :=
    Nat.le_mul_of_pos_right _ (Nat.mul_pos (by decide) (p.rectangleInflation_pos _))
  have fit (s : PassPoint.Input) :
      (2^(B s)*(grain s).count + 1 + (header (cap (i s) (H s) 0) [] [] []).count) *
        p.rectangleInflation (cap (i s) (H s) 0) ≤ 2^(B s)*m s := by
    have split : A s + cap (i s) (H s) 0 + cap (i s) (H s) 0 + B s = (point s).k :=
      (point s).placement.width
    apply packedPayloadFits p (k := (point s).k) (by omega)
    simp only [grain, Series.count_natural, componentBits]
    change 2*s.1.k+8 ≤ 2*(96*s.1.k+4+1)
    omega
  obtain ⟨D, run⟩ := p.nativeReservedMask A H i B m hA hB grain ctrl hc shape
    (fun s => (point s).sparse) (flagHas point hA) pos len fit placedPayload
  refine ⟨D, fun {Y} pick low => ?_⟩
  have vol (s : PassPoint.Input) : 2^(point s).nativeWidth * m s = p.fourierMaskArena (point s).k := by
    rw [(point s).placement.width, InterchangeProgram.fourierMaskArena, nativeVolume]
    simp only [grain, Series.count_natural, m]
    exact (Nat.mul_assoc ..).symm
  have mask := run (P := Unit) (fun _ => pick) (fun _ y => (pick y).1.k)
    (fun _ y => rowFactor (pick y).1.k (1/2)) (fun _ y => p.fourierMaskArena (pick y).1.k)
    (fun _ _ => le_rfl) (fun _ y => Nat.mul_le_mul_right _ (low y))
    (fun _ y => (pick y).1.rate (by norm_num) (by norm_num))
    (fun _ y => (pick y).1.factor_high (by norm_num) (by norm_num))
    (fun _ y => (vol (pick y)).le)
  obtain ⟨c, _, _, _, proof⟩ := mask
  exact (proof ()).2.task.conform (fun y => by
    change 2^(point (pick y)).nativeWidth * m (pick y) * (rowFactor (pick y).1.k (1/2)+1) = _
    rw [vol]
    rfl)
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

#print axioms InterchangeProgram.fourierMasksOnInputs

end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
