/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeGatherVolume
import AdaptiveNativeStrideGather

/-! # Native gather volume closure: full output ≤ C · packet volume

Existing exact count (`AdaptiveNativeGatherVolume.forwardLabels_size_le`):

  size (forwardLabels p b ctl)
    ≤ q * (P*u*(2*w+2) + (2*P + 2*u + 6)) + 1

with `q = ctl.1.length`, `u = ctl.2.1.length`, `P = prefixCount p`,
`w = p.w`. Its arena-linear form leaves the per-label header charge
`q*(2*P + 2*u + 6)` outside the arena term. This file absorbs it into
`AdaptivePacketDirect.volume p = rows.count*(w+1) + description.count`,
where `rows.count = P * W`, `W = liveWidthStock p b`
(`stock_count_factor`), so `V ≥ P*W*(w+1)`.

Absorption on the production positive stage (`labelFullControls i`,
`i : RectStageInput`, `0 < i.fragment`): conformance from
`labelFullControls_conform`; `0 < u = J*S0` from stage positivity
(`shiftsPositive`, `clocksPositive`) and `tailCount_pos`; `0 < P` from
packet admissibility; `0 < W` from `liveWidthStock_pos`; cover
`q*u ≤ 2*W` from conformance. Then, with `q ≤ q*u` (from `u ≥ 1`):

* payload: `q*P*u*(2w+2) ≤ P*(2W)*(2w+2) = 4*(P*W*(w+1)) ≤ 4V`;
* `q*(2P) = 2*(P*q) ≤ 2*(P*(q*u)) ≤ 2*(P*2W) = 4*(P*W) ≤ 4V`;
* `q*(2u) = 2*(q*u) ≤ 4W ≤ 4V`;
* `q*6 ≤ (q*u)*6 ≤ 12W ≤ 12V`.

Total `size ≤ 24*V + 1 ≤ 24*(V+1)`, uniform constant `C = 24`.
No extra factor in `q`, `u` or `P` is missing: `q ≤ q*u` turns every
header term into a cover term. No new layout, axioms or `sorry`. -/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeGatherVolumeClosure

open AdaptiveTape
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeGatherVolume
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

noncomputable section

variable {cutoff parameter : ℕ}

/-- `P = prefixCount p > 0` for every packet (`P = room p.P`,
admissible tape; same proof as in `flatRows_length_ne_zero`). -/
theorem prefixCount_pos (p : Packet) : 0 < prefixCount p := by
  unfold prefixCount
  rw [OAI.Computability.IntegerMultiplication.Strip.Dims.space]
  exact room_pos_of_admissible p p.P (fun d hd =>
    (p.admissible d (by simp [hd])).1)

/-- `q ≤ q*u` from `u > 0` (`u ≥ 1`): the derivation the task asks for. -/
theorem le_mul_of_u_pos {q u : ℕ} (hu : 0 < u) : q ≤ q * u :=
  Nat.le_mul_of_pos_right q hu

/-- Production positivity of `u = J*S0` for `labelFullControls i`. -/
theorem production_u_pos (i : RectStageInput cutoff parameter) :
    0 < (labelFullControls i).2.1.length := by
  rw [labelFullControls_eq]
  simp only [tally_length]
  exact Nat.mul_pos (Nat.mul_pos i.shiftsPositive i.clocksPositive)
    (tailCount_pos i.packet.1 i.fragment)

/-- **Full output ≤ 24·(V+1), generic conforming form.** -/
theorem forwardLabels_size_volume_le (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (hpos : LeadingFragment p b)
    (ctl : ForwardControls) (hconf : ControlsConform p b ctl)
    (hz : ctl.2.2.1.length = p.w) (hu : 0 < ctl.2.1.length) :
    size (forwardLabels p b ctl) ≤
      24 * (AdaptivePacketDirect.volume p + 1) := by
  obtain ⟨hP, hw, hwT, hPT, hfit, hcover⟩ := hconf
  set q := ctl.1.length with hq
  set u := ctl.2.1.length with hudef
  set P := prefixCount p with hPdef
  set W := liveWidthStock p b with hWdef
  set w := p.w with hwdef
  have hPpos : 0 < P := prefixCount_pos p
  have hWpos : 0 < W := liveWidthStock_pos p b hpos
  have hwpos : 0 < w + 1 := Nat.succ_pos w
  have hVge : P * W * (w + 1) ≤ AdaptivePacketDirect.volume p := by
    have hvol : AdaptivePacketDirect.volume p =
        p.rows.count * (p.w + 1) + p.description.count := rfl
    rw [hvol, stock_count_factor p b hb]
    have heq : P * W * (w + 1) = (P * W) * (p.w + 1) := by ring
    rw [heq]
    exact Nat.le_add_right _ _
  have hPWV : P * W ≤ AdaptivePacketDirect.volume p :=
    (Nat.le_mul_of_pos_right (P * W) hwpos).trans hVge
  have hWV : W ≤ AdaptivePacketDirect.volume p :=
    (Nat.le_mul_of_pos_left W hPpos).trans hPWV
  have hqu : q ≤ q * u := Nat.le_mul_of_pos_right q hu
  have hpay : q * (P * u * (2 * w + 2)) ≤ 4 * AdaptivePacketDirect.volume p := by
    calc q * (P * u * (2 * w + 2)) = P * (q * u) * (2 * w + 2) := by ring
      _ ≤ P * (2 * W) * (2 * w + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hcover)
      _ = 4 * (P * W * (w + 1)) := by ring
      _ ≤ 4 * AdaptivePacketDirect.volume p := Nat.mul_le_mul_left 4 hVge
  have hhP : q * (2 * P) ≤ 4 * AdaptivePacketDirect.volume p := by
    calc q * (2 * P) = 2 * (P * q) := by ring
      _ ≤ 2 * (P * (q * u)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hqu)
      _ ≤ 2 * (P * (2 * W)) :=
          Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hcover)
      _ = 4 * (P * W) := by ring
      _ ≤ 4 * AdaptivePacketDirect.volume p := Nat.mul_le_mul_left 4 hPWV
  have hhu : q * (2 * u) ≤ 4 * AdaptivePacketDirect.volume p := by
    calc q * (2 * u) = 2 * (q * u) := by ring
      _ ≤ 2 * (2 * W) := Nat.mul_le_mul_left 2 hcover
      _ = 4 * W := by ring
      _ ≤ 4 * AdaptivePacketDirect.volume p := Nat.mul_le_mul_left 4 hWV
  have hh6 : q * 6 ≤ 12 * AdaptivePacketDirect.volume p := by
    calc q * 6 ≤ (q * u) * 6 := Nat.mul_le_mul_right 6 hqu
      _ ≤ (2 * W) * 6 := Nat.mul_le_mul_right 6 hcover
      _ = 12 * W := by ring
      _ ≤ 12 * AdaptivePacketDirect.volume p := Nat.mul_le_mul_left 12 hWV
  have htot := forwardLabels_size_le p b hb ctl ⟨hP, hw, hwT, hPT, hfit, hcover⟩ hz
  rw [← hq, ← hudef, ← hPdef, ← hwdef] at htot
  have hsplit : q * (P * u * (2 * w + 2) + (2 * P + 2 * u + 6)) =
      q * (P * u * (2 * w + 2)) + q * (2 * P) + q * (2 * u) + q * 6 := by ring
  rw [hsplit] at htot
  omega

/-- **Production positive stage: full output bank size ≤ 24·(V+1).**
For `j : StrideStage cutoff parameter` (a `RectStageInput` with
`0 < fragment`), the output of the checked command
`stride_gather_bounded` — `send (forwardLabels p b (labelFullControls i))`,
i.e. `strideLabels j` — has coded size at most
`24 * (AdaptivePacketDirect.volume p + 1)`, `p = j.1.packet.1`. -/
theorem strideLabels_size_volume_le (j : StrideStage cutoff parameter) :
    size (strideLabels j) ≤
      24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  have hz : (labelFullControls j.1).2.2.1.length = j.1.packet.1.w := by
    rw [labelFullControls_eq]
    simp [tally_length]
  exact forwardLabels_size_volume_le j.1.packet.1 j.1.fragment
    j.1.fragmentFits ⟨j.2, j.1.fragmentFits⟩ (labelFullControls j.1)
    (labelFullControls_conform j.1) hz (production_u_pos j.1)

/-- The intermediate accumulated gather bank (the peak materialized
intermediate of the §8 gather, dominated by the final label output in
`gatherBank_size_le`) obeys the same `24·(V+1)` bound on the
production positive stage. -/
theorem strideGatherBank_size_volume_le (j : StrideStage cutoff parameter) :
    size ((runStages gatherFragmentIntervalStage
        (fragmentOffsets (forwardInput j.1.packet.1 j.1.fragment
            (labelFullControls j.1)).1
          (forwardInput j.1.packet.1 j.1.fragment
            (labelFullControls j.1)).2.2.1.1)
        (forwardInput j.1.packet.1 j.1.fragment
          (labelFullControls j.1)).2).2.2) ≤
      24 * (AdaptivePacketDirect.volume j.1.packet.1 + 1) := by
  have hz : (labelFullControls j.1).2.2.1.length = j.1.packet.1.w := by
    rw [labelFullControls_eq]
    simp [tally_length]
  have hbank := gatherBank_size_le j.1.packet.1 j.1.fragment
    j.1.fragmentFits (labelFullControls j.1) (labelFullControls_conform j.1) hz
  have hlabels := forwardLabels_size_volume_le j.1.packet.1 j.1.fragment
    j.1.fragmentFits ⟨j.2, j.1.fragmentFits⟩ (labelFullControls j.1)
    (labelFullControls_conform j.1) hz (production_u_pos j.1)
  -- `hbank` bounds the bank by headers + arena; re-derive via the
  -- cleaner route: the bank size equals the label bank size minus
  -- headers (`orderedFlatFragmentBank_size`), hence ≤ label output.
  have heq := orderedFlatFragmentBank_size ((labelFullControls j.1).2.2.2.1,
      (labelFullControls j.1).2.1)
    ((runStages gatherFragmentIntervalStage
        (fragmentOffsets (forwardInput j.1.packet.1 j.1.fragment
            (labelFullControls j.1)).1
          (forwardInput j.1.packet.1 j.1.fragment
            (labelFullControls j.1)).2.2.1.1)
        (forwardInput j.1.packet.1 j.1.fragment
          (labelFullControls j.1)).2).2.2)
  have hdef : forwardLabels j.1.packet.1 j.1.fragment (labelFullControls j.1) =
      orderedFlatFragmentBank ((labelFullControls j.1).2.2.2.1,
          (labelFullControls j.1).2.1)
        ((runStages gatherFragmentIntervalStage
            (fragmentOffsets (forwardInput j.1.packet.1 j.1.fragment
                (labelFullControls j.1)).1
              (forwardInput j.1.packet.1 j.1.fragment
                (labelFullControls j.1)).2.2.1.1)
            (forwardInput j.1.packet.1 j.1.fragment
              (labelFullControls j.1)).2).2.2) := rfl
  rw [hdef, heq] at hlabels
  omega

open AdaptiveTape.NativePacketSignedStage

/-- The three actual gather outputs are simultaneously live at the input to
`selectJoinInput`. Charge their sum, not their maximum; the modulus, pivot,
and runtime label bytes remain a separately charged spectator. -/
def selectorWork (x : RectSignedJob cutoff parameter) : ℕ :=
  size x.1 + 24 * ((AdaptivePacketDirect.volume x.2.1.1.packet.1 + 1) +
    (AdaptivePacketDirect.volume x.2.2.1.1.packet.1 + 1) +
    (AdaptivePacketDirect.volume x.2.2.2.1.packet.1 + 1)) + 3

theorem strideLabelBank_size_le (x : RectSignedJob cutoff parameter) :
    size (strideLabelBank x) ≤ selectorWork x := by
  have h₁ := strideLabels_size_volume_le x.2.1
  have h₂ := strideLabels_size_volume_le x.2.2.1
  have h₃ := strideLabels_size_volume_le x.2.2.2
  simp only [strideLabelBank, selectorWork, size_prod] at ⊢
  omega

/-- Arena-linear clock and bounded room for the actual selector used by
`strideSigned_bounded`, with the incoming control bytes charged explicitly.
This does not bound the gather traversal or the subsequent field work. -/
theorem strideSelectJoinInput_bounded :
    BoundedTask (selectorWork (cutoff := cutoff) (parameter := parameter))
      (fun x => 2 * selectorWork x)
      (fun x => send (strideLabelBank x))
      (fun x => send (selectJoinInput (strideLabelBank x))) := by
  have hp : Computes size selectJoinInput := selectJoinInput_easy
  refine ((BoundedTask.of_time hp).on strideLabelBank).mono strideLabelBank_size_le ?_
  intro x
  change size (strideLabelBank x) + size (strideLabelBank x) ≤ 2 * selectorWork x
  have h := strideLabelBank_size_le x
  omega

open AdaptiveTape.NativeLiveSignedJoin (signedJoin)
open AdaptiveTape.NativeLabelPrepLinear (signedJoin_linearPrep_bounded)

/-- The actual three-packet signed command with the selector's live volume
charged explicitly in both clocks. The gather and field-join clocks are
left as separate obligations. -/
theorem strideSigned_with_selectorWork :
    ∃ (tg sg tj sj : RectSignedJob cutoff parameter → ℕ),
      BoundedTask tg sg strideSignedInput (fun x => send (strideLabelBank x)) ∧
      BoundedTask tj sj (fun x => send (selectJoinInput (strideLabelBank x)))
        (fun x => send (signedJoin (selectJoinInput (strideLabelBank x)))) ∧
      BoundedTask (fun x => (tg x + selectorWork x) + tj x)
        (fun x => max (max (sg x) (2 * selectorWork x)) (sj x)) strideSignedInput
        (fun x => send (signedJoin (selectJoinInput (strideLabelBank x)))) := by
  obtain ⟨_, _, hg⟩ := strideLabelBank_bounded (cutoff := cutoff) (parameter := parameter)
  obtain ⟨_, _, _, _, hj⟩ := signedJoin_linearPrep_bounded
  have hjoin := hj.on (selectJoinInput ∘ strideLabelBank (cutoff := cutoff) (parameter := parameter))
  exact ⟨_, _, _, _, hg, hjoin, (hg.compose strideSelectJoinInput_bounded).compose hjoin⟩

end

end AdaptiveTape.NativeGatherVolumeClosure
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
