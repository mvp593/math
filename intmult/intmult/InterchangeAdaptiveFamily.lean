/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeFramePinned

/-! Per-width existence of a pinned frame at the adaptive arity. This composes
with `boundedTask_of_stageKernel`; the remaining machine-level issue is making
the selected witnesses effective as width-dependent finite data. -/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace AdaptiveTape

open NearSquareRoot.Interchange
open NearSquareRoot.Interchange.StageKernel
open IntegerMultiplication.Code IntegerMultiplication.Loom
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request Space

/-- For every adaptive arity above the configured threshold, the pinned
Hamming selector supplies an actual predictor/repair kernel, chart atlas,
prime radix, and chart frame at that same arity. The returned budget is the
one consumed by the concrete node ledger. -/
theorem exists_adaptive_stage_at_arity {parameter : ℕ} {α γ : ℝ}
    (hγ : 1 / 2 < γ) (hγα : γ < α) (threshold : ℕ) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∃ cutoff : ℕ,
      letI : Fact p.Prime := hp
      ∀ width : ℕ, cutoff ≤ _root_.AdaptiveTape.interchangeArity parameter width →
        ∃ k : ℕ,
          ∃ K : StageKernel p k (_root_.AdaptiveTape.interchangeArity parameter width),
          ∃ atlas : RectangleAtlas (nodeRectangles p k) (hammingReserve p k),
          ∃ b : ℕ, b.Prime ∧ threshold < b ∧ width < b ∧
            bankWidth p k (_root_.AdaptiveTape.interchangeArity parameter width) < b ∧
            Nonempty (RectangleAtlas.Frame atlas
              (_root_.AdaptiveTape.interchangeArity parameter width) b) ∧
            ((↑(K.calls atlas * BatchRows.groups b
                (bankWidth p k (_root_.AdaptiveTape.interchangeArity parameter width))) : ℝ) / b +
              2 * hammingReserve p k) <
                (_root_.AdaptiveTape.interchangeArity parameter width : ℝ) ^ α := by
  obtain ⟨p, hp, hpOdd, eventual⟩ := Interchange.exists_configured_batch hγ hγα
  letI : Fact p.Prime := hp
  obtain ⟨cutoff, large⟩ := Filter.eventually_atTop.mp eventual
  refine ⟨p, hp, hpOdd, cutoff, ?_⟩
  intro width hw
  let m := _root_.AdaptiveTape.interchangeArity parameter width
  have configured := large m (by simpa [m] using hw)
  obtain ⟨k, K, atlas, chooseRadix⟩ := configured
  obtain ⟨b, hb, hbWidth, _code, _codeFacts, frame, _cheap, budget⟩ :=
    chooseRadix (max threshold width) ∅
  refine ⟨k, K, atlas, b, hb, ?_, ?_, ?_, frame, ?_⟩
  · exact lt_of_le_of_lt
      (le_trans (le_max_left threshold width) (le_max_left (max threshold width) _)) hbWidth
  · exact lt_of_le_of_lt
      (le_trans (le_max_right threshold width) (le_max_left (max threshold width) _)) hbWidth
  · exact lt_of_le_of_lt (le_max_right (max threshold width) _) hbWidth
  · simpa [m, bankWidth] using budget

/-- The per-arity selector applies to every sufficiently large width. The
cutoff is explicit from its arity threshold and the integer square-root
schedule; witness choice remains existential. -/
theorem exists_adaptive_stage_eventually {parameter : ℕ} {α γ : ℝ}
    (hγ : 1 / 2 < γ) (hγα : γ < α) (threshold : ℕ) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∃ widthCutoff : ℕ,
      letI : Fact p.Prime := hp
      ∀ width : ℕ, widthCutoff ≤ width →
        ∃ k : ℕ,
          ∃ K : StageKernel p k (_root_.AdaptiveTape.interchangeArity parameter width),
          ∃ atlas : RectangleAtlas (nodeRectangles p k) (hammingReserve p k),
          ∃ b : ℕ, b.Prime ∧ threshold < b ∧ width < b ∧
            bankWidth p k (_root_.AdaptiveTape.interchangeArity parameter width) < b ∧
            Nonempty (RectangleAtlas.Frame atlas
              (_root_.AdaptiveTape.interchangeArity parameter width) b) ∧
            ((↑(K.calls atlas * BatchRows.groups b
                (bankWidth p k (_root_.AdaptiveTape.interchangeArity parameter width))) : ℝ) / b +
              2 * hammingReserve p k) <
                (_root_.AdaptiveTape.interchangeArity parameter width : ℝ) ^ α := by
  obtain ⟨p, hp, hpOdd, cutoff, family⟩ := exists_adaptive_stage_at_arity hγ hγα threshold
  letI : Fact p.Prime := hp
  refine ⟨p, hp, hpOdd, 2 ^ ((2 ^ parameter * Nat.clog 2 cutoff) ^ 2), ?_⟩
  intro width hw
  have hm : cutoff ≤ _root_.AdaptiveTape.interchangeArity parameter width :=
    _root_.AdaptiveTape.interchangeArity_ge_of_width_ge hw
  exact family width hm

/-- For every sufficiently large width, the selected adaptive arity has an
actual bounded recursive task on packed inputs. This is an extensional
per-width existence theorem; it does not assert that the selected stage data
are computably generated from the width. -/
theorem exists_adaptive_boundedTask_eventually {parameter : ℕ} {α γ : ℝ}
    (hγ : 1 / 2 < γ) (hγα : γ < α) (hα : 0 ≤ α) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∃ widthCutoff : ℕ,
      letI : Fact p.Prime := hp
      ∀ width : ℕ, widthCutoff ≤ width →
        ∀ digit : ZMod p → Tree, Function.Injective digit →
          ∃ b : ℕ, ∃ hb : b.Prime, ∃ d : ℕ, Space.BoundedTask
            (fun q : ThickRequest (Packed digit) d =>
              ⌈(q.val.recordVolume : ℝ) * (q.val.width : ℝ) ^ α⌉₊)
            (fun q => q.val.recordVolume)
            (fun q => (Request.job b).issue q.val)
            (fun q => (Request.job b).reply q.val) := by
  obtain ⟨p, hp, hpOdd, cutoff, family⟩ :=
    exists_adaptive_stage_eventually (parameter:=parameter) hγ hγα 0
  letI : Fact p.Prime := hp
  refine ⟨p, hp, hpOdd, cutoff, ?_⟩
  intro width hw digit hdigit
  obtain ⟨k, K, atlas, b, hb, _, hbw, hbank, frames, budget⟩ := family width hw
  obtain ⟨frame⟩ := frames
  let m := _root_.AdaptiveTape.interchangeArity parameter width
  have hpow : 1 ≤ 2 ^ _root_.AdaptiveTape.interchangeExponent parameter width :=
    Nat.two_pow_pos _
  have hm : 2 ≤ m := by dsimp [m, _root_.AdaptiveTape.interchangeArity]; omega
  have hα' : 0 ≤ α := hα
  haveI : NeZero b := ⟨hb.ne_zero⟩
  have task := boundedTask_of_stageKernel K atlas frame digit hdigit hm hbank α hα' budget
  exact ⟨b, hb, task⟩

end AdaptiveTape
end NearSquareRoot
end Computability
end OAI

#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.exists_adaptive_stage_at_arity
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.exists_adaptive_stage_eventually
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.exists_adaptive_boundedTask_eventually
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
