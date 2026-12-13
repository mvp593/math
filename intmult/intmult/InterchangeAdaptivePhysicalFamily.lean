/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeAdaptiveFamily
import AdaptiveInterchangeWalshCodec

/-! A concrete width-indexed bridge from the exact adaptive arity selector to
the pinned binary rectangle ABI. This is the pointwise seam needed before a
single effective dispatcher can be built. -/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace AdaptiveTape

open NearSquareRoot.Interchange
open NearSquareRoot.Interchange.StageKernel
open NearSquareRoot.InterchangeAddress.Request
open NearSquareRoot.InterchangeROMBinary
open IntegerMultiplication

/-- At every sufficiently large width, instantiate the pinned fixed-template
compiler at the exact integer-selected arity. The returned command is a
physical binary rectangle with the same exponent used in its ROM certificate.
The prime and arity are uniform in the width family; the chart/radix witness
may vary with width. -/
theorem exists_adaptive_physical_rectangle (j : ℕ) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∃ cutoff : ℕ,
      letI : Fact p.Prime := hp
      ∀ width : ℕ, cutoff ≤ width →
        ∃ b degree D native physical,
          b.Prime ∧ width < b ∧ Net.Shuttle.base ≤ b ∧
          Selected.Native b p degree (Generator.targetExponent j) native ∧
          RectPhysical physical (Generator.targetExponent j) D := by
  let α := Generator.targetExponent j
  let γ := (1/2 + α)/2
  have hα : 1/2 < α := by
    dsimp [α, Generator.targetExponent]
    have hj : (0:ℝ)<(j:ℝ)+2 := by positivity
    linarith [div_pos (show (0:ℝ)<1 by norm_num) hj]
  have hγ : 1/2 < γ := by dsimp [γ]; linarith
  have hγα : γ < α := by dsimp [γ]; linarith
  obtain ⟨p,hp,hpOdd,cutoff,stages⟩ :=
    exists_adaptive_stage_eventually (parameter:=80) (α:=α) (γ:=γ)
      hγ hγα Net.Shuttle.base
  letI : Fact p.Prime := hp
  refine ⟨p,hp,hpOdd,cutoff,?_⟩
  intro width hwidth
  obtain ⟨k,K,atlas,b,hb,hthreshold,hwidthb,hbank,frames,budget⟩ := stages width hwidth
  have hm : 2 ≤ AdaptiveTape.interchangeArity 80 width := by
    dsimp [AdaptiveTape.interchangeArity]
    have hpw : 1 ≤ 2 ^ AdaptiveTape.interchangeExponent 80 width :=
      Nat.one_le_pow _ 2 (by decide)
    omega
  haveI : NeZero b := ⟨hb.ne_zero⟩
  obtain ⟨frame⟩ := frames
  obtain ⟨degree,D,native,physical,hnative,hphysical⟩ :=
    stageKernel_rectPhysical K atlas frame hm hbank (by omega) α (by
      dsimp [α,Generator.targetExponent]
      positivity) budget
  exact ⟨b,degree,D,native,physical,hb,hwidthb,(by omega),hnative,hphysical⟩

end AdaptiveTape
end NearSquareRoot
end Computability
end OAI
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
