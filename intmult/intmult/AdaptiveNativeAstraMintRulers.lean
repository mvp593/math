/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintMatrix
import AdaptiveNativeAstraMintSheet

/-! Regenerate the actual cut marks from one six-field ticket. Even the
C*S and P*R unary tape lengths are generated rather than supplied. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalsh
open NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

theorem Fast.more {I X Y : Type} [Codec X] [Codec Y] {x : I → X} {y : I → Y} {R n N : I → ℕ}
    (h : Fast R n x y) (he : ∀ i, n i ≤ N i) : Fast R N x y := by
  obtain ⟨d,H⟩ := h
  have h₁ (i : I) : bill R n d i ≤ bill R N d i := Nat.mul_le_mul_right _ (Nat.succ_le_succ (he i))
  exact ⟨d,H.mono h₁ h₁⟩

namespace Turn

abbrev preCount (v : Turn) := v.P
abbrev tail (v : Turn) := capacity v.m * v.S

private theorem mark {z : Turn → ℕ} (h : Figure regime z) (hz : Cost R n z) :
    Fast R N ticket (fun i => tally (z i)) :=
  (Fast.mint (r := regime) rfl (fun _ => rfl) (Mint.tally h) hz.unary).more (fun v => v.toPage.n_le)

theorem rulers : Rulers R N preCount tail ticket := by
  have fields : regime.Has ticket := Regime.self
  have hm := toNum (spart (spart (fpart fields)))
  have P : Figure regime preCount := ⟨_,fpart (fpart (fpart fields)),fun _ => readBinary _⟩
  have S : Figure regime (fun v => v.S) := ⟨_,spart (fpart (fpart fields)),fun _ => readBinary _⟩
  have hr : Dom regime.scale R := Page.Rdom.map toPage
  have rows := Figure.of_spoken (largeRows hm hr)
  have big := capacityFigure hm hr
  have T : Figure regime tail := big.multiplied S
  have pc : Cost R n preCount := (Cost.vol _ _).mono (fun v =>
    (Nat.le_mul_of_pos_right _ (capacity_pos _)).trans (Nat.le_mul_of_pos_right _ v.post))
  have tc : Cost R n tail := (Cost.vol _ _).mono (fun v => by
    unfold n Page.n tail; rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ v.pre)
  refine ⟨fun v => v.pre,fun _ => Nat.two_pow_pos _,fun v => Nat.mul_pos (capacity_pos _) v.post,
    ?_,mark P pc,mark rows (Cost.small _ (Dom.base _)),mark T tc,
    mark (P.multiplied rows) (pc.factor (Dom.base _))⟩
  intro v; exact (Nat.mul_assoc (v.P*v.R) (capacity v.m) v.S).symm

#print axioms Turn.rulers
end Turn
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
