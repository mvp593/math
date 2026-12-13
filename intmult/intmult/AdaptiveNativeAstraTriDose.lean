/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriFeed
import AdaptiveNativeAstraTriShift

/-! The two earlier-to-later feed primitives at the native record ABI.
The extra operand, `offsets`, is an explicit part of `input`. There is no
assumption that the compact header has already been compiled for free. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code Bits Strip
open AstraMint AstraPivot
noncomputable section

structure Dose (A : Type) [Codec A] where
  p : ℕ
  k : ℕ
  f : ℕ
  m : ℕ
  G : ℕ
  S : ℕ
  N : ℕ
  R : ℕ
  h : Capacity p k f m G S = N
  live : 0 < N
  source : Slot p k m
  axis : Axis p k
  coeff : ZMod (2^f)
  x : Fin N → A
  size_le : ∀ j, size (x j) ≤ R

namespace Dose
variable {A : Type} [Codec A] (i : Dose A)

abbrev before := pre true i.axis i.f i.m i.G
abbrev afterCount := post true i.axis i.f i.m i.G i.S

theorem dim : i.before * 2^i.f * i.afterCount = i.N := (shape ..).trans i.h

def controls := amount i.G i.source i.axis i.coeff

def input := (bare i.before (2^i.f) i.afterCount i.x,offsets i.controls)

def output := applyShift i.dim i.x i.controls

def gate : Gate i.p i.k (2^i.f) i.m := inject i.source i.axis i.coeff

theorem free : i.gate.calls = [] := by unfold gate inject; split <;> rfl

theorem run : Fast (R (A := A)) N input output := by
  apply paidShift dim _ _ x size_le controls
  · intro j; have h := j.live; rw [← j.dim] at h; exact (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h))
  · intro j; have h := j.live; rw [← j.dim] at h; exact Nat.pos_of_mul_pos_left h

theorem read (g : Fin i.G) (s : Fin i.S) (z : Addr i.p i.k (2^i.f) i.m) :
    i.output[(loc i.h g s z).val]? = some (i.x (loc i.h g s (i.gate.step z))) := by
  obtain ⟨u,d,v,ha,hb⟩ := feedPieces i.h i.source i.axis i.coeff g s z
  exact applyShift_read i.dim _ i.controls _ _ u d v ha hb

theorem length : i.output.length = i.N := (bank_length _).trans i.dim

#print axioms run
#print axioms read
#print axioms free
#print axioms length
end Dose
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
