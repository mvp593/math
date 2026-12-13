/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraTriLoc
import AdaptiveNativeAstraTriFlat

/-! A single uniform native local sign command, input only the three
physical lengths and original flat tape. No gate oracles or callbacks. -/
namespace AdaptiveTape.NativeSite.AstraTri
open OAI.Computability.IntegerMultiplication Code Bits Strip
open AstraMint AstraPivot
noncomputable section

structure Job (A : Type) [Codec A] where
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
  right : Bool
  axis : Axis p k
  x : Fin N → A
  size_le : ∀ j, size (x j) ≤ R

namespace Job
variable {A : Type} [Codec A] (i : Job A)

abbrev before := pre i.right i.axis i.f i.m i.G
abbrev afterCount := post i.right i.axis i.f i.m i.G i.S

theorem dim : i.before * 2^i.f * i.afterCount = i.N := (shape ..).trans i.h

def input := bare i.before (2^i.f) i.afterCount i.x

def output := applySign i.dim i.x

def gate : Gate i.p i.k (2^i.f) i.m := signGate i.right i.axis

theorem free : i.gate.calls = [] := by unfold gate signGate; split <;> rfl

theorem run : Fast (R (A := A)) N input output := by
  apply paid dim _ _ x size_le
  · intro j; have h := j.live; rw [← j.dim] at h; exact (Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h))
  · intro j; have h := j.live; rw [← j.dim] at h; exact Nat.pos_of_mul_pos_left h

theorem read (g : Fin i.G) (s : Fin i.S) (z : Addr i.p i.k (2^i.f) i.m) :
    i.output[(loc i.h g s z).val]? = some (i.x (loc i.h g s (i.gate.step z))) := by
  obtain ⟨u,d,v,ha,hb⟩ := pieces i.h i.right i.axis g s z
  exact applySign_read i.dim _ _ _ u d v ha hb

theorem length : i.output.length = i.N := (bank_length _).trans i.dim

#print axioms run
#print axioms read
#print axioms free
#print axioms length
end Job
end
end AdaptiveTape.NativeSite.AstraTri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
