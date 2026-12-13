/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSwapKey
import OAI.Computability.NearSquareRoot.PhysicalWalshNodeSwapRouter

/-! A uniform rectangle for every transposition, including the identity. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip PhysicalWalshNode XorBits
noncomputable section
variable {a : ℕ}

def extent (A : ℕ) (s : Shape) := 2^(Nat.clog 2 s.pref) * inner A s

def rectangle (i j : Fin (a+1)) (s : Shape) : Grid :=
  if i = j then ⟨Nat.clog 2 s.pref + grow (a+1) s.level,0,0⟩ else SlotSwap.geometry 1 i j s 0

def tailCount (i j : Fin (a+1)) (s : Shape) :=
  if i = j then s.suff else SlotSwap.stride i j s 0

theorem tail_pos (i j : Fin (a+1)) (s : Shape) : 0 < tailCount i j s := by
  unfold tailCount
  split
  · exact s.suff_pos
  · exact Nat.mul_pos (Nat.two_pow_pos _) s.suff_pos

theorem rectangle_size (i j : Fin (a+1)) (s : Shape) (hs : 0 < s.level) :
    (rectangle i j s).grid.count * tailCount i j s = extent (a+1) s := by
  by_cases h : i = j
  · rw [SlotSwap.geometry_count]
    simp only [rectangle,tailCount,h,↓reduceIte,extent,PhysicalWalshNode.inner,Nat.add_zero,pow_add,mul_assoc]
  · rw [rectangle,tailCount,ite_eq_right h,ite_eq_right h,SlotSwap.volume_eq i j h s hs 0 (Nat.zero_le _)]
    simp only [extent,groups,Nat.div_one,max_eq_right (show 1 ≤ s.pref from s.pref_pos)]

private theorem lower (i j : Fin (a+1)) (ji : j < i) (s : Shape) :
    swapped (SlotSwap.geometry 1 i j s 0) (SlotSwap.stride i j s 0) = Route.key s (Route.axes (Equiv.swap i j)) := by
  funext n
  let L := grow (a+1) (s.level-1)
  have apart := Route.apart_of_gt ji L
  rw [Route.key_swap i j (ne_of_gt ji) s n apart, ← SwapWord.rectangular _ _ _ _ _ apart]
  have lt : j.val < i.val := ji
  have gap : offset L j - (offset L i + L) = (i.val-j.val-1)*L := by
    unfold offset
    rw [← Nat.succ_mul, ← Nat.sub_mul]
    congr 1; omega
  rw [gap]
  simp only [swapped,SlotSwap.geometry,SlotSwap.stride,SlotSwap.trailBits,
    max_eq_left lt.le,min_eq_right lt.le,Nat.add_zero,Nat.sub_zero,Nat.add_sub_cancel,offset,
    ElementarySchedule.slotWidth,L]

theorem rectangle_action (i j : Fin (a+1)) (s : Shape) (x : Data s) :
    x ∘ swapped (rectangle i j s) (tailCount i j s) = Route.axisSwap i j s x := by
  rcases lt_trichotomy j i with h|h|h
  · rw [rectangle,tailCount,ite_eq_right (ne_of_gt h),ite_eq_right (ne_of_gt h),lower i j h]; rfl
  · subst j
    rw [Route.axisSwap_self]
    funext n
    simp [rectangle,tailCount,swapped,SwapOrdinal.source,SwapOrdinal.rank,Nat.mod_one,Nat.div_add_mod']
  · rw [rectangle,tailCount,ite_eq_right (ne_of_lt h),ite_eq_right (ne_of_lt h)]
    have eq : SlotSwap.geometry 1 i j s 0 = SlotSwap.geometry 1 j i s 0 := by
      simp only [SlotSwap.geometry,min_comm i.val j.val,max_comm i.val j.val]
    have et : SlotSwap.stride i j s 0 = SlotSwap.stride j i s 0 := by
      simp only [SlotSwap.stride,SlotSwap.trailBits,max_comm i.val j.val]
    rw [eq,et,lower j i h,Equiv.swap_comm]; rfl

#print axioms rectangle_action
#print axioms rectangle_size
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
