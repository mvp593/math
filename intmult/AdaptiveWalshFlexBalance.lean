/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexAxis
import AdaptiveWalshFlexDusk
import OAI.Computability.NearSquareRoot.PhysicalWalshXorWindow

/-! Center the three-slot gate so that both spectators grow exponentially
in the arity even at the lowest positive level. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip PhysicalWalshNode PhysicalWalsh.XorSweep
noncomputable section
variable {a : ℕ}

def origin (ha : 4 ≤ a) : Fin (a+1) := ⟨a/2,by omega⟩
def destination (ha : 4 ≤ a) : Fin (a+1) := ⟨a/2+1,by omega⟩
def spanBits (a : ℕ) (s : Shape) := grow (a+1) (s.level-1)
def highRows (a : ℕ) (s : Shape) := 2^(Nat.clog 2 s.pref + a/2 * spanBits a s)
def lowRows (a : ℕ) (s : Shape) := s.suff * 2^((a-a/2-2) * spanBits a s)

theorem reserves (a : ℕ) (s : Shape) :
    2^(a/2-2) ≤ min (highRows a s) (lowRows a s) := by
  have pos : 0 < spanBits a s := by unfold spanBits grow; positivity
  apply le_min
  · apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact (Nat.sub_le _ _).trans ((Nat.le_mul_of_pos_right _ pos).trans (Nat.le_add_left ..))
  · apply le_trans _ (Nat.le_mul_of_pos_left _ s.suff_pos)
    apply Nat.pow_le_pow_right (by decide : 0 < 2)
    exact le_trans (by omega : a/2-2 ≤ a-a/2-2) (Nat.le_mul_of_pos_right _ pos)

theorem balanced_size (ha : 4 ≤ a) (s : Shape) (hs : 0 < s.level) :
    total (highRows a s) (spanBits a s) (lowRows a s) = extent (a+1) s := by
  have axes : (a+1)*spanBits a s = grow (a+1) s.level := by
    unfold spanBits grow
    rw [Nat.mul_left_comm (a+1) 2,← pow_succ',Nat.sub_add_cancel hs]
  unfold total highRows lowRows extent PhysicalWalshNode.inner
  rw [Nat.mul_comm s.suff,← Nat.mul_assoc,← pow_add,← pow_add,← Nat.mul_assoc,← pow_add,
    Nat.add_assoc, Nat.add_assoc, ← Nat.add_mul, ← Nat.add_mul,
    show a/2+(3+(a-a/2-2)) = a+1 by omega,axes]

theorem distinct (ha : 4 ≤ a) : destination ha ≠ origin ha := by
  intro e
  exact Nat.succ_ne_self (a/2) (congrArg Fin.val e)

theorem center (ha : 4 ≤ a) (s : Shape) (x : Data s) :
    x ∘ directedRead (spanBits a s) (lowRows a s) = xor a (destination ha,origin ha) s x := by
  funext n
  apply congrArg x
  symm
  let L := spanBits a s
  apply xorIndex_directed_shift _ (distinct ha) s ((a-a/2-2)*L) _ _ n
  · change (a-a/2)*L = (a-a/2-2)*L+2*L
    rw [← Nat.add_mul,show a-a/2-2+2 = a-a/2 by omega]
  · change (a-(a/2+1))*L = (a-a/2-2)*L+L
    rw [← Nat.succ_mul,show (a-a/2-2).succ = a-(a/2+1) by omega]

/-- The two routing transpositions are allowed to coincide with the identity. -/
theorem balanced_action (ha : 4 ≤ a) (s : Shape) (x : Data s) (dst src : Fin (a+1)) (ne : dst ≠ src) :
    let j := Equiv.swap src (origin ha) dst
    let step (u v : Fin (a+1)) (y : Data s) := y ∘ swapped (rectangle u v s) (tailCount u v s)
    step src (origin ha) (step j (destination ha)
      (step j (destination ha) (step src (origin ha) x) ∘ directedRead (spanBits a s) (lowRows a s))) =
        xor a (dst,src) s x := by
  dsimp only
  simp only [rectangle_action,center ha]
  exact Route.swap_route dst src _ _ ne (distinct ha) s x

#print axioms balanced_action
#print axioms balanced_size
#print axioms reserves
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
