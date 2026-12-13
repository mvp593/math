/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTie
import AdaptiveWalshStrokeNodePrice

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical AdaptiveWalshVisitStepBudget NativeSite.AstraMint.StrokeNodePrice
noncomputable section
set_option maxHeartbeats 450000
variable (d : Budget)

def fit (K : ℕ) : Budget := { d with K := 2*K }
def factor (p : Parent) := d.time p.k * ⌊Real.sqrt (grow (A p.k) p.s.level)⌋₊
def scan (p : Parent) := p.volume * d.factor p
def store (p : Parent) := p.volume * d.room p.k

theorem factor_pos (p : Parent) : 1 ≤ d.factor p := by
  apply Nat.mul_pos (d.ht _)
  apply Nat.le_floor
  rw [Nat.cast_one,Real.one_le_sqrt]
  exact_mod_cast one_le_grow p.k p.s.level

theorem work (K : ℕ) (p : Parent) :
    ((K * (p.trace.length+1+(W p.k+1)^9) * d.scan p + 8 : ℕ) : ℝ) ≤
      (d.fit K).M p.k * Parent.weight p.k p.s := by
  let u := K * (p.trace.length+1+(W p.k+1)^9)
  have m : u * p.volume + 8 ≤ stepBudgetNat (2*K) p.k * count (A p.k) p.s :=
    widenedWork_le_stepBudgetNat_double (trace_length_le p) (volume_le p) (count_pos _ _)
  have h : u * d.scan p + 8 ≤ stepBudgetNat (2*K) p.k * count (A p.k) p.s * d.factor p := by
    refine le_trans ?_ (Nat.mul_le_mul_right _ m)
    rw [Nat.add_mul,scan,← Nat.mul_assoc]
    exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (d.factor_pos p)) _
  refine (Nat.cast_le.mpr h).trans ?_
  rw [Nat.cast_mul,Nat.cast_mul,factor,Nat.cast_mul]
  have a := Node.stepM_le_fundedM (2*K) p.k
  unfold stepM at a
  unfold M fit Parent.weight
  dsimp only
  rw [mul_mul_mul_comm, mul_comm (d.time p.k : ℝ)]
  exact mul_le_mul (mul_le_mul_of_nonneg_right a (by positivity))
    (mul_le_mul_of_nonneg_left (Nat.floor_le (Real.sqrt_nonneg _)) (by positivity))
    (by positivity) (mul_nonneg (Node.fundedM_nonneg _ _) (by positivity))

theorem space (K : ℕ) (n : Node) (hl : 0 < n.s.level) :
    K*d.store (n.parent hl) + 2 ≤ n.frame (d.fit K).D := by
  have h := (frame_cover (2*K) n hl).1.trans
    (Node.frame_mono (fun k => Node.frameD_le_fundedD (2*K) k) n)
  change _ ≤ d.room n.k * Node.fundedD (2*K) n.k * _
  rw [Nat.mul_assoc,Nat.mul_comm (d.room n.k)]
  refine le_trans ?_ (Nat.mul_le_mul_right _ h)
  rw [Nat.add_mul,store,← Nat.mul_assoc]
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega)))
    (Nat.le_mul_of_pos_right _ (d.hs _))

#print axioms work
#print axioms space
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
