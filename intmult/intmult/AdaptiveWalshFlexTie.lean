/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRootRun

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalshCompile Space FixedPoint
open WalshGeneratedPhysical VisitPlacement VisitBase VisitStrideIndex StateEqL0
noncomputable section
set_option maxHeartbeats 390000

structure Budget where
  K : ℕ
  time : ℕ → ℕ
  room : ℕ → ℕ
  ht : ∀ k, 1 ≤ time k
  hs : ∀ k, 1 ≤ room k

namespace Budget
variable (d : Budget)
def M (k : ℕ) : ℝ := d.time k * Node.fundedM d.K k
def D (k : ℕ) := d.room k * Node.fundedD d.K k

theorem ticks (n : Node) : n.ticks d.M + 1 ≤ d.time n.k * (n.ticks (Node.fundedM d.K) + 1) := by
  let x := Parent.credit n.k (Node.fundedM d.K n.k) n.s
  have hp : (0 : ℝ) < d.time n.k := by exact_mod_cast d.ht n.k
  apply Nat.succ_le_of_lt
  apply (Nat.floor_lt (by unfold M Parent.credit Parent.weight Parent.rate; have := Node.fundedM_nonneg d.K n.k; positivity)).mpr
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  change _ < (d.time n.k : ℝ) * ((⌊x⌋₊ : ℝ) + 1)
  refine lt_of_eq_of_lt ?_ (mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) hp)
  simp only [x,Parent.credit,M,mul_assoc]

theorem tie {ok : Node → Prop} {cmd : Cmd} (step : Node.Step ok d.M d.D cmd)
    (small : ∀ n, ok n → ∀ hz : n.s.level = 0, n.BaseReady hz ∧
      n.baseCost + 8 ≤ Node.baseFactor n.k * count (A n.k) n.s) :
    BoundedTask (fun n : {n // ok n} => n.val.input.count + n.val.ticks d.M + 1)
      (fun n => n.val.input.count + 2*n.val.frame d.D) (fun n => n.val.input) (fun n => n.val.output) := by
  have hquery : BoundedTask (fun n : {n // ok n} => n.val.ticks d.M + 1)
      (fun n => 2*n.val.frame d.D) (fun n => n.val.query) (fun n => n.val.output) := by
    refine ⟨.tie (decodeBit terminal.command cmd), 2, fun n env r b hr => ?_⟩
    have h := Node.close step (fun k => mul_nonneg (Nat.cast_nonneg _) (Node.fundedM_nonneg d.K k)) (by
      intro m hm hz
      obtain ⟨ready,cost⟩ := small m hm hz
      exact ⟨ready,Node.base_enough hz cost
        ((Node.baseFactor_le_fundedM d.K m.k).trans (le_mul_of_one_le_left
          (Node.fundedM_nonneg _ _) (by exact_mod_cast d.ht m.k)))
        ((Node.baseFactor_le_fundedD d.K m.k).trans (Nat.le_mul_of_pos_left _ (d.hs m.k)))⟩) n.val n.property env r b hr
    refine h.mono ?_ ?_ ?_ <;> simp only <;> omega
  exact ((Node.input_boundedTask_query.on (Subtype.val : {n // ok n} → Node)).compose hquery).mono
    (fun n => by omega) (fun n => by omega)

#print axioms ticks
#print axioms tie
end Budget
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
