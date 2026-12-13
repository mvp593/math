/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexScalars

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route Filter
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 1024
variable {P : Parent} {o : Ops P} {T U : Parent → ℕ} {L B : ℕ} {rect f : ℕ → Cmd}

theorem Sweep.extend {x saved : P.Bank} {n : ℕ} (h : Sweep o (checksAt rect T U L P) saved x n)
    (le : L ≤ B) (same : ∀ i, 2 ≤ i → i ≤ 6 → f i = rect i) : Sweep o (checksAt f T U B P) saved x n := by
  have up (b : Block P.k) (z : State P) (lo : 2 ≤ Credit.opcode (mark P b)) (hi : Credit.opcode (mark P b) ≤ 6)
      (w : hit o (checksAt rect T U L P) b z) : hit o (checksAt f T U B P) b z := by
    unfold hit checksAt at *
    rw [same _ lo hi]
    exact w.mono (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul_right _ le)
  constructor
  · intro i hi q a; exact up _ _ (by simp [Credit.opcode,mark,pin]) (by simp [Credit.opcode,mark,pin]) (h.enter i hi q a)
  · intro i hi q a y; exact up _ _ (by simp [Credit.opcode,mark,pin]) (by simp [Credit.opcode,mark,pin]) (h.leave i hi q a y)
  · intro v hv a; exact up _ _ (by simp [Credit.opcode,mark,pin]) (by simp [Credit.opcode,mark,pin]) (h.load v hv a)
  · intro v hv a y; exact up _ _ (by simp [Credit.opcode,mark,pin]) (by simp [Credit.opcode,mark,pin]) (h.route v hv a y)
  · intro v hv a y; exact up _ _ (by simp [Credit.opcode,mark,pin]) (by simp [Credit.opcode,mark,pin]) (h.store v hv a y)

/-- Only the five rectangle operations require a bank program. All other
opcodes are implemented here, including the final phase. -/
theorem installTable (ops : ∀ P : Parent, Ops P) (ht : ∀ p, p.volume ≤ T p) (hu : ∀ p, p.volume ≤ U p)
    (ut : ∀ p, U p ≤ T p)
    (s : ∀ᶠ k : ℕ in atTop, ∀ p : Parent, Good p k → ∀ n ∈ scheduledDescending (walshWindowDegree p.k),
      ∀ saved x, Sweep (ops p) (checksAt rect T U L p) saved x n) :
    ∃ (op : Cmd) (K : ℕ), ∀ᶠ k : ℕ in atTop, ∀ p : Parent, Good p k →
      ∀ (c : Calls p) (src : CoreSource) (x : p.Bank),
        SplitCost.Locals p (Forecast.wrap p x (driver (ops p) c)) src op (K*T p) (K*U p) (empty p x) := by
  obtain ⟨f,B,le,same,sc⟩ := scalarTable rect T U L ht hu
  obtain ⟨op,K,run⟩ := SplitCost.mux f 8
  refine ⟨op,K*B,?_⟩
  filter_upwards [s,sc] with k sweep ready p g c src x u hu'
  have w := allTurns g ready (ops p) c src x (fun n hn y => (sweep p g n hn x y).extend le same) u hu'
  rw [Nat.mul_assoc,Nat.mul_assoc K]
  exact run p _ _ (Nat.mul_le_mul_left B (ut p)) _ (SplitCost.bound p u.1) _ _ w

#print axioms installTable
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
