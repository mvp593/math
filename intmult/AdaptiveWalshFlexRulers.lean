/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PhysicalWalshMint
import OAI.Computability.IntegerMultiplication.Strip.Relay

/-! A compact binary count suffices to build a stationary ordinal ruler.
The expanded count is charged once, not raised to the descriptor degree. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Strip Carry

theorem ordinalStation {I : Type} {r : Regime I} {n : I → ℕ}
    (fig : Figure r n) (pos : ∀ i, 0 < n i) : Station r (fun i => Series.natural (n i)) := by
  simp only [Station,Series.count_natural]
  obtain ⟨t,dt,cmd⟩ := PhysicalWalsh.Mint.tally fig
  obtain ⟨d,C,cap⟩ := r.gauge.add dt
  let v i := n i * (r.scale i + 1)^d
  have lo i : n i ≤ v i := Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))
  have hi i : (r.header i).count + t i ≤ C * v i :=
    (cap i).trans (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pos i)))
  have eq i : mass r n (fun _ => 0) d i = (v i : ℝ) := by simp [mass,v]
  refine ⟨pos,d,⟨unit_mass pos _,_,cmd,C+4,?_⟩,C,?_⟩
  · intro i
    rw [eq]
    have bound : t i + size (tally (n i)) + 1 ≤ (C+4)*v i := by
      rw [size_tally,tally_length,Nat.add_mul]
      have := hi i; have := lo i; have := pos i; omega
    exact_mod_cast bound
  · intro i
    rw [eq]
    exact_mod_cast (Nat.le_add_right _ _).trans (hi i)

#print axioms ordinalStation
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
