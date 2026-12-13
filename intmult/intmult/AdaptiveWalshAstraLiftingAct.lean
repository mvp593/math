/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingScale
import BoundedStages

/-! Actual rounded Horner step. The stationary coefficient is saved on
the right; the stage descriptor is only the next marked record. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Lift
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space FixedPoint
open private shortWidth from AdaptiveWalshPackedRational
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic
noncomputable section
set_option maxHeartbeats 500000

abbrev Carry := Dusk.Pair × HermiteFraction
abbrev G := ℕ × ℕ

def act (d : Dusk.Pair) (a : Carry) : Carry := (walshPackedMulAdd (a.2,a.1,d),a.2)
def fits (g : G) (d : Dusk.Pair) (a : Carry) :=
  size a.1 = 384*g.1+23 ∧ size d = 384*g.1+23 ∧ shortWidth (a.2,a.1,d) = g.2+2

def arena (g : G) := 20000000*(g.1+g.2+1)
def clock (g : G) := arena g * (g.2+2)

theorem act_task :
    let I := {p : G × Dusk.Pair × Carry // fits p.1 p.2.1 p.2.2}
    BoundedTask (fun i : I => clock i.val.1) (fun i : I => arena i.val.1)
      (fun i => send i.val.2) (fun i => send (act i.val.2.1 i.val.2.2)) := by
  intro I
  let input (i : I) : WalshPackedMulAddInput := (i.val.2.2.2,i.val.2.2.1,i.val.2.1)
  have prepare : Easy (fun p : Dusk.Pair × Carry => ((p.2.2,p.2.1,p.1),p.2.2)) := by fun_prop
  have run := (BoundedTask.of_time (prepare.on (fun i : I => i.val.2))).compose
    ((walshPackedMulAdd_bounded.on input).left (fun i => send i.val.2.2.2))
  have caps (i : I) : size i.val.2 + 16384 * (size (input i)+1) + size i.val.2.2.2 ≤ arena i.val.1 ∧
      2 * size i.val.2 ≤ arena i.val.1 := by
    obtain ⟨hx,hd,hw⟩ := i.property
    unfold shortWidth at hw
    have hh := hermiteFraction_size i.val.2.2.2
    simp only [input,size_prod,arena] at hx hd hw hh ⊢
    omega
  refine run.mono ?_ ?_
  · intro i
    change size i.val.2 + 16384 * ((size (input i)+1)*shortWidth (input i)) ≤ clock i.val.1
    have h : shortWidth (input i) = i.val.1.2+2 := i.property.2.2
    rw [h,← Nat.mul_assoc,clock]
    exact (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ (by omega : 0 < i.val.1.2+2)) _).trans
      (by rw [← Nat.add_mul]; exact Nat.mul_le_mul_right _ (by have := (caps i).1; omega))
  · intro i
    change max (size i.val.2 + size i.val.2) (16384 * (size (input i)+1) + size i.val.2.2.2) ≤ _
    obtain ⟨h,t⟩ := caps i
    omega

#print axioms act_task
end
end AdaptiveTape.SharedExecution.AstraWeighted.Lift
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
