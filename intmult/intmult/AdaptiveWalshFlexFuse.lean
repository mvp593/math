/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCharts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Signed
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
noncomputable section
set_option maxHeartbeats 360000
variable {a h : ℕ} (s t : Signed a)

private theorem parity (u v : ZMod 2) :
    (if u+v = 0 then (1:ℚ) else -1) = (if u = 0 then 1 else -1) * (if v = 0 then 1 else -1) := by
  have choices (w : ZMod 2) : w = 0 ∨ w = 1 := by
    fin_cases w
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases choices u with rfl|rfl <;> rcases choices v with rfl|rfl <;> norm_num
  rfl

theorem sign_seq (z : Addr a h) : (s.seq t).sign z = s.sign z * t.sign (s.pull z) := by
  simp only [sign,seq,freeBridgeSign,pull,freeBridgeRoute,Equiv.apply_symm_apply,
    Function.comp_apply,LinearEquiv.coe_toEquiv]
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun i _ => parity _ _)

theorem pull_seq (z : Addr a h) : (s.seq t).pull z = t.pull (s.pull z) := by
  simp only [pull,seq,freeBridgeRoute,Equiv.apply_symm_apply]
  rfl

theorem fuse {X : Type} [InvolutiveNeg X] (x : Addr a h → X) :
    (s.seq t).act x = s.act (t.act x) := by
  funext z
  simp only [act,sign_seq,pull_seq]
  rcases s.unit z with e|e <;> rcases t.unit (s.pull z) with f|f <;> norm_num [e,f]

theorem act_sum {X J : Type} [AddCommGroup X] (l : List J) (x : J → Addr a h → X) (z : Addr a h) :
    s.act (fun y => (l.map (fun j => x j y)).sum) z = (l.map (fun j => s.act (x j) z)).sum := by
  induction l with
  | nil => simp [act]
  | cons j l ih =>
    simp only [List.map_cons,List.sum_cons]
    rw [← ih]
    unfold act
    split <;> simp [*,add_comm]

#print axioms fuse
#print axioms act_sum
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Signed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
