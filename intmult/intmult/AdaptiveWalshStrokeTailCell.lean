/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCorrectTail
import AdaptiveWalshStrokeInject
import AdaptiveWalshAstraWeightedTarget
import AdaptiveWalshAstraWeightedStep

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot FixedPoint
open VisitSplice Lift
noncomputable section
set_option maxHeartbeats 350000
variable {k : ℕ} {part : Bool} {x y : Record k} {a b : ℚ} {M N d e : ℝ}

structure Cell (part : Bool) (x : Record k) (a : ℚ) (M d : ℝ) : Prop where
  mag : ‖value k x‖ ≤ M
  err : ‖(rational part x : ℝ) - a‖ ≤ d

theorem Cell.mac (q : ℚ) (hq : |q| ≤ 1) (hx : Cell part x a M d) (hy : Cell part y b N e)
    (room : M + N ≤ (2:ℝ)^(24*k)) :
    Cell part (walshGrainMulAdd (encFraction q) x y) (q*a+b)
      (spike (70*k) + (M+N)) (spike (70*k) + (d+e)) := by
  have hc : ‖(q:ℂ)‖ ≤ 1 := by rw [Complex.norm_ratCast]; exact_mod_cast hq
  have hr : ‖(q:ℝ)‖ ≤ 1 := by rw [Real.norm_eq_abs]; exact_mod_cast hq
  have hm : ‖(q:ℂ) * value k x + value k y‖ ≤ M+N := by
    refine (norm_add_le ..).trans (add_le_add ?_ hy.mag)
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) hc).trans hx.mag
  have safe := hm.trans room
  constructor
  · exact (norm_le_norm_sub_add _ _).trans
      (add_le_add (scheduledPredictor_macDefect q x y (walshFixedPoint_headroom _ safe)) hm)
  · have localErr : ‖(rational part (walshGrainMulAdd (encFraction q) x y) : ℝ) -
        ((q * rational part x + rational part y : ℚ) : ℝ)‖ ≤ spike (70*k) := by
      rw [← Complex.norm_real,Complex.ofReal_sub,Complex.ofReal_ratCast,Complex.ofReal_ratCast]
      cases part
      · exact AstraPredict.Pencil.Film.mac_part true q x y safe
      · exact AstraPredict.Pencil.Film.mac_part false q x y safe
    refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add localErr ?_)
    rw [Rat.cast_add,Rat.cast_add,Rat.cast_mul,Rat.cast_mul,add_sub_add_comm,← mul_sub]
    refine (norm_add_le ..).trans (add_le_add ?_ hy.err)
    rw [norm_mul]; exact (mul_le_of_le_one_left (norm_nonneg _) hr).trans hx.err

def tailNoise (k : ℕ) (d e f g : ℝ) := 4 * spike (70*k) + 2*d + e + f + g

theorem tail_gap {u v : Record k} {c l : ℚ} {f g : ℝ}
    (hx : Cell part x a M d) (hy : Cell part y b M e) (hu : Cell part u c M f) (hv : Cell part v l M g)
    (room : 5*M + 3*spike (70*k) ≤ (2:ℝ)^(24*k)) :
    ‖(rational part (correctedCell x y u v) : ℝ) -
      ((a + (-(2:ℚ)⁻¹ * (b + (-1)*a) + ((-1)*c+l)) : ℚ) : ℝ)‖ ≤ tailNoise k d e f g := by
  have hm := (norm_nonneg _).trans hx.mag
  have hs : 0 ≤ spike (70*k) := by unfold spike; positivity
  have r : M+M ≤ (2:ℝ)^(24*k) := by linarith only [hm,hs,room]
  have hd := Cell.mac (-1) (by norm_num) hx hy r
  have hc := Cell.mac (-1) (by norm_num) hu hv r
  have hr := Cell.mac (-(2:ℚ)⁻¹) (by norm_num) hd hc (by linarith only [hm,hs,room])
  have out := (Cell.mac 1 (by norm_num) hr hx (by linarith only [room])).err
  rw [one_mul,add_comm _ a,add_comm ((-1:ℚ)*a) b] at out
  refine out.trans_eq ?_
  unfold tailNoise; ring

#print axioms tail_gap
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
