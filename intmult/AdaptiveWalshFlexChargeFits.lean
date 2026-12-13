/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexDistribute
import AdaptiveWalshFlexWaveBudget
import AdaptiveWalshChargedPrecision

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication Bits
open WalshGeneratedPhysical VisitSplice AstraWeighted
open private width_le query_count shift_count from AdaptiveWalshChargedPrecision
open private plus from AdaptiveWalshChargedRectangleExecution
noncomputable section
set_option maxHeartbeats 410000
variable {k d : ℕ}

theorem charge_room (k : ℕ) (hd : 3 ≤ d) : 2*W k+4 ≤ W k^d := by
  have h : 2 ≤ walshQueryCount k := by
    unfold walshQueryCount; have := Nat.two_pow_pos (walshQueryExponent k); omega
  have a := h.trans ((query_count k).trans (shift_count k))
  have t : 4*W k ≤ W k^d := by
    apply le_trans _ (Nat.pow_le_pow_right (by omega : 1 ≤ W k) hd)
    rw [pow_succ]; exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left a 2)
  omega

theorem coefficient_fits (r : Lookup.ChargedRow k) (q : Fin (walshQueryCount k)) (s : Shift k)
    (hd : 3 ≤ d) : coeffWidth (Lookup.chargedWord r q s) ≤ W k^d := by
  let u := walshChargedCoefficientWord (walshHalfLabels k) r.1
  have w : u.1.2.length + u.2.length + 1 = 2 * walshRectangleWordWidth (walshHalfLabels k) + 1 :=
    walshChargedCoefficientWord_width _ _
  have mul (a : HermiteFraction) : coeffWidth (hermiteFractionMul (a,u)) =
      (a.1.2.length + u.1.2.length) + (a.2.length + u.2.length) + 1 := by
    exact congrArg (· + 1) (congrArg₂ Nat.add (Carry.tm_length a.1.2 u.1.2) (Carry.tm_length a.2 u.2))
  unfold Lookup.chargedWord
  rw [mul]
  change (1 + u.1.2.length) + (2 + u.2.length) + 1 ≤ _
  have := width_le k
  have := charge_room k hd
  omega

theorem endpoints_fits (r : Lookup.ChargedRow k) (hd : 3 ≤ d) :
    (Gather.destinations r).length ≤ W k^d := by
  apply (List.length_filter_le ..).trans
  rw [Gather.labels,List.length_map,List.length_finRange]
  have h : labelWidth k ≤ W k := Nat.le_mul_of_pos_left _ (show 0 < walshShiftCount k by unfold walshShiftCount; positivity)
  exact h.trans (le_trans (by omega) (charge_room k hd))

theorem fanIn_fits (r : Lookup.ChargedRow k) (s : Shift k) (c : Chart k) (hd : 3 ≤ d) :
    WaveFits (fun _ : Unit => (c,fanIn s (Gather.destinations r))) [()] (W k^d) := by
  have h := charge_room k hd
  refine ⟨by simp only [List.length_cons,List.length_nil]; omega,fun _ _ => ⟨?_,?_⟩⟩
  · rw [fanIn,List.length_map]; exact endpoints_fits r hd
  · intro e he
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp he
    change 3 ≤ W k^d
    omega

theorem dispatch_fits (r : Lookup.ChargedRow k) (q : Fin (walshQueryCount k)) (s : Shift k)
    (c : Chart k) (hd : 3 ≤ d) :
    WaveFits (dispatch (Lookup.chargedWord r q s) c s) (Gather.destinations r) (W k^d) := by
  have h := charge_room k hd
  refine ⟨endpoints_fits r hd,fun v _ => ⟨?_,?_⟩⟩
  · change 1 ≤ W k^d; omega
  · intro e he
    obtain rfl := List.mem_singleton.mp he
    exact coefficient_fits r q s hd

#print axioms fanIn_fits
#print axioms dispatch_fits
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
