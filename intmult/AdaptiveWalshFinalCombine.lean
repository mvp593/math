/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshHornerLift

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

def walshFractionNeg (a : HermiteFraction) : HermiteFraction := (Grid.neg a.1,a.2)

theorem walshFractionNeg_poly : Poly walshFractionNeg := by
  exact (Easy.fst.compose Grid.easy_neg).poly.pair Easy.snd.poly

theorem walshFractionNeg_valid (a : HermiteFraction) (ha : hermiteFractionValid a) :
    hermiteFractionValid (walshFractionNeg a) := ha

theorem walshFractionNeg_value (a : HermiteFraction) :
    hermiteFractionValue (walshFractionNeg a) = -hermiteFractionValue a := by
  simp [walshFractionNeg, hermiteFractionValue, Grid.neg_r, neg_div]

def walshFractionHalf : HermiteFraction := ((false,[true]),[false,true])

theorem walshFractionHalf_valid : hermiteFractionValid walshFractionHalf := by
  change 0 < 2
  decide

theorem walshFractionHalf_value : hermiteFractionValue walshFractionHalf = (2:ℚ)⁻¹ := by
  change (1:ℚ) / 2 = 2⁻¹
  norm_num

def walshPredictorCubic (p : HermiteFraction) : HermiteFraction :=
  hermiteFractionMul (hermiteFractionMul (p,p),p)

theorem walshPredictorCubic_poly : Poly walshPredictorCubic := by
  have h : Poly (fun p : HermiteFraction => (p,p)) := by fun_prop
  exact ((h.compose hermiteFractionMul_poly).pair (by fun_prop : Poly (fun p : HermiteFraction => p))).compose hermiteFractionMul_poly

def walshPredictorBase (p : HermiteFraction) : HermiteFraction :=
  hermiteFractionAdd (p,walshFractionNeg (hermiteFractionMul (walshFractionHalf,
    hermiteFractionAdd (walshPredictorCubic p,walshFractionNeg p))))

theorem walshPredictorBase_poly : Poly walshPredictorBase := by
  have diff := (walshPredictorCubic_poly.pair walshFractionNeg_poly).compose hermiteFractionAdd_poly
  have half := ((Easy.const walshFractionHalf).poly.pair diff).compose hermiteFractionMul_poly
  exact ((by fun_prop : Poly (fun p : HermiteFraction => p)).pair
    (half.compose walshFractionNeg_poly)).compose hermiteFractionAdd_poly

theorem walshPredictorBase_correct (p : HermiteFraction) (hp : hermiteFractionValid p) :
    hermiteFractionValid (walshPredictorBase p) ∧
    hermiteFractionValue (walshPredictorBase p) = hermiteFractionValue p -
      (2:ℚ)⁻¹ * (hermiteFractionValue p ^ 3 - hermiteFractionValue p) := by
  have hc : hermiteFractionValid (walshPredictorCubic p) :=
    hermiteFractionMul_valid _ _ (hermiteFractionMul_valid _ _ hp hp) hp
  have hd := hermiteFractionAdd_valid _ _ hc (walshFractionNeg_valid _ hp)
  have hh := hermiteFractionMul_valid _ _ walshFractionHalf_valid hd
  unfold walshPredictorBase
  refine ⟨hermiteFractionAdd_valid _ _ hp (walshFractionNeg_valid _ hh), ?_⟩
  rw [hermiteFractionAdd_value _ _ hp (walshFractionNeg_valid _ hh),walshFractionNeg_value,
    hermiteFractionMul_value, walshFractionHalf_value,
    hermiteFractionAdd_value _ _ hc (walshFractionNeg_valid _ hp),walshFractionNeg_value]
  unfold walshPredictorCubic
  rw [hermiteFractionMul_value, hermiteFractionMul_value]
  ring

/-- The local input consists of the predictor, source component, and two compensated lifts. -/
abbrev WalshComponentInput := HermiteFraction × (HermiteFraction × (HermiteFraction × HermiteFraction))

def walshComponentCombine (p : WalshComponentInput) : HermiteFraction :=
  hermiteFractionAdd (hermiteFractionAdd
    (hermiteFractionMul (walshPredictorBase p.1,p.2.1),
      walshFractionNeg (hermiteFractionMul (p.1,p.2.2.1))),p.2.2.2)

theorem walshComponentCombine_poly : Poly walshComponentCombine := by
  have pred : Poly (fun p : WalshComponentInput => walshPredictorBase p.1) :=
    Easy.fst.poly.compose walshPredictorBase_poly
  have lhs := (pred.pair (by fun_prop : Poly (fun p : WalshComponentInput => p.2.1))).compose hermiteFractionMul_poly
  have rhs := ((by fun_prop : Poly (fun p : WalshComponentInput => (p.1,p.2.2.1))).compose
    hermiteFractionMul_poly).compose walshFractionNeg_poly
  exact (((lhs.pair rhs).compose hermiteFractionAdd_poly).pair
    (by fun_prop : Poly (fun p : WalshComponentInput => p.2.2.2))).compose hermiteFractionAdd_poly

theorem walshComponentCombine_correct (p : WalshComponentInput)
    (hp : hermiteFractionValid p.1) (hx : hermiteFractionValid p.2.1)
    (hl : hermiteFractionValid p.2.2.1) (hr : hermiteFractionValid p.2.2.2) :
    hermiteFractionValid (walshComponentCombine p) ∧
    hermiteFractionValue (walshComponentCombine p) =
      (hermiteFractionValue p.1 - (2:ℚ)⁻¹ * (hermiteFractionValue p.1 ^ 3 - hermiteFractionValue p.1)) *
       hermiteFractionValue p.2.1 - hermiteFractionValue p.1 * hermiteFractionValue p.2.2.1 +
       hermiteFractionValue p.2.2.2 := by
  have hb := walshPredictorBase_correct p.1 hp
  have ha := hermiteFractionMul_valid _ _ hb.1 hx
  have hc := walshFractionNeg_valid _ (hermiteFractionMul_valid _ _ hp hl)
  unfold walshComponentCombine
  refine ⟨hermiteFractionAdd_valid _ _ (hermiteFractionAdd_valid _ _ ha hc) hr, ?_⟩
  rw [hermiteFractionAdd_value _ _ (hermiteFractionAdd_valid _ _ ha hc) hr,
    hermiteFractionAdd_value _ _ ha hc, walshFractionNeg_value, hermiteFractionMul_value,
    hermiteFractionMul_value, hb.2]
  ring

theorem walshComponentCombine_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshComponentInput) := C * (size p + 1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshComponentCombine p)) := by
  obtain ⟨_, ⟨e,C,bound⟩,task⟩ := walshComponentCombine_poly
  exact ⟨C,e,BoundedTask.of_time (task.mono bound)⟩

/-- One source mark and two signed lift numerators share the actual precision denominator. -/
abbrev WalshComponentMarkedInput := HermiteFraction × (Tally × (Dusk.Pair × (Grid.S × Grid.S)))

def walshComponentMarkedArgs (part coord : Bool) (p : WalshComponentMarkedInput) : WalshComponentInput :=
  let den := walshLiveSampleDenominator p.2.1
  (p.1, ((if coord then Grid.pull (if part then p.2.2.1.1 else p.2.2.1.2) else (false,[]),den),
    ((p.2.2.2.1,den),(p.2.2.2.2,den))))

theorem walshComponentMarkedArgs_easy (part coord : Bool) : Easy (walshComponentMarkedArgs part coord) := by
  have den := walshLiveSampleDenominator_easy
  cases part <;> cases coord <;> unfold walshComponentMarkedArgs <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop

def walshComponentMarked (part coord : Bool) (p : WalshComponentMarkedInput) : HermiteFraction :=
  walshComponentCombine (walshComponentMarkedArgs part coord p)

theorem walshComponentMarked_poly (part coord : Bool) : Poly (walshComponentMarked part coord) :=
  (walshComponentMarkedArgs_easy part coord).poly.compose walshComponentCombine_poly

theorem walshComponentMarked_bounded (part coord : Bool) :
    ∃ C e : ℕ,
      let budget (p : WalshComponentMarkedInput) := C * (size p + 1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshComponentMarked part coord p)) := by
  obtain ⟨_, ⟨e,C,bound⟩,task⟩ := walshComponentMarked_poly part coord
  exact ⟨C,e,BoundedTask.of_time (task.mono bound)⟩

set_option maxHeartbeats 1500000 in
theorem walshComponentMarked_value (part coord : Bool) (p : WalshComponentMarkedInput)
    (hp : hermiteFractionValid p.1) :
    hermiteFractionValid (walshComponentMarked part coord p) ∧
    hermiteFractionValue (walshComponentMarked part coord p) =
      (hermiteFractionValue p.1 - (2:ℚ)⁻¹ * (hermiteFractionValue p.1 ^ 3 - hermiteFractionValue p.1)) *
        ((if coord then (Grid.whole (Grid.pull (if part then p.2.2.1.1 else p.2.2.1.2)) : ℚ) else 0) /
          2^p.2.1.length) -
        hermiteFractionValue p.1 * ((Grid.whole p.2.2.2.1 : ℚ) / 2^p.2.1.length) +
        (Grid.whole p.2.2.2.2 : ℚ) / 2^p.2.1.length := by
  have hd := walshLiveSampleDenominator_valid p.2.1
  have h := walshComponentCombine_correct (walshComponentMarkedArgs part coord p) hp hd hd hd
  change hermiteFractionValid (walshComponentCombine (walshComponentMarkedArgs part coord p)) ∧ _
  refine ⟨h.1, ?_⟩
  change hermiteFractionValue (walshComponentCombine (walshComponentMarkedArgs part coord p)) = _
  rw [h.2]
  cases coord <;> simp only [walshComponentMarkedArgs, Bool.false_eq_true, ite_false, ite_true,
    hermiteFractionValue, walshLiveSampleDenominator_value]
  · have hz : Grid.whole (false,[]) = 0 := rfl
    rw [hz]
    push_cast
    simp
  · norm_cast

#print axioms walshComponentMarked_value
#print axioms walshComponentMarked_bounded
#print axioms walshComponentCombine_bounded
#print axioms walshComponentCombine_correct
#print axioms walshPredictorBase_correct
#print axioms walshPredictorBase_poly
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
