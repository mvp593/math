/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictCongruence
import AdaptiveWalshChargedRectangleExecution

/-! The gather adds in the *actual* wrapped record group; even without a
focus guard on a long partial sum, gathering with the unit word commutes.
This permits replacing another `Finset.toList` endpoint enumeration without
changing the common spine input. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Gather
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open private packedComponents realArgs imagArgs from AdaptiveWalshPackedRational
open private component from AdaptiveWalshAstraPredictCongruence
open private plus selected selectedFold from AdaptiveWalshChargedRectangleExecution
noncomputable section
set_option maxHeartbeats 700000

private theorem unit (w : ℕ) (u : Tally) (x a : Grid.S) (hu : u.length = w+1)
    (hx : |Grid.whole x| < (2:ℤ)^w) (ha : |Grid.whole a| < (2:ℤ)^w) :
    Grid.whole (walshRationalMulAdd (u,plus,x,a)) = Grid.whole x + Grid.whole a := by
  have h : |Grid.whole x + Grid.whole a| < (2:ℤ)^(w+1) := by
    rw [pow_succ]
    exact (abs_add_le ..).trans_lt (by omega)
  have l : (Grid.whole x + Grid.whole a).natAbs < 2^(w+1) := by
    rw [← Int.natCast_natAbs] at h
    exact_mod_cast h
  rw [component _ (show hermiteFractionValid plus from Nat.zero_lt_one),
    show Grid.whole plus.1 = 1 by decide,show Bits.value plus.2 = 1 by decide,
    Nat.cast_one,mul_one,mul_one,Mac.quant,hu,Nat.div_one,Nat.mod_eq_of_lt l,Int.sign_mul_natAbs]

theorem mac_add {w : ℕ} (x a : Dusk.Grain w) : walshGrainMulAdd plus x a = x+a := by
  have hx := Grid.aspect_f x
  have ha := Grid.aspect_f a
  rw [← Grid.pullG] at hx ha
  have hu : (ruler (Dusk.mark x).1).length = w+1 := by simp [Dusk.mark]
  have eq : Grid.content (packedComponents (plus,Dusk.mark x,Dusk.mark a)) = Grid.aspect x + Grid.aspect a := by
    rw [← Grid.pullG x,← Grid.pullG a]
    exact QuadraticAlgebra.ext (unit w _ _ _ hu hx.1 ha.1) (unit w _ _ _ hu hx.2 ha.2)
  rw [walshGrainMulAdd,eq,map_add,Grid.back,Grid.back]

variable {k n : ℕ}

abbrev Read (n : ℕ) := Fin n → Option (Fin n)
abbrev Bank (k n : ℕ) := Fin n → Record k

theorem commute (f g : Read n) (x a : Bank k n) :
    selected g plus x (selected f plus x a) = selected f plus x (selected g plus x a) := by
  funext i
  cases h : f i <;> cases l : g i <;> simp [selected,h,l,mac_add,add_left_comm]

theorem gather_perm {α : Type} (f : α → Read n) {xs ys : List α} (h : xs.Perm ys) (x a : Bank k n) :
    selectedFold (xs.map fun t => (f t,plus)) x a = selectedFold (ys.map fun t => (f t,plus)) x a := by
  induction h generalizing a with
  | nil => rfl
  | cons t _ ih => exact ih _
  | swap s t ts =>
    simp only [selectedFold,List.map_cons,List.foldl_cons]
    rw [commute]
  | trans _ _ h g => exact (h _).trans (g _)

theorem scatter_perm {α : Type} (f : α → Read n) (q : HermiteFraction)
    (disj : ∀ s t i j l, f s i = some j → f t i = some l → s = t)
    {xs ys : List α} (h : xs.Perm ys) (x a : Bank k n) :
    selectedFold (xs.map fun t => (f t,q)) x a = selectedFold (ys.map fun t => (f t,q)) x a := by
  have comm (s t : α) (v : Bank k n) :
      selected (f t) q x (selected (f s) q x v) = selected (f s) q x (selected (f t) q x v) := by
    by_cases e : s = t
    · rw [e]
    funext i
    cases g : f s i <;> cases l : f t i <;> simp [selected,g,l]
    exact (e (disj _ _ _ _ _ g l)).elim
  induction h generalizing a with
  | nil => rfl
  | cons t _ ih => exact ih _
  | swap s t ts =>
    simp only [selectedFold,List.map_cons,List.foldl_cons]
    rw [comm]
  | trans _ _ h g => exact (h _).trans (g _)

#print axioms mac_add
#print axioms gather_perm
#print axioms scatter_perm
end
end AdaptiveTape.SharedExecution.AstraPredict.Gather
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
