/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCommon

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.Computability.IntegerMultiplication
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical
open private p from AdaptiveWalshSharedPencil
open private sourceOf weight from AdaptiveWalshFreeMiddleExecution
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open scoped Classical
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 1024
variable {k h : ℕ}

abbrev Pairing (k : ℕ) := Fin (p k+1) × WalshFilmLabel k

def pairs (k : ℕ) : List (Pairing k) := (List.finRange (p k+1)).flatMap fun j =>
  (Gather.labels k).map (j,·)

variable (i : Bool) (f : Rect k) (x : Rows k h) (y : RationalRows k h) (r : Coord k h)

def bump (a : Record k) (d : Pairing k) := sendOne f x r d.1 d.2 a

def bumpQ (a : ℚ) (d : Pairing k) := term f y r d.1 d.2 + a

def Ready (B : ℝ) (a : Record k) (d : Pairing k) := ∀ hv : d.2 ∈ bitSources f.val,
  let e := (d.1,(⟨d.2,hv⟩ : {w : WalshFilmLabel k // w ∈ bitSources f.val}))
  let q := weight f (walshRectangleAtCoefficientWord k (.inr f)) e r
  let u := sourceOf f e r
  ‖(q : ℂ)‖ ≤ B ∧ ‖(q : ℂ) * value k (x u.1 u.2.1 u.2.2) + value k a‖ ≤ (2:ℝ)^(24*k)

def Near (ε : ℝ) := ∀ w b z, ‖(component i (x w b z) : ℂ) - (y w b z : ℂ)‖ ≤ ε

def delta (k : ℕ) (B ε : ℝ) := 1 / (2:ℝ)^(70*k) + B * ε

theorem bump_local {B ε : ℝ} (hb : 0 ≤ B) (he : 0 ≤ ε) (near : Near i x y ε)
    (a : Record k) (d : Pairing k) (ready : Ready f x r B a d) :
    ‖(component i (bump f x r a d) : ℂ) - (bumpQ f y r (component i a) d : ℂ)‖ ≤ delta k B ε := by
  unfold bump bumpQ term sendOne delta
  by_cases hv : d.2 ∈ bitSources f.val
  · simp only [dite_eq_left hv]
    obtain ⟨b,fit⟩ := ready hv
    rw [add_comm _ (component i a)]
    refine (mac_shift i _ _ _ _ fit).trans (add_le_add le_rfl ?_)
    exact mul_le_mul b (near _ _ _) (norm_nonneg _) hb
  · simp [hv]; positivity

def MixFits (B : ℝ) (l : List (Pairing k)) (a : Record k) := ∀ l₁ d l₂, l = l₁ ++ d :: l₂ →
  Ready f x r B (l₁.foldl (bump f x r) a) d

theorem mix_error {B ε : ℝ} (hb : 0 ≤ B) (he : 0 ≤ ε) (near : Near i x y ε)
    (l : List (Pairing k)) (a : Record k) (t : ℚ) (ready : MixFits f x r B l a) :
    ‖(component i (l.foldl (bump f x r) a) : ℂ) - ((l.foldl (bumpQ f y r) t : ℚ) : ℂ)‖ ≤
      l.length * delta k B ε + ‖(component i a : ℂ) - (t : ℂ)‖ := by
  induction l generalizing a t with
  | nil => simp
  | cons d l ih =>
    have tail : MixFits f x r B l (bump f x r a d) :=
      fun p j s e => ready (d::p) j s (by rw [e]; rfl)
    refine (ih _ (bumpQ f y r t d) tail).trans ?_
    rw [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_assoc]
    refine add_le_add le_rfl ((norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
      (add_le_add (bump_local i f x y r hb he near a d (ready [] d l rfl)) ?_))
    rw [bumpQ,bumpQ,Rat.cast_add,Rat.cast_add,add_sub_add_left_eq_sub]

def mixCost (k : ℕ) (B ε : ℝ) := (pairs k).length * delta k B ε

theorem distribute_gap {B ε : ℝ} (hb : 0 ≤ B) (he : 0 ≤ ε) (near : Near i x y ε)
    (ready : ∀ u, MixFits f x u B (pairs k) 0) :
    Near i (distribute f x) (distributeQ f y) (mixCost k B ε) := by
  intro w b z
  have e := mix_error i f x y (w,b,z) hb he near (pairs k) 0 0 (ready _)
  have hz : component (k := k) i 0 = 0 := by simp [component,Grid.aspect,Grid.lift]
  rw [hz,Rat.cast_zero,sub_zero,norm_zero,add_zero] at e
  simpa only [pairs,List.foldl_flatMap,List.foldl_map,bump,bumpQ,distribute,distributeQ,mixCost] using e

#print axioms distribute_gap
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
