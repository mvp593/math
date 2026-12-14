/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.MM
import Submission.Marked.Second
set_option maxHeartbeats 4000000
section Src_MarkedPolar

open MeasureTheory Filter Topology Polynomial
open scoped BigOperators Real
noncomputable section
namespace Distinct67.MarkedGram
open Distinct67.MarkedMixed
def kapMarkedBil (g₁ g₂ : MarkedTap) (i j : ℕ) : ℝ :=
  kapUU g₁.f g₂.f i j
    + (g₁.marks.map fun t₁ => kapMU t₁ g₂.f i j).sum
    + (g₂.marks.map fun t₂ => kapMU t₂ g₁.f j i).sum
    + (g₁.marks.map fun t₁ => (g₂.marks.map fun t₂ => kapMM t₁ t₂ i j).sum).sum
def cMMarkedBil (g₁ g₂ : MarkedTap) (θ : ℝ) : ℝ :=
  kapMarkedBil g₁ g₂ 0 0 / (3 * θ)
    - (kapMarkedBil g₁ g₂ 1 0 + kapMarkedBil g₁ g₂ 0 1) / 2
    + θ * kapMarkedBil g₁ g₂ 1 1
    + θ ^ 2 * ((kapMarkedBil g₁ g₂ 3 0 + kapMarkedBil g₁ g₂ 0 3) / 6
        - (kapMarkedBil g₁ g₂ 2 1 + kapMarkedBil g₁ g₂ 1 2) / 2)
def leadPolyBil (g₁ g₂ : MarkedTap) (L₀ ly : ℝ) : ℝ :=
  lpCore g₁.f g₂.f 0 0 0 0 L₀ ly
    + (g₁.marks.map fun t₁ => lpMU t₁ g₂.f L₀ ly).sum
    + (g₂.marks.map fun t₂ => lpUM g₁.f t₂ L₀ ly).sum
    + (g₁.marks.map fun t₁ => (g₂.marks.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum
def cPMarkedBil (g₁ g₂ : MarkedTap) (θ : ℝ) : ℝ :=
  -2 * leadPolyBil g₁ g₂ 1 θ
def c2MarkedPolar (g₁ g₂ : MarkedTap) (θ : ℝ) : ℝ :=
  (cMMarkedBil g₁ g₂ θ + cMMarkedBil g₂ g₁ θ) / 2
    + (cPMarkedBil g₁ g₂ θ + cPMarkedBil g₂ g₁ θ) / 2
theorem c2MarkedPolar_self (g : MarkedTap) (θ : ℝ) :
    c2MarkedPolar g g θ = c2Marked g θ := by
  unfold c2MarkedPolar cMMarkedBil cPMarkedBil kapMarkedBil leadPolyBil
    c2Marked cMMarked cPMarked kapMarked leadPolyMarked
  ring
theorem c2MarkedPolar_comm (g₁ g₂ : MarkedTap) (θ : ℝ) :
    c2MarkedPolar g₁ g₂ θ = c2MarkedPolar g₂ g₁ θ := by
  unfold c2MarkedPolar
  ring
private theorem list_sum_map_cmul {α : Type*} (l : List α) (c : ℝ) (f : α → ℝ) :
    (l.map fun x => c * f x).sum = c * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private theorem list_sum_map_add {α : Type*} (l : List α) (f g : α → ℝ) :
    (l.map fun x => f x + g x).sum = (l.map f).sum + (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih]; ring
private theorem continuous_DeltaPoly_zero (P : Polynomial ℝ) (j : ℕ) :
    Continuous (fun u : ℝ => DeltaPoly P j u 0) := by
  unfold DeltaPoly
  exact ((P.derivative.continuous.comp (continuous_const.sub continuous_id)).neg.mul continuous_const).add
    ((continuous_const.mul (P.continuous.comp (continuous_const.sub continuous_id))).mul continuous_const)
private theorem continuous_HDelta (q kh : Polynomial ℝ) (j : ℕ) :
    Continuous (HDelta q kh j) := by
  unfold HDelta DeltaPoly
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun u v => kh.eval v *
      (-(q.derivative.eval (1 - (u + v))) * v ^ j + (j : ℝ) * q.eval (1 - (u + v)) * v ^ (j - 1)))
    ?_ (continuous_const.sub continuous_id)
  have h1 : Continuous (fun p : ℝ × ℝ => 1 - (p.1 + p.2)) :=
    continuous_const.sub (continuous_fst.add continuous_snd)
  exact (kh.continuous.comp continuous_snd).mul
    ((((q.derivative.continuous.comp h1).neg).mul (continuous_snd.pow j)).add
      ((continuous_const.mul (q.continuous.comp h1)).mul (continuous_snd.pow (j - 1))))
private theorem DeltaPoly_add (P R : Polynomial ℝ) (j : ℕ) (u v : ℝ) :
    DeltaPoly (P + R) j u v = DeltaPoly P j u v + DeltaPoly R j u v := by
  unfold DeltaPoly
  simp only [derivative_add, eval_add]
  ring
private theorem DeltaPoly_smul (c : ℝ) (P : Polynomial ℝ) (j : ℕ) (u v : ℝ) :
    DeltaPoly (c • P) j u v = c * DeltaPoly P j u v := by
  unfold DeltaPoly
  simp only [derivative_smul, eval_smul, smul_eq_mul]
  ring
private theorem HDelta_smul (c : ℝ) (q kh : Polynomial ℝ) (j : ℕ) (u : ℝ) :
    HDelta (c • q) kh j u = c * HDelta q kh j u := by
  unfold HDelta
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun v _ => ?_
  rw [DeltaPoly_smul]
  ring
private theorem kapUU_add_left (P₁ P₁' P₂ : Polynomial ℝ) (i j : ℕ) :
    kapUU (P₁ + P₁') P₂ i j = kapUU P₁ P₂ i j + kapUU P₁' P₂ i j := by
  unfold kapUU
  have h1 : Continuous (fun w => DeltaPoly P₁ j w 0 * DeltaPoly P₂ i w 0) :=
    (continuous_DeltaPoly_zero P₁ j).mul (continuous_DeltaPoly_zero P₂ i)
  have h2 : Continuous (fun w => DeltaPoly P₁' j w 0 * DeltaPoly P₂ i w 0) :=
    (continuous_DeltaPoly_zero P₁' j).mul (continuous_DeltaPoly_zero P₂ i)
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [DeltaPoly_add]
  ring
private theorem kapUU_add_right (P₁ P₂ P₂' : Polynomial ℝ) (i j : ℕ) :
    kapUU P₁ (P₂ + P₂') i j = kapUU P₁ P₂ i j + kapUU P₁ P₂' i j := by
  unfold kapUU
  have h1 : Continuous (fun w => DeltaPoly P₁ j w 0 * DeltaPoly P₂ i w 0) :=
    (continuous_DeltaPoly_zero P₁ j).mul (continuous_DeltaPoly_zero P₂ i)
  have h2 : Continuous (fun w => DeltaPoly P₁ j w 0 * DeltaPoly P₂' i w 0) :=
    (continuous_DeltaPoly_zero P₁ j).mul (continuous_DeltaPoly_zero P₂' i)
  rw [← intervalIntegral.integral_add (h1.intervalIntegrable 0 1) (h2.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [DeltaPoly_add]
  ring
private theorem kapUU_smul_left (c : ℝ) (P₁ P₂ : Polynomial ℝ) (i j : ℕ) :
    kapUU (c • P₁) P₂ i j = c * kapUU P₁ P₂ i j := by
  unfold kapUU
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [DeltaPoly_smul]
  ring
private theorem kapUU_smul_right (c : ℝ) (P₁ P₂ : Polynomial ℝ) (i j : ℕ) :
    kapUU P₁ (c • P₂) i j = c * kapUU P₁ P₂ i j := by
  unfold kapUU
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun w _ => ?_
  rw [DeltaPoly_smul]
  ring
private theorem kapMU_scale_left (c : ℝ) (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (i j : ℕ) :
    kapMU (t₁.scale c) P₂ i j = c * kapMU t₁ P₂ i j := by
  unfold kapMU MarkTerm.scale
  dsimp only
  have h1 : (∫ w in (0 : ℝ)..1, HDelta (c • t₁.q) t₁.kh j w * DeltaPoly P₂ i w 0)
      = c * ∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * DeltaPoly P₂ i w 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    rw [HDelta_smul]; ring
  have h2 : (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly (c • t₁.q) j (v + w) 0 * DeltaPoly P₂ i (v + w) 0)
      = c * ∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - v), DeltaPoly (c • t₁.q) j (v + w) 0 * DeltaPoly P₂ i (v + w) 0)
        = c * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      rw [DeltaPoly_smul]; ring
    rw [hi]; ring
  rw [h1, h2]; ring
private theorem kapMU_add_right (t₁ : MarkTerm) (P₂ P₂' : Polynomial ℝ) (i j : ℕ) :
    kapMU t₁ (P₂ + P₂') i j = kapMU t₁ P₂ i j + kapMU t₁ P₂' i j := by
  unfold kapMU
  have c1a : Continuous (fun w => HDelta t₁.q t₁.kh j w * DeltaPoly P₂ i w 0) :=
    (continuous_HDelta t₁.q t₁.kh j).mul (continuous_DeltaPoly_zero P₂ i)
  have c1b : Continuous (fun w => HDelta t₁.q t₁.kh j w * DeltaPoly P₂' i w 0) :=
    (continuous_HDelta t₁.q t₁.kh j).mul (continuous_DeltaPoly_zero P₂' i)
  have h1 : (∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * DeltaPoly (P₂ + P₂') i w 0)
      = (∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * DeltaPoly P₂ i w 0)
        + ∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * DeltaPoly P₂' i w 0 := by
    rw [← intervalIntegral.integral_add (c1a.intervalIntegrable 0 1) (c1b.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun w _ => ?_
    rw [DeltaPoly_add]; ring
  have c2a : Continuous (fun v : ℝ => t₁.kh.eval v
      * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0) :=
    t₁.kh.continuous.mul (T2L.continuous_shift_int _
      ((continuous_DeltaPoly_zero t₁.q j).mul (continuous_DeltaPoly_zero P₂ i)))
  have c2b : Continuous (fun v : ℝ => t₁.kh.eval v
      * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂' i (v + w) 0) :=
    t₁.kh.continuous.mul (T2L.continuous_shift_int _
      ((continuous_DeltaPoly_zero t₁.q j).mul (continuous_DeltaPoly_zero P₂' i)))
  have h2 : (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly (P₂ + P₂') i (v + w) 0)
      = (∫ v in (0 : ℝ)..1, t₁.kh.eval v
          * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0)
        + ∫ v in (0 : ℝ)..1, t₁.kh.eval v
          * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂' i (v + w) 0 := by
    rw [← intervalIntegral.integral_add (c2a.intervalIntegrable 0 1) (c2b.intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have ia : Continuous (fun w : ℝ => DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0) :=
      ((continuous_DeltaPoly_zero t₁.q j).mul (continuous_DeltaPoly_zero P₂ i)).comp
        (continuous_const.add continuous_id)
    have ib : Continuous (fun w : ℝ => DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂' i (v + w) 0) :=
      ((continuous_DeltaPoly_zero t₁.q j).mul (continuous_DeltaPoly_zero P₂' i)).comp
        (continuous_const.add continuous_id)
    have hi : (∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly (P₂ + P₂') i (v + w) 0)
        = (∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0)
          + ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂' i (v + w) 0 := by
      rw [← intervalIntegral.integral_add (ia.intervalIntegrable _ _) (ib.intervalIntegrable _ _)]
      refine intervalIntegral.integral_congr fun w _ => ?_
      rw [DeltaPoly_add]; ring
    rw [hi]; ring
  rw [h1, h2]; ring
private theorem kapMU_smul_right (c : ℝ) (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (i j : ℕ) :
    kapMU t₁ (c • P₂) i j = c * kapMU t₁ P₂ i j := by
  unfold kapMU
  have h1 : (∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * DeltaPoly (c • P₂) i w 0)
      = c * ∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * DeltaPoly P₂ i w 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w _ => ?_
    rw [DeltaPoly_smul]; ring
  have h2 : (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly (c • P₂) i (v + w) 0)
      = c * ∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly (c • P₂) i (v + w) 0)
        = c * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly P₂ i (v + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w _ => ?_
      rw [DeltaPoly_smul]; ring
    rw [hi]; ring
  rw [h1, h2]; ring
private theorem kapMM_scale_left (c : ℝ) (t₁ t₂ : MarkTerm) (i j : ℕ) :
    kapMM (t₁.scale c) t₂ i j = c * kapMM t₁ t₂ i j := by
  unfold kapMM MarkTerm.scale
  dsimp only
  have h1 : (∫ w in (0 : ℝ)..1, HDelta (c • t₁.q) t₁.kh j w * HDelta t₂.q t₂.kh i w)
      = c * ∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * HDelta t₂.q t₂.kh i w := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun w _ => by rw [HDelta_smul]; ring
  have h2 : (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly (c • t₁.q) j (v + w) 0 * HDelta t₂.q t₂.kh i (v + w))
      = c * ∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * HDelta t₂.q t₂.kh i (v + w) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - v), DeltaPoly (c • t₁.q) j (v + w) 0 * HDelta t₂.q t₂.kh i (v + w))
        = c * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * HDelta t₂.q t₂.kh i (v + w) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [DeltaPoly_smul]; ring
    rw [hi]; ring
  have h3 : (∫ w' in (0 : ℝ)..1, t₂.kh.eval w'
        * ∫ w in (0 : ℝ)..(1 - w'), HDelta (c • t₁.q) t₁.kh j (w' + w) * DeltaPoly t₂.q i (w' + w) 0)
      = c * ∫ w' in (0 : ℝ)..1, t₂.kh.eval w'
        * ∫ w in (0 : ℝ)..(1 - w'), HDelta t₁.q t₁.kh j (w' + w) * DeltaPoly t₂.q i (w' + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - w'), HDelta (c • t₁.q) t₁.kh j (w' + w) * DeltaPoly t₂.q i (w' + w) 0)
        = c * ∫ w in (0 : ℝ)..(1 - w'), HDelta t₁.q t₁.kh j (w' + w) * DeltaPoly t₂.q i (w' + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [HDelta_smul]; ring
    rw [hi]; ring
  have h4 : (∫ v in (0 : ℝ)..1, v * t₁.kh.eval v * t₂.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly (c • t₁.q) j (v + w) 0 * DeltaPoly t₂.q i (v + w) 0)
      = c * ∫ v in (0 : ℝ)..1, v * t₁.kh.eval v * t₂.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly t₂.q i (v + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - v), DeltaPoly (c • t₁.q) j (v + w) 0 * DeltaPoly t₂.q i (v + w) 0)
        = c * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly t₂.q i (v + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [DeltaPoly_smul]; ring
    rw [hi]; ring
  have h5 : (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
            * ∫ w in (0 : ℝ)..(1 - v - w'),
                DeltaPoly (c • t₁.q) j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0)
      = c * ∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
            * ∫ w in (0 : ℝ)..(1 - v - w'),
                DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have h5a : (∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
          * ∫ w in (0 : ℝ)..(1 - v - w'),
              DeltaPoly (c • t₁.q) j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0)
        = c * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
          * ∫ w in (0 : ℝ)..(1 - v - w'),
              DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w' _ => ?_
      have h5b : (∫ w in (0 : ℝ)..(1 - v - w'),
            DeltaPoly (c • t₁.q) j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0)
          = c * ∫ w in (0 : ℝ)..(1 - v - w'),
            DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by rw [DeltaPoly_smul]; ring
      rw [h5b]; ring
    rw [h5a]; ring
  rw [h1, h2, h3, h4, h5]; ring
private theorem kapMM_scale_right (c : ℝ) (t₁ t₂ : MarkTerm) (i j : ℕ) :
    kapMM t₁ (t₂.scale c) i j = c * kapMM t₁ t₂ i j := by
  unfold kapMM MarkTerm.scale
  dsimp only
  have h1 : (∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * HDelta (c • t₂.q) t₂.kh i w)
      = c * ∫ w in (0 : ℝ)..1, HDelta t₁.q t₁.kh j w * HDelta t₂.q t₂.kh i w := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun w _ => by rw [HDelta_smul]; ring
  have h2 : (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * HDelta (c • t₂.q) t₂.kh i (v + w))
      = c * ∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * HDelta t₂.q t₂.kh i (v + w) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * HDelta (c • t₂.q) t₂.kh i (v + w))
        = c * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * HDelta t₂.q t₂.kh i (v + w) := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [HDelta_smul]; ring
    rw [hi]; ring
  have h3 : (∫ w' in (0 : ℝ)..1, t₂.kh.eval w'
        * ∫ w in (0 : ℝ)..(1 - w'), HDelta t₁.q t₁.kh j (w' + w) * DeltaPoly (c • t₂.q) i (w' + w) 0)
      = c * ∫ w' in (0 : ℝ)..1, t₂.kh.eval w'
        * ∫ w in (0 : ℝ)..(1 - w'), HDelta t₁.q t₁.kh j (w' + w) * DeltaPoly t₂.q i (w' + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun w' _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - w'), HDelta t₁.q t₁.kh j (w' + w) * DeltaPoly (c • t₂.q) i (w' + w) 0)
        = c * ∫ w in (0 : ℝ)..(1 - w'), HDelta t₁.q t₁.kh j (w' + w) * DeltaPoly t₂.q i (w' + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [DeltaPoly_smul]; ring
    rw [hi]; ring
  have h4 : (∫ v in (0 : ℝ)..1, v * t₁.kh.eval v * t₂.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly (c • t₂.q) i (v + w) 0)
      = c * ∫ v in (0 : ℝ)..1, v * t₁.kh.eval v * t₂.kh.eval v
        * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly t₂.q i (v + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have hi : (∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly (c • t₂.q) i (v + w) 0)
        = c * ∫ w in (0 : ℝ)..(1 - v), DeltaPoly t₁.q j (v + w) 0 * DeltaPoly t₂.q i (v + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun w _ => by rw [DeltaPoly_smul]; ring
    rw [hi]; ring
  have h5 : (∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
            * ∫ w in (0 : ℝ)..(1 - v - w'),
                DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly (c • t₂.q) i (v + w' + w) 0)
      = c * ∫ v in (0 : ℝ)..1, t₁.kh.eval v
        * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
            * ∫ w in (0 : ℝ)..(1 - v - w'),
                DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0 := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun v _ => ?_
    have h5a : (∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
          * ∫ w in (0 : ℝ)..(1 - v - w'),
              DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly (c • t₂.q) i (v + w' + w) 0)
        = c * ∫ w' in (0 : ℝ)..(1 - v), t₂.kh.eval w'
          * ∫ w in (0 : ℝ)..(1 - v - w'),
              DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun w' _ => ?_
      have h5b : (∫ w in (0 : ℝ)..(1 - v - w'),
            DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly (c • t₂.q) i (v + w' + w) 0)
          = c * ∫ w in (0 : ℝ)..(1 - v - w'),
            DeltaPoly t₁.q j (v + w' + w) 0 * DeltaPoly t₂.q i (v + w' + w) 0 := by
        rw [← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr fun w _ => by rw [DeltaPoly_smul]; ring
      rw [h5b]; ring
    rw [h5a]; ring
  rw [h1, h2, h3, h4, h5]; ring
private theorem kapMarked_avg (g₁ g₂ : MarkedTap) (i j : ℕ) :
    kapMarked (avgMarkedTap g₁ g₂) i j
      = (kapMarkedBil g₁ g₁ i j + kapMarkedBil g₁ g₂ i j
        + kapMarkedBil g₂ g₁ i j + kapMarkedBil g₂ g₂ i j) / 4 := by
  unfold kapMarked kapMarkedBil avgMarkedTap
  dsimp only
  have huu : kapUU ((1 / 2 : ℝ) • (g₁.f + g₂.f)) ((1 / 2 : ℝ) • (g₁.f + g₂.f)) i j
      = (kapUU g₁.f g₁.f i j + kapUU g₁.f g₂.f i j + kapUU g₂.f g₁.f i j + kapUU g₂.f g₂.f i j) / 4 := by
    rw [kapUU_smul_left, kapUU_smul_right, kapUU_add_left, kapUU_add_right, kapUU_add_right]; ring
  have hmu : ∀ (l : List MarkTerm) (a b : ℕ),
      ((l.map (MarkTerm.scale (1 / 2))).map fun t => kapMU t ((1 / 2 : ℝ) • (g₁.f + g₂.f)) a b).sum
        = (1 / 4 : ℝ) * ((l.map fun t => kapMU t g₁.f a b).sum + (l.map fun t => kapMU t g₂.f a b).sum) := by
    intro l a b
    rw [List.map_map]
    have hpt : (fun t : MarkTerm => kapMU (t.scale (1 / 2)) ((1 / 2 : ℝ) • (g₁.f + g₂.f)) a b)
        = fun t => (1 / 4 : ℝ) * (kapMU t g₁.f a b + kapMU t g₂.f a b) := by
      funext t
      rw [kapMU_scale_left, kapMU_smul_right, kapMU_add_right]; ring
    change (l.map (fun t => kapMU (t.scale (1 / 2)) ((1 / 2 : ℝ) • (g₁.f + g₂.f)) a b)).sum = _
    rw [hpt, list_sum_map_cmul, list_sum_map_add]
  have hmm : ∀ l₁ l₂ : List MarkTerm,
      ((l₁.map (MarkTerm.scale (1 / 2))).map fun t₁ =>
          ((l₂.map (MarkTerm.scale (1 / 2))).map fun t₂ => kapMM t₁ t₂ i j).sum).sum
        = (1 / 4 : ℝ) * (l₁.map fun t₁ => (l₂.map fun t₂ => kapMM t₁ t₂ i j).sum).sum := by
    intro l₁ l₂
    rw [List.map_map]
    have hpt : (fun t₁ : MarkTerm =>
          ((l₂.map (MarkTerm.scale (1 / 2))).map fun t₂ => kapMM (t₁.scale (1 / 2)) t₂ i j).sum)
        = fun t₁ => (1 / 4 : ℝ) * (l₂.map fun t₂ => kapMM t₁ t₂ i j).sum := by
      funext t₁
      rw [List.map_map]
      have h2 : (fun t₂ : MarkTerm => kapMM (t₁.scale (1 / 2)) (t₂.scale (1 / 2)) i j)
          = fun t₂ => (1 / 4 : ℝ) * kapMM t₁ t₂ i j := by
        funext t₂
        rw [kapMM_scale_left, kapMM_scale_right]; ring
      change (l₂.map (fun t₂ => kapMM (t₁.scale (1 / 2)) (t₂.scale (1 / 2)) i j)).sum = _
      rw [h2, list_sum_map_cmul]
    change (l₁.map (fun t₁ =>
        ((l₂.map (MarkTerm.scale (1 / 2))).map fun t₂ => kapMM (t₁.scale (1 / 2)) t₂ i j).sum)).sum = _
    rw [hpt, list_sum_map_cmul]
  rw [huu, List.map_append, List.sum_append, List.map_append, List.sum_append,
    hmu g₁.marks i j, hmu g₂.marks i j, hmu g₁.marks j i, hmu g₂.marks j i]
  have h4 : ((g₁.marks.map (MarkTerm.scale (1 / 2)) ++ g₂.marks.map (MarkTerm.scale (1 / 2))).map fun t₁ =>
        ((g₁.marks.map (MarkTerm.scale (1 / 2)) ++ g₂.marks.map (MarkTerm.scale (1 / 2))).map fun t₂ =>
          kapMM t₁ t₂ i j).sum).sum
      = (1 / 4 : ℝ) * ((g₁.marks.map fun t₁ => (g₁.marks.map fun t₂ => kapMM t₁ t₂ i j).sum).sum
        + (g₁.marks.map fun t₁ => (g₂.marks.map fun t₂ => kapMM t₁ t₂ i j).sum).sum
        + (g₂.marks.map fun t₁ => (g₁.marks.map fun t₂ => kapMM t₁ t₂ i j).sum).sum
        + (g₂.marks.map fun t₁ => (g₂.marks.map fun t₂ => kapMM t₁ t₂ i j).sum).sum) := by
    simp only [List.map_append, List.sum_append, list_sum_map_add]
    rw [hmm g₁.marks g₁.marks, hmm g₁.marks g₂.marks, hmm g₂.marks g₁.marks, hmm g₂.marks g₂.marks]
    ring
  rw [h4]
  ring
private theorem cMMarked_avg (g₁ g₂ : MarkedTap) (θ : ℝ) :
    cMMarked (avgMarkedTap g₁ g₂) θ
      = (cMMarkedBil g₁ g₁ θ + cMMarkedBil g₁ g₂ θ
        + cMMarkedBil g₂ g₁ θ + cMMarkedBil g₂ g₂ θ) / 4 := by
  unfold cMMarked cMMarkedBil
  simp only [kapMarked_avg]
  ring
private theorem PPPoly_add (P R : Polynomial ℝ) (x : ℝ) :
    PPPoly (P + R) x = PPPoly P x + PPPoly R x := by
  unfold PPPoly
  rw [← intervalIntegral.integral_add (P.continuous.intervalIntegrable 0 x)
    (R.continuous.intervalIntegrable 0 x)]
  exact intervalIntegral.integral_congr fun u _ => by simp
private theorem PPPoly_smul (c : ℝ) (P : Polynomial ℝ) (x : ℝ) :
    PPPoly (c • P) x = c * PPPoly P x := by
  unfold PPPoly
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun u _ => by simp
private theorem m_bilin_add_left (f₁ f₁' g : ℝ → ℝ) (hf₁ : Continuous f₁) (hf₁' : Continuous f₁')
    (hg : Continuous g) (σ₁ σ₂ : ℝ) :
    (∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), (f₁ (1 - σ₁ - u) + f₁' (1 - σ₁ - u)) * g (1 - σ₂ - u))
      = (∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), f₁ (1 - σ₁ - u) * g (1 - σ₂ - u))
        + ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), f₁' (1 - σ₁ - u) * g (1 - σ₂ - u) := by
  have c1 : Continuous (fun u : ℝ => f₁ (1 - σ₁ - u) * g (1 - σ₂ - u)) :=
    (hf₁.comp (continuous_const.sub continuous_id)).mul (hg.comp (continuous_const.sub continuous_id))
  have c2 : Continuous (fun u : ℝ => f₁' (1 - σ₁ - u) * g (1 - σ₂ - u)) :=
    (hf₁'.comp (continuous_const.sub continuous_id)).mul (hg.comp (continuous_const.sub continuous_id))
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun u _ => by ring
private theorem m_bilin_add_right (f g₁ g₂ : ℝ → ℝ) (hf : Continuous f) (hg₁ : Continuous g₁)
    (hg₂ : Continuous g₂) (σ₁ σ₂ : ℝ) :
    (∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), f (1 - σ₁ - u) * (g₁ (1 - σ₂ - u) + g₂ (1 - σ₂ - u)))
      = (∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), f (1 - σ₁ - u) * g₁ (1 - σ₂ - u))
        + ∫ u in (0 : ℝ)..(1 - max σ₁ σ₂), f (1 - σ₁ - u) * g₂ (1 - σ₂ - u) := by
  have c1 : Continuous (fun u : ℝ => f (1 - σ₁ - u) * g₁ (1 - σ₂ - u)) :=
    (hf.comp (continuous_const.sub continuous_id)).mul (hg₁.comp (continuous_const.sub continuous_id))
  have c2 : Continuous (fun u : ℝ => f (1 - σ₁ - u) * g₂ (1 - σ₂ - u)) :=
    (hf.comp (continuous_const.sub continuous_id)).mul (hg₂.comp (continuous_const.sub continuous_id))
  rw [← intervalIntegral.integral_add (c1.intervalIntegrable _ _) (c2.intervalIntegrable _ _)]
  exact intervalIntegral.integral_congr fun u _ => by ring
private theorem lpCore_add_left (P₁ P₁' P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ L₀ ly : ℝ) :
    lpCore (P₁ + P₁') P₂ α₀ β₀ σ₁ σ₂ L₀ ly
      = lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ L₀ ly + lpCore P₁' P₂ α₀ β₀ σ₁ σ₂ L₀ ly := by
  have h00 : m00 (P₁ + P₁') P₂ σ₁ σ₂ = m00 P₁ P₂ σ₁ σ₂ + m00 P₁' P₂ σ₁ σ₂ := by
    unfold m00; simp only [derivative_add, eval_add]
    exact m_bilin_add_left _ _ _ P₁.derivative.continuous P₁'.derivative.continuous P₂.derivative.continuous σ₁ σ₂
  have h10 : m10 (P₁ + P₁') P₂ σ₁ σ₂ = m10 P₁ P₂ σ₁ σ₂ + m10 P₁' P₂ σ₁ σ₂ := by
    unfold m10; simp only [eval_add]
    exact m_bilin_add_left _ _ _ P₁.continuous P₁'.continuous P₂.derivative.continuous σ₁ σ₂
  have h01 : m01 (P₁ + P₁') P₂ σ₁ σ₂ = m01 P₁ P₂ σ₁ σ₂ + m01 P₁' P₂ σ₁ σ₂ := by
    unfold m01; simp only [derivative_add, eval_add]
    exact m_bilin_add_left _ _ _ P₁.derivative.continuous P₁'.derivative.continuous P₂.continuous σ₁ σ₂
  have h11 : m11 (P₁ + P₁') P₂ σ₁ σ₂ = m11 P₁ P₂ σ₁ σ₂ + m11 P₁' P₂ σ₁ σ₂ := by
    unfold m11; simp only [eval_add]
    exact m_bilin_add_left _ _ _ P₁.continuous P₁'.continuous P₂.continuous σ₁ σ₂
  have h02 : m02 (P₁ + P₁') P₂ σ₁ σ₂ = m02 P₁ P₂ σ₁ σ₂ + m02 P₁' P₂ σ₁ σ₂ := by
    unfold m02; simp only [derivative_add, eval_add]
    exact m_bilin_add_left _ _ _ P₁.derivative.continuous P₁'.derivative.continuous (TPL.continuous_PPPoly P₂) σ₁ σ₂
  have h12 : m12 (P₁ + P₁') P₂ σ₁ σ₂ = m12 P₁ P₂ σ₁ σ₂ + m12 P₁' P₂ σ₁ σ₂ := by
    unfold m12; simp only [eval_add]
    exact m_bilin_add_left _ _ _ P₁.continuous P₁'.continuous (TPL.continuous_PPPoly P₂) σ₁ σ₂
  unfold lpCore a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  rw [h00, h10, h01, h11, h02, h12]; ring
private theorem lpCore_add_right (P₁ P₂ P₂' : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ L₀ ly : ℝ) :
    lpCore P₁ (P₂ + P₂') α₀ β₀ σ₁ σ₂ L₀ ly
      = lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ L₀ ly + lpCore P₁ P₂' α₀ β₀ σ₁ σ₂ L₀ ly := by
  have h00 : m00 P₁ (P₂ + P₂') σ₁ σ₂ = m00 P₁ P₂ σ₁ σ₂ + m00 P₁ P₂' σ₁ σ₂ := by
    unfold m00; simp only [derivative_add, eval_add]
    exact m_bilin_add_right _ _ _ P₁.derivative.continuous P₂.derivative.continuous P₂'.derivative.continuous σ₁ σ₂
  have h10 : m10 P₁ (P₂ + P₂') σ₁ σ₂ = m10 P₁ P₂ σ₁ σ₂ + m10 P₁ P₂' σ₁ σ₂ := by
    unfold m10; simp only [derivative_add, eval_add]
    exact m_bilin_add_right _ _ _ P₁.continuous P₂.derivative.continuous P₂'.derivative.continuous σ₁ σ₂
  have h01 : m01 P₁ (P₂ + P₂') σ₁ σ₂ = m01 P₁ P₂ σ₁ σ₂ + m01 P₁ P₂' σ₁ σ₂ := by
    unfold m01; simp only [eval_add]
    exact m_bilin_add_right _ _ _ P₁.derivative.continuous P₂.continuous P₂'.continuous σ₁ σ₂
  have h11 : m11 P₁ (P₂ + P₂') σ₁ σ₂ = m11 P₁ P₂ σ₁ σ₂ + m11 P₁ P₂' σ₁ σ₂ := by
    unfold m11; simp only [eval_add]
    exact m_bilin_add_right _ _ _ P₁.continuous P₂.continuous P₂'.continuous σ₁ σ₂
  have h02 : m02 P₁ (P₂ + P₂') σ₁ σ₂ = m02 P₁ P₂ σ₁ σ₂ + m02 P₁ P₂' σ₁ σ₂ := by
    unfold m02; simp only [PPPoly_add]
    exact m_bilin_add_right _ _ _ P₁.derivative.continuous (TPL.continuous_PPPoly P₂) (TPL.continuous_PPPoly P₂') σ₁ σ₂
  have h12 : m12 P₁ (P₂ + P₂') σ₁ σ₂ = m12 P₁ P₂ σ₁ σ₂ + m12 P₁ P₂' σ₁ σ₂ := by
    unfold m12; simp only [PPPoly_add]
    exact m_bilin_add_right _ _ _ P₁.continuous (TPL.continuous_PPPoly P₂) (TPL.continuous_PPPoly P₂') σ₁ σ₂
  unfold lpCore a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  rw [h00, h10, h01, h11, h02, h12]; ring
private theorem lpCore_smul_left (c : ℝ) (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ L₀ ly : ℝ) :
    lpCore (c • P₁) P₂ α₀ β₀ σ₁ σ₂ L₀ ly = c * lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ L₀ ly := by
  have h00 : m00 (c • P₁) P₂ σ₁ σ₂ = c * m00 P₁ P₂ σ₁ σ₂ := by
    unfold m00; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
  have h10 : m10 (c • P₁) P₂ σ₁ σ₂ = c * m10 P₁ P₂ σ₁ σ₂ := by
    unfold m10; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [eval_smul, smul_eq_mul]; ring
  have h01 : m01 (c • P₁) P₂ σ₁ σ₂ = c * m01 P₁ P₂ σ₁ σ₂ := by
    unfold m01; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
  have h11 : m11 (c • P₁) P₂ σ₁ σ₂ = c * m11 P₁ P₂ σ₁ σ₂ := by
    unfold m11; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [eval_smul, smul_eq_mul]; ring
  have h02 : m02 (c • P₁) P₂ σ₁ σ₂ = c * m02 P₁ P₂ σ₁ σ₂ := by
    unfold m02; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
  have h12 : m12 (c • P₁) P₂ σ₁ σ₂ = c * m12 P₁ P₂ σ₁ σ₂ := by
    unfold m12; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [eval_smul, smul_eq_mul]; ring
  unfold lpCore a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  rw [h00, h10, h01, h11, h02, h12]; ring
private theorem lpCore_smul_right (c : ℝ) (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ L₀ ly : ℝ) :
    lpCore P₁ (c • P₂) α₀ β₀ σ₁ σ₂ L₀ ly = c * lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ L₀ ly := by
  have h00 : m00 P₁ (c • P₂) σ₁ σ₂ = c * m00 P₁ P₂ σ₁ σ₂ := by
    unfold m00; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
  have h10 : m10 P₁ (c • P₂) σ₁ σ₂ = c * m10 P₁ P₂ σ₁ σ₂ := by
    unfold m10; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [derivative_smul, eval_smul, smul_eq_mul]; ring
  have h01 : m01 P₁ (c • P₂) σ₁ σ₂ = c * m01 P₁ P₂ σ₁ σ₂ := by
    unfold m01; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [eval_smul, smul_eq_mul]; ring
  have h11 : m11 P₁ (c • P₂) σ₁ σ₂ = c * m11 P₁ P₂ σ₁ σ₂ := by
    unfold m11; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by simp only [eval_smul, smul_eq_mul]; ring
  have h02 : m02 P₁ (c • P₂) σ₁ σ₂ = c * m02 P₁ P₂ σ₁ σ₂ := by
    unfold m02; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [PPPoly_smul]; ring
  have h12 : m12 P₁ (c • P₂) σ₁ σ₂ = c * m12 P₁ P₂ σ₁ σ₂ := by
    unfold m12; rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [PPPoly_smul]; ring
  unfold lpCore a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  rw [h00, h10, h01, h11, h02, h12]; ring
private theorem lpMU_scale_left (c : ℝ) (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (L₀ ly : ℝ) :
    lpMU (t₁.scale c) P₂ L₀ ly = c * lpMU t₁ P₂ L₀ ly := by
  unfold lpMU MarkTerm.scale
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_smul_left, lpCore_smul_left]; ring
private theorem lpMU_smul_right (c : ℝ) (t₁ : MarkTerm) (P₂ : Polynomial ℝ) (L₀ ly : ℝ) :
    lpMU t₁ (c • P₂) L₀ ly = c * lpMU t₁ P₂ L₀ ly := by
  unfold lpMU
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_smul_right, lpCore_smul_right]; ring
private theorem lpMU_add_right (t₁ : MarkTerm) (P₂ P₂' : Polynomial ℝ) (L₀ ly : ℝ) :
    lpMU t₁ (P₂ + P₂') L₀ ly = lpMU t₁ P₂ L₀ ly + lpMU t₁ P₂' L₀ ly := by
  unfold lpMU
  have hmap1 : Continuous (fun u : ℝ => ((u, (0 : ℝ)), (u, (0 : ℝ)))) :=
    (continuous_id.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_const)
  have hmap2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
    (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
  have k1a := (TPL.continuous_lpCore t₁.q P₂ L₀ ly).comp hmap1
  have k2a := (TPL.continuous_lpCore t₁.q P₂ L₀ ly).comp hmap2
  have k1b := (TPL.continuous_lpCore t₁.q P₂' L₀ ly).comp hmap1
  have k2b := (TPL.continuous_lpCore t₁.q P₂' L₀ ly).comp hmap2
  have ca : Continuous (fun u : ℝ => t₁.kh.eval u * (lpCore t₁.q P₂ u 0 u 0 L₀ ly - lpCore t₁.q P₂ 0 0 u u L₀ ly)) :=
    t₁.kh.continuous.mul (k1a.sub k2a)
  have cb : Continuous (fun u : ℝ => t₁.kh.eval u * (lpCore t₁.q P₂' u 0 u 0 L₀ ly - lpCore t₁.q P₂' 0 0 u u L₀ ly)) :=
    t₁.kh.continuous.mul (k1b.sub k2b)
  rw [← intervalIntegral.integral_add (ca.intervalIntegrable 0 1) (cb.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_add_right, lpCore_add_right]; ring
private theorem lpUM_add_left (P₁ P₁' : Polynomial ℝ) (t₂ : MarkTerm) (L₀ ly : ℝ) :
    lpUM (P₁ + P₁') t₂ L₀ ly = lpUM P₁ t₂ L₀ ly + lpUM P₁' t₂ L₀ ly := by
  unfold lpUM
  have hmap1 : Continuous (fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), u))) :=
    (continuous_const.prodMk continuous_id).prodMk (continuous_const.prodMk continuous_id)
  have hmap2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
    (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
  have k1a := (TPL.continuous_lpCore P₁ t₂.q L₀ ly).comp hmap1
  have k2a := (TPL.continuous_lpCore P₁ t₂.q L₀ ly).comp hmap2
  have k1b := (TPL.continuous_lpCore P₁' t₂.q L₀ ly).comp hmap1
  have k2b := (TPL.continuous_lpCore P₁' t₂.q L₀ ly).comp hmap2
  have ca : Continuous (fun u : ℝ => t₂.kh.eval u * (lpCore P₁ t₂.q 0 u 0 u L₀ ly - lpCore P₁ t₂.q 0 0 u u L₀ ly)) :=
    t₂.kh.continuous.mul (k1a.sub k2a)
  have cb : Continuous (fun u : ℝ => t₂.kh.eval u * (lpCore P₁' t₂.q 0 u 0 u L₀ ly - lpCore P₁' t₂.q 0 0 u u L₀ ly)) :=
    t₂.kh.continuous.mul (k1b.sub k2b)
  rw [← intervalIntegral.integral_add (ca.intervalIntegrable 0 1) (cb.intervalIntegrable 0 1)]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_add_left, lpCore_add_left]; ring
private theorem lpUM_smul_left (c : ℝ) (P₁ : Polynomial ℝ) (t₂ : MarkTerm) (L₀ ly : ℝ) :
    lpUM (c • P₁) t₂ L₀ ly = c * lpUM P₁ t₂ L₀ ly := by
  unfold lpUM
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_smul_left, lpCore_smul_left]; ring
private theorem lpUM_scale_right (c : ℝ) (P₁ : Polynomial ℝ) (t₂ : MarkTerm) (L₀ ly : ℝ) :
    lpUM P₁ (t₂.scale c) L₀ ly = c * lpUM P₁ t₂ L₀ ly := by
  unfold lpUM MarkTerm.scale
  dsimp only
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_smul_right, lpCore_smul_right]; ring
private theorem lpMM_scale_left (c : ℝ) (t₁ t₂ : MarkTerm) (L₀ ly : ℝ) :
    lpMM (t₁.scale c) t₂ L₀ ly = c * lpMM t₁ t₂ L₀ ly := by
  unfold lpMM MarkTerm.scale
  dsimp only
  have h1 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore (c • t₁.q) t₂.q u u' u u' L₀ ly)
      = c * ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' L₀ ly := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u' _ => by rw [lpCore_smul_left]; ring
  have h2 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore (c • t₁.q) t₂.q 0 0 (u + u') (u + u') L₀ ly
            - lpCore (c • t₁.q) t₂.q u 0 (u + u') u' L₀ ly
            - lpCore (c • t₁.q) t₂.q 0 u' u (u + u') L₀ ly))
      = c * ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') L₀ ly
            - lpCore t₁.q t₂.q u 0 (u + u') u' L₀ ly
            - lpCore t₁.q t₂.q 0 u' u (u + u') L₀ ly) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u' _ => by
      rw [lpCore_smul_left, lpCore_smul_left, lpCore_smul_left]; ring
  have h3 : (∫ u in (0 : ℝ)..1,
        (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore (c • t₁.q) t₂.q 0 0 u u L₀ ly)
      = c * ∫ u in (0 : ℝ)..1,
        (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u L₀ ly := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [lpCore_smul_left]; ring
  rw [h1, h2, h3]; ring
private theorem lpMM_scale_right (c : ℝ) (t₁ t₂ : MarkTerm) (L₀ ly : ℝ) :
    lpMM t₁ (t₂.scale c) L₀ ly = c * lpMM t₁ t₂ L₀ ly := by
  unfold lpMM MarkTerm.scale
  dsimp only
  have h1 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q (c • t₂.q) u u' u u' L₀ ly)
      = c * ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' L₀ ly := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u' _ => by rw [lpCore_smul_right]; ring
  have h2 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q (c • t₂.q) 0 0 (u + u') (u + u') L₀ ly
            - lpCore t₁.q (c • t₂.q) u 0 (u + u') u' L₀ ly
            - lpCore t₁.q (c • t₂.q) 0 u' u (u + u') L₀ ly))
      = c * ∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') L₀ ly
            - lpCore t₁.q t₂.q u 0 (u + u') u' L₀ ly
            - lpCore t₁.q t₂.q 0 u' u (u + u') L₀ ly) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u' _ => by
      rw [lpCore_smul_right, lpCore_smul_right, lpCore_smul_right]; ring
  have h3 : (∫ u in (0 : ℝ)..1,
        (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q (c • t₂.q) 0 0 u u L₀ ly)
      = c * ∫ u in (0 : ℝ)..1,
        (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u L₀ ly := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun u _ => by rw [lpCore_smul_right]; ring
  rw [h1, h2, h3]; ring
private theorem leadPolyMarked_avg (g₁ g₂ : MarkedTap) (L₀ ly : ℝ) :
    leadPolyMarked (avgMarkedTap g₁ g₂) L₀ ly
      = (leadPolyBil g₁ g₁ L₀ ly + leadPolyBil g₁ g₂ L₀ ly
        + leadPolyBil g₂ g₁ L₀ ly + leadPolyBil g₂ g₂ L₀ ly) / 4 := by
  unfold leadPolyMarked leadPolyBil avgMarkedTap
  dsimp only
  have hcore : lpCore ((1 / 2 : ℝ) • (g₁.f + g₂.f)) ((1 / 2 : ℝ) • (g₁.f + g₂.f)) 0 0 0 0 L₀ ly
      = (lpCore g₁.f g₁.f 0 0 0 0 L₀ ly + lpCore g₁.f g₂.f 0 0 0 0 L₀ ly
        + lpCore g₂.f g₁.f 0 0 0 0 L₀ ly + lpCore g₂.f g₂.f 0 0 0 0 L₀ ly) / 4 := by
    rw [lpCore_smul_left, lpCore_smul_right, lpCore_add_left, lpCore_add_right, lpCore_add_right]; ring
  have hmu : ∀ l : List MarkTerm,
      ((l.map (MarkTerm.scale (1 / 2))).map fun t => lpMU t ((1 / 2 : ℝ) • (g₁.f + g₂.f)) L₀ ly).sum
        = (1 / 4 : ℝ) * ((l.map fun t => lpMU t g₁.f L₀ ly).sum + (l.map fun t => lpMU t g₂.f L₀ ly).sum) := by
    intro l
    rw [List.map_map]
    have hpt : (fun t : MarkTerm => lpMU (t.scale (1 / 2)) ((1 / 2 : ℝ) • (g₁.f + g₂.f)) L₀ ly)
        = fun t => (1 / 4 : ℝ) * (lpMU t g₁.f L₀ ly + lpMU t g₂.f L₀ ly) := by
      funext t
      rw [lpMU_scale_left, lpMU_smul_right, lpMU_add_right]; ring
    change (l.map (fun t => lpMU (t.scale (1 / 2)) ((1 / 2 : ℝ) • (g₁.f + g₂.f)) L₀ ly)).sum = _
    rw [hpt, list_sum_map_cmul, list_sum_map_add]
  have hum : ∀ l : List MarkTerm,
      ((l.map (MarkTerm.scale (1 / 2))).map fun t => lpUM ((1 / 2 : ℝ) • (g₁.f + g₂.f)) t L₀ ly).sum
        = (1 / 4 : ℝ) * ((l.map fun t => lpUM g₁.f t L₀ ly).sum + (l.map fun t => lpUM g₂.f t L₀ ly).sum) := by
    intro l
    rw [List.map_map]
    have hpt : (fun t : MarkTerm => lpUM ((1 / 2 : ℝ) • (g₁.f + g₂.f)) (t.scale (1 / 2)) L₀ ly)
        = fun t => (1 / 4 : ℝ) * (lpUM g₁.f t L₀ ly + lpUM g₂.f t L₀ ly) := by
      funext t
      rw [lpUM_scale_right, lpUM_smul_left, lpUM_add_left]; ring
    change (l.map (fun t => lpUM ((1 / 2 : ℝ) • (g₁.f + g₂.f)) (t.scale (1 / 2)) L₀ ly)).sum = _
    rw [hpt, list_sum_map_cmul, list_sum_map_add]
  have hmm : ∀ l₁ l₂ : List MarkTerm,
      ((l₁.map (MarkTerm.scale (1 / 2))).map fun t₁ =>
          ((l₂.map (MarkTerm.scale (1 / 2))).map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum
        = (1 / 4 : ℝ) * (l₁.map fun t₁ => (l₂.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum := by
    intro l₁ l₂
    rw [List.map_map]
    have hpt : (fun t₁ : MarkTerm =>
          ((l₂.map (MarkTerm.scale (1 / 2))).map fun t₂ => lpMM (t₁.scale (1 / 2)) t₂ L₀ ly).sum)
        = fun t₁ => (1 / 4 : ℝ) * (l₂.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum := by
      funext t₁
      rw [List.map_map]
      have h2 : (fun t₂ : MarkTerm => lpMM (t₁.scale (1 / 2)) (t₂.scale (1 / 2)) L₀ ly)
          = fun t₂ => (1 / 4 : ℝ) * lpMM t₁ t₂ L₀ ly := by
        funext t₂
        rw [lpMM_scale_left, lpMM_scale_right]; ring
      change (l₂.map (fun t₂ => lpMM (t₁.scale (1 / 2)) (t₂.scale (1 / 2)) L₀ ly)).sum = _
      rw [h2, list_sum_map_cmul]
    change (l₁.map (fun t₁ =>
        ((l₂.map (MarkTerm.scale (1 / 2))).map fun t₂ => lpMM (t₁.scale (1 / 2)) t₂ L₀ ly).sum)).sum = _
    rw [hpt, list_sum_map_cmul]
  rw [hcore, List.map_append, List.sum_append, List.map_append, List.sum_append,
    hmu g₁.marks, hmu g₂.marks, hum g₁.marks, hum g₂.marks]
  have h4 : ((g₁.marks.map (MarkTerm.scale (1 / 2)) ++ g₂.marks.map (MarkTerm.scale (1 / 2))).map fun t₁ =>
        ((g₁.marks.map (MarkTerm.scale (1 / 2)) ++ g₂.marks.map (MarkTerm.scale (1 / 2))).map fun t₂ =>
          lpMM t₁ t₂ L₀ ly).sum).sum
      = (1 / 4 : ℝ) * ((g₁.marks.map fun t₁ => (g₁.marks.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum
        + (g₁.marks.map fun t₁ => (g₂.marks.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum
        + (g₂.marks.map fun t₁ => (g₁.marks.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum
        + (g₂.marks.map fun t₁ => (g₂.marks.map fun t₂ => lpMM t₁ t₂ L₀ ly).sum).sum) := by
    simp only [List.map_append, List.sum_append, list_sum_map_add]
    rw [hmm g₁.marks g₁.marks, hmm g₁.marks g₂.marks, hmm g₂.marks g₁.marks, hmm g₂.marks g₂.marks]
    ring
  rw [h4]
  ring
theorem c2Marked_polar_eq (g₁ g₂ : MarkedTap) (θ : ℝ) :
    2 * c2Marked (avgMarkedTap g₁ g₂) θ + -(1 / 2) * c2Marked g₁ θ + -(1 / 2) * c2Marked g₂ θ
      = c2MarkedPolar g₁ g₂ θ := by
  have hcp : cPMarked (avgMarkedTap g₁ g₂) θ
      = (cPMarkedBil g₁ g₁ θ + cPMarkedBil g₁ g₂ θ + cPMarkedBil g₂ g₁ θ + cPMarkedBil g₂ g₂ θ) / 4 := by
    unfold cPMarked cPMarkedBil
    rw [leadPolyMarked_avg]
    ring
  have h1 : cMMarked g₁ θ = cMMarkedBil g₁ g₁ θ := rfl
  have h2 : cMMarked g₂ θ = cMMarkedBil g₂ g₂ θ := rfl
  have h3 : cPMarked g₁ θ = cPMarkedBil g₁ g₁ θ := rfl
  have h4 : cPMarked g₂ θ = cPMarkedBil g₂ g₂ θ := rfl
  unfold c2Marked c2MarkedPolar
  rw [cMMarked_avg, hcp, h1, h2, h3, h4]
  ring
private theorem re_mul_star_polar (a b : ℂ) :
    (a * star b).re = 2 * ((a + b) / 2 * star ((a + b) / 2)).re
      - (a * star a).re / 2 - (b * star b).re / 2 := by
  simp only [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.add_re,
    Complex.add_im, Complex.div_ofNat_re, Complex.div_ofNat_im]
  ring
theorem marked_cross_moment (hRH : RiemannHypothesis) (g₁ g₂ : MarkedTap) (w : BHB.Weight)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (markedTapDetector g₁ θ T z * star (markedTapDetector g₂ θ T z)).re)
      (c2MarkedPolar g₁ g₂ θ) := by
  have hM := marked_second_moment (avgMarkedTap g₁ g₂) hRH w hθ hθ'
  have hg₁ := marked_second_moment g₁ hRH w hθ hθ'
  have hg₂ := marked_second_moment g₂ hRH w hθ hθ'
  have hc := ((hM.const_mul 2).add (hg₁.const_mul (-(1 / 2)))).add (hg₂.const_mul (-(1 / 2)))
  rw [c2Marked_polar_eq g₁ g₂ θ] at hc
  refine hc.congr fun T z => ?_
  rw [markedTapDetector_avg, re_mul_star_polar (markedTapDetector g₁ θ T z) (markedTapDetector g₂ θ T z)]
  ring
def lpCoreCoeff (r : Fin 5) (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) : ℝ :=
  let M00 := m00 P₁ P₂ σ₁ σ₂
  let M10 := m10 P₁ P₂ σ₁ σ₂
  let M01 := m01 P₁ P₂ σ₁ σ₂
  let M11 := m11 P₁ P₂ σ₁ σ₂
  let M02 := m02 P₁ P₂ σ₁ σ₂
  let M12 := m12 P₁ P₂ σ₁ σ₂
  match r with
  | ⟨0, _⟩ => M00 / 8
  | ⟨1, _⟩ => M00 * (β₀ / 6 - α₀ / 3) - M01 / 6 + M10 / 3
  | ⟨2, _⟩ => M00 * (α₀ ^ 2 / 4 - β₀ ^ 2 / 4) + (3 / 2) * β₀ * M01 - M02 / 2 - (1 / 2) * α₀ * M10
  | ⟨3, _⟩ => -(1 / 2) * α₀ ^ 2 * β₀ * M00
      + (-(1 / 2) * β₀ ^ 2 - 2 * α₀ * β₀ + (1 / 2) * α₀ ^ 2) * M01
      + (α₀ + β₀) * M02 + α₀ * β₀ * M10 + (2 * β₀ - α₀) * M11 - M12
  | ⟨4, _⟩ => ((1 / 24) * β₀ ^ 4 - (1 / 6) * α₀ * β₀ ^ 3 + (1 / 4) * α₀ ^ 2 * β₀ ^ 2
        + (1 / 3) * α₀ ^ 3 * β₀ - (1 / 24) * α₀ ^ 4) * M00
      + (-(1 / 3) * β₀ ^ 3 + α₀ * β₀ ^ 2 + (1 / 2) * α₀ ^ 2 * β₀ - (1 / 3) * α₀ ^ 3) * M01
      + ((1 / 2) * β₀ ^ 2 - α₀ * β₀ - (1 / 2) * α₀ ^ 2) * M02
      + ((1 / 6) * β₀ ^ 3 - (1 / 2) * α₀ * β₀ ^ 2 - α₀ ^ 2 * β₀ + (1 / 6) * α₀ ^ 3) * M10
      + (-β₀ ^ 2 - α₀ * β₀ + α₀ ^ 2) * M11
      + (α₀ + β₀) * M12
theorem lpCore_laurent (P₁ P₂ : Polynomial ℝ) (α₀ β₀ σ₁ σ₂ : ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    lpCore P₁ P₂ α₀ β₀ σ₁ σ₂ 1 θ
      = lpCoreCoeff 0 P₁ P₂ α₀ β₀ σ₁ σ₂ / θ
      + lpCoreCoeff 1 P₁ P₂ α₀ β₀ σ₁ σ₂
      + lpCoreCoeff 2 P₁ P₂ α₀ β₀ σ₁ σ₂ * θ
      + lpCoreCoeff 3 P₁ P₂ α₀ β₀ σ₁ σ₂ * θ ^ 2
      + lpCoreCoeff 4 P₁ P₂ α₀ β₀ σ₁ σ₂ * θ ^ 3 := by
  unfold lpCore lpCoreCoeff a5Core b5Core a4Core b4Core a3Core b3Core a2Core b2Core
  field_simp [hθ]
  ring
theorem continuous_lpCoreCoeff (r : Fin 5) (P₁ P₂ : Polynomial ℝ) :
    Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => lpCoreCoeff r P₁ P₂ q.1.1 q.1.2 q.2.1 q.2.2) := by
  have c00 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m00 P₁ P₂ q.2.1 q.2.2) :=
    (TPL.continuous_m00 P₁ P₂).comp continuous_snd
  have c10 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m10 P₁ P₂ q.2.1 q.2.2) :=
    (TPL.continuous_m10 P₁ P₂).comp continuous_snd
  have c01 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m01 P₁ P₂ q.2.1 q.2.2) :=
    (TPL.continuous_m01 P₁ P₂).comp continuous_snd
  have c11 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m11 P₁ P₂ q.2.1 q.2.2) :=
    (TPL.continuous_m11 P₁ P₂).comp continuous_snd
  have c02 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m02 P₁ P₂ q.2.1 q.2.2) :=
    (TPL.continuous_m02 P₁ P₂).comp continuous_snd
  have c12 : Continuous (fun q : (ℝ × ℝ) × (ℝ × ℝ) => m12 P₁ P₂ q.2.1 q.2.2) :=
    (TPL.continuous_m12 P₁ P₂).comp continuous_snd
  fin_cases r <;> (unfold lpCoreCoeff; dsimp only; fun_prop)
def lpMUCoeff (r : Fin 5) (t₁ : MarkTerm) (P₂ : Polynomial ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, t₁.kh.eval u * (lpCoreCoeff r t₁.q P₂ u 0 u 0 - lpCoreCoeff r t₁.q P₂ 0 0 u u)
def lpUMCoeff (r : Fin 5) (P₁ : Polynomial ℝ) (t₂ : MarkTerm) : ℝ :=
  ∫ u in (0 : ℝ)..1, t₂.kh.eval u * (lpCoreCoeff r P₁ t₂.q 0 u 0 u - lpCoreCoeff r P₁ t₂.q 0 0 u u)
def lpMMCoeff (r : Fin 5) (t₁ t₂ : MarkTerm) : ℝ :=
  (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
      t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff r t₁.q t₂.q u u' u u')
  + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
      t₁.kh.eval u * t₂.kh.eval u'
        * (lpCoreCoeff r t₁.q t₂.q 0 0 (u + u') (u + u')
          - lpCoreCoeff r t₁.q t₂.q u 0 (u + u') u'
          - lpCoreCoeff r t₁.q t₂.q 0 u' u (u + u')))
  + (∫ u in (0 : ℝ)..1,
      (u * t₁.kh.eval u * t₂.kh.eval u) * lpCoreCoeff r t₁.q t₂.q 0 0 u u)
def leadPolyBilCoeff (r : Fin 5) (g₁ g₂ : MarkedTap) : ℝ :=
  lpCoreCoeff r g₁.f g₂.f 0 0 0 0
    + (g₁.marks.map fun t₁ => lpMUCoeff r t₁ g₂.f).sum
    + (g₂.marks.map fun t₂ => lpUMCoeff r g₁.f t₂).sum
    + (g₁.marks.map fun t₁ => (g₂.marks.map fun t₂ => lpMMCoeff r t₁ t₂).sum).sum
def cMMarkedBilCoeff (r : Fin 5) (g₁ g₂ : MarkedTap) : ℝ :=
  match r with
  | ⟨0, _⟩ => kapMarkedBil g₁ g₂ 0 0 / 3
  | ⟨1, _⟩ => -(kapMarkedBil g₁ g₂ 1 0 + kapMarkedBil g₁ g₂ 0 1) / 2
  | ⟨2, _⟩ => kapMarkedBil g₁ g₂ 1 1
  | ⟨3, _⟩ => (kapMarkedBil g₁ g₂ 3 0 + kapMarkedBil g₁ g₂ 0 3) / 6
      - (kapMarkedBil g₁ g₂ 2 1 + kapMarkedBil g₁ g₂ 1 2) / 2
  | ⟨4, _⟩ => 0
def c2PolarCoeff (r : Fin 5) (g₁ g₂ : MarkedTap) : ℝ :=
  (cMMarkedBilCoeff r g₁ g₂ + cMMarkedBilCoeff r g₂ g₁) / 2
    - (leadPolyBilCoeff r g₁ g₂ + leadPolyBilCoeff r g₂ g₁)
private theorem integral_laurent5 {a b : ℝ} {f0 f1 f2 f3 f4 : ℝ → ℝ}
    (h0 : Continuous f0) (h1 : Continuous f1) (h2 : Continuous f2)
    (h3 : Continuous f3) (h4 : Continuous f4) (θ : ℝ) :
    (∫ u in a..b, f0 u / θ + f1 u + f2 u * θ + f3 u * θ ^ 2 + f4 u * θ ^ 3)
      = (∫ u in a..b, f0 u) / θ + (∫ u in a..b, f1 u) + (∫ u in a..b, f2 u) * θ
        + (∫ u in a..b, f3 u) * θ ^ 2 + (∫ u in a..b, f4 u) * θ ^ 3 := by
  have i0 : IntervalIntegrable (fun u => f0 u / θ) volume a b := (h0.div_const θ).intervalIntegrable a b
  have i1 : IntervalIntegrable f1 volume a b := h1.intervalIntegrable a b
  have i2 : IntervalIntegrable (fun u => f2 u * θ) volume a b := (h2.mul_const θ).intervalIntegrable a b
  have i3 : IntervalIntegrable (fun u => f3 u * θ ^ 2) volume a b := (h3.mul_const (θ ^ 2)).intervalIntegrable a b
  have i4 : IntervalIntegrable (fun u => f4 u * θ ^ 3) volume a b := (h4.mul_const (θ ^ 3)).intervalIntegrable a b
  rw [intervalIntegral.integral_add (((i0.add i1).add i2).add i3) i4,
    intervalIntegral.integral_add ((i0.add i1).add i2) i3,
    intervalIntegral.integral_add (i0.add i1) i2,
    intervalIntegral.integral_add i0 i1,
    intervalIntegral.integral_div, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const]
private theorem lpMU_laurent (t₁ : MarkTerm) (P₂ : Polynomial ℝ) {θ : ℝ} (hθ : θ ≠ 0) :
    lpMU t₁ P₂ 1 θ
      = lpMUCoeff 0 t₁ P₂ / θ + lpMUCoeff 1 t₁ P₂ + lpMUCoeff 2 t₁ P₂ * θ
        + lpMUCoeff 3 t₁ P₂ * θ ^ 2 + lpMUCoeff 4 t₁ P₂ * θ ^ 3 := by
  have hc : ∀ r : Fin 5, Continuous (fun u : ℝ =>
      t₁.kh.eval u * (lpCoreCoeff r t₁.q P₂ u 0 u 0 - lpCoreCoeff r t₁.q P₂ 0 0 u u)) := fun r => by
    have m1 : Continuous (fun u : ℝ => ((u, (0 : ℝ)), (u, (0 : ℝ)))) :=
      (continuous_id.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_const)
    have m2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
      (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
    have h1 := (continuous_lpCoreCoeff r t₁.q P₂).comp m1
    have h2 := (continuous_lpCoreCoeff r t₁.q P₂).comp m2
    exact t₁.kh.continuous.mul (h1.sub h2)
  unfold lpMU lpMUCoeff
  rw [← integral_laurent5 (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) θ]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_laurent t₁.q P₂ u 0 u 0 hθ, lpCore_laurent t₁.q P₂ 0 0 u u hθ]
  ring
private theorem lpUM_laurent (P₁ : Polynomial ℝ) (t₂ : MarkTerm) {θ : ℝ} (hθ : θ ≠ 0) :
    lpUM P₁ t₂ 1 θ
      = lpUMCoeff 0 P₁ t₂ / θ + lpUMCoeff 1 P₁ t₂ + lpUMCoeff 2 P₁ t₂ * θ
        + lpUMCoeff 3 P₁ t₂ * θ ^ 2 + lpUMCoeff 4 P₁ t₂ * θ ^ 3 := by
  have hc : ∀ r : Fin 5, Continuous (fun u : ℝ =>
      t₂.kh.eval u * (lpCoreCoeff r P₁ t₂.q 0 u 0 u - lpCoreCoeff r P₁ t₂.q 0 0 u u)) := fun r => by
    have m1 : Continuous (fun u : ℝ => (((0 : ℝ), u), ((0 : ℝ), u))) :=
      (continuous_const.prodMk continuous_id).prodMk (continuous_const.prodMk continuous_id)
    have m2 : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
      (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
    have h1 := (continuous_lpCoreCoeff r P₁ t₂.q).comp m1
    have h2 := (continuous_lpCoreCoeff r P₁ t₂.q).comp m2
    exact t₂.kh.continuous.mul (h1.sub h2)
  unfold lpUM lpUMCoeff
  rw [← integral_laurent5 (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) θ]
  refine intervalIntegral.integral_congr fun u _ => ?_
  rw [lpCore_laurent P₁ t₂.q 0 u 0 u hθ, lpCore_laurent P₁ t₂.q 0 0 u u hθ]
  ring
private theorem lpMM_laurent (t₁ t₂ : MarkTerm) {θ : ℝ} (hθ : θ ≠ 0) :
    lpMM t₁ t₂ 1 θ
      = lpMMCoeff 0 t₁ t₂ / θ + lpMMCoeff 1 t₁ t₂ + lpMMCoeff 2 t₁ t₂ * θ
        + lpMMCoeff 3 t₁ t₂ * θ ^ 2 + lpMMCoeff 4 t₁ t₂ * θ ^ 3 := by
  have h1c_in : ∀ r : Fin 5, Continuous (fun p : ℝ × ℝ =>
      t₁.kh.eval p.1 * t₂.kh.eval p.2 * lpCoreCoeff r t₁.q t₂.q p.1 p.2 p.1 p.2) := fun r => by
    have m : Continuous (fun p : ℝ × ℝ => ((p.1, p.2), (p.1, p.2))) :=
      (continuous_fst.prodMk continuous_snd).prodMk (continuous_fst.prodMk continuous_snd)
    have h := (continuous_lpCoreCoeff r t₁.q t₂.q).comp m
    exact ((t₁.kh.continuous.comp continuous_fst).mul (t₂.kh.continuous.comp continuous_snd)).mul h
  have h1c_out : ∀ r : Fin 5, Continuous (fun u : ℝ =>
      ∫ u' in (0 : ℝ)..1, t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff r t₁.q t₂.q u u' u u') := fun r =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u u' => t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff r t₁.q t₂.q u u' u u')
      (h1c_in r) continuous_const
  have hT1 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1,
        t₁.kh.eval u * t₂.kh.eval u' * lpCore t₁.q t₂.q u u' u u' 1 θ)
      = (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff 0 t₁.q t₂.q u u' u u') / θ
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff 1 t₁.q t₂.q u u' u u')
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff 2 t₁.q t₂.q u u' u u') * θ
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff 3 t₁.q t₂.q u u' u u') * θ ^ 2
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..1, t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff 4 t₁.q t₂.q u u' u u') * θ ^ 3 := by
    rw [← integral_laurent5 (h1c_out 0) (h1c_out 1) (h1c_out 2) (h1c_out 3) (h1c_out 4) θ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hc' : ∀ r : Fin 5, Continuous (fun u' : ℝ =>
        t₁.kh.eval u * t₂.kh.eval u' * lpCoreCoeff r t₁.q t₂.q u u' u u') := fun r =>
      (h1c_in r).comp (continuous_const.prodMk continuous_id)
    rw [← integral_laurent5 (hc' 0) (hc' 1) (hc' 2) (hc' 3) (hc' 4) θ]
    refine intervalIntegral.integral_congr fun u' _ => ?_
    rw [lpCore_laurent t₁.q t₂.q u u' u u' hθ]; ring
  have h2c_in : ∀ r : Fin 5, Continuous (fun p : ℝ × ℝ =>
      t₁.kh.eval p.1 * t₂.kh.eval p.2
        * (lpCoreCoeff r t₁.q t₂.q 0 0 (p.1 + p.2) (p.1 + p.2)
          - lpCoreCoeff r t₁.q t₂.q p.1 0 (p.1 + p.2) p.2
          - lpCoreCoeff r t₁.q t₂.q 0 p.2 p.1 (p.1 + p.2))) := fun r => by
    have m1 : Continuous (fun p : ℝ × ℝ => (((0 : ℝ), (0 : ℝ)), (p.1 + p.2, p.1 + p.2))) :=
      (continuous_const.prodMk continuous_const).prodMk ((continuous_fst.add continuous_snd).prodMk (continuous_fst.add continuous_snd))
    have m2 : Continuous (fun p : ℝ × ℝ => ((p.1, (0 : ℝ)), (p.1 + p.2, p.2))) :=
      (continuous_fst.prodMk continuous_const).prodMk ((continuous_fst.add continuous_snd).prodMk continuous_snd)
    have m3 : Continuous (fun p : ℝ × ℝ => (((0 : ℝ), p.2), (p.1, p.1 + p.2))) :=
      (continuous_const.prodMk continuous_snd).prodMk (continuous_fst.prodMk (continuous_fst.add continuous_snd))
    have k1 := (continuous_lpCoreCoeff r t₁.q t₂.q).comp m1
    have k2 := (continuous_lpCoreCoeff r t₁.q t₂.q).comp m2
    have k3 := (continuous_lpCoreCoeff r t₁.q t₂.q).comp m3
    exact ((t₁.kh.continuous.comp continuous_fst).mul (t₂.kh.continuous.comp continuous_snd)).mul ((k1.sub k2).sub k3)
  have h2c_out : ∀ r : Fin 5, Continuous (fun u : ℝ =>
      ∫ u' in (0 : ℝ)..(1 - u), t₁.kh.eval u * t₂.kh.eval u'
        * (lpCoreCoeff r t₁.q t₂.q 0 0 (u + u') (u + u')
          - lpCoreCoeff r t₁.q t₂.q u 0 (u + u') u'
          - lpCoreCoeff r t₁.q t₂.q 0 u' u (u + u'))) := fun r =>
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun u u' => t₁.kh.eval u * t₂.kh.eval u'
        * (lpCoreCoeff r t₁.q t₂.q 0 0 (u + u') (u + u')
          - lpCoreCoeff r t₁.q t₂.q u 0 (u + u') u'
          - lpCoreCoeff r t₁.q t₂.q 0 u' u (u + u')))
      (h2c_in r) (continuous_const.sub continuous_id)
  have hT2 : (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u),
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCore t₁.q t₂.q 0 0 (u + u') (u + u') 1 θ
            - lpCore t₁.q t₂.q u 0 (u + u') u' 1 θ
            - lpCore t₁.q t₂.q 0 u' u (u + u') 1 θ))
      = (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), t₁.kh.eval u * t₂.kh.eval u'
            * (lpCoreCoeff 0 t₁.q t₂.q 0 0 (u + u') (u + u') - lpCoreCoeff 0 t₁.q t₂.q u 0 (u + u') u' - lpCoreCoeff 0 t₁.q t₂.q 0 u' u (u + u'))) / θ
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), t₁.kh.eval u * t₂.kh.eval u'
            * (lpCoreCoeff 1 t₁.q t₂.q 0 0 (u + u') (u + u') - lpCoreCoeff 1 t₁.q t₂.q u 0 (u + u') u' - lpCoreCoeff 1 t₁.q t₂.q 0 u' u (u + u')))
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), t₁.kh.eval u * t₂.kh.eval u'
            * (lpCoreCoeff 2 t₁.q t₂.q 0 0 (u + u') (u + u') - lpCoreCoeff 2 t₁.q t₂.q u 0 (u + u') u' - lpCoreCoeff 2 t₁.q t₂.q 0 u' u (u + u'))) * θ
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), t₁.kh.eval u * t₂.kh.eval u'
            * (lpCoreCoeff 3 t₁.q t₂.q 0 0 (u + u') (u + u') - lpCoreCoeff 3 t₁.q t₂.q u 0 (u + u') u' - lpCoreCoeff 3 t₁.q t₂.q 0 u' u (u + u'))) * θ ^ 2
        + (∫ u in (0 : ℝ)..1, ∫ u' in (0 : ℝ)..(1 - u), t₁.kh.eval u * t₂.kh.eval u'
            * (lpCoreCoeff 4 t₁.q t₂.q 0 0 (u + u') (u + u') - lpCoreCoeff 4 t₁.q t₂.q u 0 (u + u') u' - lpCoreCoeff 4 t₁.q t₂.q 0 u' u (u + u'))) * θ ^ 3 := by
    rw [← integral_laurent5 (h2c_out 0) (h2c_out 1) (h2c_out 2) (h2c_out 3) (h2c_out 4) θ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    have hc' : ∀ r : Fin 5, Continuous (fun u' : ℝ =>
        t₁.kh.eval u * t₂.kh.eval u'
          * (lpCoreCoeff r t₁.q t₂.q 0 0 (u + u') (u + u')
            - lpCoreCoeff r t₁.q t₂.q u 0 (u + u') u'
            - lpCoreCoeff r t₁.q t₂.q 0 u' u (u + u'))) := fun r =>
      (h2c_in r).comp (continuous_const.prodMk continuous_id)
    rw [← integral_laurent5 (hc' 0) (hc' 1) (hc' 2) (hc' 3) (hc' 4) θ]
    refine intervalIntegral.integral_congr fun u' _ => ?_
    rw [lpCore_laurent t₁.q t₂.q 0 0 (u + u') (u + u') hθ,
      lpCore_laurent t₁.q t₂.q u 0 (u + u') u' hθ,
      lpCore_laurent t₁.q t₂.q 0 u' u (u + u') hθ]
    ring
  have h3c : ∀ r : Fin 5, Continuous (fun u : ℝ =>
      (u * t₁.kh.eval u * t₂.kh.eval u) * lpCoreCoeff r t₁.q t₂.q 0 0 u u) := fun r => by
    have m : Continuous (fun u : ℝ => (((0 : ℝ), (0 : ℝ)), (u, u))) :=
      (continuous_const.prodMk continuous_const).prodMk (continuous_id.prodMk continuous_id)
    have h := (continuous_lpCoreCoeff r t₁.q t₂.q).comp m
    exact ((continuous_id.mul t₁.kh.continuous).mul t₂.kh.continuous).mul h
  have hT3 : (∫ u in (0 : ℝ)..1,
        (u * t₁.kh.eval u * t₂.kh.eval u) * lpCore t₁.q t₂.q 0 0 u u 1 θ)
      = (∫ u in (0 : ℝ)..1, (u * t₁.kh.eval u * t₂.kh.eval u) * lpCoreCoeff 0 t₁.q t₂.q 0 0 u u) / θ
        + (∫ u in (0 : ℝ)..1, (u * t₁.kh.eval u * t₂.kh.eval u) * lpCoreCoeff 1 t₁.q t₂.q 0 0 u u)
        + (∫ u in (0 : ℝ)..1, (u * t₁.kh.eval u * t₂.kh.eval u) * lpCoreCoeff 2 t₁.q t₂.q 0 0 u u) * θ
        + (∫ u in (0 : ℝ)..1, (u * t₁.kh.eval u * t₂.kh.eval u) * lpCoreCoeff 3 t₁.q t₂.q 0 0 u u) * θ ^ 2
        + (∫ u in (0 : ℝ)..1, (u * t₁.kh.eval u * t₂.kh.eval u) * lpCoreCoeff 4 t₁.q t₂.q 0 0 u u) * θ ^ 3 := by
    rw [← integral_laurent5 (h3c 0) (h3c 1) (h3c 2) (h3c 3) (h3c 4) θ]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [lpCore_laurent t₁.q t₂.q 0 0 u u hθ]; ring
  unfold lpMM lpMMCoeff
  rw [hT1, hT2, hT3]
  ring
private theorem list_sum_laurent5 {α : Type*} (l : List α) (F : α → ℝ) (C : Fin 5 → α → ℝ) (θ : ℝ)
    (h : ∀ x ∈ l, F x = C 0 x / θ + C 1 x + C 2 x * θ + C 3 x * θ ^ 2 + C 4 x * θ ^ 3) :
    (l.map F).sum = (l.map (C 0)).sum / θ + (l.map (C 1)).sum + (l.map (C 2)).sum * θ
      + (l.map (C 3)).sum * θ ^ 2 + (l.map (C 4)).sum * θ ^ 3 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    ring
theorem leadPolyBil_laurent (g₁ g₂ : MarkedTap) {θ : ℝ} (hθ : θ ≠ 0) :
    leadPolyBil g₁ g₂ 1 θ
      = leadPolyBilCoeff 0 g₁ g₂ / θ
      + leadPolyBilCoeff 1 g₁ g₂
      + leadPolyBilCoeff 2 g₁ g₂ * θ
      + leadPolyBilCoeff 3 g₁ g₂ * θ ^ 2
      + leadPolyBilCoeff 4 g₁ g₂ * θ ^ 3 := by
  unfold leadPolyBil leadPolyBilCoeff
  rw [lpCore_laurent g₁.f g₂.f 0 0 0 0 hθ,
    list_sum_laurent5 g₁.marks (fun t₁ => lpMU t₁ g₂.f 1 θ) (fun r t₁ => lpMUCoeff r t₁ g₂.f) θ
      (fun t₁ _ => lpMU_laurent t₁ g₂.f hθ),
    list_sum_laurent5 g₂.marks (fun t₂ => lpUM g₁.f t₂ 1 θ) (fun r t₂ => lpUMCoeff r g₁.f t₂) θ
      (fun t₂ _ => lpUM_laurent g₁.f t₂ hθ),
    list_sum_laurent5 g₁.marks
      (fun t₁ => (g₂.marks.map fun t₂ => lpMM t₁ t₂ 1 θ).sum)
      (fun r t₁ => (g₂.marks.map fun t₂ => lpMMCoeff r t₁ t₂).sum) θ
      (fun t₁ _ => list_sum_laurent5 g₂.marks (fun t₂ => lpMM t₁ t₂ 1 θ)
        (fun r t₂ => lpMMCoeff r t₁ t₂) θ (fun t₂ _ => lpMM_laurent t₁ t₂ hθ))]
  ring
theorem c2MarkedPolar_laurent (g₁ g₂ : MarkedTap) {θ : ℝ} (hθ : θ ≠ 0) :
    c2MarkedPolar g₁ g₂ θ
      = c2PolarCoeff 0 g₁ g₂ / θ
      + c2PolarCoeff 1 g₁ g₂
      + c2PolarCoeff 2 g₁ g₂ * θ
      + c2PolarCoeff 3 g₁ g₂ * θ ^ 2
      + c2PolarCoeff 4 g₁ g₂ * θ ^ 3 := by
  unfold c2MarkedPolar cMMarkedBil cPMarkedBil c2PolarCoeff cMMarkedBilCoeff
  rw [leadPolyBil_laurent g₁ g₂ hθ, leadPolyBil_laurent g₂ g₁ hθ]
  field_simp [hθ]
  ring
theorem continuousAt_c2MarkedPolar (g₁ g₂ : MarkedTap) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    ContinuousAt (fun θ => c2MarkedPolar g₁ g₂ θ) θ₀ := by
  have heq : (fun θ : ℝ => c2PolarCoeff 0 g₁ g₂ / θ + c2PolarCoeff 1 g₁ g₂
        + c2PolarCoeff 2 g₁ g₂ * θ + c2PolarCoeff 3 g₁ g₂ * θ ^ 2 + c2PolarCoeff 4 g₁ g₂ * θ ^ 3)
      =ᶠ[𝓝 θ₀] fun θ => c2MarkedPolar g₁ g₂ θ := by
    filter_upwards [isOpen_ne.mem_nhds hθ₀] with θ hθ
    exact (c2MarkedPolar_laurent g₁ g₂ hθ).symm
  refine ContinuousAt.congr ?_ heq
  have hinv : ContinuousAt (fun θ : ℝ => c2PolarCoeff 0 g₁ g₂ / θ) θ₀ :=
    continuousAt_const.div continuousAt_id hθ₀
  have hpoly : ContinuousAt (fun θ : ℝ => c2PolarCoeff 1 g₁ g₂
        + c2PolarCoeff 2 g₁ g₂ * θ + c2PolarCoeff 3 g₁ g₂ * θ ^ 2 + c2PolarCoeff 4 g₁ g₂ * θ ^ 3) θ₀ := by
    fun_prop
  have hsum : ContinuousAt (fun θ : ℝ => c2PolarCoeff 0 g₁ g₂ / θ
        + (c2PolarCoeff 1 g₁ g₂ + c2PolarCoeff 2 g₁ g₂ * θ
          + c2PolarCoeff 3 g₁ g₂ * θ ^ 2 + c2PolarCoeff 4 g₁ g₂ * θ ^ 3)) θ₀ :=
    hinv.add hpoly
  exact hsum.congr (Filter.Eventually.of_forall fun θ => by ring)
def detectorMarked (j c : ℕ) (θ T : ℝ) (s : ℂ) : ℂ :=
  if c = 0 then Distinct67.detector (monoTapPoly j θ) θ T s
  else markedDetectorMono j c θ T s
def markedTapOf (j c : ℕ) : MarkedTap :=
  if hj : 1 ≤ j then
    if hc : 1 ≤ c then markedMonoTap j c hj hc else stdMonoTap j hj
  else
    stdMonoTap 1 le_rfl
def markedScale (j c : ℕ) (θ : ℝ) : ℝ :=
  if c = 0 then ((j : ℝ) + 1) * θ ^ j
  else 6 * ((j : ℝ) + 1) * θ ^ (j + c)
def Q_bhb_real (j₁ c₁ j₂ c₂ : ℕ) (θ : ℝ) : ℝ :=
  markedScale j₁ c₁ θ * markedScale j₂ c₂ θ *
    c2MarkedPolar (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) θ
def specJ : DetectorSpec → ℕ
  | .std j => j
  | .mk1 j _ => j
def specC : DetectorSpec → ℕ
  | .std _ => 0
  | .mk1 _ c => c
def specValid : DetectorSpec → Prop
  | .std j => 1 ≤ j
  | .mk1 j c => 1 ≤ j ∧ 1 ≤ c
def specScale (s : DetectorSpec) (θ : ℝ) : ℝ :=
  match s with
  | .std j => (j : ℝ) + 1
  | .mk1 j c => 6 * ((j : ℝ) + 1) * θ ^ (j + c)
def specFactor (s : DetectorSpec) (θ : ℝ) : ℝ :=
  match s with
  | .std j => θ⁻¹ ^ j
  | .mk1 _ _ => 1
def Q_spec_real (s₁ s₂ : DetectorSpec) (θ : ℝ) : ℝ :=
  specScale s₁ θ * specScale s₂ θ *
    c2MarkedPolar (markedTapOf (specJ s₁) (specC s₁)) (markedTapOf (specJ s₂) (specC s₂)) θ
theorem Q_spec_real_eq_factor_mul_Q_bhb (s₁ s₂ : DetectorSpec) (hs₁ : specValid s₁)
    (hs₂ : specValid s₂) {θ : ℝ} (hθ : θ ≠ 0) :
    Q_spec_real s₁ s₂ θ
      = specFactor s₁ θ * specFactor s₂ θ
          * Q_bhb_real (specJ s₁) (specC s₁) (specJ s₂) (specC s₂) θ := by
  have hsc : ∀ s : DetectorSpec, specValid s →
      specScale s θ = specFactor s θ * markedScale (specJ s) (specC s) θ := by
    intro s hs
    cases s with
    | std j =>
      simp only [specScale, specFactor, markedScale, specJ, specC, ↓reduceIte]
      rw [inv_pow]
      field_simp [pow_ne_zero j hθ]
    | mk1 j c =>
      obtain ⟨_, hc⟩ := hs
      have hc0 : c ≠ 0 := by omega
      simp only [specScale, specFactor, markedScale, specJ, specC, hc0, ↓reduceIte, one_mul]
  unfold Q_spec_real Q_bhb_real
  rw [hsc s₁ hs₁, hsc s₂ hs₂]
  ring
theorem Q_bhb_real_poly {j₁ c₁ j₂ c₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) (θ : ℝ) :
    Q_bhb_real j₁ c₁ j₂ c₂ θ
      = let A : ℝ := (if c₁ = 0 then (j₁ : ℝ) + 1 else 6 * ((j₁ : ℝ) + 1))
            * (if c₂ = 0 then (j₂ : ℝ) + 1 else 6 * ((j₂ : ℝ) + 1))
        let d : ℕ := j₁ + c₁ + j₂ + c₂
        let g₁ := markedTapOf j₁ c₁
        let g₂ := markedTapOf j₂ c₂
        A * (c2PolarCoeff 0 g₁ g₂ * θ ^ (d - 1)
          + c2PolarCoeff 1 g₁ g₂ * θ ^ d
          + c2PolarCoeff 2 g₁ g₂ * θ ^ (d + 1)
          + c2PolarCoeff 3 g₁ g₂ * θ ^ (d + 2)
          + c2PolarCoeff 4 g₁ g₂ * θ ^ (d + 3)) := by
  dsimp only
  have hd1 : 1 ≤ j₁ + c₁ + j₂ + c₂ := by omega
  have hsc_pow : markedScale j₁ c₁ θ * markedScale j₂ c₂ θ
      = ((if c₁ = 0 then (j₁ : ℝ) + 1 else 6 * ((j₁ : ℝ) + 1))
          * (if c₂ = 0 then (j₂ : ℝ) + 1 else 6 * ((j₂ : ℝ) + 1))) * θ ^ (j₁ + c₁ + j₂ + c₂) := by
    unfold markedScale
    split_ifs with h1 h2 h2 <;> simp_all [pow_add] <;> ring
  by_cases hθ : θ = 0
  · subst hθ
    unfold Q_bhb_real
    rw [hsc_pow, zero_pow (by omega), mul_zero, zero_mul]
    simp only [zero_pow (by omega : j₁ + c₁ + j₂ + c₂ - 1 ≠ 0),
      zero_pow (by omega : j₁ + c₁ + j₂ + c₂ + 1 ≠ 0),
      zero_pow (by omega : j₁ + c₁ + j₂ + c₂ + 2 ≠ 0),
      zero_pow (by omega : j₁ + c₁ + j₂ + c₂ + 3 ≠ 0)]
    ring
  · unfold Q_bhb_real
    rw [hsc_pow, c2MarkedPolar_laurent _ _ hθ]
    have hsub : θ ^ (j₁ + c₁ + j₂ + c₂) / θ = θ ^ (j₁ + c₁ + j₂ + c₂ - 1) := by
      have : j₁ + c₁ + j₂ + c₂ = (j₁ + c₁ + j₂ + c₂ - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      exact mul_div_cancel_right₀ _ hθ
    have h1 : θ ^ (j₁ + c₁ + j₂ + c₂) * θ = θ ^ (j₁ + c₁ + j₂ + c₂ + 1) := by rw [pow_succ]
    have h2 : θ ^ (j₁ + c₁ + j₂ + c₂) * θ ^ 2 = θ ^ (j₁ + c₁ + j₂ + c₂ + 2) := by rw [← pow_add]
    have h3 : θ ^ (j₁ + c₁ + j₂ + c₂) * θ ^ 3 = θ ^ (j₁ + c₁ + j₂ + c₂ + 3) := by rw [← pow_add]
    have hdiv : ∀ x : ℝ, θ ^ (j₁ + c₁ + j₂ + c₂) * (x / θ) = x * θ ^ (j₁ + c₁ + j₂ + c₂ - 1) := fun x => by
      rw [← hsub]; ring
    calc _ = ((if c₁ = 0 then (j₁ : ℝ) + 1 else 6 * ((j₁ : ℝ) + 1))
              * (if c₂ = 0 then (j₂ : ℝ) + 1 else 6 * ((j₂ : ℝ) + 1)))
              * (θ ^ (j₁ + c₁ + j₂ + c₂) * (c2PolarCoeff 0 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) / θ)
                + c2PolarCoeff 1 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂)
                + c2PolarCoeff 2 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * (θ ^ (j₁ + c₁ + j₂ + c₂) * θ)
                + c2PolarCoeff 3 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * (θ ^ (j₁ + c₁ + j₂ + c₂) * θ ^ 2)
                + c2PolarCoeff 4 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * (θ ^ (j₁ + c₁ + j₂ + c₂) * θ ^ 3)) := by
            ring
      _ = _ := by rw [hdiv, h1, h2, h3]
theorem continuous_Q_bhb_real {j₁ c₁ j₂ c₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂) :
    Continuous (fun θ => Q_bhb_real j₁ c₁ j₂ c₂ θ) := by
  have heq : (fun θ : ℝ => Q_bhb_real j₁ c₁ j₂ c₂ θ) = fun θ =>
      ((if c₁ = 0 then (j₁ : ℝ) + 1 else 6 * ((j₁ : ℝ) + 1))
        * (if c₂ = 0 then (j₂ : ℝ) + 1 else 6 * ((j₂ : ℝ) + 1)))
      * (c2PolarCoeff 0 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ - 1)
        + c2PolarCoeff 1 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂)
        + c2PolarCoeff 2 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ + 1)
        + c2PolarCoeff 3 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ + 2)
        + c2PolarCoeff 4 (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) * θ ^ (j₁ + c₁ + j₂ + c₂ + 3)) := by
    funext θ; exact Q_bhb_real_poly hj₁ hj₂ θ
  rw [heq]
  fun_prop
theorem continuousAt_Q_spec_real (s₁ s₂ : DetectorSpec) {θ₀ : ℝ} (hθ₀ : θ₀ ≠ 0) :
    ContinuousAt (fun θ => Q_spec_real s₁ s₂ θ) θ₀ := by
  unfold Q_spec_real
  have hsc : ∀ s : DetectorSpec, Continuous (fun θ : ℝ => specScale s θ) := fun s => by
    cases s <;> (unfold specScale; fun_prop)
  exact ((hsc s₁).continuousAt.mul (hsc s₂).continuousAt).mul (continuousAt_c2MarkedPolar _ _ hθ₀)
theorem tendsto_Q_spec_real_half_left (s₁ s₂ : DetectorSpec) :
    Tendsto (fun θ => Q_spec_real s₁ s₂ θ) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (Q_spec_real s₁ s₂ (1 / 2))) :=
  (continuousAt_Q_spec_real s₁ s₂ (by norm_num)).continuousWithinAt
private theorem momentLimit_congr_ev {w : TMA.HeightWeight} {f g : ℝ → ℂ → ℝ} {c : ℝ}
    (hfg : ∀ᶠ T in atTop, ∀ z, f T z = g T z) (hf : Distinct67.MomentLimit w f c) :
    Distinct67.MomentLimit w g c := by
  intro ε hε
  filter_upwards [hf ε hε, hfg] with T ⟨v, hv, hb⟩ hT
  exact ⟨v, hv.congr_fun fun z => by rw [hT], hb⟩
private theorem detector_X_pow_eq (j : ℕ) (hj : 1 ≤ j) (θ T : ℝ) (s : ℂ) :
    Distinct67.detector (Polynomial.X ^ j) θ T s
      = (((j : ℝ) + 1 : ℝ) : ℂ) * markedTapDetector (stdMonoTap j hj) θ T s := by
  have hj1 : ((j : ℝ) + 1) ≠ 0 := by positivity
  unfold Distinct67.detector Distinct67.Bmol markedTapDetector MK.BHB.Bmol MK.BHB.bcoef
  have hbm : (∑ k ∈ BHB.Krange θ T,
        (((ArithmeticFunction.moebius k : ℝ) *
          (Polynomial.X ^ j : Polynomial ℝ).eval (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) : ℝ) : ℂ)
          * (k : ℂ) ^ (-s))
      = (((j : ℝ) + 1 : ℝ) : ℂ) * ∑ k ∈ BHB.Krange θ T,
          ((bMarked (stdMonoTap j hj) (BHB.ymol θ T) k : ℝ) : ℂ) * (k : ℂ) ^ (-s) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold bMarked stdMonoTap
    simp only [List.map_nil, List.sum_nil, sub_zero, eval_smul, eval_pow, eval_X, smul_eq_mul]
    have hr : (ArithmeticFunction.moebius k : ℝ) * (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) ^ j
        = ((j : ℝ) + 1) * ((ArithmeticFunction.moebius k : ℝ)
            * (1 / ((j : ℝ) + 1) * (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) ^ j)) := by
      field_simp [hj1]
    rw [hr]; push_cast; ring
  rw [hbm]; ring
private theorem detector_monoTapPoly_eq (j : ℕ) (hj : 1 ≤ j) (θ T : ℝ) (s : ℂ) :
    Distinct67.detector (monoTapPoly j θ) θ T s
      = ((((j : ℝ) + 1) * θ ^ j : ℝ) : ℂ) * markedTapDetector (stdMonoTap j hj) θ T s := by
  have hmul : Distinct67.detector (monoTapPoly j θ) θ T s
      = ((θ ^ j : ℝ) : ℂ) * Distinct67.detector (Polynomial.X ^ j) θ T s := by
    unfold Distinct67.detector Distinct67.Bmol monoTapPoly
    have hbm : (∑ k ∈ BHB.Krange θ T,
          (((ArithmeticFunction.moebius k : ℝ) *
            (Polynomial.C (θ ^ j) * Polynomial.X ^ j).eval
              (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) : ℝ) : ℂ) * (k : ℂ) ^ (-s))
        = ((θ ^ j : ℝ) : ℂ) * ∑ k ∈ BHB.Krange θ T,
            (((ArithmeticFunction.moebius k : ℝ) *
              (Polynomial.X ^ j : Polynomial ℝ).eval
                (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) : ℝ) : ℂ) * (k : ℂ) ^ (-s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [eval_mul, eval_C, eval_pow, eval_X]
      push_cast; ring
    rw [hbm]; ring
  rw [hmul, detector_X_pow_eq j hj θ T s]
  push_cast; ring
theorem markedDetectorMono_eq_scale_tap {j c : ℕ} (hj : 1 ≤ j) (hc : 1 ≤ c)
    {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (s : ℂ) :
    markedDetectorMono j c θ T s
      = ((6 * ((j : ℝ) + 1) * θ ^ (j + c) : ℝ) : ℂ)
          * markedTapDetector (markedMonoTap j c hj hc) θ T s := by
  have hsc_ne : (6 * ((j : ℝ) + 1) * θ ^ (j + c)) ≠ 0 := by positivity
  have hL : 0 < Real.log T := Real.log_pos hT
  have hbm : markedBmolMono j c θ T s
      = ((6 * ((j : ℝ) + 1) * θ ^ (j + c) : ℝ) : ℂ)
          * MK.BHB.Bmol (markedMonoTap j c hj hc) θ T s := by
    unfold markedBmolMono markedBmol MK.BHB.Bmol MK.BHB.bcoef
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    obtain ⟨hk1, hky⟩ := BHB.MTP.SK.mem_Krange_real hk
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hk1' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
    have hu0 : 0 ≤ Distinct67.un T k := div_nonneg (Real.log_nonneg hk1') hL.le
    have huθ : Distinct67.un T k ≤ θ := by
      unfold Distinct67.un
      rw [div_le_iff₀ hL]
      have hly : Real.log (BHB.ymol θ T) = θ * Real.log T := BHB.MT.log_ymol (by linarith) θ
      rw [← hly]
      exact Real.log_le_log hk0 hky
    have hcoef : markedMolCoef (monoTapPoly j θ) (Polynomial.X ^ c) θ T k
        = (6 * ((j : ℝ) + 1) * θ ^ (j + c)) * bMarked (markedMonoTap j c hj hc) (BHB.ymol θ T) k := by
      rw [bMarked_markedMonoTap_theta hθ hT j c hj hc k]
      unfold markedMolCoef
      rw [Ptilde_monoTapPoly j hθ hu0 huθ]
      have hsum : ∑ p ∈ k.primeFactors, (Polynomial.X ^ c : Polynomial ℝ).eval (Distinct67.un T p)
          = ∑ p ∈ k.primeFactors, (Real.log (p : ℝ) / Real.log T) ^ c := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp [Distinct67.un]
      rw [hsum]
      unfold Distinct67.un
      field_simp [hsc_ne]
    rw [hcoef]; push_cast; ring
  unfold markedDetectorMono markedDetector markedTapDetector
  change deriv riemannZeta s * markedBmolMono j c θ T s / (Real.log T : ℂ) = _
  rw [hbm]; ring
private theorem detectorMarked_eq_scale_tap {j c : ℕ} (hj : 1 ≤ j)
    {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (s : ℂ) :
    detectorMarked j c θ T s
      = (markedScale j c θ : ℂ) * markedTapDetector (markedTapOf j c) θ T s := by
  unfold detectorMarked markedScale markedTapOf
  by_cases hc : c = 0
  · simp only [hc, ↓reduceIte, hj, ↓reduceDIte]
    exact detector_monoTapPoly_eq j hj θ T s
  · have hc1 : 1 ≤ c := by omega
    simp only [hc, ↓reduceIte, hj, hc1]
    exact markedDetectorMono_eq_scale_tap hj hc1 hθ hT s
private theorem detectorSpec_eq_scale_tap (spec : DetectorSpec) (hs : specValid spec)
    {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T) (s : ℂ) :
    detectorSpec spec θ T s
      = (specScale spec θ : ℂ) * markedTapDetector (markedTapOf (specJ spec) (specC spec)) θ T s := by
  cases spec with
  | std j =>
    have hj : 1 ≤ j := hs
    simp only [detectorSpec, specScale, specJ, specC, markedTapOf, hj, ↓reduceDIte]
    exact detector_X_pow_eq j hj θ T s
  | mk1 j c =>
    obtain ⟨hj, hc⟩ := hs
    simp only [detectorSpec, specScale, specJ, specC, markedTapOf, hj, hc, ↓reduceDIte]
    exact markedDetectorMono_eq_scale_tap hj hc hθ hT s
private theorem re_scale_mul_star (a b : ℝ) (u v : ℂ) :
    ((a : ℂ) * u * star ((b : ℂ) * v)).re = (a * b) * (u * star v).re := by
  rw [star_mul', show star (b : ℂ) = (b : ℂ) from Complex.conj_ofReal b]
  rw [show (a : ℂ) * u * ((b : ℂ) * star v) = ((a * b : ℝ) : ℂ) * (u * star v) by push_cast; ring]
  exact Complex.re_ofReal_mul (a * b) (u * star v)
theorem marked_gram_limit_marked (hRH : RiemannHypothesis) (w : BHB.Weight)
    {j₁ c₁ j₂ c₂ : ℕ} (hj₁ : 1 ≤ j₁) (hj₂ : 1 ≤ j₂)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (detectorMarked j₁ c₁ θ T z * star (detectorMarked j₂ c₂ θ T z)).re)
      (Q_bhb_real j₁ c₁ j₂ c₂ θ) := by
  have hbase := (marked_cross_moment hRH (markedTapOf j₁ c₁) (markedTapOf j₂ c₂) w hθ hθ').const_mul
    (markedScale j₁ c₁ θ * markedScale j₂ c₂ θ)
  refine momentLimit_congr_ev ?_ hbase
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT z
  rw [detectorMarked_eq_scale_tap hj₁ hθ hT, detectorMarked_eq_scale_tap hj₂ hθ hT,
    re_scale_mul_star]
theorem marked_gram_limit_spec (hRH : RiemannHypothesis) (w : BHB.Weight)
    (s₁ s₂ : DetectorSpec) (hs₁ : specValid s₁) (hs₂ : specValid s₂)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) :
    Distinct67.MomentLimit w.toHeightWeight
      (fun T z => (detectorSpec s₁ θ T z * star (detectorSpec s₂ θ T z)).re)
      (Q_spec_real s₁ s₂ θ) := by
  have hbase := (marked_cross_moment hRH
    (markedTapOf (specJ s₁) (specC s₁)) (markedTapOf (specJ s₂) (specC s₂)) w hθ hθ').const_mul
    (specScale s₁ θ * specScale s₂ θ)
  refine momentLimit_congr_ev ?_ hbase
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with T hT z
  rw [detectorSpec_eq_scale_tap s₁ hs₁ hθ hT, detectorSpec_eq_scale_tap s₂ hs₂ hθ hT,
    re_scale_mul_star]
end Distinct67.MarkedGram
end
end Src_MarkedPolar
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
