/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import RecursionCost

/-! The explicit runtime envelope and its relation to the leaderboard rate. -/

namespace OAI.Computability.NearSquareRoot

open Asymptotics Filter
open scoped Topology

noncomputable def sharpLogWidth (n : ℕ) : ℝ :=
  Real.log (1 + Real.log n)

noncomputable def sharpPenalty (x : ℝ) : ℝ :=
  x ^ (5 / 6 : ℝ) * Real.log x ^ (1 / 3 : ℝ)

/-- Runtime envelope at sufficiently large positive widths. -/
noncomputable def sharpTime (C : ℝ) (n : ℕ) : ℝ :=
  C * n * (1 + Real.log n) ^ (1 / 2 : ℝ) *
    Real.exp (C * sharpPenalty (sharpLogWidth n))

theorem sharpPenalty_isLittleO : sharpPenalty =o[atTop] (fun x : ℝ => x) := by
  have h := (isBigO_refl (fun x : ℝ => x ^ (5 / 6 : ℝ)) atTop).mul_isLittleO
    (isLittleO_log_rpow_rpow_atTop (1 / 3 : ℝ) (by norm_num : 0 < (1 / 6 : ℝ)))
  apply h.congr' (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  change x ^ (5 / 6 : ℝ) * x ^ (1 / 6 : ℝ) = x
  rw [← Real.rpow_add hx, show (5 / 6 : ℝ) + 1 / 6 = 1 by norm_num, Real.rpow_one]

theorem sharpLogWidth_tendsto : Tendsto sharpLogWidth atTop atTop := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact Real.tendsto_log_atTop.comp
    (tendsto_atTop_mono (fun n => le_add_of_nonneg_left (a := Real.log n) zero_le_one) hlog)

/-- An edge consuming at least a constant times the square root of the
current logarithmic width pays the width-dependent routing charge. -/
theorem sharpPenalty_drop {x y c : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x)
    (hstep : c * x ^ (1 / 2 : ℝ) ≤ x - y) :
    (5 / 6 : ℝ) * c * (x ^ (1 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) ≤
      sharpPenalty x - sharpPenalty y := by
  have hx : 0 < x := zero_lt_one.trans_le (hy.trans hyx)
  have hdiv : -1 ≤ y / x - 1 := by
    have := div_nonneg (zero_le_one.trans hy) hx.le
    linarith
  have hp := rpow_one_add_le_one_add_mul_self hdiv
    (by norm_num : 0 ≤ (5 / 6 : ℝ)) (by norm_num : (5 / 6 : ℝ) ≤ 1)
  rw [show 1 + (y / x - 1) = y / x by ring,
    Real.div_rpow (zero_le_one.trans hy) hx.le] at hp
  have hp' := (div_le_iff₀ (Real.rpow_pos_of_pos hx (5 / 6 : ℝ))).mp hp
  have hmain : (5 / 6 : ℝ) * (x - y) * x ^ (-1 / 6 : ℝ) ≤
      x ^ (5 / 6 : ℝ) - y ^ (5 / 6 : ℝ) := by
    rw [show (-1 / 6 : ℝ) = 5 / 6 - 1 by norm_num, Real.rpow_sub_one hx.ne']
    have h := hp'
    rw [show (1 + (5 / 6 : ℝ) * (y / x - 1)) * x ^ (5 / 6 : ℝ) =
        x ^ (5 / 6 : ℝ) - (5 / 6 : ℝ) * (x - y) * (x ^ (5 / 6 : ℝ) / x) by
      field_simp
      ring] at h
    linarith
  have hpower : x ^ (1 / 2 : ℝ) * x ^ (-1 / 6 : ℝ) = x ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add hx, show (1 / 2 : ℝ) + (-1 / 6) = 1 / 3 by norm_num]
  have hdrop := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hstep (by norm_num : 0 ≤ (5 / 6 : ℝ)))
    (Real.rpow_nonneg hx.le (-1 / 6 : ℝ))
  rw [← mul_assoc (5 / 6 : ℝ) c, mul_assoc ((5 / 6 : ℝ) * c), hpower] at hdrop
  have hlog : Real.log y ^ (1 / 3 : ℝ) ≤ Real.log x ^ (1 / 3 : ℝ) :=
    Real.rpow_le_rpow (Real.log_nonneg hy)
      (Real.log_le_log (zero_lt_one.trans_le hy) hyx) (by norm_num)
  have hweighted := mul_le_mul_of_nonneg_right (hdrop.trans hmain)
    (Real.rpow_nonneg (Real.log_nonneg (hy.trans hyx)) (1 / 3 : ℝ))
  have hyweighted := mul_le_mul_of_nonneg_left hlog
    (Real.rpow_nonneg (zero_le_one.trans hy) (5 / 6 : ℝ))
  unfold sharpPenalty
  linarith [show (5 / 6 : ℝ) * c * (x ^ (1 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ)) =
    (5 / 6 : ℝ) * c * x ^ (1 / 3 : ℝ) * Real.log x ^ (1 / 3 : ℝ) by ring,
    sub_mul (x ^ (5 / 6 : ℝ)) (y ^ (5 / 6 : ℝ)) (Real.log x ^ (1 / 3 : ℝ))]

/-- A decrement of at least `c * sqrt x` lowers the square-root potential by
at least `c / 2`. This turns the path-length assertion in Section 6 into a
local inequality, rather than an informal estimate. -/
theorem sqrt_drop_of_progress {x y c : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hc : 0 < c) (hstep : c * Real.sqrt x ≤ x - y) :
    c / 2 ≤ Real.sqrt x - Real.sqrt y := by
  have hxpos : 0 < x := by linarith
  have hyx : y ≤ x := by
    have hsqrt : 0 ≤ Real.sqrt x := Real.sqrt_nonneg _
    have := mul_nonneg (le_of_lt hc) hsqrt
    linarith
  have hX : 0 < Real.sqrt x := Real.sqrt_pos.2 hxpos
  have hY : 0 ≤ Real.sqrt y := Real.sqrt_nonneg _
  have hYX : Real.sqrt y ≤ Real.sqrt x := Real.sqrt_le_sqrt hyx
  have hdiff : 0 ≤ Real.sqrt x - Real.sqrt y := by linarith
  have hsum : Real.sqrt x + Real.sqrt y ≤ 2 * Real.sqrt x := by linarith
  have hsquareX : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hxpos)
  have hsquareY : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
  have hfactor : x - y =
      (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := by
    nlinarith [hsquareX, hsquareY]
  have hupper := mul_le_mul_of_nonneg_left hsum hdiff
  have hprogress : c * Real.sqrt x ≤
      (Real.sqrt x - Real.sqrt y) * (2 * Real.sqrt x) := by
    calc
      c * Real.sqrt x ≤ x - y := hstep
      _ = (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) := hfactor
      _ ≤ (Real.sqrt x - Real.sqrt y) * (2 * Real.sqrt x) := hupper
  have hcancel : Real.sqrt x * (c / 2) ≤
      Real.sqrt x * (Real.sqrt x - Real.sqrt y) := by
    nlinarith [hprogress]
  exact (mul_le_mul_iff_left₀ hX).mp (by simpa [mul_comm] using hcancel)

/-- A sequence of recursive widths, represented as an inductive path. Every edge
consumes a square-root fraction of its parent's logarithmic width. -/
inductive AdaptiveWidthPath {A : Type} (width : A → ℝ) (c : ℝ) : A → ℕ → Prop
  | done (a : A) : AdaptiveWidthPath width c a 0
  | step {a b : A} {n : ℕ} (ha : 1 ≤ width a) (hb : 1 ≤ width b)
      (hstep : c * Real.sqrt (width a) ≤ width a - width b)
      (tail : AdaptiveWidthPath width c b n) :
      AdaptiveWidthPath width c a (n + 1)

/-- The path-height claim used in the dyadic-band argument of Section 6.
The local square-root drop telescopes to at most `2 * sqrt(initial width) / c` edges. -/
theorem adaptivePath_length_le_sqrt {A : Type} {width : A → ℝ} {c : ℝ}
    (hc : 0 < c) {a : A} {n : ℕ} (path : AdaptiveWidthPath width c a n) :
    (n : ℝ) ≤ (2 / c) * Real.sqrt (width a) := by
  induction path with
  | done a => simp; positivity
  | @step a b n ha hb hstep tail ih =>
    have drop := sqrt_drop_of_progress ha hb hc hstep
    have enough : 1 ≤ (2 / c) * (Real.sqrt (width a) - Real.sqrt (width b)) := by
      rw [show (2 / c) * (Real.sqrt (width a) - Real.sqrt (width b)) =
        (2 * (Real.sqrt (width a) - Real.sqrt (width b))) / c by ring]
      apply (le_div_iff₀ hc).mpr
      nlinarith
    rw [Nat.cast_add, Nat.cast_one]
    calc
      (n : ℝ) + 1 ≤ (2 / c) * Real.sqrt (width b) + 1 := by linarith
      _ ≤ (2 / c) * Real.sqrt (width a) := by
        have hsum : (2 / c) * Real.sqrt (width b) +
            (2 / c) * (Real.sqrt (width a) - Real.sqrt (width b)) =
            (2 / c) * Real.sqrt (width a) := by ring
        linarith [enough, hsum]

/-- A depth rank that decreases on every recursive edge and is attained by at
least one child at every non-leaf determines a path of exactly that depth.
This isolates the remaining tree-shape obligation from the analytic path bound. -/
theorem adaptiveWidthPath_of_rank {A : Type} (depth calls : A → ℕ)
    (child : (a : A) → Fin (calls a) → A) (width : A → ℝ) {c : ℝ}
    (hWidth : ∀ a, 1 ≤ width a)
    (hStep : ∀ a i, c * Real.sqrt (width a) ≤ width a - width (child a i))
    (hRank : ∀ a, 0 < depth a → ∃ i, depth (child a i) + 1 = depth a)
    (a : A) : AdaptiveWidthPath width c a (depth a) := by
  have build : ∀ n, ∀ a, depth a = n → AdaptiveWidthPath width c a n := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a ha
      by_cases hn : n = 0
      · have hz : depth a = 0 := by omega
        subst n
        simpa [hz] using (AdaptiveWidthPath.done (width := width) (c := c) a)
      · have hnpos : 0 < depth a := by omega
        obtain ⟨i, hi⟩ := hRank a hnpos
        have hchild : depth (child a i) < n := by omega
        have tail := ih (depth (child a i)) hchild (child a i) rfl
        have hidx : depth (child a i) + 1 = n := by omega
        rw [← hidx]
        exact AdaptiveWidthPath.step (hWidth a) (hWidth (child a i))
          (hStep a i) tail
  exact build (depth a) a rfl

/-- Sum the normalized interchange recurrence for a template selected from each
node's current width. The child charge is the sum over actual invocations. -/
theorem adaptiveInterchange_cost {Operand : Type}
    (depth calls : Operand → ℕ) (child : (a : Operand) → Fin (calls a) → Operand)
    (logWidth scale cost : Operand → ℝ) {c C ordinary : ℝ}
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hOrdinary : 0 ≤ ordinary)
    (hWidth : ∀ a, 1 ≤ logWidth a) (hScale : ∀ a, 0 ≤ scale a)
    (hDepth : ∀ a i, depth (child a i) < depth a)
    (hStep : ∀ a i, c * logWidth a ^ (1 / 2 : ℝ) ≤
      logWidth a - logWidth (child a i))
    (hChildren : ∀ a, ∑ i, scale (child a i) ≤ Real.exp
      (C * ((5 / 6 : ℝ) * c *
        (logWidth a ^ (1 / 3 : ℝ) * Real.log (logWidth a) ^ (1 / 3 : ℝ)))) * scale a)
    (hCost : ∀ a, cost a ≤ ordinary * scale a + ∑ i, cost (child a i))
    (a : Operand) :
    cost a ≤ ordinary * (depth a + 1 : ℝ) *
      Real.exp (C * sharpPenalty (logWidth a)) * scale a := by
  refine AdaptiveTape.cost_le_of_logBudget depth calls child scale cost
    (fun a => C * sharpPenalty (logWidth a)) _ hOrdinary hScale ?_ hDepth ?_ hChildren hCost a
  · intro a
    unfold sharpPenalty
    have hx : 0 ≤ logWidth a := zero_le_one.trans (hWidth a)
    have hl := Real.log_nonneg (hWidth a)
    positivity
  · intro a i
    have hn : 0 ≤ c * logWidth a ^ (1 / 2 : ℝ) :=
      mul_nonneg hc (Real.rpow_nonneg (zero_le_one.trans (hWidth a)) _)
    have hle : logWidth (child a i) ≤ logWidth a := by linarith [hStep a i]
    have h := mul_le_mul_of_nonneg_left
      (sharpPenalty_drop (hWidth (child a i)) hle (hStep a i)) hC
    rw [mul_sub] at h
    linarith

/-- Once the recursive depth is witnessed by a path of actual width-decreasing
edges, replace the abstract `depth + 1` recurrence factor by the explicit
square-root bound from that path. -/
theorem recurrence_bound_with_path_depth {A : Type} (depth : A → ℕ)
    (width scale cost : A → ℝ) {c ordinary C : ℝ} (hc : 0 < c)
    (hordinary : 0 ≤ ordinary) (hscale : ∀ a, 0 ≤ scale a)
    (hbound : ∀ a, cost a ≤ ordinary * (depth a + 1 : ℝ) *
      Real.exp (C * sharpPenalty (width a)) * scale a)
    (hpath : ∀ a, AdaptiveWidthPath width c a (depth a)) (a : A) :
    cost a ≤ ordinary * ((2 / c) * Real.sqrt (width a) + 1) *
      Real.exp (C * sharpPenalty (width a)) * scale a := by
  have hdepth := adaptivePath_length_le_sqrt hc (hpath a)
  have hdepth' : (depth a : ℝ) + 1 ≤ (2 / c) * Real.sqrt (width a) + 1 := by
    linarith [hdepth]
  have hexp : 0 ≤ Real.exp (C * sharpPenalty (width a)) := Real.exp_nonneg _
  calc
    cost a ≤ ordinary * (depth a + 1 : ℝ) *
        Real.exp (C * sharpPenalty (width a)) * scale a := hbound a
    _ ≤ ordinary * ((2 / c) * Real.sqrt (width a) + 1) *
        Real.exp (C * sharpPenalty (width a)) * scale a := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdepth' hordinary)
        (mul_nonneg hexp (hscale a))
      simpa only [mul_assoc] using hmul

/-- A local recurrence estimate and an attained recursion rank imply the
square-root depth estimate without a separate supplied path witness. -/
theorem recurrence_bound_of_rank {A : Type} (depth calls : A → ℕ)
    (child : (a : A) → Fin (calls a) → A) (width scale cost : A → ℝ)
    {c ordinary C : ℝ} (hc : 0 < c) (hordinary : 0 ≤ ordinary)
    (hscale : ∀ a, 0 ≤ scale a)
    (hbound : ∀ a, cost a ≤ ordinary * (depth a + 1 : ℝ) *
      Real.exp (C * sharpPenalty (width a)) * scale a)
    (hWidth : ∀ a, 1 ≤ width a)
    (hStep : ∀ a i, c * Real.sqrt (width a) ≤ width a - width (child a i))
    (hRank : ∀ a, 0 < depth a → ∃ i, depth (child a i) + 1 = depth a)
    (a : A) :
    cost a ≤ ordinary * ((2 / c) * Real.sqrt (width a) + 1) *
      Real.exp (C * sharpPenalty (width a)) * scale a := by
  apply recurrence_bound_with_path_depth depth width scale cost hc
    hordinary hscale hbound ?_ a
  intro x
  exact adaptiveWidthPath_of_rank depth calls child width hWidth hStep hRank x

/-- Combine the variable-arity cost induction, its width-dependent child
charge, and the attained-rank path argument into one square-root recurrence. -/
theorem adaptiveInterchange_cost_of_rank {Operand : Type}
    (depth calls : Operand → ℕ)
    (child : (a : Operand) → Fin (calls a) → Operand)
    (logWidth scale cost : Operand → ℝ) {c C ordinary : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hOrdinary : 0 ≤ ordinary)
    (hWidth : ∀ a, 1 ≤ logWidth a) (hScale : ∀ a, 0 ≤ scale a)
    (hDepth : ∀ a i, depth (child a i) < depth a)
    (hStep : ∀ a i, c * logWidth a ^ (1 / 2 : ℝ) ≤
      logWidth a - logWidth (child a i))
    (hRank : ∀ a, 0 < depth a → ∃ i, depth (child a i) + 1 = depth a)
    (hChildren : ∀ a, ∑ i, scale (child a i) ≤ Real.exp
      (C * ((5 / 6 : ℝ) * c *
        (logWidth a ^ (1 / 3 : ℝ) * Real.log (logWidth a) ^ (1 / 3 : ℝ)))) * scale a)
    (hCost : ∀ a, cost a ≤ ordinary * scale a + ∑ i, cost (child a i))
    (a : Operand) :
    cost a ≤ ordinary * ((2 / c) * Real.sqrt (logWidth a) + 1) *
      Real.exp (C * sharpPenalty (logWidth a)) * scale a := by
  have hbound := adaptiveInterchange_cost depth calls child logWidth scale cost
    (le_of_lt hc) hC hOrdinary hWidth hScale hDepth hStep hChildren hCost
  apply recurrence_bound_of_rank depth calls child logWidth scale cost hc
    hOrdinary hScale hbound hWidth ?_ hRank a
  intro x i
  simpa only [Real.sqrt_eq_rpow] using hStep x i

/-- The explicit bound gives the original vanishing-exponent inequality for
the same runtime witness, with leading coefficient one. -/
theorem vanishingExponent_of_sharpTime {W : ℕ → ℕ} {C : ℝ} (hC : 0 < C)
    (ht : ∀ᶠ n in atTop, (W n : ℝ) ≤ sharpTime C n) :
    ∃ δ : ℕ → ℝ, Tendsto δ atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, (W n : ℝ) ≤ n * (1 + Real.log n) ^ ((1 : ℝ) / (2 : ℕ) + δ n) := by
  let δ n := Real.log C / sharpLogWidth n + C * (sharpPenalty (sharpLogWidth n) / sharpLogWidth n)
  refine ⟨δ, ?_, ?_⟩
  · have hconstant : Tendsto (fun n => Real.log C / sharpLogWidth n) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp sharpLogWidth_tendsto).const_mul (Real.log C)
    have hpenalty := sharpPenalty_isLittleO.tendsto_div_nhds_zero.comp sharpLogWidth_tendsto
    simpa only [δ, Function.comp_def, mul_zero, add_zero] using hconstant.add (hpenalty.const_mul C)
  · filter_upwards [ht, sharpLogWidth_tendsto.eventually_gt_atTop 0,
      eventually_ge_atTop (1 : ℕ)] with n hn hx hnpos
    refine hn.trans_eq ?_
    have hbase : 0 < 1 + Real.log n := by
      have hlog : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hnpos)
      linarith
    have hexp : Real.log (1 + Real.log n) * δ n =
        Real.log C + C * sharpPenalty (sharpLogWidth n) := by
      change sharpLogWidth n * δ n = _
      dsimp [δ]
      field_simp [hx.ne']
    have htwo : ((1 : ℝ) / (2 : ℕ)) = (1 / 2 : ℝ) := by norm_num
    rw [sharpTime, htwo, Real.rpow_add hbase, Real.rpow_def_of_pos hbase (δ n),
      hexp, Real.exp_add, Real.exp_log hC]
    ring

end OAI.Computability.NearSquareRoot

#print axioms OAI.Computability.NearSquareRoot.vanishingExponent_of_sharpTime
#print axioms OAI.Computability.NearSquareRoot.sharpPenalty_drop
#print axioms OAI.Computability.NearSquareRoot.sqrt_drop_of_progress
#print axioms OAI.Computability.NearSquareRoot.adaptivePath_length_le_sqrt
#print axioms OAI.Computability.NearSquareRoot.adaptiveWidthPath_of_rank
#print axioms OAI.Computability.NearSquareRoot.recurrence_bound_of_rank
#print axioms OAI.Computability.NearSquareRoot.adaptiveInterchange_cost
#print axioms OAI.Computability.NearSquareRoot.adaptiveInterchange_cost_of_rank
#print axioms OAI.Computability.NearSquareRoot.recurrence_bound_with_path_depth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
