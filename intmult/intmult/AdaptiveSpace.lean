/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import SharpRate

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot

/-- A live depth-first path: `total` is the sum of retained local frames, not
of all frames visited during the traversal. `A` and `B` bound the log frame
multiplier and log incoming-volume growth respectively along this path. -/
inductive AdaptiveFramePath {I : Type} (y volume frame : I → ℝ) (c A B : ℝ) :
    I → ℕ → ℝ → Prop
  | done (i : I) (hv : 0 ≤ volume i) (fit : frame i ≤ volume i * Real.exp A) :
    AdaptiveFramePath y volume frame c A B i 0 (frame i)
  | step {i j : I} {n : ℕ} {total : ℝ} (hi : 1 ≤ y i) (hj : 1 ≤ y j)
      (shrink : c * Real.sqrt (y i) ≤ y i - y j) (hv : 0 ≤ volume i)
      (fit : frame i ≤ volume i * Real.exp A) (grow : volume j ≤ volume i * Real.exp B)
      (tail : AdaptiveFramePath y volume frame c A B j n total) :
    AdaptiveFramePath y volume frame c A B i (n + 1) (frame i + total)

namespace AdaptiveFramePath

variable {I : Type} {y volume frame : I → ℝ} {c A B : ℝ}

theorem widthPath {i : I} {n : ℕ} {total : ℝ}
    (path : AdaptiveFramePath y volume frame c A B i n total) : AdaptiveWidthPath y c i n := by
  induction path with
  | done i => exact .done i
  | step hi hj shrink _ _ _ _ ih => exact .step hi hj shrink ih

theorem volume_nonneg {i : I} {n : ℕ} {total : ℝ}
    (path : AdaptiveFramePath y volume frame c A B i n total) : 0 ≤ volume i := by
  cases path <;> assumption

/-- All retained frames fit even when the incoming volume grows at every edge. -/
theorem total_le {i : I} {n : ℕ} {total : ℝ} (hB : 0 ≤ B)
    (path : AdaptiveFramePath y volume frame c A B i n total) :
    total ≤ ((n : ℝ) + 1) * volume i * Real.exp (A + n * B) := by
  induction path with
  | done i hv fit => simpa using fit
  | @step i j n total hi hj shrink hv fit grow tail ih =>
    push_cast
    let E := Real.exp (A + ((n : ℝ) + 1) * B)
    have hexp : Real.exp B * Real.exp (A + n * B) = E := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hframe : frame i ≤ volume i * E := by
      refine fit.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hv)
      exact le_add_of_nonneg_right (mul_nonneg (by positivity) hB)
    have htail : total ≤ ((n : ℝ) + 1) * volume i * E := by
      refine ih.trans ?_
      calc
        _ ≤ (((n : ℝ) + 1) * (volume i * Real.exp B)) * Real.exp (A + n * B) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left grow (by positivity)) (by positivity)
        _ = ((n : ℝ) + 1) * volume i * (Real.exp B * Real.exp (A + n * B)) := by ring
        _ = ((n : ℝ) + 1) * volume i * E := by rw [hexp]
    change frame i + total ≤ (((n : ℝ) + 1) + 1) * volume i * E
    calc
      _ ≤ volume i * E + ((n : ℝ) + 1) * volume i * E := add_le_add hframe htail
      _ = _ := by ring

/-- Section 6's quantitative path ledger, conditional on the actual per-frame
bounds. At root log-width `Y`, insert `A = ηY` and `B = O(log(2+Y))`. -/
theorem total_le_adaptive {i : I} {n : ℕ} {total : ℝ} (hc : 0 < c) (hB : 0 ≤ B)
    (path : AdaptiveFramePath y volume frame c A B i n total) :
    let D := (2 / c) * Real.sqrt (y i)
    total ≤ (D + 1) * volume i * Real.exp (A + D * B) := by
  intro D
  have hn : (n : ℝ) ≤ D := adaptivePath_length_le_sqrt hc path.widthPath
  have hv := path.volume_nonneg
  refine (path.total_le hB).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (add_le_add_left hn 1) hv)
    (Real.exp_le_exp.mpr (add_le_add_right (mul_le_mul_of_nonneg_right hn hB) A))
    (by positivity) (mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n]) hv)

end AdaptiveFramePath

open Asymptotics Filter

/-- The depth prefactor and polynomial volume inflation cost only an arbitrarily
small extra exponent at sufficiently large root log-width. -/
theorem adaptiveFrameMultiplier_eventually_le {c K η ε : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∀ᶠ Y : ℝ in atTop,
      let D := (2 / c) * Real.sqrt Y
      (D + 1) * Real.exp (η * Y + D * (K * Real.log (2 + Y))) ≤
        Real.exp ((η + ε) * Y) := by
  let δ := ε * c / (4 * (K + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hlog := (isLittleO_log_rpow_atTop (show 0 < (1 / 2 : ℝ) by norm_num)).bound hδ
  have hconst : 0 ≤ K * Real.log 3 + 1 := by positivity
  let M := (K * Real.log 3 + 1) / δ
  have hM : 0 ≤ M := div_nonneg hconst hδ.le
  filter_upwards [hlog, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (M ^ 2)]
    with Y hlog hY hYM
  have hY0 : 0 ≤ Y := zero_le_one.trans hY
  have hlogY : Real.log Y ≤ δ * Real.sqrt Y := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hY),
      abs_of_nonneg (Real.rpow_nonneg hY0 _), Real.sqrt_eq_rpow] using hlog
  have hlogShift : Real.log (2 + Y) ≤ Real.log 3 + Real.log Y := by
    rw [← Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (by linarith : Y ≠ 0)]
    exact Real.log_le_log (by linarith) (by linarith)
  have hroot : M ≤ Real.sqrt Y := by
    simpa only [Real.sqrt_sq hM] using Real.sqrt_le_sqrt hYM
  have hcst : K * Real.log 3 + 1 ≤ δ * Real.sqrt Y := by
    have hh := (div_le_iff₀ hδ).mp hroot
    simpa only [mul_comm] using hh
  have hone : K * Real.log (2 + Y) + 1 ≤ ((K + 1) * δ) * Real.sqrt Y := by
    have h₁ := mul_le_mul_of_nonneg_left hlogShift hK
    have h₂ := mul_le_mul_of_nonneg_left hlogY hK
    nlinarith [h₁, h₂, hcst]
  dsimp only
  let D := (2 / c) * Real.sqrt Y
  change (D + 1) * Real.exp (η * Y + D * (K * Real.log (2 + Y))) ≤ _
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hbudget : D * (K * Real.log (2 + Y) + 1) ≤ ε * Y := by
    refine (mul_le_mul_of_nonneg_left hone hD).trans ?_
    have heq : (2 / c) * ((K + 1) * δ) = ε / 2 := by
      dsimp [δ]
      field_simp
      <;> ring
    calc
      D * (((K + 1) * δ) * Real.sqrt Y) =
          ((2 / c) * ((K + 1) * δ)) * (Real.sqrt Y * Real.sqrt Y) := by dsimp [D]; ring
      _ = (ε / 2) * Y := by rw [heq, Real.mul_self_sqrt hY0]
      _ ≤ ε * Y := by nlinarith [mul_nonneg hε.le hY0]
  calc
    _ ≤ Real.exp D * Real.exp (η * Y + D * (K * Real.log (2 + Y))) :=
      mul_le_mul_of_nonneg_right (Real.add_one_le_exp D) (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      nlinarith [hbudget]

/-- For root width `w` above a fixed log-width cutoff, the full live stack
fits in incoming volume times `(2+w)^(η+ε)`. The path still supplies the
per-frame and per-edge bounds for the concrete schedule. -/
theorem adaptiveFrameSpace_cutoff {c K η ε : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (hε : 0 < ε) :
    ∃ Y₀ : ℝ, ∀ {I : Type} {y volume frame : I → ℝ}
      {i : I} {n : ℕ} {total : ℝ} {w : ℝ}, 0 ≤ w → y i = Real.log (2 + w) → Y₀ ≤ y i →
      AdaptiveFramePath y volume frame c (η * y i) (K * Real.log (2 + y i)) i n total →
      total ≤ volume i * (2 + w) ^ (η + ε) := by
  obtain ⟨Y₀, hY₀⟩ := eventually_atTop.mp (adaptiveFrameMultiplier_eventually_le hc hK hε)
  refine ⟨max 1 Y₀, ?_⟩
  intro I y volume frame i n total w hw hy hY path
  have hpos : 0 < 2 + w := by linarith
  have hB : 0 ≤ K * Real.log (2 + y i) :=
    mul_nonneg hK (Real.log_nonneg (by have := (le_max_left 1 Y₀).trans hY; linarith))
  let D := (2 / c) * Real.sqrt (y i)
  calc
    total ≤ (D + 1) * volume i * Real.exp (η * y i + D * (K * Real.log (2 + y i))) :=
      path.total_le_adaptive hc hB
    _ = volume i * ((D + 1) * Real.exp (η * y i + D * (K * Real.log (2 + y i)))) := by ring
    _ ≤ volume i * Real.exp ((η + ε) * y i) :=
      mul_le_mul_of_nonneg_left (hY₀ _ ((le_max_right 1 Y₀).trans hY)) path.volume_nonneg
    _ = _ := by rw [hy, Real.rpow_def_of_pos hpos, mul_comm (η + ε)]

#print axioms AdaptiveFramePath.total_le_adaptive
#print axioms adaptiveFrameSpace_cutoff

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
