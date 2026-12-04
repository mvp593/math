import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogBoundsRadial
import ArtinPrimitiveRoots.Theta.Proofs.«TH-C-SHEET».LogBoundsExp

set_option autoImplicit false
noncomputable section

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.A1.Theta

namespace ArtinPrimitiveRoots.Proofs.thsol_smooth

theorem th_c_sheet_log_bounds (m : ℤ) (hm : m = 1 ∨ m = -1) (c : ℂ)
    (hctrl : ∀ j : ℕ, ∃ E F : ℝ, 0 ≤ E ∧ 0 ≤ F ∧
      (∀ x : ℝ, 0 < x → ‖iteratedDeriv j (cubicLogProfile 1 x) 0‖ ≤
        E * x ^ (-(1 / 3 : ℝ))) ∧
      (∀ x : ℝ, 1 ≤ x → ‖iteratedDeriv j (cubicLogProfile 1 x) 0‖ ≤
        F * Real.exp (-x / 4))) :
    ∀ (j : ℕ) (A : ℝ), 0 < A → ∃ C : ℝ, ∀ y : ℂ, y ≠ 0 →
      ‖normDeriv j (fun y : ℂ => c * (Complex.normSq y : ℂ) * omegaAng m y *
        (besselK (1 / 3) (4 * Real.pi * ‖y‖) : ℂ)) y‖ ≤
          C * min (Complex.normSq y ^ (1 / 3 : ℝ)) (Complex.normSq y ^ (-A)) := by
  intro j A hA
  obtain ⟨E, F, hE, hF, hsmall, hlarge⟩ := hctrl j
  let κ : ℝ := 4 * Real.pi
  have hκ : 0 < κ := by dsimp only [κ]; positivity
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * A + 2)
  let D : ℝ := (n.factorial : ℝ) / Real.pi ^ n
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  let Cs : ℝ := ‖c‖ * E * κ ^ (-(1 / 3 : ℝ))
  let Cl : ℝ := ‖c‖ * F * D
  have hCs : 0 ≤ Cs := by dsimp only [Cs]; positivity
  have hCl : 0 ≤ Cl := by dsimp only [Cl]; positivity
  refine ⟨max Cs Cl, ?_⟩
  intro y hy
  let r : ℝ := ‖y‖
  have hr : 0 < r := norm_pos_iff.mpr hy
  have hx : 0 < κ * r := mul_pos hκ hr
  rw [th_c_sheet_radial_norm m c j y hy, Complex.normSq_eq_norm_sq]
  change ‖iteratedDeriv j (cubicLogProfile 1 (κ * r)) 0‖ * (‖c‖ * r ^ 2) ≤
    max Cs Cl * min ((r ^ 2) ^ (1 / 3 : ℝ)) ((r ^ 2) ^ (-A))
  by_cases hr1 : r ≤ 1
  · have hmin : min ((r ^ 2) ^ (1 / 3 : ℝ)) ((r ^ 2) ^ (-A)) =
        (r ^ 2) ^ (1 / 3 : ℝ) := by
      apply min_eq_left
      apply Real.rpow_le_rpow_of_exponent_ge (sq_pos_of_pos hr)
        (by nlinarith) (by linarith)
    have hscale : r ^ 2 * (κ * r) ^ (-(1 / 3 : ℝ)) =
        κ ^ (-(1 / 3 : ℝ)) * r ^ (5 / 3 : ℝ) := by
      calc
        r ^ 2 * (κ * r) ^ (-(1 / 3 : ℝ)) =
            κ ^ (-(1 / 3 : ℝ)) * (r ^ (2 : ℝ) * r ^ (-(1 / 3 : ℝ))) := by
          rw [Real.mul_rpow hκ.le hr.le, Real.rpow_two]
          ring
        _ = κ ^ (-(1 / 3 : ℝ)) * r ^ ((2 : ℝ) + -(1 / 3 : ℝ)) := by
          rw [Real.rpow_add hr]
        _ = _ := by norm_num
    rw [hmin]
    calc
      ‖iteratedDeriv j (cubicLogProfile 1 (κ * r)) 0‖ * (‖c‖ * r ^ 2) ≤
          (E * (κ * r) ^ (-(1 / 3 : ℝ))) * (‖c‖ * r ^ 2) :=
        mul_le_mul_of_nonneg_right (hsmall (κ * r) hx) (by positivity)
      _ = Cs * r ^ (5 / 3 : ℝ) := by
        calc
          _ = (‖c‖ * E) * (r ^ 2 * (κ * r) ^ (-(1 / 3 : ℝ))) := by ring
          _ = _ := by rw [hscale]; dsimp only [Cs]; ring
      _ ≤ Cs * r ^ (2 / 3 : ℝ) := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)) hCs
      _ = Cs * (r ^ 2) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast_mul hr.le 2]
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left Cs Cl) (Real.rpow_nonneg (sq_nonneg r) _)
  · have hr1' : 1 ≤ r := (lt_of_not_ge hr1).le
    have hxr : 1 ≤ κ * r := by
      apply le_trans (show 1 ≤ κ by dsimp only [κ]; linarith [Real.two_le_pi])
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hr1' hκ.le
    have hmin : min ((r ^ 2) ^ (1 / 3 : ℝ)) ((r ^ 2) ^ (-A)) = (r ^ 2) ^ (-A) := by
      apply min_eq_right
      apply Real.rpow_le_rpow_of_exponent_le (by nlinarith) (by linarith)
    have hcancel : r ^ (2 * A + 2) * (r ^ 2) ^ (-A) = r ^ 2 := by
      rw [← Real.rpow_natCast_mul hr.le 2, ← Real.rpow_add hr]
      convert Real.rpow_natCast r 2 using 1 <;> ring
    have hdecay : r ^ 2 * Real.exp (-Real.pi * r) ≤ D * (r ^ 2) ^ (-A) := by
      calc
        r ^ 2 * Real.exp (-Real.pi * r) =
            (r ^ (2 * A + 2) * Real.exp (-Real.pi * r)) * (r ^ 2) ^ (-A) := by
          conv_lhs => rw [← hcancel]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (th_c_sheet_exp_bound A n hn r hr1') (Real.rpow_nonneg (sq_nonneg r) _)
    rw [hmin]
    calc
      ‖iteratedDeriv j (cubicLogProfile 1 (κ * r)) 0‖ * (‖c‖ * r ^ 2) ≤
          (F * Real.exp (-(κ * r) / 4)) * (‖c‖ * r ^ 2) :=
        mul_le_mul_of_nonneg_right (hlarge (κ * r) hxr) (by positivity)
      _ = (‖c‖ * F) * (r ^ 2 * Real.exp (-Real.pi * r)) := by
        rw [show -(κ * r) / 4 = -Real.pi * r by dsimp only [κ]; ring]
        ring
      _ ≤ (‖c‖ * F) * (D * (r ^ 2) ^ (-A)) :=
        mul_le_mul_of_nonneg_left hdecay (by positivity)
      _ = Cl * (r ^ 2) ^ (-A) := by dsimp only [Cl]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right Cs Cl) (Real.rpow_nonneg (sq_nonneg r) _)

end ArtinPrimitiveRoots.Proofs.thsol_smooth
