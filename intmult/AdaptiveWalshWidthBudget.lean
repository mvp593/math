/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshParameters
import OAI.Computability.NearSquareRoot.Asymptotic

/-! Width estimates for the selected Walsh geometry and its padding. -/

namespace AdaptiveTape

open Filter Asymptotics
open OAI.Computability.NearSquareRoot

theorem walshBatchWidth_pos (k : ℕ) : 0 < walshBatchWidth k := by
  obtain ⟨b, hb, _⟩ := walshBatchWidth_dyadic k
  rw [hb]
  exact Nat.two_pow_pos _

private theorem walshBatchExponent_le (k : ℕ) :
    ∃ b : ℕ, walshBatchWidth k = 2^b ∧
      (b : ℝ) ≤ 224 * (Nat.clog 2 (2 + k) : ℝ) ^ (4/5 : ℝ) := by
  obtain ⟨b, eq, hb⟩ := walshBatchWidth_dyadic k
  let e : ℝ := walshQueryExponent k
  let x : ℝ := Nat.clog 2 (2+k)
  have he : 1 ≤ e := by
    dsimp only [e]
    exact_mod_cast (show 1 ≤ walshQueryExponent k from Nat.two_pow_pos _)
  have expFit : e^5 ≤ 4*x^2 := by
    dsimp only [e, x]
    exact_mod_cast (walshQueryExponent_fifthPower k).2
  have hsquare : e^2 ≤ 4 * x^(4/5 : ℝ) := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ e^5) expFit
      (by norm_num : 0 ≤ (2/5 : ℝ))
    rw [Real.mul_rpow (by norm_num : 0 ≤ (4 : ℝ)) (by positivity : 0 ≤ x^2)] at h
    have h₁ : (e^5)^(2/5 : ℝ) = e^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ e)]
      norm_num
    have h₂ : (x^2)^(2/5 : ℝ) = x^(4/5 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : 0 ≤ x)]
      congr 1
      norm_num
    rw [h₁, h₂] at h
    have hfour : (4:ℝ)^(2/5 : ℝ) ≤ 4 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4)
          (by norm_num : (2/5 : ℝ) ≤ 1)
    exact h.trans (mul_le_mul_of_nonneg_right hfour (by positivity))
  have bBound : (b : ℝ) ≤ 14*(e+1)^2 := by
    have h : b ≤ 14*(walshQueryExponent k+1)^2 := by
      simpa only [walshShiftDegree, walshQueryCount_clog] using hb
    dsimp only [e]
    exact_mod_cast h
  refine ⟨b, eq, ?_⟩
  calc
    (b : ℝ) ≤ 14*(e+1)^2 := bBound
    _ ≤ 14*(2*e)^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) _) (by norm_num)
    _ = 56*e^2 := by ring
    _ ≤ _ := by linarith only [hsquare]

private theorem logWidth_tendsto :
    Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
  Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

/-- Every fixed polynomial in the generated batch width is subpower in
the address width. The estimate uses the exponent of the actual dyadic
batch size chosen by the selector. -/
theorem walshBatchWidth_pow_subpower (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ((walshBatchWidth k ^ d : ℕ) : ℝ) ≤ (k : ℝ)^ε := by
  let B : ℝ := 1 + (Real.log 2)⁻¹
  let C : ℝ := 224 * (3*B) * d * Real.log 2
  have hl₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hlarge := (tendsto_rpow_atTop (show (0 : ℝ) < 1/5 by norm_num)).comp logWidth_tendsto
  filter_upwards [eventually_ge_atTop (2 : ℕ), logWidth_tendsto.eventually_ge_atTop 1,
    hlarge.eventually_ge_atTop (C/ε)] with k hk hz hroot
  let z := Real.log (k : ℝ)
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hz₀ : 0 < z := zero_lt_one.trans_le hz
  have hlog₂ : Real.log 2 ≤ z := Real.log_le_log (by norm_num) hk'
  obtain ⟨b, eq, hbound⟩ := walshBatchExponent_le k
  have hx : (Nat.clog 2 (2+k) : ℝ) ≤ 3*B*z := by
    have clog := clog_le_logScale (show 0 < 2+k by omega)
    have hclog : (Nat.clog 2 (2+k) : ℝ) ≤ B * logScale (2+k) :=
      (by exact_mod_cast le_max_right 1 (Nat.clog 2 (2+k)) :
        (Nat.clog 2 (2+k) : ℝ) ≤ ↑(max 1 (Nat.clog 2 (2+k)))).trans clog
    have log := Real.log_le_log (by positivity : 0 < 2+(k:ℝ)) (show 2+(k:ℝ) ≤ 2*k by linarith)
    rw [Real.log_mul (by norm_num) (by linarith : (k:ℝ) ≠ 0)] at log
    refine hclog.trans ?_
    calc
      _ ≤ B*(3*z) := by
        apply mul_le_mul_of_nonneg_left _ hB.le
        unfold logScale
        push_cast
        linarith only [log, hlog₂, hz]
      _ = _ := by ring
  have h3B : 1 ≤ 3*B := by dsimp [B]; linarith [inv_nonneg.mpr hl₂.le]
  have hb : (b : ℝ) ≤ (224*(3*B))*z^(4/5 : ℝ) := by
    refine hbound.trans ?_
    calc
      _ ≤ 224 * ((3*B)*z)^(4/5 : ℝ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hx (by norm_num)) (by norm_num)
      _ = 224 * ((3*B)^(4/5 : ℝ)*z^(4/5 : ℝ)) := by
        rw [Real.mul_rpow (by positivity) hz₀.le]
      _ ≤ _ := by
        have h := Real.rpow_le_rpow_of_exponent_le h3B (by norm_num : (4/5 : ℝ) ≤ 1)
        rw [Real.rpow_one] at h
        calc
          _ ≤ 224 * ((3*B)*z^(4/5 : ℝ)) := by gcongr
          _ = _ := by ring
  have hC' : C ≤ ε*z^(1/5 : ℝ) := by
    have h := (div_le_iff₀ hε).mp (show C/ε ≤ z^(1/5 : ℝ) from hroot)
    linarith
  have hpower : z^(4/5 : ℝ)*z^(1/5 : ℝ) = z := by
    rw [← Real.rpow_add hz₀, show (4/5 : ℝ)+(1/5) = 1 by norm_num, Real.rpow_one]
  have hexp : (b : ℝ)*d*Real.log 2 ≤ ε*z := by
    have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg d)) hl₂.le
    have h' := mul_le_mul_of_nonneg_right hC' (Real.rpow_nonneg hz₀.le (4/5))
    calc
      _ ≤ (224*(3*B)*z^(4/5 : ℝ))*d*Real.log 2 := h
      _ = C*z^(4/5 : ℝ) := by unfold C; ring
      _ ≤ ε*(z^(4/5 : ℝ)*z^(1/5 : ℝ)) := by linarith only [h']
      _ = _ := by rw [hpower]
  rw [eq, ← pow_mul]
  push_cast
  rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    Real.rpow_def_of_pos (by positivity : (0 : ℝ) < k)]
  apply Real.exp_le_exp.mpr
  push_cast
  simpa only [z, mul_comm (Real.log 2), mul_comm (Real.log (k : ℝ))] using hexp

/-- A fixed power of the selected width fits every logarithmic-depth
agenda. At power one this is the padding guard used by the Walsh row. -/
theorem walshBatchWidth_pow_fits (d : ℕ) :
    ∀ᶠ k : ℕ in atTop, (Nat.log 2 k + 1) * walshBatchWidth k ^ d ≤ k/2 := by
  let B : ℝ := 1 + (Real.log 2)⁻¹
  have hB : 0 < B := by dsimp [B]; positivity
  have hsmall := (isLittleO_iff.mp ((isLittleO_log_rpow_atTop
    (show (0 : ℝ) < 1/4 by norm_num)).const_mul_left (2*B+1))) (show (0 : ℝ) < 1 by norm_num)
  filter_upwards [eventually_ge_atTop (4 : ℕ), logWidth_tendsto.eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually hsmall,
    walshBatchWidth_pow_subpower d (show (0 : ℝ) < 1/4 by norm_num)] with k hk hlog hs hw
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hclog := clog_le_logScale (show 0 < k by omega)
  have hfloor : (Nat.log 2 k : ℝ) ≤ ↑(max 1 (Nat.clog 2 k)) := by
    exact_mod_cast (Nat.log_le_clog 2 k).trans (le_max_right 1 (Nat.clog 2 k))
  have hsize : (Nat.log 2 k : ℝ)+1 ≤ (2*B+1)*Real.log k := by
    have h := hfloor.trans hclog
    change (Nat.log 2 k : ℝ) ≤ B*(1+Real.log k) at h
    nlinarith only [h, hlog, mul_nonneg hB.le (show 0 ≤ Real.log (k:ℝ)-1 by linarith)]
  have hs' : (2*B+1)*Real.log k ≤ (k:ℝ)^(1/4 : ℝ) := by
    apply (le_abs_self _).trans
    simpa only [Real.norm_eq_abs, one_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg k) (1/4))] using hs
  have hsqrt : (k:ℝ)^(1/4 : ℝ)*(k:ℝ)^(1/4 : ℝ) = Real.sqrt k := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < k), Real.sqrt_eq_rpow]
    congr 1
    norm_num
  have hroot : Real.sqrt k ≤ (k:ℝ)/2 := by
    have h := Real.sqrt_le_sqrt hk'
    have h4 : Real.sqrt 4 = 2 := by norm_num
    rw [h4] at h
    nlinarith only [Real.sq_sqrt (Nat.cast_nonneg k : (0 : ℝ) ≤ k), h]
  have hprod : (((Nat.log 2 k+1)*walshBatchWidth k ^ d : ℕ) : ℝ) ≤ (k:ℝ)/2 := by
    push_cast only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact (mul_le_mul (hsize.trans hs') hw (Nat.cast_nonneg _) (by positivity)).trans (hsqrt.trans_le hroot)
  have hn : 2 * ((Nat.log 2 k+1)*walshBatchWidth k ^ d) ≤ k := by
    exact_mod_cast (show 2 * ((((Nat.log 2 k+1)*walshBatchWidth k ^ d : ℕ) : ℝ)) ≤ (k:ℝ) by linarith only [hprod])
  omega

#print axioms walshBatchWidth_pow_subpower
#print axioms walshBatchWidth_pow_fits

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
