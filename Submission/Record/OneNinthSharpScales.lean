/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthSharpGeometry

namespace OAI.QuantitativeVanDerWaerden

open Filter Topology
open scoped BigOperators

noncomputable section

/-- The sharper inherited run-length bound makes the global arrangement
entropy little-o of the new heavy threshold. -/
theorem eventually_oneNinth_sharp_word_log_small :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (oneNinthSourceWordBoundReal s) ≤ (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) / 75557863725914323419136000000 := by
  have hsmall := Scaling.eventually_rpow_log_le
    (a := 2097151999089 / 2097152000000) (b := 3355443199 / 3355443200) (C := 280) (eps := 1 / 75557863725914323419136000000)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hsmall,
      OneNinthPrimeScale.eventually_mesh_label_card_le,
      eventually_shortRunCodeScale_lt_subsqrt,
      (Real.tendsto_log_atTop.comp
        (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ))
          Filter.atTop Filter.atTop)).eventually_ge_atTop (1 : ℝ),
      Filter.eventually_ge_atTop (2 : ℕ)] with k hsmall hlabels hscale hlog hk
  intro s
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hk2R : (2 : ℝ) ≤ k := by exact_mod_cast (by omega : 2 ≤ k)
  have hlogk : 1 ≤ Real.log (k : ℝ) := by simpa using hlog
  have hD : (s.D : ℝ) ≤ 2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := by
    rw [s.hD]
    have hceil := Nat.ceil_lt_add_one
      (Real.rpow_nonneg (Nat.cast_nonneg k) (1677721599 / 3355443200 : ℝ))
    have hone : 1 ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
    exact_mod_cast (show (⌈(k : ℝ) ^ (1677721599 / 3355443200 : ℝ)⌉₊ : ℝ) ≤
      2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) by linarith)
  have hlabelN : (Fintype.card s.mesh.Label : ℝ) ≤ (k : ℝ) ^ 4 := by
    exact_mod_cast hlabels s
  have hlam : 1 ≤ (oneNinthSourceDilation k : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (dilation_pos (shortRunCodeScale k) k))
  have hkpos : (0 : ℝ) < k := by positivity
  have hloglam : Real.log (oneNinthSourceDilation k : ℝ) ≤
      (shortRunCodeScale k : ℝ) * Real.log (2 * (k : ℝ)) := by
    exact log_dilation_le (hM := by omega)
  have hlog2k : Real.log (2 * (k : ℝ)) ≤ 2 * Real.log k := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (by positivity : (k : ℝ) ≠ 0)]
    have hlog2 : Real.log 2 ≤ Real.log k := Real.log_le_log (by norm_num) hk2R
    linarith
  have hloglam' : Real.log (oneNinthSourceDilation k : ℝ) ≤
      2 * (shortRunCodeScale k : ℝ) * Real.log k := by
    calc
      _ ≤ (shortRunCodeScale k : ℝ) * Real.log (2 * (k : ℝ)) := hloglam
      _ ≤ (shortRunCodeScale k : ℝ) * (2 * Real.log k) :=
        mul_le_mul_of_nonneg_left hlog2k (by positivity)
      _ = _ := by ring
  have hN : (oneNinthSourceUniformCount s : ℝ) =
      (k : ℝ) ^ 2 * (oneNinthSourceDilation k : ℝ) := by
    simp [oneNinthSourceUniformCount, oneNinthSourceDilation, Nat.cast_mul,
      Nat.cast_pow]
  have hNlabel : (oneNinthSourceUniformCount s : ℝ) +
      Fintype.card s.mesh.Label ≤ 2 * (k : ℝ) ^ 4 *
        (oneNinthSourceDilation k : ℝ) := by
    rw [hN]
    have hk2pow : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := by
      have hpow : 1 ≤ (k : ℝ) ^ 2 := by nlinarith [sq_nonneg ((k : ℝ) - 1)]
      calc
        (k : ℝ) ^ 2 = (k : ℝ) ^ 2 * 1 := by ring
        _ ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ 2 := mul_le_mul_of_nonneg_left hpow (by positivity)
        _ = (k : ℝ) ^ 4 := by ring
    have hfirst := mul_le_mul_of_nonneg_right hk2pow (by positivity :
      0 ≤ (oneNinthSourceDilation k : ℝ))
    have hsecond := mul_le_mul_of_nonneg_left hlam (by positivity :
      0 ≤ (k : ℝ) ^ 4)
    nlinarith [hlabelN]
  have hbase : 3 * (k : ℝ) ^ 2 *
      ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1 ≤
        7 * (k : ℝ) ^ 6 * (oneNinthSourceDilation k : ℝ) := by
    have hk6 : 1 ≤ (k : ℝ) ^ 6 := one_le_pow₀ hk1
    have hmul := mul_le_mul_of_nonneg_left hNlabel
      (by positivity : 0 ≤ 3 * (k : ℝ) ^ 2)
    nlinarith [mul_le_mul_of_nonneg_right hk6
      (show 0 ≤ (oneNinthSourceDilation k : ℝ) by positivity)]
  have hlogk_nonneg : 0 ≤ Real.log k := by linarith
  have hlog16 : Real.log 16 ≤ 4 * Real.log k := by
    have hpowNat : 16 ≤ k ^ 4 := by
      have h := Nat.pow_le_pow_left hk 4
      norm_num at h ⊢
      exact h
    have hpow : (16 : ℝ) ≤ (k : ℝ) ^ 4 := by exact_mod_cast hpowNat
    calc
      Real.log 16 ≤ Real.log ((k : ℝ) ^ 4) := Real.log_le_log (by norm_num) hpow
      _ = 4 * Real.log k := by rw [Real.log_pow]; norm_num
  have hlog7 : Real.log 7 ≤ 3 * Real.log k := by
    have hpowNat : 7 ≤ k ^ 3 := by
      have h := Nat.pow_le_pow_left hk 3
      norm_num at h ⊢
      omega
    have hpow : (7 : ℝ) ≤ (k : ℝ) ^ 3 := by exact_mod_cast hpowNat
    calc
      Real.log 7 ≤ Real.log ((k : ℝ) ^ 3) := Real.log_le_log (by norm_num) hpow
      _ = 3 * Real.log k := by rw [Real.log_pow]; norm_num
  have hwordlog : Real.log (oneNinthSourceWordBoundReal s) ≤
      2 * (s.D : ℝ) * (58 + 12 * shortRunCodeScale k) * Real.log k := by
    have htail : Real.log (3 * (k : ℝ) ^ 2 *
        ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ≤
        Real.log 7 + 6 * Real.log k + Real.log (oneNinthSourceDilation k : ℝ) := by
      calc
        _ ≤ Real.log (7 * (k : ℝ) ^ 6 * (oneNinthSourceDilation k : ℝ)) :=
          Real.log_le_log (by positivity) hbase
        _ = _ := by
          rw [Real.log_mul (by positivity : (7 : ℝ) * (k : ℝ) ^ 6 ≠ 0)
            (by positivity : (oneNinthSourceDilation k : ℝ) ≠ 0),
            Real.log_mul (by norm_num : (7 : ℝ) ≠ 0)
            (by positivity : (k : ℝ) ^ 6 ≠ 0), Real.log_pow]
          norm_num
    have htail' : Real.log (3 * (k : ℝ) ^ 2 *
        ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ≤
        (9 + 2 * (shortRunCodeScale k : ℝ)) * Real.log k := by
      nlinarith [htail, hlog7, hloglam', hlogk_nonneg]
    have hlogcount : Real.log (16 *
        (3 * (k : ℝ) ^ 2 *
          ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ^ 6) ≤
        (58 + 12 * (shortRunCodeScale k : ℝ)) * Real.log k := by
      have hmainpos : 0 < 3 * (k : ℝ) ^ 2 *
          ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1 := by positivity
      calc
        _ = Real.log 16 + 6 * Real.log (3 * (k : ℝ) ^ 2 *
            ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) := by
          rw [Real.log_mul (by norm_num : (16 : ℝ) ≠ 0)
            (by exact (pow_pos hmainpos 6).ne'),
            Real.log_pow]
          norm_num
        _ ≤ 4 * Real.log k + 6 * ((9 + 2 * (shortRunCodeScale k : ℝ)) * Real.log k) := by
          exact add_le_add hlog16
            (mul_le_mul_of_nonneg_left htail' (by norm_num))
        _ = _ := by ring
    rw [oneNinthSourceWordBoundReal, Real.log_pow]
    calc
      _ = 2 * (s.D : ℝ) * Real.log (16 *
          (3 * (k : ℝ) ^ 2 *
            ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ^ 6) := by
        norm_num [Nat.cast_mul]
      _ ≤ 2 * (s.D : ℝ) * ((58 + 12 * (shortRunCodeScale k : ℝ)) * Real.log k) :=
        mul_le_mul_of_nonneg_left hlogcount
          (by exact_mod_cast (Nat.zero_le (2 * s.D)))
      _ = _ := by ring
  have hprod : 2 * (s.D : ℝ) * (58 + 12 * shortRunCodeScale k) * Real.log k ≤
      280 * (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) * Real.log k := by
    have hcoef : (58 + 12 * (shortRunCodeScale k : ℝ)) ≤
        70 * (shortRunCodeScale k : ℝ) := by
      have hscale_pos : 1 ≤ (shortRunCodeScale k : ℝ) := by
        have hp := OAI.QuantitativeVanDerWaerden.shortRunCodeScale_ge_dimension k hlogk
        have hone : (1 : ℝ) ≤ (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) := Real.one_le_rpow hk1 (by norm_num)
        linarith
      nlinarith
    have hbound : 2 * (s.D : ℝ) * (shortRunCodeScale k : ℝ) ≤
        4 * (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) := by
      have hpower : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
          (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) = (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) := by
        rw [← Real.rpow_add hkpos]
        norm_num
      calc
        _ ≤ 2 * (2 * (k : ℝ) ^ (1677721599 / 3355443200 : ℝ)) * (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ) := by
          gcongr
        _ = 4 * ((k : ℝ) ^ (1677721599 / 3355443200 : ℝ) *
            (k : ℝ) ^ (524287999857 / 1048576000000 : ℝ)) := by ring
        _ = 4 * (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) := by rw [hpower]
    calc
      2 * (s.D : ℝ) * (58 + 12 * (shortRunCodeScale k : ℝ)) * Real.log k
          ≤ 70 * (2 * (s.D : ℝ) * (shortRunCodeScale k : ℝ) * Real.log k) := by
            have hmul := mul_le_mul_of_nonneg_right hcoef hlogk_nonneg
            nlinarith [hmul]
      _ ≤ 70 * (4 * (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) * Real.log k) := by
            gcongr
      _ = 280 * (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) * Real.log k := by ring
  have hsmall' : 280 * (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) * Real.log k ≤ (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) / 75557863725914323419136000000 := by
    simpa [div_eq_mul_inv, mul_comm] using hsmall
  exact hwordlog.trans (hprod.trans hsmall')

/-- Anchored incidence at the smaller Chernoff weight. -/
theorem eventually_oneNinth_sharp_local_budget :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      (∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
        (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) *
          Real.exp (-(h : ℝ) / 22517998136852480000)) ≤ 1 / (8 * k) := by
  have hdecay := Scaling.tendsto_rpow_mul_exp_neg_rpow
    (a := 2) (b := 1 / 45035996273704960000) (t := 1677721599 / 3355443200) (by norm_num) (by norm_num)
  have htail : ∀ᶠ k : ℕ in Filter.atTop,
      16 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ (1677721599 / 3355443200 : ℝ) / 45035996273704960000) < 1 := by
    have h := (hdecay.const_mul (16 : ℝ)).eventually
      (Iio_mem_nhds (by norm_num : (16 : ℝ) * 0 < 1))
    filter_upwards [h] with k hk
    simpa [Real.rpow_one, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hk
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (472446402513898132480000 : ℝ))
  have hlog1 := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (1 : ℝ))
  filter_upwards [htail, hlog, hlog1, Filter.eventually_ge_atTop (64002000000 : ℕ),
      OneNinthPrimeScale.eventually_dimension_le_k] with k htail hlog hlog1 hk hD
  intro s
  have hkR : (64002000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlogk : 472446402513898132480000 ≤ Real.log (k : ℝ) := by simpa using hlog
  have hlogk1 : 1 ≤ Real.log (k : ℝ) := by simpa using hlog1
  have hDreal : (s.D : ℝ) ≤ k := by exact_mod_cast hD s
  have hscaleEq : (shortRunCodeScale k : ℝ) = (s.D : ℝ) *
      (⌈Real.log k⌉₊ : ℝ) ^ 2 := by
    dsimp [shortRunCodeScale]
    rw [← s.hD]
    norm_num [Nat.cast_mul, Nat.cast_pow]
  have hceilLog : Real.log k ≤ (⌈Real.log k⌉₊ : ℝ) := Nat.le_ceil _
  have hceilSq : (Real.log k) ^ 2 ≤ (⌈Real.log k⌉₊ : ℝ) ^ 2 := by
    have hlogNonneg : (0 : ℝ) ≤ Real.log k := le_trans (by norm_num) hlogk1
    have hdiff := mul_nonneg (sub_nonneg.mpr hceilLog)
      (add_nonneg hlogNonneg (le_trans hlogNonneg hceilLog))
    nlinarith [hdiff]
  have hscaleFloor : (s.D : ℝ) * (Real.log k) ^ 2 ≤ shortRunCodeScale k := by
    rw [hscaleEq]
    exact mul_le_mul_of_nonneg_left hceilSq (by positivity)
  have hscalePow : (k : ℝ) ^ (1677721599 / 3355443200 : ℝ) ≤ shortRunCodeScale k :=
    shortRunCodeScale_ge_dimension k hlogk1
  have hscalePos : (0 : ℝ) < shortRunCodeScale k :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < k)) _) hscalePow
  have hlocalTerm : ∀ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
      (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 22517998136852480000) ≤ Real.exp (-(h : ℝ) / 45035996273704960000) := by
    intro h hh
    have hh' := Finset.mem_Ioc.mp hh
    have hDpos : (0 : ℝ) < s.D := by
      have h : 0 < (s.D : ℝ) := by
        rw [s.hD]
        exact Nat.cast_pos.mpr (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
          (by exact_mod_cast (by omega : 0 < k)) _))
      exact h
    have hhUpper : (h : ℝ) ≤ 2 * k := by exact_mod_cast hh'.2
    have hhPos : (0 : ℝ) < h := by
      have hhlo : (shortRunCodeScale k : ℝ) < h := by exact_mod_cast hh'.1
      linarith
    have hbasePos : (0 : ℝ) < 16000000005 * s.D * h := by positivity
    have hbaseUpper : (16000000005 * (s.D : ℝ) * h : ℝ) ≤ 64002000000 * (k : ℝ) ^ 2 := by
      have hhR : (h : ℝ) ≤ 2 * k := hhUpper
      calc
        _ ≤ 16000000005 * (k : ℝ) * (2 * k) := by gcongr
        _ = 32000000010 * (k : ℝ) ^ 2 := by ring
        _ ≤ 64002000000 * (k : ℝ) ^ 2 := by nlinarith [sq_nonneg (k : ℝ)]
    have hlogBase : Real.log (16000000005 * (s.D : ℝ) * h) ≤ 3 * Real.log k := by
      have hupper : 16000000005 * (s.D : ℝ) * h ≤ 64002000000 * (k : ℝ) ^ 2 := hbaseUpper
      have hlogk64002000000 : Real.log 64002000000 ≤ Real.log k :=
        Real.log_le_log (by norm_num) hkR
      calc
        _ ≤ Real.log (64002000000 * (k : ℝ) ^ 2) := Real.log_le_log hbasePos hupper
        _ = Real.log 64002000000 + 2 * Real.log k := by
          rw [Real.log_mul (by norm_num : (64002000000 : ℝ) ≠ 0)
            (by positivity : (k : ℝ) ^ 2 ≠ 0), Real.log_pow]
          norm_num
        _ ≤ 3 * Real.log k := by linarith
    have hscaleLeh : (shortRunCodeScale k : ℝ) ≤ (h : ℝ) := by
      exact_mod_cast hh'.1.le
    have hhh : (s.D : ℝ) * (Real.log k) ^ 2 ≤ (h : ℝ) :=
      hscaleFloor.trans hscaleLeh
    have hlogFactor : 42 * Real.log k ≤ (Real.log k) ^ 2 / 45035996273704960000 := by
      have h := hlogk
      nlinarith
    have hcount : (14 * (s.D : ℝ)) * Real.log (16000000005 * (s.D : ℝ) * h) ≤
        (h : ℝ) / 45035996273704960000 := by
      calc
        _ ≤ 42 * (s.D : ℝ) * Real.log k := by
          have hc : 0 ≤ (14 : ℝ) * (s.D : ℝ) := by positivity
          calc
            _ = (14 * (s.D : ℝ)) * Real.log (16000000005 * (s.D : ℝ) * h) := by ring
            _ ≤ (14 * (s.D : ℝ)) * (3 * Real.log k) :=
              mul_le_mul_of_nonneg_left hlogBase hc
            _ = _ := by ring
        _ ≤ (s.D : ℝ) * ((Real.log k) ^ 2 / 45035996273704960000) := by
          calc
            _ = (s.D : ℝ) * (42 * Real.log k) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hlogFactor (by positivity)
        _ ≤ (h : ℝ) / 45035996273704960000 := by
          calc
            _ = ((s.D : ℝ) * (Real.log k) ^ 2) / 45035996273704960000 := by ring
            _ ≤ (h : ℝ) / 45035996273704960000 :=
              (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 45035996273704960000)).2 hhh
    have hpowcast : (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) =
        (16000000005 * (s.D : ℝ) * h) ^ ((14 * s.D : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      norm_num [Nat.cast_mul]
    rw [hpowcast, Real.rpow_def_of_pos hbasePos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = (14 * (s.D : ℝ)) * Real.log (16000000005 * (s.D : ℝ) * h) -
          (h : ℝ) / 22517998136852480000 := by norm_num [Nat.cast_mul]; ring
      _ ≤ -(h : ℝ) / 45035996273704960000 := by nlinarith [hcount]
  have hcard : (Finset.Ioc (shortRunCodeScale k) (2 * k)).card ≤ 2 * k := by
    have hsub : Finset.Ioc (shortRunCodeScale k) (2 * k) ⊆ Finset.Icc 1 (2 * k) := by
      intro h hh
      simp only [Finset.mem_Ioc, Finset.mem_Icc] at hh ⊢
      omega
    have hcard' := Finset.card_le_card hsub
    have hbound : (Finset.Icc 1 (2 * k)).card ≤ 2 * k := by
      rw [Nat.card_Icc]
      omega
    exact hcard'.trans hbound
  have hcardR : ((Finset.Ioc (shortRunCodeScale k) (2 * k)).card : ℝ) ≤ 2 * k := by
    exact_mod_cast hcard
  calc
    _ ≤ ∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
        Real.exp (-(h : ℝ) / 45035996273704960000) := Finset.sum_le_sum hlocalTerm
    _ ≤ ∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
        Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000) := by
      apply Finset.sum_le_sum
      intro h hh
      apply Real.exp_le_exp.mpr
      have hle : (shortRunCodeScale k : ℝ) ≤ h := by exact_mod_cast (Finset.mem_Ioc.mp hh).1.le
      nlinarith
    _ = ((Finset.Ioc (shortRunCodeScale k) (2 * k)).card : ℝ) *
        Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000) := by simp
    _ ≤ 2 * (k : ℝ) * Real.exp (-(k : ℝ) ^ (1677721599 / 3355443200 : ℝ) / 45035996273704960000) := by
      have hexp : Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000) ≤
          Real.exp (-(k : ℝ) ^ (1677721599 / 3355443200 : ℝ) / 45035996273704960000) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      gcongr
    _ ≤ 1 / (8 * k) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k)).2
      nlinarith [htail]

/-- The sharp threshold grows while leaving a remainder of at most `k/200`. -/
theorem eventually_oneNinth_sharp_threshold_bound :
    ∀ᶠ k : ℕ in atTop, 53687091200 * oneNinthSharpThreshold k ≤ k := by
  filter_upwards [Scaling.eventually_rpow_le (a := 3355443199 / 3355443200) (b := 1)
    (C := 107374182400) (eps := 1) (by norm_num) (by norm_num) (by norm_num),
    eventually_ge_atTop (1 : ℕ)] with k hpow hk
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hl := Nat.ceil_lt_add_one (Real.rpow_nonneg (Nat.cast_nonneg k) (3355443199 / 3355443200 : ℝ))
  have hh := Real.one_le_rpow hkR (by norm_num : (0 : ℝ) ≤ 3355443199 / 3355443200)
  have hc : (oneNinthSharpThreshold k : ℝ) ≤ 2 * (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) := by
    unfold oneNinthSharpThreshold
    linarith
  have hpow' : 107374182400 * (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) ≤ k := by simpa using hpow
  have hfinal := (mul_le_mul_of_nonneg_left hc (by norm_num : (0 : ℝ) ≤ 53687091200)).trans
    (show 53687091200 * (2 * (k : ℝ) ^ (3355443199 / 3355443200 : ℝ)) ≤ k by simpa only [← mul_assoc, show (53687091200 : ℝ) * 2 = 107374182400 by norm_num] using hpow')
  exact_mod_cast hfinal

/-- Scalar margins for the smaller sharp-event weights; the short-event
margin uses the same weight as the inherited three-family proof. -/
theorem eventually_oneNinth_sharp_scalar_margins :
    ∀ᶠ k : ℕ in atTop,
      (2 + Real.log 2 ≤ (shortRunCodeScale k : ℝ) / 22517998136852480000) ∧
      (2 + Real.log 2 ≤ (oneNinthSharpThreshold k : ℝ) / 37778931862957161709568000000) := by
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually_ge_atTop 1
  filter_upwards [hlog,
    Scaling.eventually_le_nat_rpow (by norm_num : (0 : ℝ) < 1677721599 / 3355443200)
      (22517998136852480000 * (2 + Real.log 2)),
    Scaling.eventually_le_nat_rpow (by norm_num : (0 : ℝ) < 3355443199 / 3355443200)
      (37778931862957161709568000000 * (2 + Real.log 2))] with k hk ha hb
  have hshort := shortRunCodeScale_ge_dimension k hk
  have hthreshold : (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) ≤ (oneNinthSharpThreshold k : ℝ) := Nat.le_ceil _
  constructor <;> linarith

/-- Allow every proposed block gap, plus the zero-gap case; even all such
weighted tests together fit within one eighth of the inverse length. -/
theorem eventually_oneNinth_sharp_outside_budget :
    ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k, ∀ T : ℕ,
      (T : ℝ) ≤ oneNinthSourceWordBoundReal s →
      ((2 * (k : ℝ) + 1) * (T : ℝ)) *
        Real.exp (-(oneNinthSharpThreshold k : ℝ) / 37778931862957161709568000000) ≤ 1 / (8 * k) := by
  have hdecay := Scaling.tendsto_rpow_mul_exp_neg_rpow
    (a := 2) (b := 1 / 75557863725914323419136000000) (t := 3355443199 / 3355443200) (by norm_num) (by norm_num)
  have htail := (hdecay.const_mul (24 : ℝ)).eventually
    (Iio_mem_nhds (by norm_num : (24 : ℝ) * 0 < 1))
  filter_upwards [eventually_oneNinth_sharp_word_log_small, htail, eventually_ge_atTop (1 : ℕ)]
    with k hword htail hk
  intro s T hT
  let x : ℝ := (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) / 75557863725914323419136000000
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hthreshold : 2 * x ≤ (oneNinthSharpThreshold k : ℝ) / 37778931862957161709568000000 := by
    have hceil : (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) ≤ (oneNinthSharpThreshold k : ℝ) := Nat.le_ceil _
    dsimp [x]
    linarith
  have hWpos : 0 < oneNinthSourceWordBoundReal s := by
    dsimp [oneNinthSourceWordBoundReal]; positivity
  have hT' : (T : ℝ) ≤ Real.exp x := hT.trans (by
    rw [← Real.exp_log hWpos]
    exact Real.exp_le_exp.mpr (hword s))
  have hf : (2 * (k : ℝ) + 1) ≤ 3 * k := by linarith
  have htail' : 24 * ((k : ℝ) ^ (2 : ℕ) * Real.exp (-x)) < 1 := by
    have he : -(1 / 75557863725914323419136000000 : ℝ) * (k : ℝ) ^ (3355443199 / 3355443200 : ℝ) = -x := by dsimp [x]; ring
    have hp : (k : ℝ) ^ (2 : ℝ) = (k : ℝ) ^ (2 : ℕ) := by
      exact Real.rpow_natCast _ 2
    simpa only [hp, he] using htail
  calc
    _ ≤ (3 * (k : ℝ) * Real.exp x) * Real.exp (- (2 * x)) := by
      gcongr
      linarith
    _ = 3 * (k : ℝ) * Real.exp (-x) := by
      rw [mul_assoc, ← Real.exp_add, show x + -(2 * x) = -x by ring]
    _ ≤ _ := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k)).2
      convert htail'.le using 1
      ring

end

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
