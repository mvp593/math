/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.OneNinthWordFamily
import Submission.Record.ShortPeriodEvents
import Submission.Record.OneNinthThirdFamily
import Submission.OAI.Combinatorics.ProgressionColoring.EligibleOuterColoring
import Submission.OAI.Combinatorics.ProgressionColoring.WordDichotomy

namespace OAI.QuantitativeVanDerWaerden

open Filter Topology
open scoped BigOperators

noncomputable section

/-- Dilation of all endpoint short periods used by the low-entropy run
coding, with the requested progression length as its outer horizon. -/
def oneNinthSourceDilation (k : ℕ) : ℕ :=
  OAI.QuantitativeVanDerWaerden.dilation (shortRunCodeScale k) k

def oneNinthSourceUniformCount {k : ℕ} (_s : OneNinthPrimeScale k) : ℕ :=
  k ^ 2 * oneNinthSourceDilation k

def oneNinthSourceWordBound {k : ℕ} (s : OneNinthPrimeScale k) : ℕ :=
  (16 * (3 * k ^ 2 * (oneNinthSourceUniformCount s + Fintype.card s.mesh.Label) + 1) ^ 6) ^
    (2 * s.D)

def oneNinthSourceWordBoundReal {k : ℕ} (s : OneNinthPrimeScale k) : ℝ :=
  (16 * (3 * (k : ℝ) ^ 2 *
    ((oneNinthSourceUniformCount s : ℝ) + Fintype.card s.mesh.Label) + 1) ^
      (6 : ℕ)) ^ (2 * s.D)

/-- A source-shaped outer coloring on the new prime-power scale. The actual
word family and its arrangement count are fields, and the local coloring
conditions are exactly the pinned `OuterBalanced` conditions. -/
structure OneNinthOuterChoice {k : ℕ} (s : OneNinthPrimeScale k) where
  words : Finset (Fin k → FullLabel s.D
    (Fin (oneNinthSourceUniformCount s)) s.mesh.Label)
  color : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label → Bool
  word_mem : ∀ a d : CyclicGroup s.q s.D,
    oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
      (oneNinthSourceUniformCount s)
      (by
        have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
        exact Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _)) a d ∈ words
  card_le : words.card ≤ oneNinthSourceWordBound s
  balanced : OuterBalanced (oneNinthSourceUniformCount s)
    (by
      have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
      exact Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _))
    s.mesh (1 / (1000000000 * (s.D : ℝ))) (oneNinthSourceDilation k) (k / 2) words
    (Finset.Ioc (shortRunCodeScale k) (2 * k)) color

/-- The source global outer-word test gives a useful dichotomy on the actual
one-ninth cyclic word: it is rich in both colors, or some literal full label
occurs at least twice. This records the precise output currently available
before the stronger heavy-return/dimension argument. -/
theorem OneNinthOuterChoice.rich_or_heavyLabel {k : ℕ}
    (s : OneNinthPrimeScale k) (o : OneNinthOuterChoice s)
    (a d : CyclicGroup s.q s.D) :
    (∀ b : Bool, k ≤ 100 * (Finset.univ.filter fun j : Fin k =>
      o.color (oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
        (oneNinthSourceUniformCount s)
        (by
          have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
          exact Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _)) a d j) = b).card) ∨
    ∃ beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label,
      k < (k / 2) * (Finset.univ.filter fun j : Fin k =>
        oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
          (oneNinthSourceUniformCount s)
          (by
            have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
            exact Nat.mul_pos (pow_pos hk 2) (dilation_pos _ _)) a d j = beta).card := by
  let hn : 0 < oneNinthSourceUniformCount s := by
    dsimp [oneNinthSourceUniformCount]
    exact Nat.mul_pos (pow_pos
      (lt_of_lt_of_le (by decide : 0 < 3) s.k_lower) 2) (dilation_pos _ _)
  let word := oneNinthFullLabelWord s s.mesh (oneNinthSourceDilation k)
    (oneNinthSourceUniformCount s) hn a d
  have hbalance : k ≤ 10 * (OuterWordTests.lightPositions (k / 2) word).card →
      ∀ b, (OuterWordTests.lightPositions (k / 2) word).card ≤
        4 * ((OuterWordTests.lightPositions (k / 2) word).filter
          fun j => o.color (word j) = b).card := by
    intro hlight b
    exact o.balanced.global_words word (o.word_mem a d) hlight b
  rcases rich_or_heavy_word (M := k / 2) word o.color hbalance with hrich | ⟨_, ⟨i, hi⟩⟩
  · exact Or.inl hrich
  · right
    refine ⟨word i, ?_⟩
    simpa only [OuterWordTests.multiplicity, word] using hi

/-- The third-family scalar margin already forces the first admissible outer
period to exceed the pinned lower-period cutoff. -/
theorem eventually_oneNinthOuterPeriodLower :
    ∀ᶠ k : ℕ in Filter.atTop, 200 ≤ shortRunCodeScale k := by
  filter_upwards [eventually_oneNinth_third_family_scalar_margins] with k hm
  have hreal : (200 : ℝ) ≤ shortRunCodeScale k := by
    have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    nlinarith [hm.1]
  exact_mod_cast hreal

/-- The actual affine-arrangement word cover has sublinear logarithmic size:
its leading exponent is bounded by `D * shortRunCodeScale * log k`, which is
`O(k^(99/100) log k)`. -/
theorem eventually_oneNinthOuterWord_log_small :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      Real.log (oneNinthSourceWordBoundReal s) ≤ (k : ℝ) / 1280 := by
  have hsmall := Scaling.eventually_rpow_log_le
    (a := 2097151999089 / 2097152000000) (b := 1) (C := 280) (eps := 1 / 1280)
    (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hsmall,
      OneNinthPrimeScale.eventually_mesh_label_card_le,
      OAI.QuantitativeVanDerWaerden.eventually_shortRunCodeScale_lt_subsqrt,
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
  have hsmall' : 280 * (k : ℝ) ^ (2097151999089 / 2097152000000 : ℝ) * Real.log k ≤ k / 1280 := by
    simpa [div_eq_mul_inv, mul_comm] using hsmall
  exact hwordlog.trans (hprod.trans hsmall')

/-- The anchored short-period contribution is eventually below `1/1000`.
The proof uses the exact `D * ceil(log k)^2` run horizon, rather than the
baseline construction's much smaller local-tail cutoff. -/
theorem eventually_oneNinthOuter_local_budget :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      (∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
        (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) *
          Real.exp (-(h : ℝ) / 64)) ≤ 1 / (8 * k) := by
  have hdecay := Scaling.tendsto_rpow_mul_exp_neg_rpow
    (a := 2) (b := 1 / 128) (t := 1677721599 / 3355443200) (by norm_num) (by norm_num)
  have htail : ∀ᶠ k : ℕ in Filter.atTop,
      16 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) ^ (1677721599 / 3355443200 : ℝ) / 128) < 1 := by
    have h := (hdecay.const_mul (16 : ℝ)).eventually
      (Iio_mem_nhds (by norm_num : (16 : ℝ) * 0 < 1))
    filter_upwards [h] with k hk
    simpa [Real.rpow_one, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hk
  have hlog := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (5376 : ℝ))
  have hlog1 := (Real.tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop)).eventually
      (eventually_ge_atTop (1 : ℝ))
  filter_upwards [htail, hlog, hlog1, Filter.eventually_ge_atTop (64002000000 : ℕ),
      OneNinthPrimeScale.eventually_dimension_le_k] with k htail hlog hlog1 hk hD
  intro s
  have hkR : (64002000000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
  have hlogk : 5376 ≤ Real.log (k : ℝ) := by simpa using hlog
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
        Real.exp (-(h : ℝ) / 64) ≤ Real.exp (-(h : ℝ) / 128) := by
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
    have hlogFactor : 42 * Real.log k ≤ (Real.log k) ^ 2 / 128 := by
      have h := hlogk
      nlinarith
    have hcount : (14 * (s.D : ℝ)) * Real.log (16000000005 * (s.D : ℝ) * h) ≤
        (h : ℝ) / 128 := by
      calc
        _ ≤ 42 * (s.D : ℝ) * Real.log k := by
          have hc : 0 ≤ (14 : ℝ) * (s.D : ℝ) := by positivity
          calc
            _ = (14 * (s.D : ℝ)) * Real.log (16000000005 * (s.D : ℝ) * h) := by ring
            _ ≤ (14 * (s.D : ℝ)) * (3 * Real.log k) :=
              mul_le_mul_of_nonneg_left hlogBase hc
            _ = _ := by ring
        _ ≤ (s.D : ℝ) * ((Real.log k) ^ 2 / 128) := by
          calc
            _ = (s.D : ℝ) * (42 * Real.log k) := by ring
            _ ≤ _ := mul_le_mul_of_nonneg_left hlogFactor (by positivity)
        _ ≤ (h : ℝ) / 128 := by
          calc
            _ = ((s.D : ℝ) * (Real.log k) ^ 2) / 128 := by ring
            _ ≤ (h : ℝ) / 128 :=
              (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 128)).2 hhh
    have hpowcast : (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) =
        (16000000005 * (s.D : ℝ) * h) ^ ((14 * s.D : ℕ) : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      norm_num [Nat.cast_mul]
    rw [hpowcast, Real.rpow_def_of_pos hbasePos, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    calc
      _ = (14 * (s.D : ℝ)) * Real.log (16000000005 * (s.D : ℝ) * h) -
          (h : ℝ) / 64 := by norm_num [Nat.cast_mul]; ring
      _ ≤ -(h : ℝ) / 128 := by nlinarith [hcount]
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
        Real.exp (-(h : ℝ) / 128) := Finset.sum_le_sum hlocalTerm
    _ ≤ ∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
        Real.exp (-(shortRunCodeScale k : ℝ) / 128) := by
      apply Finset.sum_le_sum
      intro h hh
      apply Real.exp_le_exp.mpr
      have hle : (shortRunCodeScale k : ℝ) ≤ h := by exact_mod_cast (Finset.mem_Ioc.mp hh).1.le
      nlinarith
    _ = ((Finset.Ioc (shortRunCodeScale k) (2 * k)).card : ℝ) *
        Real.exp (-(shortRunCodeScale k : ℝ) / 128) := by simp
    _ ≤ 2 * (k : ℝ) * Real.exp (-(k : ℝ) ^ (1677721599 / 3355443200 : ℝ) / 128) := by
      have hexp : Real.exp (-(shortRunCodeScale k : ℝ) / 128) ≤
          Real.exp (-(k : ℝ) ^ (1677721599 / 3355443200 : ℝ) / 128) := by
        apply Real.exp_le_exp.mpr
        nlinarith
      gcongr
    _ ≤ 1 / (8 * k) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k)).2
      nlinarith [htail]

/-- With the improved arrangement entropy bound, the global outer test may
use `M=floor(k/2)`. This is the scale at which failure of lightness supplies
the multiplicity required by the closest-return argument. -/
theorem eventually_oneNinthOuter_row_budget :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k, ∀ T : ℕ,
      (T : ℝ) ≤ oneNinthSourceWordBoundReal s →
      ((k * T : ℕ) : ℝ) *
        Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) ≤ 1 / (8 * k) := by
  have hdecay := Scaling.tendsto_rpow_mul_exp_neg_rpow
    (a := 2) (b := 1 / 1280) (t := 1) (by norm_num) (by norm_num)
  have hrowlim : ∀ᶠ k : ℕ in Filter.atTop,
      8 * (k : ℝ) ^ 2 * Real.exp (-(k : ℝ) / 1280 + 11 / 320) < 1 := by
    have h := (hdecay.const_mul (8 * Real.exp (11 / 320 : ℝ))).eventually
      (Iio_mem_nhds (by
        change 8 * Real.exp (11 / 320 : ℝ) * (0 : ℝ) < (1 : ℝ)
        norm_num))
    filter_upwards [h] with k hk
    have he : Real.exp (11 / 320 : ℝ) *
        Real.exp (-(1 / 1280 : ℝ) * (k : ℝ)) =
        Real.exp (-(k : ℝ) / 1280 + 11 / 320) := by
      rw [← Real.exp_add]
      congr 1
      ring_nf
    have hrewrite : Real.exp (-(k : ℝ) / 1280 + 11 / 320) =
        Real.exp (11 / 320 : ℝ) * Real.exp (-(1 / 1280 : ℝ) * (k : ℝ)) := by
      rw [← he]
    calc
      _ = (8 * Real.exp (11 / 320 : ℝ)) *
          ((k : ℝ) ^ 2 * Real.exp (-(1 / 1280 : ℝ) * (k : ℝ))) := by
        rw [hrewrite]
        ring
      _ < 1 := by simpa [Real.rpow_one, mul_assoc, mul_left_comm, mul_comm] using hk
  filter_upwards [eventually_oneNinthOuterWord_log_small, hrowlim] with k hword hrow
  intro s T hT
  have hkpos : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hwordpos : 0 < oneNinthSourceWordBoundReal s := by
    dsimp [oneNinthSourceWordBoundReal]
    positivity
  have hTle : (T : ℝ) ≤ Real.exp ((k : ℝ) / 1280) := by
    calc
      _ ≤ oneNinthSourceWordBoundReal s := hT
      _ = Real.exp (Real.log (oneNinthSourceWordBoundReal s)) := by
        rw [Real.exp_log hwordpos]
      _ ≤ Real.exp ((k : ℝ) / 1280) := Real.exp_le_exp.mpr (hword s)
  have hfloor : (k : ℝ) / 2 - 1 ≤ (k / 2 : ℕ) := by
    have hnat : k ≤ 2 * (k / 2) + 1 := by omega
    have hnatR : (k : ℝ) ≤ 2 * ((k / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast hnat
    nlinarith
  have hfactor : Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) ≤
      Real.exp (-(k : ℝ) / 640 + 11 / 320) := by
    apply Real.exp_le_exp.mpr
    have hfloor' := (div_le_div_iff_of_pos_right (by norm_num : (0 : ℝ) < 10)).2 hfloor
    nlinarith
  calc
    ((k * T : ℕ) : ℝ) *
        Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32)
        = (k : ℝ) * (T : ℝ) *
          Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) := by simp [Nat.cast_mul]
    _ ≤ (k : ℝ) * Real.exp ((k : ℝ) / 1280) *
        Real.exp (-(k : ℝ) / 640 + 11 / 320) := by gcongr
    _ = (k : ℝ) * Real.exp (-(k : ℝ) / 1280 + 11 / 320) := by
      calc
        _ = (k : ℝ) * (Real.exp ((k : ℝ) / 1280) *
            Real.exp (-(k : ℝ) / 640 + 11 / 320)) := by rw [mul_assoc]
        _ = (k : ℝ) * Real.exp ((k : ℝ) / 1280 + (-(k : ℝ) / 640 + 11 / 320)) := by
          rw [← Real.exp_add]
        _ = _ := by congr 1; ring
    _ ≤ 1 / (8 * k) := by
      apply (le_div_iff₀ (by exact_mod_cast (Nat.mul_pos (by norm_num : 0 < 8) hkpos))).2
      nlinarith [hrow]

/-- The word-row and anchored short-run contributions together satisfy the
pinned incident budget, uniformly over every source scale and word count
admissible under its exact arrangement bound. -/
theorem eventually_oneNinthOuter_budget :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k, ∀ T : ℕ,
      (T : ℝ) ≤ oneNinthSourceWordBoundReal s →
      ((k * T : ℕ) : ℝ) *
          Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) +
        (∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
          (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) *
            Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500 := by
  filter_upwards [eventually_oneNinthOuter_row_budget,
    eventually_oneNinthOuter_local_budget, Filter.eventually_ge_atTop (125 : ℕ)]
    with k hrow hlocal hk
  intro s T hT
  have hr := hrow s T hT
  have hl := hlocal s
  have hkR : (125 : ℝ) ≤ k := by exact_mod_cast hk
  have hsmall : (1 : ℝ) / (8 * (k : ℝ)) ≤ (1 : ℝ) / 1000 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * k)]
    norm_num
    nlinarith [hkR]
  calc
    _ ≤ (1 : ℝ) / (8 * k) + (1 : ℝ) / (8 * k) := add_le_add hr hl
    _ ≤ (1 : ℝ) / 1000 + (1 : ℝ) / 1000 := add_le_add hsmall hsmall
    _ ≤ (1 : ℝ) / 500 := by norm_num

/-- The pinned asymmetric outer-coloring LLL, instantiated with the actual
one-ninth labels, affine word cover, and short-run period interval. Its scalar
incident-budget and period-start margins are explicit hypotheses. -/
theorem exists_oneNinthOuterChoice_of_budget {k : ℕ}
    (s : OneNinthPrimeScale k)
    (hperiod : 200 ≤ shortRunCodeScale k)
    (hrow : (100 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / 10 - 1)
    (hbudget : ∀ T : ℕ,
      (T : ℝ) ≤ oneNinthSourceWordBoundReal s →
      ((k * T : ℕ) : ℝ) *
        Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) +
        (∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
          (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) *
            Real.exp (-(h : ℝ) / 64)) ≤ 1 / 500) :
    Nonempty (OneNinthOuterChoice s) := by
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hlam : 0 < oneNinthSourceDilation k := by
    exact dilation_pos (shortRunCodeScale k) k
  have hn : 0 < oneNinthSourceUniformCount s := by
    exact Nat.mul_pos (pow_pos hk 2) hlam
  have hD : 0 < s.D := by
    rw [s.hD]
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast hk : (0 : ℝ) < k) _))
  obtain ⟨words, hwords, hcard⟩ := exists_oneNinth_source_fullLabelWord_family s
  have hcardR : (words.card : ℝ) ≤ oneNinthSourceWordBoundReal s := by
    dsimp [oneNinthSourceWordBoundReal, oneNinthSourceUniformCount,
      oneNinthSourceDilation]
    exact_mod_cast hcard
  have hbudget' := hbudget words.card hcardR
  have hperiodLower : ∀ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k), 200 ≤ h := by
    intro h hh
    exact hperiod.trans (Finset.mem_Ioc.mp hh).1.le
  have hk3 : 3 ≤ k := s.k_lower
  have hMpos : 0 < k / 2 := Nat.div_pos (by omega : 2 ≤ k) (by decide : 0 < 2)
  have hMk : k / 2 ≤ k := Nat.div_le_self _ _
  obtain ⟨color, hbalanced⟩ := exists_outer_balanced_1000000000
    (oneNinthSourceUniformCount s) hn s.mesh (oneNinthSourceDilation k) (k / 2)
    hD hMpos hMk words
    (Finset.Ioc (shortRunCodeScale k) (2 * k)) hrow hperiodLower hbudget'
  refine ⟨⟨words, color, ?_, ?_, hbalanced⟩⟩
  · intro a d
    exact hwords a d
  · dsimp [oneNinthSourceWordBound, oneNinthSourceUniformCount,
      oneNinthSourceDilation]
    exact hcard

set_option maxHeartbeats 0 in
/-- Instantiate the joint word/pattern/short-event LLL on the actual
one-ninth source family. The row and anchored incidences are each `1/(8k)`;
the short-event incidence is bounded by the same amount from the strengthened
scalar margin. -/
theorem exists_oneNinthOuterChoice_and_short_of_margins {k : ℕ}
    (s : OneNinthPrimeScale k)
    (hperiod : 200 ≤ shortRunCodeScale k)
    (hrow : (100 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / 10 - 1)
    (hrowBudget : ∀ T : ℕ, (T : ℝ) ≤ oneNinthSourceWordBoundReal s →
      ((k * T : ℕ) : ℝ) *
        Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) ≤ 1 / (8 * k))
    (hlocalBudget : (∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
      (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) *
        Real.exp (-(h : ℝ) / 64)) ≤ 1 / (8 * k))
    (hthird : (((2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) : ℕ) : ℝ) ≤
        Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000))
    (hscalar : 1 + Real.log 2 ≤ (shortRunCodeScale k : ℝ) / 22517998136852480000 ∧
      8 * (k : ℝ) * Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000) ≤ 1)
    (hlarge : 250 ≤ k) :
    ∃ o : OneNinthOuterChoice s,
      ∀ w : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label,
        IsEligibleActualShortWord s.mesh
          (n := oneNinthSourceUniformCount s) (M := k / 2)
          (Ms := shortRunCodeScale k) (D := s.D) (k := k)
          (h₀ := 2 * k) (hn := by
            have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
            exact Nat.mul_pos (pow_pos hk 2) (dilation_pos (shortRunCodeScale k) k))
          (1 / 2 : ℝ) w →
        o.color ∉ shortBad w (shortRunCodeScale k) (1 / 3355443200 : ℝ) := by
  have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
  have hD : 0 < s.D := by
    rw [s.hD]
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast hk : (0 : ℝ) < k) _))
  have hlam : 0 < oneNinthSourceDilation k := dilation_pos _ _
  have hn : 0 < oneNinthSourceUniformCount s := Nat.mul_pos (pow_pos hk 2) hlam
  obtain ⟨words, hwords, hcard⟩ := exists_oneNinth_source_fullLabelWord_family s
  have hcardR : (words.card : ℝ) ≤ oneNinthSourceWordBoundReal s := by
    dsimp [oneNinthSourceWordBoundReal, oneNinthSourceUniformCount,
      oneNinthSourceDilation]
    exact_mod_cast hcard
  have hperiodLower : ∀ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k), 200 ≤ h := by
    intro h hh
    exact hperiod.trans (Finset.mem_Ioc.mp hh).1.le
  have hMpos : 0 < k / 2 := Nat.div_pos (by omega : 2 ≤ k) (by decide : 0 < 2)
  have hMk : k / 2 ≤ k := Nat.div_le_self _ _
  have hthrough : ∀ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
      ∀ beta : FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label,
        (AnchoredPatterns.through (h := h)
          (oneNinthSourceUniformCount s) hn s.mesh
          (1 / (1000000000 * (s.D : ℝ))) (oneNinthSourceDilation k) beta).card ≤
          (16000000005 * s.D * h) ^ (14 * s.D) := by
    intro h hh beta
    exact AnchoredPatterns.card_through_le_1000000000 _ hn s.mesh
      (oneNinthSourceDilation k) beta hD
      (lt_of_lt_of_le (by decide : 0 < 200) (hperiodLower h hh))
  let t : ℝ := 1 / (8 * (k : ℝ))
  let z : ℝ := Real.exp (-(shortRunCodeScale k : ℝ) / 45035996273704960000)
  let BG : ℝ := 2 * t
  let B : ℝ := 4 * t
  have hzle : z ≤ t := by
    dsimp [z, t]
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < 8 * k)).2
    nlinarith [hscalar.2]
  have houter : ((k * words.card : ℕ) : ℝ) *
      Real.exp (-(((k / 2 : ℕ) : ℝ) / 10 - 1) / 32) +
      (∑ h ∈ Finset.Ioc (shortRunCodeScale k) (2 * k),
        (((16000000005 * s.D * h) ^ (14 * s.D) : ℕ) : ℝ) *
          Real.exp (-(h : ℝ) / 64)) ≤ BG := by
    dsimp [BG]
    calc
      _ ≤ t + t := add_le_add (hrowBudget words.card hcardR) hlocalBudget
      _ = 2 * t := by ring
  have hbudget : BG + z ≤ B := by
    dsimp [BG, B]
    have ht0 : 0 ≤ t := by dsimp [t]; positivity
    nlinarith [hzle, ht0]
  have hBR : 0 ≤ B := by dsimp [B, t]; positivity
  have hB : B ≤ 1 / 500 := by
    have hkR : (250 : ℝ) ≤ k := by exact_mod_cast hlarge
    have hkpos : (0 : ℝ) < k := by positivity
    change 4 * (1 / (8 * (k : ℝ))) ≤ (1 : ℝ) / 500
    rw [show 4 * (1 / (8 * (k : ℝ))) = 1 / (2 * (k : ℝ)) by
      field_simp [ne_of_gt hkpos]
      ring]
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * k)).2
    norm_num
    nlinarith [hkR]
  have hA : 1 + Real.log 2 ≤
      (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k := by
    calc
      _ ≤ (shortRunCodeScale k : ℝ) / 22517998136852480000 := hscalar.1
      _ = (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k := by norm_num; ring
  have hMsReal : (0 : ℝ) < shortRunCodeScale k := by
    have hpositive : (0 : ℝ) < 1 + Real.log 2 := by positivity
    have hcoef : (0 : ℝ) < (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) := by positivity
    exact (mul_pos_iff_of_pos_left hcoef).mp (lt_of_lt_of_le hpositive hA)
  have hMs : 0 < shortRunCodeScale k := by exact_mod_cast hMsReal
  have h2kB : 2 * (k : ℝ) * B = 1 := by
    dsimp [B, t]
    have hkpos : (0 : ℝ) < k := by positivity
    field_simp [ne_of_gt hkpos]
    ring_nf
  have hgap : Real.log 2 ≤
      (1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k - 2 * k * B := by
    rw [h2kB]
    nlinarith [hA]
  have hmargin : 2 ≤ Real.exp
      ((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k - 2 * k * B) := by
    calc
      2 = Real.exp (Real.log 2) := (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hgap
  have hcoord : ShortPeriodIncidence.coordinateBudget s.mesh (2 * (k / 2)) k ≤
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k := by
    unfold ShortPeriodIncidence.coordinateBudget
    gcongr
  have hincNat : (2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * (k / 2)) k ^ (2 * s.D) ≤
      (2 * k + 1) * (2 * k) ^ s.D * k *
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) := by
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcoord _)
  have hincNatR : (((2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * (k / 2)) k ^ (2 * s.D) : ℕ) : ℝ) ≤
      (((2 * k + 1) * (2 * k) ^ s.D * k *
        ShortPeriodIncidence.coordinateBudget s.mesh (2 * k) k ^ (2 * s.D) : ℕ) : ℝ) := by
    exact_mod_cast hincNat
  have hincBase : (((2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * (k / 2)) k ^ (2 * s.D) : ℕ) : ℝ) ≤
      Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000) := hincNatR.trans hthird
  have hinc : (((2 * k + 1) * (2 * k) ^ s.D * k *
      ShortPeriodIncidence.coordinateBudget s.mesh (2 * (k / 2)) k ^ (2 * s.D) : ℕ) : ℝ) *
      Real.exp (-((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k)) ≤ z := by
    dsimp [z]
    calc
      _ ≤ Real.exp ((shortRunCodeScale k : ℝ) / 45035996273704960000) *
          Real.exp (-((1 / 3355443200 : ℝ) ^ 2 * (1 / 2 : ℝ) * shortRunCodeScale k)) :=
        mul_le_mul_of_nonneg_right hincBase (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; norm_num; ring
  obtain ⟨color, hbalanced, havoid⟩ :=
    exists_outer_coloring_of_eligible_counts_and_short
      (n := oneNinthSourceUniformCount s) hn s.mesh
      (1 / (1000000000 * (s.D : ℝ))) (oneNinthSourceDilation k)
      (k / 2) hMpos hMk words (Finset.Ioc (shortRunCodeScale k) (2 * k))
      (fun h => (16000000005 * s.D * h) ^ (14 * s.D)) hrow hperiodLower hthrough
      houter hbudget hBR hB (shortRunCodeScale k) (2 * k) (k / 2)
      (1 / 3355443200) (1 / 2) (by norm_num) hMs (by positivity) hinc hmargin
  refine ⟨⟨words, color, ?_, ?_, hbalanced⟩, ?_⟩
  · intro a d
    exact hwords a d
  · dsimp [oneNinthSourceWordBound, oneNinthSourceUniformCount,
      oneNinthSourceDilation]
    exact hcard
  · exact havoid

set_option maxHeartbeats 0 in
/-- Eventually the actual one-ninth family admits one balanced coloring
which also avoids all eligible actual short-period words. -/
theorem eventually_exists_oneNinthOuterChoice_and_short :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      ∃ o : OneNinthOuterChoice s,
        ∀ w : Fin k → FullLabel s.D (Fin (oneNinthSourceUniformCount s)) s.mesh.Label,
          IsEligibleActualShortWord s.mesh
            (n := oneNinthSourceUniformCount s) (M := k / 2)
            (Ms := shortRunCodeScale k) (D := s.D) (k := k)
            (h₀ := 2 * k) (hn := by
              have hk : 0 < k := lt_of_lt_of_le (by decide : 0 < 3) s.k_lower
              exact Nat.mul_pos (pow_pos hk 2) (dilation_pos (shortRunCodeScale k) k))
            (1 / 2 : ℝ) w →
          o.color ∉ shortBad w (shortRunCodeScale k) (1 / 3355443200 : ℝ) := by
  have hrow : ∀ᶠ k : ℕ in Filter.atTop,
      (100 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / 10 - 1 := by
    filter_upwards [eventually_ge_atTop (2020 : ℕ)] with k hk
    have hkR : (2020 : ℝ) ≤ k := by exact_mod_cast hk
    have hhalfNat : 1010 ≤ k / 2 := by omega
    have hhalf : (1010 : ℝ) ≤ (k / 2 : ℕ) := by exact_mod_cast hhalfNat
    nlinarith
  filter_upwards [eventually_oneNinthOuterPeriodLower, hrow,
      eventually_oneNinthOuter_row_budget, eventually_oneNinthOuter_local_budget,
      eventually_oneNinth_mesh_third_family_incidence,
      eventually_oneNinth_third_family_scalar_margins,
      eventually_ge_atTop (250 : ℕ)] with k hperiod hrow hrowBudget hlocal hthird hscalar hlarge
  intro s
  exact exists_oneNinthOuterChoice_and_short_of_margins s hperiod hrow
    (hrowBudget s) (hlocal s) (hthird s) hscalar hlarge

/-- The concrete short-period LLL choice exists eventually, with every
parameter bound discharged for the source arrangement family. -/
theorem eventually_exists_oneNinthOuterChoice :
    ∀ᶠ k : ℕ in Filter.atTop, ∀ s : OneNinthPrimeScale k,
      Nonempty (OneNinthOuterChoice s) := by
  have hrow : ∀ᶠ k : ℕ in Filter.atTop,
      (100 : ℝ) ≤ ((k / 2 : ℕ) : ℝ) / 10 - 1 := by
    filter_upwards [eventually_ge_atTop (2020 : ℕ)] with k hk
    have hkR : (2020 : ℝ) ≤ k := by exact_mod_cast hk
    have hhalfNat : 1010 ≤ k / 2 := by omega
    have hhalf : (1010 : ℝ) ≤ (k / 2 : ℕ) := by exact_mod_cast hhalfNat
    nlinarith
  filter_upwards [eventually_oneNinthOuterPeriodLower, hrow,
      eventually_oneNinthOuter_budget] with k hperiod hrow hbudget
  intro s
  exact exists_oneNinthOuterChoice_of_budget s hperiod hrow (hbudget s)

end

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
