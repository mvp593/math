/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The rational parameters of Chen §1 and the tight-corner record (352d7251).
The incumbent decay rate 253/250 is *not* the rate used for the record. -/

namespace TightCorner

def kappa : ℕ := 164
def phases : ℕ := 16777216
def rho : ℚ := 93 / 256
def h : ℚ := 3 / 4
def t : ℚ := 23 / 2 ^ 18
def theta : ℚ := 16777221 / 16777216
def mu : ℚ := 105 / 8
def nu : ℚ := 113 / 8
def u : ℚ := 1 / 867
def w : ℚ := 1 / 4088
def v : ℚ := 1 / 624
def d : ℚ := 2024848371 / 2000000000

def K : ℚ := kappa + nu
def B : ℚ := theta ^ phases
def p : ℚ := rho + (1 - rho) * t
def A : ℚ := rho * (3 + 4 * v / 3)
def bY : ℚ := ((2 / 3) * u * (1 / rho - 1) + w) / (1 + u) + 2 * v
def gamma : ℚ := rho / 4 - bY / d
def a0 : ℚ := 1 / d
def epsilon : ℚ := mu * rho / kappa + u / d
def loss (x : ℚ) : ℚ := epsilon + K * t + (K * t + K * rho / kappa) / (x - 1)
def slack (x : ℚ) : ℚ := (1 - h) * (gamma - loss x / h)
def coeff (x : ℚ) : ℚ := (1 - t) * ((x - 1) / x) ^ 2 * t * slack x / (phases * (theta - 1) * K)

def incumbent : ℚ := 165971304277649481670619 / 324956758716416046811841770291200
def shea : ℚ := 4084754449786906742230661 / 8009094702029267287249256448000000

theorem p_eq : p = 24383141 / 67108864 := by decide +kernel

/-- The exact local D/C avoidance probability is the complement of the scalar residual-cover
probability `p`; this identifies the seed-law rates with the analytic tilt parameters. -/
theorem record_avoid_rate_eq_one_sub_p :
    (163 : ℚ) / 256 * (262121 / 262144) = 1 - p := by
  rw [p_eq]
  norm_num

theorem record_cover_rate_eq_p :
    1 - (163 : ℚ) / 256 * (262121 / 262144) = p := by
  rw [record_avoid_rate_eq_one_sub_p]
  ring

theorem p_gt : (3 / 4 : ℚ) ^ 4 < p := by decide +kernel
theorem base_gt : 141 < B := by decide +kernel
theorem phase_denominator : phases * (theta - 1) = 5 := by decide +kernel
theorem generator_power : A ^ 8 * p ^ 105 < (u * v) ^ 8 := by decide +kernel
theorem witness_power : (1 - p) ^ 8 * p ^ 113 < (w * v) ^ 8 := by decide +kernel
theorem decay_pos : 0 < d := by decide +kernel
theorem decay_gt : 4 * bY / rho < d := by decide +kernel
theorem gamma_pos : 0 < gamma := by decide +kernel
theorem gamma_le : gamma ≤ rho / 4 := by decide +kernel
theorem slack_141_pos : 0 < slack 141 := by decide +kernel
theorem cancel_max_branch : (1 - t) * (gamma * kappa + a0) / K ≤ 1 / 4 := by decide +kernel

theorem parameter_domains :
    4 ≤ kappa ∧ 1 < theta ∧ 0 < phases ∧
    rho ∈ Set.Ioo 0 1 ∧ h ∈ Set.Ioo 0 1 ∧ t ∈ Set.Ioo 0 1 ∧
    u ∈ Set.Ioo 0 1 ∧ w ∈ Set.Ioo 0 1 ∧ v ∈ Set.Ioo 0 1 ∧
    1 / 4 < mu ∧ 0 < nu ∧ 8 * mu = 105 ∧ 8 * nu = 113 := by
  change 4 ≤ kappa ∧ 1 < theta ∧ 0 < phases ∧
    (0 < rho ∧ rho < 1) ∧ (0 < h ∧ h < 1) ∧ (0 < t ∧ t < 1) ∧
    (0 < u ∧ u < 1) ∧ (0 < w ∧ w < 1) ∧ (0 < v ∧ v < 1) ∧
    1 / 4 < mu ∧ 0 < nu ∧ 8 * mu = 105 ∧ 8 * nu = 113
  decide +kernel

/-- Bit lengths for exact dyadic thresholds; this does not assert the seed-law implementation. -/
theorem seed_lengths (n : ℕ) :
    rho = 93 / 2 ^ 8 ∧ h = 3 / 2 ^ 2 ∧ t = 23 / 2 ^ 18 ∧ 1 - t = 262121 / 2 ^ 18 ∧
    (8 + 2 + 2 * 18 + 1) * n + (24 + 2 + 1) = 47 * n + 27 := by
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, ?_⟩
  rfl

private theorem mass_pos : 0 < K * t + K * rho / kappa := by decide +kernel
private theorem one_sub_h_pos : 0 < 1 - h := by decide +kernel
private theorem h_pos : 0 < h := by decide +kernel

theorem slack_strictMono : StrictMonoOn slack (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx' : 0 < x - 1 := sub_pos.mpr hx
  have hdiv : (K * t + K * rho / kappa) / (y - 1) < (K * t + K * rho / kappa) / (x - 1) :=
    div_lt_div_of_pos_left mass_pos hx' (sub_lt_sub_right hxy 1)
  have hl : loss y < loss x := by
    unfold loss
    exact add_lt_add_right hdiv (epsilon + K * t) |>.trans_le (by rw [add_comm])
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left
    (div_lt_div_of_pos_right hl h_pos) gamma) one_sub_h_pos

theorem beta_sq_strictMono : StrictMonoOn (fun x : ℚ => ((x - 1) / x) ^ 2) (Set.Ioi 1) := by
  intro x hx y hy hxy
  have hx1 : 1 < x := hx
  have hy1 : 1 < y := hy
  have hx0 : 0 < x := lt_trans zero_lt_one hx1
  have hy0 : 0 < y := lt_trans zero_lt_one hy1
  have hd : (x - 1) / x < (y - 1) / y := by
    rw [div_lt_div_iff₀ hx0 hy0]
    nlinarith
  exact pow_lt_pow_left₀ hd (div_nonneg (sub_nonneg.mpr hx1.le) hx0.le) (by decide +kernel)

theorem coeff_strictMono : StrictMonoOn coeff (Set.Ici 141) := by
  intro x hx y hy hxy
  have hx1 : x ∈ Set.Ioi (1 : ℚ) := lt_of_lt_of_le (by decide +kernel : (1 : ℚ) < 141) hx
  have hy1 : y ∈ Set.Ioi (1 : ℚ) := lt_trans hx1 hxy
  have hsx : 0 < slack x := slack_141_pos.trans_le
    (slack_strictMono.monotoneOn (by decide +kernel : (141 : ℚ) ∈ Set.Ioi 1) hx1 hx)
  have hc : 0 < (1 - t) * t / (phases * (theta - 1) * K) := by decide +kernel
  have he (z : ℚ) : coeff z = ((1 - t) * t / (phases * (theta - 1) * K)) *
      (((z - 1) / z) ^ 2 * slack z) := by unfold coeff; ring
  rw [he, he]
  exact mul_lt_mul_of_pos_left
    (mul_lt_mul'' (beta_sq_strictMono hx1 hy1 hxy) (slack_strictMono hx1 hy1 hxy)
      (sq_nonneg _) hsx.le) hc

theorem slack_B_pos : 0 < slack B := slack_141_pos.trans
  (slack_strictMono (by decide +kernel : (141 : ℚ) ∈ Set.Ioi 1) (lt_trans (by decide +kernel) base_gt) base_gt)

theorem coeff_gt_141 : coeff 141 < coeff B :=
  coeff_strictMono (show (141 : ℚ) ≤ 141 from le_rfl) base_gt.le base_gt

theorem coeff_gt_incumbent : incumbent < coeff B := lt_trans (by decide +kernel : incumbent < coeff 141) coeff_gt_141
theorem coeff_gt_shea : shea < coeff B := lt_trans (by decide +kernel : shea < incumbent) coeff_gt_incumbent
theorem incumbent_gt_baseline : (2 : ℚ)⁻¹ ^ 293 < incumbent := by decide +kernel
theorem coeff_gt_baseline : (2 : ℚ)⁻¹ ^ 293 < coeff B := incumbent_gt_baseline.trans coeff_gt_incumbent

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
