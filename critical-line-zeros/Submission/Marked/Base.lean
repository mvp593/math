/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Bounds
import Submission.Marked.Cert
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_Base16Data
namespace Distinct67.MarkedPF.B16
def Rd : List (List (ℤ × ℕ)) :=
  [[(1, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6808802639214567, 54), (6808802639214567, 51), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(2408174800746719, 103), ((-4503599627370487 : ℤ), 49), (1688849860263933, 46), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(73016795427889, 95), ((-1422032015874303 : ℤ), 43), (689470068302651, 45), (2585512756135103, 44), (0, 0), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(1181757634540381, 97), ((-4577755889589299 : ℤ), 42), ((-2985492971473265 : ℤ), 43), (8956478914414163, 43), (3483075133384799, 41), (0, 0), (0, 0), (0, 0), (0, 0)],
    [(6285513512084249, 56), (4149421029366447, 48), ((-8249736484730233 : ℤ), 50), ((-3093651181635811 : ℤ), 48), (4852124047610373, 83), (2062434121152649, 46), (0, 0), (0, 0), (0, 0)],
    [(8528624009257551, 59), (5630224443481957, 51), ((-5596909506156447 : ℤ), 52), ((-4197682129430051 : ℤ), 51), (411481313030219, 82), (5596909506075281, 50), (4691159641810893, 43), (0, 0), (0, 0)],
    [((-6613643932884315 : ℤ), 60), ((-996850200925297 : ℤ), 44), ((-2339641127532295 : ℤ), 48), (7527541019171133, 47), (515681770265999, 43), ((-5018360679544143 : ℤ), 45), ((-8893542671470033 : ℤ), 46), (6188181243356823, 43), (0, 0)],
    [((-4394073438141355 : ℤ), 63), ((-2649210047678791 : ℤ), 49), ((-777223194777387 : ℤ), 50), (5001262296930825, 50), (5481864079178129, 50), ((-1667087432342405 : ℤ), 47), ((-1007697328323177 : ℤ), 38), (4111398059493113, 46), (7033685111304757, 38)]]
def sd : List (ℤ × ℕ) :=
  [(2437644803610613, 45), (3447350341514429, 47), (2437644803610613, 47), (124395540479019, 43), (3447350341514429, 48), (6166807764706703, 49), (10, 0), (5211903820434723, 49), (2437644803610613, 48), (8721183177395931, 50), (259853809175157, 45), (124395540479019, 44), (7648983643580657, 50), (7370745068642933, 50), (3560408122994089, 49), (3447350341514429, 49), (418052634899209, 46), (6500386142961635, 50), (1581752817014929, 48)]
end Distinct67.MarkedPF.B16
end Src_Distinct67_MarkedPF_Base16Data
section Src_Distinct67_MarkedPF_Base16Window
open MeasureTheory Filter Complex Set
open scoped BigOperators Real
noncomputable section
namespace Distinct67.MarkedPF.B16
def legendre (n : ℕ) (x : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n / 2 + 1), (-1) ^ k * ((Nat.factorial (2 * n - 2 * k) : ℝ) /
    (2 ^ n * Nat.factorial k * Nat.factorial (n - k) * Nat.factorial (n - 2 * k))) * x ^ (n - 2 * k)
def xuLeg (z : ℝ) : ℝ := 1 - 4639 / 25000 * legendre 2 (2 * z) + 6847 / 100000 * legendre 4 (2 * z)
  - 2811 / 100000 * legendre 6 (2 * z) + 1861 / 100000 * legendre 8 (2 * z) - 67 / 5000 * legendre 10 (2 * z)
  + 13 / 1250 * legendre 12 (2 * z)
def xuPoly (z : ℝ) : ℝ := 2913211 / 2560000 - 8109651 / 1600000 * z ^ 2 + 1830353 / 20000 * z ^ 4
  - 5516049 / 5000 * z ^ 6 + 71095167 / 10000 * z ^ 8 - 28313857 / 1250 * z ^ 10 + 17577014 / 625 * z ^ 12
theorem xuLeg_eq (z : ℝ) : xuLeg z = xuPoly z := by
  simp only [xuLeg, xuPoly, legendre, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring
theorem xuLeg_eq' : xuLeg = xuPoly := funext xuLeg_eq
def g0R : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 2) (1 / 2)) xuLeg
def g0 (z : ℝ) : ℂ := (g0R z : ℂ)
theorem g0_supp (z : ℝ) (hz : g0 z ≠ 0) : |z| ≤ 1 / 2 := by
  unfold g0 g0R at hz
  by_cases h : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · exact abs_le.mpr ⟨by linarith [h.1], h.2⟩
  · rw [Set.indicator_of_notMem h] at hz; simp at hz
theorem xuPoly_continuous : Continuous xuPoly := by unfold xuPoly; fun_prop
theorem g0R_meas : Measurable g0R := by
  unfold g0R; rw [xuLeg_eq']; exact xuPoly_continuous.measurable.indicator measurableSet_Icc
theorem g0_meas : Measurable g0 := Complex.measurable_ofReal.comp g0R_meas
def clampH (z : ℝ) : ℝ := max (-1 / 2) (min z (1 / 2))
theorem clampH_bv : BoundedVariationOn clampH Set.univ := by
  refine MonotoneOn.boundedVariationOn (C := (1 / 2 : ℝ)) (fun a _ b _ hab => ?_) fun x _ => ?_
  · exact max_le_max le_rfl (min_le_min hab le_rfl)
  · unfold clampH
    rw [abs_le]; constructor
    · have := le_max_left (-1 / 2 : ℝ) (min x (1 / 2)); linarith
    · exact max_le (by norm_num) (min_le_right _ _)
theorem bv_const (c : ℝ) : BoundedVariationOn (fun _ : ℝ => c) Set.univ := by
  unfold BoundedVariationOn
  rw [eVariationOn.constant_on]
  · exact ENNReal.zero_ne_top
  · rintro _ ⟨x, -, rfl⟩ _ ⟨y, -, rfl⟩; rfl
theorem bv_add_const {f : ℝ → ℝ} (hf : BoundedVariationOn f Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x => c + f x) Set.univ :=
  (IsometryEquiv.addLeft c).isometry.lipschitz.comp_boundedVariationOn hf
theorem bv_horner {h : ℝ → ℝ} (hh : BoundedVariationOn h Set.univ) (c : ℝ) :
    BoundedVariationOn (fun x => c + clampH x * clampH x * h x) Set.univ := by
  have := (clampH_bv.mul clampH_bv).mul hh
  exact bv_add_const this c
theorem xuPoly_clamp_bv : BoundedVariationOn (fun x => xuPoly (clampH x)) Set.univ := by
  have h := bv_horner (bv_horner (bv_horner (bv_horner (bv_horner (bv_horner (bv_const (17577014 / 625))
    (-28313857 / 1250)) (71095167 / 10000)) (-5516049 / 5000)) (1830353 / 20000)) (-8109651 / 1600000))
    (2913211 / 2560000)
  convert h using 1
  funext x
  simp only [xuPoly]
  ring
theorem g0R_bv : BoundedVariationOn g0R Set.univ := by
  have h := ((WPA.bv_indicator_Ici (-1 / 2)).mul (WPA.bv_indicator_Iic (1 / 2))).mul xuPoly_clamp_bv
  convert h using 1
  funext x
  simp only [Pi.mul_apply, g0R, xuLeg_eq']
  by_cases h1 : -1 / 2 ≤ x <;> by_cases h2 : x ≤ 1 / 2
  · have hc : clampH x = x := by
      unfold clampH; rw [min_eq_left h2, max_eq_right h1]
    rw [Set.indicator_of_mem (show x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) from ⟨h1, h2⟩),
      Set.indicator_of_mem (Set.mem_Ici.mpr h1), Set.indicator_of_mem (Set.mem_Ici.mpr (by linarith)), hc]
    simp
  · rw [Set.indicator_of_notMem (fun h => h2 h.2),
      Set.indicator_of_notMem (show -x ∉ Set.Ici (-(1 / 2) : ℝ) from fun h => h2 (by
        have := Set.mem_Ici.mp h; linarith))]
    simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem (show x ∉ Set.Ici (-1 / 2 : ℝ) from h1)]
    simp
  · rw [Set.indicator_of_notMem (fun h => h1 h.1), Set.indicator_of_notMem (show x ∉ Set.Ici (-1 / 2 : ℝ) from h1)]
    simp
theorem g0_bv : BoundedVariationOn g0 Set.univ :=
  Complex.isometry_ofReal.lipschitz.comp_boundedVariationOn g0R_bv
def g0Window : Window := ⟨g0, g0_supp, g0_bv, g0_meas⟩
theorem integral_poly (c : ℕ → ℝ) (n : ℕ) (a b : ℝ) :
    ∫ z in a..b, ∑ k ∈ Finset.range n, c k * z ^ k =
      ∑ k ∈ Finset.range n, c k * ((b ^ (k + 1) - a ^ (k + 1)) / (k + 1)) := by
  rw [intervalIntegral.integral_finsetSum (f := fun k z => c k * z ^ k) fun k _ =>
    (continuous_const.mul (continuous_pow k)).intervalIntegrable _ _]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_pow]
def cX : ℕ → ℝ
  | 0 => 2913211 / 2560000 | 2 => -8109651 / 1600000 | 4 => 1830353 / 20000 | 6 => -5516049 / 5000
  | 8 => 71095167 / 10000 | 10 => -28313857 / 1250 | 12 => 17577014 / 625 | _ => 0
def cX2 : ℕ → ℝ
  | 0 => 8486798330521 / 6553600000000 | 2 => -23625124499361 / 2048000000000
  | 4 => 598986888690101 / 2560000000000 | 6 => -110034121190301 / 32000000000
  | 8 => 2287338566116009 / 64000000000 | 10 => -651097221032093 / 2000000000
  | 12 => 5623973643508799 / 2000000000 | 14 => -5029403034963307 / 250000000
  | 16 => 10567056938564737 / 100000000 | 18 => -2400801073819863 / 6250000
  | 20 => 713247435531059 / 781250 | 22 => -497673060882998 / 390625
  | 24 => 308951421156196 / 390625 | _ => 0
theorem xuPoly_eq_sum (z : ℝ) : xuPoly z = ∑ k ∈ Finset.range 13, cX k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX, xuPoly]
  ring
theorem xuPoly_sq_eq_sum (z : ℝ) : xuPoly z * xuPoly z = ∑ k ∈ Finset.range 25, cX2 k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX2, xuPoly]
  ring
theorem integral_xuPoly : ∫ z in (-1 / 2 : ℝ)..(1 / 2), xuPoly z = 1 := by
  simp_rw [xuPoly_eq_sum]
  rw [integral_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX]
  norm_num
theorem integral_xuPoly_sq : ∫ z in (-1 / 2 : ℝ)..(1 / 2), xuPoly z * xuPoly z =
    701372126819953 / 696150000000000 := by
  simp_rw [xuPoly_sq_eq_sum]
  rw [integral_poly]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, cX2]
  norm_num
theorem integral_indicator_half (f : ℝ → ℝ) :
    ∫ z, Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) f z = ∫ z in (-1 / 2 : ℝ)..(1 / 2), f z := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le (by norm_num)]
theorem integral_g0 : ∫ z, g0 z = 1 := by
  unfold g0
  rw [integral_complex_ofReal]
  unfold g0R
  rw [integral_indicator_half, xuLeg_eq', integral_xuPoly]
  simp
theorem integral_g0_sq : ∫ z, g0 z * star (g0 z) = ((701372126819953 / 696150000000000 : ℝ) : ℂ) := by
  have e : (fun z => g0 z * star (g0 z)) =
      fun z => ((Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun z => xuPoly z * xuPoly z) z : ℝ) : ℂ) := by
    funext z
    unfold g0 g0R
    rw [xuLeg_eq']
    by_cases h : z ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem h]
      simp
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h]
      simp
  rw [e, integral_complex_ofReal, integral_indicator_half, integral_xuPoly_sq]
def wd (a : Fin 20) : ℝ := if (a : ℕ) = 0 then 1 else (a : ℝ) / 20
theorem wd_le (a : Fin 20) : wd a ≤ 1 := by
  unfold wd
  split_ifs
  · exact le_rfl
  · have : (a : ℝ) ≤ 19 := by exact_mod_cast Nat.lt_succ_iff.mp a.2
    linarith
theorem wd_nonneg (a : Fin 20) : 0 ≤ wd a := by
  unfold wd; split_ifs <;> positivity
def W16 : Fin 21 → Window := Fin.cases g0Window fun a => stepWindow (wd a) (wd_le a)
@[simp] theorem W16_zero : W16 0 = g0Window := rfl
@[simp] theorem W16_succ (a : Fin 20) : W16 a.succ = stepWindow (wd a) (wd_le a) := rfl
theorem integral_stepG {w : ℝ} (hw : 0 ≤ w) : ∫ z, stepG w z = (w : ℂ) := by
  unfold stepG
  rw [show (1 : ℝ → ℂ) = fun _ => (1 : ℂ) from rfl, MeasureTheory.integral_indicator_const _ measurableSet_Icc,
    Real.volume_real_Icc, Complex.real_smul, mul_one]
  congr 1
  rw [max_eq_left (by linarith)]
  ring
theorem phiW16_real (u : ℝ) : (phiW W16 1 0 0 u).im = 0 := by
  unfold phiW
  have e : (fun z => (W16 0).g z * star ((W16 0).g (z - u / 1))) =
      fun z => ((g0R z * g0R (z - u / 1) : ℝ) : ℂ) := by
    funext z
    simp [g0Window, g0]
  rw [e, integral_complex_ofReal]
  simp
def qLetter : Letter := Letter.J (fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0) 1
theorem qLetter_regular : qLetter.Regular := by
  have e : (fun u : ℝ => if 0 < u then (phiW W16 1 0 0 u).re else 0) =
      fun u => if 0 < u ∧ u ≤ 1 then (phiW W16 1 0 0 u).re else 0 := by
    funext u
    by_cases h0 : 0 < u
    · by_cases h1 : u ≤ 1
      · rw [if_pos h0, if_pos ⟨h0, h1⟩]
      · rw [if_pos h0, if_neg (fun h => h1 h.2),
          phiW_eq_zero W16 one_pos 0 0 (by rw [abs_of_pos h0]; exact not_le.mp h1)]
        simp
    · rw [if_neg h0, if_neg (fun h => h0 h.1)]
  refine ⟨one_pos, le_rfl, ?_, fun x hx => ?_⟩
  · rw [e]
    exact WPA.fnRegular_interval le_rfl (Complex.continuous_re.comp (phiW_continuous W16 one_pos 0 0))
  · rw [e] at hx
    simp only at hx
    split_ifs at hx with h
    · exact ⟨h.1.le, h.2⟩
    · exact absurd rfl hx
end Distinct67.MarkedPF.B16
end
end Src_Distinct67_MarkedPF_Base16Window
section Src_Distinct67_MarkedPF_Base16Defs
open MvPolynomial
noncomputable section
namespace Distinct67.MarkedPF.B16
def xuLetters : List Letter := [letterY, letterX, letterP, letterK, letterS, letterT, letterV, letterA]
def hm (k : ℕ) : ℕ := if k < 9 then k else k + 1
def L16 (i : Fin 28) : Letter :=
  if (i : ℕ) < 8 then xuLetters.getD i letterY else if (i : ℕ) < 27 then hatLetter 20 (hm (i - 8)) else qLetter
def lenQ (i : ℕ) : ℚ := if i < 8 then 1 / 2 else if i < 27 then ((hm (i - 8) : ℚ) + 1) / 20 else 1
theorem L16_len (i : Fin 28) : (L16 i).len = (lenQ i : ℝ) := by
  fin_cases i <;>
    simp [L16, lenQ, xuLetters, hm, Letter.len, letterY, letterX, letterP, letterK, letterS, letterT, letterV,
      letterA, hatLetter, qLetter]
theorem L16_regular (i : Fin 28) : (L16 i).Regular := by
  obtain ⟨hY, hX, hP, hK, hS, hV, hT, hA, hh⟩ := config_letters_regular 20 (by norm_num)
  have hh' : ∀ k : ℕ, k < 19 → (hatLetter 20 (hm k)).Regular := fun k hk => hh _ (by unfold hm; split_ifs <;> omega)
  fin_cases i <;> simp only [L16, xuLetters] <;> norm_num
  all_goals first
    | assumption
    | exact qLetter_regular
    | exact hh' _ (by norm_num)
def dyN (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / ((2 ^ x.2 : ℕ) : ℚ)
def fcl (g k : ℕ) : ℚ :=
  if g < 8 then (if k ≤ 8 then dyN (lget (0, 0) (lget [] Rd (g + 1)) k) else 0)
  else if g < 27 then (if k = g + 1 then dyN (lget (0, 0) sd (g - 8)) else 0) else 0
def linPoly (f : ℕ → ℚ) : MvPolynomial (Fin 28) ℚ := C (f 0) + ∑ i : Fin 28, C (f (i + 1)) * X i
def fac0 (i : Fin 28) : MvPolynomial (Fin 28) ℚ := if (i : ℕ) = 27 then X i else linPoly (fcl i)
def keyPolyQ (K : K24) : MvPolynomial (Fin 28) ℚ := K.prod fun i k => fac0 i ^ k
def aQ : ℚ := 690927873180047 / 1392300000000000
def qtil (ce : Cert) : MvPolynomial (Fin 28) ℚ :=
  C (1 / dy ce.sig) * (X 27 + C aQ - ((ce.coords.zip ce.cq).map fun x => C (dy x.2) * keyPolyQ (kd x.1.code)).sum)
def factor16 (ce : Cert) (i : Fin 28) : MvPolynomial (Fin 28) ℚ := if (i : ℕ) = 27 then qtil ce else fac0 i
def baseOf (ce : Cert) : Base := ⟨28, L16, factor16 ce, W16⟩
def base16 : Base := baseOf D.cert
def evalLin (f : ℕ → ℚ) (e : Fin 28 → ℂ) : ℂ := (f 0 : ℂ) + ∑ i : Fin 28, (f (i + 1) : ℂ) * e i
theorem evalLin_congr {f g : ℕ → ℚ} (h : ∀ i < 29, f i = g i) (e : Fin 28 → ℂ) : evalLin f e = evalLin g e := by
  unfold evalLin
  rw [h 0 (by norm_num)]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h (i + 1) (by omega)]
theorem evalLin_add (f g : ℕ → ℚ) (e : Fin 28 → ℂ) :
    evalLin (fun i => f i + g i) e = evalLin f e + evalLin g e := by
  unfold evalLin
  push_cast
  simp only [add_mul, Finset.sum_add_distrib]
  ring
theorem evalLin_mul (c : ℚ) (f : ℕ → ℚ) (e : Fin 28 → ℂ) :
    evalLin (fun i => c * f i) e = c * evalLin f e := by
  unfold evalLin
  push_cast
  rw [mul_add, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
theorem evalLin_const (c : ℚ) (e : Fin 28 → ℂ) : evalLin (fun i => if i = 0 then c else 0) e = c := by
  unfold evalLin
  simp
theorem evalLin_list {α : Type*} (l : List α) (F : α → ℕ → ℚ) (e : Fin 28 → ℂ) :
    evalLin (fun i => (l.map fun y => F y i).sum) e = (l.map fun y => evalLin (F y) e).sum := by
  induction l with
  | nil => simp [evalLin]
  | cons y l ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [evalLin_add, ih]
theorem lpEval_linPoly (L : Fin 28 → Letter) (ψ T : ℝ) (s : ℂ) (f : ℕ → ℚ) :
    lpEval L ψ T s ((linPoly f).map (algebraMap ℚ ℝ)) = evalLin f fun i => (L i).eval ψ T s := by
  unfold linPoly evalLin lpEval
  simp only [map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X, MvPolynomial.aeval_C,
    MvPolynomial.aeval_X]
  simp
def phq (A B m : ℕ) : ℚ := max 0 (min (((A : ℚ) - m) / 20) ((B : ℚ) / 20))
def lhsC (A B : ℕ) (i : ℕ) : ℚ :=
  if i = 0 then -(min (A : ℚ) (B : ℚ)) / 40
  else if i = 1 then 10 * phq A B 9
  else if i = 2 then -20 * phq A B 9
  else if 9 ≤ i ∧ i ≤ 17 then phq A B (i - 9) - 10 * phq A B 9 * (1 - 2 * ((i - 9 : ℕ) : ℚ) / 20)
  else if 18 ≤ i ∧ i ≤ 27 then phq A B (i - 8)
  else 0
theorem phq_cast (A B m : ℕ) :
    (((max 0 (min (((A : ℝ) - (m : ℕ)) / (20 : ℕ)) ((B : ℝ) / (20 : ℕ)))) : ℝ) : ℂ) = ((phq A B m : ℚ) : ℂ) := by
  rw [← Complex.ofReal_ratCast]
  congr 1
  unfold phq
  push_cast
  rfl
theorem witness_lin (W : Fin 21 → Window) (j k : Fin 21) {A B : ℕ} (hA : 1 ≤ A) (hA' : A ≤ 20) (hB : 1 ≤ B)
    (hB' : B ≤ 20) (hj : (W j).g = stepG ((A : ℝ) / 20)) (hk : (W k).g = stepG ((B : ℝ) / 20))
    {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W ψ T j k s = evalLin (lhsC A B) fun i => (L16 i).eval ψ T s := by
  have hj' : (W j).g = stepG ((A : ℝ) / (20 : ℕ)) := by rw [hj]; norm_num
  have hk' : (W k).g = stepG ((B : ℝ) / (20 : ℕ)) := by rw [hk]; norm_num
  rw [witness_expand (n := 20) (by norm_num) W j k hA hA' hB hB' hj' hk' hψ hψ1 hT s]
  have H := half_relation (n := 20) (by norm_num) (by decide) hψ hψ1 hT s
  simp_rw [phq_cast]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, evalLin, Fin.sum_univ_succ, Fin.sum_univ_zero] at H ⊢
  simp [lhsC, L16, xuLetters, hm] at H ⊢
  have hmin : ((min (A : ℚ) (B : ℚ) : ℚ) : ℂ) = ((min (A : ℝ) (B : ℝ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_ratCast]; push_cast; rfl
  rw [hmin]
  linear_combination (-10 * (phq A B 9 : ℂ)) * H
def rhsC (ce : Cert) (a b : ℕ) (i : ℕ) : ℚ :=
  (if i = 0 then ((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 40 else 0) +
    ((ce.Gs.zipIdx).map fun gi =>
      ((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL * fcl (fac gi.1) i).sum
def phZ (A B m : ℕ) : ℤ :=
  let d : ℤ := (A : ℤ) - (m : ℤ)
  if d ≤ 0 then 0 else if d ≤ (B : ℤ) then d else (B : ℤ)
theorem phq_eq_phZ (A B m : ℕ) : phq A B m = (phZ A B m : ℚ) / 20 := by
  unfold phq phZ
  dsimp only
  split_ifs with h1 h2
  · have h1q : ((A : ℚ) - (m : ℚ)) / 20 ≤ 0 := by
      have : (A : ℚ) - (m : ℚ) ≤ 0 := by exact_mod_cast h1
      linarith
    have hmin : min (((A : ℚ) - (m : ℚ)) / 20) ((B : ℚ) / 20) ≤ 0 := le_trans (min_le_left _ _) h1q
    rw [max_eq_left hmin]; simp
  · have h1q : 0 < ((A : ℚ) - (m : ℚ)) / 20 := by
      have : (0 : ℚ) < (A : ℚ) - (m : ℚ) := by exact_mod_cast (not_le.mp h1)
      linarith
    have h2q : ((A : ℚ) - (m : ℚ)) / 20 ≤ (B : ℚ) / 20 := by
      have : (A : ℚ) - (m : ℚ) ≤ (B : ℚ) := by exact_mod_cast h2
      linarith
    rw [min_eq_left h2q, max_eq_right h1q.le]; push_cast; ring
  · have h1q : 0 < ((A : ℚ) - (m : ℚ)) / 20 := by
      have : (0 : ℚ) < (A : ℚ) - (m : ℚ) := by exact_mod_cast (not_le.mp h1)
      linarith
    have h2q : (B : ℚ) / 20 ≤ ((A : ℚ) - (m : ℚ)) / 20 := by
      have : (B : ℚ) < (A : ℚ) - (m : ℚ) := by exact_mod_cast (not_le.mp h2)
      linarith
    have hBq : (0 : ℚ) ≤ (B : ℚ) / 20 := by positivity
    rw [min_eq_right h2q, max_eq_right hBq]; push_cast; ring
def lhsZ (A B i : ℕ) : ℤ :=
  if i = 0 then -(min A B : ℤ)
  else if i = 1 then 20 * phZ A B 9
  else if i = 2 then -40 * phZ A B 9
  else if 9 ≤ i ∧ i ≤ 17 then 2 * phZ A B (i - 9) - 2 * phZ A B 9 * (10 - (i - 9 : ℕ))
  else if 18 ≤ i ∧ i ≤ 27 then 2 * phZ A B (i - 8)
  else 0
theorem lhsC_eq_lhsZ (A B i : ℕ) : lhsC A B i = (lhsZ A B i : ℚ) / 40 := by
  unfold lhsC lhsZ
  split_ifs with h0 h1 h2 h3 h4
  · have hm : min (A : ℚ) (B : ℚ) = ((min A B : ℕ) : ℚ) := by
      rcases le_total A B with h | h
      · rw [min_eq_left h, min_eq_left (by exact_mod_cast h : (A : ℚ) ≤ B)]
      · rw [min_eq_right h, min_eq_right (by exact_mod_cast h : (B : ℚ) ≤ A)]
    rw [hm]; push_cast; ring
  · rw [phq_eq_phZ]; push_cast; ring
  · rw [phq_eq_phZ]; push_cast; ring
  · rw [phq_eq_phZ, phq_eq_phZ]; push_cast; ring
  · rw [phq_eq_phZ]; push_cast; ring
  · simp
def dyZ (x : ℤ × ℕ) : ℤ := Int.mul x.1 (Int.ofNat (Nat.shiftLeft 1 (Nat.sub 104 x.2)))
theorem dyN_eq_dyZ {x : ℤ × ℕ} (hx : x.2 ≤ 104) : dyN x = (dyZ x : ℚ) / ((2 ^ 104 : ℕ) : ℚ) := by
  unfold dyN dyZ
  have hsh : Nat.shiftLeft 1 (Nat.sub 104 x.2) = 2 ^ (104 - x.2) := by
    change 1 <<< (104 - x.2) = 2 ^ (104 - x.2)
    rw [Nat.shiftLeft_eq, one_mul]
  rw [hsh]
  have hp : (2 : ℚ) ^ (104 - x.2) * (2 : ℚ) ^ x.2 = (2 : ℚ) ^ 104 := by
    rw [← pow_add, Nat.sub_add_cancel hx]
  have h2ne : ((2 ^ x.2 : ℕ) : ℚ) ≠ 0 := by positivity
  have h104ne : ((2 ^ 104 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [div_eq_div_iff h2ne h104ne]
  have hmul : (x.1.mul (Int.ofNat (2 ^ (104 - x.2))) : ℤ) = x.1 * ((2 ^ (104 - x.2) : ℕ) : ℤ) := rfl
  rw [hmul]
  push_cast
  linear_combination (x.1 : ℚ) * hp.symm
theorem Rd_exp_le : ∀ r ∈ Rd, ∀ x ∈ r, x.2 ≤ 104 := by decide
theorem sd_exp_le : ∀ x ∈ sd, x.2 ≤ 104 := by decide
theorem lget_mem_or_default {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k ∈ l ∨ lget d l k = d
  | [], _ => Or.inr rfl
  | _ :: _, 0 => Or.inl List.mem_cons_self
  | _ :: l, k + 1 =>
    (lget_mem_or_default d l k).elim (fun h => Or.inl (List.mem_cons_of_mem _ h)) Or.inr
def fclZ (g k : ℕ) : ℤ :=
  if g < 8 then (if k ≤ 8 then dyZ (lget (0, 0) (lget [] Rd (g + 1)) k) else 0)
  else if g < 27 then (if k = g + 1 then dyZ (lget (0, 0) sd (g - 8)) else 0) else 0
theorem fcl_eq_fclZ (g k : ℕ) : fcl g k = (fclZ g k : ℚ) / ((2 ^ 104 : ℕ) : ℚ) := by
  unfold fcl fclZ
  split_ifs with h1 h2 h3 h4
  · apply dyN_eq_dyZ
    rcases lget_mem_or_default [] Rd (g + 1) with hr | hr
    · rcases lget_mem_or_default (0, 0) (lget [] Rd (g + 1)) k with hx | hx
      · exact Rd_exp_le _ hr _ hx
      · rw [hx]; omega
    · rw [hr]; simp [lget]
  · simp
  · apply dyN_eq_dyZ
    rcases lget_mem_or_default (0, 0) sd (g - 8) with hx | hx
    · exact sd_exp_le _ hx
    · rw [hx]; omega
  · simp
  · simp
def sumGsZ (i : ℕ) : List ℕ → List ℤ → ℤ
  | [], _ => 0
  | g :: gs, vs =>
    let v := match vs with | [] => 0 | x :: _ => x
    let vs' := match vs with | [] => [] | _ :: t => t
    let c := fclZ (fac g) i
    if c == 0 then sumGsZ i gs vs'
    else Int.add (Int.mul v c) (sumGsZ i gs vs')
theorem lget_eq_drop_head (row : List ℤ) : ∀ (k : ℕ),
    lget 0 row k = match row.drop k with | [] => 0 | x :: _ => x
  | 0 => by cases row <;> rfl
  | k + 1 => by
    cases row with
    | nil => rfl
    | cons _ t =>
      simp only [lget, List.drop_succ_cons]
      exact lget_eq_drop_head t k
theorem drop_tail_eq (row : List ℤ) (k : ℕ) :
    (match row.drop k with | [] => [] | _ :: t => t) = row.drop (k + 1) := by
  induction row generalizing k with
  | nil => simp
  | cons x t ih =>
    cases k with
    | zero => simp
    | succ k => simp only [List.drop_succ_cons]; exact ih k
theorem sumGsZ_eq (i : ℕ) (row : List ℤ) : ∀ (gs : List ℕ) (k : ℕ),
    ((gs.zipIdx k).map fun gi => ((lget 0 row (gi.2 + 1) : ℤ) : ℚ) * fcl (fac gi.1) i).sum =
      (sumGsZ i gs (row.drop (k + 1)) : ℚ) / ((2 ^ 104 : ℕ) : ℚ)
  | [], _ => by simp [sumGsZ]
  | g :: gs, k => by
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, sumGsZ]
    rw [sumGsZ_eq i row gs (k + 1), ← drop_tail_eq row (k + 1), ← lget_eq_drop_head row (k + 1), fcl_eq_fclZ]
    by_cases hc : fclZ (fac g) i = 0
    · simp [hc]
    · have hne : (fclZ (fac g) i == 0) = false := beq_false_of_ne hc
      rw [ite_eq_right (by simp [hne])]
      simp only [Int.add_def, Int.mul_def, Int.cast_add, Int.cast_mul]
      ring
def rhsZRow (Gs : List ℕ) (DL wa wb : ℕ) (row : List ℤ) (i : ℕ) : ℤ :=
  let s0 : ℤ := if i = 0 then
    Int.sub (Int.mul 40 (Int.mul (lget 0 row 0) (Int.ofNat (Nat.shiftLeft 1 104))))
      (Int.mul (Int.ofNat (min wa wb)) (Int.ofNat (Nat.shiftLeft DL 104)))
    else 0
  Int.add s0 (Int.mul 40 (sumGsZ i Gs (row.drop 1)))
theorem list_sum_div_const (l : List ℚ) (d : ℚ) : (l.map (· / d)).sum = l.sum / d := by
  induction l with
  | nil => simp
  | cons x t ih => simp [ih, add_div]
theorem lget_map_cast : ∀ (l : List ℕ) (k : ℕ),
    lget (0 : ℚ) (do let a ← l; pure (a : ℚ)) k = ((lget 0 l k : ℕ) : ℚ)
  | [], _ => by simp [lget]
  | _ :: _, 0 => by simp [lget]
  | _ :: l, k + 1 => by
    change lget (0 : ℚ) ((do let a ← l; pure (a : ℚ))) k = ((lget 0 l k : ℕ) : ℚ)
    exact lget_map_cast l k
theorem rhsC_eq_rhsZRow (ce : Cert) (a b i : ℕ) (hDL : ce.DL ≠ 0) :
    rhsC ce a b i = (rhsZRow ce.Gs ce.DL (lget 0 ce.wid a) (lget 0 ce.wid b) (lget [] (lget [] ce.Lint a) b) i : ℚ) /
      ((40 * 2 ^ 104 * ce.DL : ℕ) : ℚ) := by
  unfold rhsC rhsZRow
  have hsum : ((ce.Gs.zipIdx).map fun gi =>
      ((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL * fcl (fac gi.1) i).sum =
      ((ce.Gs.zipIdx).map fun gi =>
        ((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) * fcl (fac gi.1) i).sum / ce.DL := by
    rw [← list_sum_div_const, List.map_map]
    congr 1
    refine List.map_congr_left fun gi _ => ?_
    simp only [Function.comp]; ring
  rw [hsum, sumGsZ_eq i (lget [] (lget [] ce.Lint a) b) ce.Gs 0]
  have hsh1 : Nat.shiftLeft 1 104 = 2 ^ 104 := by change 1 <<< 104 = 2 ^ 104; rw [Nat.shiftLeft_eq, one_mul]
  have hsh2 : Nat.shiftLeft ce.DL 104 = ce.DL * 2 ^ 104 := Nat.shiftLeft_eq ce.DL 104
  have hDLq : (ce.DL : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDL
  have h2q : ((2 ^ 104 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hsh1, hsh2]
  split_ifs with hi
  · rw [lget_map_cast, lget_map_cast]
    have hm : min ((lget 0 ce.wid a : ℕ) : ℚ) ((lget 0 ce.wid b : ℕ) : ℚ) =
        ((min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℕ) : ℚ) := by
      rcases le_total (lget 0 ce.wid a) (lget 0 ce.wid b) with h | h
      · rw [min_eq_left h, min_eq_left (by exact_mod_cast h : ((lget 0 ce.wid a : ℕ) : ℚ) ≤ (lget 0 ce.wid b : ℕ))]
      · rw [min_eq_right h, min_eq_right (by exact_mod_cast h : ((lget 0 ce.wid b : ℕ) : ℚ) ≤ (lget 0 ce.wid a : ℕ))]
    rw [hm]
    have hs : (Int.add (Int.sub (Int.mul 40 (Int.mul (lget 0 (lget [] (lget [] ce.Lint a) b) 0) (Int.ofNat (2 ^ 104))))
        (Int.mul (Int.ofNat (min (lget 0 ce.wid a) (lget 0 ce.wid b))) (Int.ofNat (ce.DL * 2 ^ 104))))
        (Int.mul 40 (sumGsZ i ce.Gs ((lget [] (lget [] ce.Lint a) b).drop 1))) : ℤ) =
        (40 * (lget 0 (lget [] (lget [] ce.Lint a) b) 0 * ((2 ^ 104 : ℕ) : ℤ)) -
          ((min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℕ) : ℤ) * ((ce.DL * 2 ^ 104 : ℕ) : ℤ)) +
        40 * sumGsZ i ce.Gs ((lget [] (lget [] ce.Lint a) b).drop 1) := rfl
    dsimp only
    rw [hs]
    push_cast
    field_simp [hDLq, h2q]
    ring
  · have hs : (Int.add (0 : ℤ) (Int.mul 40 (sumGsZ i ce.Gs ((lget [] (lget [] ce.Lint a) b).drop 1))) : ℤ) =
        40 * sumGsZ i ce.Gs ((lget [] (lget [] ce.Lint a) b).drop 1) := Int.zero_add _
    dsimp only
    rw [hs]
    push_cast
    field_simp [hDLq, h2q]
    ring
def tabRowOK (ce : Cert) (a : ℕ) : Bool :=
  let wa := lget 0 ce.wid a
  let dl104 := Int.ofNat (Nat.shiftLeft ce.DL 104)
  (List.range 20).all fun b =>
    let wb := lget 0 ce.wid b
    let row := lget [] (lget [] ce.Lint a) b
    (List.range 29).all fun i =>
      decide (Int.mul (lhsZ wa wb i) dl104 = rhsZRow ce.Gs ce.DL wa wb row i)
theorem tabRow_sound (ce : Cert) (a : ℕ) (hDL : ce.DL ≠ 0) (h : tabRowOK ce a = true) :
    ∀ b < 20, ∀ i < 29, lhsC (lget 0 ce.wid a) (lget 0 ce.wid b) i = rhsC ce a b i := by
  intro b hb i hi
  unfold tabRowOK at h
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  have heq := h b hb i hi
  rw [lhsC_eq_lhsZ, rhsC_eq_rhsZRow ce a b i hDL]
  have hsh2 : Nat.shiftLeft ce.DL 104 = ce.DL * 2 ^ 104 := Nat.shiftLeft_eq ce.DL 104
  rw [hsh2] at heq
  have hq : ((lhsZ (lget 0 ce.wid a) (lget 0 ce.wid b) i : ℚ) * ((ce.DL * 2 ^ 104 : ℕ) : ℚ)) =
      (rhsZRow ce.Gs ce.DL (lget 0 ce.wid a) (lget 0 ce.wid b) (lget [] (lget [] ce.Lint a) b) i : ℚ) := by
    exact_mod_cast heq
  have hDLq : (ce.DL : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hDL
  have h2q : ((2 ^ 104 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [← hq]
  simp only [Nat.cast_mul, Nat.cast_ofNat]
  field_simp [hDLq, h2q]
end Distinct67.MarkedPF.B16
end
end Src_Distinct67_MarkedPF_Base16Defs
section Src_Distinct67_MarkedPF_Base16Tab0
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.B16
set_option maxRecDepth 100000
theorem chk_table0 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 0) (lget 0 D.cert.wid b) i = rhsC D.cert 0 b i :=
  tabRow_sound D.cert 0 (by decide +kernel) (by decide +kernel)
theorem chk_table1 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 1) (lget 0 D.cert.wid b) i = rhsC D.cert 1 b i :=
  tabRow_sound D.cert 1 (by decide +kernel) (by decide +kernel)
theorem chk_table2 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 2) (lget 0 D.cert.wid b) i = rhsC D.cert 2 b i :=
  tabRow_sound D.cert 2 (by decide +kernel) (by decide +kernel)
theorem chk_table3 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 3) (lget 0 D.cert.wid b) i = rhsC D.cert 3 b i :=
  tabRow_sound D.cert 3 (by decide +kernel) (by decide +kernel)
theorem chk_table4 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 4) (lget 0 D.cert.wid b) i = rhsC D.cert 4 b i :=
  tabRow_sound D.cert 4 (by decide +kernel) (by decide +kernel)
end Distinct67.MarkedPF.B16
end Src_Distinct67_MarkedPF_Base16Tab0
section Src_Distinct67_MarkedPF_Base16Tab1
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.B16
set_option maxRecDepth 100000
theorem chk_table5 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 5) (lget 0 D.cert.wid b) i = rhsC D.cert 5 b i :=
  tabRow_sound D.cert 5 (by decide +kernel) (by decide +kernel)
theorem chk_table6 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 6) (lget 0 D.cert.wid b) i = rhsC D.cert 6 b i :=
  tabRow_sound D.cert 6 (by decide +kernel) (by decide +kernel)
theorem chk_table7 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 7) (lget 0 D.cert.wid b) i = rhsC D.cert 7 b i :=
  tabRow_sound D.cert 7 (by decide +kernel) (by decide +kernel)
theorem chk_table8 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 8) (lget 0 D.cert.wid b) i = rhsC D.cert 8 b i :=
  tabRow_sound D.cert 8 (by decide +kernel) (by decide +kernel)
theorem chk_table9 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 9) (lget 0 D.cert.wid b) i = rhsC D.cert 9 b i :=
  tabRow_sound D.cert 9 (by decide +kernel) (by decide +kernel)
end Distinct67.MarkedPF.B16
end Src_Distinct67_MarkedPF_Base16Tab1
section Src_Distinct67_MarkedPF_Base16Tab2
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.B16
set_option maxRecDepth 100000
theorem chk_table10 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 10) (lget 0 D.cert.wid b) i = rhsC D.cert 10 b i :=
  tabRow_sound D.cert 10 (by decide +kernel) (by decide +kernel)
theorem chk_table11 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 11) (lget 0 D.cert.wid b) i = rhsC D.cert 11 b i :=
  tabRow_sound D.cert 11 (by decide +kernel) (by decide +kernel)
theorem chk_table12 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 12) (lget 0 D.cert.wid b) i = rhsC D.cert 12 b i :=
  tabRow_sound D.cert 12 (by decide +kernel) (by decide +kernel)
theorem chk_table13 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 13) (lget 0 D.cert.wid b) i = rhsC D.cert 13 b i :=
  tabRow_sound D.cert 13 (by decide +kernel) (by decide +kernel)
theorem chk_table14 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 14) (lget 0 D.cert.wid b) i = rhsC D.cert 14 b i :=
  tabRow_sound D.cert 14 (by decide +kernel) (by decide +kernel)
end Distinct67.MarkedPF.B16
end Src_Distinct67_MarkedPF_Base16Tab2
section Src_Distinct67_MarkedPF_Base16Tab3
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.B16
set_option maxRecDepth 100000
theorem chk_table15 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 15) (lget 0 D.cert.wid b) i = rhsC D.cert 15 b i :=
  tabRow_sound D.cert 15 (by decide +kernel) (by decide +kernel)
theorem chk_table16 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 16) (lget 0 D.cert.wid b) i = rhsC D.cert 16 b i :=
  tabRow_sound D.cert 16 (by decide +kernel) (by decide +kernel)
theorem chk_table17 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 17) (lget 0 D.cert.wid b) i = rhsC D.cert 17 b i :=
  tabRow_sound D.cert 17 (by decide +kernel) (by decide +kernel)
theorem chk_table18 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 18) (lget 0 D.cert.wid b) i = rhsC D.cert 18 b i :=
  tabRow_sound D.cert 18 (by decide +kernel) (by decide +kernel)
theorem chk_table19 : ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid 19) (lget 0 D.cert.wid b) i = rhsC D.cert 19 b i :=
  tabRow_sound D.cert 19 (by decide +kernel) (by decide +kernel)
end Distinct67.MarkedPF.B16
end Src_Distinct67_MarkedPF_Base16Tab3
section Src_Distinct67_MarkedPF_Base16Check
set_option maxHeartbeats 4000000
set_option maxRecDepth 200000
namespace Distinct67.MarkedPF.B16
set_option maxRecDepth 100000
theorem chk_wid : ∀ a < 20, lget 0 D.cert.wid a = if a = 0 then 20 else a := by decide +kernel
theorem chk_table : ∀ a < 20, ∀ b < 20, ∀ i < 29,
    lhsC (lget 0 D.cert.wid a) (lget 0 D.cert.wid b) i = rhsC D.cert a b i := by
  intro a ha
  interval_cases a
  · exact chk_table0
  · exact chk_table1
  · exact chk_table2
  · exact chk_table3
  · exact chk_table4
  · exact chk_table5
  · exact chk_table6
  · exact chk_table7
  · exact chk_table8
  · exact chk_table9
  · exact chk_table10
  · exact chk_table11
  · exact chk_table12
  · exact chk_table13
  · exact chk_table14
  · exact chk_table15
  · exact chk_table16
  · exact chk_table17
  · exact chk_table18
  · exact chk_table19
theorem chk_Gs : ∀ G ∈ D.cert.Gs, G % 28 < 27 := by decide +kernel
theorem chk_coords : ∀ x ∈ D.cert.coords, len16 x.code ≤ 20 := by decide +kernel
theorem chk_loc : ∀ blk ∈ D.cert.blocks, isLoc blk = true → ∀ g ∈ blk.groups,
    g.lo + g.rows.length ≤ 20 ∧ len16 (uA g.u) + len16 (uC g.u) ≤ 20 := by
  decide +kernel
theorem chk_bq : (lget ⟨0, 1, 0, []⟩ D.cert.coords D.cert.bq).code = 257 ^ 27 := by decide +kernel
theorem chk_cq : ∀ x ∈ D.cert.coords.zip D.cert.cq, x.2.1 = 0 ∨ dg 257 x.1.code 27 = 0 := by decide +kernel
theorem chk_sig : D.cert.sig.1 ≠ 0 := by decide +kernel
end Distinct67.MarkedPF.B16
end Src_Distinct67_MarkedPF_Base16Check
section Src_Distinct67_MarkedPF_Base16
open MvPolynomial
noncomputable section
namespace Distinct67.MarkedPF.B16
structure Facts (ce : Cert) : Prop where
  wid : ∀ a < 20, lget 0 ce.wid a = if a = 0 then 20 else a
  table : ∀ a < 20, ∀ b < 20, ∀ i < 29, lhsC (lget 0 ce.wid a) (lget 0 ce.wid b) i = rhsC ce a b i
  Gs : ∀ G ∈ ce.Gs, G % 28 < 27
  coords : ∀ x ∈ ce.coords, len16 x.code ≤ 20
  loc : ∀ blk ∈ ce.blocks, isLoc blk = true → ∀ g ∈ blk.groups,
    g.lo + g.rows.length ≤ 20 ∧ len16 (uA g.u) + len16 (uC g.u) ≤ 20
  bq : (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code = 257 ^ 27
  cq : ∀ x ∈ ce.coords.zip ce.cq, x.2.1 = 0 ∨ dg 257 x.1.code 27 = 0
  sig : ce.sig.1 ≠ 0
theorem facts16 : Facts D.cert := ⟨chk_wid, chk_table, chk_Gs, chk_coords, chk_loc, chk_bq, chk_cq, chk_sig⟩
abbrev P (ce : Cert) : Programme := toProgramme (baseOf ce) ce
section Len
variable {L : Fin 28 → Letter}
theorem lenLE_add {p q : MvPolynomial (Fin 28) ℝ} {h : ℝ} (hp : lpLenLE L p h) (hq : lpLenLE L q h) :
    lpLenLE L (p + q) h := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h1
  · exact hp m h1
  · exact hq m h1
theorem lenLE_sub {p q : MvPolynomial (Fin 28) ℝ} {h : ℝ} (hp : lpLenLE L p h) (hq : lpLenLE L q h) :
    lpLenLE L (p - q) h := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin 28) p q hm) with h1 | h1
  · exact hp m h1
  · exact hq m h1
theorem lenLE_zero {h : ℝ} : lpLenLE L (0 : MvPolynomial (Fin 28) ℝ) h := by
  intro m hm; simp at hm
theorem lenLE_C (c : ℝ) {h : ℝ} (hh : 0 ≤ h) : lpLenLE L (C c) h := by
  intro m hm
  have : m = 0 := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
  subst this
  rw [monoLen_zero]; exact hh
theorem monoLen_single (i : Fin 28) : monoLen L (Finsupp.single i 1) = (L i).len := by
  unfold monoLen
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp
theorem lenLE_CX (c : ℝ) (i : Fin 28) {h : ℝ} (hc : c = 0 ∨ (L i).len ≤ h) : lpLenLE L (C c * X i) h := by
  rcases hc with hc | hc
  · rw [hc, map_zero, zero_mul]; exact lenLE_zero
  · intro m hm
    rw [MvPolynomial.C_mul_X_eq_monomial] at hm
    have := MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton.mp this, monoLen_single]; exact hc
theorem lenLE_X (i : Fin 28) {h : ℝ} (hc : (L i).len ≤ h) : lpLenLE L (X i) h := by
  have := lenLE_CX (L := L) 1 i (Or.inr hc)
  rwa [map_one, one_mul] at this
theorem lenLE_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 28) ℝ) {h : ℝ}
    (hf : ∀ i ∈ s, lpLenLE L (f i) h) : lpLenLE L (∑ i ∈ s, f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact lenLE_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lenLE_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
theorem lenLE_pow {p : MvPolynomial (Fin 28) ℝ} {h : ℝ} (hh : 0 ≤ h) (hp : lpLenLE L p h) :
    ∀ n : ℕ, lpLenLE L (p ^ n) (n * h)
  | 0 => by rw [pow_zero, ← map_one C]; exact lenLE_C 1 (by simp)
  | n + 1 => by
    rw [pow_succ]
    have := (lenLE_pow hh hp n).mul L hp
    convert this using 1
    push_cast; ring
theorem lenLE_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 28) ℝ) (hl : ι → ℝ)
    (hf : ∀ i ∈ s, lpLenLE L (f i) (hl i)) : lpLenLE L (∏ i ∈ s, f i) (∑ i ∈ s, hl i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← map_one C]; exact lenLE_C 1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul L (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
end Len
variable (ce : Cert)
def fvl (ψ T : ℝ) (s : ℂ) (i : Fin 28) : ℂ := lpEval L16 ψ T s ((factor16 ce i).map (algebraMap ℚ ℝ))
def letv (ψ T : ℝ) (s : ℂ) (i : Fin 28) : ℂ := (L16 i).eval ψ T s
def keyLen24 (m : K24) : ℝ := ∑ i : Fin 28, (m i : ℝ) * (((flen16 i : ℚ) / 20 : ℚ) : ℝ)
theorem flen_nonneg' (i : Fin 28) : (0 : ℝ) ≤ ((flen16 i : ℚ) / 20 : ℚ) := by
  push_cast; positivity
theorem chk_flen : ∀ g : Fin 28, (g : ℕ) < 27 → ∀ k : Fin 28, fcl g (k + 1) = 0 ∨ lenQ k ≤ (flen16 g : ℚ) / 20 := by
  decide +kernel
theorem linPoly_map (f : ℕ → ℚ) : (linPoly f).map (algebraMap ℚ ℝ) =
    C ((f 0 : ℚ) : ℝ) + ∑ i : Fin 28, C ((f (i + 1) : ℚ) : ℝ) * X i := by
  simp [linPoly, map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]
theorem fac0_len (i : Fin 28) :
    lpLenLE L16 ((fac0 i).map (algebraMap ℚ ℝ)) (((flen16 i : ℚ) / 20 : ℚ) : ℝ) := by
  by_cases h27 : (i : ℕ) = 27
  · have hi : i = 27 := Fin.ext h27
    subst hi
    simp only [fac0, if_pos h27, MvPolynomial.map_X]
    refine lenLE_X _ ?_
    rw [L16_len]; simp [lenQ, flen16, lenTab]
  · simp only [fac0, if_neg h27]
    rw [linPoly_map]
    refine lenLE_add (lenLE_C _ (flen_nonneg' i)) (lenLE_sum _ _ fun k _ => lenLE_CX _ _ ?_)
    rcases chk_flen i (by omega) k with h | h
    · left; rw [h]; simp
    · right; rw [L16_len]; exact_mod_cast h
theorem keyPolyQ_map (K : K24) : (keyPolyQ K).map (algebraMap ℚ ℝ) =
    ∏ i ∈ K.support, ((fac0 i).map (algebraMap ℚ ℝ)) ^ (K i) := by
  unfold keyPolyQ
  rw [map_finsuppProd]
  simp only [map_pow]
  rfl
theorem keyLen24_kd (n : ℕ) : keyLen24 (kd n) = (len16 n : ℝ) / 20 := by
  unfold keyLen24
  rw [len16_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring
theorem keyLen24_le {n : ℕ} (h : len16 n ≤ 20) : keyLen24 (kd n) ≤ 1 := by
  rw [keyLen24_kd]
  have : (len16 n : ℝ) ≤ 20 := by exact_mod_cast h
  linarith
theorem keyPolyQ_len {n : ℕ} (h : len16 n ≤ 20) : lpLenLE L16 ((keyPolyQ (kd n)).map (algebraMap ℚ ℝ)) 1 := by
  rw [keyPolyQ_map]
  have hp := lenLE_prod (L := L16) (kd n).support (fun i => ((fac0 i).map (algebraMap ℚ ℝ)) ^ (kd n i))
    (fun i => (kd n i : ℝ) * (((flen16 i : ℚ) / 20 : ℚ) : ℝ)) fun i _ => lenLE_pow (flen_nonneg' i) (fac0_len i) _
  refine hp.mono L16 ?_
  have e : ∑ i ∈ (kd n).support, (kd n i : ℝ) * (((flen16 i : ℚ) / 20 : ℚ) : ℝ) = keyLen24 (kd n) := by
    unfold keyLen24
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi]; simp
  rw [e]; exact keyLen24_le h
theorem qtil_len (hcoords : ∀ x ∈ ce.coords, len16 x.code ≤ 20) :
    lpLenLE L16 ((qtil ce).map (algebraMap ℚ ℝ)) 1 := by
  unfold qtil
  rw [map_mul, MvPolynomial.map_C, map_sub, map_add, MvPolynomial.map_X, MvPolynomial.map_C, map_list_sum,
    List.map_map]
  have h0 : lpLenLE L16 (C ((algebraMap ℚ ℝ) (1 / dy ce.sig))) 0 := lenLE_C _ le_rfl
  have hmem : ∀ x ∈ ce.coords.zip ce.cq, len16 x.1.code ≤ 20 := fun x hx =>
    hcoords _ (List.of_mem_zip hx).1
  have hin : lpLenLE L16 (X 27 + C ((algebraMap ℚ ℝ) aQ) - (List.map (⇑(MvPolynomial.map (algebraMap ℚ ℝ)) ∘
      fun x => C (dy x.2) * keyPolyQ (kd x.1.code)) (ce.coords.zip ce.cq)).sum) 1 := by
    refine lenLE_sub (lenLE_add (lenLE_X _ (by rw [L16_len]; simp [lenQ])) (lenLE_C _ zero_le_one)) ?_
    generalize ce.coords.zip ce.cq = l at hmem
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; exact lenLE_zero
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp, map_mul, MvPolynomial.map_C]
      refine lenLE_add ?_ (ih fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      have := (lenLE_C (L := L16) ((algebraMap ℚ ℝ) (dy x.2)) le_rfl).mul L16
        (keyPolyQ_len (hmem x (List.mem_cons_self ..)))
      simpa using this
  have := h0.mul L16 hin
  simpa using this
theorem factor_len (hcoords : ∀ x ∈ ce.coords, len16 x.code ≤ 20) (i : Fin 28) :
    lpLenLE L16 ((factor16 ce i).map (algebraMap ℚ ℝ)) (((flen16 i : ℚ) / 20 : ℚ) : ℝ) := by
  by_cases h27 : (i : ℕ) = 27
  · rw [factor16, if_pos h27]
    have hi : i = 27 := Fin.ext h27
    subst hi
    convert qtil_len ce hcoords using 1
    simp [flen16, lenTab]
  · rw [factor16, if_neg h27]; exact fac0_len i
theorem mem_rowsFrom (u : List UTerm) : ∀ (rows : List ℕ) (lo : ℕ) (r : LRow), r ∈ rowsFrom lo u rows →
    r.u = u ∧ lo ≤ r.w ∧ r.w < lo + rows.length
  | [], _, _, h => by simp [rowsFrom] at h
  | A :: rows, lo, r, h => by
    simp only [rowsFrom, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · obtain ⟨h1, h2, h3⟩ := mem_rowsFrom u rows (lo + 1) r h
      refine ⟨h1, by omega, by simp only [List.length_cons]; omega⟩
theorem lRows_mem {blk : Block} {r : LRow} (h : r ∈ lRows blk) :
    ∃ g ∈ blk.groups, r.u = g.u ∧ g.lo ≤ r.w ∧ r.w < g.lo + g.rows.length := by
  obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp h
  exact ⟨g, hg, mem_rowsFrom g.u g.rows g.lo r hr⟩
theorem locB_mem {c : ℕ} {blk : Block} (h : blk ∈ locB ce c) : blk ∈ ce.blocks ∧ isLoc blk = true := by
  unfold locB at h
  rw [List.mem_filter] at h
  exact ⟨h.1, (of_decide_eq_true h.2).2⟩
variable {ce}
theorem row_facts (hf : Facts ce) (c : ℕ) (b : Fin (locB ce c).length) (p : Fin (lRows (locB ce c)[b]).length) :
    ((lRows (locB ce c)[b]).get p).w < 20 ∧
      len16 (uA ((lRows (locB ce c)[b]).get p).u) + len16 (uC ((lRows (locB ce c)[b]).get p).u) ≤ 20 := by
  obtain ⟨hb, hl⟩ := locB_mem ce (List.getElem_mem b.2)
  obtain ⟨g, hg, hu, -, hw⟩ := lRows_mem (List.get_mem _ p)
  obtain ⟨h1, h2⟩ := hf.loc _ hb hl g hg
  rw [hu]
  exact ⟨by omega, h2⟩
variable (ce)
theorem monoK_right_zero (A : K24) : monoK A 0 = FPoly.holo (monomial A 1) := by
  unfold monoK FPoly.holo
  rw [MvPolynomial.rename_monomial]
  refine congrArg (fun d => monomial d (1 : ℚ)) ?_
  refine Finsupp.ext fun x => ?_
  rcases x with i | i
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.mapDomain_apply_of_injective Sum.inl_injective]
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.mapDomain_of_notMem_range]
    · rfl
    · rintro ⟨j, hj⟩; cases hj
theorem monoK_left_zero (C' : K24) : monoK 0 C' = FPoly.conj (FPoly.holo (monomial C' 1)) := by
  unfold monoK FPoly.holo FPoly.conj
  rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, ← Finsupp.mapDomain_comp]
  refine congrArg (fun d => monomial d (1 : ℚ)) ?_
  refine Finsupp.ext fun x => ?_
  rcases x with i | i
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.mapDomain_of_notMem_range]
    · rfl
    · rintro ⟨j, hj⟩; cases hj
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    rw [show (Sum.inr i : Fin 28 ⊕ Fin 28) = (Sum.swap ∘ Sum.inl) i from rfl,
      Finsupp.mapDomain_apply_of_injective (Function.Injective.comp (Function.LeftInverse.injective (g := Sum.swap) Sum.swap_swap) Sum.inl_injective)]
theorem kd_zero : kd 0 = 0 := by ext i; simp [dg]
theorem monoK_eq (A C' : K24) :
    monoK A C' = FPoly.holo (monomial A 1) * FPoly.conj (FPoly.holo (monomial C' 1)) := by
  rw [← monoK_right_zero, ← monoK_left_zero]
  unfold monoK
  rw [MvPolynomial.monomial_mul, mul_one]
  refine congrArg (fun d => monomial d (1 : ℚ)) (Finsupp.ext fun x => ?_)
  rcases x with i | i <;> simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl,
    Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
theorem locLen_u (u : List UTerm) (hAC : len16 (uA u) + len16 (uC u) ≤ 20) :
    ∃ q₁ q₂ : MvPolynomial (Fin 28) ℚ,
      (∀ m₁ ∈ q₁.support, ∀ m₂ ∈ q₂.support, keyLen24 (m₁ + m₂) ≤ 1) ∧
      locP u = FPoly.holo q₁ * FPoly.conj (FPoly.holo q₂) := by
  refine ⟨monomial (kd (uA u)) 1, monomial (kd (uC u)) 1, fun m₁ hm₁ m₂ hm₂ => ?_, ?_⟩
  · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₁),
        Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm₂)]
    have hadd : keyLen24 (kd (uA u) + kd (uC u)) = keyLen24 (kd (uA u)) + keyLen24 (kd (uC u)) := by
      simp [keyLen24, add_mul, Finset.sum_add_distrib]
    rw [hadd, keyLen24_kd, keyLen24_kd]
    have h : (len16 (uA u) : ℝ) + (len16 (uC u) : ℝ) ≤ 20 := by exact_mod_cast hAC
    linarith
  · exact monoK_eq (kd (uA u)) (kd (uC u))
theorem locLen_one : ∃ q₁ q₂ : MvPolynomial (Fin 28) ℚ,
    (∀ m₁ ∈ q₁.support, ∀ m₂ ∈ q₂.support, keyLen24 (m₁ + m₂) ≤ 1) ∧
    (1 : FPoly 28) = FPoly.holo q₁ * FPoly.conj (FPoly.holo q₂) := by
  refine ⟨1, 1, fun m₁ hm₁ m₂ hm₂ => ?_, ?_⟩
  · rw [MvPolynomial.support_one, Finset.mem_singleton] at hm₁ hm₂
    subst hm₁; subst hm₂
    simp [keyLen24]
  · unfold FPoly.holo FPoly.conj; simp
theorem lget_cast : ∀ (l : List ℕ) (k : ℕ), (lget 0 l k : ℚ) = ((lget 0 l k : ℕ) : ℚ)
  | [], k => by cases k <;> simp [lget]
  | x :: l, 0 => rfl
  | x :: l, k + 1 => lget_cast l k
theorem cval_eq (hf : Facts ce) (j : Fin 21) : ((cvalC ce j : ℚ) : ℂ) = cvec W16 j := by
  refine Fin.cases ?_ (fun a => ?_) j
  · simp only [cvalC, Fin.cases_zero, cvec, W16_zero]
    rw [show (g0Window).g = g0 from rfl, integral_g0]
    simp
  · simp only [cvalC, Fin.cases_succ, cvec, W16_succ]
    rw [show (stepWindow (wd a) (wd_le a)).g = stepG (wd a) from rfl, integral_stepG (wd_nonneg a),
      lget_cast, hf.wid a a.2]
    unfold wd
    split_ifs <;> push_cast <;> ring
theorem fvl_lin (ψ T : ℝ) (s : ℂ) (i : Fin 28) (hi : (i : ℕ) ≠ 27) :
    fvl ce ψ T s i = evalLin (fcl i) (letv ψ T s) := by
  unfold fvl
  rw [factor16, if_neg hi, fac0, if_neg hi, lpEval_linPoly]
  rfl
theorem qab_eval (hf : Facts ce) (ψ T : ℝ) (s : ℂ) (a b : ℕ) :
    MvPolynomial.aeval (fvl ce ψ T s) (qab ce a b) = evalLin (rhsC ce a b) (letv ψ T s) := by
  unfold qab rhsC
  rw [evalLin_add, evalLin_const, evalLin_list]
  simp only [map_add, MvPolynomial.aeval_C, map_list_sum, List.map_map]
  refine congrArg₂ (· + ·) (by rw [eq_ratCast]) (congrArg List.sum (List.map_congr_left fun gi hgi => ?_))
  simp only [Function.comp_apply, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  rw [evalLin_mul, fvl_lin ce ψ T s _ (by
    have := hf.Gs _ (List.fst_mem_of_mem_zipIdx hgi)
    show gi.1 % 28 ≠ 27
    omega)]
  rw [eq_ratCast]
theorem winOf_eq {w : ℕ} (hw : w < 20) : winOf w = (⟨w, hw⟩ : Fin 20).succ := by
  ext
  simp only [winOf, Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]
  ring
theorem qexp_succ (a b : Fin 20) : qexpC ce a.succ b.succ = qab ce a b := by
  unfold qexpC
  rw [if_neg (fun h => Fin.succ_ne_zero a h.1), if_pos ⟨Fin.succ_ne_zero a, Fin.succ_ne_zero b⟩]
  congr 1
variable {ce}
theorem wid_bounds (hf : Facts ce) (a : Fin 20) : 1 ≤ lget 0 ce.wid a ∧ lget 0 ce.wid a ≤ 20 := by
  rw [hf.wid a a.2]; split_ifs <;> omega
theorem W16_step (hf : Facts ce) (a : Fin 20) : (W16 a.succ).g = stepG (((lget 0 ce.wid a : ℕ) : ℝ) / 20) := by
  rw [W16_succ, hf.wid a a.2]
  show stepG (wd a) = _
  unfold wd
  split_ifs <;> norm_num
theorem fEval_holo (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin 28) ℚ) :
    MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i)) (FPoly.holo q) =
      MvPolynomial.aeval (fvl ce ψ T s) q := by
  unfold FPoly.holo
  rw [MvPolynomial.aeval_rename]
  rfl
theorem qexp_step (hf : Facts ce) (a b : Fin 20) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W16 ψ T a.succ b.succ s = MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i))
      (FPoly.holo (qexpC ce a.succ b.succ)) := by
  rw [fEval_holo, qexp_succ, qab_eval ce hf,
    witness_lin W16 a.succ b.succ (wid_bounds hf a).1 (wid_bounds hf a).2 (wid_bounds hf b).1 (wid_bounds hf b).2
      (W16_step hf a) (W16_step hf b) hψ hψ1 hT s]
  exact evalLin_congr (hf.table a a.2 b b.2) _
theorem kd_bq : kd (257 ^ 27) = Finsupp.single 27 1 := by
  have e : enc (Finsupp.single (27 : Fin 28) 1) = 257 ^ 27 := by
    unfold enc
    rw [Finset.sum_eq_single (27 : Fin 28)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [← e, kd_enc]
  intro i; rw [Finsupp.single_apply]; split_ifs <;> norm_num
theorem q00_val (hf : Facts ce) (ψ T : ℝ) (s : ℂ) :
    MvPolynomial.aeval (fvl ce ψ T s) (q00 ce) = letv ψ T s 27 + (aQ : ℂ) - 1 := by
  set fv := fvl ce ψ T s
  have hsig : (dy ce.sig : ℂ) ≠ 0 := by
    unfold dy
    have := hf.sig
    push_cast
    exact div_ne_zero (by exact_mod_cast this) (pow_ne_zero _ (by norm_num))
  have hkey : ∀ x ∈ ce.coords.zip ce.cq,
      (dy x.2 : ℂ) * lpEval L16 ψ T s ((keyPolyQ (kd x.1.code)).map (algebraMap ℚ ℝ)) =
        (dy x.2 : ℂ) * (kd x.1.code).prod fun i k => fv i ^ k := by
    intro x hx
    rcases hf.cq x hx with h | h
    · simp [dy, h]
    · congr 1
      unfold keyPolyQ lpEval
      rw [map_finsuppProd, map_finsuppProd]
      refine Finsupp.prod_congr fun i hi => ?_
      have hi27 : (i : ℕ) ≠ 27 := by
        intro h27
        have : i = 27 := Fin.ext h27
        subst this
        exact (Finsupp.mem_support_iff.mp hi) (by rw [kd_apply]; exact h)
      rw [map_pow, map_pow]
      congr 1
      show _ = lpEval L16 ψ T s ((factor16 ce i).map (algebraMap ℚ ℝ))
      rw [factor16, if_neg hi27]
      rfl
  have h27 : fv 27 = (1 / (dy ce.sig : ℂ)) * (letv ψ T s 27 + (aQ : ℂ) -
      ((ce.coords.zip ce.cq).map fun x => (dy x.2 : ℂ) * (kd x.1.code).prod fun i k => fv i ^ k).sum) := by
    rw [← List.map_congr_left hkey]
    show lpEval L16 ψ T s ((factor16 ce 27).map (algebraMap ℚ ℝ)) = _
    rw [factor16, if_pos (show ((27 : Fin 28) : ℕ) = 27 from rfl), qtil]
    unfold lpEval
    simp [map_mul, MvPolynomial.map_C, map_sub, map_add, MvPolynomial.map_X, map_list_sum, List.map_map,
      MvPolynomial.aeval_X, letv, Function.comp_def]
  unfold q00
  simp only [map_add, MvPolynomial.aeval_C, map_mul, MvPolynomial.aeval_monomial, map_list_sum, List.map_map,
    Function.comp_def]
  rw [hf.bq, kd_bq, Finsupp.prod_single_index (by simp), pow_one, h27]
  simp only [eq_ratCast, map_one, one_mul, Rat.cast_neg, Rat.cast_one]
  field_simp
  ring
theorem Lq_eval {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W16 ψ T 0 0 s = letv ψ T s 27 + (aQ : ℂ) - 1 := by
  unfold Qwin
  rw [Jwin_eq_letter W16 0 0 phiW16_real hψ hψ1 hT s]
  rw [show (W16 0).g = g0 from rfl, integral_g0_sq]
  show qLetter.eval ψ T s - _ = qLetter.eval ψ T s + _ - 1
  unfold aQ
  push_cast
  ring
theorem qexp_zero (hf : Facts ce) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W16 ψ T 0 0 s = MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i))
      (FPoly.holo (qexpC ce 0 0)) := by
  rw [fEval_holo, Lq_eval hψ hψ1 hT s, qexpC, if_pos ⟨rfl, rfl⟩, q00_val hf]
theorem wellFormed_of (hf : Facts ce) : (P ce).WellFormed where
  letters := L16_regular
  flen_nonneg i := by
    show (0 : ℚ) ≤ (flen16 i : ℚ) / 20
    positivity
  factorLen := factor_len ce hf.coords
  keyLen a := keyLen24_le (hf.coords _ (List.get_mem _ a))
  locLen c b := by
    refine Fin.cases ?_ (fun b' p => ?_) b
    · intro _; exact locLen_one
    · have h := row_facts hf c b' p
      exact locLen_u _ h.2
  cval := cval_eq ce hf
  Qexp c b := by
    refine Fin.cases ?_ (fun b' => ?_) b
    · intro p q ψ hψ hψ1 T hT s
      exact qexp_zero hf hψ hψ1.le hT s
    · intro p q ψ hψ hψ1 T hT s
      have hp := (row_facts hf c b' p).1
      have hq := (row_facts hf c b' q).1
      show Qwin W16 ψ T (winOf ((lRows (locB ce c)[b']).get p).w) (winOf ((lRows (locB ce c)[b']).get q).w) s =
        MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i))
          (FPoly.holo (qexpC ce (winOf ((lRows (locB ce c)[b']).get p).w)
            (winOf ((lRows (locB ce c)[b']).get q).w)))
      rw [winOf_eq hp, winOf_eq hq]
      exact qexp_step hf _ _ hψ hψ1.le hT s
  detValid := MarkedGram.basis15Spec_valid
  dmat_unit := (Matrix.isUnit_iff_isUnit_det _).mp MarkedGram.G15_spec_real_posDef.isUnit
theorem base16_wellFormed : (toProgramme base16 D.cert).WellFormed := wellFormed_of facts16
end Distinct67.MarkedPF.B16
end
end Src_Distinct67_MarkedPF_Base16
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
