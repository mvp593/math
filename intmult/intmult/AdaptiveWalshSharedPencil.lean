/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshGeneratedQueryFilm
import AdaptiveWalshGeneratedNodeIdentity

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot KernelPass Matrix
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical
open private incident factors fold_sum from AdaptiveWalshGeneratedQueryFilm

private abbrev V (k p h : ℕ) := Addr (WalshFilmAxes k p) h → ℚ

/-- The intermediates are banks: free source images are shared across queries
and targets, and a charged common-kernel image is shared across destinations. -/
private noncomputable def rectangleDelivery (k p h : ℕ) (weight : Fin (p+1) → ℚ)
    (x : WalshFilmLabel k → V k p h) (d : WalshRectangleAt k × HermiteFraction) :
    WalshFilmLabel k → V k p h :=
  match d.1 with
  | .inl r =>
    let c := walshChargedKernelFactors p r
    let common := fun j => oneRow ((c.common j).eval h) *ᵥ
      (∑ v, if v ∈ chargedEndpoint r then
        (weight j * hermiteFractionValue d.2) • (oneRow ((c.input j v).eval h) *ᵥ x v) else 0)
    fun w => if w ∈ chargedEndpoint r then
      ∑ j, oneRow ((c.output j w).eval h) *ᵥ common j else 0
  | .inr r =>
    let f := walshFreeKernelFactors p r
    let src := fun v => if v ∈ bitSources r.val then oneRow ((f.source v).eval h) *ᵥ x v else 0
    fun w => if w ∈ bitTargets r.val then
      oneRow ((f.target w).eval h) *ᵥ (∑ j, ∑ v,
        (weight j * hermiteFractionValue d.2) • (oneRow ((f.middle j w v).eval h) *ᵥ src v)) else 0

/-- One pencil: accumulate weighted middle deliveries *before* each free
rectangle's target transform. The charged route is input chart, weighted
source sum, common kernel, then output chart. -/
noncomputable def walshSharedQuerySum (k p h : ℕ) (weight : Fin (p+1) → ℚ)
    (x : WalshFilmLabel k → V k p h) : WalshFilmLabel k → V k p h :=
  (walshRectangleDescriptorFilm k).foldl (fun acc d => acc + rectangleDelivery k p h weight x d) 0

private theorem smul_listSum {ι α : Type*} [AddCommMonoid α] [Module ℚ α]
    (l : List ι) (f : ι → α) (c : ℚ) : c • (l.map f).sum = (l.map (fun i => c • f i)).sum := by
  induction l with
  | nil => simp
  | cons i l ih => simp [smul_add, ih]

/-- The per-query film is a comparator only; the executing side is the shared sum. -/
theorem walshSharedQuerySum_eq (k p h : ℕ) (weight : Fin (p+1) → ℚ)
    (x : WalshFilmLabel k → V k p h) (w : WalshFilmLabel k) :
    walshSharedQuerySum k p h weight x w = ∑ j, weight j •
      (rationalLift h (BinaryQuery.query (u := (walshRoutingGeometry (walshHalfLabels k)
        (walshAlphabetExponent k)).D - 1) j) *ᵥ x w) := by
  simp only [← walshGeneratedQueryFilm_eq]
  unfold walshSharedQuerySum walshGeneratedQueryFilm
  simp only [fold_sum, zero_add, smul_listSum, Finset.smul_sum]
  let l := walshRectangleDescriptorFilm k
  have eval (l : List (WalshRectangleAt k × HermiteFraction)) :
      (l.map (rectangleDelivery k p h weight x)).sum w =
        (l.map (fun d => rectangleDelivery k p h weight x d w)).sum := by
    induction l with
    | nil => rfl
    | cons d l ih => simp [ih]
  rw [eval]
  have swap (l : List (WalshRectangleAt k × HermiteFraction))
      (f : Fin (p+1) → WalshRectangleAt k × HermiteFraction → V k p h) :
      (l.map (fun d => ∑ j, f j d)).sum = ∑ j, (l.map (f j)).sum := by
    induction l with
    | nil => simp
    | cons d l ih => simp [ih, Finset.sum_add_distrib]
  change (l.map _).sum = ∑ j, (l.map _).sum
  rw [← swap]
  congr 1
  apply List.map_congr_left
  intro d _
  obtain ⟨r,c⟩ := d
  cases r with
  | inl r =>
    by_cases hw : w ∈ chargedEndpoint r
    · simp only [rectangleDelivery, ite_eq_left hw, incident, Matrix.mulVec_sum,
        factors, ← Matrix.mulVec_mulVec]
      congr 1
      funext j
      congr 1
      funext v
      split <;> simp [*, smul_smul, Matrix.mulVec_smul]
    · simp [rectangleDelivery, incident, hw]
  | inr r =>
    by_cases hw : w ∈ bitTargets r.val
    · simp only [rectangleDelivery, ite_eq_left hw, incident, Matrix.mulVec_sum,
        factors, ← Matrix.mulVec_mulVec]
      congr 1
      funext j
      congr 1
      funext v
      split <;> simp [*, smul_smul, Matrix.mulVec_smul]
    · simp [rectangleDelivery, incident, hw]

#print axioms walshSharedQuerySum_eq

open private repairDegree_pos repairQuery_count repairShift_count from AdaptiveWalshTapeRepairSolve
open Polynomial

private abbrev p (k : ℕ) := 2 ^ walshQueryExponent k
private abbrev u (k : ℕ) := 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k
private theorem queries_eq (k : ℕ) : p k + 1 = walshQueryCount k := Nat.add_comm ..
private theorem axes_eq (k : ℕ) : WalshFilmAxes k (p k) = WalshGeneratedAxes k := by
  change BinaryQuery.Arity (p k + 1) (1 + u k - 1) = BinaryQuery.Arity (walshQueryCount k) (u k)
  rw [queries_eq]
  congr 1
  omega

private noncomputable def beta (k : ℕ) (b : Fin (walshShiftCount k)) : Fin (walshQueryCount k) → ZMod 2 :=
  let g := walshShiftModulus k
  let hg := (walshShiftModulus_spec k).1
  letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  predictorShift (shiftFieldProject hg ⟨0,repairDegree_pos k⟩)
    (shiftFieldNodes hg (repairQuery_count k))
    (shiftFieldRowOrder hg (walshShiftMoment k) (b.cast (repairShift_count k)))

private theorem transport_sum {m n u v h : ℕ} (hm : m = n) (hu : u = v)
    (weight : Fin n → ℚ) (x : Addr (BinaryQuery.Arity n v) h → ℚ) :
    let e := Equiv.cast (congrArg (fun A => Addr A h) (congrArg₂ BinaryQuery.Arity hm hu))
    (fun a => (∑ j : Fin m, weight (j.cast hm) •
      (rationalLift h (BinaryQuery.query (u := u) j) *ᵥ (x ∘ e))) (e.symm a)) =
      ∑ j : Fin n, weight j • (rationalLift h (BinaryQuery.query (u := v) j) *ᵥ x) := by
  subst n
  subst v
  rfl

private abbrev Banks (k h : ℕ) := WalshFilmLabel k → WalshGeneratedBank k h
private noncomputable def queryWeight (k : ℕ) (b : Fin (walshShiftCount k))
    (j : Fin (walshQueryCount k)) : ℚ := -(2 : ℚ)⁻¹ * (-1 : ℚ) ^ (beta k b j).val

/-- The negative count is the constant half-query-count plus one shared
weighted rectangle pencil. -/
noncomputable def walshSharedShiftedCount {k h : ℕ} (x : Banks k h) : Banks k h :=
  fun w b a =>
    let e := Equiv.cast (congrArg (fun A => Addr A h) (axes_eq k))
    (walshQueryCount k : ℚ) / 2 * x w b a +
      walshSharedQuerySum k (p k) h (fun j => queryWeight k b (j.cast (queries_eq k)))
        (fun v t => x v b (e t)) w (e.symm a)

private theorem bit_count (s t : ZMod 2) :
    ((s + t).val : ℚ) = 1 / 2 + (-(2 : ℚ)⁻¹ * (-1 : ℚ) ^ t.val) * (-1 : ℚ) ^ s.val := by
  fin_cases s <;> fin_cases t <;> decide +kernel

theorem walshSharedShiftedCount_frequency {k h : ℕ} (x : Banks k h) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (a : Addr (WalshGeneratedAxes k) h) :
    walshCheckSample (walshSharedShiftedCount x w) b a =
      (shiftedCount (walshGeneratedNodeSign a) (beta k b) : ℚ) * walshCheckSample (x w) b a := by
  classical
  let Q : Fin (walshQueryCount k) → Local (WalshGeneratedAxes k) := BinaryQuery.query (u := u k)
  have lhs : walshSharedShiftedCount x w b =
      ((walshQueryCount k : ℚ) / 2) • x w b +
        ∑ j, queryWeight k b j • (rationalLift h (Q j) *ᵥ x w b) := by
    funext a
    simp only [walshSharedShiftedCount]
    rw [walshSharedQuerySum_eq]
    exact congrArg (fun f : Addr (WalshGeneratedAxes k) h → ℚ =>
      (walshQueryCount k : ℚ) / 2 * x w b a + f a) (transport_sum (queries_eq k)
        (show 1 + u k - 1 = u k by omega) (queryWeight k b) (x w b))
  change (Plan.walshMatrix (WalshGeneratedAxes k) h *ᵥ walshSharedShiftedCount x w b) a = _
  rw [lhs, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [Matrix.mulVec_smul, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [Q, BinaryQuery.rational_frequency, Finset.sum_apply]
  change _ / 2 * walshCheckSample (x w) b a +
    ∑ j, queryWeight k b j * ((-1 : ℚ) ^ (walshGeneratedNodeSign a j).val * walshCheckSample (x w) b a) = _
  simp only [shiftedCount, Nat.cast_sum, bit_count, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, add_mul, Finset.sum_mul, queryWeight, mul_assoc,
    div_eq_mul_inv, one_mul]

private noncomputable def numerator (k : ℕ) :=
  binaryPredictorNumerator (walshWindowStart k : ℤ) (walshWindowDegree k)

/-- Recursion emits the coefficients in descending order, using the same
saved bank for every injection. The top coefficient is initialized directly,
so the depth is exactly `walshWindowDegree k`. -/
private noncomputable def horner {k h : ℕ} (x : Banks k h) (f : ℕ → ℚ) : ℕ → Banks k h
  | 0 => fun w b a => f 0 * x w b a
  | n+1 => fun w b a => walshSharedShiftedCount (horner x (fun i => f (i+1)) n) w b a + f 0 * x w b a

private theorem horner_frequency {k h : ℕ} (x : Banks k h) (f : ℕ → ℚ) (n : ℕ)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (a : Addr (WalshGeneratedAxes k) h) :
    let c : ℚ := shiftedCount (walshGeneratedNodeSign a) (beta k b)
    walshCheckSample (horner x f n w) b a =
      (∑ i ∈ Finset.range (n+1), f i * c ^ i) * walshCheckSample (x w) b a := by
  dsimp only
  induction n generalizing f with
  | zero => simp [horner, walshCheckSample_smul]
  | succ n ih =>
    rw [horner, walshCheckSample_add, walshCheckSample_smul, walshSharedShiftedCount_frequency, ih,
      Finset.sum_range_succ' (n := n+1)]
    rw [add_mul, ← mul_assoc, Finset.mul_sum]
    simp only [pow_succ, pow_zero, mul_one, add_comm]
    congr 2
    apply Finset.sum_congr rfl
    intro i _
    ring

private noncomputable def phase (k : ℕ) (b : Fin (walshShiftCount k)) : ZMod 2 :=
  (walshWindowStart k : ZMod 2) - ∑ j, beta k b j

/-- Shared shifted-count pencil evaluated by saved-source numerator Horner,
followed by the row phase and the common factorial denominator. -/
noncomputable def walshFilmPredictor {k h : ℕ} (x : Banks k h) : Banks k h :=
  fun w b a => ((-1 : ℚ) ^ (phase k b).val / ((walshWindowDegree k).factorial : ℚ)) *
    horner x (fun i => ((numerator k).coeff i : ℚ)) (walshWindowDegree k) w b a

#print axioms walshSharedShiftedCount_frequency

/-- The shared film computes the actual generated predictor on arbitrary
independent label and shift rows, including exceptional shifts. -/
theorem walshFilmPredictor_eq {k h : ℕ} (x : Banks k h) (w : WalshFilmLabel k) :
    walshFilmPredictor x w = walshGeneratedPredictor (x w) := by
  have equality : walshCheckSample (walshFilmPredictor x w) =
      walshCheckSample (walshGeneratedPredictor (x w)) := by
    funext b a
    let c := shiftedCount (walshGeneratedNodeSign a) (beta k b)
    let d := walshWindowDegree k
    rw [walshGeneratedPredictor_frequency]
    change (Plan.walshMatrix (WalshGeneratedAxes k) h *ᵥ
      (((-1 : ℚ) ^ (phase k b).val / (d.factorial : ℚ)) •
        horner x (fun i => ((numerator k).coeff i : ℚ)) d w b)) a = _
    rw [Matrix.mulVec_smul]
    change ((-1 : ℚ) ^ (phase k b).val / (d.factorial : ℚ)) *
      walshCheckSample (horner x (fun i => ((numerator k).coeff i : ℚ)) d w) b a = _
    rw [horner_frequency]
    change ((-1 : ℚ) ^ (phase k b).val / (d.factorial : ℚ)) *
      ((∑ i ∈ Finset.range (d+1), ((numerator k).coeff i : ℚ) * (c : ℚ)^i) *
        walshCheckSample (x w) b a) =
      (binaryPredictorValue (phase k b) c (walshWindowStart k : ℤ) d : ℚ) *
        walshCheckSample (x w) b a
    have deg : (numerator k).natDegree < d + 1 :=
      Nat.lt_succ_of_le (binaryPredictorNumerator_degree ..)
    have he := eval_binaryPredictorNumerator (phase k b) c (walshWindowStart k : ℤ) d
    change (-1 : ℤ) ^ (phase k b).val * (numerator k).eval (c : ℤ) = _ at he
    rw [eval_eq_sum_range' deg] at he
    have heQ : (-1 : ℚ) ^ (phase k b).val *
        (∑ i ∈ Finset.range (d+1), ((numerator k).coeff i : ℚ) * (c : ℚ)^i) =
        (d.factorial : ℚ) * (binaryPredictorValue (phase k b) c (walshWindowStart k : ℤ) d : ℚ) := by
      exact_mod_cast he
    have hd : (d.factorial : ℚ) ≠ 0 := by positivity
    field_simp
    calc
      _ = ((-1 : ℚ) ^ (phase k b).val *
        (∑ i ∈ Finset.range (d+1), ((numerator k).coeff i : ℚ) * (c : ℚ)^i)) *
        walshCheckSample (x w) b a := by ring
      _ = _ := by rw [heQ]; ring
  simpa only [walshCheckSample_involutive] using congrArg walshCheckSample equality

#print axioms walshFilmPredictor_eq
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
