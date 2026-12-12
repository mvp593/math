/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.RecordSeed
import Submission.TightCorner.RecordSignPatterns
import Submission.TightCorner.Parameters

/-!
Coordinatewise product-probability wrapper for the generator/witness/residual roles
used in the projected-residual argument.  It isolates seed counting from the separate
matroid proof that the role sets are fixed before the relevant mask bits are exposed.
-/
namespace TightCorner

open OAI.MatroidProphet MeasureTheory

noncomputable section

/-- Local D-bit event in the exact record seed. -/
def roleD (x : RecordLocalSeed) : Prop :=
  recordBitCode (recordLocalDTranspose x).1 < 143

/-- Local C-bit event in the exact record seed. -/
def roleC (x : RecordLocalSeed) : Prop :=
  recordBitCode (recordLocalCTranspose x).1 < 44500

/-- The local condition assigned to a generator, witness, residual, or unused label. -/
def recordRoleConstraint {n : ℕ} (J Z R : Finset (Fin n))
    (e : Fin n) (x : RecordLocalSeed) : Prop :=
  if e ∈ J then roleD x
  else if e ∈ Z then ¬ roleD x ∧ ¬ roleC x
  else if e ∈ R.filter (fun e => e ∉ J) then roleD x ∨ roleC x
  else True

/-- A fixed six-role event tuple: all generator labels `J`, the subset `K` allowed to overlap
residuals, witness labels `Z`, and a residual `R`. -/
structure RecordSixRoleTuple (n : ℕ) where
  J : Finset (Fin n)
  K : Finset (Fin n)
  Z : Finset (Fin n)
  R : Finset (Fin n)
deriving DecidableEq, Fintype

/-- The D-role marginal, transported through an explicit subtype equivalence so the
computable decoder and the proposition-valued role use the same finite cardinality. -/
theorem recordRoleD_local_frequency [DecidablePred roleD] :
    (Fintype.card {x : RecordLocalSeed // roleD x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (143 : ℝ) / 256 := by
  classical
  have he : Fintype.card {x : RecordLocalSeed // roleD x} =
      Fintype.card {x : RecordLocalSeed //
        recordBitCode (recordLocalDTranspose x).1 < 143} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl RecordLocalSeed) (fun _ => Iff.rfl)
  rw [he]
  exact record_local_d_threshold_probability

/-- The exact probability of avoiding both role masks, transported to the role predicates. -/
theorem recordRoleAvoid_local_frequency [DecidablePred roleD] [DecidablePred roleC] :
    (Fintype.card {x : RecordLocalSeed // ¬ roleD x ∧ ¬ roleC x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144) := by
  classical
  have he : Fintype.card {x : RecordLocalSeed // ¬ roleD x ∧ ¬ roleC x} =
      Fintype.card {x : RecordLocalSeed //
        ¬ recordBitCode (recordLocalDTranspose x).1 < 143 ∧
        ¬ recordBitCode (recordLocalCTranspose x).1 < 44500} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl RecordLocalSeed) (fun _ => Iff.rfl)
  rw [he]
  exact record_local_d_c_role_avoid_probability

/-- The exact probability of the residual union event. -/
theorem recordRoleCover_local_frequency [DecidablePred roleD] [DecidablePred roleC] :
    (Fintype.card {x : RecordLocalSeed // roleD x ∨ roleC x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) =
        1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144) := by
  classical
  have he : Fintype.card {x : RecordLocalSeed // roleD x ∨ roleC x} =
      Fintype.card {x : RecordLocalSeed // ¬ (
        ¬ recordBitCode (recordLocalDTranspose x).1 < 143 ∧
        ¬ recordBitCode (recordLocalCTranspose x).1 < 44500)} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl RecordLocalSeed) (fun _ => by
      classical
      simp only [roleD, roleC, Equiv.refl_apply]
      omega)
  rw [he]
  exact record_local_d_c_role_cover_probability

/-- Rewrite the fixed-role probability weight in the exact `p`-parameterization used by the
analytic tail proof. -/
theorem record_role_probability_weight_eq_p {n : ℕ}
    (J K Z R Y : Finset (Fin n)) :
    ((143 : ℝ) / 256) ^ J.card *
        (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ R.card /
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (K ∩ Y).card =
      (rho : ℝ) ^ J.card * (1 - (p : ℝ)) ^ Z.card *
        (p : ℝ) ^ R.card / (p : ℝ) ^ (K ∩ Y).card := by
  have hrho : ((143 : ℝ) / 256) = (rho : ℝ) := by norm_num [rho]
  have ha : ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144) = 1 - (p : ℝ) := by
    norm_num [p, rho, t]
  rw [hrho, ha]
  simp

/-- In the certified parameter tuple, the local witness-avoidance rate is exactly `1-p`. -/
theorem recordRoleAvoid_local_frequency_p [DecidablePred roleD] [DecidablePred roleC] :
    (Fintype.card {x : RecordLocalSeed // ¬ roleD x ∧ ¬ roleC x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = 1 - (p : ℝ) := by
  rw [recordRoleAvoid_local_frequency]
  norm_num [p, rho, t]

/-- The local residual-cover rate is exactly the analytic parameter `p`. -/
theorem recordRoleCover_local_frequency_p [DecidablePred roleD] [DecidablePred roleC] :
    (Fintype.card {x : RecordLocalSeed // roleD x ∨ roleC x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (p : ℝ) := by
  rw [recordRoleCover_local_frequency]
  norm_num [p, rho, t]

/-- The C-role marginal is the exact 44500/262144 threshold frequency. -/
theorem recordRoleC_local_frequency [DecidablePred roleC] :
    (Fintype.card {x : RecordLocalSeed // roleC x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = (44500 : ℝ) / 262144 := by
  classical
  have he : Fintype.card {x : RecordLocalSeed // roleC x} =
      Fintype.card {x : RecordLocalSeed //
        recordBitCode (recordLocalCTranspose x).1 < 44500} := by
    apply Fintype.card_congr
    exact Equiv.subtypeEquiv (Equiv.refl RecordLocalSeed) (fun _ => Iff.rfl)
  rw [he]
  exact record_local_c_threshold_probability

/-- Exact frequency of the per-label constraint, after identifying its role. -/
def recordRoleRate {n : ℕ} (J Z R : Finset (Fin n)) (e : Fin n) : ℝ :=
  if e ∈ J then (143 : ℝ) / 256
  else if e ∈ Z then ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)
  else if e ∈ R.filter (fun e => e ∉ J) then
    1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)
  else 1

theorem recordRoleConstraint_local_frequency {n : ℕ}
    (J Z R : Finset (Fin n)) (e : Fin n)
    [DecidablePred roleD] [DecidablePred roleC]
    [DecidablePred (recordRoleConstraint J Z R e)] :
    (Fintype.card {x : RecordLocalSeed // recordRoleConstraint J Z R e x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = recordRoleRate J Z R e := by
  classical
  have hD := recordRoleD_local_frequency
  have hAvoid := recordRoleAvoid_local_frequency
  have hCover := recordRoleCover_local_frequency
  by_cases hJ : e ∈ J
  · simp only [recordRoleConstraint, recordRoleRate, if_pos hJ]
    exact hD
  · by_cases hZ : e ∈ Z
    · simp only [recordRoleConstraint, recordRoleRate, if_neg hJ, if_pos hZ]
      exact hAvoid
    · by_cases hR : e ∈ R.filter (fun e => e ∉ J)
      · simp only [recordRoleConstraint, recordRoleRate, if_neg hJ, if_neg hZ, if_pos hR]
        exact hCover
      · simp only [recordRoleConstraint, recordRoleRate, if_neg hJ, if_neg hZ, if_neg hR,
          Fintype.card_subtype_true, div_self (by positivity : (Fintype.card RecordLocalSeed : ℝ) ≠ 0)]

/-- The fixed-role product law in the closed form used by the restricted-overlap analysis. -/
theorem recordFairSeed_role_probability_closed (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z R : Finset (Fin n)) (hJZ : Disjoint J Z) (hZR : Disjoint Z R)
    [∀ e, DecidablePred (recordRoleConstraint J Z R e)] :
    (∫ r, if (∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
        ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (R \ J).card := by
  classical
  let P : Fin n → RecordLocalSeed → Prop := fun e x => recordRoleConstraint J Z R e x
  have hp : ∀ e, (Fintype.card {x : RecordLocalSeed // P e x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = recordRoleRate J Z R e := by
    intro e
    exact recordRoleConstraint_local_frequency J Z R e
  have hmain := recordFairSeed_indexed_local_predicate_probability n P
    (fun e => recordRoleRate J Z R e) hp
  change (∫ r, if (∀ e : Fin n, P e ((recordSeedEquiv n r).1 e))
    then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
      ((143 : ℝ) / 256) ^ J.card *
        (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (R \ J).card
  rw [hmain]
  have hfactor (e : Fin n) : recordRoleRate J Z R e =
      (if e ∈ J then (143 : ℝ) / 256 else 1) *
      (if e ∈ Z then ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144) else 1) *
      (if e ∈ (R \ J) then
        1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144) else 1) := by
    by_cases hJ : e ∈ J
    · have hZ : e ∉ Z := by
        intro hz
        exact (Finset.disjoint_left.mp hJZ) hJ hz
      have hRJ : e ∉ (R \ J) := by
        intro hrj
        simp only [Finset.mem_sdiff] at hrj
        exact hrj.2 hJ
      have hfilt : (e ∈ R.filter (fun e => e ∉ J)) ↔ e ∈ (R \ J) := by
        simp [Finset.mem_filter, Finset.mem_sdiff]
      simp [recordRoleRate, hJ, hZ, hRJ, hfilt]
    · by_cases hZ : e ∈ Z
      · have hR : e ∉ R := by
          intro hr
          exact (Finset.disjoint_left.mp hZR) hZ hr
        have hRJ : e ∉ (R \ J) := by
          intro hrj
          simp only [Finset.mem_sdiff] at hrj
          exact hR hrj.1
        have hfilt : (e ∈ R.filter (fun e => e ∉ J)) ↔ e ∈ (R \ J) := by
          simp [Finset.mem_filter, Finset.mem_sdiff]
        simp [recordRoleRate, hJ, hZ, hRJ, hfilt]
      · by_cases hRJ : e ∈ (R \ J)
        · have hfilt : (e ∈ R.filter (fun e => e ∉ J)) ↔ e ∈ (R \ J) := by
            simp [Finset.mem_filter, Finset.mem_sdiff]
          simp [recordRoleRate, hJ, hZ, hRJ, hfilt]
        · have hfilt : (e ∈ R.filter (fun e => e ∉ J)) ↔ e ∈ (R \ J) := by
            simp [Finset.mem_filter, Finset.mem_sdiff]
          simp [recordRoleRate, hJ, hZ, hRJ, hfilt]
  calc
    _ = ∏ e : Fin n,
          (if e ∈ J then (143 : ℝ) / 256 else 1) *
          (if e ∈ Z then ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144) else 1) *
          (if e ∈ (R \ J) then
            1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144) else 1) := by
          apply Finset.prod_congr rfl
          intro e he
          exact hfactor e
    _ = _ := by
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp only [Finset.prod_ite_mem_eq, Finset.prod_const]

/-- The exact fixed-mask probability exposes the correction for generator labels that also
belong to the residual: their `D` event is shared, not paid independently twice. -/
theorem recordFairSeed_role_probability_overlap (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z R : Finset (Fin n)) (hJZ : Disjoint J Z) (hZR : Disjoint Z R)
    [∀ e, DecidablePred (recordRoleConstraint J Z R e)] :
    (∫ r, if (∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
        ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ R.card /
          (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (J ∩ R).card := by
  rw [recordFairSeed_role_probability_closed n J Z R hJZ hZR]
  let p : ℝ := 1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)
  have hp : 0 < p := by norm_num [p]
  have hcard := Finset.card_sdiff_add_card_inter R J
  have hpow : p ^ R.card = p ^ (R \ J).card * p ^ (J ∩ R).card := by
    rw [← hcard, pow_add, Finset.inter_comm]
  change ((143 : ℝ) / 256) ^ J.card *
      (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
      p ^ (R \ J).card =
        ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          p ^ R.card / p ^ (J ∩ R).card
  rw [hpow]
  field_simp [ne_of_gt (pow_pos hp (J ∩ R).card)]

/-- A finite union of fixed seed events is bounded by the sum of their seed probabilities.
The events may depend on the complete decoded seed; no independence is assumed. -/
theorem recordFairSeed_finite_union_bound {ι : Type*} [Fintype ι]
    (n : ℕ) (I : Finset ι) (E : ι → RecordSeed n → Prop)
    [∀ i, DecidablePred (E i)]
    [DecidablePred (fun x : RecordSeed n => ∃ i ∈ I, E i x)] :
    (∫ r, if (∃ i ∈ I, E i (recordSeedEquiv n r)) then (1 : ℝ) else 0
      ∂recordFairSeedMeasure n) ≤
      ∑ i ∈ I, (∫ r, if E i (recordSeedEquiv n r) then (1 : ℝ) else 0
        ∂recordFairSeedMeasure n) := by
  classical
  let k := 53 * n + 27
  have hcard :
      ((Finset.univ.filter (fun b : Fin k → Bool =>
        ∃ i ∈ I, E i (recordSeedEquiv n b))).card : ℝ) ≤
      ∑ i ∈ I, ((Finset.univ.filter (fun b : Fin k → Bool =>
        E i (recordSeedEquiv n b))).card : ℝ) := by
    calc
      _ = ∑ b ∈ Finset.univ, if (∃ i ∈ I, E i (recordSeedEquiv n b)) then (1 : ℝ) else 0 := by
        simp [k, Finset.sum_boole]
      _ ≤ ∑ b ∈ Finset.univ, ∑ i ∈ I,
          if E i (recordSeedEquiv n b) then (1 : ℝ) else 0 := by
        apply Finset.sum_le_sum
        intro b hb
        by_cases he : ∃ i ∈ I, E i (recordSeedEquiv n b)
        · obtain ⟨i, hi, hE⟩ := he
          have hExists : ∃ j ∈ I, E j (recordSeedEquiv n b) := ⟨i, hi, hE⟩
          rw [if_pos hExists]
          let f : ι → ℝ := fun j =>
            if E j (recordSeedEquiv n b) then 1 else 0
          have hsingle := Finset.single_le_sum (f := f)
            (fun j hj => by simp [f]; positivity) hi
          have hfi : f i = 1 := by simp [f, hE]
          change 1 ≤ ∑ j ∈ I, f j
          rw [← hfi]
          exact hsingle
        · simp [he]
      _ = ∑ i ∈ I, ((Finset.univ.filter (fun b : Fin k → Bool =>
          E i (recordSeedEquiv n b))).card : ℝ) := by
        rw [Finset.sum_comm]
        simp [k, Finset.sum_boole]
  have hleft := recordFairSeed_event_probability n
    (fun x => ∃ i ∈ I, E i x)
  have hright : ∀ i ∈ I,
      (∫ r, if E i (recordSeedEquiv n r) then (1 : ℝ) else 0
        ∂recordFairSeedMeasure n) =
      ((Finset.univ.filter (fun b : Fin k → Bool =>
        E i (recordSeedEquiv n b))).card : ℝ) / (2 ^ k : ℝ) := by
    intro i hi
    exact recordFairSeed_event_probability n (E i)
  have hsum :
      (∑ i ∈ I, (∫ r, if E i (recordSeedEquiv n r) then (1 : ℝ) else 0
        ∂recordFairSeedMeasure n)) =
      (∑ i ∈ I, ((Finset.univ.filter (fun b : Fin k → Bool =>
        E i (recordSeedEquiv n b))).card : ℝ)) / (2 ^ k : ℝ) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i hi
    rw [recordFairSeed_event_probability n (E i)]
  rw [hleft, hsum]
  simpa [k] using (div_le_div_iff_of_pos_right
    (by positivity : 0 < (2 ^ k : ℝ))).2 hcard

/-- Refined overlap estimate: when only the subset `K` of the generator labels can meet the
residual, the correction is charged on `K ∩ Y`, not on all of `J ∩ Y`. -/
theorem recordFairSeed_role_probability_overlap_subset_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z R Y K : Finset (Fin n)) (hJZ : Disjoint J Z) (hZR : Disjoint Z R)
    (hJR : J ∩ R ⊆ K ∩ Y)
    [∀ e, DecidablePred (recordRoleConstraint J Z R e)] :
    (∫ r, if (∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
        ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ R.card /
          (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (K ∩ Y).card := by
  let p₀ : ℝ := 1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)
  have hp0 : 0 ≤ p₀ := by norm_num [p₀]
  have hp1 : p₀ ≤ 1 := by norm_num [p₀]
  have hcard : (J ∩ R).card ≤ (K ∩ Y).card := Finset.card_le_card hJR
  have hpow : p₀ ^ (K ∩ Y).card ≤ p₀ ^ (J ∩ R).card :=
    pow_le_pow_of_le_one hp0 hp1 hcard
  calc
    _ = ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          p₀ ^ R.card / p₀ ^ (J ∩ R).card := by
        simpa [p₀] using recordFairSeed_role_probability_overlap n J Z R hJZ hZR
    _ ≤ ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          p₀ ^ R.card / p₀ ^ (K ∩ Y).card := by
        apply div_le_div_of_nonneg_left
        · positivity
        · positivity
        · exact hpow

/-- If the candidate residual is restricted to a tested set `Y`, the exact overlap correction
can be enlarged to the uniform denominator `p^|J∩Y|` used in the tail union bound. -/
theorem recordFairSeed_role_probability_testset_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z R Y : Finset (Fin n)) (hJZ : Disjoint J Z) (hZR : Disjoint Z R)
    (hRY : R ⊆ Y) [∀ e, DecidablePred (recordRoleConstraint J Z R e)] :
    (∫ r, if (∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
        ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ R.card /
          (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (J ∩ Y).card := by
  let p₀ : ℝ := 1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)
  have hp0 : 0 ≤ p₀ := by norm_num [p₀]
  have hp1 : p₀ ≤ 1 := by norm_num [p₀]
  have hsubset : J ∩ R ⊆ J ∩ Y := by
    intro e he
    simp only [Finset.mem_inter] at he ⊢
    exact ⟨he.1, hRY he.2⟩
  have hcard : (J ∩ R).card ≤ (J ∩ Y).card := Finset.card_mono hsubset
  have hpow : p₀ ^ (J ∩ Y).card ≤ p₀ ^ (J ∩ R).card :=
    pow_le_pow_of_le_one hp0 hp1 hcard
  calc
    _ = ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          p₀ ^ R.card / p₀ ^ (J ∩ R).card := by
        simpa [p₀] using recordFairSeed_role_probability_overlap n J Z R hJZ hZR
    _ ≤ ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          p₀ ^ R.card / p₀ ^ (J ∩ Y).card := by
        apply div_le_div_of_nonneg_left
        · positivity
        · positivity
        · exact hpow

/-- Combining the fixed-set overlap law with a finite-family union bound: for a residual family
fixed independently of the focal seed, the probability of any joint generator/witness/residual
constraint is bounded by the sum of the uniform tested-set weights. No claim is made that an
adaptive residual family is independent of the focal seed. -/
theorem recordFairSeed_role_family_union_testset_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z Y : Finset (Fin n)) (F : Finset (Finset (Fin n)))
    (hJZ : Disjoint J Z) (hZR : ∀ R ∈ F, Disjoint Z R)
    (hFY : ∀ R ∈ F, R ⊆ Y)
    [∀ R, ∀ e, DecidablePred (recordRoleConstraint J Z R e)] :
    (∫ r, if (∃ R ∈ F, ∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      ∑ R ∈ F, ((143 : ℝ) / 256) ^ J.card *
        (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ R.card /
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (J ∩ Y).card := by
  classical
  let E : Finset (Fin n) → RecordSeed n → Prop := fun R x =>
    ∀ e : Fin n, recordRoleConstraint J Z R e (x.1 e)
  have hunion := recordFairSeed_finite_union_bound n F E
  calc
    _ ≤ ∑ R ∈ F, (∫ r, if E R (recordSeedEquiv n r) then (1 : ℝ) else 0
          ∂recordFairSeedMeasure n) := by
        simpa [E] using hunion
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro R hR
      exact recordFairSeed_role_probability_testset_bound n J Z R Y hJZ
        (hZR R hR) (hFY R hR)

/-- Adaptive finite union bound for the six-role overlap refinement. The event may select a tuple
as an arbitrary function of the entire seed, but the overlap charge for each tuple is restricted
to its designated set `K`. -/
theorem recordFairSeed_six_role_tuple_union_testset_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n)) (F : Finset (RecordSixRoleTuple n))
    (hJZ : ∀ q ∈ F, Disjoint q.J q.Z)
    (hZR : ∀ q ∈ F, Disjoint q.Z q.R)
    (hJR : ∀ q ∈ F, q.J ∩ q.R ⊆ q.K ∩ Y)
    [∀ q : RecordSixRoleTuple n, ∀ e,
      DecidablePred (recordRoleConstraint q.J q.Z q.R e)]
    [DecidablePred (fun x : RecordSeed n => ∃ q ∈ F, ∀ e : Fin n,
      recordRoleConstraint q.J q.Z q.R e (x.1 e))] :
    (∫ r, if (∃ q ∈ F, ∀ e : Fin n,
        recordRoleConstraint q.J q.Z q.R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      ∑ q ∈ F, ((143 : ℝ) / 256) ^ q.J.card *
        (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ q.Z.card *
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ q.R.card /
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (q.K ∩ Y).card := by
  classical
  let E : RecordSixRoleTuple n → RecordSeed n → Prop := fun q x =>
    ∀ e : Fin n, recordRoleConstraint q.J q.Z q.R e (x.1 e)
  have hunion := recordFairSeed_finite_union_bound n F E
  calc
    _ ≤ ∑ q ∈ F, (∫ r, if E q (recordSeedEquiv n r) then (1 : ℝ) else 0
          ∂recordFairSeedMeasure n) := by
        simpa [E] using hunion
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      simpa only [E] using recordFairSeed_role_probability_overlap_subset_bound n
        q.J q.Z q.R Y q.K (hJZ q hq) (hZR q hq) (hJR q hq)

/-- Finite union bound directly indexed by six-role assignments and their residual candidates.
The structural exclusions leave exactly the two residual-intersecting active roles in the tested
overlap denominator. -/
theorem recordFairSeed_six_role_assignment_union_testset_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (F : Finset ((Fin n → Fin 6) × Finset (Fin n)))
    (hR0 : ∀ q ∈ F, Disjoint (recordSixRoleAssignmentClass q.1 1) q.2)
    (hRminus : ∀ q ∈ F, Disjoint (recordSixRoleAssignmentClass q.1 3) q.2)
    (hRZ : ∀ q ∈ F, Disjoint (recordSixRoleAssignmentClass q.1 5) q.2)
    (hRY : ∀ q ∈ F, q.2 ⊆ Y)
    [DecidablePred (fun x : RecordSeed n => ∃ q ∈ F, ∀ e : Fin n,
      recordRoleConstraint
        (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
          recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
        (recordSixRoleAssignmentClass q.1 5) q.2 e (x.1 e))] :
    (∫ r, if (∃ q ∈ F, ∀ e : Fin n,
        recordRoleConstraint
          (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
          (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      ∑ q ∈ F,
        (rho : ℝ) ^
          (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4).card *
        (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
        (p : ℝ) ^ q.2.card /
        (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 4) ∩ Y).card := by
  classical
  let J : (Fin n → Fin 6) → Finset (Fin n) := fun f =>
    recordSixRoleAssignmentClass f 1 ∪ recordSixRoleAssignmentClass f 2 ∪
      recordSixRoleAssignmentClass f 3 ∪ recordSixRoleAssignmentClass f 4
  let K : (Fin n → Fin 6) → Finset (Fin n) := fun f =>
    recordSixRoleAssignmentClass f 2 ∪ recordSixRoleAssignmentClass f 4
  let Z : (Fin n → Fin 6) → Finset (Fin n) := fun f =>
    recordSixRoleAssignmentClass f 5
  let E : ((Fin n → Fin 6) × Finset (Fin n)) → RecordSeed n → Prop := fun q x =>
    ∀ e : Fin n, recordRoleConstraint (J q.1) (Z q.1) q.2 e (x.1 e)
  have hunion := recordFairSeed_finite_union_bound n F E
  calc
    _ ≤ ∑ q ∈ F, (∫ r, if E q (recordSeedEquiv n r) then (1 : ℝ) else 0
          ∂recordFairSeedMeasure n) := by
        simpa [E, J, Z] using hunion
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      have hJZ : Disjoint (J q.1) (Z q.1) :=
        recordSixRole_generator_witness_disjoint q.1
      have hJR := recordSixRole_overlap_subset q.1 q.2 Y (hR0 q hq)
        (hRminus q hq) (hRY q hq)
      have hprob := recordFairSeed_role_probability_overlap_subset_bound n
        (J q.1) (Z q.1) q.2 Y (K q.1) hJZ
        (by simpa [Z] using hRZ q hq) (by simpa [J, K] using hJR)
      simpa only [record_role_probability_weight_eq_p, E, J, K, Z] using hprob

/-- A fixed finite collection of role triples gives a uniform union bound. The realized triple
may be selected as an arbitrary function of the entire seed: the event is the existential union
of all triples before applying the bound. -/
theorem recordFairSeed_role_tuple_union_testset_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (F : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)))
    (hJZ : ∀ q ∈ F, Disjoint q.1 q.2.1)
    (hZR : ∀ q ∈ F, Disjoint q.2.1 q.2.2)
    (hRY : ∀ q ∈ F, q.2.2 ⊆ Y)
    [∀ q : Finset (Fin n) × Finset (Fin n) × Finset (Fin n), ∀ e,
      DecidablePred (recordRoleConstraint q.1 q.2.1 q.2.2 e)]
    [DecidablePred (fun x : RecordSeed n => ∃ q ∈ F, ∀ e : Fin n,
        recordRoleConstraint q.1 q.2.1 q.2.2 e (x.1 e))] :
    (∫ r, if (∃ q ∈ F, ∀ e : Fin n,
        recordRoleConstraint q.1 q.2.1 q.2.2 e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      ∑ q ∈ F, ((143 : ℝ) / 256) ^ q.1.card *
        (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ q.2.1.card *
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ q.2.2.card /
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (q.1 ∩ Y).card := by
  classical
  let E : (Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) → RecordSeed n → Prop :=
    fun q x => ∀ e : Fin n,
      recordRoleConstraint q.1 q.2.1 q.2.2 e (x.1 e)
  have hunion := recordFairSeed_finite_union_bound n F E
  calc
    _ ≤ ∑ q ∈ F, (∫ r, if E q (recordSeedEquiv n r) then (1 : ℝ) else 0
          ∂recordFairSeedMeasure n) := by
        simpa [E] using hunion
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      simpa only [E] using recordFairSeed_role_probability_testset_bound n q.1 q.2.1 q.2.2 Y
        (hJZ q hq) (hZR q hq) (hRY q hq)

/-- The adaptive union bound while retaining the activation/active split of the generator roles.
The chosen quadruple may depend on the whole seed; the estimate pays for each fixed candidate. -/
theorem recordFairSeed_split_role_tuple_union_testset_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (F : Finset (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)))
    (h01 : ∀ q ∈ F, Disjoint q.1 q.2.1)
    (h0Z : ∀ q ∈ F, Disjoint q.1 q.2.2.1)
    (h1Z : ∀ q ∈ F, Disjoint q.2.1 q.2.2.1)
    (hZR : ∀ q ∈ F, Disjoint q.2.2.1 q.2.2.2)
    (hRY : ∀ q ∈ F, q.2.2.2 ⊆ Y)
    [∀ q : Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n), ∀ e,
      DecidablePred (recordRoleConstraint (q.1 ∪ q.2.1) q.2.2.1 q.2.2.2 e)]
    [DecidablePred (fun x : RecordSeed n => ∃ q ∈ F, ∀ e : Fin n,
      recordRoleConstraint (q.1 ∪ q.2.1) q.2.2.1 q.2.2.2 e (x.1 e))] :
    (∫ r, if (∃ q ∈ F, ∀ e : Fin n,
        recordRoleConstraint (q.1 ∪ q.2.1) q.2.2.1 q.2.2.2 e
          ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      ∑ q ∈ F, ((143 : ℝ) / 256) ^ (q.1.card + q.2.1.card) *
        (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ q.2.2.1.card *
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ q.2.2.2.card /
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ ((q.1 ∪ q.2.1) ∩ Y).card := by
  classical
  let E : (Finset (Fin n) × Finset (Fin n) × Finset (Fin n) × Finset (Fin n)) →
      RecordSeed n → Prop := fun q x => ∀ e : Fin n,
        recordRoleConstraint (q.1 ∪ q.2.1) q.2.2.1 q.2.2.2 e (x.1 e)
  have hunion := recordFairSeed_finite_union_bound n F E
  calc
    _ ≤ ∑ q ∈ F, (∫ r, if E q (recordSeedEquiv n r) then (1 : ℝ) else 0
          ∂recordFairSeedMeasure n) := by
        simpa [E] using hunion
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro q hq
      have hJZ : Disjoint (q.1 ∪ q.2.1) q.2.2.1 := by
        rw [Finset.disjoint_left]
        intro e he hz
        simp only [Finset.mem_union] at he
        rcases he with hj | hj
        · exact (Finset.disjoint_left.mp (h0Z q hq)) hj hz
        · exact (Finset.disjoint_left.mp (h1Z q hq)) hj hz
      have hcard := Finset.card_union_of_disjoint (h01 q hq)
      simpa only [E, hcard] using recordFairSeed_role_probability_testset_bound n
        (q.1 ∪ q.2.1) q.2.2.1 q.2.2.2 Y hJZ (hZR q hq) (hRY q hq)

/-- If every set in a fixed residual family has size at least `d`, monotonicity of the
record residual-cover probability turns the weighted family bound into a single size-tail bound.
The family is fixed before these focal seed bits are exposed. -/
theorem recordFairSeed_role_family_size_tail_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z Y : Finset (Fin n)) (F : Finset (Finset (Fin n))) (d : ℕ)
    (hJZ : Disjoint J Z) (hZR : ∀ R ∈ F, Disjoint Z R)
    (hFY : ∀ R ∈ F, R ⊆ Y) (hd : ∀ R ∈ F, d ≤ R.card)
    [∀ R, ∀ e, DecidablePred (recordRoleConstraint J Z R e)] :
    (∫ r, if (∃ R ∈ F, ∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      (F.card : ℝ) * (((143 : ℝ) / 256) ^ J.card *
        (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ d /
        (1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ (J ∩ Y).card) := by
  let p₀ : ℝ := 1 - ((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)
  have hp0 : 0 ≤ p₀ := by norm_num [p₀]
  have hp1 : p₀ ≤ 1 := by norm_num [p₀]
  have hp : 0 < p₀ := by norm_num [p₀]
  have hnonneg : 0 ≤ ((143 : ℝ) / 256) ^ J.card *
      (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card /
      p₀ ^ (J ∩ Y).card := by positivity
  calc
    _ ≤ ∑ R ∈ F, ((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          p₀ ^ R.card / p₀ ^ (J ∩ Y).card := by
      simpa [p₀] using recordFairSeed_role_family_union_testset_bound n J Z Y F
        hJZ hZR hFY
    _ ≤ ∑ R ∈ F, (((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card /
            p₀ ^ (J ∩ Y).card) * p₀ ^ d := by
      apply Finset.sum_le_sum
      intro R hR
      have hpow : p₀ ^ R.card ≤ p₀ ^ d := pow_le_pow_of_le_one hp0 hp1 (hd R hR)
      have hterm :
          ((143 : ℝ) / 256) ^ J.card *
            (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
            p₀ ^ R.card / p₀ ^ (J ∩ Y).card ≤
          (((143 : ℝ) / 256) ^ J.card *
            (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card /
              p₀ ^ (J ∩ Y).card) * p₀ ^ d := by
        have h := mul_le_mul_of_nonneg_left hpow hnonneg
        have hden : p₀ ^ (J ∩ Y).card ≠ 0 := ne_of_gt (pow_pos hp (J ∩ Y).card)
        field_simp at h ⊢
        nlinarith [h]
      exact hterm
    _ = (F.card : ℝ) * (((143 : ℝ) / 256) ^ J.card *
          (((113 : ℝ) / 256) * ((217644 : ℝ) / 262144)) ^ Z.card *
          p₀ ^ d / p₀ ^ (J ∩ Y).card) := by
      simp [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm]

/-- Under independent local seed blocks, the probability of all generator/witness/residual
role constraints is the product of their local frequencies. `J` and `R` may overlap,
while witnesses are disjoint from each. The local frequency hypotheses are kept explicit;
the geometric argument must establish the relevant roles before this product law applies. -/
theorem recordFairSeed_role_probability (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z R : Finset (Fin n)) (_hJZ : Disjoint J Z) (_hZR : Disjoint Z R)
    [∀ e, DecidablePred (recordRoleConstraint J Z R e)]
    (q : Fin n → ℝ)
    (hq : ∀ e,
      (Fintype.card {x : RecordLocalSeed // recordRoleConstraint J Z R e x} : ℝ) /
        (Fintype.card RecordLocalSeed : ℝ) = q e) :
    (∫ r, if (∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) = ∏ e, q e := by
  classical
  let P : Fin n → RecordLocalSeed → Prop := fun e x => recordRoleConstraint J Z R e x
  have hp : ∀ e, (Fintype.card {x : RecordLocalSeed // P e x} : ℝ) /
      (Fintype.card RecordLocalSeed : ℝ) = q e := by
    intro e
    exact hq e
  have hmain := recordFairSeed_indexed_local_predicate_probability n P q hp
  change (∫ r, if (∀ e : Fin n, P e ((recordSeedEquiv n r).1 e))
    then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) = ∏ e, q e
  exact hmain

/-- For fixed role sets, the exact seed probability is the product of the explicit local
D, avoidance, residual-cover, and unconstrained frequencies. -/
theorem recordFairSeed_role_probability_exact (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (J Z R : Finset (Fin n)) (hJZ : Disjoint J Z) (hZR : Disjoint Z R)
    [∀ e, DecidablePred (recordRoleConstraint J Z R e)] :
    (∫ r, if (∀ e : Fin n,
        recordRoleConstraint J Z R e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) =
        ∏ e, recordRoleRate J Z R e := by
  exact recordFairSeed_role_probability n J Z R hJZ hZR
    (fun e => recordRoleRate J Z R e)
    (fun e => recordRoleConstraint_local_frequency J Z R e)

end
end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
