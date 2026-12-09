/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.RecordRoleProbability
import Submission.TightCorner.RoleTilt

namespace TightCorner

/-- Conditional combination of the adaptive six-role seed union bound with the exact
probability-to-tilt conversion. For every candidate assignment/residual pair, the caller must
supply the resource-slack inequality, active/witness cutoff, and witness-in-tested-set condition.
The theorem is useful only once the matroid path analysis proves those obligations for its actual
candidate family. -/
theorem recordFairSeed_six_role_assignment_union_tilt_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (F : Finset ((Fin n → Fin 6) × Finset (Fin n)))
    (cutoff : (Fin n → Fin 6) → ℝ)
    (hR0 : ∀ q ∈ F, Disjoint (recordSixRoleAssignmentClass q.1 1) q.2)
    (hRminus : ∀ q ∈ F, Disjoint (recordSixRoleAssignmentClass q.1 3) q.2)
    (hRZ : ∀ q ∈ F, Disjoint (recordSixRoleAssignmentClass q.1 5) q.2)
    (hRY : ∀ q ∈ F, q.2 ⊆ Y)
    (h5 : ∀ q ∈ F, recordSixRoleAssignmentClass q.1 5 ⊆ Y)
    (hSlack : ∀ q ∈ F, 0 ≤ (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass q.1 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card)
    (hCutoff : ∀ q ∈ F,
      cutoff q.1 ≤ (recordSixRoleResidualDimension q.1 : ℝ))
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
      (∑ q ∈ F, (v : ℝ) ^ cutoff q.1 *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
  have hseed := recordFairSeed_six_role_assignment_union_testset_bound
    n Y F hR0 hRminus hRZ hRY
  have htilt := recordSixRole_finite_family_probability_tilt_varying_bound
    Y F cutoff h5 hSlack hCutoff
  calc
    _ ≤ _ := hseed
    _ ≤ _ := by simpa only [Real.rpow_natCast] using htilt

/-- Threshold-filtered seed-union form of the six-role tilt theorem. For a nonnegative tail
level, each retained candidate has nonnegative resource slack by construction; the caller only
needs to establish structural disjointness/containment and dimension cutoff for positive-excess
candidates. -/
theorem recordFairSeed_six_role_assignment_union_tilt_bound_filter_excess (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (F : Finset ((Fin n → Fin 6) × Finset (Fin n)))
    (cutoff : (Fin n → Fin 6) → ℝ) (x : ℝ) (hx : 0 ≤ x)
    (hExcluded : ∀ q ∈ F,
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card →
      Disjoint (recordSixRoleAssignmentClass q.1 1 ∪
      recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 5) q.2)
    (hRY : ∀ q ∈ F,
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card → q.2 ⊆ Y)
    (h5 : ∀ q ∈ F,
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card →
      recordSixRoleAssignmentClass q.1 5 ⊆ Y)
    (hCutoff : ∀ q ∈ F,
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card →
      cutoff q.1 ≤ (recordSixRoleResidualDimension q.1 : ℝ))
    [DecidablePred (fun z : RecordSeed n => ∃ q ∈ F.filter (fun q =>
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card), ∀ e : Fin n,
      recordRoleConstraint
        (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
          recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
        (recordSixRoleAssignmentClass q.1 5) q.2 e (z.1 e))] :
    (∫ r, if (∃ q ∈ F.filter (fun q =>
        x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
          (recordSixRoleAssignmentClass q.1 1).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
          (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card), ∀ e : Fin n,
        recordRoleConstraint
          (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
          (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      (p : ℝ) ^ x * (∑ q ∈ F.filter (fun q =>
        x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
          (recordSixRoleAssignmentClass q.1 1).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
          (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card),
        (v : ℝ) ^ cutoff q.1 *
          (∏ e, recordSixRoleChoiceWeight Y
            ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
            ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
            ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
  classical
  let G := F.filter (fun q => x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
    (recordSixRoleAssignmentClass q.1 1).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
    (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
    (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card)
  have hR0' : ∀ q ∈ G, Disjoint (recordSixRoleAssignmentClass q.1 1) q.2 := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact (recordSixRole_exclusions_disjoint q.1 q.2
      (hExcluded q hq'.1 hq'.2)).1
  have hRminus' : ∀ q ∈ G, Disjoint (recordSixRoleAssignmentClass q.1 3) q.2 := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact (recordSixRole_exclusions_disjoint q.1 q.2
      (hExcluded q hq'.1 hq'.2)).2.1
  have hRZ' : ∀ q ∈ G, Disjoint (recordSixRoleAssignmentClass q.1 5) q.2 := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact (recordSixRole_exclusions_disjoint q.1 q.2
      (hExcluded q hq'.1 hq'.2)).2.2
  have hRY' : ∀ q ∈ G, q.2 ⊆ Y := by
    intro q hq
    have hq' := Finset.mem_filter.mp hq
    exact hRY q hq'.1 hq'.2
  have hseed := recordFairSeed_six_role_assignment_union_testset_bound
    n Y G hR0' hRminus' hRZ' hRY'
  have htilt := recordSixRole_finite_family_probability_tilt_varying_bound_filter_excess
    Y F cutoff x hx h5 hCutoff
  calc
    _ ≤ ∑ q ∈ G,
        (rho : ℝ) ^ ((recordSixRoleAssignmentClass q.1 1 ∪
          recordSixRoleAssignmentClass q.1 2 ∪ recordSixRoleAssignmentClass q.1 3 ∪
          recordSixRoleAssignmentClass q.1 4).card : ℝ) *
          (1 - (p : ℝ)) ^ (recordSixRoleAssignmentClass q.1 5).card *
          (p : ℝ) ^ q.2.card /
            (p : ℝ) ^ ((recordSixRoleAssignmentClass q.1 2 ∪
              recordSixRoleAssignmentClass q.1 4) ∩ Y).card := by
      simpa [G] using hseed
    _ ≤ (p : ℝ) ^ x * (∑ q ∈ G, (v : ℝ) ^ cutoff q.1 *
        (∏ e, recordSixRoleChoiceWeight Y
          ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
          ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
          ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (q.1 e))) := by
      simpa [G] using htilt

/-- Flatten assignment-indexed residual families into the finite candidate-pair set used by
`recordFairSeed_six_role_assignment_union_testset_bound`. -/
def recordSixRoleFlatten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) :
    Finset ((ι → Fin 6) × Finset ι) :=
  Finset.univ.biUnion (fun f => (F f).image (fun R => (f, R)))

theorem recordSixRole_sum_flatten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (g : (ι → Fin 6) × Finset ι → ℝ) :
    (∑ q ∈ recordSixRoleFlatten F, g q) =
      ∑ f, ∑ R ∈ F f, g (f, R) := by
  classical
  have hp : ((↑(Finset.univ : Finset (ι → Fin 6)) : Set (ι → Fin 6))).PairwiseDisjoint
      (fun f => (F f).image (fun R => (f, R))) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro f hf f' hf' hnon
    obtain ⟨q, hq⟩ := hnon
    have hqf : q.1 = f := by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hq).1 with ⟨R, hR, heq⟩
      exact (congrArg Prod.fst heq).symm
    have hqf' : q.1 = f' := by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hq).2 with ⟨R, hR, heq⟩
      exact (congrArg Prod.fst heq).symm
    exact hqf.symm.trans hqf'
  change (∑ q ∈ Finset.univ.biUnion (fun f => (F f).image (fun R => (f, R))), g q) = _
  rw [Finset.sum_biUnion hp]
  apply Finset.sum_congr rfl
  intro f hf
  have hinj : Set.InjOn (fun R => (f, R)) ((F f : Finset (Finset ι)) : Set (Finset ι)) := by
    intro R hR R' hR' heq
    exact congrArg Prod.snd heq
  rw [Finset.sum_image hinj]

/-- Conditional end-to-end combination of the six-role seed union estimate, the exact tilt
conversion, and the two-stream affine residual count. This is the local analytic theorem the
matroid argument must instantiate. In particular, the hypotheses quantify over every candidate
assignment and include the unresolved resource-slack and affine-sign representation obligations. -/
theorem recordFairSeed_six_role_affine_event_bound (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (F : (Fin n → Fin 6) → Finset (Finset (Fin n)))
    (hR0 : ∀ f R, R ∈ F f → Disjoint (recordSixRoleAssignmentClass f 1) R)
    (hRminus : ∀ f R, R ∈ F f → Disjoint (recordSixRoleAssignmentClass f 3) R)
    (hRZ : ∀ f R, R ∈ F f → Disjoint (recordSixRoleAssignmentClass f 5) R)
    (hRY : ∀ f R, R ∈ F f → R ⊆ Y)
    (h5 : ∀ f R, R ∈ F f → recordSixRoleAssignmentClass f 5 ⊆ Y)
    (hSlack : ∀ f R, R ∈ F f → 0 ≤ (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass f 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card)
    (vfun : ∀ f : Fin n → Fin 6, Fin 2 × Fin n →
      (Fin (recordSixRoleResidualDimension f) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ f : Fin n → Fin 6, Fin 2 × Fin n → ℝ)
    (hAffine : ∀ f R, R ∈ F f →
      ∃ x : Fin (recordSixRoleResidualDimension f) → ℝ,
        (∀ s i, vfun f (s, i) x + cfun f (s, i) ≠ 0) ∧
        ∀ i, i ∈ R ↔
          (0 < vfun f (0, i) x + cfun f (0, i) ∧
           0 < vfun f (1, i) x + cfun f (1, i)))
    [DecidablePred (fun x : RecordSeed n => ∃ q ∈ recordSixRoleFlatten F, ∀ e : Fin n,
      recordRoleConstraint
        (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
          recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
        (recordSixRoleAssignmentClass q.1 5) q.2 e (x.1 e))] :
    (∫ r, if (∃ q ∈ recordSixRoleFlatten F, ∀ e : Fin n,
        recordRoleConstraint
          (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
          (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      ((1 + (u : ℝ)) ^ (Fintype.card (Fin n) - Y.card) *
        (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) * (1 / (p : ℝ) - 1) +
          (w : ℝ)) ^ Y.card) * (1 + (v : ℝ)) ^ (2 * Y.card) := by
  classical
  let G := recordSixRoleFlatten F
  have hmem (q : (Fin n → Fin 6) × Finset (Fin n)) :
      q ∈ G ↔ q.2 ∈ F q.1 := by
    constructor
    · intro hq
      rcases Finset.mem_biUnion.mp hq with ⟨f, hf, hq'⟩
      rcases Finset.mem_image.mp hq' with ⟨R, hR, heq⟩
      cases heq
      exact hR
    · intro hR
      apply Finset.mem_biUnion.mpr
      refine ⟨q.1, Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨q.2, hR, rfl⟩
  have hR0' : ∀ q ∈ G, Disjoint (recordSixRoleAssignmentClass q.1 1) q.2 := by
    intro q hq
    exact hR0 q.1 q.2 (hmem q |>.mp hq)
  have hRminus' : ∀ q ∈ G, Disjoint (recordSixRoleAssignmentClass q.1 3) q.2 := by
    intro q hq
    exact hRminus q.1 q.2 (hmem q |>.mp hq)
  have hRZ' : ∀ q ∈ G, Disjoint (recordSixRoleAssignmentClass q.1 5) q.2 := by
    intro q hq
    exact hRZ q.1 q.2 (hmem q |>.mp hq)
  have hRY' : ∀ q ∈ G, q.2 ⊆ Y := by
    intro q hq
    exact hRY q.1 q.2 (hmem q |>.mp hq)
  have h5' : ∀ q ∈ G, recordSixRoleAssignmentClass q.1 5 ⊆ Y := by
    intro q hq
    exact h5 q.1 q.2 (hmem q |>.mp hq)
  have hSlack' : ∀ q ∈ G, 0 ≤ (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass q.1 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card := by
    intro q hq
    exact hSlack q.1 q.2 (hmem q |>.mp hq)
  have hcut : ∀ q ∈ G,
      (recordSixRoleResidualDimension q.1 : ℝ) ≤
        (recordSixRoleResidualDimension q.1 : ℝ) := fun _ _ => le_rfl
  have hseed := recordFairSeed_six_role_assignment_union_tilt_bound
    n Y G (fun f => (recordSixRoleResidualDimension f : ℝ))
    hR0' hRminus' hRZ' hRY' h5' hSlack' hcut
  let W : (Fin n → Fin 6) → ℝ := fun f => ∏ e, recordSixRoleChoiceWeight Y
    ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
    ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
    ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hsum :
      (∑ q ∈ G, (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) * W q.1) =
        ∑ f, (v : ℝ) ^ recordSixRoleResidualDimension f *
          (∑ R ∈ F f, W f) := by
    rw [recordSixRole_sum_flatten F
      (fun q => (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) * W q.1)]
    apply Finset.sum_congr rfl
    intro f hf
    have hlocal :
        (∑ R ∈ F f, (v : ℝ) ^ (recordSixRoleResidualDimension f : ℝ) * W f) =
          (v : ℝ) ^ (recordSixRoleResidualDimension f : ℝ) *
            (∑ R ∈ F f, W f) := by
      rw [← Finset.mul_sum]
    simpa only [Real.rpow_natCast] using hlocal
  have haffine := certified_six_role_fin_affine_intersection_tail_bound_on
    Y vfun cfun F hRY hAffine
  calc
    _ ≤ (∑ q ∈ G, (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) * W q.1) := by
      simpa [G, W] using hseed
    _ = _ := hsum
    _ ≤ _ := by simpa [W] using haffine

/-- Tail-probability version of the complete six-role affine event estimate. Filtering first by
positive residual excess supplies slack for the seed tilt, while the dimension-truncated affine
count controls the total weight of the retained witnesses. Structural and containment premises
are needed only on that retained positive-excess subfamily. -/
theorem recordFairSeed_six_role_affine_event_bound_filter_excess (n : ℕ)
    [DecidablePred roleD] [DecidablePred roleC]
    (Y : Finset (Fin n))
    (F : (Fin n → Fin 6) → Finset (Finset (Fin n)))
    (x : ℝ) (hx : 0 ≤ x)
    (hExcluded : ∀ f R, R ∈ F f →
      x < (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card →
      Disjoint (recordSixRoleAssignmentClass f 1 ∪
        recordSixRoleAssignmentClass f 3 ∪ recordSixRoleAssignmentClass f 5) R)
    (hRY : ∀ f R, R ∈ F f →
      x < (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card → R ⊆ Y)
    (h5 : ∀ f R, R ∈ F f →
      x < (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card →
      recordSixRoleAssignmentClass f 5 ⊆ Y)
    (vfun : ∀ f : Fin n → Fin 6, Fin 2 × Fin n →
      (Fin (recordSixRoleResidualDimension f) → ℝ) →ₗ[ℝ] ℝ)
    (cfun : ∀ f : Fin n → Fin 6, Fin 2 × Fin n → ℝ)
    (hAffine : ∀ f R, R ∈ F f →
      x < (R.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass f 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass f 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass f 5).card →
      ∃ y : Fin (recordSixRoleResidualDimension f) → ℝ,
        (∀ s i, vfun f (s, i) y + cfun f (s, i) ≠ 0) ∧
        ∀ i, i ∈ R ↔
          (0 < vfun f (0, i) y + cfun f (0, i) ∧
           0 < vfun f (1, i) y + cfun f (1, i)))
    [DecidablePred (fun z : RecordSeed n => ∃ q ∈ recordSixRoleFlatten F,
      x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
        (recordSixRoleAssignmentClass q.1 1).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
        (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
        (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card ∧
      ∀ e : Fin n, recordRoleConstraint
        (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
          recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
        (recordSixRoleAssignmentClass q.1 5) q.2 e (z.1 e))] :
    (∫ r, if (∃ q ∈ recordSixRoleFlatten F,
        x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
          (recordSixRoleAssignmentClass q.1 1).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
          (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
          (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card ∧
        ∀ e : Fin n, recordRoleConstraint
          (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 2 ∪
            recordSixRoleAssignmentClass q.1 3 ∪ recordSixRoleAssignmentClass q.1 4)
          (recordSixRoleAssignmentClass q.1 5) q.2 e ((recordSeedEquiv n r).1 e))
      then (1 : ℝ) else 0 ∂recordFairSeedMeasure n) ≤
      (p : ℝ) ^ x *
        (((1 + (u : ℝ)) ^ (Fintype.card (Fin n) - Y.card) *
          (1 + (u : ℝ) + (2 / 3 : ℝ) * (u : ℝ) *
            (1 / (p : ℝ) - 1) + (w : ℝ)) ^ Y.card) *
          (1 + (v : ℝ)) ^ (2 * Y.card)) := by
  classical
  let excess : ((Fin n → Fin 6) × Finset (Fin n)) → Prop := fun q =>
    x < (q.2.card : ℝ) - ((mu : ℝ) - 1 / 4) *
      (recordSixRoleAssignmentClass q.1 1).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 2).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 3).card -
      (mu : ℝ) * (recordSixRoleAssignmentClass q.1 4).card -
      (nu : ℝ) * (recordSixRoleAssignmentClass q.1 5).card
  let F' : (Fin n → Fin 6) → Finset (Finset (Fin n)) := fun f =>
    (F f).filter (fun R => excess (f, R))
  let G := recordSixRoleFlatten F
  have hmem (q : (Fin n → Fin 6) × Finset (Fin n)) :
      q ∈ G ↔ q.2 ∈ F q.1 := by
    constructor
    · intro hq
      rcases Finset.mem_biUnion.mp hq with ⟨f, hf, hq'⟩
      rcases Finset.mem_image.mp hq' with ⟨R, hR, heq⟩
      cases heq
      exact hR
    · intro hR
      apply Finset.mem_biUnion.mpr
      refine ⟨q.1, Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨q.2, hR, rfl⟩
  have hmem' (q : (Fin n → Fin 6) × Finset (Fin n)) :
      q ∈ recordSixRoleFlatten F' ↔ q.2 ∈ F' q.1 := by
    constructor
    · intro hq
      rcases Finset.mem_biUnion.mp hq with ⟨f, hf, hq'⟩
      rcases Finset.mem_image.mp hq' with ⟨R, hR, heq⟩
      cases heq
      exact hR
    · intro hR
      apply Finset.mem_biUnion.mpr
      refine ⟨q.1, Finset.mem_univ _, ?_⟩
      apply Finset.mem_image.mpr
      exact ⟨q.2, hR, rfl⟩
  have hfilter : G.filter excess = recordSixRoleFlatten F' := by
    ext q
    rw [Finset.mem_filter, hmem, hmem']
    simp [F', excess, Finset.mem_filter]
  have hExcluded' : ∀ q ∈ G, excess (q.1, q.2) → Disjoint
      (recordSixRoleAssignmentClass q.1 1 ∪ recordSixRoleAssignmentClass q.1 3 ∪
        recordSixRoleAssignmentClass q.1 5) q.2 := by
    intro q hq hex
    exact hExcluded q.1 q.2 (hmem q |>.mp hq) (by simpa [excess] using hex)
  have hRY' : ∀ q ∈ G, excess (q.1, q.2) → q.2 ⊆ Y := by
    intro q hq hex
    exact hRY q.1 q.2 (hmem q |>.mp hq) (by simpa [excess] using hex)
  have h5' : ∀ q ∈ G, excess (q.1, q.2) → recordSixRoleAssignmentClass q.1 5 ⊆ Y := by
    intro q hq hex
    exact h5 q.1 q.2 (hmem q |>.mp hq) (by simpa [excess] using hex)
  have hcut : ∀ q ∈ G, excess (q.1, q.2) →
      (recordSixRoleResidualDimension q.1 : ℝ) ≤
        (recordSixRoleResidualDimension q.1 : ℝ) := by
    intro q _ _
    exact le_rfl
  have hseed := recordFairSeed_six_role_assignment_union_tilt_bound_filter_excess
    n Y G (fun f => (recordSixRoleResidualDimension f : ℝ)) x hx
    hExcluded' hRY' h5' hcut
  let W : (Fin n → Fin 6) → ℝ := fun f => ∏ e, recordSixRoleChoiceWeight Y
    ((rho : ℝ) * (p : ℝ) ^ ((mu : ℝ) - 1 / 4))
    ((rho : ℝ) * (p : ℝ) ^ (mu : ℝ) / (v : ℝ)) (p : ℝ)
    ((1 - (p : ℝ)) * (p : ℝ) ^ (nu : ℝ) / (v : ℝ)) e (f e)
  have hsum :
      (∑ q ∈ G.filter excess,
        (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) * W q.1) =
        ∑ f, (v : ℝ) ^ recordSixRoleResidualDimension f *
          (∑ R ∈ F' f, W f) := by
    rw [hfilter, recordSixRole_sum_flatten F'
      (fun q => (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) * W q.1)]
    apply Finset.sum_congr rfl
    intro f hf
    have hlocal :
        (∑ R ∈ F' f, (v : ℝ) ^ (recordSixRoleResidualDimension f : ℝ) * W f) =
          (v : ℝ) ^ (recordSixRoleResidualDimension f : ℝ) * (∑ R ∈ F' f, W f) := by
      rw [← Finset.mul_sum]
    simpa only [Real.rpow_natCast] using hlocal
  have haffine := certified_six_role_fin_affine_intersection_tail_bound_filter_excess
    Y vfun cfun F x hx hRY hAffine
  calc
    _ ≤ (p : ℝ) ^ x *
        (∑ q ∈ G.filter excess,
          (v : ℝ) ^ (recordSixRoleResidualDimension q.1 : ℝ) * W q.1) := by
      simpa [G, excess, W, Finset.mem_filter, and_assoc] using hseed
    _ = (p : ℝ) ^ x *
        (∑ f, (v : ℝ) ^ recordSixRoleResidualDimension f *
          (∑ R ∈ F' f, W f)) := by rw [hsum]
    _ ≤ _ := by simpa [W, F', excess] using haffine

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
