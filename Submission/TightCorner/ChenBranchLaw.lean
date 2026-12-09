/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenMaskLaw
import Submission.TightCorner.BranchRetune

/-! Separate the phase and branch coins from the two disjoint blocks that
  control the main and maximum rules. -/
namespace TightCorner
open Finset OAI.MatroidProphet

abbrev ChenMainDraw (n : ℕ) := (Fin n → Fin 2 → Bool) × ((Fin n → Fin 8 → Bool) ×
  ((Fin n → Fin 18 → Bool) × ((Fin n → Fin 18 → Bool) × Bool)))

abbrev ChenPhaseLayout (n : ℕ) := Fin phases × ((Fin 10 → Bool) × (ChenMainDraw n × (Fin n → Bool)))

noncomputable def chenPhaseLayout (n : ℕ) : ChenPhaseLayout n ≃ RecordSeed n where
  toFun x := chenBlockEquiv n (x.2.2.1.1, x.2.2.1.2.1, x.2.2.1.2.2.1,
    x.2.2.1.2.2.2.1, x.2.2.1.2.2.2.2, x.2.2.2,
    (recordBitCodeEquiv 16).symm x.1, x.2.1)
  invFun r := (recordBitCodeEquiv 16 r.2.1, r.2.2.1,
    (recordHBits r, recordDBits r, recordCBits r, recordTBits r, recordParityBit r), recordMaxBit r)
  left_inv := by
    rintro ⟨q, v, ⟨H, D, C, T, p⟩, m⟩
    change Fin (2 ^ 16) at q
    change (recordBitCodeEquiv 16 ((recordBitCodeEquiv 16).symm q), v, (H, D, C, T, p), m) = _
    rw [Equiv.apply_symm_apply]
    rfl
  right_inv := by
    intro r
    change chenBlockEquiv n (recordHBits r, recordDBits r, recordCBits r, recordTBits r,
      recordParityBit r, recordMaxBit r, (recordBitCodeEquiv 16).symm (recordBitCodeEquiv 16 r.2.1), r.2.2.1) = r
    rw [Equiv.symm_apply_apply]
    exact (chenBlockEquiv n).apply_symm_apply r

noncomputable def phaseIndex {n : ℕ} (r : RecordSeed n) : Fin phases := recordBitCodeEquiv 16 r.2.1

def mainDraw {n : ℕ} (r : RecordSeed n) : ChenMainDraw n :=
  (recordHBits r, recordDBits r, recordCBits r, recordTBits r, recordParityBit r)

theorem recordHMask_local {n : ℕ} (r : RecordSeed n) :
    recordHMask r = localMask (fun _ b => b 0 = false ∨ b 1 = false) (recordHBits r) := by
  unfold recordHMask localMask
  exact filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)

theorem recordDMask_local {n : ℕ} (r : RecordSeed n) :
    recordDMask r = localMask (fun _ b => recordBitCode b < 93) (recordDBits r) := by
  unfold recordDMask localMask
  exact filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)

theorem recordCMask_local {n : ℕ} (r : RecordSeed n) :
    recordCMask r = localMask (fun _ b => recordBitCode b < 23) (recordCBits r) := by
  unfold recordCMask localMask
  exact filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)

theorem recordTMask_local {n : ℕ} (r : RecordSeed n) :
    recordTMask r = localMask (fun _ b => recordBitCode b < 23) (recordTBits r) := by
  unfold recordTMask localMask
  exact filter_eq_of_iff univ _ _ _ _ (fun _ => Iff.rfl)

private theorem uniformAverage_branch (a b : ℝ) :
    uniformAverage (fun v : Fin 10 → Bool => if recordBitCode v < improvedBranchCut then a else b) =
      (1 - (improvedBranchProb : ℝ)) * b + (improvedBranchProb : ℝ) * a := by
  classical
  let P := fun v : Fin 10 → Bool => recordBitCode v < improvedBranchCut
  have hP : (univ.filter P).card = 1 := recordBitCode_lt_card 10 improvedBranchCut (by norm_num [improvedBranchCut])
  have hN := card_filter_add_card_filter_not (s := (univ : Finset (Fin 10 → Bool))) P
  rw [hP] at hN
  have hCard : Fintype.card (Fin 10 → Bool) = 2 ^ 10 := by simp
  rw [card_univ, hCard] at hN
  have hN' : (univ.filter (fun v => ¬ P v)).card = 1023 := by omega
  change uniformAverage (fun v => if P v then a else b) = _
  rw [uniformAverage, sum_ite, sum_const, sum_const, hP, hN', hCard]
  norm_num [nsmul_eq_mul, improvedBranchProb, improvedBranchCut] <;> ring

private theorem uniformAverage_branch_weighted (q : Fin phases) (a b : ℝ) :
    uniformAverage (fun v : Fin 10 → Bool =>
      if (q.val < branchPhaseCut ∧ recordBitCode v < improvedBranchCut) then a else b) =
      (pbQ branchPhaseCut improvedBranchProb q : ℝ) * a + (1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * b := by
  classical
  by_cases hq : q.val < branchPhaseCut
  · have hpb : pbQ branchPhaseCut improvedBranchProb q = improvedBranchProb := by
      unfold pbQ; rw [if_pos hq]
    rw [hpb]
    have h := uniformAverage_branch a b
    have heq : (fun v : Fin 10 → Bool =>
        if (q.val < branchPhaseCut ∧ recordBitCode v < improvedBranchCut) then a else b) =
        (fun v : Fin 10 → Bool => if recordBitCode v < improvedBranchCut then a else b) := by
      funext v
      by_cases hv : recordBitCode v < improvedBranchCut <;> simp [hv, hq]
    rw [heq, h]
    ring
  · have hpb : pbQ branchPhaseCut improvedBranchProb q = 0 := by
      unfold pbQ; rw [if_neg hq]
    rw [hpb]
    have hne : ∀ v : Fin 10 → Bool, ¬ (q.val < branchPhaseCut ∧ recordBitCode v < improvedBranchCut) := by
      intro v hv; exact hq hv.1
    rw [show (fun v : Fin 10 → Bool =>
      if (q.val < branchPhaseCut ∧ recordBitCode v < improvedBranchCut) then a else b) =
      (fun _ => b) from funext fun v => if_neg (hne v)]
    simp [uniformAverage_const]

/-- At a fixed phase, the branch and the two local random inputs are independent.
The branch probability is phase-dependent (active on the first `branchPhaseCut`
phases). No independence is assumed of an arrival permutation. -/
theorem record_branch_average {n : ℕ}
    (main : Fin phases → ChenMainDraw n → ℝ) (maximum : Fin phases → (Fin n → Bool) → ℝ) :
    uniformAverage (fun r : RecordSeed n =>
      if improvedBranch r then maximum (phaseIndex r) (recordMaxBit r)
        else main (phaseIndex r) (mainDraw r)) =
      (∑ q : Fin phases, ((pbQ branchPhaseCut improvedBranchProb q : ℝ) *
          uniformAverage (maximum q) +
        (1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) *
          uniformAverage (main q))) / (phases : ℝ) := by
  rw [← uniformAverage_congr_equiv (chenPhaseLayout n)]
  have hbranch (x : ChenPhaseLayout n) : improvedBranch (chenPhaseLayout n x) =
      decide (x.1.val < branchPhaseCut ∧ recordBitCode x.2.1 < improvedBranchCut) := by
    have hphasecode : recordPhaseCode (chenPhaseLayout n x) = x.1.val := by
      simp only [recordPhaseCode, chenPhaseLayout, phaseIndex]
      have h := (recordBitCodeEquiv 16).apply_symm_apply x.1
      simp only [recordBitCode] at *
      rw [← h]
      rfl
    simp only [improvedBranch, hphasecode]
    rfl
  have hphase (x : ChenPhaseLayout n) : phaseIndex (chenPhaseLayout n x) = x.1 :=
    (recordBitCodeEquiv 16).apply_symm_apply _
  change uniformAverage (fun x : ChenPhaseLayout n =>
    if improvedBranch (chenPhaseLayout n x) then maximum (phaseIndex (chenPhaseLayout n x)) x.2.2.2
      else main (phaseIndex (chenPhaseLayout n x)) x.2.2.1) = _
  simp only [hbranch, hphase, decide_eq_true_eq]
  rw [uniformAverage_prod_left']
  have hnorm (f : Fin phases → ℝ) : uniformAverage f = (∑ q, f q) / (phases : ℝ) := by
    rw [uniformAverage, Fintype.card_fin]
  rw [← hnorm (fun q => (pbQ branchPhaseCut improvedBranchProb q : ℝ) *
          uniformAverage (maximum q) +
        (1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) *
          uniformAverage (main q))]
  apply congrArg (uniformAverage (A := Fin phases))
  funext q
  rw [uniformAverage_prod_left']
  calc
    _ = uniformAverage (fun v : Fin 10 → Bool =>
        if (q.val < branchPhaseCut ∧ recordBitCode v < improvedBranchCut) then
          uniformAverage (maximum q) else uniformAverage (main q)) := by
      apply congrArg (fun f => uniformAverage f)
      funext v
      dsimp only
      by_cases hv : recordBitCode v < improvedBranchCut
      · by_cases hq : q.val < branchPhaseCut
        · simp only [hq, hv, and_self, if_true]
          rw [uniformAverage_prod_left (fun _ : ChenMainDraw n => maximum q), uniformAverage_const]
        · have hne : ¬ (q.val < branchPhaseCut ∧ recordBitCode v < improvedBranchCut) := by
            intro h; exact hq h.1
          simp only [hq, false_and, if_false]
          rw [uniformAverage_prod_left (fun x : ChenMainDraw n => fun _ : Fin n → Bool => main q x)]
          simp only [uniformAverage_const]
      · have hne : ¬ (q.val < branchPhaseCut ∧ recordBitCode v < improvedBranchCut) := by
          intro h; exact hv h.2
        simp only [hv, and_false, if_false]
        rw [uniformAverage_prod_left (fun x : ChenMainDraw n => fun _ : Fin n → Bool => main q x)]
        simp only [uniformAverage_const]
    _ = _ := uniformAverage_branch_weighted q _ _

/-- Marginal of the main draw, as a direct consequence of the same bijection. -/
theorem uniformAverage_mainDraw {n : ℕ} (f : ChenMainDraw n → ℝ) :
    uniformAverage (fun r : RecordSeed n => f (mainDraw r)) = uniformAverage f := by
  letI : Nonempty (Fin phases) := ⟨⟨0, by norm_num [phases]⟩⟩
  rw [← uniformAverage_congr_equiv (chenPhaseLayout n)]
  change uniformAverage (fun x : ChenPhaseLayout n => f x.2.2.1) = _
  rw [uniformAverage_prod_left']
  have he (q : Fin phases) : uniformAverage (fun x : (Fin 10 → Bool) × (ChenMainDraw n × (Fin n → Bool)) =>
      f x.2.1) = uniformAverage f := by
    rw [uniformAverage_prod_left (fun _ : Fin 10 → Bool =>
      fun x : ChenMainDraw n × (Fin n → Bool) => f x.1), uniformAverage_const]
    rw [uniformAverage_prod_left (fun x : ChenMainDraw n => fun _ : Fin n → Bool => f x)]
    simp only [uniformAverage_const]
  change uniformAverage (fun q : Fin phases => _) = _
  rw [show (fun _ : Fin phases => uniformAverage (fun x : (Fin 10 → Bool) × (ChenMainDraw n × (Fin n → Bool)) =>
    f x.2.1)) = (fun _ => uniformAverage f) from funext he, uniformAverage_const]

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
