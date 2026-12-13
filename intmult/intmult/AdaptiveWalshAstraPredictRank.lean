/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshKernelFactorization

/-! The target-span dimension is not an opaque matrix oracle. There is a
pivot at the bias coordinate and one at every non-reference admissible
letter, independently for each block of the one-hot dictionary. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Rank
open OAI.LinearAlgebra.FiniteFourier
open private walshFeatureIndex from AdaptiveWalshRectangleSystem
open scoped Classical
noncomputable section
set_option maxHeartbeats 800000

abbrev Letter (b : ℕ) := Fin b → Bool
variable {m b : ℕ}
abbrev Geo (m b : ℕ) := walshRoutingGeometry m b
abbrev Row (m b : ℕ) := Fin (1 + (2*m) * 2^b) → ZMod 2
abbrev Coord (m b : ℕ) := Fin 1 ⊕ Fin (2*m) × Fin (2^b)

def feature (w : BitLabel (2*m) b) : Row m b :=
  walshRoutingFeature (fun i => walshLetterIndex b (w i))

def allowed (c : Option (Fin b)) (x y : Letter b) : Prop :=
  rightBitRecord c y = rightBitRecord c x ∧ y ≠ x

def measure {L b : ℕ} (c : BitCuts L b) (v : BitLabel L b) : ℕ :=
  1 + ∑ i, Fintype.card {y : Letter b // allowed (c i) (v i) y}

variable (c : BitCuts (2*m) b) (v : BitLabel (2*m) b)

abbrev Index := Option ((i : Fin (2*m)) × {y : Letter b // allowed (c i) (v i) y})

def basis : Index c v → Row m b
  | none => feature v
  | some ⟨i,y⟩ => feature (Function.update v i y.val) - feature v

def pivot : Index c v → Fin (1 + (2*m) * 2^b)
  | none => (walshFeatureIndex (2*m) (2^b)).symm (.inl 0)
  | some ⟨i,y⟩ => (walshFeatureIndex (2*m) (2^b)).symm (.inr (i,walshLetterIndex b y.val))

private theorem dual (x y : Index c v) : basis c v x (pivot c v y) = if x = y then 1 else 0 := by
  cases x with
  | none =>
    cases y with
    | none => simp [basis,pivot,feature,walshRoutingFeature]
    | some z =>
      rcases z with ⟨i,z⟩
      simp [basis,pivot,feature,walshRoutingFeature,Ne.symm z.property.2]
  | some x =>
    rcases x with ⟨i,x⟩
    cases y with
    | none => simp [basis,pivot,feature,walshRoutingFeature]
    | some y =>
      rcases y with ⟨j,y⟩
      by_cases h : j = i
      · subst j
        by_cases e : x = y
        · subst x; simp [basis,pivot,feature,walshRoutingFeature,Ne.symm y.property.2]
        have n : x.val ≠ y.val := fun he => e (Subtype.ext he)
        simp [basis,pivot,feature,walshRoutingFeature,n,Ne.symm y.property.2,e]
      · have n : (⟨i,x⟩ : (i : Fin (2*m)) × {y : Letter b // allowed (c i) (v i) y}) ≠ ⟨j,y⟩ :=
          fun he => h (congrArg Sigma.fst he).symm
        simp [basis,pivot,feature,walshRoutingFeature,Function.update_of_ne h,n]

private theorem independent : LinearIndependent (ZMod 2) (basis c v) := by
  apply Fintype.linearIndependent_iff.mpr
  intro f h y
  have hy := congrFun h (pivot c v y)
  simpa only [Finset.sum_apply,Pi.smul_apply,dual,smul_eq_mul,mul_ite,mul_one,mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ,ite_true,Pi.zero_apply] using hy

private theorem reconstruct (w : BitLabel (2*m) b) :
    feature w = feature v + ∑ i, (feature (Function.update v i (w i)) - feature v) := by
  funext j
  obtain ⟨a,rfl⟩ := (walshFeatureIndex (2*m) (2^b)).symm.surjective j
  cases a with
  | inl a => simp [feature,walshRoutingFeature,Finset.sum_apply]
  | inr a =>
    rcases a with ⟨i,x⟩
    rw [Pi.add_apply,Finset.sum_apply,Finset.sum_eq_single i]
    · simp [feature,walshRoutingFeature]
    · intro k _ h
      simp [feature,walshRoutingFeature,Function.update_of_ne (Ne.symm h)]
    · simp

private theorem span_eq (R : BitRectangle (2*m) b) (hv : v ∈ bitTargets R) :
    Submodule.span (ZMod 2) (feature '' bitTargets R) = Submodule.span (ZMod 2) (Set.range (basis R.1 v)) := by
  have hv' := (Geo m b).target_mem_targetSpan hv
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨w,hw,rfl⟩
    change feature w ∈ _
    rw [reconstruct v w]
    apply Submodule.add_mem
    · exact Submodule.subset_span ⟨none,rfl⟩
    apply Submodule.sum_mem
    intro i _
    by_cases h : w i = v i
    · rw [h,Function.update_eq_self,sub_self]; exact Submodule.zero_mem _
    have a : allowed (R.1 i) (v i) (w i) := ⟨(hw i).symm.trans (hv i),h⟩
    exact Submodule.subset_span ⟨some ⟨i,⟨w i,a⟩⟩,rfl⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    cases x with
    | none => exact hv'
    | some x =>
      rcases x with ⟨i,x,hx⟩
      have hu : Function.update v i x ∈ bitTargets R := by
        intro j
        by_cases h : j = i
        · subst j; rw [Function.update_self]; exact (hv i).trans hx.1.symm
        · rw [Function.update_of_ne h]; exact hv j
      exact Submodule.sub_mem (Submodule.span (ZMod 2) (feature '' bitTargets R)) (Submodule.subset_span ⟨_,hu,rfl⟩) (Submodule.subset_span ⟨_,hv,rfl⟩)

theorem target_rank (R : BitRectangle (2*m) b) (hv : v ∈ bitTargets R) :
    Module.finrank (ZMod 2) ((Geo m b).targetSpan R) = measure R.1 v := by
  change Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (feature '' bitTargets R)) = _
  rw [span_eq v R hv,finrank_span_eq_card (independent R.1 v)]
  simp only [Index,Fintype.card_option,Fintype.card_sigma,measure,add_comm]

theorem orthogonal_rank (R : BitRectangle (2*m) b) (hv : v ∈ bitTargets R) :
    Module.finrank (ZMod 2) (((Geo m b).targetSpan R).orthogonalBilin (Geo m b).form) =
      (Geo m b).D - measure R.1 v := by
  have h := LinearMap.BilinForm.finrank_orthogonal (Geo m b).nondegenerate ((Geo m b).targetSpan R)
  rw [target_rank v R hv,Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at h
  exact h

#print axioms target_rank
#print axioms orthogonal_rank
end
end AdaptiveTape.SharedExecution.AstraPredict.Rank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
