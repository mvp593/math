/-
Copyright (c) 2026 Anthropic, PBC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0
-/
import Submission.PublicKnausgard.Part46
section Src_Distinct67_Detector_Taper
open MeasureTheory Filter
open scoped BigOperators
noncomputable section
namespace Distinct67

theorem Ptilde_add_taper (P Q : Polynomial ℝ) (θ u : ℝ) :
    Ptilde (P + Q) θ u = Ptilde P θ u + Ptilde Q θ u := by
  unfold Ptilde
  split_ifs with h
  · simp
  · simp

theorem Ptilde_smul_taper (c : ℝ) (P : Polynomial ℝ) (θ u : ℝ) :
    Ptilde (c • P) θ u = c * Ptilde P θ u := by
  unfold Ptilde
  split_ifs with h
  · simp
  · simp

theorem Dd_add_taper {P Q : Polynomial ℝ} {θ : ℝ} (hθ : 0 < θ) (d : ℕ) (u : Fin d → ℝ) :
    Dd (P + Q) θ d u = Dd P θ d u + Dd Q θ d u := by
  have hPt : ∀ t, Ptilde (P + Q) θ t = Ptilde P θ t + Ptilde Q θ t :=
    fun t => Ptilde_add_taper P Q θ t
  have hInt : ∀ a : ℝ, (∫ t in Set.Ioi a, Ptilde (P + Q) θ t) =
      (∫ t in Set.Ioi a, Ptilde P θ t) + (∫ t in Set.Ioi a, Ptilde Q θ t) := by
    intro a
    rw [← integral_add (Ptilde_integrable P hθ).integrableOn
      (Ptilde_integrable Q hθ).integrableOn]
    exact integral_congr_ae (Filter.Eventually.of_forall hPt)
  unfold Dd
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hPt, hInt]
  ring

theorem Dd_smul_taper (c : ℝ) (P : Polynomial ℝ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) :
    Dd (c • P) θ d u = c * Dd P θ d u := by
  have hPt : ∀ t, Ptilde (c • P) θ t = c * Ptilde P θ t :=
    fun t => Ptilde_smul_taper c P θ t
  have hInt : ∀ a : ℝ, (∫ t in Set.Ioi a, Ptilde (c • P) θ t) =
      c * (∫ t in Set.Ioi a, Ptilde P θ t) := by
    intro a
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall hPt)
  unfold Dd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [hPt, hInt]
  ring

theorem Delta_add_taper {P Q : Polynomial ℝ} (hP : P.eval 0 = 0) (hQ : Q.eval 0 = 0)
    {θ : ℝ} (hθ : 0 < θ) {ψ : ℝ} (hψ : 0 < ψ) {K : Kern} (hK : K.Regular) :
    Delta (P + Q) θ ψ K = Delta P θ ψ K + Delta Q θ ψ K := by
  unfold Delta
  rw [← (summable_Delta_term P θ ψ hK).tsum_add (summable_Delta_term Q θ ψ hK)]
  congr 1
  ext r
  rw [← mul_add, ← integral_add (integrableOn_dilate_mul_Dd hP hθ hψ hK r)
    (integrableOn_dilate_mul_Dd hQ hθ hψ hK r)]
  congr 2
  ext u
  rw [Dd_add_taper hθ]
  ring

theorem Delta_smul_taper (c : ℝ) (P : Polynomial ℝ) (θ ψ : ℝ) (K : Kern) :
    Delta (c • P) θ ψ K = c * Delta P θ ψ K := by
  unfold Delta
  rw [← tsum_mul_left]
  congr 1
  ext r
  have e : ∀ u : Fin r → ℝ, (K.dilate ψ).f r u * Dd (c • P) θ r u =
      c * ((K.dilate ψ).f r u * Dd P θ r u) := fun u => by
    rw [Dd_smul_taper]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul]
  ring

theorem Delta_sum_taper {ι : Type*} (s : Finset ι) (a : ι → ℝ) (Q : ι → Polynomial ℝ)
    {θ ψ : ℝ} (hθ : 0 < θ) (hψ : 0 < ψ) {K : Kern} (hK : K.Regular)
    (hQ : ∀ i ∈ s, (Q i).eval 0 = 0) :
    Delta (∑ i ∈ s, a i • Q i) θ ψ K = ∑ i ∈ s, a i * Delta (Q i) θ ψ K := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Delta_smul_taper (0 : ℝ) (0 : Polynomial ℝ) θ ψ K
  | insert b S hb ih =>
    have hS : ∀ i ∈ S, (Q i).eval 0 = 0 := fun i hi => hQ i (Finset.mem_insert_of_mem hi)
    have hb0 : (Q b).eval 0 = 0 := hQ b (Finset.mem_insert_self b S)
    have hb' : (a b • Q b).eval 0 = 0 := by simp [hb0]
    have hsum0 : (∑ i ∈ S, a i • Q i).eval 0 = 0 := by
      rw [Polynomial.eval_finsetSum]
      exact Finset.sum_eq_zero fun i hi => by simp [hS i hi]
    rw [Finset.sum_insert hb, Finset.sum_insert hb,
      Delta_add_taper hb' hsum0 hθ hψ hK, Delta_smul_taper, ih hS]

end Distinct67
end
end Src_Distinct67_Detector_Taper

#print axioms Distinct67.Delta_add_taper
#print axioms Distinct67.Delta_sum_taper
