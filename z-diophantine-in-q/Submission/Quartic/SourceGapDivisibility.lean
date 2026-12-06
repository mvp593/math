/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceGap

namespace Quartic
open ZInQ ZInQ.Mult
open SourceComparison SourceReferenceReflection Detector
noncomputable section

/-- The integer polynomial in the three gaps of the Lucas recurrence. -/
def sourceLucasDelta (a t b : ℤ) : ℤ := t^2 - a*(a-2)*t*b + (a-2)^2*b^2 - 1

private theorem Vge_mul_sub_mul {F : Type*} [Field F] {v : AddValuation F (WithTop ℤ)}
    {d : ℤ} {a a' b b' : F} (ha : Vge v 0 a) (hb' : Vge v 0 b')
    (hA : Vge v d (a-a')) (hB : Vge v d (b-b')) : Vge v d (a*b-a'*b') := by
  rw [show a*b-a'*b' = a*(b-b') + (a-a')*b' by ring]
  exact (by simpa only [zero_add] using ha.mul hB : Vge v d (a*(b-b'))).add
    (by simpa only [add_zero] using hA.mul hb')

private theorem Vge_pow_dvd_int {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) (k : ℕ) (j : ℤ)
    (h : Vge (sourcePlace π hπ) (k : ℤ) (j : SourceField)) : (p : ℤ)^k ∣ j := by
  by_cases hj : j = 0
  · simp [hj]
  rw [Vge, ← map_intCast (algebraMap ℚ SourceField),
    sourcePlace_ratCast p hp2 hπ hπp (Int.cast_ne_zero.mpr hj), padicValRat.of_int] at h
  have h' : k ≤ multiplicity p j.natAbs := by exact_mod_cast WithTop.coe_le_coe.mp h
  have hd := (multiplicity_dvd_iff_le (by simpa using hj : j.natAbs ≠ 0)).mpr h'
  exact Int.dvd_natAbs.mp (by exact_mod_cast hd)

private theorem Vge_dvd_rat_num {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) (q : ℚ)
    (h : Vge (sourcePlace π hπ) 1 (ratMap q)) : (p : ℤ) ∣ q.num := by
  by_cases hq : q = 0
  · simp [hq]
  change Vge _ _ ((algebraMap ℚ SourceField) q) at h
  rw [Vge, sourcePlace_ratCast p hp2 hπ hπp hq] at h
  have hv : (1 : ℤ) ≤ padicValRat p q := WithTop.coe_le_coe.mp h
  unfold padicValRat at hv
  have hd : p ∣ q.num.natAbs := dvd_of_one_le_multiplicity (by unfold padicValInt at hv; omega)
  exact Int.dvd_natAbs.mp (by exact_mod_cast hd)

/-- Quantitative detector bounds give an arbitrary requested congruence
order (up to the chart's order-four range) whenever both affine thresholds
are met. -/
theorem sourceContactPrime_gap_congruence_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν d : ℤ) (hd : 0 ≤ d) (hd4 : d ≤ 4)
    (hCthreshold : 8*d ≤ 5*ν+1) (hIthreshold : 8*d ≤ 3*ν+1)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν) :
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧
      (Vge (sourcePlace π hπ) d (L x 0 - (sourceGapIndex h 0 : SourceField)) ∧
        Vge (sourcePlace π hπ) d (inputDifference x)) := by
  obtain ⟨π, hπ, hπp, hdata⟩ :=
    sourceContactPrime_orders_of_oldRows h i p ν hp hν hν₀ hq
  rcases hdata with ⟨⟨hF, hD, hI, hC0, hC1, hC2, hC3, hA, hB⟩,
    ⟨hinputBound, hc0Bound⟩⟩
  let v := sourcePlace π hπ
  have hC0d : Vge v d (comparisonDifference x 0) :=
    sourceTestProduct_c0_order_ge_of_bound v hc0Bound hd hCthreshold
  have hp5 : 5 < p := by rcases hp with hh | hh <;> omega
  have hp7 : p ≠ 7 := by rcases hp with hh | hh <;> omega
  have hf : Vge v 1 (sourceRefF x) := by
    change (1 : WithTop ℤ) ≤ v (sourceRefF x)
    exact (by norm_num : (1 : WithTop ℤ) ≤ 2).trans hF
  have hg : Vge v 1 (sourceConjugate (refTranslatedReciprocal (sourceRefT x) (sourceRefS x) (sourceRefF x))) := hB 0
  have hgap := sourceGapIndex_congruence h hp5 hp7 hπ hπp 0 hd hd4
    hf hg (hA 0) (hB 1) hC0d
  have hinput : Vge v d (inputDifference x) :=
    sourceTestProduct_input_order_ge_of_bound v hinputBound hd hIthreshold
  exact ⟨π, hπ, hπp, ⟨hgap, hinput⟩⟩

/-- For detector orders at least three, the stronger first-factor bound
raises the formal-gap congruence to order two at the same selected place. -/
theorem sourceContactPrime_gap_congruence_order_two_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (hν3 : 3 ≤ ν)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν) :
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧
      (Vge (sourcePlace π hπ) 2 (L x 0 - (sourceGapIndex h 0 : SourceField)) ∧
        Vge (sourcePlace π hπ) 2 (inputDifference x)) := by
  obtain ⟨π, hπ, hπp, hdata⟩ :=
    sourceContactPrime_orders_of_oldRows h i p ν hp hν hν₀ hq
  rcases hdata with ⟨⟨hF, hD, hI, hC0, hC1, hC2, hC3, hA, hB⟩,
    ⟨hinputBound, hc0Bound⟩⟩
  let v := sourcePlace π hπ
  have hC0two : Vge v 2 (comparisonDifference x 0) :=
    sourceTestProduct_c0_order_ge_two v hc0Bound hν3
  have hp5 : 5 < p := by rcases hp with hh | hh <;> omega
  have hp7 : p ≠ 7 := by rcases hp with hh | hh <;> omega
  have hf : Vge v 1 (sourceRefF x) := by
    change (1 : WithTop ℤ) ≤ v (sourceRefF x)
    exact (by norm_num : (1 : WithTop ℤ) ≤ 2).trans hF
  have hg : Vge v 1 (sourceConjugate (refTranslatedReciprocal (sourceRefT x) (sourceRefS x) (sourceRefF x))) := hB 0
  have hgap := sourceGapIndex_congruence h hp5 hp7 hπ hπp 0 (by decide) (by decide)
    hf hg (hA 0) (hB 1) hC0two
  have hinput : Vge v 2 (inputDifference x) :=
    sourceTestProduct_input_order_ge_two v hinputBound hν3
  exact ⟨π, hπ, hπp, ⟨hgap, hinput⟩⟩

/-- When `ν ≥ 3`, the rational gap discrepancy is either zero or has
valuation at least two: both the detector input and the formal gap are
congruent to their limits to order two. -/
theorem sourceContactPrime_gap_difference_zero_or_order_two_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (hν3 : 3 ≤ ν)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν) :
    (sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504) = 0 ∨
      2 ≤ padicValRat p ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)) := by
  obtain ⟨π, hπ, hπp, hgap, hinput⟩ :=
    sourceContactPrime_gap_congruence_order_two_of_oldRows h i p ν hν3 hp hν hν₀ hq
  have hp2 : p ≠ 2 := by rcases hp with hh | hh <;> omega
  let δ : ℚ := (sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)
  have hcast : (algebraMap ℚ SourceField) δ =
      (sourceGapIndex h 0 : SourceField) -
        (algebraMap ℚ SourceField) (51*x 0^2+2504) := by
    simp [δ, map_sub]
  have hdiff : inputDifference x - (L x 0 - (sourceGapIndex h 0 : SourceField)) =
      (algebraMap ℚ SourceField) δ := by
    rw [inputDifference_eq_of_oldRows h, hcast]
    push_cast
    ring
  have hδ : Vge (sourcePlace π hπ) 2 ((algebraMap ℚ SourceField) δ) := by
    rw [← hdiff]
    exact hinput.sub hgap
  by_cases hδ0 : δ = 0
  · exact Or.inl (by simpa [δ] using hδ0)
  · right
    have hδ' := hδ
    rw [Vge, sourcePlace_ratCast p hp2 hπ hπp hδ0] at hδ'
    exact WithTop.coe_le_coe.mp hδ'

/-- For detector order at least eleven, the quantitative bounds give a
fourth-order rational gap congruence, not just order two. -/
theorem sourceContactPrime_gap_difference_zero_or_order_four_of_oldRows
    {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3)
    (p : ℕ) [Fact p.Prime] (ν : ℤ) (hν11 : 11 ≤ ν)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν) :
    (sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504) = 0 ∨
      4 ≤ padicValRat p ((sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)) := by
  obtain ⟨π, hπ, hπp, hgap, hinput⟩ :=
    sourceContactPrime_gap_congruence_of_oldRows h i p ν 4 (by decide) (by decide)
      (by omega) (by omega) hp hν hν₀ hq
  have hp2 : p ≠ 2 := by rcases hp with hh | hh <;> omega
  let δ : ℚ := (sourceGapIndex h 0 : ℚ) - (51*x 0^2+2504)
  have hcast : (algebraMap ℚ SourceField) δ =
      (sourceGapIndex h 0 : SourceField) -
        (algebraMap ℚ SourceField) (51*x 0^2+2504) := by
    simp [δ, map_sub]
  have hdiff : inputDifference x - (L x 0 - (sourceGapIndex h 0 : SourceField)) =
      (algebraMap ℚ SourceField) δ := by
    rw [inputDifference_eq_of_oldRows h, hcast]
    push_cast
    ring
  have hδ : Vge (sourcePlace π hπ) 4 ((algebraMap ℚ SourceField) δ) := by
    rw [← hdiff]
    exact hinput.sub hgap
  by_cases hδ0 : δ = 0
  · exact Or.inl (by simpa [δ] using hδ0)
  · right
    have hδ' := hδ
    rw [Vge, sourcePlace_ratCast p hp2 hπ hπp hδ0] at hδ'
    exact WithTop.coe_le_coe.mp hδ'

/-- A physical contact prime divides the input numerator and its cube
    divides the Lucas discriminant expression, for the same canonical
    indices at every such prime. -/
theorem sourceContactPrime_dvd_of_oldRows {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) (i : Fin 3) (p : ℕ) [Fact p.Prime] (ν : ℤ)
    (hp : 76176 < p ∨ p = 149) (hν : Odd ν) (hν₀ : 0 < ν)
    (hq : padicValRat p (Detector.q x i) = -ν) :
    (p : ℤ) ∣ ((sourceGapIndex h 0 : ℚ) - (51 * x 0 ^ 2 + 2504)).num ∧
    (p : ℤ)^3 ∣ sourceLucasDelta (sourceGapIndex h 1) (sourceGapIndex h 2) (sourceGapIndex h 3) := by
  obtain ⟨π, hπ, hπp, hdata⟩ :=
    sourceContactPrime_orders_of_oldRows h i p ν hp hν hν₀ hq
  rcases hdata with ⟨⟨hF, hD, hI, hC0, hC1, hC2, hC3, hA, hB⟩, hinputBound⟩
  have hp5 : 5 < p := by rcases hp with hp | hp <;> omega
  have hp7 : p ≠ 7 := by rcases hp with hp | hp <;> omega
  let v := sourcePlace π hπ
  have hf : Vge v 1 (sourceRefF x) := (show Vge v 2 (sourceRefF x) from hF).mono (by decide)
  have hg : Vge v 1 (sourceConjugate (refTranslatedReciprocal (sourceRefT x) (sourceRefS x) (sourceRefF x))) := hB 0
  have gap (k : Fin 4) {d : ℤ} (hd : 0 ≤ d) (hd4 : d ≤ 4)
      (hC : Vge v d (comparisonDifference x k)) : Vge v d (L x k - (sourceGapIndex h k : SourceField)) :=
    sourceGapIndex_congruence h hp5 hp7 hπ hπp k hd hd4 hf hg (hA k) (hB k.succ) hC
  have h0 := gap 0 (d := 1) (by decide) (by decide) hC0
  have h1 := gap 1 (d := 3) (by decide) (by decide) hC1
  have h2 := gap 2 (d := 3) (by decide) (by decide) hC2
  have h3 := gap 3 (d := 3) (by decide) (by decide) hC3
  constructor
  · apply Vge_dvd_rat_num (by omega : p ≠ 2) hπ hπp
    have hi : Vge v 1 (inputDifference x) := hI
    rw [inputDifference_eq_of_oldRows h] at hi
    have hj := hi.sub h0
    rw [show L x 0 - ratMap (51 * x 0 ^ 2 + 2504) - (L x 0 - (sourceGapIndex h 0 : SourceField)) =
      (sourceGapIndex h 0 : SourceField) - ratMap (51 * x 0 ^ 2 + 2504) by ring] at hj
    simpa only [ratMap, map_sub, map_intCast] using hj
  · apply Vge_pow_dvd_int (by omega : p ≠ 2) hπ hπp 3
    let n (k : Fin 4) : SourceField := (sourceGapIndex h k : SourceField)
    have hn (k : Fin 4) : Vge v 0 (n k) := ZInQ.Mult.vge_intCast _
    have hi {k : Fin 4} (hk : Vge v 3 (L x k - n k)) : Vge v 0 (L x k) := by
      simpa only [sub_add_cancel] using (hk.mono (show (0 : ℤ) ≤ 3 by decide)).add (hn k)
    have h1' : Vge v 3 ((L x 1 - 2) - (n 1 - 2)) := by
      rwa [show (L x 1 - 2) - (n 1 - 2) = L x 1 - n 1 by ring]
    have h2int : Vge v 0 (2 : SourceField) := by simpa using (ZInQ.Mult.vge_intCast (v := v) 2)
    have hAB := Vge_mul_sub_mul ((hi h1).sub h2int) (hn 3) h1' h3
    have hW : Vge v 0 ((L x 1 - 2) * L x 3) := by
      simpa only [zero_add] using ((hi h1).sub h2int).mul (hi h3)
    have hW' : Vge v 0 ((n 1 - 2) * n 3) := by
      simpa only [zero_add] using ((hn 1).sub h2int).mul (hn 3)
    have hAT := Vge_mul_sub_mul (hi h1) (hn 2) h1 h2
    have hATint : Vge v 0 (L x 1 * L x 2) := by
      simpa only [zero_add] using (hi h1).mul (hi h2)
    have hm := Vge_mul_sub_mul hATint hW' hAT hAB
    have ht := Vge_mul_sub_mul (hi h2) (hn 2) h2 h2
    have hw := Vge_mul_sub_mul hW hW' hAB hAB
    have hpoly := (ht.sub hm).add hw
    have hc : Vge v 3 (centeredLucas x) := hD
    rw [centeredLucas_eq_of_oldRows h] at hc
    have hr := hc.sub hpoly
    convert hr using 1
    push_cast [sourceLucasDelta]
    change n 2 ^ 2 - n 1 * (n 1 - 2) * n 2 * n 3 + (n 1 - 2) ^ 2 * n 3 ^ 2 - 1 = _
    ring

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
