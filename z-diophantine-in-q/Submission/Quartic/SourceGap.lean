/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorOrders
import Quartic.SourceLocalRatio
import Quartic.SourceLocalRatioOrder
import Quartic.SourceRatioCoordinates

namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve.Affine
open SourceComparison SourceReferenceReflection Detector
noncomputable section

private theorem sourcePlace_two_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) : sourcePlace π hπ 2 = 0 := by
  change vP π hπ (sourceFieldEquiv.symm 2) = 0
  rw [map_ofNat, vP_apply hπ (show (2 : K0) ≠ 0 by norm_num)]
  have hn : ¬ p ∣ 2 := fun hd => hp2
    ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)
  exact_mod_cast vp_natCast_of_not_dvd hπ hπp hn

private theorem val_eq_zero_or_Vge_one {F : Type*} [Field F]
    {v : AddValuation F (WithTop ℤ)} {a : F} (ha : Vge v 0 a) :
    v a = 0 ∨ Vge v 1 a := by
  by_cases h : a = 0
  · exact Or.inr (h ▸ Vge.zero 1)
  obtain ⟨m, hm⟩ := val_eq_coe (v := v) h
  have hm₀ := (vge_iff_of_eq hm).mp ha
  by_cases he : m = 0
  · exact Or.inl (by simpa [he] using hm)
  · exact Or.inr ((vge_iff_of_eq hm).mpr (by omega))

private theorem logRatio_integral_or {F : Type*} [Field F] [CharZero F]
    {v : AddValuation F (WithTop ℤ)} (hv : v 2 = 0) (m u n : ℤ) :
    Vge v 0 (((2*u : ℤ) : F) / (m : F)) ∨
      Vge v 0 (((2*(u-n) : ℤ) : F) / ((m-2 : ℤ) : F)) := by
  rcases val_eq_zero_or_Vge_one (vge_intCast (v := v) m) with hm | hm
  · exact Or.inl ((ZInQ.Mult.vge_intCast (2*u)).div_unit hm)
  rcases val_eq_zero_or_Vge_one (vge_intCast (v := v) (m-2)) with hm' | hm'
  · exact Or.inr ((ZInQ.Mult.vge_intCast (2*(u-n))).div_unit hm')
  have h2 := hm.sub hm'
  push_cast at h2
  rw [show (m : F) - ((m : F) - 2) = 2 by ring, Vge, hv] at h2
  have : (1 : ℤ) ≤ 0 := WithTop.coe_le_coe.mp h2
  omega

private theorem sourceConjugate_intRatio (m u : ℤ) :
    sourceConjugate ((u : SourceField) / (m : SourceField)) = u / m := by
  simp only [map_div₀, map_intCast]

private theorem sourceRef_nontorsion_of_order {v : AddValuation SourceField (WithTop ℤ)}
    (hD : 0 ≤ v sourceD) {f S : SourceField} (hf : f ≠ 0)
    (h : Equation sourceCurve f⁻¹ (S/f)) (hv : Vge v 1 f) :
    S ≠ 0 ∧ (2 : ℤ) • (Point.mk h : Point sourceCurve) ≠ 0 := by
  have hA : 0 ≤ v (-sourceD) := by simpa using hD
  let hns := (equation_iff_nonsingular (W := sourceCurve)).mp h
  have hformal : (Point.some f⁻¹ (S/f) hns : Point sourceCurve) ∈ W1 v (-sourceD) := by
    apply mem_W1_of_reciprocal_order
    · exact Or.inr (by change 1 / f⁻¹ ≠ 0; simp [hf])
    · change Vge v 1 (1 / f⁻¹)
      simpa using hv
  have hx := (some_mem_W1_iff v (A := -sourceD) hns).mp hformal
  obtain ⟨_, _, _, _, hy, _, _, _⟩ := formal_val_x_y (v := v) hA hns hx
  refine ⟨fun hs => hy (by simp [hs]), ?_⟩
  intro he
  rw [two_zsmul] at he
  exact hy ((sourceCurve_affine_double_zero_iff hns).mp he)

/-- The indexed gap attached to the `k`th base chart, independent of the
selected local prime. -/
def sourceGapIndex {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (k : Fin 4) : ℤ :=
  (sourceBasicChart_valid c x h k).point_existsUnique_index.exists.choose

theorem sourceGapIndex_spec {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (k : Fin 4) :
    (sourceBasicChart_valid c x h k).point = sourceGapIndex h k • sourcePoint ∧ sourceGapIndex h k ≠ 0 :=
  (sourceBasicChart_valid c x h k).point_existsUnique_index.exists.choose_spec

/-- The v21 comparison congruence at the chosen place, with no assumption
that either plain ratio is integral. Both reference points are made
nontorsion by their own local formal-abscissa bound. -/
theorem sourceGapIndex_congruence {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    {p : ℕ} [Fact p.Prime] (hp : 5 < p) (hp7 : p ≠ 7) {π : Zs} (hπ : Prime π)
    (hπp : π ∣ (p : Zs)) (k : Fin 4) {d : ℤ} (hd : 0 ≤ d) (hd4 : d ≤ 4)
    (hfP : Vge (sourcePlace π hπ) 1 (sourceRefF x))
    (hgP : Vge (sourcePlace π hπ) 1 (sourceConjugate (refTranslatedReciprocal (sourceRefT x) (sourceRefS x) (sourceRefF x))))
    (hUP : Vge (sourcePlace π hπ) 1 (primaryReciprocal x k))
    (hVP : Vge (sourcePlace π hπ) 1 (sourceConjugate (alternateReciprocal x k)))
    (hC : Vge (sourcePlace π hπ) d (comparisonDifference x k)) :
    Vge (sourcePlace π hπ) d (L x k - (sourceGapIndex h k : SourceField)) := by
  classical
  let v := sourcePlace π hπ
  let v' := sourcePlace (star π) (prime_star hπ)
  have hπp' := star_dvd_natCast hπp
  have hD : 0 ≤ v sourceD := (sourcePlace_D_eq_zero p hπ hπp hp7).ge
  have hD' : 0 ≤ v' sourceD := (sourcePlace_D_eq_zero p (prime_star hπ) hπp' hp7).ge
  have vol {e : ℤ} (a : SourceField) : Vge v e (sourceConjugate a) ↔ Vge v' e a := by
    unfold Vge v v'
    rw [sourcePlace_conjugate hπ]
  obtain ⟨hf, hg, hHeq, hJeq, ht, _⟩ := sourceReferenceRows_translate c x h
  let H : Point sourceCurve := Point.mk hHeq
  let J : Point sourceCurve := Point.mk hJeq
  have hH := source_ref_chart_coordinates hf hHeq
  have hJ := source_ref_chart_coordinates hg hJeq
  obtain ⟨hS, h2H₀⟩ := sourceRef_nontorsion_of_order hD hf hHeq hfP
  obtain ⟨hT, h2J₀⟩ := sourceRef_nontorsion_of_order hD' hg hJeq ((vol _).mp hgP)
  let m := sourcePointIndex sourceIndexAndHeightPremises_proved H
  have h2H : (2 : ℤ) • H = m • sourcePoint := sourcePointIndex_spec _ H
  have h2J : (2 : ℤ) • J = (m-2) • sourcePoint := calc
    (2 : ℤ) • J = (2 : ℤ) • (H-sourcePoint) := congrArg (fun P : Point sourceCurve => (2 : ℤ) • P) ht
    _ = (2 : ℤ) • H - (2 : ℤ) • sourcePoint := zsmul_sub H sourcePoint 2
    _ = (m-2) • sourcePoint := by rw [h2H]; exact (sub_zsmul sourcePoint m 2).symm
  have hm : m ≠ 0 := fun hm => h2H₀ (h2H.trans (by simp [hm]))
  have hm' : m - 2 ≠ 0 := fun hm => h2J₀ (h2J.trans (by simp [hm]))
  let n := sourceGapIndex h k
  let a := (sourceBasicChart x k).H
  let e := (reciprocal_of_oldRows c x h k).1
  let U := reciprocalPoint (V x k / a) (I x k / a) e.first
  let V' := reciprocalPoint (Q x k / a) (K x k / a) e.second
  obtain ⟨u, n', hu, hn', _, hv'⟩ := indices_of_oldRows c x h k
  have hn : n' = n := sourcePoint_zsmul_injective (hn'.symm.trans (sourceGapIndex_spec h k).1)
  rw [hn] at hv'
  have hU : U = u • sourcePoint := hu
  have hV' : V' = (u - n) • sourcePoint := hv'
  have hwU : wCoord U = primaryReciprocal x k := wCoord_reciprocalPoint _ _ _
  have hwV' : wCoord V' = alternateReciprocal x k := wCoord_reciprocalPoint _ _ _
  have ha := (sourceBasicChart_valid c x h k).h_ne_zero
  have hrows := (reciprocal_of_oldRows c x h k).2
  have hL : zCoord U / zCoord H = L x k :=
    (source_ratio_coordinates hf hS ha hHeq e.first).trans hrows.2.2.2.1.symm
  have hL' : zCoord V' / zCoord J = LP x k :=
    (source_ratio_coordinates hg hT ha hJeq e.second).trans hrows.2.2.2.2.symm
  have hNH : wCoord H ≠ 0 := by rw [hH.1]; exact hf
  have hNJ : wCoord J ≠ 0 := by rw [hJ.1]; exact hg
  obtain ⟨r, δ, hr, hδ, he⟩ := sourcePlainRatio_of_relation_error_order hp hπ hπp hD hNH
    (reciprocalPoint_zero_or_wCoord_ne _ _ _) (by rw [hH.1]; exact hfP) (by rw [hwU]; exact hUP)
    hm (source_index_relation h2H hU)
  obtain ⟨r', δ', hr', hδ', he'⟩ := sourcePlainRatio_of_relation_error_order hp (prime_star hπ) hπp' hD' hNJ
    (reciprocalPoint_zero_or_wCoord_ne _ _ _) (by rw [hJ.1]; exact (vol _).mp hgP)
    (by rw [hwV']; exact (vol _).mp hVP) hm' (source_index_relation h2J hV')
  rw [hL] at he
  rw [hL'] at he'
  have he'' := congrArg sourceConjugate he'
  simp only [map_mul, map_add, map_one, sourceConjugate_intRatio] at he''
  have hC' : Vge v d (L x k - sourceConjugate (LP x k)) := by
    simpa only [LP, sourceConjugate_pair, comparisonDifference] using hC
  have hv2 : v 2 = 0 := sourcePlace_two_eq_zero (by omega : p ≠ 2) hπ hπp
  have hh : Vge v 0 ((m : SourceField) / 2) := (ZInQ.Mult.vge_intCast m).div_unit hv2
  have hdk : d ≤ min r r' := le_min (le_trans hd4 hr) (le_trans hd4 hr')
  refine sourceLogRatio_gap_of_two_orders hd (by omega) (by omega) hdk
    he he'' hδ ((vol _).mpr hδ') hC' (logRatio_integral_or hv2 m u n) hh ?_
  have hmF : (m : SourceField) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmF' : ((m-2 : ℤ) : SourceField) ≠ 0 := Int.cast_ne_zero.mpr hm'
  push_cast at hmF'
  push_cast
  field_simp
  ring

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
