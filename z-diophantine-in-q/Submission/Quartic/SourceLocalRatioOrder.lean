/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceLocalRatio

/-! Stronger transfer of the elliptic-log ratio estimate when the exact
formal-parameter valuations are known. This isolates the order data needed
for higher-order source-gap congruences. -/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

private theorem wCoord_mapPt_order {F K : Type*} [Field F] [Field K]
    (f : F →+* K) {A : F} {P : (shortCurve A).toAffine.Point} :
    wCoord (mapPt f rfl P) = f (wCoord P) := by
  cases P with
  | zero => simp [mapPt, wCoord]
  | some x y h => simp

private def sourceCompletionMapOrder (π : Zs) (hπ : Prime π) :
    SourceField →+* (primeSpec π hπ).adicCompletion K0 :=
  (algebraMap K0 _).comp sourceFieldEquiv.symm.toRingHom

/-- If both points have finite formal-parameter orders, the relative error
in their plain-parameter ratio has order at least four times the smaller
order, rather than merely order four. -/
theorem sourcePlainRatio_of_relation_with_orders {p : ℕ} [Fact p.Prime]
    (hp : 5 < p) {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs))
    (hD : 0 ≤ sourcePlace π hπ sourceD)
    {H U : Point sourceCurve} (hH₀ : wCoord H ≠ 0)
    (hU₀ : U = 0 ∨ wCoord U ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hU : Vge (sourcePlace π hπ) 1 (wCoord U))
    {a b : ℤ} (ha : a ≠ 0) (he : a • U = b • H)
    {mU mH : ℤ} (hmU : 1 ≤ mU) (hmH : 1 ≤ mH)
    (hzU : sourcePlace π hπ (zCoord U) = mU)
    (hzH : sourcePlace π hπ (zCoord H) = mH) :
    ∃ e : SourceField,
      Vge (sourcePlace π hπ) (4 * min mU mH) e ∧
      zCoord U / zCoord H = ((b : SourceField) / (a : SourceField)) * (1 + e) := by
  classical
  have hUnz : U ≠ 0 := by
    intro h
    subst U
    simp [zCoord, (sourcePlace π hπ).map_zero] at hzU
  let K := (primeSpec π hπ).adicCompletion K0
  let f : SourceField →+* K := sourceCompletionMapOrder π hπ
  let A : SourceField := -sourceD
  let Φ := mapPtHom (A := A) f (B := f A) rfl
  have hv (x : SourceField) : vK K (f x) = sourcePlace π hπ x :=
    vComp_algebraMap hπ (sourceFieldEquiv.symm x)
  have hw (P : Point sourceCurve) : wCoord (Φ P) = f (wCoord P) :=
    wCoord_mapPt_order f
  have hz (P : Point sourceCurve) : zCoord (Φ P) = f (zCoord P) :=
    zCoord_mapPt f rfl P
  have h₀ : Φ H ≠ 0 := by
    intro h
    have hf := (map_ne_zero f).2 hH₀
    apply hf
    rw [← hw, h]
    rfl
  have hW (P : Point sourceCurve) (hP₀ : P = 0 ∨ wCoord P ≠ 0)
      (hP : Vge (sourcePlace π hπ) 1 (wCoord P)) : Φ P ∈ W1 (vK K) (f A) := by
    apply mem_W1_of_reciprocal_order
    · rcases hP₀ with rfl | hn
      · exact Or.inl (map_zero _)
      · exact Or.inr (by rw [hw]; exact (map_ne_zero f).2 hn)
    · unfold Vge at *
      rwa [hw, hv]
  have hHK := hW H (Or.inr hH₀) hH
  have hUK := hW U hU₀ hU
  have hAK : 0 ≤ vK K (f A) := by
    rw [hv]
    exact (show 0 ≤ sourcePlace π hπ (-sourceD) by simpa using hD)
  have hp2 : p ≠ 2 := by omega
  have hrc := residueChar_completion (p := p) hp2 hπ hπp
  have heK : a • Φ U = b • Φ H := calc
    a • Φ U = Φ (a • U) := (map_zsmul Φ a U).symm
    _ = Φ (b • H) := congrArg (fun P : Point sourceCurve => Φ P) he
    _ = b • Φ H := map_zsmul Φ b H
  obtain ⟨hlog, he'⟩ := sourceEllLog_ratio_of_relation hp2 hrc hAK hHK hUK h₀ ha heK
  have hzU' : vK K (zCoord (Φ U)) = mU := by rw [hz, hv, hzU]
  have hzH' : vK K (zCoord (Φ H)) = mH := by rw [hz, hv, hzH]
  obtain ⟨δ, hδ, hratio⟩ := sourcePlainRatio_eq_mul_unit_of_orders
    hp hrc hAK hHK h₀ hmU hmH hzU' hzH'
  have hr' : ellLog (Φ U) / ellLog (Φ H) = (b : K) / (a : K) := by
    rw [he', mul_div_cancel_right₀ _ hlog]
  have hratio' : f (zCoord U / zCoord H) =
      f ((b : SourceField) / (a : SourceField)) * (1 + δ) := by
    simpa only [hz, hr', map_div₀, map_intCast] using hratio
  exact sourceRelativeError_descends_of_order f f.injective hv hratio' hδ

/-- The exact formal orders needed by the stronger ratio estimate can be
extracted from the local-group hypotheses whenever neither point is the
identity. -/
theorem sourcePlainRatio_of_relation_nonzero {p : ℕ} [Fact p.Prime]
    (hp : 5 < p) {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs))
    (hD : 0 ≤ sourcePlace π hπ sourceD)
    {H U : Point sourceCurve} (hH₀ : wCoord H ≠ 0) (hUnz : U ≠ 0)
    (hU₀ : U = 0 ∨ wCoord U ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hU : Vge (sourcePlace π hπ) 1 (wCoord U))
    {a b : ℤ} (ha : a ≠ 0) (he : a • U = b • H) :
    ∃ mU mH : ℤ, ∃ e : SourceField,
      1 ≤ mU ∧ 1 ≤ mH ∧
      Vge (sourcePlace π hπ) (4 * min mU mH) e ∧
      zCoord U / zCoord H = ((b : SourceField) / (a : SourceField)) * (1 + e) := by
  let v := sourcePlace π hπ
  have hA : 0 ≤ v (-sourceD) := by simpa using hD
  have hHW : H ∈ W1 v (-sourceD) :=
    mem_W1_of_reciprocal_order v (Or.inr hH₀) hH
  have hUW : U ∈ W1 v (-sourceD) :=
    mem_W1_of_reciprocal_order v (Or.inr (hU₀.resolve_left hUnz)) hU
  have hzH : zCoord H ≠ 0 := by
    intro hz
    have hzero := zCoord_injOn hA hHW (zero_mem_W1 v) (hz.trans zCoord_zero.symm)
    have hwzero : wCoord H = 0 := by rw [hzero]; rfl
    exact hH₀ hwzero
  have hzU : zCoord U ≠ 0 := by
    intro hz
    exact hUnz (zCoord_injOn hA hUW (zero_mem_W1 v) (hz.trans zCoord_zero.symm))
  obtain ⟨mU, hmUval⟩ := val_eq_coe (v := v) hzU
  obtain ⟨mH, hmHval⟩ := val_eq_coe (v := v) hzH
  have hmU : 1 ≤ mU := by
    have h := one_le_val_zCoord hA hUW
    rw [hmUval] at h
    exact WithTop.coe_le_coe.mp h
  have hmH : 1 ≤ mH := by
    have h := one_le_val_zCoord hA hHW
    rw [hmHval] at h
    exact WithTop.coe_le_coe.mp h
  obtain ⟨e, heord, heq⟩ := sourcePlainRatio_of_relation_with_orders
    hp hπ hπp hD hH₀ hU₀ hH hU ha he hmU hmH hmUval hmHval
  exact ⟨mU, mH, e, hmU, hmH, heord, heq⟩

/-- Uniform interface for source-gap applications: it returns at least order
four in all cases, while preserving any stronger orders for nonidentity
points. -/
theorem sourcePlainRatio_of_relation_error_order {p : ℕ} [Fact p.Prime]
    (hp : 5 < p) {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs))
    (hD : 0 ≤ sourcePlace π hπ sourceD)
    {H U : Point sourceCurve} (hH₀ : wCoord H ≠ 0)
    (hU₀ : U = 0 ∨ wCoord U ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hU : Vge (sourcePlace π hπ) 1 (wCoord U))
    {a b : ℤ} (ha : a ≠ 0) (he : a • U = b • H) :
    ∃ r : ℤ, ∃ e : SourceField,
      4 ≤ r ∧ Vge (sourcePlace π hπ) r e ∧
      zCoord U / zCoord H = ((b : SourceField) / (a : SourceField)) * (1 + e) := by
  by_cases hUnz : U = 0
  · obtain ⟨e, hδ, heq⟩ := sourcePlainRatio_of_relation hp hπ hπp hD hH₀
      hU₀ hH hU ha he
    exact ⟨4, e, le_rfl, hδ, heq⟩
  · obtain ⟨mU, mH, e, hmU, hmH, hδ, heq⟩ :=
      sourcePlainRatio_of_relation_nonzero hp hπ hπp hD hH₀ hUnz hU₀ hH hU ha he
    refine ⟨4 * min mU mH, e, ?_, hδ, heq⟩
    have hmin : 1 ≤ min mU mH := le_min hmU hmH
    omega

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
