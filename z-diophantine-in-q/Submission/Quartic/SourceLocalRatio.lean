/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceLocalPlaces
import Quartic.SourceFormalLog

/-! The full formal logarithm lives in a completion. The relative error
for a ratio of plain parameters can be taken in the original field. -/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine

noncomputable section

private theorem wCoord_mapPt {F K : Type*} [Field F] [Field K]
    (f : F →+* K) {A : F} {P : (shortCurve A).toAffine.Point} :
    wCoord (mapPt f rfl P) = f (wCoord P) := by
  cases P with
  | zero => simp [mapPt, wCoord]
  | some x y h => simp

theorem mem_W1_of_reciprocal_order {F : Type*} [Field F]
    (v : AddValuation F (WithTop ℤ)) {A : F} {P : (shortCurve A).toAffine.Point}
    (h₀ : P = 0 ∨ wCoord P ≠ 0) (hP : Vge v 1 (wCoord P)) : P ∈ W1 v A := by
  cases P with
  | zero => exact zero_mem_W1 v
  | some x y h =>
    rw [some_mem_W1_iff]
    have hw := h₀.resolve_left (Point.some_ne_zero h)
    have hx : x ≠ 0 := by
      intro he
      exact hw (by simp [wCoord_some, he])
    obtain ⟨m, hm⟩ := val_eq_coe (v := v) hx
    have he : v (wCoord (Point.some x y h)) = ((-m : ℤ) : WithTop ℤ) := by
      rw [wCoord_some, one_div, val_inv_coe hm]
    have hm' : (1 : ℤ) ≤ -m := (vge_iff_of_eq he).mp hP
    rw [hm]
    exact WithTop.coe_lt_coe.mpr (by omega)

/-- From the completion equality, recover an error in the base field.
The zero index ratio is treated without division by zero. -/
private theorem relative_error_descends {F K : Type*} [Field F] [Field K]
    (f : F →+* K) {v : AddValuation F (WithTop ℤ)} {w : AddValuation K (WithTop ℤ)}
    (hf : ∀ x, w (f x) = v x) {L a : F} {δ : K}
    (he : f L = f a * (1 + δ)) (hδ : Vge w 4 δ) :
    ∃ e : F, Vge v 4 e ∧ L = a * (1 + e) := by
  by_cases ha : a = 0
  · refine ⟨0, Vge.zero _, ?_⟩
    have he' : f L = f 0 := by simpa [ha] using he
    simp [ha, f.injective he']
  · refine ⟨L / a - 1, ?_, ?_⟩
    · have hδ' : f (L / a - 1) = δ := by
        rw [map_sub, map_div₀, map_one, he, mul_comm (f a), mul_div_cancel_right₀ _ ((map_ne_zero f).2 ha)]
        ring
      unfold Vge at hδ ⊢
      rw [← hf, hδ']
      exact hδ
    · field_simp
      ring

/-- The map from the source field to a normalized local completion. -/
private def sourceCompletionMap (π : Zs) (hπ : Prime π) :
    SourceField →+* (primeSpec π hπ).adicCompletion K0 :=
  (algebraMap K0 _).comp sourceFieldEquiv.symm.toRingHom

/-- A ratio of plain parameters at a source place is the corresponding ratio
of indices times a unit congruent to 1 modulo the fourth power. The reciprocal
coordinate hypotheses allow infinity but exclude the affine two-torsion point
with zero abscissa, whose totalized `wCoord` also vanishes. -/
theorem sourcePlainRatio_of_relation {p : ℕ} [Fact p.Prime] (hp : 5 < p)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs))
    (hD : 0 ≤ sourcePlace π hπ sourceD) {H U : Point sourceCurve} (hH₀ : wCoord H ≠ 0)
    (hU₀ : U = 0 ∨ wCoord U ≠ 0) (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hU : Vge (sourcePlace π hπ) 1 (wCoord U)) {a b : ℤ} (ha : a ≠ 0)
    (he : a • U = b • H) :
    ∃ e : SourceField, Vge (sourcePlace π hπ) 4 e ∧
      zCoord U / zCoord H = ((b : SourceField) / (a : SourceField)) * (1 + e) := by
  classical
  let K := (primeSpec π hπ).adicCompletion K0
  let f : SourceField →+* K := sourceCompletionMap π hπ
  let A : SourceField := -sourceD
  let Φ := mapPtHom (A := A) f (B := f A) rfl
  have hv (x : SourceField) : vK K (f x) = sourcePlace π hπ x :=
    vComp_algebraMap hπ (sourceFieldEquiv.symm x)
  have hw (P : Point sourceCurve) : wCoord (Φ P) = f (wCoord P) := wCoord_mapPt f
  have hz (P : Point sourceCurve) : zCoord (Φ P) = f (zCoord P) := zCoord_mapPt f rfl P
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
  have hAK : 0 ≤ vK K (f A) := by rw [hv]; exact (show 0 ≤ sourcePlace π hπ (-sourceD) by simpa using hD)
  have hp2 : p ≠ 2 := by omega
  have hrc := residueChar_completion (p := p) hp2 hπ hπp
  have heK : a • Φ U = b • Φ H := calc
    a • Φ U = Φ (a • U) := (map_zsmul Φ a U).symm
    _ = Φ (b • H) := congrArg (fun P : Point sourceCurve => Φ P) he
    _ = b • Φ H := map_zsmul Φ b H
  obtain ⟨hlog, he'⟩ := sourceEllLog_ratio_of_relation hp2 hrc hAK hHK hUK h₀ ha heK
  obtain ⟨δ, hδ, hratio⟩ := sourcePlainRatio_eq_mul_unit hp hrc hAK hUK hHK h₀
  have hr' : ellLog (Φ U) / ellLog (Φ H) = (b : K) / (a : K) := by
    rw [he', mul_div_cancel_right₀ _ hlog]
  apply relative_error_descends f hv (δ := δ) _ hδ
  simpa only [hz, hr', map_div₀, map_intCast] using hratio

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
