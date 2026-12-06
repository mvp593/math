/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceScalarSubtractionDomain
import Quartic.SourceLocalRatioOrder

/-!
# Scalar index transfer along a twisted formal representative

The manuscript's scalar extraction transfers the stored scalar valuation bound
`v_p(Z) > 19ν/8` to the integer index difference `a - 1` in two steps.

1. At a place above `p` the reference point `H` is formal.  On
   `y² = x³ - Dx` above a good odd prime a point with positive `z`-valuation is
   either formal or equals the affine two-torsion point `(0,0)`; translation by
   `(0,0)` exchanges those two cases and sends `z ↦ -z`.  Hence a **formal
   representative** `C` of the same doubled class as the subtraction point `U`
   exists, with `z(C) = ±z(U)`.
2. The integral identity `[2m]C = [4(a-1)]H` is unaffected by the twist (both
   two-torsion terms are killed by doubling), so the formal-logarithm ratio
   estimate applies to the pair `(C, H)` directly.

`Quartic/SourceScalarIndexTransfer.lean` carries out step 2 for the
subtraction point `U` itself, which requires `U` to be formal at the chosen
place; the source rows give the ratio `z(U)/z(H) = Z` but not the formality of
`U`.  This file isolates the transfer in the shape produced by step 1: an
abstract representative `C` with

* `2 • C = 2 • U` (`U` the subtraction point of the retained chart),
* `zCoord C = ± zCoord U`,
* its own reciprocal-coordinate domain
  `(C = 0 ∨ wCoord C ≠ 0) ∧ v(wCoord C) ≥ 1`,

together with the row-level identification `zCoord U / zCoord H = Z`.  The
reciprocal-coordinate domain of `U` is then *not* needed: after the sign
transfer of `sourceTwist_ratio_vge` the ratio estimate only ever refers to `C`
and `H`.  Hence the remaining open input for the scalar step is exactly the
existence of such a formal representative at each consumed prime.

The main declarations are

* `sourceTwistedRatio_index_vge`: the analytic core, from an integral relation
  `[2m]C = [4(a-1)]H`, formality of `C` and `H`, and a place bound on the
  plain-parameter ratio `z(C)/z(H)`;
* `sourceScalarTwistedIndex_vge`: the transfer for the abstract twist
  `2 • C = 2 • U`, `z(C) = ± z(U)`, consuming the row ratio at `U`;
* `sourceScalarTwistedIndex_vge_of_ratio_sign`: the same with the sign twist
  already absorbed into the ratio `z(C)/z(H) = ± Z`;
* `sourceGapIndex_one_pow_dvd_of_twisted_representative`: the `OldRows`
  specialization, giving the manuscript's divisibility `ℓ^{45988} ∣ (a - 1)`
  at `ℓ = 149` and `p³ ∣ (a - 1)` at every ordinary consumed prime from the
  formal-representative input alone;
* `sourceGapIndex_one_pow_dvd_of_local_twisted_index`: the same conclusion
  from the `local_subtraction`-shaped hypothesis bundle, i.e. the twist data
  *plus* the reciprocal-coordinate domain of `U`, for drop-in replacement of
  `sourceGapIndex_one_pow_dvd_of_local_subtraction`.
-/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve WeierstrassCurve.Affine
open SourceComparison SourceReferenceReflection Detector
noncomputable section

/-- At a place over an odd prime the rational integer `2` is a unit: it is the
square `ρ²` of the generator and `ρ` has valuation zero there. -/
theorem sourceTwist_place_two_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) :
    sourcePlace π hπ (2 : SourceField) = 0 := by
  have hρ : sourcePlace π hπ sourceRho = 0 := sourcePlace_rho_eq_zero hp2 hπ hπp
  have hsq : sourcePlace π hπ (sourceRho ^ 2) = 0 := by
    rw [pow_two, (sourcePlace π hπ).map_mul, hρ, add_zero]
  rwa [sourceRho_sq] at hsq

/-- Changing the sign of a plain parameter, as the translation by the affine
two-torsion point `(0,0)` does, preserves its place valuation.  Consequently a
valuation bound on a stored ratio transfers to any sign twist of the
subtraction point. -/
theorem sourceTwist_ratio_vge {p : ℕ} [Fact p.Prime] {π : Zs} (hπ : Prime π)
    {H U C : Point sourceCurve} {Z : SourceField} {d : ℤ}
    (hZ : zCoord U / zCoord H = Z)
    (hzC : zCoord C = zCoord U ∨ zCoord C = -zCoord U)
    (hZd : Vge (sourcePlace π hπ) d Z) :
    Vge (sourcePlace π hπ) d (zCoord C / zCoord H) := by
  rcases hzC with h | h
  · have key : zCoord C / zCoord H = Z :=
      (congrArg (fun z => z / zCoord H) h).trans hZ
    rw [key]
    exact hZd
  · have hneg : (-zCoord U) / zCoord H = -(zCoord U / zCoord H) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, neg_mul]
    have key : zCoord C / zCoord H = -Z :=
      ((congrArg (fun z => z / zCoord H) h).trans hneg).trans (congrArg Neg.neg hZ)
    rw [key]
    exact hZd.neg

/-- **Analytic core of the twisted transfer.**  If `C` and `H` are formal
points at a place over `p > 5`, [`2m]C = [4(a-1)]H` is an integral multiple
relation with `m ≠ 0`, and the plain-parameter ratio `z(C)/z(H)` has place
valuation at least `d`, then the index difference `a - 1` does as well.

The doubling in the relation is what makes the twist harmless: the ratio
estimate sees only `(C, H)`, and the index ratio `4(a-1)/(2m)` recovers
`a - 1` because `m` and `2` are units at the place. -/
theorem sourceTwistedRatio_index_vge {p : ℕ} [Fact p.Prime] (hp : 5 < p) {π : Zs}
    (hπ : Prime π) (hπp : π ∣ (p : Zs)) (hD : 0 ≤ sourcePlace π hπ sourceD)
    {H C : Point sourceCurve} (hH₀ : wCoord H ≠ 0) (hC₀ : C = 0 ∨ wCoord C ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hC : Vge (sourcePlace π hπ) 1 (wCoord C))
    {m a : ℤ} (hm : m ≠ 0) (hrel : (2 * m) • C = (4 * (a - 1)) • H)
    {d : ℤ} (hZC : Vge (sourcePlace π hπ) d (zCoord C / zCoord H)) :
    Vge (sourcePlace π hπ) d ((a - 1 : ℤ) : SourceField) := by
  let v := sourcePlace π hπ
  have hp2 : p ≠ 2 := by omega
  have h2m : 2 * m ≠ 0 := by rintro h0; omega
  obtain ⟨r, e, _hr, hre, heq⟩ := sourcePlainRatio_of_relation_error_order hp hπ hπp hD
    hH₀ hC₀ hH hC h2m hrel
  have hone : v (1 + e) = 0 := val_one_add (hre.mono (by omega))
  have hm0 : (m : SourceField) ≠ 0 := Int.cast_ne_zero.mpr hm
  -- The index ratio `4(a-1)/(2m)` is twice `(a-1)/m`.
  have hratio : ((4 * (a - 1) : ℤ) : SourceField) / ((2 * m : ℤ) : SourceField) =
      2 * (((a - 1 : ℤ) : SourceField) / (m : SourceField)) := by
    have h4 : ((4 * (a - 1) : ℤ) : SourceField) = 4 * ((a - 1 : ℤ) : SourceField) := by
      push_cast
      ring
    have h2 : ((2 * m : ℤ) : SourceField) = 2 * (m : SourceField) := by
      push_cast
      ring
    rw [h4, h2]
    field_simp
    ring
  have heq' : zCoord C / zCoord H =
      2 * (((a - 1 : ℤ) : SourceField) / (m : SourceField)) * (1 + e) := by
    rw [heq, hratio]
  have hne : (1 + e) ≠ 0 := one_add_ne_zero (hre.mono (by omega))
  have hsplit : (zCoord C / zCoord H) / (1 + e) =
      2 * (((a - 1 : ℤ) : SourceField) / (m : SourceField)) := by
    rw [heq']
    field_simp
  have hdiv : Vge v d (2 * (((a - 1 : ℤ) : SourceField) / (m : SourceField))) := by
    have h1 := Vge.div_unit hZC hone
    rwa [hsplit] at h1
  have hmul := hdiv.mul (vge_intCast (v := v) m)
  rw [add_zero, show 2 * (((a - 1 : ℤ) : SourceField) / (m : SourceField)) *
      (m : SourceField) = 2 * ((a - 1 : ℤ) : SourceField) by field_simp] at hmul
  have hfin := Vge.div_unit hmul (sourceTwist_place_two_eq_zero hp2 hπ hπp)
  rwa [show 2 * ((a - 1 : ℤ) : SourceField) / 2 = ((a - 1 : ℤ) : SourceField) by ring]
    at hfin

/-- **Scalar index transfer for a twisted representative.**  Let `U` be the
subtraction point of the retained chart, `[2]H = [m]P` and `U = [a-1]P` the
index relations of the rows, and `C` a point with `[2]C = [2]U` and
`z(C) = ± z(U)`.  If `C` and `H` are formal at a place over `p > 5` and the row
ratio `z(U)/z(H) = Z` has valuation at least `d` there, then `v(a - 1) ≥ d`.

The subtraction point `U` itself need not be formal: the sign ambiguity is
absorbed by `sourceTwist_ratio_vge`. -/
theorem sourceScalarTwistedIndex_vge {p : ℕ} [Fact p.Prime] (hp : 5 < p) {π : Zs}
    (hπ : Prime π) (hπp : π ∣ (p : Zs)) (hD : 0 ≤ sourcePlace π hπ sourceD)
    {H U C : Point sourceCurve} (hH₀ : wCoord H ≠ 0) (hC₀ : C = 0 ∨ wCoord C ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hC : Vge (sourcePlace π hπ) 1 (wCoord C))
    {m a : ℤ} (hm : m ≠ 0) (hHidx : (2 : ℤ) • H = m • sourcePoint)
    (hidx : U = (a - 1) • sourcePoint) {x : Fin 258 → ℚ}
    (hZ : zCoord U / zCoord H = sourceScalarZ x)
    (h2C : (2 : ℤ) • C = (2 : ℤ) • U)
    (hzC : zCoord C = zCoord U ∨ zCoord C = -zCoord U)
    {d : ℤ} (hZd : Vge (sourcePlace π hπ) d (sourceScalarZ x)) :
    Vge (sourcePlace π hπ) d ((a - 1 : ℤ) : SourceField) := by
  have hrelU : m • U = (2 * (a - 1)) • H := source_index_relation (H := H) (U := U) hHidx hidx
  have hidxU : (2 * m) • U = (4 * (a - 1)) • H := by
    calc (2 * m) • U = (2 : ℤ) • (m • U) := mul_zsmul U 2 m
      _ = (2 : ℤ) • ((2 * (a - 1)) • H) := by rw [hrelU]
      _ = (2 * (2 * (a - 1))) • H := (mul_zsmul H 2 (2 * (a - 1))).symm
      _ = (4 * (a - 1)) • H := by rw [show 2 * (2 * (a - 1)) = 4 * (a - 1) by ring]
  have hrel : (2 * m) • C = (4 * (a - 1)) • H := by
    calc (2 * m) • C = m • ((2 : ℤ) • C) := mul_zsmul' C 2 m
      _ = m • ((2 : ℤ) • U) := by rw [h2C]
      _ = (2 * m) • U := (mul_zsmul' U 2 m).symm
      _ = (4 * (a - 1)) • H := hidxU
  have hZC : Vge (sourcePlace π hπ) d (zCoord C / zCoord H) :=
    sourceTwist_ratio_vge (p := p) hπ hZ hzC hZd
  exact sourceTwistedRatio_index_vge (p := p) hp hπ hπp hD hH₀ hC₀ hH hC hm hrel hZC

/-- Variant of `sourceScalarTwistedIndex_vge` with the sign twist already
absorbed into the ratio: it suffices that the representative ratio
`z(C)/z(H)` equals `Z` up to sign. -/
theorem sourceScalarTwistedIndex_vge_of_ratio_sign {p : ℕ} [Fact p.Prime]
    (hp : 5 < p) {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs))
    (hD : 0 ≤ sourcePlace π hπ sourceD)
    {H C : Point sourceCurve} (hH₀ : wCoord H ≠ 0) (hC₀ : C = 0 ∨ wCoord C ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hC : Vge (sourcePlace π hπ) 1 (wCoord C))
    {m a : ℤ} (hm : m ≠ 0) (hrel : (2 * m) • C = (4 * (a - 1)) • H)
    {Z : SourceField} {d : ℤ}
    (hzCs : zCoord C / zCoord H = Z ∨ zCoord C / zCoord H = -Z)
    (hZd : Vge (sourcePlace π hπ) d Z) :
    Vge (sourcePlace π hπ) d ((a - 1 : ℤ) : SourceField) := by
  have hZC : Vge (sourcePlace π hπ) d (zCoord C / zCoord H) := by
    rcases hzCs with h | h
    · rw [h]
      exact hZd
    · rw [h]
      exact hZd.neg
  exact sourceTwistedRatio_index_vge (p := p) hp hπ hπp hD hH₀ hC₀ hH hC hm hrel hZC

/-- **`OldRows` specialization of the twisted transfer.**  At every consumed
prime it suffices to produce, at a place where the reference point is formal, a
formal point `C` with the same doubled class as the subtraction point and
`z(C) = ± z(U)`; then the manuscript's divisibility
`p^(if p = 149 then 45988 else 3) ∣ (sourceGapIndex h 1 - 1)` follows. -/
theorem sourceGapIndex_one_pow_dvd_of_twisted_representative {x : Fin 258 → ℚ}
    (h : OldRows parameter x) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149)
    (htwist : ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
      Vge (sourcePlace π hπ) 1 (sourceRefF x) →
      ∀ H : Point sourceCurve, wCoord H ≠ 0 →
        Vge (sourcePlace π hπ) 1 (wCoord H) →
        zCoord H = -(sourceRefS x)⁻¹ → sourceRefS x ≠ 0 →
      let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
      ∃ C : Point sourceCurve, (C = 0 ∨ wCoord C ≠ 0) ∧
        Vge (sourcePlace π hπ) 1 (wCoord C) ∧ (2 : ℤ) • C = (2 : ℤ) • U ∧
        (zCoord C = zCoord U ∨ zCoord C = -zCoord U)) :
    (p : ℤ)^(if p = 149 then 45988 else 3 : ℕ) ∣ (sourceGapIndex h 1 - 1) := by
  obtain ⟨π, hπ, hπp, H, hw, hw₀, hz, hS, hH, hD, hZd⟩ :=
    sourceScalar_exists_reference_place h hp
  obtain ⟨C, hC₀, hC, h2C, hzC⟩ := htwist π hπ hπp (hw ▸ hH) H hw₀ hH hz hS
  have hm : sourcePointIndex sourceIndexAndHeightPremises_proved H ≠ 0 := fun h0 =>
    sourceReference_two_zsmul_ne (by simp [hz, hS])
      ((sourcePointIndex_zero_iff_two_smul_eq_zero _ H).mp h0)
  have hHidx := sourcePointIndex_spec sourceIndexAndHeightPremises_proved H
  let U : Point sourceCurve := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
  have hidx : U = (sourceGapIndex h 1 - 1) • sourcePoint := by
    have hspec := (sourceGapIndex_spec h 1).1
    show (sourceBasicChart_valid parameter x h 1).point - sourcePoint =
      (sourceGapIndex h 1 - 1) • sourcePoint
    rw [hspec]
    calc sourceGapIndex h 1 • sourcePoint - sourcePoint
        = sourceGapIndex h 1 • sourcePoint - (1 : ℤ) • sourcePoint := by rw [one_zsmul]
      _ = (sourceGapIndex h 1 - 1) • sourcePoint := (sub_zsmul sourcePoint _ _).symm
  have hZ : zCoord U / zCoord H = sourceScalarZ x := by
    have hratio := sourceScalarZ_eq_zCoord_ratio h hS hz (sourceSubtractionD_ne_of_refSlope h hS)
    rw [show zCoord U = sourceSubtractionN x / sourceSubtractionD x from
      sourceSubtraction_zCoord_of_oldRows_domain h, ← hratio]
  have hp5 : 5 < p := by
    rcases hp with hp | rfl
    · have := sourceContactOddRadical_prime_gt_cutoff (sourceBeta (x 0)) hp
      omega
    · norm_num
  have hp2 : p ≠ 2 := by omega
  have hk : ((if p = 149 then 45988 else 3 : ℕ) : ℤ) ≤
      19 * padicValRat p (sourceScalarR 9682 (x 0)) / 8 + 1 := by
    have := sourceScalarIndex_exponent_of_consumed_prime (x 0) p hp
    simpa using this
  have hidxVal := sourceScalarTwistedIndex_vge (p := p) hp5 hπ hπp (le_of_eq hD.symm)
    hw₀ hC₀ hH hC hm hHidx hidx hZ h2C hzC (hZd.mono hk)
  exact sourceInt_dvd_of_place_vge hp2 hπ hπp (if p = 149 then 45988 else 3) hidxVal

/-- **Drop-in replacement for `sourceGapIndex_one_pow_dvd_of_local_subtraction`.**
The local hypothesis now carries the twisted formal representative *and* the
reciprocal-coordinate domain of the subtraction point `U`, matching the
`local_subtraction` bundle while removing the requirement that `U` itself be
the formal point. -/
theorem sourceGapIndex_one_pow_dvd_of_local_twisted_index {x : Fin 258 → ℚ}
    (h : OldRows parameter x) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149)
    (hlocal : ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
      Vge (sourcePlace π hπ) 1 (sourceRefF x) →
      let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
      (U = 0 ∨ wCoord U ≠ 0) ∧ Vge (sourcePlace π hπ) 1 (wCoord U) ∧
        ∃ C : Point sourceCurve, (C = 0 ∨ wCoord C ≠ 0) ∧
          Vge (sourcePlace π hπ) 1 (wCoord C) ∧ (2 : ℤ) • C = (2 : ℤ) • U ∧
          (zCoord C = zCoord U ∨ zCoord C = -zCoord U)) :
    (p : ℤ)^(if p = 149 then 45988 else 3 : ℕ) ∣ (sourceGapIndex h 1 - 1) := by
  refine sourceGapIndex_one_pow_dvd_of_twisted_representative h hp ?_
  intro π hπ hπp hv _ _ _ _ _
  have h := hlocal π hπ hπp hv
  dsimp only at h
  exact h.2.2

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
