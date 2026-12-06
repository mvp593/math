/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceScalarRows
import Quartic.SourceLocalRatioOrder

/-!
# The scalar ratio as a translated curve point

The stored scalar data of the balanced row table consists of

* the two coordinates `x 167`, `x 168` of the scalar ratio `Z = Z₀ + Z₁ρ`,
* the square-abscissa chart `h_S = x 5 + x 6ρ`, `j_S = x 7 + x 8ρ` of the
  retained translated point `S`,
* the subtraction guard `g_S = x 178 + x 179ρ`, and
* the reference slope `S_H = x 82 + x 83ρ`.

In the manuscript these encode the fixed-subtraction formulation

`Z * D_S + N_S * S_H = 0`,

where `N_S` and `D_S` are the numerator and denominator of the plain
parameter `z(S - P)` of the translated point `S - P`.  This file decodes the
two stored scalar ratio rows into exactly that field equation, identifies the
reference plain parameter at the reciprocal reference chart, and transfers
the scalar valuation bounds to the index difference `a - 1` conditional on
identifying the fixed-subtraction expression at the chosen formal place.
-/
namespace Quartic
open ZInQ ZInQ.Mult WeierstrassCurve.Affine
open SourceComparison SourceReferenceReflection Detector
noncomputable section

/-- The stored square-abscissa square root `h_S` of the retained translated
point. -/
def sourceShiftH (x : Fin 258 → ℚ) : SourceField := sourcePair (x 5) (x 6)

/-- The stored square-abscissa square root `j_S` with `S = (x_S, h_S j_S)`. -/
def sourceShiftJ (x : Fin 258 → ℚ) : SourceField := sourcePair (x 7) (x 8)

/-- The stored subtraction guard `g_S` of the fixed-subtraction chart. -/
def sourceShiftG (x : Fin 258 → ℚ) : SourceField := sourcePair (x 178) (x 179)

/-- The stored scalar ratio `Z = Z₀ + Z₁ρ`. -/
def sourceScalarZ (x : Fin 258 → ℚ) : SourceField := sourcePair (x 167) (x 168)

/-- The manuscript's `N_S`: the numerator of the plain parameter of the
translated point `S - P`. -/
def sourceSubtractionN (x : Fin 258 → ℚ) : SourceField :=
  sourcePair (-660) 417 * sourceShiftH x + sourcePair (-228) 112 * sourceShiftJ x

/-- The manuscript's `D_S`: the denominator of the plain parameter of the
translated point `S - P`. -/
def sourceSubtractionD (x : Fin 258 → ℚ) : SourceField :=
  sourcePair (-704) 384 * sourceShiftH x + sourcePair 660 (-417) * sourceShiftJ x +
    sourcePair 6888 (-5040) * sourceShiftG x

/-- The two stored scalar ratio rows are exactly the fixed-subtraction
equation `Z * D_S + N_S * S_H = 0` of the manuscript. -/
theorem sourceScalarZ_subtraction_identity {c : ℚ} {x : Fin 258 → ℚ}
    (h : OldRows c x) :
    sourceScalarZ x * sourceSubtractionD x + sourceSubtractionN x * sourceRefS x = 0 := by
  simp only [sourceScalarZ, sourceSubtractionD, sourceSubtractionN, sourceShiftH,
    sourceShiftJ, sourceShiftG, sourceRefS, SourcePair.mul, SourcePair.add]
  rw [SourcePair.eq_zero]
  exact ⟨by linear_combination (-2 : ℚ) * ScalarRawRows.row104 h,
    by linear_combination ScalarRawRows.row105 h⟩

/-- The shift guard rows are the two components of the source's fixed-point
subtraction equation, at the actual square abscissa of chart 1. -/
theorem sourceShiftG_guard_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    sourcePair 8 0 * (sourcePX * (sourceBasicChart x 1).X + sourceD) * sourceShiftG x +
      sourcePair 39 (-36) * sourceShiftH x + sourcePair 8 (-14) * sourceShiftJ x = 0 := by
  have h8 : (8 : SourceField) = sourcePair 8 0 := by norm_num [sourcePair]
  have hPX : sourcePair 8 0 * sourcePX = sourcePair 57 (-28) := by
    rw [← h8, sourcePX]
    norm_num [sourcePair]
    ring
  have hD : sourceD = sourcePair 11 (-6) := by
    norm_num [sourceD, sourcePair]
    ring
  have hX : (sourceBasicChart x 1).X = sourcePair (x 48) (2 * x 49) := by
    change sourcePair (1 * x 48) (2 * x 49) = _
    rw [one_mul]
  rw [mul_add, ← mul_assoc, hPX, hD, hX]
  rw [show sourcePair 8 0 * sourcePair 11 (-6) = sourcePair 88 (-48) by
    rw [SourcePair.mul]; norm_num]
  simp only [sourceShiftG, sourceShiftH, sourceShiftJ, SourcePair.mul, SourcePair.add]
  rw [SourcePair.eq_zero]
  exact ⟨by linear_combination ScalarRawRows.row115 h,
    by linear_combination -ScalarRawRows.row116 h⟩

/-- The reference chart of the source rows realizes the manuscript's local
reference point `H` with plain parameter `z(H) = -S_H⁻¹`. -/
theorem sourceReference_chart_zCoord {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) :
    ∃ H : Point sourceCurve, wCoord H = sourceRefF x ∧ zCoord H = -(sourceRefS x)⁻¹ ∧
      (∃ J : Point sourceCurve, J = H - sourcePoint ∧ wCoord J = refTranslatedReciprocal
        (sourceRefT x) (sourceRefS x) (sourceRefF x)) := by
  obtain ⟨hf, hg, hH, hJ, ht, hw⟩ := sourceReferenceRows_translate c x h
  exact ⟨Point.mk hH, by simp [Point.mk, wCoord], (source_ref_chart_coordinates hf hH).2,
    Point.mk hJ, ht, by simp [Point.mk, wCoord]⟩

/-- The decoded scalar equation expresses the stored scalar ratio `Z` as the
quotient `z(S - P) / z(H)`: the numerator `N_S` and denominator `D_S` are the
plain parameter of the translated point at the retained chart, and the
reference plain parameter is `-S_H⁻¹`. -/
theorem sourceScalarZ_mul_zCoord {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    {H : Point sourceCurve} (hS : sourceRefS x ≠ 0)
    (hH : zCoord H = -(sourceRefS x)⁻¹) :
    sourceScalarZ x * zCoord H * sourceSubtractionD x = sourceSubtractionN x := by
  have hid := sourceScalarZ_subtraction_identity h
  have hkey : sourceScalarZ x * sourceSubtractionD x =
      -(sourceSubtractionN x * sourceRefS x) := by
    linear_combination hid
  rw [hH]
  calc sourceScalarZ x * -(sourceRefS x)⁻¹ * sourceSubtractionD x
      = -(sourceScalarZ x * sourceSubtractionD x) * (sourceRefS x)⁻¹ := by ring
    _ = sourceSubtractionN x := by
      rw [hkey]
      field_simp

/-- Reading of the previous identity as a ratio of plain parameters, valid at
every chart where the subtraction denominator does not vanish. -/
theorem sourceScalarZ_eq_zCoord_ratio {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x)
    {H : Point sourceCurve} (hS : sourceRefS x ≠ 0)
    (hH : zCoord H = -(sourceRefS x)⁻¹) (hD : sourceSubtractionD x ≠ 0) :
    sourceScalarZ x = (sourceSubtractionN x / sourceSubtractionD x) / zCoord H := by
  have hz : zCoord H ≠ 0 := by
    rw [hH]
    exact neg_ne_zero.mpr (inv_ne_zero hS)
  have hmul := sourceScalarZ_mul_zCoord h hS hH
  rw [div_div, eq_div_iff (mul_ne_zero hD hz), show sourceSubtractionD x * zCoord H =
    zCoord H * sourceSubtractionD x by ring, ← mul_assoc]
  exact hmul

/-- At a place over an odd prime, `2` is a unit of the source field. -/
private theorem sourcePlace_two_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) :
    sourcePlace π hπ (2 : SourceField) = 0 := by
  change vP π hπ (sourceFieldEquiv.symm 2) = 0
  rw [map_ofNat, vP_apply hπ (show (2 : K0) ≠ 0 by norm_num)]
  have hn : ¬ p ∣ 2 := fun hd => hp2
    ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left (Fact.out : p.Prime).ne_one)
  exact_mod_cast vp_natCast_of_not_dvd hπ hπp hn

/-- At a place over an odd prime the generator `ρ` of the quadratic source
field is a unit, since `ρ² = 2`. -/
theorem sourcePlace_rho_eq_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {π : Zs}
    (hπ : Prime π) (hπp : π ∣ (p : Zs)) : sourcePlace π hπ sourceRho = 0 := by
  have htwo : sourcePlace π hπ (2 : SourceField) = 0 := sourcePlace_two_eq_zero hp2 hπ hπp
  have hρ0 : sourceRho ≠ 0 := by
    intro hz
    have hsq := sourceRho_sq
    rw [hz] at hsq
    norm_num at hsq
  obtain ⟨m, hm⟩ := val_eq_coe (v := sourcePlace π hπ) hρ0
  have hsq : (sourcePlace π hπ) (sourceRho * sourceRho) = 0 := by
    rw [← sq, sourceRho_sq]
    exact htwo
  rw [(sourcePlace π hπ).map_mul, hm] at hsq
  have hmm : m + m = 0 := by
    have : ((m + m : ℤ) : WithTop ℤ) = ((0 : ℤ) : WithTop ℤ) := by simpa using hsq
    exact WithTop.coe_inj.mp this
  have hm0 : m = 0 := by omega
  rw [hm, hm0]
  rfl

/-- The valuation of the stored scalar ratio at a place over an odd prime is
at least the minimum of the valuations of its two rational coordinates. -/
theorem sourceScalarZ_place_vge {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {π : Zs}
    (hπ : Prime π) (hπp : π ∣ (p : Zs)) {x : Fin 258 → ℚ} {m : ℤ}
    (h₀ : Vge (sourcePlace π hπ) m (algebraMap ℚ SourceField (x 167)))
    (h₁ : Vge (sourcePlace π hπ) m (algebraMap ℚ SourceField (x 168))) :
    Vge (sourcePlace π hπ) m (sourceScalarZ x) := by
  have hρ : sourcePlace π hπ sourceRho = 0 := sourcePlace_rho_eq_zero hp2 hπ hπp
  unfold sourceScalarZ sourcePair
  exact h₀.add (by simpa using h₁.mul (Vge.of_eq hρ))

/-- The same bound through the rational `p`-adic valuations of the two
coordinates. -/
theorem sourceScalarZ_place_vge_of_padicValRat {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) {x : Fin 258 → ℚ} {m : ℤ}
    (h₀ : m ≤ padicValRat p (x 167)) (h₁ : m ≤ padicValRat p (x 168)) :
    Vge (sourcePlace π hπ) m (sourceScalarZ x) := by
  refine sourceScalarZ_place_vge hp2 hπ hπp ?_ ?_
  · by_cases hz : x 167 = 0
    · rw [hz, map_zero]
      exact Vge.zero m
    · rw [Vge, sourcePlace_ratCast p hp2 hπ hπp hz]
      exact WithTop.coe_le_coe.mpr h₀
  · by_cases hz : x 168 = 0
    · rw [hz, map_zero]
      exact Vge.zero m
    · rw [Vge, sourcePlace_ratCast p hp2 hπ hπp hz]
      exact WithTop.coe_le_coe.mpr h₁

/-- At every consumed prime the stored scalar ratio has valuation at least
`⌊19ν/8⌋ + 1`, where `ν` is the positive odd valuation of the physical scalar.
The stronger component estimate also preserves the exponent needed at 149. -/
theorem sourceScalarZ_place_vge_consumed {x : Fin 258 → ℚ} (h : OldRows parameter x)
    {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs)) :
    Vge (sourcePlace π hπ) ((19 * padicValRat p (sourceScalarR 9682 (x 0))) / 8 + 1)
      (sourceScalarZ x) := by
  have hdata := sourceScalarNorm_bounds_at_consumed_prime h p hp
  dsimp only at hdata
  obtain ⟨-, -, h₁₆₇, h₁₆₈⟩ := hdata
  have hp2 : p ≠ 2 := by
    rcases hp with hp | rfl
    · have := sourceContactOddRadical_prime_gt_cutoff (sourceBeta (x 0)) hp
      omega
    · norm_num
  have hν : 0 < padicValRat p (sourceScalarR 9682 (x 0)) := by
    rcases hp with hp | rfl
    · rw [sourceScalarR_valuation_of_radical 9682 (x 0) hp]
      exact (sourceRNormalizer_positive_odd_of_radical (x 0) hp).1
    · exact (sourceScalarR_valuation_positive_odd 9682 (by decide) (x 0)).1
  have hcast : ∀ q : ℚ, (q = 0 ∨ 8 * padicValRat p q >
      19 * padicValRat p (sourceScalarR 9682 (x 0))) →
      Vge (sourcePlace π hπ) ((19 * padicValRat p (sourceScalarR 9682 (x 0))) / 8 + 1)
        (algebraMap ℚ SourceField q) := by
    intro q hq
    rcases hq with hz | hb
    · rw [hz, map_zero]
      exact Vge.zero _
    · have hq0 : q ≠ 0 := by
        rintro rfl
        rw [padicValRat.zero] at hb
        omega
      rw [Vge, sourcePlace_ratCast p hp2 hπ hπp hq0]
      exact WithTop.coe_le_coe.mpr (by omega)
  refine sourceScalarZ_place_vge hp2 hπ hπp ?_ ?_
  · rcases h₁₆₇ with hz | hb
    · exact hcast (x 167) (Or.inl hz)
    · exact hcast (x 167) (Or.inr (by omega))
  · rcases h₁₆₈ with hz | hb
    · exact hcast (x 168) (Or.inl hz)
    · exact hcast (x 168) (Or.inr (by omega))

/-- The rational scalar norm is the product of the reference reciprocal and
its conjugate. -/
theorem sourceScalarRefNorm_eq_conjugate_product (x : Fin 258 → ℚ) :
    algebraMap ℚ SourceField (sourceScalarRefNorm x) =
      sourceRefF x * sourceConjugate (sourceRefF x) := by
  unfold sourceRefF
  rw [sourceConjugate_pair, SourcePair.mul]
  simp only [sourcePair, map_add, map_mul, map_neg, map_ofNat,
    sourceScalarRefNorm, map_sub, map_pow]
  ring

/-- The exact scalar norm inequality selects a place where the reference
point lies in the formal group, and the ratio bound holds at that same
place. This uses the two conjugate places and also covers the inert case. -/
theorem sourceScalar_exists_reference_place {x : Fin 258 → ℚ}
    (h : OldRows parameter x) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149) :
    ∃ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) ∧ ∃ H : Point sourceCurve,
      wCoord H = sourceRefF x ∧ wCoord H ≠ 0 ∧
      zCoord H = -(sourceRefS x)⁻¹ ∧ sourceRefS x ≠ 0 ∧
      Vge (sourcePlace π hπ) 1 (wCoord H) ∧ sourcePlace π hπ sourceD = 0 ∧
      Vge (sourcePlace π hπ) ((19 * padicValRat p (sourceScalarR 9682 (x 0))) / 8 + 1)
        (sourceScalarZ x) := by
  have hlarge : 7 < p := by
    rcases hp with hrad | rfl
    · have := sourceContactOddRadical_prime_gt_cutoff _ hrad
      omega
    · decide
  have hν : 0 < padicValRat p (sourceScalarR 9682 (x 0)) := by
    rcases hp with hrad | rfl
    · rw [sourceScalarR_valuation_of_radical 9682 (x 0) hrad]
      exact (sourceRNormalizer_positive_odd_of_radical _ hrad).1
    · exact (sourceScalarR_valuation_positive_odd 9682 (by decide) (x 0)).1
  have hfval := (sourceScalarNorm_bounds_at_consumed_prime h p hp).2.1
  have hnpos : 0 < padicValRat p (sourceScalarRefNorm x) := by omega
  have hnorm : sourceScalarRefNorm x ≠ 0 := by
    intro hz
    simp [hz] at hnpos
  have hf : sourceRefF x ≠ 0 := (sourceReferenceRows_coordinates _ _ h).1.1
  obtain ⟨π, hπ, hπp⟩ := exists_prime_dvd_natCast (p := p)
  have hval := sourcePlace_ratCast p (by omega) hπ hπp hnorm
  rw [sourceScalarRefNorm_eq_conjugate_product, (sourcePlace π hπ).map_mul,
    sourcePlace_conjugate] at hval
  have hsplit : Vge (sourcePlace π hπ) 1 (sourceRefF x) ∨
      Vge (sourcePlace (star π) (prime_star hπ)) 1 (sourceRefF x) := by
    rw [Vge, Vge, sourcePlace_apply hπ hf, sourcePlace_apply (prime_star hπ) hf,
      WithTop.coe_le_coe, WithTop.coe_le_coe]
    rw [sourcePlace_apply hπ hf, sourcePlace_apply (prime_star hπ) hf,
      ← WithTop.coe_add, WithTop.coe_eq_coe] at hval
    omega
  obtain ⟨H, hw, hz, _⟩ := sourceReference_chart_zCoord h
  have mk (r : Zs) (hr : Prime r) (hrp : r ∣ (p : Zs))
      (hv : Vge (sourcePlace r hr) 1 (sourceRefF x)) :
      wCoord H = sourceRefF x ∧ wCoord H ≠ 0 ∧
      zCoord H = -(sourceRefS x)⁻¹ ∧ sourceRefS x ≠ 0 ∧
      Vge (sourcePlace r hr) 1 (wCoord H) ∧ sourcePlace r hr sourceD = 0 ∧
      Vge (sourcePlace r hr) ((19 * padicValRat p (sourceScalarR 9682 (x 0))) / 8 + 1)
        (sourceScalarZ x) := by
    have hD := sourcePlace_D_eq_zero p hr hrp (by omega)
    have hw₀ : wCoord H ≠ 0 := hw ▸ hf
    have hH : Vge (sourcePlace r hr) 1 (wCoord H) := hw ▸ hv
    have hA : 0 ≤ sourcePlace r hr (-sourceD) := by simp [hD]
    have hHW := mem_W1_of_reciprocal_order (sourcePlace r hr) (Or.inr hw₀) hH
    have hS : sourceRefS x ≠ 0 := by
      intro he
      have hz₀ : zCoord H = 0 := by simp [hz, he]
      have hzero := zCoord_injOn hA hHW (zero_mem_W1 _) (hz₀.trans zCoord_zero.symm)
      exact hw₀ (by rw [hzero]; rfl)
    exact ⟨hw, hw₀, hz, hS, hH, hD, sourceScalarZ_place_vge_consumed h hp hr hrp⟩
  rcases hsplit with hv | hv
  · exact ⟨π, hπ, hπp, H, mk π hπ hπp hv⟩
  · exact ⟨star π, prime_star hπ, star_dvd_natCast hπp, H,
      mk _ _ (star_dvd_natCast hπp) hv⟩

/-- The exact scalar ratio is the logarithmic index ratio: at a place over
`p` the plain parameter ratio `z(S - P) / z(H)` equals the stored scalar `Z`
times a unit congruent to one modulo the fourth power. -/
theorem sourceScalarIndex_vge {p : ℕ} [Fact p.Prime] (hp : 5 < p) {π : Zs}
    (hπ : Prime π) (hπp : π ∣ (p : Zs)) (hD : 0 ≤ sourcePlace π hπ sourceD)
    {H U : Point sourceCurve} (hH₀ : wCoord H ≠ 0) (hU₀ : U = 0 ∨ wCoord U ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hU : Vge (sourcePlace π hπ) 1 (wCoord U))
    {m a : ℤ} (hm : m ≠ 0) (hHidx : (2 : ℤ) • H = m • sourcePoint)
    (hidx : U = (a - 1) • sourcePoint) {x : Fin 258 → ℚ}
    (hZ : zCoord U / zCoord H = sourceScalarZ x) {d : ℤ}
    (hZd : Vge (sourcePlace π hπ) d (sourceScalarZ x)) :
    Vge (sourcePlace π hπ) d ((a - 1 : ℤ) : SourceField) := by
  let v := sourcePlace π hπ
  have hp2 : p ≠ 2 := by omega
  have hrel : m • U = (2 * (a - 1)) • H :=
    source_index_relation (H := H) (U := U) hHidx hidx
  obtain ⟨r, e, hr4, hre, heq⟩ := sourcePlainRatio_of_relation_error_order hp hπ hπp hD
    hH₀ hU₀ hH hU hm hrel
  have hone : v (1 + e) = 0 := val_one_add (hre.mono (by omega))
  have heq' : sourceScalarZ x =
      ((2 * (a - 1) : ℤ) : SourceField) / (m : SourceField) * (1 + e) := by
    rw [← hZ]
    exact heq
  have hne : (1 + e) ≠ 0 := one_add_ne_zero (hre.mono (by omega))
  have hsplit : sourceScalarZ x / (1 + e) =
      ((2 * (a - 1) : ℤ) : SourceField) / (m : SourceField) := by
    rw [heq']
    field_simp
  have hdiv : Vge v d (((2 * (a - 1) : ℤ) : SourceField) / (m : SourceField)) := by
    have h1 := Vge.div_unit hZd hone
    rwa [hsplit] at h1
  have hmne : (m : SourceField) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hmul := hdiv.mul (vge_intCast (v := v) m)
  rw [show ((2 * (a - 1) : ℤ) : SourceField) / (m : SourceField) * (m : SourceField) =
      ((2 * (a - 1) : ℤ) : SourceField) by field_simp, add_zero] at hmul
  have hfin := hmul.div_unit (u := (2 : SourceField)) (sourcePlace_two_eq_zero hp2 hπ hπp)
  rwa [show ((2 * (a - 1) : ℤ) : SourceField) / 2 = ((a - 1 : ℤ) : SourceField) by
    push_cast; ring] at hfin

/-- A place valuation lower bound of `k` on an integer index gives the
prime-cube divisibility used by the fixed-data argument. -/
theorem sourceInt_dvd_of_place_vge {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {π : Zs}
    (hπ : Prime π) (hπp : π ∣ (p : Zs)) (k : ℕ) {z : ℤ}
    (h : Vge (sourcePlace π hπ) (k : ℤ) (z : SourceField)) : (p : ℤ)^k ∣ z := by
  by_cases hz : z = 0
  · simp [hz]
  rw [Vge, ← map_intCast (algebraMap ℚ SourceField),
    sourcePlace_ratCast p hp2 hπ hπp (Int.cast_ne_zero.mpr hz), padicValRat.of_int] at h
  have h' : k ≤ multiplicity p z.natAbs := by exact_mod_cast WithTop.coe_le_coe.mp h
  have hd := (multiplicity_dvd_iff_le (by simpa using hz : z.natAbs ≠ 0)).mpr h'
  exact Int.dvd_natAbs.mp (by exact_mod_cast hd)

/-- Conditional scalar index divisibility at a place where the two points
are formal and the subtraction parameter agrees with the stored expression.
The bound includes the forced exponent `45988` at 149. -/
theorem sourceGapIndex_one_pow_dvd {x : Fin 258 → ℚ} (h : OldRows parameter x)
    {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149)
    {π : Zs} (hπ : Prime π) (hπp : π ∣ (p : Zs))
    {H : Point sourceCurve} (hH₀ : wCoord H ≠ 0)
    (hH : Vge (sourcePlace π hπ) 1 (wCoord H))
    (hHz : zCoord H = -(sourceRefS x)⁻¹) (hSref : sourceRefS x ≠ 0)
    (hD : 0 ≤ sourcePlace π hπ sourceD)
    (hsubD : sourceSubtractionD x ≠ 0)
    (hU₀ : (sourceBasicChart_valid parameter x h 1).point - sourcePoint = 0 ∨
      wCoord ((sourceBasicChart_valid parameter x h 1).point - sourcePoint) ≠ 0)
    (hU : Vge (sourcePlace π hπ) 1
      (wCoord ((sourceBasicChart_valid parameter x h 1).point - sourcePoint)))
    (hzU : zCoord ((sourceBasicChart_valid parameter x h 1).point - sourcePoint) =
      sourceSubtractionN x / sourceSubtractionD x)
    (htor : (2 : ℤ) • H ≠ 0) (k : ℕ)
    (hk : (k : ℤ) ≤ (19 * padicValRat p (sourceScalarR 9682 (x 0))) / 8 + 1) :
    (p : ℤ)^k ∣ (sourceGapIndex h 1 - 1) := by
  have hm : sourcePointIndex sourceIndexAndHeightPremises_proved H ≠ 0 := fun h0 =>
    htor ((sourcePointIndex_zero_iff_two_smul_eq_zero _ H).mp h0)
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
    have hratio := sourceScalarZ_eq_zCoord_ratio h hSref hHz hsubD
    rw [show zCoord U = sourceSubtractionN x / sourceSubtractionD x from hzU, ← hratio]
  have hp5 : 5 < p := by
    rcases hp with hp | rfl
    · have := sourceContactOddRadical_prime_gt_cutoff (sourceBeta (x 0)) hp
      omega
    · norm_num
  have hp2 : p ≠ 2 := by omega
  have hZd := (sourceScalarZ_place_vge_consumed h hp hπ hπp).mono hk
  have hidxVal := sourceScalarIndex_vge hp5 hπ hπp hD hH₀ hU₀ hH hU
    hm hHidx hidx hZ hZd
  exact sourceInt_dvd_of_place_vge hp2 hπ hπp k hidxVal

/-- Numerical lower bounds for the two uses of scalar index divisibility. -/
theorem sourceScalarIndex_exponent_of_consumed_prime (X : ℚ) (p : ℕ)
    (hp : p ∈ (sourceContactOddRadical (sourceBeta X)).primeFactors ∨ p = 149) :
    (if p = 149 then 45988 else 3 : ℤ) ≤
      19 * padicValRat p (sourceScalarR 9682 X) / 8 + 1 := by
  rcases hp with hrad | rfl
  · have hcut := sourceContactOddRadical_prime_gt_cutoff _ hrad
    have hn : p ≠ 149 := by omega
    rw [ite_eq_right hn, sourceScalarR_valuation_of_radical 9682 X hrad]
    have hpos := (sourceRNormalizer_positive_odd_of_radical X hrad).1
    omega
  · rw [ite_eq_left rfl, sourceScalarR_valuation]
    split <;> norm_num

/-- After selecting the formal reference place from the rows, the remaining
inputs are the geometric facts about subtraction at that place and the
reference point's nonzero doubled index. -/
theorem sourceGapIndex_one_pow_dvd_of_subtraction {x : Fin 258 → ℚ}
    (h : OldRows parameter x) {p : ℕ} [Fact p.Prime]
    (hp : p ∈ (sourceContactOddRadical (sourceBeta (x 0))).primeFactors ∨ p = 149)
    (hsubD : sourceSubtractionD x ≠ 0)
    (hgeom : ∀ (π : Zs) (hπ : Prime π), π ∣ (p : Zs) →
      ∀ H : Point sourceCurve, wCoord H = sourceRefF x →
        Vge (sourcePlace π hπ) 1 (wCoord H) →
      let U := (sourceBasicChart_valid parameter x h 1).point - sourcePoint
      ((2 : ℤ) • H ≠ 0) ∧ (U = 0 ∨ wCoord U ≠ 0) ∧
      Vge (sourcePlace π hπ) 1 (wCoord U) ∧
      zCoord U = sourceSubtractionN x / sourceSubtractionD x) :
    (p : ℤ)^(if p = 149 then 45988 else 3 : ℕ) ∣ (sourceGapIndex h 1 - 1) := by
  obtain ⟨π, hπ, hπp, H, hw, hw₀, hz, hS, hH, hD, _⟩ :=
    sourceScalar_exists_reference_place h hp
  obtain ⟨htor, hU₀, hU, hzU⟩ := hgeom π hπ hπp H hw hH
  have hk := sourceScalarIndex_exponent_of_consumed_prime (x 0) p hp
  apply sourceGapIndex_one_pow_dvd h hp hπ hπp hw₀ hH hz hS
    (le_of_eq hD.symm) hsubD hU₀ hU hzU htor
  by_cases he : p = 149 <;> simpa [he] using hk

end
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
