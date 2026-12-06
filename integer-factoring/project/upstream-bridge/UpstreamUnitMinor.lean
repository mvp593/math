/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateMinorCertificate
import UpstreamAffineUnits
import UpstreamRootBridge
import Cogentic.ArchSolve
import Cogentic.FieldSpecialization
import Cogentic.SelectedMinor

namespace IntegerFactoring

open Cogentic
open NumberField
open scoped BigOperators Matrix NumberField

private theorem observedMinor_basis_factor {dim : Nat} {L : Type*} [AddCommGroup L] [Module ℤ L]
    (basis : Module.Basis (Fin dim) ℤ L) (obs : L →ₗ[ℤ] (Fin dim → ℝ)) (v : Fin dim → L) :
    (show Matrix (Fin dim) (Fin dim) ℝ from fun i j => obs (v j) i) =
      (show Matrix (Fin dim) (Fin dim) ℝ from fun i j => obs (basis j) i) *
        (basis.toMatrix v).map (Int.castRingHom ℝ) := by
  ext i j
  have hv := congrFun (congrArg obs (basis.sum_repr (v j))) i
  change obs (v j) i = ∑ k, obs (basis k) i * ((basis.repr (v j) k : ℤ) : ℝ)
  simpa only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, zsmul_eq_mul, Pi.mul_apply,
    Pi.intCast_apply, mul_comm] using hv.symm

theorem signedObservedMinor_integer_det_ne_zero {dim : Nat} {L : Type*} [AddCommGroup L] [Module ℤ L]
    (basis : Module.Basis (Fin dim) ℤ L) (obs : L →ₗ[ℤ] (Fin dim → ℝ)) (v : Fin dim → L)
    (s : ℝ) (B : Matrix (Fin dim) (Fin dim) ℝ)
    (hB : B = s • (show Matrix (Fin dim) (Fin dim) ℝ from fun i j => obs (v j) i))
    (hdet : B.det ≠ 0) : (basis.toMatrix v).det ≠ 0 := by
  intro hz
  apply hdet
  have hcast : ((basis.toMatrix v).map (Int.castRingHom ℝ)).det = 0 := by
    calc
      _ = ((basis.toMatrix v).det : ℝ) := (Int.cast_det (basis.toMatrix v)).symm
      _ = 0 := by rw [hz, Int.cast_zero]
  rw [hB, Matrix.det_smul, observedMinor_basis_factor basis obs v, Matrix.det_mul, hcast, mul_zero, mul_zero]

/-- Transfer the upstream regulator margin and integer determinant bound
through the common sign used by the local affine equations. -/
theorem signedPairedMinor_conditioning {dim degree : Nat} {K₁ K₂ : Type}
    [Field K₁] [Field K₂] [NumberField K₁] [NumberField K₂] [IsTotallyReal K₁] [IsTotallyReal K₂]
    (p₁ : Fin degree ≃ InfinitePlace K₁) (p₂ : Fin degree ≃ InfinitePlace K₂)
    (code : Fin dim ≃ Fin (degree - 1) ⊕ Fin (degree - 1))
    (basis : Module.Basis (Fin dim) ℤ (UnitClass K₁ × UnitClass K₂))
    (v : Fin dim → UnitClass K₁ × UnitClass K₂) (s H : ℝ) (hs : |s| = 1)
    (B : Matrix (Fin dim) (Fin dim) ℝ) (hdet : B.det ≠ 0) :
    let obs := observeUnitPair (orderedRealEmbeddings p₁) (orderedRealEmbeddings p₂) (pairedHelmertMatrix code)
    let U : Matrix (Fin dim) (Fin dim) ℝ := fun i j => obs (v j) i
    B = s • U → (∀ i j, |B i j| ≤ H) →
    let gap := Real.log 2 / (4 * (degree : ℝ) * ((degree : ℝ) + 1))
    gap ^ dim ≤ |B.det| ∧ |((basis.toMatrix v).det : ℝ)| ≤ (dim.factorial : ℝ) * H ^ dim / gap ^ dim := by
  intro obs U hB hheight gap
  have hnz := signedObservedMinor_integer_det_ne_zero basis obs v s B hB hdet
  have hentries (i j : Fin dim) : |U i j| ≤ H := by
    have h := hheight i j
    rw [hB, Matrix.smul_apply, smul_eq_mul, abs_mul, hs, one_mul] at h
    exact h
  have hdetEq : |B.det| = |U.det| := by
    rw [hB, Matrix.det_smul, abs_mul, abs_pow, hs, one_pow, one_mul]
  have h := paired_helmert_minor_bounds p₁ p₂ code basis v hnz H hentries
  rw [hdetEq]
  have heq : Matrix.of (fun i j => obs (v j) i) = U := by ext i j; rfl
  rw [← heq]
  simpa only [Fintype.card_fin, gap, obs] using h

/-- Obtain the regulator margin, denominator bound, and modular witness
for the local minor from its signed paired unit observations. -/
theorem exactMinorCertificate_of_pairedUnitClasses {dim degree n m target scale : Nat}
    {K₁ K₂ κ : Type} [Field K₁] [Field K₂] [NumberField K₁] [NumberField K₂]
    [IsTotallyReal K₁] [IsTotallyReal K₂]
    [Fintype κ] {θ₁ : K₁} {θ₂ : K₂} {a : κ → ℤ}
    (D : Construction.MarkRing K₁ n θ₁ m a) (E : Construction.MarkRing K₂ n θ₂ m a)
    (σ₁ : K₁ →+* ℝ) (σ₂ : K₂ →+* ℝ) (hscale : 0 < scale)
    (t : κ → ℤ) (w : Fin dim → κ → ℤ) (u₁ : (𝓞 K₁)ˣ) (u₂ : (𝓞 K₂)ˣ)
    (v₁ : Fin dim → (𝓞 K₁)ˣ) (v₂ : Fin dim → (𝓞 K₂)ˣ)
    (hu₁ : (u₁ : K₁) = (target : K₁) ^ scale * ∏ j, ((a j : K₁) - θ₁) ^ (t j))
    (hu₂ : (u₂ : K₂) = ∏ j, ((a j : K₂) - θ₂) ^ (t j))
    (hv₁ : ∀ i, (v₁ i : K₁) = ∏ j, ((a j : K₁) - θ₁) ^ (w i j))
    (hv₂ : ∀ i, (v₂ i : K₂) = ∏ j, ((a j : K₂) - θ₂) ^ (w i j))
    (basis : Module.Basis (Fin dim) ℤ (UnitClass K₁ × UnitClass K₂))
    (p₁ : Fin degree ≃ InfinitePlace K₁) (p₂ : Fin degree ≃ InfinitePlace K₂)
    (code : Fin dim ≃ Fin (degree - 1) ⊕ Fin (degree - 1))
    (s H : ℝ) (hs : |s| = 1)
    (B : Matrix (Fin dim) (Fin dim) ℝ) (b : Fin dim → ℝ) (hdet : B.det ≠ 0)
    (hBentry : ∀ i j, |B i j| ≤ H) :
    let obs := observeUnitPair (orderedRealEmbeddings p₁) (orderedRealEmbeddings p₂) (pairedHelmertMatrix code)
    let T := (unitClass u₁, unitClass u₂)
    let V (i : Fin dim) := (unitClass (v₁ i), unitClass (v₂ i))
    let gap := (Real.log 2 / (4 * (degree : ℝ) * ((degree : ℝ) + 1))) ^ dim
    B = s • (show Matrix (Fin dim) (Fin dim) ℝ from fun i j => obs (V j) i) →
    b = s • (-obs T) →
    gap ≤ |B.det| ∧ ∃ x : Fin dim → ℚ, B *ᵥ (fun j => (x j : ℝ)) = b ∧
      let den := commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))
      (den : ℝ) ≤ (dim.factorial : ℝ) * H ^ dim / gap ∧
      (target : ZMod n) ^ (2 * (scale * den)) = 1 := by
  intro obs T V gap hB hb
  have hnz := signedObservedMinor_integer_det_ne_zero basis obs V s B hB hdet
  obtain ⟨hgap, hindex⟩ := signedPairedMinor_conditioning p₁ p₂ code basis V s H hs B hdet hB hBentry
  obtain ⟨x, hcoords, hreal, hdvd⟩ := exact_archimedean_coordinates basis V T obs hnz
  let m' := Finset.univ.lcm (fun i => (x i).den)
  obtain ⟨hmpos, c, _, hclear⟩ :=
    Reconstruction.clear_linear_system (fun i j => basis.repr (V j) i) (basis.repr T) x hcoords
  have hclass : latticeRelation (m' : ℤ) T c V := by
    unfold latticeRelation
    apply basis.equivFun.injective
    ext i
    simpa [Module.Basis.equivFun_apply, m', mul_comm] using hclear i
  have hObs : (show Matrix (Fin dim) (Fin dim) ℝ from fun i j => obs (V j) i) *ᵥ
      (fun j => (x j : ℝ)) = -obs T := by
    funext i
    change (∑ j, obs (V j) i * (x j : ℝ)) = -(obs T i)
    exact eq_neg_of_add_eq_zero_right (hreal i)
  have hsolve : B *ᵥ (fun j => (x j : ℝ)) = b := by
    rw [hB, Matrix.smul_mulVec, hObs, hb]
  obtain ⟨_, horder⟩ := Construction.MarkRing.order_from_affine_classes D E σ₁ σ₂ target scale
    hscale t w u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂ m' c hclass hmpos
  refine ⟨hgap, x, hsolve, ?_⟩
  rw [commonDenominator_ofFn_eq_lcm]
  have hden : m' ≤ (basis.toMatrix V).det.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hnz) hdvd
  have hdenReal : (m' : ℝ) ≤ ((basis.toMatrix V).det.natAbs : ℝ) := Nat.cast_le.mpr hden
  rw [Nat.cast_natAbs, Int.cast_abs] at hdenReal
  exact ⟨hdenReal.trans hindex, horder⟩

/-- Certify an actual selection of columns from the executable affine
family using the unit words on those same retained marks. -/
theorem selectedCandidateMinor_unitCertificate {s : Marking.Input} {rel : Marking.Relations} {dim : Nat}
    {marks : List RelationColumn} {rows : List RelationEquation} {family : AffineRelationFamily}
    (hm : candidateMarkedRows s.n s.target (s.first, s.second) = some (marks, rows))
    (hf : candidateFiniteFamily s.n s.target (s.first, s.second) = some (marks, family))
    (hmarked : Marking.stageOne s = some rel)
    (hpos : marks.map Prod.fst = rel.marks.map Int.ofNat) (hw : marks.length = rel.marks.length)
    (hbase : ∀ q, q ∈ s.base ↔ q ∈ candidateFactorBase s.n (candidateSieveModulus s.n (s.first, s.second)))
    (hd : 0 < s.degree) (hA : 0 < s.A) (hp : 0 < s.target)
    {K₁ K₂ : Type} [Field K₁] [Field K₂] [NumberField K₁] [NumberField K₂]
    [IsTotallyReal K₁] [IsTotallyReal K₂]
    (θ₁ : K₁) (θ₂ : K₂)
    (h₁ : (Marking.polynomial s.first).eval₂ (Int.castRingHom K₁) θ₁ = 0)
    (h₂ : (Marking.polynomial s.second).eval₂ (Int.castRingHom K₂) θ₂ = 0)
    (p₁ : Fin s.degree ≃ InfinitePlace K₁) (p₂ : Fin s.degree ≃ InfinitePlace K₂)
    (D : Construction.MarkRing K₁ s.n θ₁ s.m (fun j : Fin rel.marks.length => (rel.marks.get j : ℤ)))
    (E : Construction.MarkRing K₂ s.n θ₂ s.m (fun j : Fin rel.marks.length => (rel.marks.get j : ℤ)))
    (hclean : ∀ row ∈ s.rows, row.q = s.target → row ∈ s.clean)
    (hsplit : let f := Marking.polynomial s.first
      (¬ (s.target : ℤ) ∣ f.leadingCoeff) ∧ ∃ (m : Nat) (rs : Fin m → ℤ),
        f.map (Int.castRingHom (ZMod s.target)) =
          (Polynomial.C f.leadingCoeff * ∏ j, (Polynomial.X - Polynomial.C (rs j))).map
            (Int.castRingHom (ZMod s.target)))
    (hdim : dim = 2 * s.degree - 2)
    (indices : List Nat) (hindices : indices ∈ logarithmicMinorSelections dim family.2.2.length)
    (observations : Fin dim → List ℝ) (H : ℝ) :
    let M := pairedHelmertMatrix (concreteRowCode s.degree) *
      markLogs (orderedRealEmbeddings p₁) (orderedRealEmbeddings p₂)
        (fun j : Fin rel.marks.length => (rel.marks.get j : K₁) - θ₁)
        (fun j : Fin rel.marks.length => (rel.marks.get j : K₂) - θ₂) s.A
    let B := exactCandidateMinorMatrix family indices observations
    let b (i : Fin dim) := -realObservationDot family.2.1 (observations i)
    let gap := (Real.log 2 / (4 * (s.degree : ℝ) * ((s.degree : ℝ) + 1))) ^ dim
    (∀ i, observations i = List.ofFn (fun j : Fin marks.length => M (Fin.cast hdim i) (Fin.cast hw j))) →
    B.det ≠ 0 → (∀ i j, |B i j| ≤ H) →
    gap ≤ |B.det| ∧ ∃ x : Fin dim → ℚ,
      B *ᵥ (fun j => (x j : ℝ)) = b ∧
      let den := commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))
      (den : ℝ) ≤ (dim.factorial : ℝ) * H ^ dim / gap ∧
      (s.target : ZMod s.n) ^ (2 * (family.1.natAbs * den)) = 1 := by
  classical
  subst dim
  intro M B b gap hobs hdet hH
  simp only [Fin.cast_eq_self] at hobs
  let dim := 2 * s.degree - 2
  let code := concreteRowCode s.degree
  let σ₁ := orderedRealEmbeddings p₁
  let σ₂ := orderedRealEmbeddings p₂
  let obs := observeUnitPair σ₁ σ₂ (pairedHelmertMatrix code)
  let sign : ℝ := unitWordSign family.1
  obtain ⟨_, _, ht, hr, _⟩ := Marking.rows_and_guards hmarked
  obtain ⟨hscale, hpart, hdirs⟩ := localAffineFamily_oriented_rows hm hf ht.symm hr hpos hw hbase
  obtain ⟨⟨u₁, u₂, hu₁, hu₂⟩, hwords⟩ :=
    localAffineFamily_unit_words hm hf hmarked ht.symm hr hpos hw hbase θ₁ θ₂ h₁ h₂ hclean hsplit
  obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hindices
  let direction (j : Fin dim) := family.2.2[indices[j.val]?.getD 0]?.getD []
  have hdir (j : Fin dim) : direction j ∈ family.2.2 := by
    have hj : j.val < indices.length := by simpa only [hlen] using j.isLt
    have hk : indices[j.val] < family.2.2.length :=
      List.mem_range.mp (hsub.subset (List.getElem_mem hj))
    simp only [direction, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem?_eq_getElem hk, List.getElem_mem]
  choose v₁ v₂ hv₁ hv₂ using fun j : Fin dim => hwords (direction j) (hdir j)
  let t := orientedMarkCoefficients hw family.1 family.2.1
  let w (j : Fin dim) := orientedMarkCoefficients hw family.1 (direction j)
  have htzero : ∑ j, t j = 0 := by
    have h := hpart 0
    change (∑ j, 1 * t j) = 0 * -(family.1.natAbs : Int) at h
    simpa only [one_mul, zero_mul] using h
  have hwzero (j : Fin dim) : ∑ k, w j k = 0 := by
    have h := hdirs (direction j) (hdir j) 0
    change (∑ k, 1 * w j k) = 0 at h
    simpa only [one_mul] using h
  have ha₁ (j : Fin rel.marks.length) : (rel.marks.get j : K₁) - θ₁ ≠ 0 := by
    have hunit := (D.mark j).isUnit.map D.inc
    rw [D.mark_field] at hunit
    simpa only [Int.cast_natCast] using hunit.ne_zero
  have ha₂ (j : Fin rel.marks.length) : (rel.marks.get j : K₂) - θ₂ ≠ 0 := by
    have hunit := (E.mark j).isUnit.map E.inc
    rw [E.mark_field] at hunit
    simpa only [Int.cast_natCast] using hunit.ne_zero
  obtain ⟨_, hwidth, _, hkernel⟩ := buildAffineRelationFamily_sound (candidateFiniteFamily_build hm hf)
  have hu (i : Fin dim) : obs (unitClass u₁, unitClass u₂) i =
      sign * realObservationDot family.2.1 (observations i) := by
    rw [hobs]
    exact orientedUnitWord_observation σ₁ σ₂ code θ₁ θ₂ ha₁ ha₂ s.A (by exact_mod_cast hA)
      hw family.1 family.2.1 hwidth s.target family.1.natAbs hp htzero u₁ u₂ hu₁ hu₂ i
  have hv (i j : Fin dim) : obs (unitClass (v₁ j), unitClass (v₂ j)) i =
      sign * realObservationDot (direction j) (observations i) := by
    rw [hobs]
    have hfirst : ((v₁ j : (𝓞 K₁)ˣ) : K₁) =
        (s.target : K₁) ^ (0 : Nat) * ∏ k, ((rel.marks.get k : K₁) - θ₁) ^ (w j k) := by
      simpa only [pow_zero, one_mul] using hv₁ j
    exact orientedUnitWord_observation σ₁ σ₂ code θ₁ θ₂ ha₁ ha₂ s.A (by exact_mod_cast hA)
      hw family.1 (direction j) (hkernel _ (hdir j)).1 s.target 0 hp (hwzero j) (v₁ j) (v₂ j) hfirst (hv₂ j) i
  have hsign : sign * sign = 1 := unitWordSign_real_mul_self family.1
  have hB : B = sign • (show Matrix (Fin dim) (Fin dim) ℝ from
      fun i j => obs (unitClass (v₁ j), unitClass (v₂ j)) i) := by
    ext i j
    change realObservationDot (direction j) (observations i) =
      sign * obs (unitClass (v₁ j), unitClass (v₂ j)) i
    rw [hv, ← mul_assoc, hsign, one_mul]
  have hb : b = sign • (-obs (unitClass u₁, unitClass u₂)) := by
    funext i
    change -realObservationDot family.2.1 (observations i) = sign * -(obs (unitClass u₁, unitClass u₂) i)
    rw [hu, ← mul_neg, ← mul_assoc, hsign, one_mul]
  exact exactMinorCertificate_of_pairedUnitClasses D E (σ₁ ⟨0, hd⟩) (σ₂ ⟨0, hd⟩) hscale t w
    u₁ u₂ v₁ v₂ (by simpa only [Int.cast_natCast] using hu₁) (by simpa only [Int.cast_natCast] using hu₂)
    (fun j => by simpa only [Int.cast_natCast] using hv₁ j) (fun j => by simpa only [Int.cast_natCast] using hv₂ j)
    (concreteUnitBasis p₁ p₂) p₁ p₂ code sign H (unitWordSign_real_abs family.1) B b hdet hH hB hb

private theorem observationSpan_reindex {a b width : Nat} (h : b = a) (rows : List RelationEquation)
    (obs : Fin a → List ℝ)
    (hspan : Submodule.span ℝ {y : Fin a → ℝ | ∃ z : List Int, z.length = width ∧
      satisfiesEquations rows z 0 ∧ y = fun i => realObservationDot z (obs i)} = ⊤) :
    Submodule.span ℝ {y : Fin b → ℝ | ∃ z : List Int, z.length = width ∧
      satisfiesEquations rows z 0 ∧ y = fun i => realObservationDot z (obs (Fin.cast h i))} = ⊤ := by
  subst b
  simpa only [Fin.cast_eq_self] using hspan

/-- A positive mark core for the constructed fields forces a verified
exponent from the local executable recovery routine. -/
theorem recoverFactoringOrder_of_upstreamCore {n target : Nat} {p : Perturbation}
    {fields : List Int × List Int} {rel : Marking.Relations}
    (hn : 1 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : p ∈ factoringCoefficientBox (factoringLog n))
    (hout : factoringCandidateFieldsOrDivisor n target p = some (.inr fields)) :
    let s := TryPair.fixedInput n target (Construction.construct n target p.1.1 p.1.2 p.2.1 p.2.2)
    ∀ x : Bool → Fin s.degree → ℝ,
      (∀ side j, let b := RootLogs.bracket s side j
        x side j ∈ Set.Icc (b.left : ℝ) (b.right : ℝ) ∧
          RootLogs.normalized s.A (s.coeffs side) (x side j) = 0) →
      Marking.stageOne s = some rel → PositiveMarkCore s rel x →
      ∃ e, recoverFactoringOrder n target fields = some (.inr e) ∧ verifyOrder n (target, e) = true := by
  classical
  intro s x hx hstage hcore
  let bits := factoringLog n
  let degree := factoringDegree bits
  let dim := candidateOrderDimension bits
  have hdegree : s.degree = degree := upstreamDegree_eq bits
  have hdim : dim = 2 * s.degree - 2 := by
    change 2 * (degree - 1) = 2 * s.degree - 2
    rw [hdegree]
    omega
  have hn0 : 0 < n := by omega
  have hd : 2 ≤ degree := by change 10004 ≤ degree at hlarge; omega
  have hsd : 2 ≤ s.degree := hdegree ▸ hd
  have hslarge : 10004 ≤ Fixed.d (n.log2 + 1) := by rw [upstreamDegree_eq]; exact hlarge
  have hA : 0 < s.A := Nat.pow_pos (by decide)
  have hp : 0 < s.target := (mem_factoringTargetPrimes.mp htarget).1.pos
  have htarget' := (upstreamTarget_mem_iff bits target).mpr htarget
  have hbox' := upstreamBox_bounds hbox
  obtain ⟨marks, rows, family, hm, hf, hpos, hw, hspan⟩ :=
    candidateFiniteSpan_of_upstreamCore hn0 hlarge htarget hout x hstage hcore
  obtain ⟨_, hfields⟩ := factoringCandidateFieldsOrDivisor_coprime hn0 hlarge htarget hout
  have hpair : fields = (s.first, s.second) := factoringCandidateFields_eq_upstream hn0 hlarge htarget hout
  have hm' : candidateMarkedRows s.n s.target (s.first, s.second) = some (marks, rows) := hpair ▸ hm
  have hf' : candidateFiniteFamily s.n s.target (s.first, s.second) = some (marks, family) := hpair ▸ hf
  have hbase (q : Nat) : q ∈ s.base ↔
      q ∈ candidateFactorBase s.n (candidateSieveModulus s.n (s.first, s.second)) :=
    upstreamFactorBase_mem_iff n target p q
  let f₁ := Construction.fieldPolynomial s false
  let f₂ := Construction.fieldPolynomial s true
  obtain ⟨hirr₁, hreal₁, p₁, h₁, himage₁⟩ :=
    Construction.constructed_field_places (u₀ := p.1.1) (u₁ := p.1.2) (v₀ := p.2.1) (v₁ := p.2.2)
      hn hslarge htarget' hbox' false
  letI : Fact (Irreducible f₁) := ⟨hirr₁⟩
  letI : IsTotallyReal (AdjoinRoot f₁) := hreal₁
  obtain ⟨hirr₂, hreal₂, p₂, h₂, himage₂⟩ :=
    Construction.constructed_field_places (u₀ := p.1.1) (u₁ := p.1.2) (v₀ := p.2.1) (v₁ := p.2.2)
      hn hslarge htarget' hbox' true
  letI : Fact (Irreducible f₂) := ⟨hirr₂⟩
  letI : IsTotallyReal (AdjoinRoot f₂) := hreal₂
  let θ₁ := AdjoinRoot.root f₁
  let θ₂ := AdjoinRoot.root f₂
  let σ₁ := orderedRealEmbeddings p₁
  let σ₂ := orderedRealEmbeddings p₂
  let D := Construction.markedRing hstage false
  let E := Construction.markedRing hstage true
  have image₁ (i : Fin s.degree) : x false i = σ₁ i θ₁ / s.A :=
    ((himage₁ i).2 _ (hx false i).1).mp (hx false i).2
  have image₂ (i : Fin s.degree) : x true i = σ₂ i θ₂ / s.A :=
    ((himage₂ i).2 _ (hx true i).1).mp (hx true i).2
  have hmat := bracketMarkMatrix_eq_field rel x θ₁ θ₂ σ₁ σ₂ image₁ image₂
  have hne (j : Fin rel.marks.length) (side : Bool) (i : Fin s.degree) :
      (rel.marks.get j : ℝ) / s.A - x side i ≠ 0 := by
    have hA' : (s.A : ℝ) ≠ 0 := by exact_mod_cast hA.ne'
    cases side
    · rw [image₁, ← sub_div]
      apply div_ne_zero _ hA'
      have hu := (D.mark j).isUnit.map D.inc
      rw [D.mark_field] at hu
      have hz := (σ₁ i).injective.ne hu.ne_zero
      simpa only [map_sub, map_intCast, map_natCast, Int.cast_natCast, map_zero] using hz
    · rw [image₂, ← sub_div]
      apply div_ne_zero _ hA'
      have hu := (E.mark j).isUnit.map E.inc
      rw [E.mark_field] at hu
      have hz := (σ₂ i).injective.ne hu.ne_zero
      simpa only [map_sub, map_intCast, map_natCast, Int.cast_natCast, map_zero] using hz
  let roots (side : Bool) (j : Fin degree) := (s.A : ℝ) * x side (Fin.cast hdegree.symm j)
  have hroots (side : Bool) := upstreamPhysicalRoots_in_candidateBrackets hn0 hlarge htarget hout side (x side) (hx side)
  have hobs {d : Nat} (hd' : d = 2 * s.degree - 2) (i : Fin d) :
      List.ofFn (fun j : Fin marks.length => exactCandidateLogEntry roots marks[j].1 i.val) =
        List.ofFn (fun j : Fin marks.length => bracketMarkMatrix s rel x (Fin.cast hd' i) (Fin.cast hw j)) := by
    apply congrArg List.ofFn
    funext j
    exact candidateLogEntries_eq_upstream hdegree hd' hw hpos x hA hsd hne i j
  have localSpan : Submodule.span ℝ {y : Fin dim → ℝ | ∃ z : List Int, z.length = marks.length ∧
      satisfiesEquations rows z 0 ∧ y = fun i => realObservationDot z
        (List.ofFn (fun j : Fin marks.length => exactCandidateLogEntry roots marks[j].1 i.val))} = ⊤ := by
    simp_rw [hobs hdim]
    exact observationSpan_reindex hdim rows _ hspan
  obtain ⟨hclean, hsplit⟩ := constructedUnitTargetData (by omega : 3 ≤ Fixed.d (n.log2 + 1))
    htarget' p.1.1 p.1.2 p.2.1 p.2.2
  obtain ⟨e, he, _, hv⟩ := recoverFactoringOrder_of_paired_rank hn hlarge htarget hbox hfields hm hf
    roots hroots localSpan (by
      intro d hd' indices hindices B b hdet
      have hdCast : d = 2 * s.degree - 2 := hd'.trans hdim
      have hselection : indices ∈ logarithmicMinorSelections d family.2.2.length := hd'.symm ▸ hindices
      obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hselection
      have hidx (j : Nat) (hj : j ∈ indices) := List.mem_range.mp (hsub.subset hj)
      obtain ⟨hentry, _⟩ := candidateExactMinor_entry_envelope hm hf hd roots
        (fun side j => (hroots side j).1) indices hlen hidx
      have Hobs (i : Fin d) := hobs hdCast i
      simp only [hmat] at Hobs
      have hcert := selectedCandidateMinor_unitCertificate hm' hf' hstage hpos hw hbase (by omega)
        hA hp θ₁ θ₂ h₁ h₂ p₁ p₂ D E hclean hsplit hdCast indices hselection _ _ Hobs hdet hentry
      dsimp only [B, b]
      have hnEq : s.n = n := rfl
      have htargetEq : s.target = target := rfl
      subst d
      obtain ⟨hgap, q, hsol, hden, hpow⟩ := hcert
      refine ⟨?_, q, ?_, ?_, ?_⟩
      · simpa only [hdegree, degree, bits] using hgap
      · exact hsol
      · simpa only [hdegree, degree, bits, Fin.cast_eq_self] using hden
      · have transport {a b t e : Nat} (h : a = b)
            (he : (t : ZMod a) ^ e = 1) : (t : ZMod b) ^ e = 1 := by
          subst b
          exact he
        apply transport hnEq
        simpa only [htargetEq, Fin.cast_eq_self] using hpow)
  exact ⟨e, he, hv⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
