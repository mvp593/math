import ArtinPrimitiveRoots.Theta.CoverAdelicPart6

set_option autoImplicit false

open NumberField IsDedekindDomain
open Filter Topology
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F} {A : AddCharData F}

/-- Exterior generator tuples and their rational S/exterior decomposition. -/
structure adelicCoverAux_CoverExteriorBase (B : adelicCoverAux_CoverQuotientBase D S H)
    (E : adelicCoverAux_CoverEmbeddingBase B) (U : adelicCoverAux_CoverSubgroupBase B E)
    (R : adelicCoverAux_CoverRationalBase B) (T : adelicCoverAux_CoverSTupleBase B) where
  nRP : Multiplicative F →* adelicCoverAux_CoverRP B.family
  aRP : Fˣ → adelicCoverAux_CoverRP B.family
  wRP : adelicCoverAux_CoverRP B.family
  nF : ∀ x : F, ∀ v : FinPlace F,
    nRP (Multiplicative.ofAdd x) (.inl v) = if v ∉ S.Sf then
      (B.family.loc v).n (Multiplicative.ofAdd (algebraMap F _ x)) else 1
  nC : ∀ x : F, ∀ w, nRP (Multiplicative.ofAdd x) (.inr w) = 1
  aF : ∀ u : Fˣ, ∀ v : FinPlace F,
    aRP u (.inl v) = if v ∉ S.Sf then (B.family.loc v).a (toLoc v u) else 1
  aC : ∀ u : Fˣ, ∀ w, aRP u (.inr w) = 1
  wF : ∀ v : FinPlace F, wRP (.inl v) = if v ∉ S.Sf then (B.family.loc v).w else 1
  wC : ∀ w, wRP (.inr w) = 1
  rat_upper : ∀ x : F, R.ratRP (upperGL x) =
    T.nRP (Multiplicative.ofAdd (S.diag x)) * nRP (Multiplicative.ofAdd x)
  rat_diag : ∀ u : Fˣ, R.ratRP (diagGL u) = T.aRP (S.diagU u) * aRP u
  rat_weyl : R.ratRP weylGL = T.wRP * wRP
  w_mem : B.quotient.q wRP ∈ U.Kext
  a_unit : ∀ u ∈ S.US, B.quotient.q (aRP u) ∈ U.Kext

/-- Projection to the finite places outside S. -/
theorem adelicCoverAux_exteriorProjection (B : adelicCoverAux_CoverQuotientBase D S H) :
    ∃ p : adelicCoverAux_CoverRP B.family →* adelicCoverAux_CoverRP B.family,
      (∀ x v, p x (.inl v) = if v ∉ S.Sf then x (.inl v) else 1) ∧
      ∀ x w, p x (.inr w) = 1 := by
  classical
  let C := B.family
  let f : adelicCoverAux_CoverRP C → adelicCoverAux_CoverRP C := fun x =>
    ⟨fun p => match p with
      | .inl v => if v ∉ S.Sf then x (.inl v) else 1
      | .inr _ => 1, by
      filter_upwards [x.2] with p hp
      cases p with
      | inl v =>
        change (if v ∉ S.Sf then x (.inl v) else 1) ∈ adelicCoverAux_coverFamilyReference C v
        change x (.inl v) ∈ adelicCoverAux_coverFamilyReference C v at hp
        by_cases hv : v ∉ S.Sf
        · simpa only [ite_eq_left hv] using hp
        · simp only [ite_eq_right hv, OneMemClass.one_mem]
      | inr w =>
        simp [ArtinPrimitiveRoots.Proofs.th_cover_sol.RestrictedCentral.reference]⟩
  let p : adelicCoverAux_CoverRP C →* adelicCoverAux_CoverRP C := {
    toFun := f
    map_one' := by
      apply RestrictedProduct.ext
      intro i
      cases i with
      | inl v =>
        change (if v ∉ S.Sf then (1 : (C.loc v).L) else 1) = 1
        split_ifs <;> rfl
      | inr w => rfl
    map_mul' := by
      intro x y
      apply RestrictedProduct.ext
      intro i
      cases i with
      | inl v =>
        change (if v ∉ S.Sf then x (.inl v) * y (.inl v) else 1) =
          (if v ∉ S.Sf then x (.inl v) else 1) *
            (if v ∉ S.Sf then y (.inl v) else 1)
        split_ifs <;> simp
      | inr w =>
        change (1 : PGL2 ℂ) = 1 * 1
        rw [one_mul]
  }
  exact ⟨p, fun _ _ => rfl, fun _ _ => rfl⟩

end ArtinPrimitiveRoots.A1.Theta
