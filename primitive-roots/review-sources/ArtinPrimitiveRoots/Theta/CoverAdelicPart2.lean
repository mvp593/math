import ArtinPrimitiveRoots.Theta.CoverAdelicPart1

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

/-- Rational section tuples lie in the tame reference subgroups almost everywhere. -/
theorem adelicCoverAux_coverFamily_rational_restricted (C : adelicCoverAux_CoverLocalFamily D S H)
    (γ : GL (Fin 2) F) :
    Set.Finite {v : FinPlace F | ∃ hv : v ∉ S.Sf,
      (C.loc v).sec
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) γ) ∉
      (C.tame v hv).Kmax} := by
  classical
  let good : GL (Fin 2) F → Prop := fun k =>
    ∀ᶠ v : FinPlace F in cofinite, ∀ hv : v ∉ S.Sf,
      (C.loc v).sec
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) k) ∈
      (C.tame v hv).Kmax
  have hmul (g h : GL (Fin 2) F) (hg : good g) (hh : good h) : good (g * h) := by
    have hc : ∀ᶠ v : FinPlace F in cofinite, kpCocycle D H v
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g)
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h) = 1 :=
      Filter.eventually_cofinite.mpr (adelicCoverAux_global_kpCocycle_product D H g h).1
    filter_upwards [hg, hh, hc] with v hgv hhv hcv
    intro hv
    have heq := (C.loc v).sec_mul
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g)
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h)
    rw [hcv, map_one, one_mul] at heq
    rw [Matrix.GeneralLinearGroup.map_mul, ← heq]
    exact (C.tame v hv).Kmax.mul_mem (hgv hv) (hhv hv)
  have hscalar (c : Fˣ) : good (Matrix.GeneralLinearGroup.scalar (Fin 2) c) := by
    apply Filter.Eventually.of_forall
    intro v hv
    rw [Matrix.GeneralLinearGroup.map_scalar, (C.loc v).sec_scalar]
    exact (C.tame v hv).Kmax.one_mem
  have hupper (t : F) : good (upperM F t) := by
    filter_upwards
      [ArtinPrimitiveRoots.Proofs.th_cover_sol.rational_eventually_integral (R := 𝓞 F) t]
      with v ht
    intro hv
    have heq : Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F))
        (upperM F t) = upperM (v.adicCompletion F)
          (algebraMap F (v.adicCompletion F) t) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.map_apply, upperM]
    rw [heq, ← (C.loc v).sec_n]
    exact (C.tame v hv).n_mem _ ht
  have hdiag (u : Fˣ) : good (diagM F u) := by
    filter_upwards
      [ArtinPrimitiveRoots.Proofs.th_cover_sol.rationalUnit_eventually_integral
        (R := 𝓞 F) u] with v hu
    intro hv
    have heq : Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F))
        (diagM F u) = diagM (v.adicCompletion F) (toLoc v u) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.map_apply, diagM, toLoc]
    rw [heq, ← (C.loc v).sec_a]
    exact (C.tame v hv).a_mem _ hu.1 hu.2
  have hweyl : good (weylM F) := by
    apply Filter.Eventually.of_forall
    intro v hv
    have heq : Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F))
        (weylM F) = weylM (v.adicCompletion F) := by
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.GeneralLinearGroup.map_apply, weylM]
    rw [heq, ← (C.loc v).sec_w]
    exact (C.tame v hv).w_mem
  have hγ : good γ := by
    rcases adelicCoverAux_cover_global_factorization γ with ⟨c, y, t, hγ⟩ | ⟨c, t, y, u, hγ⟩
    · rw [hγ]
      exact hmul _ _ (hmul _ _ (hscalar c) (hdiag y)) (hupper t)
    · rw [hγ]
      exact hmul _ _
        (hmul _ _ (hmul _ _ (hmul _ _ (hscalar c) (hupper t)) (hdiag y)) hweyl)
        (hupper u)
  simpa only [not_forall] using Filter.eventually_cofinite.mp hγ

abbrev adelicCoverAux_CoverRP (C : adelicCoverAux_CoverLocalFamily D S H) :=
  ArtinPrimitiveRoots.Proofs.th_cover_sol.RestrictedCentral.RP
    (H := fun _ : InfinitePlace F => PGL2 ℂ) (adelicCoverAux_coverFamilyReference C)

/-- Rational section tuples and their actual homomorphic image in the central quotient. -/
structure adelicCoverAux_CoverRationalBase (B : adelicCoverAux_CoverQuotientBase D S H) where
  ratRP : GL (Fin 2) F → adelicCoverAux_CoverRP B.family
  rat : GL (Fin 2) F →* B.quotient.Q
  q_ratRP : ∀ γ, B.quotient.q (ratRP γ) = rat γ
  compF : ∀ v γ, ratRP γ (.inl v) =
    (B.family.loc v).sec
      (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) γ)
  compC : ∀ w γ, ratRP γ (.inr w) =
    QuotientGroup.mk (Matrix.GeneralLinearGroup.map w.embedding γ)
  rat_scalar : ∀ c : Fˣ, rat (Matrix.GeneralLinearGroup.scalar (Fin 2) c) = 1

theorem adelicCoverAux_exists_coverRationalBase (B : adelicCoverAux_CoverQuotientBase D S H) :
    Nonempty (adelicCoverAux_CoverRationalBase B) := by
  classical
  let C := B.family
  let t : GL (Fin 2) F → adelicCoverAux_CoverRP C := fun γ =>
    ⟨fun p => match p with
      | .inl v => (C.loc v).sec
          (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) γ)
      | .inr w => QuotientGroup.mk (Matrix.GeneralLinearGroup.map w.embedding γ), by
      apply Filter.eventually_cofinite.mpr
      refine ((adelicCoverAux_coverFamily_rational_restricted C γ).image
        (Sum.inl : FinPlace F → Place F)).subset ?_
      intro p hp
      cases p with
      | inl v =>
        by_cases hv : v ∉ S.Sf
        · refine ⟨v, ⟨hv, ?_⟩, rfl⟩
          simpa only [Set.mem_ofPred_eq, SetLike.mem_coe,
            ArtinPrimitiveRoots.Proofs.th_cover_sol.RestrictedCentral.reference,
            adelicCoverAux_coverFamilyReference, dite_eq_left hv] using hp
        · have hvS : v ∈ S.Sf := by simpa using hv
          simp [ArtinPrimitiveRoots.Proofs.th_cover_sol.RestrictedCentral.reference,
            adelicCoverAux_coverFamilyReference, hvS] at hp
      | inr w =>
        simp [ArtinPrimitiveRoots.Proofs.th_cover_sol.RestrictedCentral.reference] at hp⟩
  have ht_scalar (c : Fˣ) : t (Matrix.GeneralLinearGroup.scalar (Fin 2) c) = 1 := by
    apply RestrictedProduct.ext
    intro p
    cases p with
    | inl v =>
      change (C.loc v).sec
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F))
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) = 1
      rw [Matrix.GeneralLinearGroup.map_scalar, (C.loc v).sec_scalar]
    | inr w =>
      change (QuotientGroup.mk
        (Matrix.GeneralLinearGroup.map w.embedding
          (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) : PGL2 ℂ) = 1
      rw [Matrix.GeneralLinearGroup.map_scalar]
      apply (QuotientGroup.eq_one_iff _).mpr
      rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]
      exact ⟨Units.map w.embedding c, rfl⟩
  let r : GL (Fin 2) F →* B.quotient.Q := {
    toFun := fun γ => B.quotient.q (t γ)
    map_one' := by
      have ht_one : t 1 = 1 := by simpa only [map_one] using ht_scalar 1
      rw [ht_one, map_one]
    map_mul' := by
      intro g h
      rw [← map_mul]
      symm
      apply (B.quotient.q_eq _ _).mpr
      obtain ⟨hfinite, hprod⟩ := adelicCoverAux_global_kpCocycle_product D H g h
      refine ⟨fun v => kpCocycle D H v
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g)
        (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h),
        hfinite, hprod, ?_, ?_⟩
      · intro v
        change (C.loc v).sec
          (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g) *
            (C.loc v).sec
              (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h) =
          (C.loc v).z (kpCocycle D H v
            (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) g)
            (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) h)) *
              (C.loc v).sec
                (Matrix.GeneralLinearGroup.map (algebraMap F (v.adicCompletion F)) (g * h))
        rw [Matrix.GeneralLinearGroup.map_mul]
        exact (C.loc v).sec_mul _ _
      · intro w
        change (QuotientGroup.mk (Matrix.GeneralLinearGroup.map w.embedding g) : PGL2 ℂ) *
          QuotientGroup.mk (Matrix.GeneralLinearGroup.map w.embedding h) =
            QuotientGroup.mk (Matrix.GeneralLinearGroup.map w.embedding (g * h))
        rw [Matrix.GeneralLinearGroup.map_mul, QuotientGroup.mk_mul]
  }
  refine ⟨{
    ratRP := t
    rat := r
    q_ratRP := fun _ => rfl
    compF := fun _ _ => rfl
    compC := fun _ _ => rfl
    rat_scalar := ?_
  }⟩
  intro c
  change B.quotient.q (t (Matrix.GeneralLinearGroup.scalar (Fin 2) c)) = 1
  rw [ht_scalar, map_one]


end ArtinPrimitiveRoots.A1.Theta
