import ArtinPrimitiveRoots.Hecke.DictionaryPart1

set_option autoImplicit false

open scoped NumberField
open NumberField IsDedekindDomain Topology Filter

noncomputable section

namespace ArtinPrimitiveRoots.Dictionary

open ArtinPrimitiveRoots.A1 ArtinPrimitiveRoots.Hecke ClassFieldTheory

variable {F : Type} [Field F] [NumberField F]


/-- `modulusIdeal m` is nonzero. -/
theorem modulusIdeal_ne_bot (m : RayClassModulus F) : modulusIdeal m ≠ ⊥ := by
  change HKDICTRay.modulusIdealOf m.finitePart ≠ ⊥
  exact HKDICTRay.modulusIdealOf_ne_bot m.finitePart

/-- The norm of every ray modulus is positive. -/
theorem modulusNorm_pos (m : RayClassModulus F) : 0 < modulusNorm m :=
  HKDICTRay.modulusNorm_pos m

/-- The norm of every ray modulus is at least one. -/
theorem modulusNorm_one_le (m : RayClassModulus F) : 1 ≤ modulusNorm m :=
  HKDICTRay.modulusNorm_one_le m

/-- The exponent of a prime in `modulusIdeal m` is its finite-part exponent. -/
theorem idealExp_modulusIdeal (m : RayClassModulus F) (v : FinPlace F) :
    A1.idealExp v (modulusIdeal m) = m.finitePart v := by
  simpa [modulusIdeal, HKDICTRay.modulusIdealOf] using
    (HKDICTRay.idealExp_modulusIdealOf m.finitePart v)

/-- `N𝔪 = N(modulusIdeal 𝔪)`. Consumer: A2 `zf:convexity` (with `kummer_conductor`). -/
theorem modulusNorm_eq_absNorm (m : RayClassModulus F) :
    modulusNorm m = Ideal.absNorm (modulusIdeal m) := by
  classical
  simp [modulusNorm, modulusIdeal, Finsupp.prod, map_prod, map_pow]

theorem heckeDictionaryAux_modulusIdeal_antitone {n m : RayClassModulus F} (h : n ≤ m) :
    modulusIdeal m ≤ modulusIdeal n := by
  classical
  let d := m.finitePart - n.finitePart
  have hd : n.finitePart + d = m.finitePart := by
    ext v
    exact Nat.add_sub_of_le (h.1 v)
  unfold modulusIdeal
  rw [← hd, Finsupp.prod_add_index' (h_zero := by intro v; simp)
    (h_add := by intro v a b; simp [pow_add])]
  exact Ideal.mul_le_left

theorem heckeDictionaryAux_modulusNorm_mono {n m : RayClassModulus F} (h : n ≤ m) :
    modulusNorm n ≤ modulusNorm m := by
  have hdiv : modulusNorm n ∣ modulusNorm m := by
    rw [modulusNorm_eq_absNorm, modulusNorm_eq_absNorm]
    exact Ideal.absNorm_dvd_absNorm_of_le (heckeDictionaryAux_modulusIdeal_antitone h)
  have hmpos : 0 < modulusNorm m := modulusNorm_pos m
  exact Nat.le_of_dvd hmpos hdiv

def heckeDictionaryAux_rayModulusWeight (m : RayClassModulus F) : ℕ :=
  m.finitePart.sum (fun _ e => e) + m.infinitePart.card

theorem heckeDictionaryAux_rayModulusWeight_strict_mono {n m : RayClassModulus F} (h : n ≤ m)
    (hne : n ≠ m) : heckeDictionaryAux_rayModulusWeight n < heckeDictionaryAux_rayModulusWeight m := by
  classical
  have hcard : n.infinitePart.card ≤ m.infinitePart.card := Finset.card_le_card h.2
  by_cases hfin : n.finitePart = m.finitePart
  · have hinf : n.infinitePart ≠ m.infinitePart := by
      intro hinf
      apply hne
      cases n
      cases m
      simp_all
    have hnot : ¬m.infinitePart ⊆ n.infinitePart := by
      intro hmn
      exact hinf (Finset.Subset.antisymm h.2 hmn)
    have hcard' : n.infinitePart.card < m.infinitePart.card :=
      Finset.card_lt_card ⟨h.2, hnot⟩
    have hsumEq : n.finitePart.sum (fun _ e => e) = m.finitePart.sum (fun _ e => e) :=
      congrArg (fun d : HeightOneSpectrum (𝓞 F) →₀ ℕ => d.sum (fun _ e => e)) hfin
    unfold heckeDictionaryAux_rayModulusWeight
    omega
  · let d := m.finitePart - n.finitePart
    have hd : n.finitePart + d = m.finitePart := by
      ext v
      exact Nat.add_sub_of_le (h.1 v)
    have hd0 : d ≠ 0 := by
      intro hz
      apply hfin
      calc
        n.finitePart = n.finitePart + d := by simp [hz]
        _ = m.finitePart := hd
    have hdsum : 0 < d.sum (fun _ e => e) := by
      apply Finsupp.sum_pos _ hd0
      intro v hv
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
    have hsum' : n.finitePart.sum (fun _ e => e) + d.sum (fun _ e => e) =
        m.finitePart.sum (fun _ e => e) := by
      rw [← hd, Finsupp.sum_add_index' (h_zero := by intro v; rfl)
        (h_add := by intro v a b; rfl)]
    unfold heckeDictionaryAux_rayModulusWeight
    omega

/-- A character factors through its own modulus. -/
theorem factorsThrough_self {m : RayClassModulus F} (η : RayClassGroup m →* ℂˣ) :
    FactorsThrough η m := by
  refine ⟨⟨le_refl _, Finset.Subset.refl _⟩, ?_⟩
  intro x hx h
  have hmem : (⟨toPrincipalIdeal (𝓞 F) F x, h⟩ : rayClassPrimeToIdeals m) ∈
      rayPrincipalIdealSubgroupInPrimeTo m :=
    Subgroup.subset_closure ⟨x, hx, rfl⟩
  rw [(QuotientGroup.eq_one_iff _).mpr hmem, map_one]

/-- `conductorNorm η ≤ N𝔪`.  Consumer: A2 `zf:convexity` (H3 applied with the modulus bound of
`kummer_conductor`), `zf:row-conductor-family`. -/
theorem conductorNorm_le_modulusNorm {m : RayClassModulus F} (η : RayClassGroup m →* ℂˣ) :
    conductorNorm η ≤ modulusNorm m :=
  Nat.sInf_le ⟨m, factorsThrough_self η, rfl⟩

/-! ## §1 Ray class → idelic -/


end ArtinPrimitiveRoots.Dictionary
