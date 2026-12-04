import ArtinPrimitiveRoots.A2.Reflection.NodesPart005


/-!
# Section 4: row replacement, moving twists, S-characters, and the finite mask
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
theorem reflectionNodeAux_rf_emultiplicity_eq_factorization (p I : Ideal (𝓞 F))
    (hp : Prime p) (hI : I ≠ 0) :
    emultiplicity p I = (factorization I p : ℕ∞) := by
  rw [UniqueFactorizationMonoid.emultiplicity_eq_count_normalizedFactors hp.irreducible hI]
  simp [factorization, normalize_eq]

theorem reflectionNodeAux_rf_powerful_split_unique
    (I h d h' d' : Ideal (𝓞 F))
    (hI : I = h * d) (hI' : I = h' * d')
    (hh : h ≠ ⊥) (hd : d ≠ ⊥) (hh' : h' ≠ ⊥) (hd' : d' ≠ ⊥)
    (hpower : IsPowerful h) (hpower' : IsPowerful h')
    (hsq : Squarefree d) (hsq' : Squarefree d')
    (hcop : IsCoprime h d) (hcop' : IsCoprime h' d') : h = h' ∧ d = d' := by
  have hh0 : h ≠ 0 := by simpa [Ideal.zero_eq_bot] using hh
  have hd0 : d ≠ 0 := by simpa [Ideal.zero_eq_bot] using hd
  have hh'0 : h' ≠ 0 := by simpa [Ideal.zero_eq_bot] using hh'
  have hd'0 : d' ≠ 0 := by simpa [Ideal.zero_eq_bot] using hd'
  have hfac : factorization I =
      factorization h + factorization d := by
    rw [hI]
    exact factorization_mul hh0 hd0
  have hfac' : factorization I =
      factorization h' + factorization d' := by
    rw [hI']
    exact factorization_mul hh'0 hd'0
  have hcountEq : ∀ p : Ideal (𝓞 F),
      factorization h p =
        factorization h' p := by
    intro p
    by_cases hp : Prime p
    · let eI := factorization I p
      let eh := factorization h p
      let ed := factorization d p
      let eh' := factorization h' p
      let ed' := factorization d' p
      have hsum : eI = eh + ed := congrArg (fun f : Ideal (𝓞 F) →₀ ℕ => f p) hfac
      have hsum' : eI = eh' + ed' := congrArg (fun f : Ideal (𝓞 F) →₀ ℕ => f p) hfac'
      have hdBound : ed ≤ 1 := by
        have hsqE := (squarefree_iff_emultiplicity_le_one d).mp hsq p
        have hle : emultiplicity p d ≤ 1 := hsqE.resolve_right hp.not_isUnit
        rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p d hp hd0] at hle
        exact_mod_cast hle
      have hd'Bound : ed' ≤ 1 := by
        have hsqE := (squarefree_iff_emultiplicity_le_one d').mp hsq' p
        have hle : emultiplicity p d' ≤ 1 := hsqE.resolve_right hp.not_isUnit
        rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p d' hp hd'0] at hle
        exact_mod_cast hle
      have hpowBound : 0 < eh → 2 ≤ eh := by
        intro heh
        have hem : 0 < emultiplicity p h := by
          rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p h hp hh0]
          exact_mod_cast heh
        have hdiv : p ∣ h := (dvd_iff_emultiplicity_pos).mp hem
        let v : ArtinPrimitiveRoots.A1.FinPlace F := HeightOneSpectrum.ofPrime hp
        have hp2 : p ^ 2 ∣ h := by simpa [v] using hpower v hdiv
        have hle : (2 : ℕ∞) ≤ emultiplicity p h :=
          (pow_dvd_iff_le_emultiplicity).mp hp2
        rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p h hp hh0] at hle
        exact_mod_cast hle
      have hpowBound' : 0 < eh' → 2 ≤ eh' := by
        intro heh
        have hem : 0 < emultiplicity p h' := by
          rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p h' hp hh'0]
          exact_mod_cast heh
        have hdiv : p ∣ h' := (dvd_iff_emultiplicity_pos).mp hem
        let v : ArtinPrimitiveRoots.A1.FinPlace F := HeightOneSpectrum.ofPrime hp
        have hp2 : p ^ 2 ∣ h' := by simpa [v] using hpower' v hdiv
        have hle : (2 : ℕ∞) ≤ emultiplicity p h' :=
          (pow_dvd_iff_le_emultiplicity).mp hp2
        rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p h' hp hh'0] at hle
        exact_mod_cast hle
      have hcopCounts : ¬ (0 < eh ∧ 0 < ed) := by
        rintro ⟨heh, hed⟩
        have hemH : 0 < emultiplicity p h := by
          rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p h hp hh0]
          exact_mod_cast heh
        have hemD : 0 < emultiplicity p d := by
          rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p d hp hd0]
          exact_mod_cast hed
        have hdivH : p ∣ h := (dvd_iff_emultiplicity_pos).mp hemH
        have hdivD : p ∣ d := (dvd_iff_emultiplicity_pos).mp hemD
        have hpne : p ≠ ⊤ := by
          intro htop
          apply hp.not_isUnit
          rw [htop]
          simpa [Ideal.one_eq_top] using
            (isUnit_one : IsUnit (1 : Ideal (𝓞 F)))
        have htop : (⊤ : Ideal (𝓞 F)) ≤ p := by
          rw [← hcop.sup_eq]
          exact sup_le (Ideal.dvd_iff_le.mp hdivH) (Ideal.dvd_iff_le.mp hdivD)
        exact hpne (top_unique htop)
      have hcopCounts' : ¬ (0 < eh' ∧ 0 < ed') := by
        rintro ⟨heh, hed⟩
        have hemH : 0 < emultiplicity p h' := by
          rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p h' hp hh'0]
          exact_mod_cast heh
        have hemD : 0 < emultiplicity p d' := by
          rw [reflectionNodeAux_rf_emultiplicity_eq_factorization p d' hp hd'0]
          exact_mod_cast hed
        have hdivH : p ∣ h' := (dvd_iff_emultiplicity_pos).mp hemH
        have hdivD : p ∣ d' := (dvd_iff_emultiplicity_pos).mp hemD
        have hpne : p ≠ ⊤ := by
          intro htop
          apply hp.not_isUnit
          rw [htop]
          simpa [Ideal.one_eq_top] using
            (isUnit_one : IsUnit (1 : Ideal (𝓞 F)))
        have htop : (⊤ : Ideal (𝓞 F)) ≤ p := by
          rw [← hcop'.sup_eq]
          exact sup_le (Ideal.dvd_iff_le.mp hdivH) (Ideal.dvd_iff_le.mp hdivD)
        exact hpne (top_unique htop)
      have hcanonical : eh = if 2 ≤ eI then eI else 0 := by
        by_cases heI : 2 ≤ eI
        · have heh : 0 < eh := by
            by_contra hnot
            have heh0 : eh = 0 := Nat.eq_zero_of_not_pos hnot
            have heq : eI = ed := by rw [hsum, heh0]; omega
            have : eI ≤ 1 := by rw [heq]; exact hdBound
            omega
          have heh2 := hpowBound heh
          have hed0 : ed = 0 := by
            by_contra hne
            exact hcopCounts ⟨heh, Nat.pos_of_ne_zero hne⟩
          have heq : eI = eh := by rw [hsum, hed0]; omega
          rw [if_pos heI]
          exact heq.symm
        · have heh0 : eh = 0 := by
            by_contra hne
            have hehpos := Nat.pos_of_ne_zero hne
            have heh2 := hpowBound hehpos
            have : 2 ≤ eI := by rw [hsum]; omega
            exact heI this
          rw [if_neg heI]
          exact heh0
      have hcanonical' : eh' = if 2 ≤ eI then eI else 0 := by
        by_cases heI : 2 ≤ eI
        · have heh : 0 < eh' := by
            by_contra hnot
            have heh0 : eh' = 0 := Nat.eq_zero_of_not_pos hnot
            have heq : eI = ed' := by rw [hsum', heh0]; omega
            have : eI ≤ 1 := by rw [heq]; exact hd'Bound
            omega
          have heh2 := hpowBound' heh
          have hed0 : ed' = 0 := by
            by_contra hne
            exact hcopCounts' ⟨heh, Nat.pos_of_ne_zero hne⟩
          have heq : eI = eh' := by rw [hsum', hed0]; omega
          rw [if_pos heI]
          exact heq.symm
        · have heh0 : eh' = 0 := by
            by_contra hne
            have hehpos := Nat.pos_of_ne_zero hne
            have heh2 := hpowBound' hehpos
            have : 2 ≤ eI := by rw [hsum']; omega
            exact heI this
          rw [if_neg heI]
          exact heh0
      change eh = eh'
      exact hcanonical.trans hcanonical'.symm
    · have hnotNorm (J : Ideal (𝓞 F)) : p ∉ UniqueFactorizationMonoid.normalizedFactors J := by
        intro hpJ
        exact hp (UniqueFactorizationMonoid.prime_of_normalized_factor p hpJ)
      have hzero (J : Ideal (𝓞 F)) : factorization J p = 0 := by
        apply Finsupp.notMem_support_iff.mp
        intro hsupp
        have hpfin : p ∈ (UniqueFactorizationMonoid.normalizedFactors J).toFinset := by
          simpa [support_factorization] using hsupp
        exact hnotNorm J (Multiset.mem_toFinset.mp hpfin)
      rw [hzero h, hzero h']
  have hfacEq : factorization h =
      factorization h' := by
    ext p
    exact hcountEq p
  have hassoc : Associated h h' :=
    associated_of_factorization_eq h h' hh0 hh'0 hfacEq
  have hhEq : h = h' := associated_iff_eq.mp hassoc
  constructor
  · exact hhEq
  · have hmul : h * d = h * d' := by
      calc
        h * d = I := hI.symm
        _ = h' * d' := hI'
        _ = h * d' := by rw [hhEq]
    exact (mul_left_cancel₀ hh0) hmul



end ArtinPrimitiveRoots.A2
