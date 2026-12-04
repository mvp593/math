import ArtinPrimitiveRoots.A2.Reflection.NodesPart013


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
/-- **def:rf-active** (04-reflection.tex:433-499): a squarefree active ideal `𝔣|rad(𝔥)` must
contain every row prime whose exponent modulo six is nonzero. -/
def IsActiveFactor (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (r : ReflectionRow S) (f : Ideal (𝓞 F)) : Prop :=
  S.IsExterior f ∧ Squarefree f ∧
    (∀ P : ArtinPrimitiveRoots.A1.FinPlace F, P.asIdeal ∣ f → P.asIdeal ∣ r.h.1) ∧
    (∀ P : ArtinPrimitiveRoots.A1.FinPlace F, P.asIdeal ∣ r.h.1 →
      rowPrimeExponent S r P ≠ 0 → P.asIdeal ∣ f)

/-- **def:rf-active** (04-reflection.tex:478-499): the local Weyl coefficient envelope `β_p(e)`.
Corrected per rev-a2 to require the prime-norm domain `1 < q`. -/
def betaPrime (q : ℝ) (_hq : 1 < q) (e : ℕ) : ℝ :=
  if e = 0 then 1
  else if e % 3 = 1 then Real.rpow q (-((e / 3 : ℕ) : ℝ))
  else if e % 3 = 0 then Real.rpow q (1 / 2 - ((e / 3 : ℕ) : ℝ))
  else 0

/-- **def:rf-active** (04-reflection.tex:478-499): the local Euler sum for `β_p`. Corrected per
rev-a2 to require both `1 < q` and a summability proof. -/
def betaEulerFactor (q : ℝ) (hq : 1 < q) (σ : ℝ)
    (_hsum : Summable (fun e : ℕ =>
      ((betaPrime q hq e * Real.rpow q (-(σ * (e : ℝ))) : ℝ) : ℂ))) : ℂ :=
  ∑' e : ℕ,
    ((betaPrime q hq e * Real.rpow q (-(σ * (e : ℝ))):ℝ) : ℂ)

/-- **rf:active-support** (04-reflection.tex:433-503): for a squarefree `𝔣|rad(𝔥)`,
`q_𝔣² ≤ q_𝔥`. -/
theorem rf_active_support_norm
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (r : ReflectionRow S) (f : Ideal (𝓞 F))
    (hf : IsActiveFactor S r f) :
    (Ideal.absNorm f : ℝ) ^ 2 ≤ (Ideal.absNorm r.h.1 : ℝ) := by
  classical
  have hfne : f ≠ ⊥ := hf.1.1
  have hne : r.h.1 ≠ ⊥ := r.h.2.1
  have hf0 : f ≠ 0 := by simpa [Ideal.zero_eq_bot] using hfne
  have hdiv : f ^ 2 ∣ r.h.1 := by
    rw [UniqueFactorizationMonoid.dvd_iff_emultiplicity_le (pow_ne_zero 2 hf0)]
    intro P hP
    rw [emultiplicity_pow hP]
    by_cases hPf : P ∣ f
    · let v : ArtinPrimitiveRoots.A1.FinPlace F := HeightOneSpectrum.ofPrime hP
      have hPh : P ∣ r.h.1 := by
        simpa [v] using hf.2.2.1 v hPf
      have hP2h : P ^ 2 ∣ r.h.1 := by
        simpa [v] using r.h_powerful v hPh
      have hmultH : (2 : ℕ∞) ≤ emultiplicity P r.h.1 :=
        (pow_dvd_iff_le_emultiplicity).mp hP2h
      have hmultF : emultiplicity P f ≤ 1 := by
        have hsq := (squarefree_iff_emultiplicity_le_one f).mp hf.2.1 P
        exact hsq.resolve_right hP.not_isUnit
      calc
        (2 : ℕ∞) * emultiplicity P f ≤ 2 * 1 := by gcongr
        _ = 2 := by norm_num
        _ ≤ emultiplicity P r.h.1 := hmultH
    · have hmultF : emultiplicity P f = 0 := by
        by_contra hne'
        have hpos : 0 < emultiplicity P f := pos_iff_ne_zero.mpr hne'
        exact hPf ((dvd_iff_emultiplicity_pos).mp hpos)
      simp [hmultF]
  have hNdiv : Ideal.absNorm (f ^ 2) ∣ Ideal.absNorm r.h.1 :=
    Ideal.absNorm_dvd_absNorm_of_le (Ideal.dvd_iff_le.mp hdiv)
  have hhPos : 0 < Ideal.absNorm r.h.1 :=
    Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨r.h.1, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hne)⟩
  have hNle : Ideal.absNorm (f ^ 2) ≤ Ideal.absNorm r.h.1 :=
    Nat.le_of_dvd hhPos hNdiv
  have hNpow : Ideal.absNorm (f ^ 2) = Ideal.absNorm f ^ 2 := by simp
  have hNle' : Ideal.absNorm f ^ 2 ≤ Ideal.absNorm r.h.1 := by
    rw [← hNpow]
    exact hNle
  exact_mod_cast hNle'

/-- **rf:powerful-count** (04-reflection.tex:1035-1044): powerful exterior ideals have count
`O_F(P^{1/2})` below norm `2P`. -/
def powerfulExteriorIdeals (S : ArtinPrimitiveRoots.A1.SData F CE condη) (P : ℝ) :
    Finset (Ideal (𝓞 F)) :=
  ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊2 * P⌋₊).toFinset).filter
    (fun I => S.IsExterior I ∧ IsPowerful I)

theorem reflectionNodeAux_exists_powerful_decomposition (I : Ideal (𝓞 F)) (hI : I ≠ ⊥)
    (hpower : IsPowerful I) : ∃ A K : Ideal (𝓞 F), I = A ^ 2 * K ^ 3 := by
  classical
  let M := UniqueFactorizationMonoid.normalizedFactors I
  let e : Ideal (𝓞 F) →₀ ℕ := M.toFinsupp
  let expA : ℕ → ℕ := fun n => (n - 3 * (n % 2)) / 2
  let expK : ℕ → ℕ := fun n => n % 2
  let a : Ideal (𝓞 F) →₀ ℕ := e.mapRange expA (by simp [expA])
  let b : Ideal (𝓞 F) →₀ ℕ := e.mapRange expK (by simp [expK])
  let A : Ideal (𝓞 F) := a.prod (fun p n => p ^ n)
  let K : Ideal (𝓞 F) := b.prod (fun p n => p ^ n)
  have hexp (p : Ideal (𝓞 F)) (hp : p ∈ e.support) : 2 ≤ e p := by
    have hpM : p ∈ M := by simpa [e] using hp
    have hpPrime : Prime p := UniqueFactorizationMonoid.prime_of_normalized_factor p hpM
    have hpIdealPrime : p.IsPrime := Ideal.isPrime_of_prime hpPrime
    have hpne : p ≠ ⊥ := hpPrime.ne_zero
    let v : ArtinPrimitiveRoots.A1.FinPlace F := ⟨p, hpIdealPrime, hpne⟩
    have hpdiv : p ∣ I := UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hpM
    have hp2 : p ^ 2 ∣ I := hpower v hpdiv
    have hcount := Multiset.count_le_of_le p
      ((UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (pow_ne_zero 2 hpne) hI).mp hp2)
    have hcount2 : (UniqueFactorizationMonoid.normalizedFactors (p ^ 2)).count p = 2 := by
      simp [UniqueFactorizationMonoid.normalizedFactors_pow,
        UniqueFactorizationMonoid.normalizedFactors_irreducible hpPrime.irreducible]
    have hcountge : 2 ≤ Multiset.count p M := by
      calc
        2 = (UniqueFactorizationMonoid.normalizedFactors (p ^ 2)).count p := hcount2.symm
        _ ≤ M.count p := by simpa [M] using hcount
    simpa [e] using hcountge
  have harith (n : ℕ) (hn : n = 0 ∨ 2 ≤ n) :
      n = 2 * expA n + 3 * expK n := by
    rcases hn with rfl | hn
    · simp [expA, expK]
    · dsimp [expA, expK]
      omega
  have hexp : e = 2 • a + 3 • b := by
    ext p
    by_cases hp : p ∈ e.support
    · have hn := harith (e p) (Or.inr (hexp p hp))
      simpa [a, b, e, expA, expK, Finsupp.mapRange_apply] using hn
    · have hp0 : e p = 0 := (Finsupp.notMem_support_iff.mp hp)
      simp [a, b, e, expA, expK, hp, hp0]
  let g : Ideal (𝓞 F) → ℕ → Ideal (𝓞 F) := fun p n => p ^ n
  have hprodAdd (x y : Ideal (𝓞 F) →₀ ℕ) : (x + y).prod g = x.prod g * y.prod g := by
    apply Finsupp.prod_add_index'
    · intro p
      simp [g]
    · intro p n m
      simp [g, pow_add]
  have hprodN (n : ℕ) (x : Ideal (𝓞 F) →₀ ℕ) :
      (n • x).prod g = (x.prod g) ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul, hprodAdd, ih, pow_succ]
  have hMprod : M.prod = e.prod g := by
    change M.prod = (Multiset.toFinsupp M).prod g
    rw [Finset.prod_multiset_count]
    simp [Finsupp.prod, g]
  have hIprod : I = M.prod := by
    exact (associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hI)).symm
  refine ⟨A, K, ?_⟩
  rw [hIprod, hMprod, hexp, hprodAdd, hprodN, hprodN]

def reflectionNodeAux_zeroRayModulus : ClassFieldTheory.RayClassModulus F := ⟨0, ∅⟩

abbrev reflectionNodeAux_trivialRayChar :
    ClassFieldTheory.RayClassGroup (reflectionNodeAux_zeroRayModulus (F := F)) →* ℂˣ := 1

theorem reflectionNodeAux_charValue_trivialRay (I : Ideal (𝓞 F)) :
    ArtinPrimitiveRoots.Hecke.charValue (reflectionNodeAux_trivialRayChar (F := F)) I =
      if I = ⊥ then 0 else 1 := by
  classical
  by_cases hI : I = ⊥
  · subst I
    simp [ArtinPrimitiveRoots.Hecke.charValue,
      ArtinPrimitiveRoots.Hecke.IsCoprimeTo]
  · have hcop : ArtinPrimitiveRoots.Hecke.IsCoprimeTo
        (reflectionNodeAux_zeroRayModulus (F := F)) I := by
      change ∃ h' : I ≠ ⊥,
        ArtinPrimitiveRoots.Hecke.idealUnit I h' ∈
          ClassFieldTheory.rayClassPrimeToIdeals (reflectionNodeAux_zeroRayModulus (F := F))
      refine ⟨hI, ?_⟩
      change ∀ v, v ∈ (0 : ArtinPrimitiveRoots.A1.FinPlace F →₀ ℕ).support → _
      intro v hv
      simp at hv
    simp [ArtinPrimitiveRoots.Hecke.charValue, hI, hcop]

theorem reflectionNodeAux_coeff_trivialRay_eq_idealCount {n : ℕ} (hn : n ≠ 0) :
    ArtinPrimitiveRoots.Hecke.coeff (reflectionNodeAux_trivialRayChar (F := F)) n =
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ) := by
  classical
  unfold ArtinPrimitiveRoots.Hecke.coeff
  let E := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n
  calc
    ∑ I ∈ E.toFinset,
        ArtinPrimitiveRoots.Hecke.charValue (reflectionNodeAux_trivialRayChar (F := F)) I =
      ∑ I ∈ E.toFinset, (1 : ℂ) := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [reflectionNodeAux_charValue_trivialRay]
        have hIn : Ideal.absNorm I = n := E.mem_toFinset.mp hI
        have hI0 : I ≠ ⊥ := by
          intro h
          subst I
          simp at hIn
          exact hn hIn.symm
        simp [hI0]
    _ = (E.toFinset.card : ℂ) := by simp
    _ = (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℂ) := by
      exact_mod_cast (Nat.card_eq_card_finite_toFinset E).symm



end ArtinPrimitiveRoots.A2
