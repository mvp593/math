import ArtinPrimitiveRoots.A2.Reflection.MissingPrimeNorm
import ArtinPrimitiveRoots.A2.Poisson.MissingPart011
import ArtinPrimitiveRoots.A2.Poisson.MissingPart025
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Definitions

set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open scoped Classical Topology
noncomputable section
namespace ArtinPrimitiveRoots.Proofs.e_f
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)
  (η : HeckeChar F) (U : FrequencyData S D η)

private theorem po_chi_norm_one (D : FieldData F) (P : FinPlace F) (x : F)
    (hx : residue P x ≠ 0) : ‖chi D P x‖ = 1 :=
  ArtinPrimitiveRoots.A2.poissonAux_po_chi_norm_one D P x hx

private lemma euler_count_spanSingleton_eq_neg_log_valuation (v : FinPlace F)
    (z : F) (hz : z ≠ 0) :
    FractionalIdeal.count F v
        (FractionalIdeal.spanSingleton (nonZeroDivisors (𝓞 F)) z) =
      -WithZero.log (HeightOneSpectrum.valuation F v z) :=
  ArtinPrimitiveRoots.A2.poissonAux_euler_count_spanSingleton_eq_neg_log_valuation v z hz

theorem po_C_local_T_values : ∀ v, v ∉ S.Sf → ∀ e : ℤ, ∀ y : S.R,
  localT R v e (y : F) =
    (if residue v (y : F) ≠ 0 then star (chi D v (y : F)) ^ e * localT R v e 1
      else if e % 6 = 0 then qI v.asIdeal - 1 else 0) ∧
  (e % 6 ≠ 0 → ‖localT R v e 1‖ = qI v.asIdeal ^ (1 / 2 : ℝ)) ∧ localT R v 0 1 = -1 :=
  ArtinPrimitiveRoots.A2.po_C_local_T_values R

theorem po_C_local_values : ∀ v (hv : v ∉ S.Sf) J,
  localC R v hv 0 0 J = 1 ∧
  (∀ k : ℕ, 0 < k → localC R v hv 0 k J = if J = 0 then 1 else 0) ∧
  (∀ t : ℕ, 0 < t →
    localC R v hv t 0 J = (if t - 1 ≤ J then
      (qI v.asIdeal : ℂ) ^ (t - 1) * localT R v t ((primeGen R v : F) ^ (J + 1 - t)) else 0) ∧
    localC R v hv t 1 J = (if t ≤ J then localT R v 1 1 * (qI v.asIdeal : ℂ) ^ (t - 1) *
      localT R v ((t : ℤ) - 1) ((primeGen R v : F) ^ (J - t)) else 0) ∧
    (∀ k : ℕ, 2 ≤ k → localC R v hv t k J = 0) ∧
    ‖localC R v hv t 0 J‖ ≤ qI v.asIdeal ^ (t : ℝ) ∧
    ‖localC R v hv t 1 J‖ ≤ qI v.asIdeal ^ ((t : ℝ) + 1 / 2)) :=
  ArtinPrimitiveRoots.A2.po_C_local_values R

private theorem euler_hecke_prime_norm_le
    (R0 : ReflectionSetup D S H Bd A ϑ bc μ v0) (v : FinPlace F) :
    ‖ϑ.primeValue v‖ ≤ 1 := by
  classical
  unfold HeckeChar.primeValue
  split_ifs with h
  · have hunit := ReflectionSetup.vartheta_unitary R0
      (IdeleClassGroup.ofAdicCompletion (𝓞 F) F v
        (toLoc v (Units.mk0 (unif v) (unif_ne_zero v))) )
    exact le_of_eq (by simpa [HeckeChar.loc] using hunit)
  · simp


private theorem euler_chi_zpow_norm_le_one (v : FinPlace F) (x : F) (n : ℤ) :
    ‖chi D v x ^ n‖ ≤ 1 := by
  by_cases hx : residue v x = 0
  · cases n with
    | ofNat k => by_cases hk : k = 0 <;> simp [chi, hx, hk]
    | negSucc k => simp [chi, hx]
  · simpa [norm_zpow, po_chi_norm_one D v x hx]


private theorem euler_trace_eq_pair_sum_re [IsTotallyComplex F] (z : F) :
    (Algebra.trace ℚ F z : ℂ) =
      ∑ w : InfinitePlace F, (w.embedding z + ComplexEmbedding.conjugate w.embedding z) := by
  classical
  have htrace := trace_eq_sum_embeddings (K := ℚ) (L := F) (E := ℂ) (x := z)
  have hring : (∑ φ : F →+* ℂ, φ z) = ∑ σ : F →ₐ[ℚ] ℂ, σ z := by
    exact Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ) _ _ (fun _ => rfl)
  have hall : (Algebra.trace ℚ F z : ℂ) = ∑ φ : F →+* ℂ, φ z := by
    rw [hring.symm] at htrace
    exact htrace
  rw [hall]
  rw [← Finset.sum_fiberwise (s := Finset.univ)
    (g := fun φ : F →+* ℂ => InfinitePlace.mk φ) (f := fun φ => φ z)]
  apply Finset.sum_congr rfl
  intro w hw
  have hmk (φ : F →+* ℂ) : InfinitePlace.mk φ = w ↔
      φ = w.embedding ∨ φ = ComplexEmbedding.conjugate w.embedding := by
    constructor
    · intro h
      rw [← InfinitePlace.mk_embedding w] at h
      have h' := InfinitePlace.mk_eq_iff.mp h
      rcases h' with h' | h'
      · exact Or.inl (by simpa using h')
      · right
        have hc := congrArg ComplexEmbedding.conjugate h'
        simpa using hc
    · intro h
      rw [← InfinitePlace.mk_embedding w]
      apply InfinitePlace.mk_eq_iff.mpr
      rcases h with h | h
      · exact Or.inl (by simpa using h)
      · right
        have hc := congrArg ComplexEmbedding.conjugate h
        simpa using hc
  have hneq : w.embedding ≠ ComplexEmbedding.conjugate w.embedding := by
    intro h
    apply (IsTotallyComplex.complexEmbedding_not_isReal w.embedding)
    rw [ComplexEmbedding.isReal_iff]
    exact h.symm
  have hset : Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = w) =
      ({w.embedding, ComplexEmbedding.conjugate w.embedding} : Finset (F →+* ℂ)) := by
    ext φ
    simp [hmk]
  change (∑ φ ∈ Finset.univ.filter (fun φ : F →+* ℂ => InfinitePlace.mk φ = w), φ z) = _
  rw [hset, Finset.sum_pair hneq]


private theorem euler_trace_eq_two_real_sum [IsTotallyComplex F] (z : F) :
    (Algebra.trace ℚ F z : ℂ) =
      (2 : ℂ) * ∑ w : InfinitePlace F, ((w.embedding z).re : ℂ) := by
  rw [euler_trace_eq_pair_sum_re]
  simp only [ComplexEmbedding.conjugate_coe_eq, Complex.add_conj,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Finset.mul_sum]


private theorem euler_arch_exp_eq_trace [IsTotallyComplex F] (z : F) :
    (∏ w : InfinitePlace F, psiC (w.embedding z)) =
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) := by
  change (∏ w : InfinitePlace F,
      Complex.exp (-(4 * Real.pi * Complex.I * ((w.embedding z).re : ℂ)))) = _
  rw [← Complex.exp_sum]
  apply congrArg Complex.exp
  calc
    ∑ w : InfinitePlace F, -(4 * Real.pi * Complex.I * ((w.embedding z).re : ℂ)) =
        -(4 * Real.pi * Complex.I * ∑ w : InfinitePlace F, ((w.embedding z).re : ℂ)) := by
          rw [Finset.sum_neg_distrib, Finset.mul_sum]
    _ = -(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ)) := by
          rw [euler_trace_eq_two_real_sum]
          ring


private theorem euler_primeGen_isGen (v : FinPlace F) (hv : v ∉ S.Sf) :
    S.IsGen (primeGen R v : F) v.asIdeal := by
  have h := (bc.gen_spec (R.exterior.prime v hv)).1
  simpa [primeGen, hv, R.exterior.prime_val] using h


private theorem euler_primeGen_other_valuation (v : FinPlace F) (hv : v ∉ S.Sf)
    (w : FinPlace F) (hw : w ∉ S.Sf) (hwv : w ≠ v) :
    HeightOneSpectrum.valuation F w (primeGen R v : F) = 1 := by
  have hpGen := euler_primeGen_isGen R v hv
  have hnotdvd : ¬ w.asIdeal ∣ v.asIdeal := by
    intro hdiv
    have hle : v.asIdeal ≤ w.asIdeal := Ideal.le_of_dvd hdiv
    have heq : v.asIdeal = w.asIdeal := v.isMaximal.eq_of_le w.isPrime.ne_top hle
    exact hwv (HeightOneSpectrum.ext heq.symm)
  have hcountNat : (Associates.mk w.asIdeal).count (Associates.mk v.asIdeal).factors = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro hpos
    exact hnotdvd ((Associates.count_ne_zero_iff_dvd v.ne_bot w.irreducible).mp
      (Nat.ne_of_gt hpos))
  have hcount0 : FractionalIdeal.count F w
      (v.asIdeal : FractionalIdeal (nonZeroDivisors (𝓞 F)) F) = 0 := by
    rw [FractionalIdeal.count_coe F w v.ne_bot]
    exact_mod_cast hcountNat
  have hcountp := hpGen.2.2 w hw
  rw [hcount0] at hcountp
  have hlog := euler_count_spanSingleton_eq_neg_log_valuation w
    (primeGen R v : F) hpGen.2.1
  rw [hcountp] at hlog
  have hlog0 : WithZero.log (HeightOneSpectrum.valuation F w (primeGen R v : F)) = 0 := by
    linarith
  have hvalne : HeightOneSpectrum.valuation F w (primeGen R v : F) ≠ 0 :=
    (w.valuation F).ne_zero_iff.mpr hpGen.2.1
  calc
    HeightOneSpectrum.valuation F w (primeGen R v : F) =
        WithZero.exp (WithZero.log (HeightOneSpectrum.valuation F w (primeGen R v : F))) :=
      (WithZero.exp_log hvalne).symm
    _ = 1 := by rw [hlog0, WithZero.exp_zero]


private theorem euler_additive_phase_at_prime (v : FinPlace F) (hv : v ∉ S.Sf)
    (x : 𝓞 F ⧸ v.asIdeal) :
    S.e A (S.diag (algebraMap (𝓞 F) F x.out / (primeGen R v : F))) =
      A.ψ v (algebraMap F (v.adicCompletion F)
        (-(algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) := by
  classical
  let z : F := algebraMap (𝓞 F) F x.out / (primeGen R v : F)
  let f : FinPlace F → ℂ := fun w => A.ψ w (algebraMap F (w.adicCompletion F) z)
  have hvalz (w : FinPlace F) (hw : w ∉ S.Sf) (hwv : w ≠ v) :
      HeightOneSpectrum.valuation F w z ≤ 1 := by
    by_cases hx : x.out = 0
    · simp [z, hx]
    have hvalx : HeightOneSpectrum.valuation F w (algebraMap (𝓞 F) F x.out) ≤ 1 :=
      w.valuation_le_one x.out
    calc
      HeightOneSpectrum.valuation F w z =
          HeightOneSpectrum.valuation F w (algebraMap (𝓞 F) F x.out) /
            HeightOneSpectrum.valuation F w (primeGen R v : F) := by
              dsimp [z]
              rw [map_div₀]
      _ = HeightOneSpectrum.valuation F w (algebraMap (𝓞 F) F x.out) := by
            rw [euler_primeGen_other_valuation R v hv w hw hwv, div_one]
      _ ≤ 1 := hvalx
  have hsupport : Function.mulSupport f ⊆
      ((insert v S.Sf : Finset (FinPlace F)) : Set (FinPlace F)) := by
    intro w hw
    change f w ≠ 1 at hw
    by_cases hws : w ∈ S.Sf
    · exact Finset.mem_insert_of_mem hws
    · by_cases hwv : w = v
      · simp [hwv]
      · have hmem : (algebraMap F (w.adicCompletion F) z) ∈
          w.adicCompletionIntegers F := by
          change ((z : F) : w.adicCompletion F) ∈ w.adicCompletionIntegers F
          rw [HeightOneSpectrum.mem_adicCompletionIntegers,
            HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
          exact hvalz w hws hwv
        exact (hw (A.integral w _ hmem)).elim
  have hfinprod : (∏ᶠ w : FinPlace F, f w) = ∏ w ∈ insert v S.Sf, f w :=
    finprod_eq_prod_of_mulSupport_subset f hsupport
  have hattach : (∏ w : S.Sf, f w) = ∏ w ∈ S.Sf, f w := by
    simp [Finset.prod_attach]
  have hglobal := (A.trivial_on_F z).2
  have hglobal' : f v * ((∏ w : S.Sf, f w) *
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ)))) = 1 := by
    rw [hfinprod, Finset.prod_insert (by simpa using hv)] at hglobal
    rw [← hattach] at hglobal
    simpa [f, z, mul_assoc] using hglobal
  have hSprod : (∏ w : S.Sf, f w) *
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) = (f v)⁻¹ := by
    have hcomm : ((∏ w : S.Sf, f w) *
        Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ)))) * f v = 1 := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using hglobal'
    exact eq_inv_of_mul_eq_one_left hcomm
  have hE : S.e A (S.diag z) = (∏ w : S.Sf, f w) *
      Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) := by
    letI : IsTotallyComplex F := D.isTotallyComplex
    change (∏ w : S.Sf, A.ψ w.1 (algebraMap F (w.1.adicCompletion F) z)) *
      ∏ w : InfinitePlace F, psiC (w.embedding z) = _
    rw [euler_arch_exp_eq_trace]
  calc
    S.e A (S.diag z) = (∏ w : S.Sf, f w) *
        Complex.exp (-(2 * Real.pi * Complex.I * (Algebra.trace ℚ F z : ℂ))) := hE
    _ = (f v)⁻¹ := hSprod
    _ = A.ψ v (algebraMap F (v.adicCompletion F) (-z)) := by
      change (A.ψ v (algebraMap F (v.adicCompletion F) z))⁻¹ = _
      rw [← AddChar.inv_apply' (A.ψ v) (algebraMap F (v.adicCompletion F) z)]
      rw [AddChar.inv_apply]
      simp


private theorem euler_gamma_localT (v : FinPlace F) (hv : v ∉ S.Sf) (e : ℤ) :
    gamma D S A e v.asIdeal (primeGen R v : F) =
      (((qI v.asIdeal) ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * localT R v e 1 := by
  classical
  letI := bridgeResidueField v
  letI := bridgeResidueFintype v
  let Q := 𝓞 F ⧸ v.asIdeal
  have hvprime : Prime v.asIdeal := (Ideal.prime_iff_isPrime v.ne_bot).2 v.isPrime
  have hIdealPow (x : Q) :
      chiIdealPow D v.asIdeal (algebraMap (𝓞 F) F x.out) e =
        chiPow D v (algebraMap (𝓞 F) F x.out) e := by
    unfold chiIdealPow
    rw [UniqueFactorizationMonoid.normalizedFactors_irreducible hvprime.irreducible]
    simp [v.isPrime, v.ne_bot]
  have hsum :
      (∑ x : Q, chiIdealPow D v.asIdeal (algebraMap (𝓞 F) F x.out) e *
        S.e A (S.diag (algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) =
      ∑ x : Q, chiPow D v (algebraMap (𝓞 F) F x.out) e *
        A.ψ v (algebraMap F (v.adicCompletion F)
          (-(algebraMap (𝓞 F) F x.out / (primeGen R v : F)))) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [hIdealPow x, euler_additive_phase_at_prime R v hv x]
  unfold gamma localT
  simp only [qI, one_mul]
  rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype]
  congr 1


private theorem po_H_absolute_gamma_norm_one
    (v : FinPlace F) (hv : v ∉ S.Sf) (e : ℤ) (he : e % 6 ≠ 0) :
    ‖gamma D S A e v.asIdeal (primeGen R v : F)‖ = 1 := by
  have hq : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  have hT := (po_C_local_T_values R v hv e (1 : S.R)).2.1 he
  rw [euler_gamma_localT R v hv e, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _)]
  rw [hT, ← Real.rpow_add hq]
  norm_num


theorem po_H_absolute_positive_term_norm_le
    (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf) (ξ w z : ℂ)
    (i : Fin 2 × ℕ × ℕ × ℕ)
    (ht : 0 < i.1.1 + 3 * i.2.1) (hk : i.2.2.1 ≤ 1) :
    ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
      qI v.asIdeal ^
        ((i.1.1 : ℝ) * (1 / 2 - ξ.re) +
          (i.2.1 : ℝ) * (2 - 3 * ξ.re) +
          (i.2.2.1 : ℝ) * (1 / 2 - w.re) -
          6 * (i.2.2.2 : ℝ) * z.re) := by
  let e : ℕ := i.1.1
  let l : ℕ := i.2.1
  let k : ℕ := i.2.2.1
  let m : ℕ := i.2.2.2
  let j : ℕ := frequencyValuation η U u v
  let E : ℂ := -(e : ℂ) * (1 / 2 + ξ) - (l : ℂ) * (1 + 3 * ξ) -
    (k : ℂ) * w - 6 * (m : ℂ) * z
  have hqpos : 0 < qI v.asIdeal := lt_trans zero_lt_one (qI_prime_gt_one v)
  have hgamma : ‖gamma D S A 2 v.asIdeal (primeGen R v : F) ^ e‖ = 1 := by
    rw [norm_pow, po_H_absolute_gamma_norm_one R v hv 2 (by norm_num), one_pow]
  have htheta : ‖ϑ.primeValue v ^ (e + 3 * l)‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (euler_hecke_prime_norm_le R v)
  have hchi := euler_chi_zpow_norm_le_one (D := D) v
    ((U.repr u : F) / (primeGen R v : F) ^ j)
    ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ))
  have hCT := (po_C_local_values R v hv (j + 6 * m)).2.2 (e + 3 * l) ht
  have hC : ‖localC R v hv (e + 3 * l) k (j + 6 * m)‖ ≤
      qI v.asIdeal ^ (((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2) := by
    by_cases hk0 : k = 0
    · simpa [hk0, Real.rpow_natCast] using hCT.2.2.2.1
    · have hk1 : k = 1 := by change i.2.2.1 = 1; omega
      simpa [hk1] using hCT.2.2.2.2
  have hpow : ‖(qI v.asIdeal : ℂ) ^ E‖ = qI v.asIdeal ^ E.re :=
    Complex.norm_cpow_eq_rpow_re_of_pos hqpos E
  have hEre : E.re =
      -(e : ℝ) * (1 / 2 + ξ.re) - (l : ℝ) * (1 + 3 * ξ.re) -
        (k : ℝ) * w.re - 6 * (m : ℝ) * z.re := by
    simp [E, Complex.mul_re] <;> ring
  have htotal : ((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2 + E.re =
      (e : ℝ) * (1 / 2 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
        (k : ℝ) * (1 / 2 - w.re) - 6 * (m : ℝ) * z.re := by
    rw [hEre]
    push_cast
    ring
  change ‖gamma D S A 2 v.asIdeal (primeGen R v : F) ^ e *
      ϑ.primeValue v ^ (e + 3 * l) *
      chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^
        ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ)) *
      localC R v hv (e + 3 * l) k (j + 6 * m) *
      (qI v.asIdeal : ℂ) ^ E‖ ≤
    qI v.asIdeal ^ ((e : ℝ) * (1 / 2 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
      (k : ℝ) * (1 / 2 - w.re) - 6 * (m : ℝ) * z.re)
  calc
    _ = 1 * ‖ϑ.primeValue v ^ (e + 3 * l)‖ *
        ‖chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^
          ((k : ℤ) - (e : ℤ) - 3 * (l : ℤ))‖ *
        ‖localC R v hv (e + 3 * l) k (j + 6 * m)‖ *
        qI v.asIdeal ^ E.re := by rw [norm_mul, norm_mul, norm_mul, norm_mul, hgamma, hpow]
    _ ≤ 1 * 1 * 1 *
        qI v.asIdeal ^ (((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2) *
        qI v.asIdeal ^ E.re := by gcongr
    _ = qI v.asIdeal ^ (((e + 3 * l : ℕ) : ℝ) + (k : ℝ) / 2 + E.re) := by
      simp only [one_mul]
      rw [← Real.rpow_add hqpos]
    _ = _ := by rw [htotal]


theorem term_norm_le (u : U.U) (v : FinPlace F) (hv : v ∉ S.Sf)
    (ξ w z : ℂ) (hξ : 2 / 3 < ξ.re) (i : Fin 2 × ℕ × ℕ × ℕ) :
    ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
      qI v.asIdeal ^ (1 / 2 + (i.2.1 : ℝ) * (2 - 3 * ξ.re) -
        (i.2.2.1 : ℝ) * w.re - 6 * (i.2.2.2 : ℝ) * z.re) := by
  let q : ℝ := qI v.asIdeal
  have hq : 1 < q := qI_prime_gt_one v
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  let e : ℕ := i.1.1
  let l : ℕ := i.2.1
  let k : ℕ := i.2.2.1
  let m : ℕ := i.2.2.2
  let j : ℕ := frequencyValuation η U u v
  change ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
    q ^ (1 / 2 + (l : ℝ) * (2 - 3 * ξ.re) - (k : ℝ) * w.re -
      6 * (m : ℝ) * z.re)
  by_cases ht : e + 3 * l = 0
  · have he : e = 0 := by omega
    have hl : l = 0 := by omega
    have hC : ‖localC R v hv 0 k (j + 6 * m)‖ ≤ 1 := by
      by_cases hk : k = 0
      · simp [hk, (po_C_local_values R v hv (j + 6 * m)).1]
      · rw [(po_C_local_values R v hv (j + 6 * m)).2.1 k
          (Nat.pos_of_ne_zero hk)]
        split_ifs <;> simp
    have hchi := euler_chi_zpow_norm_le_one (D := D) v
      ((U.repr u : F) / (primeGen R v : F) ^ j) (k : ℤ)
    let E : ℂ := -(k : ℂ) * w - 6 * (m : ℂ) * z
    have hpow : ‖(q : ℂ) ^ E‖ = q ^ E.re :=
      Complex.norm_cpow_eq_rpow_re_of_pos hqpos E
    have hEre : E.re = -(k : ℝ) * w.re - 6 * (m : ℝ) * z.re := by
      simp [E, Complex.mul_re] <;> ring
    have hn :
        ‖chi D v ((U.repr u : F) / (primeGen R v : F) ^ j) ^ (k : ℤ) *
          localC R v hv 0 k (j + 6 * m) * (q : ℂ) ^ E‖ ≤ q ^ E.re := by
      rw [norm_mul, norm_mul, hpow]
      calc
        _ ≤ 1 * 1 * q ^ E.re := by gcongr
        _ = _ := by ring
    rw [hEre] at hn
    have he' : i.1.1 = 0 := he
    have hl' : i.2.1 = 0 := hl
    have hn' : ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
        q ^ (-(k : ℝ) * w.re - 6 * (m : ℝ) * z.re) := by
      simpa [localEulerTerm, he', hl', q, j, k, m, E] using hn
    refine hn'.trans (Real.rpow_le_rpow_of_exponent_le hq.le ?_)
    rw [hl]
    simp
  · have htpos : 0 < e + 3 * l := Nat.pos_of_ne_zero ht
    by_cases hk : k ≤ 1
    · have hs := po_H_absolute_positive_term_norm_le R η U u v hv ξ w z i htpos hk
      have hepart : (e : ℝ) * (1 / 2 - ξ.re) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg e) (by linarith)
      have hkcast : (k : ℝ) ≤ 1 := by exact_mod_cast hk
      have hexp : (e : ℝ) * (1 / 2 - ξ.re) + (l : ℝ) * (2 - 3 * ξ.re) +
          (k : ℝ) * (1 / 2 - w.re) - 6 * (m : ℝ) * z.re ≤
          1 / 2 + (l : ℝ) * (2 - 3 * ξ.re) - (k : ℝ) * w.re -
            6 * (m : ℝ) * z.re := by
        nlinarith only [hepart, hkcast]
      exact hs.trans (Real.rpow_le_rpow_of_exponent_le hq.le hexp)
    · have hkge : 2 ≤ k := by omega
      have hCzero := ((po_C_local_values R v hv (j + 6 * m)).2.2
        (e + 3 * l) htpos).2.2.1 k hkge
      have hzero : localEulerTerm R η U u v hv ξ w z i = 0 := by
        simp [localEulerTerm, hCzero, e, l, k, m, j]
      rw [hzero, norm_zero]
      exact Real.rpow_nonneg hqpos.le _
end ArtinPrimitiveRoots.Proofs.e_f
