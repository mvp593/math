import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.GammaSquarefree
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.GlobalAbsolute
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.IdealTupleBridge
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.PrimeCoefficient
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.FiniteExpansion
import ArtinPrimitiveRoots.A2.Proofs.A2_EULER.Parts.ProductLimit
import ArtinPrimitiveRoots.A2.Poisson.MissingPart012
import ArtinPrimitiveRoots.A2.Poisson.MissingPart026

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory
open Filter
open scoped Topology
open scoped Classical
open scoped Topology
noncomputable section
open Lean Elab Tactic
namespace ArtinPrimitiveRoots.A2

-- Reuse the imported closed proofs that the original definition order shared.
run_cmd Lean.Elab.Command.liftCoreM (ArtinPrimitiveRoots.Proofs.a2_euler_sol.seedImportedClosedProofs #[`ArtinPrimitiveRoots.A2.WeightSpec._proof_1, `ArtinPrimitiveRoots.A2.probeIntegrand._proof_1, `ArtinPrimitiveRoots.A2.calFTerm._proof_1, `ArtinPrimitiveRoots.A2.EulerHypotheses._proof_1])
open ArtinPrimitiveRoots A1 A2 ArtinPrimitiveRoots.Proofs.a2_euler_sol
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section PoissonSupplementary
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
theorem poissonAux_euler_localEuler_summable (u : U.U) (v : FinPlace F)
    (hv : v ∉ S.Sf) (ξ w z : ℂ) (hreg : initialRegion ξ w z) :
    Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      ‖localEulerTerm R η U u v hv ξ w z i‖) := by
  classical
  let q : ℝ := qI v.asIdeal
  let g : ℕ → ℝ := fun n => q ^ (-(n : ℝ))
  have hq : 1 < q := by dsimp [q]; exact qI_prime_gt_one v
  have hqpos : 0 < q := lt_trans zero_lt_one hq
  let r : ℝ := q⁻¹
  have hrpos : 0 < r := by dsimp [r]; positivity
  have hrlt : r < 1 := by
    dsimp [r]
    exact (inv_lt_one₀ hqpos).2 hq
  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hrpos.le hrlt
  have hg : Summable g := by
    apply hgeom.congr
    intro n
    dsimp [g, r]
    rw [Real.rpow_neg hqpos.le, Real.rpow_natCast, inv_pow]
  have hg_nonneg (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    exact Real.rpow_nonneg hqpos.le _
  have h2 : Summable (fun p : ℕ × ℕ => g p.1 * g p.2) :=
    hg.mul_of_nonneg hg hg_nonneg hg_nonneg
  have h3 : Summable (fun p : ℕ × (ℕ × ℕ) =>
      g p.1 * (g p.2.1 * g p.2.2)) :=
    hg.mul_of_nonneg h2 hg_nonneg (fun p =>
      mul_nonneg (hg_nonneg p.1) (hg_nonneg p.2))
  have hfin : Summable (fun _ : Fin 2 => (1 : ℝ)) := Summable.of_finite
  have hmajor : Summable (fun i : Fin 2 × ℕ × ℕ × ℕ =>
      1 * (g i.2.1 * (g i.2.2.1 * g i.2.2.2))) :=
    hfin.mul_of_nonneg h3 (fun _ => by norm_num)
      (fun p => mul_nonneg (hg_nonneg p.1) (mul_nonneg
        (hg_nonneg p.2.1) (hg_nonneg p.2.2)))
  have hgeomEq (l k m : ℕ) :
      q ^ (-((l + k + m : ℕ) : ℝ)) = g l * (g k * g m) := by
    dsimp [g]
    calc
      q ^ (-((l + k + m : ℕ) : ℝ)) = q ^ (-(l : ℝ) + (-(k : ℝ) + -(m : ℝ))) := by
        congr 1
        push_cast
        ring
      _ = q ^ (-(l : ℝ)) * (q ^ (-(k : ℝ)) * q ^ (-(m : ℝ))) := by
        rw [Real.rpow_add hqpos, Real.rpow_add hqpos]
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) ?_ hmajor
  intro i
  let l : ℕ := i.2.1
  let k : ℕ := i.2.2.1
  let m : ℕ := i.2.2.2
  calc
    ‖localEulerTerm R η U u v hv ξ w z i‖ ≤
        q ^ (-((l + k + m : ℕ) : ℝ)) := by
          simpa [q, l, k, m] using
            poissonAux_euler_localEulerTerm_norm_le R η U u v hv ξ w z hreg i
    _ = g l * (g k * g m) := hgeomEq l k m
    _ = 1 * (g l * (g k * g m)) := by ring

theorem poissonAux_po_Agen_isGen (c : S.SqfExtIdeal) (n : S.ExtIdeal) :
    S.IsGen (Agen R c n : F) (Aideal R c n).1 := by
  have hc := (bc.gen_spec (R.exterior.ofSqf c)).1
  have hn := (bc.gen_spec n).1
  have hn2 : S.IsGen ((bc.gen n * bc.gen n : Fˣ) : F) (n.1 * n.1) :=
    poissonAux_po_isGen_mul n.1 n.1 (bc.gen n) (bc.gen n) hn hn
  have hn3 : S.IsGen ((bc.gen n ^ 3 : Fˣ) : F) (n.1 ^ 3) := by
    have h := poissonAux_po_isGen_mul (n.1 * n.1) n.1 (bc.gen n * bc.gen n) (bc.gen n) hn2 hn
    simpa [pow_succ, pow_two, mul_assoc] using h
  have h := poissonAux_po_isGen_mul (R.exterior.ofSqf c).1 (n.1 ^ 3)
    (bc.gen (R.exterior.ofSqf c)) (bc.gen n ^ 3) hc hn3
  simpa [Agen, Aideal, R.exterior.mul_val, R.exterior.ofSqf_val,
    R.exterior.pow_val, mul_assoc] using h

theorem po_euler_local_factorization : ∀ u ξ w z, initialRegion ξ w z →
  Summable (fun p => ‖calFTerm R η U u ξ w z p‖) ∧
  (∀ v hv, Summable (fun i => ‖localEulerTerm R η U u v hv ξ w z i‖)) ∧
  HasProd (fun v : {v : FinPlace F // v ∉ S.Sf} => localEuler R η U u v.1 v.2 ξ w z) (calF R η U u ξ w z) := by
  intro u ξ w z hreg
  have hs := global_absolute R η U u ξ w z hreg (gamma_squarefree_norm_le_one R)
    (fun p => poissonAux_po_finiteFactor_norm_le R p.2.2.1 (Aideal R p.1 p.2.1) (Agen R p.1 p.2.1)
      (poissonAux_po_Agen_isGen R p.1 p.2.1) ((U.repr u : F) * (bc.gen p.2.2.2 : F) ^ 6))
  have hl := fun v hv => poissonAux_euler_localEuler_summable R η U u v hv ξ w z hreg
  let B := Classical.choice (ideal_tuple_bridge (S := S))
  have hc := prime_coefficient R η U B u ξ w z
  exact ⟨hs, hl, product_limit R η U B u ξ w z hs (finite_expansion R η U B u ξ w z hl hc)⟩
/-- Exact arithmetic input from A1 gauss-characters/vartheta-S, including finite order of η. -/
theorem poissonAux_euler_trace_eq_pair_sum_re [IsTotallyComplex F] (z : F) :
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

theorem poissonAux_euler_trace_eq_two_real_sum [IsTotallyComplex F] (z : F) :
    (Algebra.trace ℚ F z : ℂ) =
      (2 : ℂ) * ∑ w : InfinitePlace F, ((w.embedding z).re : ℂ) := by
  rw [poissonAux_euler_trace_eq_pair_sum_re]
  simp only [ComplexEmbedding.conjugate_coe_eq, Complex.add_conj,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [Finset.mul_sum]

theorem poissonAux_euler_arch_exp_eq_trace [IsTotallyComplex F] (z : F) :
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
          rw [poissonAux_euler_trace_eq_two_real_sum]
          ring

theorem poissonAux_euler_primeGen_isGen (v : FinPlace F) (hv : v ∉ S.Sf) :
    S.IsGen (primeGen R v : F) v.asIdeal := by
  have h := (bc.gen_spec (R.exterior.prime v hv)).1
  simpa [primeGen, hv, R.exterior.prime_val] using h

theorem poissonAux_euler_primeGen_other_valuation (v : FinPlace F) (hv : v ∉ S.Sf)
    (w : FinPlace F) (hw : w ∉ S.Sf) (hwv : w ≠ v) :
    HeightOneSpectrum.valuation F w (primeGen R v : F) = 1 := by
  have hpGen := poissonAux_euler_primeGen_isGen R v hv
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
  have hlog := poissonAux_euler_count_spanSingleton_eq_neg_log_valuation w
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


end PoissonSupplementary

end ArtinPrimitiveRoots.A2
