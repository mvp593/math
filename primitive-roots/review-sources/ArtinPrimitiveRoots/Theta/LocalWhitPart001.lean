import ArtinPrimitiveRoots.A1.ThetaInterface
import ArtinPrimitiveRoots.Theta.Shared
import ArtinPrimitiveRoots.Theta.LocalIntFin43
import ArtinPrimitiveRoots.Theta.Proofs.TH_WHITTAKER.Bruhat
import ArtinPrimitiveRoots.Theta.Proofs.TH_LOCAL_COEFF.TameKernel
import ArtinPrimitiveRoots.Theta.Proofs.TH_LOCAL_COEFF.UnitInversion
import ArtinPrimitiveRoots.Theta.Proofs.TH_LOCAL_COEFF.UnitShell

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

/-- The space of sections of `I(T, s)` (def:ind as a subspace). -/
def sectionSpace (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ) :
    Submodule ℂ (L.L → T.V) where
  carrier := {f | IsSection L T s f}
  add_mem' := by
    intro f g hf hg
    change IsSection L T s f at hf
    change IsSection L T s g at hg
    rcases hf with ⟨hf₁, hf₂, mf, hmf, hfr⟩
    rcases hg with ⟨hg₁, hg₂, mg, hmg, hgr⟩
    refine ⟨?_, ?_, max mf mg, le_trans hmf (Nat.le_max_left _ _), ?_⟩
    · intro x y h
      simp only [Pi.add_apply, hf₁, hg₁, map_add, smul_add]
    · intro ζ h
      calc
        (f + g) (L.z ζ * h) = f (L.z ζ * h) + g (L.z ζ * h) := rfl
        _ = ((ζ : ℂˣ) : ℂ) • f h + ((ζ : ℂˣ) : ℂ) • g h := by rw [hf₂, hg₂]
        _ = ((ζ : ℂˣ) : ℂ) • (f h + g h) := (smul_add _ _ _).symm
    · intro h k hk
      have hkf : k ∈ L.Kc mf := L.Kc_anti mf (max mf mg) hmf
        (Nat.le_max_left _ _) hk
      have hkg : k ∈ L.Kc mg := L.Kc_anti mg (max mf mg) hmg
        (Nat.le_max_right _ _) hk
      simp [Pi.add_apply, hfr h k hkf, hgr h k hkg]
  zero_mem' := by
    refine ⟨?_, ?_, L.m0, le_rfl, ?_⟩
    · intro x y g
      simp
    · intro ζ g
      simp
    · intro g k hk
      simp
  smul_mem' := by
    intro c f hf
    change IsSection L T s f at hf
    rcases hf with ⟨hf₁, hf₂, m, hm, hfr⟩
    refine ⟨?_, ?_, m, hm, ?_⟩
    · intro x y g
      change c • f (L.n (Multiplicative.ofAdd x) * L.a y * g) =
        ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) • T.σa y (c • f g)
      rw [hf₁, map_smul]
      exact smul_comm c ((absFin v y : ℂ) ^ ((1 : ℂ) / 2 + s)) (T.σa y (f g))
    · intro ζ g
      change c • f (L.z ζ * g) = ((ζ : ℂˣ) : ℂ) • (c • f g)
      rw [hf₂]
      exact smul_comm c ((ζ : ℂˣ) : ℂ) (f g)
    · intro g k hk
      simp [Pi.smul_apply, hfr g k hk]

/-- A subspace of functions stable under right translation. -/
def IsRtrStable {L : FinLocalCover D H v} {V : Type} [AddCommGroup V] [Module ℂ V]
    (W : Submodule ℂ (L.L → V)) : Prop :=
  ∀ f ∈ W, ∀ g : L.L, rtr g f ∈ W

/-- **def:whittaker**: a Whittaker functional with character `ψ_v` on a subspace `W`. -/
def IsWhittakerOn (L : FinLocalCover D H v) (A : AddCharData F) {V : Type} [AddCommGroup V]
    [Module ℂ V] (W : Submodule ℂ (L.L → V)) (Λ : (L.L → V) →ₗ[ℂ] ℂ) : Prop :=
  ∀ f ∈ W, ∀ t : v.adicCompletion F, Λ (rtr (L.n (Multiplicative.ofAdd t)) f) = A.ψ v t * Λ f

theorem localWhitAux_wh_ball_subset_nhds (x : v.adicCompletion F) {U : Set (v.adicCompletion F)}
    (hU : U ∈ nhds x) : ∃ m : ℕ, ∀ t ∈ ball v (m : ℤ), x + t ∈ U := by
  let K := v.adicCompletion F
  obtain ⟨γ, hγ⟩ :=
    (Valued.mem_nhds (R := K) (Γ₀ := WithZero (Multiplicative ℤ))).mp hU
  let γv : WithZero (Multiplicative ℤ) :=
    ValueGroup₀.embedding (f := (.ofClass (Valued.v : Valuation K _))) γ.1
  have hγv : γv ≠ 0 := by
    intro h
    have heq : ValueGroup₀.embedding (f := (.ofClass (Valued.v : Valuation K _))) γ.1 =
        ValueGroup₀.embedding (f := (.ofClass (Valued.v : Valuation K _))) 0 := by
      simpa [γv] using h
    exact (Units.ne_zero γ) (ValueGroup₀.embedding_injective heq)
  obtain ⟨m, hm⟩ := WithZero.exists_exp_neg_natCast_lt hγv
  refine ⟨m, ?_⟩
  intro t ht
  apply hγ
  change Valued.v.restrict ((x + t) - x) < γ.1
  rw [Valuation.restrict_lt_iff_lt_embedding]
  change Valued.v ((x + t) - x) < γv
  rw [show (x + t) - x = t by abel]
  exact lt_of_le_of_lt (by simpa [ball] using ht) hm

theorem localWhitAux_wh_ball_anti {i j : ℤ} (hij : i ≤ j) {x : v.adicCompletion F}
    (hx : x ∈ ball v j) : x ∈ ball v i := by
  change Valued.v x ≤ WithZero.exp (-j) at hx
  change Valued.v x ≤ WithZero.exp (-i)
  exact hx.trans (WithZero.exp_le_exp.mpr (by omega))

theorem localWhitAux_wh_ball_add {i : ℤ} {x y : v.adicCompletion F}
    (hx : x ∈ ball v i) (hy : y ∈ ball v i) : x + y ∈ ball v i := by
  change Valued.v x ≤ WithZero.exp (-i) at hx
  change Valued.v y ≤ WithZero.exp (-i) at hy
  change Valued.v (x + y) ≤ WithZero.exp (-i)
  exact Valuation.map_add_le _ hx hy

theorem localWhitAux_wh_ball_neg {i : ℤ} {x : v.adicCompletion F}
    (hx : x ∈ ball v i) : -x ∈ ball v i := by
  change Valued.v x ≤ WithZero.exp (-i) at hx
  change Valued.v (-x) ≤ WithZero.exp (-i)
  simpa using hx

theorem localWhitAux_wh_ball_isOpen (i : ℤ) : IsOpen (ball v i) := by
  change IsOpen {x : v.adicCompletion F | Valued.v x ≤ WithZero.exp (-i)}
  exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero

theorem localWhitAux_wh_ball_compact (m : ℕ) : IsCompact (ball v (m : ℤ)) := by
  let K := v.adicCompletion F
  letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  let R : ℝ := (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
    (WithZero.exp (-(m : ℤ))) : ℝ)
  have hball : ball v (m : ℤ) = Metric.closedBall (0 : K) R := by
    ext x
    simp only [ball, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    rw [FinitePlace.norm_def]
    simp only [R, NNReal.coe_le_coe]
    simpa using
      ((WithZeroMulInt.toNNReal_strictMono
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le
          (a := Valued.v x) (b := WithZero.exp (-(m : ℤ)))).symm
  rw [hball]
  exact hproper.isCompact_closedBall 0 R

theorem localWhitAux_wh_ball_compact_int (i : ℤ) : IsCompact (ball v i) := by
  let K := v.adicCompletion F
  letI : Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)) :=
    Finite.of_equiv _ (v.residueFieldEquivAdicCompletionIntegers (K := F)).toEquiv
  have hproper : ProperSpace K :=
    (Valued.integer.properSpace_iff_completeSpace_and_isDiscreteValuationRing_integer_and_finite_residueField
      (K := K) (Γ₀ := WithZero (Multiplicative ℤ))).mpr
      ⟨inferInstance, inferInstanceAs (IsDiscreteValuationRing (v.adicCompletionIntegers F)),
        inferInstanceAs (Finite (IsLocalRing.ResidueField (v.adicCompletionIntegers F)))⟩
  let R : ℝ := (WithZeroMulInt.toNNReal (HeightOneSpectrum.absNorm_ne_zero v)
    (WithZero.exp (-i)) : ℝ)
  have hball : ball v i = Metric.closedBall (0 : K) R := by
    ext x
    simp only [ball, Set.mem_setOf_eq, Metric.mem_closedBall, dist_zero_right]
    rw [FinitePlace.norm_def]
    simp only [R, NNReal.coe_le_coe]
    simpa using
      ((WithZeroMulInt.toNNReal_strictMono
        (HeightOneSpectrum.one_lt_absNorm_nnreal v)).le_iff_le
          (a := Valued.v x) (b := WithZero.exp (-i))).symm
  rw [hball]
  exact hproper.isCompact_closedBall 0 R

theorem localWhitAux_wh_section_bigcell_coordinate_locallyConstant
    (L : FinLocalCover D H v) (T : TorusRep D H v) (s : ℂ)
    (f : L.L → T.V) (hf : IsSection L T s f) (m : ℕ) (hm : L.m0 ≤ m)
    (hright : ∀ g, ∀ k ∈ L.Kc m, f (g * k) = f g) :
    IsLocallyConstant (fun t : v.adicCompletion F =>
      f (L.w * L.n (Multiplicative.ofAdd t))) := by
  rw [IsLocallyConstant.iff_exists_open]
  intro x
  let B : Set (v.adicCompletion F) := ball v (m : ℤ)
  let e : (v.adicCompletion F) ≃ₜ (v.adicCompletion F) := Homeomorph.addRight x
  refine ⟨e '' B, e.isOpenMap B (localWhitAux_wh_ball_isOpen (v := v) (m : ℤ)), ?_, ?_⟩
  · exact ⟨0, by simp [B, ball], by simp [e, Homeomorph.addRight]⟩
  · rintro y ⟨d, hd, rfl⟩
    have hn : L.n (Multiplicative.ofAdd (d + x)) =
        L.n (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd d) := by
      rw [show d + x = x + d by ring]
      rw [← map_mul]
      congr 1
    calc
      f (L.w * L.n (Multiplicative.ofAdd (d + x))) =
          f ((L.w * L.n (Multiplicative.ofAdd x)) *
            L.n (Multiplicative.ofAdd d)) := by rw [hn]; congr 1 <;> group
      _ = f (L.w * L.n (Multiplicative.ofAdd x)) :=
        hright _ _ (L.n_Kc m hm d (by simpa [B] using hd))


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
