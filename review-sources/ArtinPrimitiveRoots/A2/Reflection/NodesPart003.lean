import ArtinPrimitiveRoots.A2.Proofs.«A2-QS-NARROW».Integralize
import ArtinPrimitiveRoots.A2.Reflection.NodesPart002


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
set_option maxHeartbeats 800000 in
lemma reflectionNodeAux_rf_qs_integral_rep (D : ArtinPrimitiveRoots.A1.FieldData F)
    {S : ArtinPrimitiveRoots.A1.SData F CE condη} (I : ArtinPrimitiveRoots.A1.SData.SqfExtIdeal S)
    (c : Fˣ) (hc : S.IsGen (c : F) I.1)
    (rowSupport : Finset (ArtinPrimitiveRoots.A1.FinPlace F))
    (hRowsDisjoint : Disjoint rowSupport S.Sf) :
    ∃ a : 𝓞 F,
      ArtinPrimitiveRoots.A2.IsExteriorGenerator S.Sf (reflectionNodeAux_rf_qs_support I) a ∧
      ∀ v ∈ rowSupport,
        ArtinPrimitiveRoots.A1.residue v (c : F) = ArtinPrimitiveRoots.A1.residue v (a : F) := by
  classical
  let SB := ArtinPrimitiveRoots.A2.a2_bridge_SYMBOL D S
  have hcR : (c : F) ∈ S.R := reflectionNodeAux_rf_qs_isGen_mem_R hc
  obtain ⟨b₀, hb₀, hb₀outside, a₀, ha₀⟩ :=
    ArtinPrimitiveRoots.A2.qs_integralize_generators_NQ2 S c hcR
  have hb₀row : ∀ v ∈ rowSupport, ArtinPrimitiveRoots.A1.residue v (b₀ : F) ≠ 0 := by
    intro v hv
    have hvS : v ∉ S.Sf := by
      intro hvS
      exact (Finset.disjoint_left.mp hRowsDisjoint) hv hvS
    exact hb₀outside v hvS
  obtain ⟨n, hn, hresOne⟩ :=
    reflectionNodeAux_rf_qs_powered_residue_one (D := D) (S := S) rowSupport b₀ hb₀row
  let b : 𝓞 F := b₀ ^ n
  let a : 𝓞 F := a₀ * b₀ ^ (2 * (n - 1))
  have hb : b ≠ 0 := pow_ne_zero _ hb₀
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn)
  have hexp : 2 + 2 * (n - 1) = 2 * n := by omega
  have ha : (a : F) = (c : F) * (b : F) ^ 2 := by
    change algebraMap (𝓞 F) F (a₀ * b₀ ^ (2 * (n - 1))) =
      (c : F) * (algebraMap (𝓞 F) F (b₀ ^ n)) ^ 2
    simp only [map_mul, map_pow]
    calc
      (a₀ : F) * (b₀ : F) ^ (2 * (n - 1)) =
          (c : F) * (b₀ : F) ^ 2 * (b₀ : F) ^ (2 * (n - 1)) :=
        congrArg (fun x : F => x * (b₀ : F) ^ (2 * (n - 1))) ha₀
      _ = (c : F) * ((b₀ : F) ^ 2 * (b₀ : F) ^ (2 * (n - 1))) := by ring
      _ = (c : F) * (b₀ : F) ^ (2 + 2 * (n - 1)) := by rw [← pow_add]
      _ = (c : F) * (b₀ : F) ^ (2 * n) := by rw [hexp]
      _ = (c : F) * ((b₀ : F) ^ n) ^ 2 := by
        congr 1
        calc
          (b₀ : F) ^ (2 * n) = ((b₀ : F) ^ 2) ^ n := by rw [pow_mul]
          _ = (b₀ : F) ^ (n * 2) := by rw [← pow_mul, Nat.mul_comm]
          _ = ((b₀ : F) ^ n) ^ 2 := by rw [pow_mul]
  have hresB (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∉ S.Sf) :
      ArtinPrimitiveRoots.A1.residue v (b : F) ≠ 0 := by
    have hb₀res : ArtinPrimitiveRoots.A1.residue v (b₀ : F) ≠ 0 := hb₀outside v hv
    have hmk : Ideal.Quotient.mk v.asIdeal b₀ ≠ 0 := by
      simpa [SB.residue_algebraMap] using hb₀res
    have hresEq : ArtinPrimitiveRoots.A1.residue v (b : F) =
        (Ideal.Quotient.mk v.asIdeal b₀) ^ n := by
      rw [SB.residue_algebraMap]
      dsimp [b]
      simp
    rw [hresEq]
    exact pow_ne_zero n hmk
  have hgenA := reflectionNodeAux_rf_qs_integral_generator_valid D I c hc b a hb hresB ha
  have hresEq (v : ArtinPrimitiveRoots.A1.FinPlace F) (hv : v ∈ rowSupport) :
      ArtinPrimitiveRoots.A1.residue v (c : F) = ArtinPrimitiveRoots.A1.residue v (a : F) := by
    have hvS : v ∉ S.Sf := by
      intro hvS
      exact (Finset.disjoint_left.mp hRowsDisjoint) hv hvS
    have hcval : HeightOneSpectrum.valuation F v (c : F) ≤ 1 := hcR v hvS
    have hbval : HeightOneSpectrum.valuation F v (b : F) ≤ 1 := v.valuation_le_one b
    have hb2val : HeightOneSpectrum.valuation F v ((b : F) ^ 2) ≤ 1 :=
      by
        rw [map_pow]
        exact pow_le_one₀ (bot_le : (0 : WithZero (Multiplicative ℤ)) ≤
          HeightOneSpectrum.valuation F v (b : F)) hbval
    have hbres1 : ArtinPrimitiveRoots.A1.residue v (b : F) = 1 := by
      simpa [b] using hresOne v hv
    have hb2res : ArtinPrimitiveRoots.A1.residue v ((b : F) ^ 2) = 1 := by
      have hcast : (b : F) ^ 2 = ((b ^ 2 : 𝓞 F) : F) := by simp
      rw [hcast, SB.residue_algebraMap]
      have hmk : Ideal.Quotient.mk v.asIdeal b = 1 := by
        simpa [SB.residue_algebraMap] using hbres1
      simp [map_pow, hmk]
    have hmul := SB.residue_mul v (c : F) ((b : F) ^ 2) hcval hb2val
    calc
      ArtinPrimitiveRoots.A1.residue v (c : F) =
          ArtinPrimitiveRoots.A1.residue v ((c : F) * (b : F) ^ 2) := by
            rw [hmul, hb2res, mul_one]
      _ = ArtinPrimitiveRoots.A1.residue v (a : F) := by rw [← ha]
  exact ⟨a, hgenA, fun v hv => hresEq v hv⟩

/-- Row elements in one fixed exterior ideal fiber. -/
def reflectionRowFiber (D : ArtinPrimitiveRoots.A1.FieldData F)
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (K : Set S.FSˣ) (t : S.FSˣ) (Z : ℝ) (hZ : 0 < Z)
    (I : ArtinPrimitiveRoots.A1.SData.ExtIdeal S) : Set (ReflectionRow S) :=
  {r | InReflectionBox D S K t Z hZ r ∧ r.ideal = I}

theorem reflectionNodeAux_rf_absFin_one (v : ArtinPrimitiveRoots.A1.FinPlace F) :
    ArtinPrimitiveRoots.A1.absFin v 1 = 1 := by
  have hv : (Ideal.absNorm v.asIdeal : NNReal) ≠ 0 :=
    HeightOneSpectrum.absNorm_ne_zero v
  simp [ArtinPrimitiveRoots.A1.absFin, hv]

theorem reflectionNodeAux_rf_absS_mul (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (x y : S.FS) : S.absS (x * y) = S.absS x * S.absS y := by
  have hnorm (v : S.Sf) : Ideal.absNorm v.1.asIdeal ≠ 0 := by
    have hv : (Ideal.absNorm v.1.asIdeal : NNReal) ≠ 0 :=
      HeightOneSpectrum.absNorm_ne_zero v.1
    exact_mod_cast hv
  simp [ArtinPrimitiveRoots.A1.SData.absS, ArtinPrimitiveRoots.A1.absFin,
    hnorm, Finset.prod_mul_distrib, Complex.normSq_mul]
  ring

theorem reflectionNodeAux_rf_absFin_eq_norm (v : ArtinPrimitiveRoots.A1.FinPlace F)
    (x : v.adicCompletion F) : ArtinPrimitiveRoots.A1.absFin v x = ‖x‖ := by
  dsimp [ArtinPrimitiveRoots.A1.absFin]
  rw [dif_pos (HeightOneSpectrum.absNorm_ne_zero v)]
  exact (FinitePlace.norm_def v x).symm

theorem reflectionNodeAux_rf_absFin_continuous (v : ArtinPrimitiveRoots.A1.FinPlace F) :
    Continuous (ArtinPrimitiveRoots.A1.absFin v) := by
  have h : ArtinPrimitiveRoots.A1.absFin v = fun x => ‖x‖ := by
    funext x
    exact reflectionNodeAux_rf_absFin_eq_norm v x
  rw [h]
  exact continuous_norm

theorem reflectionNodeAux_rf_absFin_nonneg (v : ArtinPrimitiveRoots.A1.FinPlace F)
    (x : v.adicCompletion F) : 0 ≤ ArtinPrimitiveRoots.A1.absFin v x := by
  unfold ArtinPrimitiveRoots.A1.absFin
  split_ifs <;> positivity

theorem reflectionNodeAux_rf_absS_continuous (S : ArtinPrimitiveRoots.A1.SData F CE condη) :
    Continuous S.absS := by
  unfold ArtinPrimitiveRoots.A1.SData.absS
  refine (continuous_finsetProd _ ?_).mul (continuous_finsetProd _ ?_)
  · intro v hv
    exact (reflectionNodeAux_rf_absFin_continuous v.1).comp
      ((continuous_apply v).comp continuous_fst)
  · intro w hw
    exact Complex.continuous_normSq.comp
      ((continuous_apply w).comp continuous_snd)

theorem reflectionNodeAux_rf_absS_one (S : ArtinPrimitiveRoots.A1.SData F CE condη) :
    S.absS (1 : S.FS) = 1 := by
  simp [ArtinPrimitiveRoots.A1.SData.absS, reflectionNodeAux_rf_absFin_one]

theorem reflectionNodeAux_rf_absS_nonneg (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (x : S.FS) : 0 ≤ S.absS x := by
  unfold ArtinPrimitiveRoots.A1.SData.absS
  apply mul_nonneg
  · apply Finset.prod_nonneg
    intro v hv
    exact reflectionNodeAux_rf_absFin_nonneg v.1 _
  · apply Finset.prod_nonneg
    intro w hw
    exact Complex.normSq_nonneg _

theorem reflectionNodeAux_rf_absS_units_pos (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (u : S.FSˣ) : 0 < S.absS (u : S.FS) := by
  have hprod : S.absS (u : S.FS) * S.absS ((u⁻¹ : S.FSˣ) : S.FS) = 1 := by
    calc
      _ = S.absS ((u : S.FS) * ((u⁻¹ : S.FSˣ) : S.FS)) :=
        (reflectionNodeAux_rf_absS_mul S _ _).symm
      _ = S.absS (1 : S.FS) := by
        congr 1
        exact congrArg Units.val (mul_inv_cancel u)
      _ = 1 := reflectionNodeAux_rf_absS_one S
  have hu : S.absS (u : S.FS) ≠ 0 := by
    intro hzero
    rw [hzero, zero_mul] at hprod
    exact zero_ne_one hprod
  exact lt_of_le_of_ne (reflectionNodeAux_rf_absS_nonneg S _) (Ne.symm hu)

theorem reflectionNodeAux_rf_absS_compact_bounds (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (K : Set S.FSˣ) (hK : IsCompact K) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧
      ∀ y ∈ K, c₁ ≤ S.absS (y : S.FS) ∧ S.absS (y : S.FS) ≤ c₂ := by
  let f : S.FSˣ → ℝ := fun y => S.absS (y : S.FS)
  have hf : Continuous f := reflectionNodeAux_rf_absS_continuous S |>.comp Units.continuous_val
  have hfpos (y : S.FSˣ) : 0 < f y := reflectionNodeAux_rf_absS_units_pos S y
  obtain ⟨c₁, hc₁, hlow⟩ := hK.exists_forall_le' hf.continuousOn (a := 0) (by
    intro y hy
    exact hfpos y)
  obtain ⟨B, hB⟩ := bddAbove_def.mp (hK.bddAbove_image hf.continuousOn)
  let c₂ := max B c₁ + 1
  refine ⟨c₁, c₂, hc₁, ?_, ?_⟩
  · dsimp [c₂]
    have hmax : c₁ ≤ max B c₁ := le_max_right _ _
    linarith
  · intro y hy
    constructor
    · exact hlow y hy
    · have hu := hB (f y) ⟨y, hy, rfl⟩
      dsimp [c₂]
      linarith [le_max_left B c₁]



end ArtinPrimitiveRoots.A2
