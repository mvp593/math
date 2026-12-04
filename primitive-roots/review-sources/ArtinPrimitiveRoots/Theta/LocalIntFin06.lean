import ArtinPrimitiveRoots.Theta.LocalIntFin05

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem localIntAux_jacquetTrunc_unipotent (L : FinLocalCover D H v) (A : AddCharData F)
    (μ : LocHaar v) (N : ℕ) (f : L.L → V) (t : v.adicCompletion F)
    (ht : t ∈ ball v (-(N : ℤ))) :
    jacquetTrunc L A μ N (rtr (L.n (Multiplicative.ofAdd t)) f) =
      A.ψ v t • jacquetTrunc L A μ N f := by
  let B := ball v (-(N : ℤ))
  let kfun := fun x => A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x))
  have hphase (x : v.adicCompletion F) :
      A.ψ v (-x) = A.ψ v t * A.ψ v (-(t + x)) := by
    have harg : -x = t + (-(t + x)) := by abel
    rw [harg, AddChar.map_add_eq_mul]
  have hgroup (x : v.adicCompletion F) :
      L.w * L.n (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd t) =
        L.w * L.n (Multiplicative.ofAdd (t + x)) := by
    calc
      _ = L.w * (L.n (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd t)) := by
        simp [mul_assoc]
      _ = L.w * L.n (Multiplicative.ofAdd x * Multiplicative.ofAdd t) := by
        rw [← map_mul]
      _ = L.w * L.n (Multiplicative.ofAdd (x + t)) := by rw [ofAdd_add]
      _ = L.w * L.n (Multiplicative.ofAdd (t + x)) := by rw [add_comm]
  have hkernel (x : v.adicCompletion F) :
      A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x) *
        L.n (Multiplicative.ofAdd t)) = A.ψ v t • kfun (t + x) := by
    rw [hphase x, hgroup x]
    simp [kfun, smul_smul]
  unfold jacquetTrunc
  change (∫ x in B, A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x) *
        L.n (Multiplicative.ofAdd t)) ∂μ.μ) =
      A.ψ v t • ∫ x in B, kfun x ∂μ.μ
  calc
    _ = ∫ x in B, A.ψ v t • kfun (t + x) ∂μ.μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hkernel x
    _ = A.ψ v t • ∫ x in B, kfun (t + x) ∂μ.μ := by rw [integral_smul]
    _ = A.ψ v t • ∫ x in B, kfun x ∂μ.μ := by
      congr 1
      exact localIntAux_integral_comp_addLeft_ball μ N t ht kfun

theorem localIntAux_jacquetTrunc_central (L : FinLocalCover D H v) (T : TorusRep D H v)
    (A : AddCharData F) (μ : LocHaar v) (s : ℂ) (N : ℕ) (f : L.L → T.V)
    (hf : IsSection L T s f) (ζ : rootsOfUnity 3 ℂ) :
    jacquetTrunc L A μ N (rtr (L.z ζ) f) =
      ((ζ : ℂˣ) : ℂ) • jacquetTrunc L A μ N f := by
  let B := ball v (-(N : ℤ))
  have hpoint (x : v.adicCompletion F) :
      A.ψ v (-x) • (rtr (L.z ζ) f) (L.w * L.n (Multiplicative.ofAdd x)) =
        ((ζ : ℂˣ) : ℂ) • (A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x))) := by
    change A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x) * L.z ζ) = _
    rw [← L.z_central ζ (L.w * L.n (Multiplicative.ofAdd x)),
      hf.2.1 ζ (L.w * L.n (Multiplicative.ofAdd x))]
    module
  unfold jacquetTrunc
  calc
    ∫ x in B, A.ψ v (-x) • (rtr (L.z ζ) f) (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ =
        ∫ x in B, ((ζ : ℂˣ) : ℂ) •
          (A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x))) ∂μ.μ := by
      apply integral_congr_ae
      filter_upwards [] with x
      exact hpoint x
    _ = ((ζ : ℂˣ) : ℂ) • ∫ x in B,
        A.ψ v (-x) • f (L.w * L.n (Multiplicative.ofAdd x)) ∂μ.μ := by
      rw [integral_smul]

theorem localIntAux_exists_ballNeg_nat (t : v.adicCompletion F) :
    ∃ N : ℕ, t ∈ ball v (-(N : ℤ)) := by
  by_cases ht : t = 0
  · refine ⟨0, ?_⟩
    simp [ht, ball]
  · have hval : Valued.v t ≠ 0 := by simpa [ht]
    lift Valued.v t to ℤ using hval with n hn
    refine ⟨n.natAbs, ?_⟩
    simp only [ball, Int.neg_neg]
    change Valued.v t ≤ WithZero.exp (n.natAbs : ℤ)
    rw [← hn]
    apply WithZero.exp_le_exp.mpr
    cases n with
    | ofNat k => simp
    | negSucc k => simp [Int.natAbs]; omega

theorem localIntAux_ballNeg_nat_mono {N M : ℕ} (hNM : N ≤ M) :
    ball v (-(N : ℤ)) ⊆ ball v (-(M : ℤ)) := by
  intro x hx
  simp only [ball, Int.neg_neg] at hx ⊢
  exact hx.trans (WithZero.exp_le_exp.mpr (by exact_mod_cast hNM))

theorem localIntAux_compact_subset_ballNeg_nat {s : Set (v.adicCompletion F)}
    (hs : IsCompact s) (coverPoint : ∀ x, ∃ N : ℕ, x ∈ ball v (-(N : ℤ))) :
    ∃ N : ℕ, s ⊆ ball v (-(N : ℤ)) := by
  let U : ℕ → Set (v.adicCompletion F) := fun N => ball v (-(N : ℤ))
  have hU : ∀ N, IsOpen (U N) := by
    intro N
    exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hcover : s ⊆ ⋃ N, U N := by
    intro x hx
    obtain ⟨N, hN⟩ := coverPoint x
    exact Set.mem_iUnion.2 ⟨N, hN⟩
  obtain ⟨t, ht⟩ := hs.elim_finite_subcover U hU hcover
  let M := t.sup id
  refine ⟨M, ?_⟩
  intro x hx
  rcases Set.mem_iUnion₂.mp (ht hx) with ⟨N, hN, hxN⟩
  apply localIntAux_ballNeg_nat_mono (by simpa [M] using Finset.le_sup (f := id) hN) hxN

theorem localIntAux_exists_ballTranslate_subset {U : Set (v.adicCompletion F)}
    (hU : IsOpen U) {x : v.adicCompletion F} (hx : x ∈ U) :
    ∃ N : ℕ, {z | z - x ∈ ball v (N : ℤ)} ⊆ U := by
  let K := v.adicCompletion F
  let _ : (Valued.v : Valuation K (WithZero (Multiplicative ℤ))).RankOne := inferInstance
  letI : NormedField K := inferInstance
  let π : Kˣ := unifLoc v
  have hπ : v.valuation F (unif (F := F) v) = WithZero.exp (-1 : ℤ) := by
    dsimp [unif]
    exact (HeightOneSpectrum.valuation_exists_uniformizer F v).choose_spec
  have hπcoerce : (π : K) = algebraMap F K (unif (F := F) v) := by
    simpa [π, unifLoc, toLoc, K]
  have hπval : Valued.v (π : K) = WithZero.exp (-1 : ℤ) := by
    rw [hπcoerce]
    change Valued.v (algebraMap F (v.adicCompletion F) (unif (F := F) v)) = _
    rw [IsDedekindDomain.HeightOneSpectrum.algebraMap_adicCompletion, Function.comp_apply,
      HeightOneSpectrum.valuedAdicCompletion_eq_valuation']
    exact hπ
  have hπnorm : ‖(π : K)‖ < 1 := by
    rw [Valued.toNormedField.norm_lt_one_iff, hπval]
    simp
  have hpow : Tendsto (fun n : ℕ => (π : K) ^ n) atTop (𝓝 (0 : K)) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hπnorm
  rcases Metric.mem_nhds_iff.mp (hU.mem_nhds hx) with ⟨ε, hε, hεU⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, ‖(π : K) ^ n‖ < ε := by
    filter_upwards [hpow.eventually (Metric.ball_mem_nhds 0 hε)] with n hn
    simpa [Metric.mem_ball, dist_zero_right] using hn
  obtain ⟨N, hNsmall⟩ := Filter.Eventually.exists hsmall
  let r : K := ((π ^ (N : ℤ) : Kˣ) : K)
  have hrval : Valued.v r = WithZero.exp (-(N : ℤ)) := by
    simp [r, hπval, ← WithZero.exp_zsmul]
  have hball : ball v (N : ℤ) = Metric.closedBall 0 ‖r‖ := by
    ext z
    simp only [ball, Metric.mem_closedBall, dist_zero_right]
    rw [← hrval]
    change Valued.v z ≤ Valued.v r ↔ ‖z‖ ≤ ‖r‖
    exact Valued.toNormedField.norm_le_iff.symm
  refine ⟨N, ?_⟩
  intro z hz
  have hnorm : ‖z - x‖ < ε := by
    have hzClosed : z - x ∈ Metric.closedBall (0 : K) ‖r‖ := by
      rw [← hball]
      exact hz
    have hz' : ‖z - x‖ ≤ ‖r‖ := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hzClosed
    have hrnorm : ‖r‖ < ε := by simpa [r] using hNsmall
    exact lt_of_le_of_lt hz' hrnorm
  have hdist : dist z x < ε := by simpa [dist_eq_norm] using hnorm
  exact hεU (Metric.mem_ball.mpr hdist)


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
