import ArtinPrimitiveRoots.A2.ZeroFree.Results
import ArtinPrimitiveRoots.A2.FSide
import ArtinPrimitiveRoots.A2.Proofs.«A2-ZERO-SHIFT».ReciprocalBridge
import ArtinPrimitiveRoots.A2.Proofs.A2_ZERO_DETECT.Detect
import ArtinPrimitiveRoots.A2.Proofs.«A2-FE-GLUE».CharacterBridge
import ArtinPrimitiveRoots.A2.Proofs.«A2-FE-GLUE».GammaRatio
import ArtinPrimitiveRoots.A2.Proofs.«A2-FE-GLUE».ConvexityPartial
import ArtinPrimitiveRoots.A2.Proofs.ZF_CONVEXITY.GammaReal
import ArtinPrimitiveRoots.Hecke.Dedekind
import ArtinPrimitiveRoots.Hecke.Convexity
import ArtinPrimitiveRoots.Hecke.Proofs.«HK-FE».hk_fe_export_to_ext_hecke_continuation
import Mathlib.Analysis.Complex.PhragmenLindelof
import Mathlib.Analysis.Complex.Hadamard
import OAI.NumberTheory.DirichletL.GammaZeroDetector
import OAI.NumberTheory.DirichletL.LogarithmicControl

/-!
# Section 6: conductor growth, convexity, and zero detection
-/

set_option autoImplicit false

open NumberField IsDedekindDomain
open NumberField.Units Filter MeasureTheory Asymptotics
open scoped Classical
open scoped Topology

noncomputable section

namespace ArtinPrimitiveRoots.A2

variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

/-- **zf:convexity** (06-zero-free.tex:139-163): the conductor-uniform Hecke convexity bound,
with the number-field-dependent height exponent chosen before `ε`. Uses the corrected nonzero
primitive-conductor predicate from rev-a2. -/
theorem zf_convexity [IsTotallyComplex F] :
    ∃ A_F : ℝ, 0 < A_F ∧
      ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
        ∀ (ω : ArtinPrimitiveRoots.A1.HeckeChar F), IsOfFinOrder ω → ω ≠ 1 →
          ∀ 𝔣 : Ideal (𝓞 F), IsPrimitiveConductor ω 𝔣 →
            ∀ Λ : ℂ → ℂ,
              Differentiable ℂ Λ ∧
              (∀ s : ℂ, 1 < s.re → Λ s = heckeLSeries ω s) →
              (∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
                ‖Λ s‖ ≤ C * Real.rpow (Ideal.absNorm 𝔣 : ℝ) (1 / 2 + ε) *
                  Real.rpow (2 + |s.im|) A_F) ∧
              (∀ s : ℂ, 3 / 1000 ≤ s.re → s.re ≤ 4 →
                ‖(s - 1) * NumberField.dedekindZeta F s‖ ≤
                  C * Real.rpow (2 + |s.im|) A_F) := by
  exact ArtinPrimitiveRoots.Proofs.A2FreqP.zf_convexity_totallyComplex inferInstance

/-- Convert zf:convexity (06:139-163) to the exact growth hypothesis used in the corrected
detector statements; the chosen height exponent remains the same. -/
theorem zf_convexity_growth_bound [IsTotallyComplex F] :
    ∃ A_F : ℝ, 0 < A_F ∧ ConductorHeightBound (F := F) A_F := by
  obtain ⟨A_F, hAF, hconv⟩ := zf_convexity (F := F)
  refine ⟨A_F, hAF, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hconv ε hε
  refine ⟨C, hC, ?_⟩
  intro ω hω hnon 𝔣 h𝔣 L s hleft hright
  have hL := hbound ω hω hnon 𝔣 h𝔣 L.value
    ⟨L.differentiable, L.agrees⟩
  exact hL.1 s hleft hright

/-- **zf:row-conductor-family** (06-zero-free.tex:13-30): dyadic frequency rows have linear
count, conductor `O(q_u)`, pairwise distinct primitive twists, and only finitely many fixed
S-components. Corrected per rev-a2 to require the quantitative frequency hypotheses; its adapter
from the complete `FrequencyData` dictionary is proved in this declaration. -/
theorem zf_row_conductor_family
    (S : ArtinPrimitiveRoots.A1.SData F CE condη)
    (D : ArtinPrimitiveRoots.A1.FieldData F)
    (η : ArtinPrimitiveRoots.A1.HeckeChar F) (hη : IsOfFinOrder η)
    (fd : FrequencyData S D η) :
    ∃ Ccount Ccond : ℝ, 0 < Ccount ∧ 0 < Ccond ∧
      ∃ 𝓛S : Finset (SLocalCharacter S),
        ∀ U : ℝ, 2 ≤ U →
          (∀ E : Finset fd.U, (∀ u ∈ E, U ≤ fd.q u ∧ fd.q u < 2 * U) →
            (E.card : ℝ) ≤ Ccount * U) ∧
          (∀ u, U ≤ fd.q u → fd.q u < 2 * U →
            ∃ 𝔣 : Ideal (𝓞 F), IsPrimitiveConductor (fd.omega u) 𝔣 ∧
              (Ideal.absNorm 𝔣 : ℝ) ≤ Ccond * U ∧
              SComponent S (fd.omega u) ∈ 𝓛S) ∧
          (∀ u v, U ≤ fd.q u → fd.q u < 2 * U →
            U ≤ fd.q v → fd.q v < 2 * U → fd.omega u = fd.omega v → u = v) ∧
              (∀ u, fd.kummer u = 1 ↔ u = fd.one) := by
  obtain ⟨Ccount, hCcount, hcount⟩ := fd.dyadic_count
  obtain ⟨Cf, hCf, hcond⟩ := fd.conductor_bound
  obtain ⟨LS, hLS⟩ := fd.local_components_finite
  refine ⟨Ccount, 2 * Cf, hCcount, by positivity, LS, ?_⟩
  intro U hU
  obtain ⟨hfinite, hbound⟩ := hcount U hU
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E hE
    let shell : Set fd.U := {u | U ≤ fd.q u ∧ fd.q u < 2 * U}
    have hsubset : (E : Set fd.U) ⊆ shell := by
      intro u hu
      exact hE u hu
    have hcardle := Set.ncard_le_ncard hsubset hfinite
    calc
      (E.card : ℝ) = (Set.ncard (E : Set fd.U) : ℝ) := by simp
      _ ≤ (Set.ncard shell : ℝ) := by exact_mod_cast hcardle
      _ ≤ Ccount * U := hbound
  · intro u hu hu2
    obtain ⟨f, hprim, hnorm⟩ := hcond u
    refine ⟨f, hprim, ?_, hLS u⟩
    calc
      (Ideal.absNorm f : ℝ) ≤ Cf * fd.q u := hnorm
      _ ≤ Cf * (2 * U) := by nlinarith [hCf]
      _ = (2 * Cf) * U := by ring
  · intro u v hu hu2 hv hv2 heq
    exact fd.omega_injective u v heq
  · exact fd.kummer_principal_iff

/-- **ext:ideal-count** (06-zero-free.tex:144): the number of integral ideals of norm at most
`t` is `O_F(t)`. -/
theorem ext_ideal_count :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 1 ≤ t →
      ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊).toFinset.card : ℝ) ≤ C * t := by
  classical
  let L : ℝ :=
    (2 ^ NumberField.InfinitePlace.nrRealPlaces F *
        (2 * Real.pi) ^ NumberField.InfinitePlace.nrComplexPlaces F *
        regulator F * NumberField.classNumber F) /
      (torsionOrder F * Real.sqrt |NumberField.discr F|)
  have hlim : Filter.Tendsto
      (fun s : ℝ =>
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ s} : ℝ) / s)
      Filter.atTop (𝓝 L) := by
    simpa [L] using (Ideal.tendsto_norm_le_div_atTop F)
  have hcard (t : ℝ) (ht : 0 ≤ t) :
      ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊).toFinset.card : ℝ) =
        (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ t} : ℝ) := by
    have hsub :
        {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ t} ≃
          {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ ⌊t⌋₊} :=
      Equiv.subtypeEquivRight fun I => by
        exact (Nat.le_floor_iff ht).symm
    have hset :
        ({I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌊t⌋₊} : Set (Ideal (𝓞 F))).Finite :=
      Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊
    have hnat :
        Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ ⌊t⌋₊} =
          (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊).toFinset.card := by
      change Nat.card ({I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌊t⌋₊} : Set (Ideal (𝓞 F))) = _
      rw [Nat.card_coe_set_eq,
        Set.ncard_eq_toFinset_card
          ({I : Ideal (𝓞 F) | Ideal.absNorm I ≤ ⌊t⌋₊} : Set (Ideal (𝓞 F))) hset]
    calc
      _ = (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ ⌊t⌋₊} : ℝ) := by
        exact_mod_cast hnat.symm
      _ = _ := by exact_mod_cast (Nat.card_congr hsub).symm
  have hnear_event : ∀ᶠ s : ℝ in Filter.atTop,
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ s} : ℝ) / s ∈ Metric.ball L 1 :=
    hlim.eventually (Metric.ball_mem_nhds L (by norm_num : (0 : ℝ) < 1))
  obtain ⟨T, hT⟩ := Filter.eventually_atTop.1 hnear_event
  let T₀ : ℝ := max T 1
  let B₀ : ℝ :=
    ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊T₀⌋₊).toFinset.card : ℝ)
  let C : ℝ := max (|L| + 2) (B₀ + 1)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro t ht
    by_cases hTt : T ≤ t
    · have hnear := hT t hTt
      have hnear' : |(Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ t} : ℝ) / t - L| < 1 := by
        simpa only [Metric.mem_ball, Real.dist_eq, abs_sub_comm] using hnear
      have hratio :
          (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ t} : ℝ) / t ≤ |L| + 1 := by
        rcases abs_lt.mp hnear' with ⟨_, hright⟩
        linarith [le_abs_self L]
      have ht0 : 0 ≤ t := le_trans (by norm_num) ht
      have htpos : 0 < t := lt_of_lt_of_le (by norm_num) ht
      have hC : |L| + 1 ≤ C := by dsimp [C]; linarith [le_max_left (|L| + 2) (B₀ + 1)]
      have hmul := mul_le_mul_of_nonneg_right (hratio.trans hC) ht0
      calc
        ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊).toFinset.card : ℝ) =
            (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ t} : ℝ) := hcard t ht0
        _ = ((Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ t} : ℝ) / t) * t := by
          field_simp
        _ ≤ C * t := hmul
    · have hlt : t < T := lt_of_not_ge hTt
      have htT : t ≤ T₀ := by dsimp [T₀]; exact le_trans hlt.le (le_max_left T 1)
      have hfloor : ⌊t⌋₊ ≤ ⌊T₀⌋₊ := Nat.floor_mono htT
      have hfinset :
          (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊).toFinset ⊆
            (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊T₀⌋₊).toFinset := by
        intro I hI
        simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hI ⊢
        exact hI.trans hfloor
      have hcount :
          ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊t⌋₊).toFinset.card : ℝ) ≤ B₀ := by
        dsimp [B₀]
        exact_mod_cast (Finset.card_le_card hfinset)
      have hC : B₀ ≤ C := by dsimp [C]; exact le_max_of_le_right (le_of_lt (by linarith))
      have hmul := le_trans hcount hC
      exact hmul.trans (by nlinarith [ht, le_of_lt (by positivity : 0 < C)])

theorem zeroFreeNodeAux_detector_ideal_rpow_partial_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X →
      (∑ I ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) X).toFinset,
        if I = ⊥ then 0 else Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2)) ≤
          C * Real.sqrt X := by
  classical
  obtain ⟨Ccount, hCcount, hcount⟩ := ext_ideal_count (F := F)
  let q : ℝ := Real.sqrt 2
  have hqpos : 0 < q := by positivity
  have hqone : 1 < q := by
    dsimp [q]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  let C : ℝ := Ccount * 2 * q / (q - 1)
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro X hX
    let Cut (n : ℕ) : Finset (Ideal (𝓞 F)) :=
      (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) n).toFinset
    let T : Finset (Ideal (𝓞 F)) := (Cut X).filter (fun I => I ≠ ⊥)
    let w (I : Ideal (𝓞 F)) : ℝ := Real.rpow (Ideal.absNorm I : ℝ) (-1 / 2)
    let m : ℕ := Nat.log 2 X
    have hXne : X ≠ 0 := by omega
    have hTsum :
        (∑ I ∈ Cut X, if I = ⊥ then 0 else w I) = ∑ I ∈ T, w I := by
      calc
        _ = ∑ I ∈ Cut X, if I ≠ ⊥ then w I else 0 := by
          apply Finset.sum_congr rfl
          intro I hI
          by_cases hbot : I = ⊥ <;> simp [hbot]
        _ = ∑ I ∈ T, w I := by
          simpa [T, Cut] using
            (Finset.sum_filter (s := Cut X) (p := fun I => I ≠ ⊥) (f := w)).symm
    have hmap : ∀ I ∈ T, Nat.log 2 (Ideal.absNorm I) ∈ Finset.range (m + 1) := by
      intro I hI
      have hmem := Finset.mem_filter.mp hI
      have hnormne : Ideal.absNorm I ≠ 0 := by
        intro hn
        exact hmem.2 (Ideal.absNorm_eq_zero_iff.mp hn)
      have hnormle : Ideal.absNorm I ≤ X := by
        simpa [Cut] using hmem.1
      have hpow : 2 ^ Nat.log 2 (Ideal.absNorm I) ≤ Ideal.absNorm I :=
        Nat.pow_log_le_self 2 hnormne
      have hlogle : Nat.log 2 (Ideal.absNorm I) ≤ m := by
        dsimp [m]
        exact Nat.le_log_of_pow_le Nat.one_lt_two (hpow.trans hnormle)
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le hlogle)
    have hfiber :
        (∑ k ∈ Finset.range (m + 1),
          ∑ I ∈ T with Nat.log 2 (Ideal.absNorm I) = k, w I) =
        ∑ I ∈ T, w I :=
      Finset.sum_fiberwise_of_maps_to hmap w
    have hqroot (k : ℕ) : q ^ k = Real.sqrt ((2 : ℝ) ^ k) := by
      induction k with
      | zero => simp [q]
      | succ k ih =>
        calc
          q ^ (k + 1) = q ^ k * q := by rw [pow_succ]
          _ = Real.sqrt ((2 : ℝ) ^ k) * Real.sqrt 2 := by rw [ih]
          _ = Real.sqrt ((2 : ℝ) ^ k * 2) :=
            (Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k) 2).symm
          _ = Real.sqrt ((2 : ℝ) ^ (k + 1)) := by rw [pow_succ]
    have hshell (k : ℕ) (hk : k ∈ Finset.range (m + 1)) :
        (∑ I ∈ T with Nat.log 2 (Ideal.absNorm I) = k, w I) ≤
          2 * Ccount * q ^ k := by
      let shell : Finset (Ideal (𝓞 F)) := T.filter
        (fun I => Nat.log 2 (Ideal.absNorm I) = k)
      let all : Finset (Ideal (𝓞 F)) :=
        (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F)
          ⌊(2 : ℝ) ^ (k + 1)⌋₊).toFinset
      have hsub : shell ⊆ all := by
        intro I hI
        have hmem := Finset.mem_filter.mp hI
        have hlt : Ideal.absNorm I < 2 ^ (k + 1) := by
          simpa [hmem.2] using
            (Nat.lt_pow_succ_log_self Nat.one_lt_two (Ideal.absNorm I))
        have hltReal : (Ideal.absNorm I : ℝ) < (2 : ℝ) ^ (k + 1) := by
          exact_mod_cast hlt
        have hnormleFloor : Ideal.absNorm I ≤ ⌊(2 : ℝ) ^ (k + 1)⌋₊ :=
          (Nat.le_floor_iff (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k + 1))).2 hltReal.le
        have hall : I ∈ all := by
          change I ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F)
            ⌊(2 : ℝ) ^ (k + 1)⌋₊).toFinset
          simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] using hnormleFloor
        simpa [all] using hall
      have hcard : (shell.card : ℝ) ≤ Ccount * (2 ^ (k + 1) : ℝ) := by
        have hcardNat : shell.card ≤ all.card := Finset.card_le_card hsub
        have hcardReal : (shell.card : ℝ) ≤ all.card := by exact_mod_cast hcardNat
        have hcountk := hcount ((2 : ℝ) ^ (k + 1))
          (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))
        have hcountAll : (all.card : ℝ) ≤ Ccount * (2 ^ (k + 1) : ℝ) := by
          change ((Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F)
            ⌊(2 : ℝ) ^ (k + 1)⌋₊).toFinset.card : ℝ) ≤
              Ccount * ((2 : ℝ) ^ (k + 1))
          exact hcountk
        exact hcardReal.trans hcountAll
      have hweight (I : Ideal (𝓞 F)) (hI : I ∈ shell) :
          w I ≤ Real.rpow (2 ^ k : ℝ) (-1 / 2) := by
        have hmem := Finset.mem_filter.mp hI
        have hT := Finset.mem_filter.mp hmem.1
        have hnormpos : 0 < Ideal.absNorm I := by
          exact Nat.pos_of_ne_zero (by
            intro hn
            exact hT.2 (Ideal.absNorm_eq_zero_iff.mp hn))
        have hpowNat : 2 ^ k ≤ Ideal.absNorm I := by
          rw [← hmem.2]
          exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hnormpos)
        have hpowReal : (2 : ℝ) ^ k ≤ (Ideal.absNorm I : ℝ) := by
          exact_mod_cast hpowNat
        dsimp [w]
        rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
        rw [Real.rpow_neg (by positivity : 0 ≤ (Ideal.absNorm I : ℝ)) (1 / 2),
          Real.rpow_neg (by positivity : 0 ≤ (2 : ℝ) ^ k) (1 / 2),
          ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
        simpa only [one_div] using
          (one_div_le_one_div_of_le (Real.sqrt_pos.2 (by positivity))
            (Real.sqrt_le_sqrt hpowReal))
      have hsum :
          (∑ I ∈ shell, w I) ≤
            (shell.card : ℝ) * Real.rpow (2 ^ k : ℝ) (-1 / 2) := by
        calc
          _ ≤ ∑ I ∈ shell, Real.rpow (2 ^ k : ℝ) (-1 / 2) :=
            Finset.sum_le_sum fun I hI => hweight I hI
          _ = _ := by simp
      have hprod :
          (2 ^ (k + 1) : ℝ) * Real.rpow (2 ^ k : ℝ) (-1 / 2) = 2 * q ^ k := by
        have hpowHalf : Real.rpow (2 ^ k : ℝ) (-1 / 2) = (q ^ k)⁻¹ := by
          calc
            Real.rpow (2 ^ k : ℝ) (-1 / 2) =
                (Real.rpow (2 ^ k : ℝ) (1 / 2))⁻¹ := by
              rw [show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by norm_num]
              exact Real.rpow_neg (by positivity) (1 / 2)
            _ = (Real.sqrt ((2 : ℝ) ^ k))⁻¹ :=
              congrArg Inv.inv (Real.sqrt_eq_rpow _).symm
            _ = (q ^ k)⁻¹ := by rw [hqroot k]
        rw [pow_succ, hpowHalf]
        have hqpow : (q ^ k) ^ 2 = (2 : ℝ) ^ k := by
          calc
            (q ^ k) ^ 2 = q ^ (k * 2) := by rw [← pow_mul]
            _ = (q ^ 2) ^ k := by rw [Nat.mul_comm, pow_mul]
            _ = (2 : ℝ) ^ k := by
              rw [show q ^ 2 = 2 by dsimp [q]; exact Real.sq_sqrt (by norm_num)]
        have hqkpos : 0 < q ^ k := pow_pos hqpos k
        rw [← hqpow]
        field_simp [ne_of_gt hqkpos]
      calc
        _ = ∑ I ∈ shell, w I := by rfl
        _ ≤ _ := hsum.trans (mul_le_mul_of_nonneg_right hcard
          (Real.rpow_nonneg (by positivity) _))
        _ = 2 * Ccount * q ^ k := by rw [mul_assoc, hprod]; ring
    have hgeom :
        (∑ k ∈ Finset.range (m + 1), q ^ k) ≤ q ^ (m + 1) / (q - 1) := by
      have hgeomEq := geom_sum_mul_of_one_le (le_of_lt hqone) (m + 1)
      apply (le_div_iff₀ (sub_pos.mpr hqone)).2
      nlinarith [hgeomEq, pow_nonneg (le_of_lt hqpos) (m + 1)]
    have hpowUpper : 2 ^ (m + 1) ≤ 2 * X := by
      have hm : 2 ^ m ≤ X := Nat.pow_log_le_self 2 hXne
      rw [pow_succ]
      omega
    have hrootUpper : q ^ (m + 1) ≤ q * Real.sqrt X := by
      calc
        q ^ (m + 1) = Real.sqrt ((2 : ℝ) ^ (m + 1)) := hqroot (m + 1)
        _ ≤ Real.sqrt (2 * X) := by
          apply Real.sqrt_le_sqrt
          exact_mod_cast hpowUpper
        _ = q * Real.sqrt X := by
          dsimp [q]
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hsumBound : (∑ I ∈ T, w I) ≤ C * Real.sqrt X := by
      rw [← hfiber]
      calc
        _ ≤ ∑ k ∈ Finset.range (m + 1), 2 * Ccount * q ^ k :=
          Finset.sum_le_sum fun k hk => hshell k hk
        _ = 2 * Ccount * ∑ k ∈ Finset.range (m + 1), q ^ k := by rw [Finset.mul_sum]
        _ ≤ 2 * Ccount * (q ^ (m + 1) / (q - 1)) := by
          exact mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ ≤ 2 * Ccount * (q * Real.sqrt X / (q - 1)) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact div_le_div_of_nonneg_right hrootUpper (by positivity)
        _ = C * Real.sqrt X := by dsimp [C]; ring
    calc
      _ = ∑ I ∈ T, w I := hTsum
      _ ≤ C * Real.sqrt X := hsumBound



end ArtinPrimitiveRoots.A2
