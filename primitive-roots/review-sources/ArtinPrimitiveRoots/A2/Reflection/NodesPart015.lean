import ArtinPrimitiveRoots.A2.Reflection.NodesPart014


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
theorem reflectionNodeAux_trivialRayTerm_summable :
    Summable (fun n : ℕ => ‖LSeries.term
      (ArtinPrimitiveRoots.Hecke.coeff (reflectionNodeAux_trivialRayChar (F := F)))
      ((3 / 2 : ℝ) : ℂ) n‖) := by
  have hs : 1 < (((3 / 2 : ℝ) : ℂ).re) := by norm_num
  exact (ArtinPrimitiveRoots.Hecke.LSeriesSummable_coeff
    (reflectionNodeAux_trivialRayChar (F := F)) hs).norm

def reflectionNodeAux_idealNormWeight (n : ℕ) : ℝ :=
  if n = 0 then 0 else Real.rpow (n : ℝ) (-(3 / 2 : ℝ))

theorem reflectionNodeAux_ideal_norm_weight_sum_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ,
      (∑ I ∈ (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) N).toFinset,
        reflectionNodeAux_idealNormWeight (Ideal.absNorm I)) ≤ C := by
  classical
  let η := reflectionNodeAux_trivialRayChar (F := F)
  let term : ℕ → ℝ := fun n =>
    ‖LSeries.term (ArtinPrimitiveRoots.Hecke.coeff η) ((3 / 2 : ℝ) : ℂ) n‖
  have hterm : Summable term := by
    simpa [term, η] using reflectionNodeAux_trivialRayTerm_summable (F := F)
  let Z : ℝ := ∑' n, term n
  have hZ : 0 ≤ Z := tsum_nonneg (fun n => norm_nonneg _)
  refine ⟨Z + 1, by positivity, ?_⟩
  intro N
  let EN := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) N
  let FN := EN.toFinset
  let ns := Finset.range (N + 1)
  let Eq (n : ℕ) := Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) n
  have hunion : FN = ns.biUnion (fun n => (Eq n).toFinset) := by
    ext I
    constructor
    · intro hI
      have hbound : Ideal.absNorm I ≤ N := EN.mem_toFinset.mp hI
      refine Finset.mem_biUnion.mpr ⟨Ideal.absNorm I, ?_, ?_⟩
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le hbound)
      · exact (Eq (Ideal.absNorm I)).mem_toFinset.mpr rfl
    · intro h
      change I ∈ ns.biUnion (fun n => (Eq n).toFinset) at h
      rw [Finset.mem_biUnion] at h
      rcases h with ⟨n, hn, hI⟩
      have hnorm := (Eq n).mem_toFinset.mp hI
      change Ideal.absNorm I = n at hnorm
      have hbound : Ideal.absNorm I ≤ N := by
        rw [hnorm]
        exact Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      exact EN.mem_toFinset.mpr hbound
  have hdisj : (ns : Set ℕ).PairwiseDisjoint (fun n => (Eq n).toFinset) := by
    intro n hn m hm hnm
    change Disjoint (↑((Eq n).toFinset)) (↑((Eq m).toFinset))
    rw [Finset.disjoint_left]
    intro I hIn hIm
    have h1 := (Eq n).mem_toFinset.mp hIn
    have h2 := (Eq m).mem_toFinset.mp hIm
    exact hnm (h1.symm.trans h2)
  have hsplit :
      (∑ I ∈ FN, reflectionNodeAux_idealNormWeight (Ideal.absNorm I)) =
        ∑ n ∈ ns, ∑ I ∈ (Eq n).toFinset, reflectionNodeAux_idealNormWeight (Ideal.absNorm I) := by
    rw [hunion, Finset.sum_biUnion hdisj]
  have hblock (n : ℕ) :
      (∑ I ∈ (Eq n).toFinset, reflectionNodeAux_idealNormWeight (Ideal.absNorm I)) =
        ((Eq n).toFinset.card : ℝ) * reflectionNodeAux_idealNormWeight n := by
    calc
      (∑ I ∈ (Eq n).toFinset, reflectionNodeAux_idealNormWeight (Ideal.absNorm I)) =
          ∑ I ∈ (Eq n).toFinset, reflectionNodeAux_idealNormWeight n := by
        apply Finset.sum_congr rfl
        intro I hI
        rw [(Eq n).mem_toFinset.mp hI]
      _ = ((Eq n).toFinset.card : ℝ) * reflectionNodeAux_idealNormWeight n := by simp
  have hcountCoeff (n : ℕ) (hn : n ≠ 0) :
      ((Eq n).toFinset.card : ℝ) * reflectionNodeAux_idealNormWeight n = term n := by
    have hcoeff := reflectionNodeAux_coeff_trivialRay_eq_idealCount (F := F) hn
    have hcard :
        ((Eq n).toFinset.card : ℝ) =
          (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n} : ℝ) := by
      exact_mod_cast (Nat.card_eq_card_finite_toFinset (Eq n)).symm
    rw [reflectionNodeAux_idealNormWeight, if_neg hn]
    dsimp [term]
    rw [LSeries.norm_term_eq, if_neg hn, hcoeff]
    simp only [Complex.norm_natCast, hcard]
    rw [show (((3 / 2 : ℝ) : ℂ).re) = 3 / 2 by simp,
      Real.rpow_neg (Nat.cast_nonneg n) (3 / 2)]
    ring_nf
  have hterm0 : reflectionNodeAux_idealNormWeight 0 = term 0 := by
    simp [reflectionNodeAux_idealNormWeight, term]
  have hblockEq (n : ℕ) :
      (∑ I ∈ (Eq n).toFinset, reflectionNodeAux_idealNormWeight (Ideal.absNorm I)) = term n := by
    by_cases hn : n = 0
    · subst n
      rw [hblock, hterm0]
      simp [term, LSeries.term]
    · rw [hblock, hcountCoeff n hn]
  have hsum :
      (∑ I ∈ FN, reflectionNodeAux_idealNormWeight (Ideal.absNorm I)) = ∑ n ∈ ns, term n := by
    rw [hsplit]
    apply Finset.sum_congr rfl
    intro n hn
    exact hblockEq n
  calc
    (∑ I ∈ FN, reflectionNodeAux_idealNormWeight (Ideal.absNorm I)) = ∑ n ∈ ns, term n := hsum
    _ ≤ ∑' n, term n := hterm.sum_le_tsum ns (fun n hn => norm_nonneg _)
    _ ≤ Z + 1 := by dsimp [Z]; linarith

/-- **rf:powerful-count** (04-reflection.tex:1035-1044). -/
theorem rf_powerful_count
    (S : ArtinPrimitiveRoots.A1.SData F CE condη) :
    ∃ C : ℝ, 0 < C ∧ ∀ P : ℝ, 1 ≤ P →
      (powerfulExteriorIdeals S P).card ≤ C * Real.rpow P (1 / 2 : ℝ) := by
  classical
  obtain ⟨C₀, hC₀, hIdealCount⟩ := ext_ideal_count (F := F)
  obtain ⟨Z, hZ, hWeightSum⟩ := reflectionNodeAux_ideal_norm_weight_sum_bound (F := F)
  refine ⟨2 * C₀ * (1 + C₀ + Z), by positivity, ?_⟩
  intro P hP
  let X : ℝ := 2 * P
  let R : ℝ := Real.sqrt X
  have hX : 1 ≤ X := by dsimp [X]; linarith
  have hR : 1 ≤ R := by
    dsimp [R]
    rw [← Real.sqrt_one]
    exact (Real.sqrt_le_sqrt_iff (by positivity : (0 : ℝ) ≤ X)).2 hX
  let E_R := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊R⌋₊
  let All := E_R.toFinset
  let T := powerfulExteriorIdeals S P
  let Pairs := (All ×ˢ All).filter fun q : Ideal (𝓞 F) × Ideal (𝓞 F) =>
    (Ideal.absNorm q.1 : ℝ) ^ 2 * (Ideal.absNorm q.2 : ℝ) ^ 3 ≤ X
  have hAllCard : (All.card : ℝ) ≤ C₀ * R := by
    simpa [All, E_R] using hIdealCount R hR
  have hWeightAll :
      (∑ K ∈ All, reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) ≤ Z := by
    simpa [All, E_R] using hWeightSum ⌊R⌋₊
  have hweightNonneg (K : Ideal (𝓞 F)) :
      0 ≤ reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by
    by_cases hK : Ideal.absNorm K = 0
    · simp [reflectionNodeAux_idealNormWeight, hK]
    · simp [reflectionNodeAux_idealNormWeight, hK]
      positivity
  have hRadiusSum :
      (∑ K ∈ All,
        (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K))) ≤
          R + (All.card : ℝ) + R * Z := by
    have hbot : (⊥ : Ideal (𝓞 F)) ∈ All := by
      apply E_R.mem_toFinset.mpr
      change Ideal.absNorm (⊥ : Ideal (𝓞 F)) ≤ ⌊R⌋₊
      simp
    have hrest :
        (∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)),
          (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K))) =
          ((All.erase (⊥ : Ideal (𝓞 F))).card : ℝ) +
            R * ∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)), reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by
      calc
        (∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)),
            (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K))) =
          ∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)),
            (1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) := by
              apply Finset.sum_congr rfl
              intro K hK
              rw [if_neg (Finset.mem_erase.mp hK).1]
        _ = ((All.erase (⊥ : Ideal (𝓞 F))).card : ℝ) +
              ∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)), R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by
          rw [Finset.sum_add_distrib]
          simp
        _ = ((All.erase (⊥ : Ideal (𝓞 F))).card : ℝ) +
              R * ∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)), reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by
          rw [Finset.mul_sum]
    calc
      (∑ K ∈ All,
          (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K))) =
        R + ∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)),
          (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) := by
            rw [← Finset.add_sum_erase All
              (fun K => if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) hbot]
            simp [hbot]
      _ = R + ((All.erase (⊥ : Ideal (𝓞 F))).card : ℝ) +
          R * ∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)), reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by
            rw [hrest]
            ring
      _ ≤ R + (All.card : ℝ) + R * Z := by
        have hcardErase := Finset.card_le_card (Finset.erase_subset (⊥ : Ideal (𝓞 F)) All)
        have hcardEraseR :
            ((All.erase (⊥ : Ideal (𝓞 F))).card : ℝ) ≤ (All.card : ℝ) := by
          exact_mod_cast hcardErase
        have hsumErase :
            (∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)), reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) ≤ Z := by
          calc
            _ ≤ ∑ K ∈ All, reflectionNodeAux_idealNormWeight (Ideal.absNorm K) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset (⊥ : Ideal (𝓞 F)) All)
                (fun K _ _ => hweightNonneg K)
            _ ≤ Z := hWeightAll
        have hRnonneg : 0 ≤ R := Real.sqrt_nonneg _
        have hscaled : R *
            (∑ K ∈ All.erase (⊥ : Ideal (𝓞 F)), reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) ≤ R * Z :=
          mul_le_mul_of_nonneg_left hsumErase hRnonneg
        linarith [hcardEraseR, hscaled]
  have hdecompData (i : T.attach) : i.1.1 ≠ ⊥ ∧ IsPowerful i.1.1 := by
    rcases Finset.mem_filter.mp i.1.2 with ⟨_, h⟩
    exact ⟨h.1.1, h.2⟩
  have hexist (i : T.attach) : ∃ A K : Ideal (𝓞 F), i.1.1 = A ^ 2 * K ^ 3 :=
    reflectionNodeAux_exists_powerful_decomposition i.1.1 (hdecompData i).1 (hdecompData i).2
  let decomp (i : T.attach) : Ideal (𝓞 F) × Ideal (𝓞 F) :=
    ⟨Classical.choose (hexist i),
      Classical.choose (Classical.choose_spec (hexist i))⟩
  have hdecomp (i : T.attach) : i.1.1 = (decomp i).1 ^ 2 * (decomp i).2 ^ 3 := by
    exact Classical.choose_spec (Classical.choose_spec (hexist i))
  have hdecInj : Function.Injective decomp := by
    intro i j hij
    apply Subtype.ext
    apply Subtype.ext
    calc
      i.1.1 = (decomp i).1 ^ 2 * (decomp i).2 ^ 3 := hdecomp i
      _ = (decomp j).1 ^ 2 * (decomp j).2 ^ 3 := by rw [hij]
      _ = j.1.1 := (hdecomp j).symm
  have hdecompInPairs (i : T.attach) : decomp i ∈ Pairs := by
    have hmem := i.1.2
    change i.1.1 ∈ powerfulExteriorIdeals S P at hmem
    rcases Finset.mem_filter.mp hmem with ⟨hbase, hprop⟩
    have hI0 : i.1.1 ≠ ⊥ := hprop.1.1
    have hA0 : (decomp i).1 ≠ ⊥ := by
      intro hA
      apply hI0
      simpa [hA] using hdecomp i
    have hK0 : (decomp i).2 ≠ ⊥ := by
      intro hK
      apply hI0
      simpa [hK] using hdecomp i
    have hNA0 : Ideal.absNorm (decomp i).1 ≠ 0 := by
      intro hN
      exact hA0 (Ideal.absNorm_eq_zero_iff.mp hN)
    have hNK0 : Ideal.absNorm (decomp i).2 ≠ 0 := by
      intro hN
      exact hK0 (Ideal.absNorm_eq_zero_iff.mp hN)
    have hNA1 : (1 : ℝ) ≤ (Ideal.absNorm (decomp i).1 : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hNA0)
    have hNK1 : (1 : ℝ) ≤ (Ideal.absNorm (decomp i).2 : ℝ) := by
      exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hNK0)
    have hNnat : Ideal.absNorm i.1.1 ≤ ⌊2 * P⌋₊ := by
      exact (Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊2 * P⌋₊).mem_toFinset.mp hbase
    have hNle : (Ideal.absNorm i.1.1 : ℝ) ≤ X := by
      calc
        _ ≤ (⌊2 * P⌋₊ : ℝ) := by exact_mod_cast hNnat
        _ ≤ 2 * P := Nat.floor_le (by positivity)
        _ = X := by rfl
    have hNprod : (Ideal.absNorm i.1.1 : ℝ) =
        (Ideal.absNorm (decomp i).1 : ℝ) ^ 2 *
          (Ideal.absNorm (decomp i).2 : ℝ) ^ 3 := by
      have h := congrArg Ideal.absNorm (hdecomp i)
      simpa only [map_mul, map_pow, Nat.cast_mul, Nat.cast_pow] using congrArg (fun n : ℕ => (n : ℝ)) h
    have hNA2 : (Ideal.absNorm (decomp i).1 : ℝ) ^ 2 ≤ X := by
      let qK : ℝ := (Ideal.absNorm (decomp i).2 : ℝ)
      have hNK1' : (1 : ℝ) ≤ qK := by simpa [qK] using hNK1
      have hK3 : (1 : ℝ) ≤ qK ^ 3 := by
        have hfac : qK ^ 3 - 1 = (qK - 1) * (qK ^ 2 + qK + 1) := by ring
        have hnonneg : 0 ≤ (qK - 1) * (qK ^ 2 + qK + 1) :=
          mul_nonneg (sub_nonneg.mpr hNK1') (by positivity)
        have hdiff : 0 ≤ qK ^ 3 - 1 := by rw [hfac]; exact hnonneg
        linarith
      let qA : ℝ := (Ideal.absNorm (decomp i).1 : ℝ)
      change qA ^ 2 ≤ X
      calc
        _ ≤ qA ^ 2 * qK ^ 3 := by
          calc
            qA ^ 2 = qA ^ 2 * 1 := by ring
            _ ≤ qA ^ 2 * qK ^ 3 := mul_le_mul_of_nonneg_left hK3 (sq_nonneg qA)
        _ = (Ideal.absNorm i.1.1 : ℝ) := by simpa [qA, qK] using hNprod.symm
        _ ≤ X := hNle
    have hNK2 : (Ideal.absNorm (decomp i).2 : ℝ) ^ 2 ≤ X := by
      let qA : ℝ := (Ideal.absNorm (decomp i).1 : ℝ)
      let qK : ℝ := (Ideal.absNorm (decomp i).2 : ℝ)
      have hNA1' : (1 : ℝ) ≤ qA := by simpa [qA] using hNA1
      have hNK1' : (1 : ℝ) ≤ qK := by simpa [qK] using hNK1
      have hA2 : (1 : ℝ) ≤ qA ^ 2 := by
        have hfac : qA ^ 2 - 1 = (qA - 1) * (qA + 1) := by ring
        have hnonneg : 0 ≤ (qA - 1) * (qA + 1) :=
          mul_nonneg (sub_nonneg.mpr hNA1') (by positivity)
        have hdiff : 0 ≤ qA ^ 2 - 1 := by rw [hfac]; exact hnonneg
        linarith
      have hK3 : qK ^ 2 ≤ qK ^ 3 := by
        calc
          qK ^ 2 = qK ^ 2 * 1 := by ring
          _ ≤ qK ^ 2 * qK := mul_le_mul_of_nonneg_left hNK1' (sq_nonneg qK)
          _ = qK ^ 3 := by ring
      change qK ^ 2 ≤ X
      calc
        _ ≤ qA ^ 2 * qK ^ 3 := by
          calc
            qK ^ 2 ≤ qK ^ 3 := hK3
            _ = 1 * qK ^ 3 := by ring
            _ ≤ qA ^ 2 * qK ^ 3 := mul_le_mul_of_nonneg_right hA2 (by positivity)
        _ = (Ideal.absNorm i.1.1 : ℝ) := by simpa [qA, qK] using hNprod.symm
        _ ≤ X := hNle
    have hAR : (Ideal.absNorm (decomp i).1 : ℝ) ≤ R :=
      by
        calc
          _ = Real.sqrt ((Ideal.absNorm (decomp i).1 : ℝ) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hNA2
    have hKR : (Ideal.absNorm (decomp i).2 : ℝ) ≤ R :=
      by
        calc
          _ = Real.sqrt ((Ideal.absNorm (decomp i).2 : ℝ) ^ 2) :=
            (Real.sqrt_sq (by positivity)).symm
          _ ≤ Real.sqrt X := Real.sqrt_le_sqrt hNK2
    have hAin : (decomp i).1 ∈ All := by
      apply E_R.mem_toFinset.mpr
      exact (Nat.le_floor_iff' hNA0).2 (by exact_mod_cast hAR)
    have hKin : (decomp i).2 ∈ All := by
      apply E_R.mem_toFinset.mpr
      exact (Nat.le_floor_iff' hNK0).2 (by exact_mod_cast hKR)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_product.mpr ⟨hAin, hKin⟩, ?_⟩
    rw [← hNprod]
    exact hNle
  let f : T.attach → {q : Ideal (𝓞 F) × Ideal (𝓞 F) // q ∈ Pairs} :=
    fun i => ⟨decomp i, hdecompInPairs i⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    apply hdecInj
    exact congrArg Subtype.val hij
  have hTcard : T.card ≤ Pairs.card := by
    calc
      T.card = Fintype.card T.attach := by simp
      _ ≤ Fintype.card {q : Ideal (𝓞 F) × Ideal (𝓞 F) // q ∈ Pairs} :=
        Fintype.card_le_of_injective f hfinj
      _ = Pairs.card := by simp
  have hsumPairs : (Pairs.card : ℝ) =
      ∑ K ∈ All, ((Pairs.filter fun q => q.2 = K).card : ℝ) := by
    have hmaps : Set.MapsTo Prod.snd (Pairs : Set (Ideal (𝓞 F) × Ideal (𝓞 F)))
        (All : Set (Ideal (𝓞 F))) := by
      intro q hq
      exact (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
    have hcard := Finset.card_eq_sum_card_fiberwise (f := Prod.snd) hmaps
    exact_mod_cast hcard
  have hfiber (K : Ideal (𝓞 F)) (hK : K ∈ All) :
      ((Pairs.filter fun q => q.2 = K).card : ℝ) ≤
        C₀ * (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) := by
    let radius : ℝ := if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K)
    let E_K := Ideal.finite_setOfPred_absNorm_le (S := 𝓞 F) ⌊radius⌋₊
    let A_K := E_K.toFinset
    have hRadius : 1 ≤ radius := by
      dsimp [radius]
      split_ifs
      · exact hR
      · have hRnonneg : 0 ≤ R := Real.sqrt_nonneg _
        have hweight := hweightNonneg K
        have hmul : 0 ≤ R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := mul_nonneg hRnonneg hweight
        linarith
    have hmap : Set.MapsTo Prod.fst
        ((Pairs.filter fun q => q.2 = K) : Set (Ideal (𝓞 F) × Ideal (𝓞 F)))
        (A_K : Set (Ideal (𝓞 F))) := by
      intro q hq
      have hq : q ∈ Pairs.filter (fun q => q.2 = K) := hq
      rcases Finset.mem_filter.mp hq with ⟨hqPairs, hqK⟩
      rcases Finset.mem_filter.mp hqPairs with ⟨hqProd, hqBound⟩
      rcases Finset.mem_product.mp hqProd with ⟨hqA, _⟩
      have hqAreal : (Ideal.absNorm q.1 : ℝ) ≤ radius := by
        by_cases hKbot : K = ⊥
        · have hnormNat := E_R.mem_toFinset.mp hqA
          have hRbound : (Ideal.absNorm q.1 : ℝ) ≤ R := by
            calc
              _ ≤ (⌊R⌋₊ : ℝ) := by exact_mod_cast hnormNat
              _ ≤ R := Nat.floor_le (Real.sqrt_nonneg X)
          simpa [radius, hKbot] using hRbound
        · have hK0 : Ideal.absNorm K ≠ 0 := by
            intro h0
            exact hKbot (Ideal.absNorm_eq_zero_iff.mp h0)
          have hqKpos : (0 : ℝ) < (Ideal.absNorm K : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hK0
          have hqK3pos : (0 : ℝ) < (Ideal.absNorm K : ℝ) ^ 3 := by positivity
          have hqcond : (Ideal.absNorm q.1 : ℝ) ^ 2 *
              (Ideal.absNorm K : ℝ) ^ 3 ≤ X := by simpa [hqK] using hqBound
          have hqA2 : (Ideal.absNorm q.1 : ℝ) ^ 2 ≤
              X / (Ideal.absNorm K : ℝ) ^ 3 :=
            (le_div_iff₀ hqK3pos).2 (by simpa [mul_comm] using hqcond)
          have hroot : (Ideal.absNorm q.1 : ℝ) ≤
              Real.sqrt (X / (Ideal.absNorm K : ℝ) ^ 3) := by
            calc
              _ = Real.sqrt ((Ideal.absNorm q.1 : ℝ) ^ 2) :=
                (Real.sqrt_sq (by positivity)).symm
              _ ≤ Real.sqrt (X / (Ideal.absNorm K : ℝ) ^ 3) :=
                Real.sqrt_le_sqrt hqA2
          have hrootDen : Real.sqrt ((Ideal.absNorm K : ℝ) ^ 3) =
              (Ideal.absNorm K : ℝ) ^ (3 / 2 : ℝ) := by
            have hpow : (Ideal.absNorm K : ℝ) ^ (3 / 2 : ℝ) =
                Real.sqrt (Ideal.absNorm K : ℝ) ^ 3 := by
              simpa [show (3 : ℝ) / 2 = (3 / 2 : ℝ) by norm_num] using
                (Real.rpow_div_two_eq_sqrt (x := (Ideal.absNorm K : ℝ)) 3
                  (le_of_lt hqKpos))
            have hden : Real.sqrt ((Ideal.absNorm K : ℝ) ^ 3) =
                (Ideal.absNorm K : ℝ) * Real.sqrt (Ideal.absNorm K : ℝ) := by
              rw [show (Ideal.absNorm K : ℝ) ^ 3 =
                (Ideal.absNorm K : ℝ) ^ 2 * (Ideal.absNorm K : ℝ) by ring,
                Real.sqrt_mul (sq_nonneg (Ideal.absNorm K : ℝ)),
                Real.sqrt_sq (le_of_lt hqKpos)]
            calc
              Real.sqrt ((Ideal.absNorm K : ℝ) ^ 3) =
                  (Ideal.absNorm K : ℝ) * Real.sqrt (Ideal.absNorm K : ℝ) := hden
              _ = Real.sqrt (Ideal.absNorm K : ℝ) ^ 3 := by
                rw [pow_succ, Real.sq_sqrt (le_of_lt hqKpos)]
              _ = (Ideal.absNorm K : ℝ) ^ (3 / 2 : ℝ) := hpow.symm
          have hrootEq : Real.sqrt (X / (Ideal.absNorm K : ℝ) ^ 3) =
              R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by
            have hneg : Real.rpow (Ideal.absNorm K : ℝ) (-(3 / 2 : ℝ)) =
                (Real.rpow (Ideal.absNorm K : ℝ) (3 / 2 : ℝ))⁻¹ :=
              Real.rpow_neg (le_of_lt hqKpos) (3 / 2)
            calc
              Real.sqrt (X / (Ideal.absNorm K : ℝ) ^ 3) =
                  Real.sqrt X / Real.sqrt ((Ideal.absNorm K : ℝ) ^ 3) := by
                    rw [Real.sqrt_div (by positivity)]
              _ = R * (Real.rpow (Ideal.absNorm K : ℝ) (3 / 2 : ℝ))⁻¹ := by
                    rw [hrootDen]
                    simp [R, div_eq_mul_inv]
              _ = R * Real.rpow (Ideal.absNorm K : ℝ) (-(3 / 2 : ℝ)) := by
                    rw [hneg]
              _ = R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by
                    simp [reflectionNodeAux_idealNormWeight, hK0]
          rw [hrootEq] at hroot
          have hweight : 0 ≤ reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := hweightNonneg K
          have hle : (Ideal.absNorm q.1 : ℝ) ≤
              1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K) := by linarith
          simpa [radius, hKbot] using hle
      have hqAnat : Ideal.absNorm q.1 ≤ ⌊radius⌋₊ := by
        by_cases hqA0 : Ideal.absNorm q.1 = 0
        · simp [hqA0]
        · exact (Nat.le_floor_iff' hqA0).2 (by exact_mod_cast hqAreal)
      exact E_K.mem_toFinset.mpr hqAnat
    let FK := Pairs.filter (fun q => q.2 = K)
    have hinj : Set.InjOn Prod.fst (FK : Set (Ideal (𝓞 F) × Ideal (𝓞 F))) := by
      intro q hq q' hq' hfirst
      have hqK := (Finset.mem_filter.mp (show q ∈ FK from hq)).2
      have hq'K := (Finset.mem_filter.mp (show q' ∈ FK from hq')).2
      exact Prod.ext hfirst (hqK.trans hq'K.symm)
    have hcardNat := Finset.card_le_card_of_injOn Prod.fst (by
      simpa [FK] using hmap) hinj
    have hcardReal :
        ((Pairs.filter fun q => q.2 = K).card : ℝ) ≤ (A_K.card : ℝ) := by exact_mod_cast hcardNat
    have hcardBound : (A_K.card : ℝ) ≤ C₀ * radius := by
      simpa [A_K, E_K] using hIdealCount radius hRadius
    simpa [radius] using hcardReal.trans hcardBound
  have hPairsBound : (Pairs.card : ℝ) ≤ C₀ * (R + (All.card : ℝ) + R * Z) := by
    rw [hsumPairs]
    calc
      (∑ K ∈ All, ((Pairs.filter fun q => q.2 = K).card : ℝ)) ≤
          ∑ K ∈ All, C₀ * (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) :=
        Finset.sum_le_sum fun K hK => hfiber K hK
      _ = C₀ * ∑ K ∈ All,
          (if K = ⊥ then R else 1 + R * reflectionNodeAux_idealNormWeight (Ideal.absNorm K)) := by
        rw [Finset.mul_sum]
      _ ≤ C₀ * (R + (All.card : ℝ) + R * Z) := by
        have h := hRadiusSum
        nlinarith [hC₀, hZ]
  have hrootBound : R ≤ 2 * Real.rpow P (1 / 2 : ℝ) := by
    have hroot2 : Real.sqrt 2 ≤ (2 : ℝ) := by
      rw [Real.sqrt_le_iff]
      norm_num
    have hRprod : R = Real.sqrt 2 * Real.sqrt P := by
      dsimp [R, X]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2) P]
    calc
      R = Real.sqrt 2 * Real.sqrt P := hRprod
      _ ≤ 2 * Real.sqrt P := mul_le_mul_of_nonneg_right hroot2 (Real.sqrt_nonneg P)
      _ = 2 * Real.rpow P (1 / 2 : ℝ) := by
        exact congrArg (fun x : ℝ => 2 * x) (Real.sqrt_eq_rpow P)
  calc
    (T.card : ℝ) ≤ (Pairs.card : ℝ) := by exact_mod_cast hTcard
    _ ≤ C₀ * (R + (All.card : ℝ) + R * Z) := hPairsBound
    _ ≤ C₀ * ((1 + C₀ + Z) * R) := by
      have h := hAllCard
      nlinarith [hC₀, hZ, hR]
    _ ≤ C₀ * (1 + C₀ + Z) * (2 * Real.rpow P (1 / 2 : ℝ)) := by
      have hcoef : 0 ≤ C₀ * (1 + C₀ + Z) := by positivity
      calc
        C₀ * ((1 + C₀ + Z) * R) = (C₀ * (1 + C₀ + Z)) * R := by ring
        _ ≤ (C₀ * (1 + C₀ + Z)) * (2 * Real.rpow P (1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left hrootBound hcoef
        _ = C₀ * (1 + C₀ + Z) * (2 * Real.rpow P (1 / 2 : ℝ)) := by ring
    _ = (2 * C₀ * (1 + C₀ + Z)) * Real.rpow P (1 / 2 : ℝ) := by ring



end ArtinPrimitiveRoots.A2
