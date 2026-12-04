import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart007

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
open NumberField IsDedekindDomain MeasureTheory ClassFieldTheory Filter Asymptotics
open scoped ComplexOrder Topology
open Set
open scoped Classical
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section ZeroFree
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)
  (W : PoissonWeights (S := S)) (η : HeckeChar F) (U : FrequencyData S D η)
  (HA : HeckeAnalysis F) (HC : EulerCorrection R η U)

def zeroFreeAux_rows_small_idealCount (n : ℕ) : ℕ :=
  Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I = n}

theorem zeroFreeAux_rows_small_idealCount_sum_eq (n : ℕ) :
    Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ n} =
      ∑ k ∈ Finset.Icc 0 n, zeroFreeAux_rows_small_idealCount (F := F) k := by
  classical
  unfold zeroFreeAux_rows_small_idealCount
  rw [← Finset.card_preimage_eq_sum_card_image_eq
    (fun k _ => Ideal.finite_setOfPred_absNorm_eq (S := 𝓞 F) k)]
  simp [Set.coe_eq_subtype]

theorem zeroFreeAux_rows_small_idealCount_summable {s : ℂ} (hs : 1 < s.re) :
    LSeriesSummable (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) s := by
  have hcountLim : Tendsto
      (fun n : ℕ => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ n} : ℝ) /
        (n : ℝ)) atTop (𝓝 (NumberField.dedekindZeta_residue F)) := by
    have h := (Ideal.tendsto_norm_le_div_atTop F).comp tendsto_natCast_atTop_atTop
    convert h using 1
    · funext n
      congr 1
      exact_mod_cast (Nat.card_congr
        (Equiv.subtypeEquivRight (fun _ => by norm_cast)))
    · simp [NumberField.dedekindZeta_residue]
  have hcountLim' : Tendsto
      (fun n : ℕ => (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ n} : ℝ) /
        (n : ℝ) ^ (1 : ℝ)) atTop (𝓝 (NumberField.dedekindZeta_residue F)) := by
    simpa only [Real.rpow_one] using hcountLim
  have hcount : (fun n : ℕ =>
      (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ n} : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) :=
    isBigO_atTop_natCast_rpow_of_tendsto_div_rpow (r := 1) hcountLim'
  have hpartial : (fun n : ℕ =>
      ∑ k ∈ Finset.Icc 1 n, (zeroFreeAux_rows_small_idealCount (F := F) k : ℝ)) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    apply (isBigO_of_le (l := atTop) ?_).trans hcount
    intro n
    rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k hk => Nat.cast_nonneg _),
      Real.norm_of_nonneg (Nat.cast_nonneg _)]
    calc
      ∑ k ∈ Finset.Icc 1 n, (zeroFreeAux_rows_small_idealCount (F := F) k : ℝ) ≤
          ∑ k ∈ Finset.Icc 0 n, (zeroFreeAux_rows_small_idealCount (F := F) k : ℝ) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.Icc_subset_Icc (by omega) le_rfl)
        intro k hk hk'
        exact Nat.cast_nonneg _
      _ = (Nat.card {I : Ideal (𝓞 F) // Ideal.absNorm I ≤ n} : ℝ) := by
        exact_mod_cast (zeroFreeAux_rows_small_idealCount_sum_eq (F := F) n).symm
  have hO : (fun n : ℕ =>
      ∑ k ∈ Finset.Icc 1 n,
        ‖(zeroFreeAux_rows_small_idealCount (F := F) k : ℂ)‖) =O[atTop]
        fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
    simpa only [Complex.norm_natCast] using hpartial
  exact LSeriesSummable_of_sum_norm_bigO hO zero_le_one (by simpa using hs)

theorem zeroFreeAux_rows_small_idealCount_abscissa_le_one :
    LSeries.abscissaOfAbsConv (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) ≤ 1 := by
  apply LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
  intro y hy
  exact zeroFreeAux_rows_small_idealCount_summable (F := F) (s := (y : ℂ)) (by simpa using hy)

theorem zeroFreeAux_rows_small_dedekindZeta_re_eq_tsum_norm {σ : ℝ} (hσ : 1 < σ) :
    (NumberField.dedekindZeta F (σ : ℂ)).re =
      ∑' n, ‖LSeries.term
        (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) (σ : ℂ) n‖ := by
  have hsum := zeroFreeAux_rows_small_idealCount_summable (F := F) (s := (σ : ℂ)) (by simpa using hσ)
  have hterm (n : ℕ) :
      0 ≤ LSeries.term (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ))
        (σ : ℂ) n := by
    exact LSeries.term_nonneg (by positivity) σ
  calc
    (NumberField.dedekindZeta F (σ : ℂ)).re =
        (∑' n, LSeries.term
          (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) (σ : ℂ) n).re := by
            rfl
    _ = ∑' n, (LSeries.term
        (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) (σ : ℂ) n).re :=
          Complex.re_tsum hsum
    _ = _ := by
      apply tsum_congr
      intro n
      exact congrArg Complex.re (Complex.eq_coe_norm_of_nonneg (hterm n))

theorem zeroFreeAux_rows_small_dedekindZeta_real_antitone {s t : ℝ}
    (hs : 1 < s) (hst : s ≤ t) :
    (NumberField.dedekindZeta F (t : ℂ)).re ≤
      (NumberField.dedekindZeta F (s : ℂ)).re := by
  have hsummableS := zeroFreeAux_rows_small_idealCount_summable (F := F) (s := (s : ℂ)) (by simpa using hs)
  have hsummableT := zeroFreeAux_rows_small_idealCount_summable (F := F) (s := (t : ℂ))
    (by have ht : 1 < t := lt_of_lt_of_le hs hst; simpa using ht)
  have hterm (n : ℕ) :
      ‖LSeries.term (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) (t : ℂ) n‖ ≤
        ‖LSeries.term (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) (s : ℂ) n‖ := by
    rw [LSeries.norm_term_eq, LSeries.norm_term_eq]
    split_ifs with hn
    · rfl
    · simp only [Complex.norm_natCast]
      have hn1 : 1 ≤ (n : ℝ) := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hn)
      have hden : (n : ℝ) ^ s ≤ (n : ℝ) ^ t :=
        Real.rpow_le_rpow_of_exponent_le hn1 hst
      exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Real.rpow_pos_of_pos
        (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)) s) hden
  calc
    _ = ∑' n, ‖LSeries.term
        (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) (t : ℂ) n‖ :=
          zeroFreeAux_rows_small_dedekindZeta_re_eq_tsum_norm (F := F) (show 1 < t by linarith)
    _ ≤ ∑' n, ‖LSeries.term
        (fun n => (zeroFreeAux_rows_small_idealCount (F := F) n : ℂ)) (s : ℂ) n‖ :=
          hsummableT.norm.tsum_le_tsum hterm hsummableS.norm
    _ = _ := (zeroFreeAux_rows_small_dedekindZeta_re_eq_tsum_norm (F := F) hs).symm

theorem zeroFreeAux_rows_small_dedekindZeta_real_nonneg (s : ℝ) (hs : 1 < s) :
    0 ≤ (NumberField.dedekindZeta F (s : ℂ)).re := by
  rw [zeroFreeAux_rows_small_dedekindZeta_re_eq_tsum_norm (F := F) hs]
  exact tsum_nonneg fun _ => norm_nonneg _

set_option maxHeartbeats 2000000 in
theorem zeroFreeAux_rows_small_kernel_control (hEuler : EulerHypotheses R η)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ AF Adec Aconv C0 Cconv : ℝ, 0 < AF ∧ 1 < Aconv ∧
      Adec = Aconv + AF + 2 ∧ 0 < Adec ∧ 0 < C0 ∧ 0 < Cconv ∧
      (∀ T : ℝ, ∫ v : ℝ, Real.exp (-((T + v) ^ 2)) *
        (1 + |v|) ^ (-Aconv) ≤ Cconv * (1 + |T|) ^ (-2 : ℝ)) ∧
      ∀ Z, 2 ≤ Z → ∀ u, u ≠ U.one → ∀ ξ w z,
        1 + δ1 ≤ ξ.re → ξ.re ≤ 4 →
        3 / 1000 ≤ w.re → w.re ≤ 4 →
        4 / 10 ≤ z.re → z.re ≤ 2 →
        ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
          C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
            Real.exp (-((ξ.im + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by
  obtain ⟨Aconv, Cconv, hAconv, hCconv, hconv⟩ :=
    zf_height_convolution (2 : ℝ) (by norm_num)
  obtain ⟨AF, Ck, hAF, hCk, hKbound⟩ :=
    zeroFreeAux_rows_small_kummer_LS_bound R η U HA hEuler (ε / 4) (by linarith)
  obtain ⟨CH, hCHpos, hHbound⟩ := (po_H_product R η U HC hEuler).2.2.2 (ε / 4) (by linarith)
  obtain ⟨Cht, hCht, hheight⟩ := zf_height_decay R sd W
    (1 + δ1) 4 (3 / 1000) 4 (4 / 10) 2 (Aconv + AF + 2)
    (by norm_num [δ1]) (by norm_num) (by norm_num) (by norm_num) (by positivity)
  let Adec : ℝ := Aconv + AF + 2
  let KLS : ℝ := zeroFreeAux_rows_absNorm_majorant (F := F) * 2 ^ S.Sf.card
  have hKLS : 0 ≤ KLS := by
    dsimp [KLS]
    exact mul_nonneg (zeroFreeAux_rows_absNorm_majorant_nonneg (F := F)) (by positivity)
  let Cinv : ℝ := (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re * 2 ^ S.Sf.card
  let Cbase : ℝ := Cht * KLS * Ck * CH * Cinv
  let C0 : ℝ := Cbase + 1
  have hAdec : 1 < Adec := by dsimp [Adec]; linarith
  have hCinv : 0 ≤ Cinv := by
    change 0 ≤ (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re * 2 ^ S.Sf.card
    obtain ⟨fη, hfη⟩ := zeroFreeAux_rows_eta_primitive_conductor R η U hEuler
    have hηinv := zeroFreeAux_rows_LS_inverse_bound HA S η hEuler.1 fη hfη
      (s := (1 + δ1 : ℂ)) (by norm_num [δ1])
    have hprod : 0 ≤ (NumberField.dedekindZeta F ((1 + δ1 : ℝ) : ℂ)).re * 2 ^ S.Sf.card :=
      le_trans (norm_nonneg _) hηinv.2
    simpa only [Complex.ofReal_add, Complex.ofReal_one] using hprod
  have hCbase : 0 ≤ Cbase := by dsimp [Cbase]; positivity
  have hC0 : 0 < C0 := by dsimp [C0]; linarith
  have hCconv' : 0 < Cconv := hCconv
  have hconv' : ∀ T : ℝ, ∫ v : ℝ, Real.exp (-((T + v) ^ 2)) *
      (1 + |v|) ^ (-Aconv) ≤ Cconv * (1 + |T|) ^ (-2 : ℝ) := hconv
  have hbound : ∀ Z, 2 ≤ Z → ∀ u, u ≠ U.one → ∀ ξ w z,
      1 + δ1 ≤ ξ.re → ξ.re ≤ 4 →
      3 / 1000 ≤ w.re → w.re ≤ 4 →
      4 / 10 ≤ z.re → z.re ≤ 2 →
      ‖rowKernel R sd W η U HA HC u Z ξ w z‖ ≤
        C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) *
            (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by
    intro Z hZ u hu ξ w z hξlo hξhi hwlo hwhi hzlo hzhi
    have hZpos : 0 < Z := by linarith
    have hHP : HasPoHProduct R η U HC := po_H_product R η U HC hEuler
    have hHCbound := hHbound u ![ξ, w, z] (by
      left
      change (998 / 1000 - 1 / 100000 < ξ.re ∧
        3 / 1000 - 1 / 100000 < w.re ∧ 4 / 10 - 1 / 100000 < z.re)
      refine ⟨?_, ?_, ?_⟩
      · have hδ : 0 < δ1 := by norm_num [δ1]
        linarith
      · linarith
      · linarith)
    have hheight := hheight ξ w z hξlo hξhi hwlo hwhi hzlo hzhi
    have hK := hKbound u hu w hwlo hwhi
    have hOne : IsOfFinOrder (1 : HeckeChar F) := by simp
    have hZeta : ‖HA.LS S 1 (6 * z)‖ ≤ KLS := by
      have hreal : (6 * z).re = 6 * z.re := by simp
      have h := zeroFreeAux_rows_LS_norm_bound HA S 1 hOne (s := 6 * z) (by
        rw [hreal]
        nlinarith [hzlo])
      simpa [KLS] using h
    have htw : rowTwist η U u = U.omega u := by
      simpa [rowTwist] using (U.omega_induces_twist u).symm
    have htwfin : IsOfFinOrder (rowTwist η U u) := by
      rw [htw]
      exact U.omega_finiteOrder u
    obtain ⟨fω, hfω⟩ := U.omega_primitive u
    have htwprim : IsPrimitiveConductor (rowTwist η U u) fω := by
      rw [htw]
      exact hfω
    have hξone : 1 < ξ.re := by
      have hδ : 0 < δ1 := by norm_num [δ1]
      linarith
    obtain ⟨_, hrecip⟩ := zeroFreeAux_rows_LS_inverse_bound HA S
      (rowTwist η U u) htwfin fω htwprim hξone
    have hζmono : (NumberField.dedekindZeta F (ξ.re : ℂ)).re ≤
        (NumberField.dedekindZeta F ((1 + δ1 : ℝ) : ℂ)).re :=
      zeroFreeAux_rows_small_dedekindZeta_real_antitone (F := F) (by norm_num [δ1]) hξlo
    have hζmono' : (NumberField.dedekindZeta F (ξ.re : ℂ)).re ≤
        (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re := by
      simpa only [Complex.ofReal_add, Complex.ofReal_one] using hζmono
    have hCinvbound : ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤ Cinv := by
      calc
        _ ≤ (NumberField.dedekindZeta F ξ.re).re * 2 ^ S.Sf.card := hrecip
        _ ≤ (NumberField.dedekindZeta F (1 + (δ1 : ℂ))).re * 2 ^ S.Sf.card :=
          mul_le_mul_of_nonneg_right hζmono' (by positivity)
        _ = Cinv := by rfl
    have hqneg : (U.q u) ^ (-z.re) ≤ (U.q u) ^ (-(4 / 10 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le (U.q_ge_one u) (by linarith)
    have hqpos := U.q_pos u
    have hqprod : (U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + ε / 4) *
        (U.q u) ^ (ε / 4) ≤ (U.q u) ^ (1 / 10 + ε) := by
      have h₁ : (U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + ε / 4) ≤
          (U.q u) ^ (-(4 / 10 : ℝ)) * (U.q u) ^ (1 / 2 + ε / 4) :=
        mul_le_mul_of_nonneg_right hqneg (Real.rpow_nonneg hqpos.le _)
      calc
        _ ≤ (U.q u) ^ (-(4 / 10 : ℝ)) * (U.q u) ^ (1 / 2 + ε / 4) *
            (U.q u) ^ (ε / 4) :=
              mul_le_mul_of_nonneg_right h₁ (Real.rpow_nonneg hqpos.le _)
        _ = (U.q u) ^ (-(4 / 10 : ℝ) + (1 / 2 + ε / 4) + ε / 4) := by
              rw [← Real.rpow_add hqpos, ← Real.rpow_add hqpos]
        _ ≤ (U.q u) ^ (1 / 10 + ε) := by
              apply Real.rpow_le_rpow_of_exponent_le (U.q_ge_one u)
              ring_nf
              linarith
    have hpolyZ : (1 + |z.im|) ^ (-Adec) ≤
        (1 + |z.im|) ^ (-Aconv) := by
      apply Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg z.im])
      dsimp [Adec]
      linarith
    have hpolyW : (1 + |w.im|) ^ (-Adec) *
        (1 + |w.im|) ^ AF ≤ (1 + |w.im|) ^ (-2 : ℝ) := by
      rw [← Real.rpow_add (by positivity : 0 < 1 + |w.im|)]
      apply Real.rpow_le_rpow_of_exponent_le (by nlinarith [abs_nonneg w.im])
      dsimp [Adec]
      linarith [hAconv]
    have hkernel := zeroFreeAux_rows_rowKernel_norm_eq R sd W η U HA HC Z hZpos u ξ w z
    rw [hkernel]
    have hnormBound :
        Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
          ‖Complex.exp ((ξ + z - 1) ^ 2) * weightM R sd W z * weightW1hat W w‖ *
          ‖HA.LS S 1 (6 * z)‖ * ‖HA.LS S (U.kummer u) w‖ *
          ‖HC.H u ![ξ, w, z]‖ * ‖(HA.LS S (rowTwist η U u) ξ)⁻¹‖ ≤
        Cbase * Z ^ Estar ξ.re w.re z.re *
          ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + ε / 4) * (U.q u) ^ (ε / 4)) *
            Real.exp (-((ξ.im + z.im) ^ 2)) *
            (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF := by
      have hZpow : 0 ≤ Z ^ Estar ξ.re w.re z.re := Real.rpow_nonneg hZpos.le _
      have hqpow : 0 ≤ (U.q u) ^ (-z.re) := Real.rpow_nonneg hqpos.le _
      have hKP : 0 ≤ KLS := hKLS
      have hCP : 0 ≤ Ck := le_of_lt hCk
      have hHT : 0 ≤ CH := hCHpos.le
      have hIP : 0 ≤ Cinv := hCinv
      calc
        _ ≤ Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (-z.re) *
            (Cht * Real.exp (-((ξ.im + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-Adec)) *
            KLS * (Ck * (U.q u) ^ (1 / 2 + ε / 4) * (1 + |w.im|) ^ AF) *
            (CH * (U.q u) ^ (ε / 4)) * Cinv := by
              gcongr
        _ = Cbase * Z ^ Estar ξ.re w.re z.re *
            ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + ε / 4) * (U.q u) ^ (ε / 4)) *
              Real.exp (-((ξ.im + z.im) ^ 2)) *
              (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF := by
                dsimp [Cbase]
                ring
    have hrest : 0 ≤ Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv) *
          (1 + |w.im|) ^ (-2 : ℝ) := by positivity
    have hCbasele : Cbase ≤ C0 := by dsimp [C0]; linarith
    calc
      _ ≤ Cbase * Z ^ Estar ξ.re w.re z.re *
          ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + ε / 4) * (U.q u) ^ (ε / 4)) *
            Real.exp (-((ξ.im + z.im) ^ 2)) *
            (1 + |z.im|) ^ (-Adec) * (1 + |w.im|) ^ (-Adec) *
              (1 + |w.im|) ^ AF := hnormBound
      _ ≤ Cbase * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) *
            (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by
        calc
          _ ≤ Cbase * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
              Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
                (1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF := by
                  have hrestQ : 0 ≤ Cbase * Z ^ Estar ξ.re w.re z.re *
                      Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
                        (1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF := by positivity
                  calc
                    _ = (Cbase * Z ^ Estar ξ.re w.re z.re *
                        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Adec) *
                          (1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF) *
                          ((U.q u) ^ (-z.re) * (U.q u) ^ (1 / 2 + ε / 4) * (U.q u) ^ (ε / 4)) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left hqprod hrestQ
                    _ = _ := by ring
          _ ≤ Cbase * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
              Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv) *
                (1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF := by
                  have hrestZ : 0 ≤ Cbase * Z ^ Estar ξ.re w.re z.re *
                      (U.q u) ^ (1 / 10 + ε) * Real.exp (-((ξ.im + z.im) ^ 2)) *
                        (1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF := by positivity
                  calc
                    _ = (Cbase * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
                        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |w.im|) ^ (-Adec) *
                          (1 + |w.im|) ^ AF) * (1 + |z.im|) ^ (-Adec) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left hpolyZ hrestZ
                    _ = _ := by ring
          _ ≤ Cbase * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
              Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv) *
                (1 + |w.im|) ^ (-2 : ℝ) := by
                  have hrestW : 0 ≤ Cbase * Z ^ Estar ξ.re w.re z.re *
                      (U.q u) ^ (1 / 10 + ε) * Real.exp (-((ξ.im + z.im) ^ 2)) *
                        (1 + |z.im|) ^ (-Aconv) := by positivity
                  calc
                    _ = (Cbase * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
                        Real.exp (-((ξ.im + z.im) ^ 2)) * (1 + |z.im|) ^ (-Aconv)) *
                          ((1 + |w.im|) ^ (-Adec) * (1 + |w.im|) ^ AF) := by ring
                    _ ≤ _ := mul_le_mul_of_nonneg_left hpolyW hrestW
                    _ = _ := by ring
      _ ≤ C0 * Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
          Real.exp (-((ξ.im + z.im) ^ 2)) *
            (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ) := by
        calc
          _ = Cbase * (Z ^ Estar ξ.re w.re z.re * (U.q u) ^ (1 / 10 + ε) *
              Real.exp (-((ξ.im + z.im) ^ 2)) *
                (1 + |z.im|) ^ (-Aconv) * (1 + |w.im|) ^ (-2 : ℝ)) := by ring
          _ ≤ C0 * _ := mul_le_mul_of_nonneg_right hCbasele hrest
          _ = _ := by ring
  refine ⟨AF, Adec, Aconv, C0, Cconv, hAF, hAconv, rfl, by linarith, hC0,
    hCconv', hconv', hbound⟩


end ZeroFree

end ArtinPrimitiveRoots.A2
