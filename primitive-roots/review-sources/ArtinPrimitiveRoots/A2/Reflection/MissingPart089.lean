import ArtinPrimitiveRoots.A2.Reflection.MissingPart087
import ArtinPrimitiveRoots.A2.Reflection.MissingPart088

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section FinalSourceClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

set_option maxHeartbeats 8000000 in
theorem reflectionAux_rf_retained_fixed_h_bound (δ₁ δ₂ : ℝ)
    (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ∃ C : ℝ, 0 < C ∧ ∀ υ (D0 Z : ℝ) (h : S.ExtIdeal) (R0 : ℝ),
      1 ≤ D0 → 2 ≤ Z → IsPowerful h.1 → 1 ≤ R0 →
      Real.sqrt (∑' d : S.ExtIdeal,
        if D0 ≤ qI d.1 ∧ qI d.1 < 2 * D0 then
          ‖splitReflection R true υ h d Z R0‖ ^ 2 else 0) ≤
        C * qI h.1 ^ δ₁ * Real.log (2 * R0) ^ 2 *
          (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2) := by
  obtain ⟨α, hα, hcol⟩ := rf_retained_column_dyad R
  obtain ⟨Kcol, hKcol, hColumn⟩ := hcol 1 δ₂ (by norm_num) hδ₂
  obtain ⟨Ctw, hCtw, hTweight⟩ := reflectionAux_rf_retained_t_weight_bound R δ₁ hδ₁
  letI : Fintype S.V := R.sheets.classFinite
  letI : Fintype Bd.B := inferInstance
  let Cdyad : ℝ := (Real.log 2)⁻¹
  let C : ℝ := Kcol * (Fintype.card Bd.B : ℝ) ^ 2 * Cdyad * Ctw
  refine ⟨C, ?_, ?_⟩
  · dsimp [C, Cdyad]
    positivity
  · intro υ D0 Z h R0 hD0 hZ hPower hR0
    classical
    let Tfin := reflectionAux_rf_retained_frozen_cut_finite R h hPower R0 (by linarith : 0 ≤ R0)
    let Tset : Finset (FrozenIndex R h) := Tfin.toFinset
    have hTmem (t : FrozenIndex R h) :
        t ∈ Tset ↔ qI t.a.1 ≤ R0 ∧ qI t.n.1 ≤ R0 := by
      exact Set.Finite.mem_toFinset Tfin
    let Cfin := reflectionAux_rf_retained_sqf_norm_cut_finite (S := S) R0 (by linarith)
    let Cset : Finset S.SqfExtIdeal := Cfin.toFinset
    have hCmem (c : S.SqfExtIdeal) : c ∈ Cset ↔ qI c.1 ≤ R0 :=
      Set.Finite.mem_toFinset Cfin
    let Kset : Finset ℕ := Finset.range (Nat.log 2 ⌊R0⌋₊ + 1)
    let Bset : Finset Bd.B := Finset.univ
    let Wset : Finset (FrozenIndex R h × Bd.B × Bd.B × ℕ) :=
      Tset.product (Bset.product (Bset.product Kset))
    let block (w : FrozenIndex R h × Bd.B × Bd.B × ℕ) (d : S.ExtIdeal) : ℂ :=
      if Squarefree d.1 ∧ IsCoprime d.1 h.1 then
        frozenOmega R υ w.1 * ((qI w.1.n.1)⁻¹ : ℝ) *
          retainedColumn R υ w.1 w.2.1 w.2.2.1 d
            ((2 ^ w.2.2.2 : ℕ) : ℝ) Z R0
      else 0
    have hsplit (d : S.ExtIdeal) :
        splitReflection R true υ h d Z R0 = ∑ w ∈ Wset, block w d := by
      have hd := reflectionAux_rf_retained_split_finite_decomp R υ h d Z R0 hR0
        Tset Cset Kset hTmem hCmem rfl
      simpa [Wset, Bset, block, Finset.sum_product] using hd
    let rowDyad (d : S.ExtIdeal) : Prop :=
      D0 ≤ qI d.1 ∧ qI d.1 < 2 * D0
    let rowSet : Set S.ExtIdeal := {d | rowDyad d}
    have hrowFinite : rowSet.Finite := by
      have hcut := a2_bridge_COUNT_finite S (2 * D0) (by positivity)
      apply hcut.1.subset
      intro d hd
      change idealNorm d.1 ≤ 2 * D0
      simpa [rowDyad, qI, idealNorm] using hd.2.le
    let Rows : Finset S.ExtIdeal := hrowFinite.toFinset
    have hRows (d : S.ExtIdeal) : d ∈ Rows ↔ rowDyad d :=
      Set.Finite.mem_toFinset hrowFinite
    let massTerm (d : S.ExtIdeal) : ℝ :=
      if rowDyad d then ‖splitReflection R true υ h d Z R0‖ ^ 2 else 0
    have hzeroRow (d : S.ExtIdeal) (hd : d ∉ Rows) : massTerm d = 0 := by
      by_cases hrow : rowDyad d
      · exact (hd ((hRows d).2 hrow)).elim
      · simp [massTerm, hrow]
    have hrootEq :
        Real.sqrt (∑' d : S.ExtIdeal, massTerm d) =
          bridgeL2 Rows (fun d => splitReflection R true υ h d Z R0) := by
      rw [bridgeL2]
      congr 1
      calc
        (∑' d : S.ExtIdeal, massTerm d) = ∑ d ∈ Rows, massTerm d :=
          tsum_eq_sum hzeroRow
        _ = ∑ d ∈ Rows, ‖splitReflection R true υ h d Z R0‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro d hd
          simp [massTerm, (hRows d).mp hd]
    have hsplitFun :
        (fun d => splitReflection R true υ h d Z R0) =
          fun d => ∑ w ∈ Wset, block w d := by
      funext d
      exact hsplit d
    have hMink :
        bridgeL2 Rows (fun d => splitReflection R true υ h d Z R0) ≤
          ∑ w ∈ Wset, bridgeL2 Rows (block w) := by
      rw [hsplitFun]
      exact a2_bridge_FINITE_L2 Rows Wset block
    let Kscale : ℝ := Kcol * (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2)
    have hKscaleNonneg : 0 ≤ Kscale := by dsimp [Kscale]; positivity
    have hblockBound (w : FrozenIndex R h × Bd.B × Bd.B × ℕ) (hw : w ∈ Wset) :
        bridgeL2 Rows (block w) ≤
          (betaIdeal R w.1.f w.1.a / qI w.1.n.1) * Kscale := by
      rcases w with ⟨t, sd, sc, k⟩
      have hk : k ∈ Kset := by
        have hp := Finset.mem_product.mp hw
        exact (Finset.mem_product.mp (Finset.mem_product.mp hp.2).2).2
      have hfloorOne : 1 ≤ ⌊R0⌋₊ := by
        apply (Nat.le_floor_iff (by linarith : 0 ≤ R0)).2
        exact_mod_cast hR0
      have hkLe : k ≤ Nat.log 2 ⌊R0⌋₊ :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hpowLog : 2 ^ Nat.log 2 ⌊R0⌋₊ ≤ ⌊R0⌋₊ :=
        Nat.pow_log_le_self 2 (by omega)
      have hkPow : 2 ^ k ≤ ⌊R0⌋₊ :=
        (Nat.pow_le_pow_right (by norm_num : 0 < 2) hkLe).trans hpowLog
      let Cdyad : ℝ := ((2 ^ k : ℕ) : ℝ)
      have hCdyadOne : 1 ≤ Cdyad := by
        dsimp [Cdyad]
        exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
          (pow_ne_zero _ (by norm_num : (2 : ℕ) ≠ 0)))
      have hCdyadR : Cdyad ≤ R0 := by
        dsimp [Cdyad]
        calc
          ((2 ^ k : ℕ) : ℝ) ≤ (⌊R0⌋₊ : ℝ) := by exact_mod_cast hkPow
          _ ≤ R0 := Nat.floor_le (by linarith)
      have hqA := reflectionAux_rf_qI_pos_ge_one t.a.1 t.a.2.1
      have hqN := reflectionAux_rf_qI_pos_ge_one t.n.1 t.n.2.1
      have hqF := reflectionAux_rf_qI_pos_ge_one t.f.1 t.f.2.1
      have hDpos : 0 < D0 := lt_of_lt_of_le (by norm_num) hD0
      have hCpos : 0 < Cdyad := by
        dsimp [Cdyad]
        have hp : 0 < 2 ^ k := Nat.pow_pos (by norm_num : 0 < (2 : ℕ))
        exact_mod_cast hp
      let v : ℝ := Z * qI t.a.1 * qI t.n.1 ^ 3 * Cdyad /
        (D0 ^ 2 * qI t.f.1 ^ 2)
      have hZpos : 0 < Z := lt_of_lt_of_le (by norm_num) hZ
      have hv : 0 < v := by
        dsimp [v]
        apply div_pos
        · exact mul_pos
            (mul_pos (mul_pos hZpos hqA.1) (pow_pos hqN.1 3)) hCpos
        · exact mul_pos (pow_pos hDpos 2) (pow_pos hqF.1 2)
      have hmin : min (v ^ α) (v ^ (-1 : ℝ)) ≤ 1 := by
        rcases le_total v 1 with hvle | h1v
        · exact (min_le_left _ _).trans
            (Real.rpow_le_one hv.le hvle hα.le)
        · exact (min_le_right _ _).trans
            (Real.rpow_le_one_of_one_le_of_nonpos h1v (by norm_num))
      have hcol := hColumn υ h t sd sc Cdyad D0 Z R0 hCdyadOne hD0 hZ hR0
      have hcolScale :
          Real.sqrt (∑' d : S.ExtIdeal,
            if rowDyad d then ‖retainedColumn R υ t sd sc d Cdyad Z R0‖ ^ 2 else 0) ≤
          Kscale := by
        have hsumScale :
            (D0 + Cdyad) ^ (1 / 2 : ℝ) * (D0 * Cdyad) ^ (δ₂ / 2) ≤
              (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2) := by
          have hplus : D0 + Cdyad ≤ D0 + R0 := by linarith
          have hmult : D0 * Cdyad ≤ D0 * R0 :=
            mul_le_mul_of_nonneg_left hCdyadR (by positivity)
          exact mul_le_mul
            (Real.rpow_le_rpow (by positivity) hplus (by norm_num))
            (Real.rpow_le_rpow (by positivity) hmult (by positivity))
            (by positivity) (by positivity)
        have hcol' :
            Real.sqrt (∑' d : S.ExtIdeal,
              if rowDyad d then ‖retainedColumn R υ t sd sc d Cdyad Z R0‖ ^ 2 else 0) ≤
              Kcol * (D0 + Cdyad) ^ (1 / 2 : ℝ) * (D0 * Cdyad) ^ (δ₂ / 2) *
                min (v ^ α) (v ^ (-1 : ℝ)) := by
          simpa [v] using hcol
        calc
          _ ≤ Kcol * (D0 + Cdyad) ^ (1 / 2 : ℝ) *
                (D0 * Cdyad) ^ (δ₂ / 2) * min (v ^ α) (v ^ (-1 : ℝ)) := hcol'
          _ ≤ Kcol * (D0 + Cdyad) ^ (1 / 2 : ℝ) * (D0 * Cdyad) ^ (δ₂ / 2) := by
            have hfac : 0 ≤ Kcol * (D0 + Cdyad) ^ (1 / 2 : ℝ) *
                (D0 * Cdyad) ^ (δ₂ / 2) := by positivity
            calc
              _ ≤ Kcol * (D0 + Cdyad) ^ (1 / 2 : ℝ) *
                    (D0 * Cdyad) ^ (δ₂ / 2) * 1 :=
                mul_le_mul_of_nonneg_left hmin hfac
              _ = _ := by ring
          _ ≤ Kscale := by
            dsimp [Kscale]
            calc
              _ = Kcol * ((D0 + Cdyad) ^ (1 / 2 : ℝ) *
                    (D0 * Cdyad) ^ (δ₂ / 2)) := by ring
              _ ≤ Kcol * ((D0 + R0) ^ (1 / 2 : ℝ) *
                    (D0 * R0) ^ (δ₂ / 2)) :=
                mul_le_mul_of_nonneg_left hsumScale hKcol.le
              _ = Kcol * (D0 + R0) ^ (1 / 2 : ℝ) *
                    (D0 * R0) ^ (δ₂ / 2) := by ring
      let column (d : S.ExtIdeal) := retainedColumn R υ t sd sc d Cdyad Z R0
      let rowTerm (d : S.ExtIdeal) := if rowDyad d then ‖column d‖ ^ 2 else 0
      have hzeroCol (d : S.ExtIdeal) (hd : d ∉ Rows) : rowTerm d = 0 := by
        by_cases hrow : rowDyad d
        · exact (hd ((hRows d).2 hrow)).elim
        · simp [rowTerm, hrow]
      have hcolTsum : (∑' d : S.ExtIdeal, rowTerm d) =
          ∑ d ∈ Rows, ‖column d‖ ^ 2 := by
        calc
          _ = ∑ d ∈ Rows, rowTerm d := tsum_eq_sum hzeroCol
          _ = _ := by
            apply Finset.sum_congr rfl
            intro d hd
            simp [rowTerm, (hRows d).mp hd]
      have hcolBridge :
          bridgeL2 Rows column = Real.sqrt (∑' d : S.ExtIdeal, rowTerm d) := by
        unfold bridgeL2
        rw [← hcolTsum]
      have hOmega : ‖frozenOmega R υ t‖ ≤ betaIdeal R t.f t.a :=
        (rf_exterior_factorization R).1 υ h t |>.1
      have hqNpos : 0 < qI t.n.1 := hqN.1
      have hbeta : 0 ≤ betaIdeal R t.f t.a := reflectionAux_rf_betaIdeal_nonneg R t.f t.a
      have homega :
          ‖frozenOmega R υ t * ((qI t.n.1)⁻¹ : ℝ)‖ ≤
            betaIdeal R t.f t.a / qI t.n.1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (inv_nonneg.mpr hqNpos.le)]
        calc
          ‖frozenOmega R υ t‖ * (qI t.n.1)⁻¹ ≤
              betaIdeal R t.f t.a * (qI t.n.1)⁻¹ :=
            mul_le_mul_of_nonneg_right hOmega (inv_nonneg.mpr hqNpos.le)
          _ = betaIdeal R t.f t.a / qI t.n.1 := by rw [div_eq_mul_inv]
      have hblockL2 : bridgeL2 Rows (block (t, sd, sc, k)) ≤
          (betaIdeal R t.f t.a / qI t.n.1) * Kscale := by
        let omega : ℂ := frozenOmega R υ t * ((qI t.n.1)⁻¹ : ℝ)
        have hpoint (d : S.ExtIdeal) :
            ‖block (t, sd, sc, k) d‖ ≤
              (betaIdeal R t.f t.a / qI t.n.1) * ‖column d‖ := by
          by_cases hdc : Squarefree d.1 ∧ IsCoprime d.1 h.1
          · simp only [block, if_pos hdc]
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_right homega (norm_nonneg _)
          · simp [block, hdc]
            positivity
        have hsumSq :
            (∑ d ∈ Rows, ‖block (t, sd, sc, k) d‖ ^ 2) ≤
              (betaIdeal R t.f t.a / qI t.n.1) ^ 2 *
                ∑ d ∈ Rows, ‖column d‖ ^ 2 := by
          calc
            _ ≤ ∑ d ∈ Rows,
                (betaIdeal R t.f t.a / qI t.n.1) ^ 2 * ‖column d‖ ^ 2 := by
                  apply Finset.sum_le_sum
                  intro d hd
                  have hupper : 0 ≤ betaIdeal R t.f t.a / qI t.n.1 := by positivity
                  calc
                    _ ≤ ((betaIdeal R t.f t.a / qI t.n.1) * ‖column d‖) ^ 2 :=
                      (sq_le_sq₀ (norm_nonneg _)
                        (mul_nonneg hupper (norm_nonneg _))).2 (hpoint d)
                    _ = (betaIdeal R t.f t.a / qI t.n.1) ^ 2 *
                          ‖column d‖ ^ 2 := by ring
            _ = (betaIdeal R t.f t.a / qI t.n.1) ^ 2 *
                  ∑ d ∈ Rows, ‖column d‖ ^ 2 := by rw [Finset.mul_sum]
        unfold bridgeL2
        calc
          Real.sqrt (∑ d ∈ Rows, ‖block (t, sd, sc, k) d‖ ^ 2) ≤
              Real.sqrt ((betaIdeal R t.f t.a / qI t.n.1) ^ 2 *
                ∑ d ∈ Rows, ‖column d‖ ^ 2) := Real.sqrt_le_sqrt hsumSq
          _ = (betaIdeal R t.f t.a / qI t.n.1) *
                Real.sqrt (∑ d ∈ Rows, ‖column d‖ ^ 2) := by
              rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
                abs_of_nonneg (by positivity)]
          _ = (betaIdeal R t.f t.a / qI t.n.1) *
                Real.sqrt (∑' d : S.ExtIdeal, rowTerm d) := by rw [hcolTsum]
          _ ≤ (betaIdeal R t.f t.a / qI t.n.1) * Kscale :=
            mul_le_mul_of_nonneg_left hcolScale (by positivity)
      exact hblockL2
    have hblockSum :
        (∑ w ∈ Wset, bridgeL2 Rows (block w)) ≤
          Kscale * (∑ w ∈ Wset, betaIdeal R w.1.f w.1.a / qI w.1.n.1) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro w hw
      simpa [mul_comm] using hblockBound w hw
    have hTwt := hTweight h hPower R0 hR0
    let blockWeight (t : FrozenIndex R h) : ℝ :=
      betaIdeal R t.f t.a / qI t.n.1
    have hWweight :
        (∑ w ∈ Wset, blockWeight w.1) =
          (Fintype.card Bd.B : ℝ) ^ 2 * Kset.card *
            (∑ t ∈ Tset, blockWeight t) := by
      calc
        _ = ∑ t ∈ Tset, ∑ u ∈ Bset.product (Bset.product Kset),
              blockWeight t := by
                simpa [Wset] using
                  (Finset.sum_product Tset (Bset.product (Bset.product Kset))
                    (fun p => blockWeight p.1))
        _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ u ∈ Bset.product Kset,
              blockWeight t := by
                apply Finset.sum_congr rfl
                intro t ht
                simpa using
                  (Finset.sum_product Bset (Bset.product Kset) (fun p => blockWeight t))
        _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ sc ∈ Bset, ∑ k ∈ Kset,
              blockWeight t := by
                apply Finset.sum_congr rfl
                intro t ht
                apply Finset.sum_congr rfl
                intro sd hsd
                simpa using (Finset.sum_product Bset Kset (fun p => blockWeight t))
        _ = ∑ t ∈ Tset, ∑ sd ∈ Bset, ∑ sc ∈ Bset,
              (Kset.card : ℝ) * blockWeight t := by
                apply Finset.sum_congr rfl
                intro t ht
                apply Finset.sum_congr rfl
                intro sd hsd
                apply Finset.sum_congr rfl
                intro sc hsc
                simp [Finset.sum_const, nsmul_eq_mul]
        _ = ∑ t ∈ Tset,
              (Bset.card : ℝ) ^ 2 * Kset.card * blockWeight t := by
                apply Finset.sum_congr rfl
                intro t ht
                simp [Finset.sum_const, nsmul_eq_mul]
                ring
        _ = (Bset.card : ℝ) ^ 2 * Kset.card *
              (∑ t ∈ Tset, blockWeight t) := by rw [Finset.mul_sum]
        _ = (Fintype.card Bd.B : ℝ) ^ 2 * Kset.card *
              (∑ t ∈ Tset, blockWeight t) := by simp [Bset]
    have hWsum :
        (∑ w ∈ Wset, betaIdeal R w.1.f w.1.a / qI w.1.n.1) ≤
          (Fintype.card Bd.B : ℝ) ^ 2 * Kset.card *
            (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0)) := by
      calc
        _ = (Fintype.card Bd.B : ℝ) ^ 2 * Kset.card *
              (∑ t ∈ Tset, blockWeight t) := by
                simpa [blockWeight] using hWweight
        _ ≤ (Fintype.card Bd.B : ℝ) ^ 2 * Kset.card *
              (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0)) := by
                have hfac : 0 ≤ (Fintype.card Bd.B : ℝ) ^ 2 * (Kset.card : ℝ) :=
                  mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
                exact mul_le_mul_of_nonneg_left hTwt hfac
    have hKcard : (Kset.card : ℝ) ≤ Cdyad * Real.log (2 * R0) := by
      dsimp [Kset]
      have hcard : (Finset.range (Nat.log 2 ⌊R0⌋₊ + 1)).card =
          Nat.log 2 ⌊R0⌋₊ + 1 := Finset.card_range _
      rw [hcard]
      simpa [Cdyad] using reflectionAux_rf_retained_natlog_count R0 hR0
    have hscaleBound :
        Kscale * ((Fintype.card Bd.B : ℝ) ^ 2 * Kset.card *
          (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0))) ≤
          C * qI h.1 ^ δ₁ * Real.log (2 * R0) ^ 2 *
            (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2) := by
      calc
        _ ≤ Kscale * ((Fintype.card Bd.B : ℝ) ^ 2 *
              (Cdyad * Real.log (2 * R0)) *
              (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0))) := by
                apply mul_le_mul_of_nonneg_left _ hKscaleNonneg
                have hfac : 0 ≤ (Fintype.card Bd.B : ℝ) ^ 2 *
                    (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0)) := by
                  have hqh : 0 ≤ qI h.1 ^ δ₁ :=
                    Real.rpow_nonneg (le_of_lt (reflectionAux_rf_qI_pos_ge_one h.1 h.2.1).1) _
                  have hlog : 0 ≤ Real.log (2 * R0) :=
                    Real.log_nonneg (by nlinarith [hR0])
                  exact mul_nonneg (sq_nonneg _) <|
                    mul_nonneg (mul_nonneg hCtw.le hqh) hlog
                calc
                  _ = ((Fintype.card Bd.B : ℝ) ^ 2 *
                        (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0))) * Kset.card := by ring
                  _ ≤ ((Fintype.card Bd.B : ℝ) ^ 2 *
                        (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0))) *
                        (Cdyad * Real.log (2 * R0)) :=
                    mul_le_mul_of_nonneg_left hKcard hfac
                  _ = _ := by ring
      _ = C * qI h.1 ^ δ₁ * Real.log (2 * R0) ^ 2 *
              (D0 + R0) ^ (1 / 2 : ℝ) * (D0 * R0) ^ (δ₂ / 2) := by
                dsimp [C, Kscale]
                ring
    calc
      _ = bridgeL2 Rows (fun d => splitReflection R true υ h d Z R0) := hrootEq
      _ ≤ ∑ w ∈ Wset, bridgeL2 Rows (block w) := hMink
      _ ≤ Kscale * (∑ w ∈ Wset, betaIdeal R w.1.f w.1.a / qI w.1.n.1) := hblockSum
      _ ≤ Kscale * ((Fintype.card Bd.B : ℝ) ^ 2 * Kset.card *
            (Ctw * qI h.1 ^ δ₁ * Real.log (2 * R0))) := by
          exact mul_le_mul_of_nonneg_left hWsum hKscaleNonneg
      _ ≤ _ := hscaleBound


end FinalSourceClauses

end ArtinPrimitiveRoots.A2
