import ArtinPrimitiveRoots.A2.ZeroFree.MissingPart036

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

variable (ZD : ZeroDensityData η U HA)
/-- zf:intermediate-rows, 06:552–605. The good reciprocal is used only in its rectangle.
The remainder is defined by subtraction so the conclusion bounds the entire contour remainder. -/
theorem zf_intermediate_rows : EulerHypotheses R η → ∀ ε A1 : ℝ, 0 < ε → 1 / ZD.ρ < A1 →
  ∃ C Z0 : ℝ, 0 < C ∧ 2 ≤ Z0 ∧ ∀ Z T, Z0 ≤ Z → Z ^ (9 / 100 : ℝ) < T →
    T ≤ Z ^ (10001 / 100000 : ℝ) → ZD.U0 ≤ T → ∀ rows : Finset U.U,
    (∀ u ∈ rows, u ≠ U.one ∧ u ∈ frequencyDyad η U T ∧ u ∉ ZD.E T) →
      ‖goodCentral R sd W η U HA HC ZD rows T Z‖ ≤
        C * Z ^ Estar (998 / 1000) (3 / 1000) (4 / 10) * T ^ (11 / 10 + ε) ∧
      ‖rowContribution R sd W η U rows Z - goodCentral R sd W η U HA HC ZD rows T Z‖ ≤
        C * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) * T ^ (11 / 10 + ε - ZD.ρ * A1) := by
  intro hEuler ε A1 hε hA1
  obtain ⟨Cc, hCc, hcentral⟩ := zeroFreeAux_goodCentral_bound
    (R := R) (sd := sd) (W := W) (η := η) (U := U) (HA := HA) (HC := HC)
    (ZD := ZD) hEuler ε A1 hε hA1
  obtain ⟨Cr, Z0, hCr, hZ0, hremainder⟩ := zeroFreeAux_goodRemainder_bound
    (R := R) (sd := sd) (W := W) (η := η) (U := U) (HA := HA) (HC := HC)
    (ZD := ZD) hEuler ε A1 hε hA1
  refine ⟨Cc + Cr, Z0, by linarith, hZ0, ?_⟩
  intro Z T hZ hTlo hThi hT rows hrows
  have hZ2 : 2 ≤ Z := le_trans hZ0 hZ
  have hT2 : 2 ≤ T := le_trans ZD.U0_two hT
  constructor
  · calc
      _ ≤ Cc * Z ^ Estar (998 / 1000) (3 / 1000) (4 / 10) * T ^ (11 / 10 + ε) :=
        hcentral Z T hZ2 hT rows hrows
      _ ≤ _ := by gcongr; linarith
  · calc
      _ ≤ Cr * Z ^ Estar (1 + δ1) (3 / 1000) (4 / 10) *
          T ^ (11 / 10 + ε - ZD.ρ * A1) :=
        hremainder Z T hZ hTlo hThi hT rows hrows
      _ ≤ _ := by gcongr; linarith
/-- zf:far-rows, 06:607–630. Large but fixed z-line; constants independent of T,Z. -/
theorem zf_far_rows : EulerHypotheses R η → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧ ∀ Z T, 2 ≤ Z →
  Z ^ (10001 / 100000 : ℝ) < T → ∀ rows : Finset U.U,
    (∀ u ∈ rows, u ≠ U.one ∧ u ∈ frequencyDyad η U T) →
    ‖rowContribution R sd W η U rows Z‖ ≤ C * Z ^ (3849 / 1000 + (1 / 10 : ℝ) * 350000) *
      T ^ (1 - (350000 : ℝ) + ε) := by
  intro hEuler ε hε
  haveI : IsTotallyComplex F := D.isTotallyComplex
  let HA0 : HeckeAnalysis F := Classical.choice (heckeAnalysis_exists F)
  let HC0 : EulerCorrection R η U := {
    H := fun u p => ∏' v : {v : FinPlace F // v ∉ S.Sf},
      normalizedLocal R η U u v.1 v.2 (p 0) (p 1) (p 2)
    H_eq := by intro u p; rfl
  }
  obtain ⟨A0, C0, Cconv, hA0, hC0, hCconv, hconv, hcontrol⟩ :=
    zeroFreeAux_rows_far_kernel_control R sd W η U HA0 HC0 hEuler ε hε
  obtain ⟨_, _, Ccount, hCcount, hcount⟩ := frequency_norm_count_from_data S D η U
  let Iw : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-A0)
  let Iξ : ℝ := ∫ t : ℝ, (1 + |t|) ^ (-2 : ℝ)
  have hIwInt : Integrable (fun t : ℝ => (1 + |t|) ^ (-A0)) := zeroFreeAux_rows_integrable_poly_decay hA0
  have hIξInt : Integrable (fun t : ℝ => (1 + |t|) ^ (-2 : ℝ)) :=
    zeroFreeAux_rows_integrable_poly_decay (by norm_num)
  have hIw : 0 ≤ Iw := by
    dsimp [Iw]
    exact integral_nonneg fun t => by positivity
  have hIξ : 0 ≤ Iξ := by
    dsimp [Iξ]
    exact integral_nonneg fun t => by positivity
  let Cpre : ℝ := C0 * Ccount * (2 : ℝ) ^ ε * Cconv * Iw * Iξ
  let C : ℝ := Cpre + 1
  have hCpre : 0 ≤ Cpre := by dsimp [Cpre]; positivity
  have hC : 0 < C := by dsimp [C]; linarith
  refine ⟨C, hC, ?_⟩
  intro Z T hZ hT rows hrows
  have hZpos : 1 < Z := by linarith
  have hTpow : 1 < Z ^ (10001 / 100000 : ℝ) :=
    Real.one_lt_rpow hZpos (by norm_num)
  have hTgt : 1 < T := lt_trans hTpow hT
  have hTge : 1 ≤ T := hTgt.le
  obtain ⟨hfinite, hcountBound⟩ := hcount T hTge
  let shell : Set U.U := {u | T ≤ U.q u ∧ U.q u < 2 * T}
  have hsubset : (rows : Set U.U) ⊆ shell := by
    intro u hu
    have hmem := hrows u hu
    simpa [shell, frequencyDyad] using hmem.2
  have hcardNat : rows.card ≤ shell.ncard := by
    calc
      rows.card = (rows : Set U.U).ncard := (Set.ncard_coe_finset rows).symm
      _ ≤ shell.ncard := Set.ncard_le_ncard hsubset hfinite
  have hcard : (rows.card : ℝ) ≤ Ccount * T := by
    calc
      (rows.card : ℝ) ≤ (shell.ncard : ℝ) := by exact_mod_cast hcardNat
      _ ≤ Ccount * T := hcountBound
  have hqsum :
      (∑ u ∈ rows, (U.q u) ^ (-(350000 : ℝ)) * (U.q u) ^ ε) ≤
        Ccount * 2 ^ ε * T ^ (1 - (350000 : ℝ) + ε) := by
    calc
      _ ≤ ∑ _u ∈ rows, 2 ^ ε * T ^ (-(350000 : ℝ) + ε) := by
        apply Finset.sum_le_sum
        intro u hu
        have hmem := hrows u hu
        have hfreq := hmem.2
        change T ≤ U.q u ∧ U.q u < 2 * T at hfreq
        exact zeroFreeAux_rows_far_qpower_bound T (U.q u) ε hTge
          hfreq.1 hfreq.2 hε
      _ = (rows.card : ℝ) * (2 ^ ε * T ^ (-(350000 : ℝ) + ε)) := by simp
      _ ≤ (Ccount * T) * (2 ^ ε * T ^ (-(350000 : ℝ) + ε)) :=
        mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = Ccount * 2 ^ ε * T ^ (1 - (350000 : ℝ) + ε) := by
        have hTpos : 0 < T := lt_of_lt_of_le (by norm_num) hTge
        have hTcombine : T * T ^ (-(350000 : ℝ) + ε) =
            T ^ (1 + (-(350000 : ℝ) + ε)) := by
          calc
            _ = T ^ (1 : ℝ) * T ^ (-(350000 : ℝ) + ε) := by
              congr 1
              exact (Real.rpow_one T).symm
            _ = T ^ (1 + (-(350000 : ℝ) + ε)) := by rw [← Real.rpow_add hTpos]
        calc
          _ = Ccount * 2 ^ ε * (T * T ^ (-(350000 : ℝ) + ε)) := by ring
          _ = Ccount * 2 ^ ε * T ^ (1 + (-(350000 : ℝ) + ε)) := by rw [hTcombine]
          _ = _ := by ring_nf
  let Zpow : ℝ := Z ^ Estar 4 4 350000
  let Tpow : ℝ := T ^ (1 - (350000 : ℝ) + ε)
  let M : ℝ := C0 * Ccount * (2 : ℝ) ^ ε * Zpow * Tpow
  have hM : 0 ≤ M := by dsimp [M, Zpow, Tpow]; positivity
  have hline (tξ tw tz : ℝ) :
      ‖∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z
        (4 + tξ * Complex.I) (4 + tw * Complex.I) (350000 + tz * Complex.I)‖ ≤
        M * Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) *
          (1 + |tw|) ^ (-A0) := by
    let ξ : ℂ := 4 + tξ * Complex.I
    let w : ℂ := 4 + tw * Complex.I
    let z : ℂ := 350000 + tz * Complex.I
    have hξ : ξ.re = 4 := by simp [ξ]
    have hw : w.re = 4 := by simp [w]
    have hzre : z.re = 350000 := by simp [z]
    have hzim : z.im = tz := by simp [z]
    have hξim : ξ.im = tξ := by simp [ξ]
    have hwin : w.im = tw := by simp [w]
    have hrow (u : U.U) (hu : u ∈ rows) :
        ‖rowKernel R sd W η U HA0 HC0 u Z ξ w z‖ ≤
          C0 * Zpow * ((U.q u) ^ (-(350000 : ℝ)) * (U.q u) ^ ε) *
            (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) *
              (1 + |tw|) ^ (-A0)) := by
      have h := hcontrol Z hZ u ξ w z hξ hw
        (by rw [hzre]; norm_num) (by rw [hzre])
      simpa [Zpow, ξ, w, z, hzre, hzim, hξim, hwin, mul_assoc, mul_left_comm, mul_comm]
        using h
    have hheight : 0 ≤ Real.exp (-((tξ + tz) ^ 2)) *
        (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0) := by positivity
    have hsumNorm := norm_sum_le rows (fun u => rowKernel R sd W η U HA0 HC0 u Z ξ w z)
    have hsumBound :
        (∑ u ∈ rows, ‖rowKernel R sd W η U HA0 HC0 u Z ξ w z‖) ≤
          ∑ u ∈ rows, C0 * Zpow *
            ((U.q u) ^ (-(350000 : ℝ)) * (U.q u) ^ ε) *
              (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0)) :=
      Finset.sum_le_sum fun u hu => hrow u hu
    have hsumEq :
        (∑ u ∈ rows, C0 * Zpow *
          ((U.q u) ^ (-(350000 : ℝ)) * (U.q u) ^ ε) *
            (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0))) =
        (C0 * Zpow * (Real.exp (-((tξ + tz) ^ 2)) *
          (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0))) *
          ∑ u ∈ rows, (U.q u) ^ (-(350000 : ℝ)) * (U.q u) ^ ε := by
      calc
        _ = ∑ u ∈ rows, ((C0 * Zpow * (Real.exp (-((tξ + tz) ^ 2)) *
              (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0))) *
            ((U.q u) ^ (-(350000 : ℝ)) * (U.q u) ^ ε)) := by
              apply Finset.sum_congr rfl
              intro u hu
              ring
        _ = _ := by rw [Finset.mul_sum]
    have hcoeff : C0 * Zpow *
        (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0)) *
          ∑ u ∈ rows, (U.q u) ^ (-(350000 : ℝ)) * (U.q u) ^ ε ≤ M *
            (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0)) := by
      have hq : 0 ≤ C0 * Z ^ Estar 4 4 350000 *
          (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0)) := by
        positivity
      calc
        _ ≤ C0 * Zpow *
            (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0)) *
              (Ccount * 2 ^ ε * Tpow) := by
          simpa [Tpow] using mul_le_mul_of_nonneg_left hqsum hq
        _ = M * (Real.exp (-((tξ + tz) ^ 2)) *
            (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0)) := by
          dsimp [M, Zpow, Tpow]
          ring
    calc
      _ ≤ _ := hsumNorm.trans hsumBound
      _ = _ := hsumEq
      _ ≤ M * (Real.exp (-(tξ + tz) ^ 2) *
          (1 + |tz|) ^ (-A0) * (1 + |tw|) ^ (-A0)) := hcoeff
      _ = _ := by ring
  have hinnerZ (tξ tw : ℝ) :
      ‖vertical 350000 (fun z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z
          (4 + tξ * Complex.I) (4 + tw * Complex.I) z)‖ ≤
        M * Cconv * (1 + |tξ|) ^ (-2 : ℝ) * (1 + |tw|) ^ (-A0) := by
    let gZ : ℝ → ℝ := fun tz =>
      (M * (1 + |tw|) ^ (-A0)) *
        (Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0))
    have hgZ : Integrable gZ := by
      simpa [gZ, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        (zeroFreeAux_rows_integrable_shifted_gaussian_poly A0 tξ hA0).const_mul
          (M * (1 + |tw|) ^ (-A0))
    have hgZ0 : ∀ tz, 0 ≤ gZ tz := by intro tz; dsimp [gZ]; positivity
    have hboundZ : ∀ tz : ℝ, ‖(fun z => ∑ u ∈ rows,
        rowKernel R sd W η U HA0 HC0 u Z (4 + tξ * Complex.I)
          (4 + tw * Complex.I) z) (350000 + tz * Complex.I)‖ ≤ gZ tz := by
      intro tz
      have h := hline tξ tw tz
      simpa [gZ, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral 350000
      (fun z => ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z
        (4 + tξ * Complex.I) (4 + tw * Complex.I) z) gZ hgZ hgZ0 hboundZ
    calc
      _ ≤ ∫ tz : ℝ, gZ tz := hv
      _ = (M * (1 + |tw|) ^ (-A0)) *
          ∫ tz : ℝ, Real.exp (-((tξ + tz) ^ 2)) * (1 + |tz|) ^ (-A0) := by
            dsimp [gZ]
            rw [integral_const_mul]
      _ ≤ (M * (1 + |tw|) ^ (-A0)) *
          (Cconv * (1 + |tξ|) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left (hconv tξ) (by positivity)
      _ = M * Cconv * (1 + |tξ|) ^ (-2 : ℝ) * (1 + |tw|) ^ (-A0) := by ring
  have hinnerW (tξ : ℝ) :
      ‖vertical 4 (fun w => vertical 350000 (fun z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z
          (4 + tξ * Complex.I) w z))‖ ≤
        M * Cconv * Iw * (1 + |tξ|) ^ (-2 : ℝ) := by
    let fW : ℂ → ℂ := fun w => vertical 350000 (fun z =>
      ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z (4 + tξ * Complex.I) w z)
    let gW : ℝ → ℝ := fun tw =>
      (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ)) * (1 + |tw|) ^ (-A0)
    have hgW : Integrable gW := by
      simpa [gW, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        hIwInt.const_mul (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ))
    have hgW0 : ∀ tw, 0 ≤ gW tw := by intro tw; dsimp [gW]; positivity
    have hboundW : ∀ tw : ℝ, ‖fW (4 + tw * Complex.I)‖ ≤ gW tw := by
      intro tw
      have h := hinnerZ tξ tw
      simpa [fW, gW, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral 4 fW gW hgW hgW0 hboundW
    calc
      _ ≤ ∫ tw : ℝ, gW tw := hv
      _ = (M * Cconv * (1 + |tξ|) ^ (-2 : ℝ)) * Iw := by
        dsimp [gW, Iw]
        rw [integral_const_mul]
      _ = M * Cconv * Iw * (1 + |tξ|) ^ (-2 : ℝ) := by ring
  have htriple :
      ‖tripleVertical 4 4 350000 (fun ξ w z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z ξ w z)‖ ≤
        M * Cconv * Iw * Iξ := by
    let fξ : ℂ → ℂ := fun ξ => vertical 4 (fun w => vertical 350000 (fun z =>
      ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z ξ w z))
    let gξ : ℝ → ℝ := fun tξ => (M * Cconv * Iw) * (1 + |tξ|) ^ (-2 : ℝ)
    have hgξ : Integrable gξ := by
      simpa [gξ, mul_assoc, mul_left_comm, mul_comm, smul_eq_mul] using
        hIξInt.const_mul (M * Cconv * Iw)
    have hgξ0 : ∀ tξ, 0 ≤ gξ tξ := by intro tξ; dsimp [gξ]; positivity
    have hboundξ : ∀ tξ : ℝ, ‖fξ (4 + tξ * Complex.I)‖ ≤ gξ tξ := by
      intro tξ
      have h := hinnerW tξ
      simpa [fξ, gξ, mul_assoc, mul_left_comm, mul_comm] using h
    have hv := zeroFreeAux_rows_vertical_norm_le_integral 4 fξ gξ hgξ hgξ0 hboundξ
    change ‖vertical 4 fξ‖ ≤ M * Cconv * Iw * Iξ
    calc
      _ ≤ ∫ tξ : ℝ, gξ tξ := hv
      _ = (M * Cconv * Iw) * Iξ := by
        dsimp [gξ, Iξ]
        rw [integral_const_mul]
      _ = M * Cconv * Iw * Iξ := by ring
  have hinitial := zeroFreeAux_rows_initial_rowContribution_eq R sd W η U HA0 HC0 hEuler Z rows
  have hshift :
      tripleVertical 4 4 2 (fun ξ w z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z ξ w z) =
      tripleVertical 4 4 350000 (fun ξ w z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z ξ w z) := by
    unfold tripleVertical
    apply zeroFreeAux_rows_vertical_congr 4
    intro tξ
    let ξ : ℂ := 4 + tξ * Complex.I
    have hξ : ξ.re = 4 := by simp [ξ]
    apply zeroFreeAux_rows_vertical_congr 4
    intro tw
    let w : ℂ := 4 + tw * Complex.I
    have hw : w.re = 4 := by simp [w]
    exact zeroFreeAux_rows_far_z_shift R sd W η U HA0 HC0 hEuler ε hε Z hZ
      rows ξ w hξ hw
  have hrowEq : rowContribution R sd W η U rows Z =
      tripleVertical 4 4 350000 (fun ξ w z =>
        ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z ξ w z) := hinitial.trans hshift
  have hEfar : Estar 4 4 350000 =
      3849 / 1000 + (1 / 10 : ℝ) * 350000 := by
    norm_num [Estar, a, b, h0]
  have hMbound : M * Cconv * Iw * Iξ =
      Cpre * Z ^ Estar 4 4 350000 * T ^ (1 - (350000 : ℝ) + ε) := by
    dsimp [M, Cpre, Zpow, Tpow]
    ring
  have hbaseNonneg : 0 ≤ Z ^ Estar 4 4 350000 * T ^ (1 - (350000 : ℝ) + ε) := by
    positivity
  have hCprele : Cpre ≤ C := by dsimp [C]; linarith
  calc
    ‖rowContribution R sd W η U rows Z‖ =
        ‖tripleVertical 4 4 350000 (fun ξ w z =>
          ∑ u ∈ rows, rowKernel R sd W η U HA0 HC0 u Z ξ w z)‖ := by rw [hrowEq]
    _ ≤ M * Cconv * Iw * Iξ := htriple
    _ = Cpre * Z ^ Estar 4 4 350000 * T ^ (1 - (350000 : ℝ) + ε) := hMbound
    _ ≤ C * Z ^ Estar 4 4 350000 * T ^ (1 - (350000 : ℝ) + ε) := by
      calc
        _ = Cpre * (Z ^ Estar 4 4 350000 * T ^ (1 - (350000 : ℝ) + ε)) := by ring
        _ ≤ C * (Z ^ Estar 4 4 350000 * T ^ (1 - (350000 : ℝ) + ε)) :=
          mul_le_mul_of_nonneg_right hCprele hbaseNonneg
        _ = _ := by ring
    _ = C * Z ^ (3849 / 1000 + (1 / 10 : ℝ) * 350000) *
        T ^ (1 - (350000 : ℝ) + ε) := by rw [hEfar]

end ZeroFree

end ArtinPrimitiveRoots.A2
