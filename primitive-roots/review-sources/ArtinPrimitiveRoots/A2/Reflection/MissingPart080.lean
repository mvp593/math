import ArtinPrimitiveRoots.A2.Reflection.MissingPart066
import ArtinPrimitiveRoots.A2.Reflection.MissingPart079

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

section SupplementaryClauses
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

set_option maxHeartbeats 4000000
/-- rf:tail-mass: pointwise active/slice bound, before summing squares over powerful parts. -/
theorem rf_tail_bound : ∀ δ σ N : ℝ, 0 < δ → 1 / 2 < σ → σ < N →
  ∃ C : ℝ, 0 < C ∧ ∀ υ P D0 Z h d f u sd sc,
    1 ≤ P → 1 ≤ D0 → 2 ≤ Z → P ≤ qI h.1 → qI h.1 < 2 * P →
    D0 ≤ qI d.1 → qI d.1 < 2 * D0 → IsPowerful h.1 → activeFactor R h f →
    ‖activePartial R false υ h d f u sd sc Z (reflectionColumnCutoff P D0 Z δ)‖ ≤
      C * reflectionColumnLength P D0 Z ^ σ *
        max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-(N - σ)) *
          sphericalMajorant (S := S) σ * Eideal R f σ := by
  intro δ σ N hδ hσ hN
  obtain ⟨C, hC, hbound⟩ := reflectionAux_rf_tail_bound_abs R δ σ N hδ hσ hN
  refine ⟨C, hC, ?_⟩
  intro υ P D0 Z h d f u sd sc hP hD0 hZ hPh hPhigh hDd hDhigh hPower hActive
  obtain ⟨hSummable, hNormBound⟩ :=
    hbound υ P D0 Z h d f u sd sc hP hD0 hZ hPh hPhigh hDd hDhigh hPower hActive
  let Src := {t : FrozenIndex R h // t.f = f ∧ t.u = u} × S.SqfExtIdeal
  have hpartial :
      activePartial R false υ h d f u sd sc Z (reflectionColumnCutoff P D0 Z δ) =
        ∑' p : Src, if (qI p.1.1.a.1 * qI p.2.1 * qI p.1.1.n.1 ^ 3 ≤
            reflectionColumnCutoff P D0 Z δ) = false then
          reflectedTerm R υ h d Z (p.1.1, sd, sc, p.2) else 0 := by
    rfl
  rw [hpartial]
  exact (norm_tsum_le_tsum_norm hSummable).trans hNormBound

set_option maxHeartbeats 8000000 in
lemma reflectionAux_rf_squarefree_support_finite (h : S.ExtIdeal) (hh : IsPowerful h.1) :
    Finite {f : S.ExtIdeal // Squarefree f.1 ∧
      ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h} := by
  classical
  let h6 : S.ExtIdeal := R.exterior.pow h 6
  have h6power : IsPowerful h6.1 := by
    intro v hv
    have hvh : v.asIdeal ∣ h.1 := by
      have hv' : v.asIdeal ∣ h.1 ^ 6 := by
        simpa [h6, R.exterior.pow_val] using hv
      exact v.prime.dvd_of_dvd_pow hv'
    have hp2 : v.asIdeal ^ 2 ∣ h.1 := hh v hvh
    have hh6 : h.1 ∣ h6.1 := by
      dsimp [h6]
      rw [R.exterior.pow_val]
      exact dvd_pow_self h.1 (by norm_num : (6 : ℕ) ≠ 0)
    exact dvd_trans hp2 hh6
  have hexp (v : FinPlace F) : idealExp v h6.1 = 6 * idealExp v h.1 := by
    dsimp [idealExp, h6]
    rw [R.exterior.pow_val]
    exact Associates.count_pow (Associates.mk_ne_zero.mpr h.2.1)
      v.associates_irreducible 6
  have hactive (f : {f : S.ExtIdeal // Squarefree f.1 ∧
      ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}) : activeFactor R h6 f.1 := by
    refine ⟨f.2.1, ?_, ?_⟩
    · intro v hv
      apply (R.exterior.mem_support h6 v).2
      rw [R.exterior.pow_val]
      exact dvd_trans ((R.exterior.mem_support h v).1 (f.2.2 v hv))
        (dvd_pow_self h.1 (by norm_num : (6 : ℕ) ≠ 0))
    · intro v hv hn
      have hzero : idealExp v h6.1 % 6 = 0 := by rw [hexp]; simp
      exact (hn hzero).elim
  have hqfsq (f : {f : S.ExtIdeal // Squarefree f.1 ∧
      ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}) :
      qI f.1.1 ^ 2 ≤ qI h6.1 :=
    (rf_active_support_bounds R).1 h6 f.1 h6power (hactive f)
  have hqh6 : qI h6.1 = qI h.1 ^ 6 := by
    simp [h6, qI, R.exterior.pow_val]
  have hnormBound (f : {f : S.ExtIdeal // Squarefree f.1 ∧
      ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}) :
      qI f.1.1 ≤ qI h.1 ^ 3 := by
    have hqf : 0 ≤ qI f.1.1 := by
      change 0 ≤ (Ideal.absNorm f.1.1 : ℝ)
      exact Nat.cast_nonneg _
    have hqh : 0 ≤ qI h.1 := by
      change 0 ≤ (Ideal.absNorm h.1 : ℝ)
      exact Nat.cast_nonneg _
    have hsquare : qI f.1.1 ^ 2 ≤ qI h.1 ^ 6 := by
      rw [← hqh6]
      exact hqfsq f
    calc
      qI f.1.1 = Real.sqrt (qI f.1.1 ^ 2) := by
        rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hqf]
      _ ≤ Real.sqrt (qI h.1 ^ 6) := Real.sqrt_le_sqrt hsquare
      _ = qI h.1 ^ 3 := by
        rw [show qI h.1 ^ 6 = (qI h.1 ^ 3) ^ 2 by ring,
          Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  let X : ℝ := qI h.1 ^ 3
  have hX : 0 ≤ X := by
    dsimp [X]
    exact pow_nonneg (le_of_lt (reflectionAux_rf_qI_pos_ge_one h.1 h.2.1).1) 3
  have hnormFinite : {f : S.ExtIdeal | qI f.1 ≤ X}.Finite := by
    have hfinite := (a2_bridge_COUNT_finite S X hX).1
    simpa [X, qI, idealNorm] using hfinite
  letI : Fintype {f : S.ExtIdeal // qI f.1 ≤ X} := hnormFinite.fintype
  apply Finite.of_injective (fun f => (⟨f.1, by simpa [X] using hnormBound f⟩ :
      {f : S.ExtIdeal // qI f.1 ≤ X}))
  intro f g hfg
  rcases f with ⟨f, hf⟩
  rcases g with ⟨g, hg⟩
  have hfg' : f = g := congrArg
    (fun z : {f : S.ExtIdeal // qI f.1 ≤ X} => z.1) hfg
  subst g
  rfl

lemma reflectionAux_rf_Eideal_nonneg (f : S.ExtIdeal) {σ : ℝ} (hσ : 0 ≤ σ) :
    0 ≤ Eideal R f σ := by
  unfold Eideal
  apply Finset.prod_nonneg
  intro v hv
  have hvS : v ∉ S.Sf := R.exterior.support_exterior f v hv
  obtain ⟨hsum, _, _⟩ := (rf_active_support_bounds R).2.2.1 v hvS σ hσ
  have hq : 1 < qI v.asIdeal := qI_prime_gt_one v
  have hqpos : 0 < qI v.asIdeal := lt_trans (by norm_num) hq
  apply tsum_nonneg
  intro e
  have hbeta : 0 ≤ betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e := by
    unfold betaPrime
    by_cases h0 : e = 0
    · rw [if_pos h0]
      norm_num
    · by_cases h1 : e % 3 = 1
      · rw [if_neg h0, if_pos h1]
        exact Real.rpow_nonneg hqpos.le _
      · by_cases h2 : e % 3 = 0
        · rw [if_neg h0, if_neg h1, if_pos h2]
          exact Real.rpow_nonneg hqpos.le _
        · rw [if_neg h0, if_neg h1, if_neg h2]
  exact mul_nonneg hbeta (Real.rpow_nonneg hqpos.le _)

lemma reflectionAux_rf_sphericalMajorant_nonneg (σ : ℝ) :
    0 ≤ sphericalMajorant (S := S) σ := by
  unfold sphericalMajorant
  apply tsum_nonneg
  intro p
  have hq1 : 0 ≤ qI p.1.1 := by
    change 0 ≤ (Ideal.absNorm p.1.1 : ℝ)
    exact Nat.cast_nonneg _
  have hq2 : 0 ≤ qI p.2.1 := by
    change 0 ≤ (Ideal.absNorm p.2.1 : ℝ)
    exact Nat.cast_nonneg _
  exact mul_nonneg (Real.rpow_nonneg hq1 _) (Real.rpow_nonneg hq2 _)

set_option maxHeartbeats 4000000 in
lemma reflectionAux_rf_tail_split_bound : ∀ δ δ₁ σ N : ℝ, 0 < δ → 0 < δ₁ →
  1 / 2 < σ → σ < N → ∃ C : ℝ, 0 < C ∧ ∀ υ P D0 Z h d,
    1 ≤ P → 1 ≤ D0 → 2 ≤ Z → P ≤ qI h.1 → qI h.1 < 2 * P →
    D0 ≤ qI d.1 → qI d.1 < 2 * D0 → IsPowerful h.1 →
    ‖splitReflection R false υ h d Z (reflectionColumnCutoff P D0 Z δ)‖ ≤
      C * P ^ δ₁ * reflectionColumnLength P D0 Z ^ σ *
        max (Z ^ δ) (reflectionColumnLength P D0 Z)⁻¹ ^ (-(N - σ)) := by
  intro δ δ₁ σ N hδ hδ₁ hσ hN
  obtain ⟨Ctail, hCtail, hTail⟩ := reflectionAux_rf_tail_bound_abs R δ σ N hδ hσ hN
  obtain ⟨Cact, hCact, hActBound⟩ := (rf_active_support_bounds R).2.2.2 δ₁ hδ₁
  classical
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  letI : Fintype S.V := R.sheets.classFinite
  letI : Fintype Bd.B := inferInstance
  let Slice : Type := UnitSix S × Bd.B × Bd.B
  let Cslice : ℝ := Fintype.card Slice
  refine ⟨max 1 (Ctail * Cact * Cslice * 2 ^ δ₁ *
    sphericalMajorant (S := S) σ), ?_, ?_⟩
  · positivity
  · intro υ P D0 Z h d hP hD0 hZ hPh hPhigh hDd hDhigh hPower
    let R0 := reflectionColumnCutoff P D0 Z δ
    let L := reflectionColumnLength P D0 Z
    let J := max (Z ^ δ) L⁻¹
    have hPpos : 0 < P := by linarith
    have hDpos : 0 < D0 := by linarith
    have hZpos : 0 < Z := by linarith
    have hqHpos : 0 < qI h.1 := (reflectionAux_rf_qI_pos_ge_one h.1 h.2.1).1
    have hLpos : 0 < L := by dsimp [L, reflectionColumnLength]; positivity
    have hJpos : 0 < J := by
      apply lt_of_lt_of_le (Real.rpow_pos_of_pos hZpos δ)
      exact le_max_left _ _
    have hJpow : 0 < J ^ (-(N - σ)) := Real.rpow_pos_of_pos hJpos _
    have hMaj : 0 ≤ sphericalMajorant (S := S) σ := reflectionAux_rf_sphericalMajorant_nonneg σ
    let F0 : Type := {f : S.ExtIdeal // Squarefree f.1 ∧
      ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}
    letI : Finite F0 := reflectionAux_rf_squarefree_support_finite R h hPower
    letI : Fintype F0 := Fintype.ofFinite F0
    let Active : Type := {f : F0 // activeFactor R h f.1}
    letI : Fintype Active := Subtype.fintype (fun f : F0 => activeFactor R h f.1)
    let Base : Type := Active × Slice
    let Fiber (b : Base) : Type :=
      {t : FrozenIndex R h // t.f = b.1.1.1 ∧ t.u = b.2.1} × S.SqfExtIdeal
    let Source : Type := FrozenIndex R h × Bd.B × Bd.B × S.SqfExtIdeal
    let mkActive (t : FrozenIndex R h) : Active :=
      ⟨⟨t.f, ⟨t.active.1, t.active.2.1⟩⟩, t.active⟩
    let baseOf (p : Source) : Base :=
      (mkActive p.1, p.1.u, p.2.1, p.2.2.1)
    let tailTerm (p : Source) : ℂ :=
      if (qI p.1.a.1 * qI p.2.2.2.1 * qI p.1.n.1 ^ 3 ≤ R0) = false then
        reflectedTerm R υ h d Z (p.1, p.2.1, p.2.2.1, p.2.2.2) else 0
    let blockTerm (b : Base) (x : Fiber b) : ℂ :=
      if (qI x.1.1.a.1 * qI x.2.1 * qI x.1.1.n.1 ^ 3 ≤ R0) = false then
        reflectedTerm R υ h d Z (x.1.1, b.2.2.1, b.2.2.2, x.2) else 0
    let e : Source ≃ Σ b : Base, Fiber b :=
      { toFun := fun p => ⟨baseOf p,
          (⟨p.1, ⟨rfl, rfl⟩⟩, p.2.2.2)⟩
        invFun := fun z =>
          (z.2.1.1, (z.1.2.2.1, (z.1.2.2.2, z.2.2)))
        left_inv := by
          intro p
          rcases p with ⟨t, sd, sc, c⟩
          rfl
        right_inv := by
          intro z
          rcases z with ⟨b, x⟩
          rcases b with ⟨a, u, sd, sc⟩
          rcases a with ⟨f0, ha⟩
          rcases f0 with ⟨f, hf⟩
          rcases x with ⟨⟨t, htf, htu⟩, c⟩
          have hf0 : (⟨t.f, ⟨t.active.1, t.active.2.1⟩⟩ : F0) = ⟨f, hf⟩ := by
            apply Subtype.ext
            exact htf
          have ha' : mkActive t = ⟨⟨f, hf⟩, ha⟩ := by
            apply Subtype.ext
            exact hf0
          have hb : (mkActive t, t.u, sd, sc) = (⟨⟨f, hf⟩, ha⟩, u, sd, sc) := by
            apply Prod.ext ha'
            apply Prod.ext htu
            rfl
          cases hb
          rfl
      }
    have hterm : ∀ z : (Σ b : Base, Fiber b),
        tailTerm (e.symm z) = blockTerm z.1 z.2 := by
      intro z
      rcases z with ⟨b, x⟩
      rcases b with ⟨a, u, sd, sc⟩
      rcases x with ⟨⟨t, ht⟩, c⟩
      simp [tailTerm, blockTerm, e]
    have hσ0 : 0 ≤ σ := by linarith
    have hAllActive : (∑ f : F0, Eideal R f.1 σ) ≤ Cact * qI h.1 ^ δ₁ := by
      have h := hActBound h σ hσ0
      simpa [F0, finsum_eq_sum_of_fintype] using h
    have hActiveSum : (∑ f : Active, Eideal R f.1.1 σ) ≤ Cact * qI h.1 ^ δ₁ := by
      have hsplit := Fintype.sum_subtype_add_sum_subtype
        (fun f : F0 => activeFactor R h f.1) (fun f : F0 => Eideal R f.1 σ)
      have hdecomp :
          (∑ f : Active, Eideal R f.1.1 σ) +
            ∑ f : {f : F0 // ¬ activeFactor R h f.1}, Eideal R f.1.1 σ =
              ∑ f : F0, Eideal R f.1 σ := by
        simpa [Active] using hsplit
      have hcompl : 0 ≤
          ∑ f : {f : F0 // ¬ activeFactor R h f.1}, Eideal R f.1.1 σ := by
        apply Finset.sum_nonneg
        intro f hf
        exact reflectionAux_rf_Eideal_nonneg R f.1.1 hσ0
      linarith
    have hFiberNorm (b : Base) : Summable (fun x : Fiber b => ‖blockTerm b x‖) := by
      obtain ⟨hs, _⟩ := hTail υ P D0 Z h d b.1.1.1 b.2.1 b.2.2.1 b.2.2.2
        hP hD0 hZ hPh hPhigh hDd hDhigh hPower b.1.2
      simpa [Fiber, blockTerm, R0] using hs
    have hOuterNorm : Summable (fun b : Base => ∑' x : Fiber b, ‖blockTerm b x‖) := by
      exact Summable.of_finite
    have hSigmaNorm : Summable (fun z : (Σ b : Base, Fiber b) =>
        ‖blockTerm z.1 z.2‖) := by
      apply (summable_sigma_of_nonneg (fun z => norm_nonneg _)).2
      exact ⟨hFiberNorm, by simpa using hOuterNorm⟩
    have hSourceNorm : Summable (fun p : Source => ‖tailTerm p‖) := by
      have hs := hSigmaNorm.comp_injective e.injective
      apply hs.congr
      intro p
      exact congrArg (fun z : ℂ => ‖z‖) (hterm (e p)).symm
    have hNormTsum :
        (∑' p : Source, ‖tailTerm p‖) =
          ∑ b : Base, ∑' x : Fiber b, ‖blockTerm b x‖ := by
      calc
        _ = ∑' p : Source, ‖tailTerm (e.symm (e p))‖ := by
          apply tsum_congr
          intro p
          simp
        _ = ∑' z : (Σ b : Base, Fiber b), ‖tailTerm (e.symm z)‖ :=
          Equiv.tsum_eq e (fun z : (Σ b : Base, Fiber b) =>
            ‖tailTerm (e.symm z)‖)
        _ = ∑' z : (Σ b : Base, Fiber b), ‖blockTerm z.1 z.2‖ := by
          apply tsum_congr
          intro z
          rw [hterm z]
        _ = ∑' b : Base, ∑' x : Fiber b, ‖blockTerm b x‖ :=
          Summable.tsum_sigma' hFiberNorm hSigmaNorm
        _ = ∑ b : Base, ∑' x : Fiber b, ‖blockTerm b x‖ := by rw [tsum_fintype]
    have hFiberBound (b : Base) :
        (∑' x : Fiber b, ‖blockTerm b x‖) ≤
          Ctail * L ^ σ * J ^ (-(N - σ)) * sphericalMajorant (S := S) σ *
            Eideal R b.1.1.1 σ := by
      obtain ⟨_, hb⟩ := hTail υ P D0 Z h d b.1.1.1 b.2.1 b.2.2.1 b.2.2.2
        hP hD0 hZ hPh hPhigh hDd hDhigh hPower b.1.2
      simpa [Fiber, blockTerm, R0, L, J, mul_assoc] using hb
    have hsumFibers :
        (∑ b : Base, ∑' x : Fiber b, ‖blockTerm b x‖) ≤
          ∑ b : Base,
            Ctail * L ^ σ * J ^ (-(N - σ)) * sphericalMajorant (S := S) σ *
              Eideal R b.1.1.1 σ := by
      apply Finset.sum_le_sum
      intro b hb
      exact hFiberBound b
    let K : ℝ := Ctail * L ^ σ * J ^ (-(N - σ)) * sphericalMajorant (S := S) σ
    have hfactor :
        (∑ b : Base, K * Eideal R b.1.1.1 σ) =
          Cslice * K * (∑ f : Active, Eideal R f.1.1 σ) := by
      dsimp [Base]
      rw [Fintype.sum_prod_type]
      calc
        _ = ∑ f : Active, ∑ s : Slice, K * Eideal R f.1.1 σ := rfl
        _ = ∑ f : Active, Cslice * (K * Eideal R f.1.1 σ) := by
          apply Finset.sum_congr rfl
          intro f hf
          simp [Cslice, Finset.sum_const, nsmul_eq_mul]
        _ = Cslice * K * (∑ f : Active, Eideal R f.1.1 σ) := by
          calc
            _ = ∑ f : Active, (Cslice * K) * Eideal R f.1.1 σ := by
              apply Finset.sum_congr rfl
              intro f hf
              ring
            _ = (Cslice * K) * (∑ f : Active, Eideal R f.1.1 σ) := by
              rw [Finset.mul_sum]
            _ = _ := by ring
    have hKnonneg : 0 ≤ K := by dsimp [K]; positivity
    have hCslice : 0 ≤ Cslice := by positivity
    have hsumUpper :
        (∑ b : Base, ∑' x : Fiber b, ‖blockTerm b x‖) ≤
          Cslice * K * (Cact * qI h.1 ^ δ₁) := by
      calc
        _ ≤ ∑ b : Base, K * Eideal R b.1.1.1 σ := by
          apply Finset.sum_le_sum
          intro b hb
          simpa [K, mul_assoc] using hFiberBound b
        _ = Cslice * K * (∑ f : Active, Eideal R f.1.1 σ) := hfactor
        _ ≤ Cslice * K * (Cact * qI h.1 ^ δ₁) :=
          mul_le_mul_of_nonneg_left hActiveSum (mul_nonneg hCslice hKnonneg)
    have hqhpow : qI h.1 ^ δ₁ ≤ (2 * P) ^ δ₁ :=
      Real.rpow_le_rpow (by positivity) hPhigh.le hδ₁.le
    have hmulPow : (2 * P) ^ δ₁ = 2 ^ δ₁ * P ^ δ₁ := by
      rw [Real.mul_rpow (by norm_num) (by positivity)]
    have hcoef : Ctail * Cact * Cslice * 2 ^ δ₁ *
        sphericalMajorant (S := S) σ ≤
          max 1 (Ctail * Cact * Cslice * 2 ^ δ₁ *
            sphericalMajorant (S := S) σ) := le_max_right _ _
    have hboundNorm : ‖splitReflection R false υ h d Z R0‖ ≤
        max 1 (Ctail * Cact * Cslice * 2 ^ δ₁ *
          sphericalMajorant (S := S) σ) * P ^ δ₁ * L ^ σ * J ^ (-(N - σ)) := by
      by_cases hdc : Squarefree d.1 ∧ IsCoprime d.1 h.1
      · have hsplitEq : splitReflection R false υ h d Z R0 = ∑' p : Source, tailTerm p := by
          unfold splitReflection
          simp only [hdc, ↓reduceIte]
          apply tsum_congr
          intro p
          rfl
        rw [hsplitEq]
        calc
          ‖∑' p : Source, tailTerm p‖ ≤ ∑' p : Source, ‖tailTerm p‖ :=
            norm_tsum_le_tsum_norm hSourceNorm
          _ = ∑ b : Base, ∑' x : Fiber b, ‖blockTerm b x‖ := hNormTsum
          _ ≤ Cslice * K * (Cact * qI h.1 ^ δ₁) := hsumUpper
          _ ≤ Cslice * K * (Cact * ((2 * P) ^ δ₁)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hqhpow hCact.le)
              (mul_nonneg hCslice hKnonneg)
          _ = (Ctail * Cact * Cslice * 2 ^ δ₁ *
              sphericalMajorant (S := S) σ) * P ^ δ₁ * L ^ σ *
                J ^ (-(N - σ)) := by rw [hmulPow]; dsimp [K]; ring
          _ ≤ max 1 (Ctail * Cact * Cslice * 2 ^ δ₁ *
              sphericalMajorant (S := S) σ) * P ^ δ₁ * L ^ σ *
                J ^ (-(N - σ)) := by
            calc
              _ = (Ctail * Cact * Cslice * 2 ^ δ₁ *
                    sphericalMajorant (S := S) σ) *
                    (P ^ δ₁ * L ^ σ * J ^ (-(N - σ))) := by ring
              _ ≤ max 1 (Ctail * Cact * Cslice * 2 ^ δ₁ *
                    sphericalMajorant (S := S) σ) *
                    (P ^ δ₁ * L ^ σ * J ^ (-(N - σ))) :=
                mul_le_mul_of_nonneg_right hcoef (by positivity)
              _ = _ := by ring
      · simp [splitReflection, hdc]
        positivity
    change ‖splitReflection R false υ h d Z R0‖ ≤
      max 1 (Ctail * Cact * Cslice * 2 ^ δ₁ * sphericalMajorant (S := S) σ) *
        P ^ δ₁ * L ^ σ * J ^ (-(N - σ))
    exact hboundNorm


end SupplementaryClauses

end ArtinPrimitiveRoots.A2
