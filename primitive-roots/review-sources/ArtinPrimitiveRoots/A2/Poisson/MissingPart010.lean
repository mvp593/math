import ArtinPrimitiveRoots.A2.Reflection.MissingPart097
import ArtinPrimitiveRoots.A2.Poisson.MissingPart009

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

section Poisson
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0) (sd : S.SelfDualMeasure A)

variable (W : PoissonWeights (S := S))
local macro "po_weights_sol_private% " id:ident : term =>
  pure (Lean.mkIdent (`ArtinPrimitiveRoots.Proofs.a2_weights_p ++ id.getId))
theorem poissonAux_po_probe_low_reflection_rows (K : Set S.FSˣ) (hK : IsCompact K) :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ Z : ℝ, ∀ hZ : 2 ≤ Z, ∀ t : S.FSˣ,
        (t : S.FS) ∈ omegaAt R 1 → ∀ P : Finset S.R,
        (∀ m ∈ P, ∃ y ∈ K, S.diag (m : F) =
          S.ell D (Z ^ M0) (Real.rpow_pos_of_pos (by linarith) M0) *
            ((t * y : S.FSˣ) : S.FS)) →
        (∑ m ∈ P, ‖Bm D S A ϑ (cgen R) (m : F) Z‖ ^ 2) ≤
          C * Z ^ (2 * M0 - 1 + ε) := by
  have hTproducer : ∃ T : Set S.FSˣ, IsCompact T ∧
      (∀ t ∈ T, S.absS (t : S.FS) = 1) ∧
      (∀ t : S.FSˣ, (t : S.FS) ∈ omegaAt R 1 → t ∈ T) := by
    obtain ⟨KO, hKO, hOmega⟩ := R.sheets.omega_bounded
    let K1 : Set S.FS := KO ∩ {y | S.absS y = 1}
    have hK1 : IsCompact K1 :=
      hKO.inter_right (isClosed_singleton.preimage (poissonAux_po_absS_continuous S))
    have hK1unit (x : S.FS) (hx : x ∈ K1) : IsUnit x :=
      poissonAux_po_absS_one_isUnit S x hx.2
    let X := {x : S.FS // x ∈ K1}
    let lift : X → S.FSˣ := fun x => (hK1unit x.1 x.2).unit
    have hval (x : X) : (lift x : S.FS) = x.1 := (hK1unit x.1 x.2).unit_spec
    have hvalCont : Continuous (fun x : X => (lift x : S.FS)) :=
      continuous_subtype_val.congr fun x => (hval x).symm
    have hlift : Continuous lift := by
      apply Units.continuous_iff.mpr
      refine ⟨hvalCont, ?_⟩
      have hfin (v : S.Sf) :
          Continuous (fun x : X => (Ring.inverse (lift x : S.FS)).1 v) := by
        have hcoord := (continuous_apply v).comp (continuous_fst.comp hvalCont)
        have hnz (x : X) : (lift x : S.FS).1 v ≠ 0 :=
          (Pi.isUnit_iff.mp (Prod.isUnit_iff.mp (lift x).isUnit).1 v).ne_zero
        apply (hcoord.inv₀ hnz).congr
        intro x
        simp [Ring.inverse, (lift x).isUnit]
      have harch (w : InfinitePlace F) :
          Continuous (fun x : X => (Ring.inverse (lift x : S.FS)).2 w) := by
        have hcoord := (continuous_apply w).comp (continuous_snd.comp hvalCont)
        have hnz (x : X) : (lift x : S.FS).2 w ≠ 0 :=
          (Pi.isUnit_iff.mp (Prod.isUnit_iff.mp (lift x).isUnit).2 w).ne_zero
        apply (hcoord.inv₀ hnz).congr
        intro x
        simp [Ring.inverse, (lift x).isUnit]
      have hi : Continuous (fun x : X => Ring.inverse (lift x : S.FS)) :=
        (continuous_pi hfin).prodMk (continuous_pi harch)
      exact hi.congr fun x => Ring.inverse_unit (lift x)
    let T : Set S.FSˣ := (fun x : X => R.sheets.ellU 1 * lift x) '' Set.univ
    have hT : IsCompact T :=
      (isCompact_iff_isCompact_univ.mp hK1).image (continuous_const.mul hlift)
    refine ⟨T, hT, ?_, ?_⟩
    · rintro t ⟨x, hx, rfl⟩
      rw [Units.val_mul, (a2_bridge_NORM D S).2.1,
        R.sheets.ellU_norm 1 one_pos, hval x, x.property.2, one_mul]
    · intro t ht
      obtain ⟨x, hx, htx⟩ := ht
      have hxK1 : x ∈ K1 := ⟨hOmega hx, (R.sheets.omega_norm x hx).2⟩
      refine ⟨⟨x, hxK1⟩, Set.mem_univ _, ?_⟩
      apply Units.ext
      rw [Units.val_mul, hval]
      exact htx.symm
  obtain ⟨T, hT, hTnorm, hOmegaT⟩ := hTproducer
  intro ε hε
  obtain ⟨C, hC, hmoment⟩ := rf_reflection_assembly R K T hK hT hTnorm ε hε
  refine ⟨C, hC, ?_⟩
  intro Z hZ t ht P hP
  have hmne (m : S.R) (hm : m ∈ P) : m ≠ 0 := by
    obtain ⟨y, hy, hshape⟩ := hP m hm
    have hN : 0 < Z ^ M0 := Real.rpow_pos_of_pos (by linarith) _
    have hunit : IsUnit (S.diag (m : F)) := by
      rw [hshape, ← R.sheets.ellU_val _ hN]
      exact (R.sheets.ellU _).isUnit.mul (t * y).isUnit
    intro hz
    have hbad : IsUnit (0 : S.FS) := by simpa [hz] using hunit
    exact not_isUnit_zero hbad
  let row : {m : S.R // m ∈ P} → ReflectionRow S := fun m =>
    Classical.choose (ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_reflection_row_lift
      S m.1 (hmne m.1 m.2))
  have hrow (m : {m : S.R // m ∈ P}) : (row m).m = m.1 :=
    Classical.choose_spec (ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_reflection_row_lift
      S m.1 (hmne m.1 m.2))
  have hrowInj : Function.Injective row := by
    intro m n hmn
    apply Subtype.ext
    simpa only [hrow] using congrArg ReflectionRow.m hmn
  let rows : Finset (ReflectionRow S) := P.attach.image row
  have hinj : Set.InjOn (fun r : ReflectionRow S => (r.m : F))
      (↑rows : Set (ReflectionRow S)) := by
    intro r hr s hs hrs
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hs
    apply congrArg row
    apply Subtype.ext
    apply Subtype.ext
    simpa only [hrow] using hrs
  have hbox : ∀ r ∈ rows, InReflectionBox D S K t Z (by linarith) r := by
    intro r hr
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hr
    simpa only [InReflectionBox, hrow, Real.rpow_eq_pow] using hP m.1 m.2
  have hsum : (∑ r ∈ rows, ‖Bm D S A ϑ (cgen R) (r.m : F) Z‖ ^ 2) =
      ∑ m ∈ P, ‖Bm D S A ϑ (cgen R) (m : F) Z‖ ^ 2 := by
    dsimp only [rows]
    rw [Finset.sum_image (fun m hm n hn hmn => hrowInj hmn)]
    simp only [hrow]
    exact Finset.sum_attach P (fun m : S.R => ‖Bm D S A ϑ (cgen R) (m : F) Z‖ ^ 2)
  rw [← hsum]
  exact hmoment Z hZ t (hOmegaT t ht) rows hinj hbox

theorem poissonAux_po_probe_low_pointwise :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ Z : ℝ, 2 ≤ Z → ∀ t : S.FSˣ,
        (t : S.FS) ∈ omegaAt R 1 →
        ‖probeIntegrand R W (Z ^ a) (Z ^ b) Z t‖ ≤
          C * Z ^ (933 / 2000 + ε) := by
  obtain ⟨K, hK, hwindow⟩ := poissonAux_po_probe_low_row_window R W
  obtain ⟨CA, hCA, hAdditive⟩ := poissonAux_po_probe_low_additive_row_bound R W
  obtain ⟨L, B, CD, hL, hB, hCD, hinterval, hden⟩ :=
    ArtinPrimitiveRoots.Proofs.a2_probe_sol.probe_denominator_control
      S W.W1 W.W1_compact W.W1_positive_support W.W1_smooth.continuous W.W1_nonzero
  intro ε hε
  obtain ⟨CB, hCB, hReflection⟩ := poissonAux_po_probe_low_reflection_rows R K hK (2 * ε) (by positivity)
  refine ⟨Real.sqrt (CA * CB), Real.sqrt_pos.mpr (mul_pos hCA hCB), ?_⟩
  intro Z hZ t ht
  have hZpos : 0 < Z := by linarith
  let X : ℝ := Z ^ a
  let Y : ℝ := Z ^ b
  let N : ℝ := Z ^ M0
  have hYpos : 0 < Y := Real.rpow_pos_of_pos hZpos _
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by linarith) (by norm_num [b])
  have hNpos : 0 < N := Real.rpow_pos_of_pos hZpos _
  obtain ⟨Q, hQ0, hQcard, hQmass⟩ := hden Y hY1
  have hQ (s : S.ExtIdeal) : s ∈ Q ↔ W.W1 (qI s.1 / Y) ≠ 0 := by
    simpa only [idealNorm, qI] using hQ0 s
  have hW1zero (s : S.ExtIdeal) (hs : s ∉ Q) : W.W1 (qI s.1 / Y) = 0 := by
    by_contra hne
    exact hs ((hQ s).mpr hne)
  let Kscaled : Set S.FS :=
    (fun y : S.FSˣ => S.ell D N hNpos * ((t * y : S.FSˣ) : S.FS)) '' K
  have hKscaled : IsCompact Kscaled :=
    hK.image (continuous_const.mul (Units.continuous_val.comp
      (continuous_const.mul continuous_id)))
  let rowSet : Set S.R := {m | ∃ y ∈ K, S.diag (m : F) =
    S.ell D N hNpos * ((t * y : S.FSˣ) : S.FS)}
  have hrowFinite : rowSet.Finite := by
    apply Set.Finite.of_injOn (f := fun m : S.R => S.diag (m : F))
      (t := Kscaled ∩ S.diagR) ?_ ?_
      (poissonAux_po_finite_diagR_inter_compact (S := S) D Kscaled hKscaled)
    · intro m hm
      obtain ⟨y, hy, hmy⟩ := hm
      exact ⟨⟨y, hy, hmy.symm⟩, ⟨m, rfl⟩⟩
    · intro m hm n hn hmn
      exact Subtype.ext (S.diag.injective hmn)
  let P : Finset S.R := hrowFinite.toFinset
  have hP (m : S.R) : m ∈ P ↔ ∃ y ∈ K, S.diag (m : F) =
      S.ell D N hNpos * ((t * y : S.FSˣ) : S.FS) := hrowFinite.mem_toFinset
  have hW0zero (s : S.ExtIdeal) (hs : s ∈ Q) (m : S.R) (hm : m ∉ P) :
      W.W0 (S.diag (m : F) *
        ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val) = 0 := by
    by_contra hne
    apply hm
    apply (hP m).mpr
    exact hwindow Z hZ t s ((hQ s).mp hs) m hne
  let outer (s : S.ExtIdeal) : ℂ :=
    W.W1 (qI s.1 / Y) * ((qI s.1 * X) ^ (-(1 / 2 : ℝ)) : ℝ)
  let inner (s : S.ExtIdeal) (m : S.R) : ℂ :=
    (qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) * finiteGauss R s (-(m : F)) *
      W.W0 (S.diag (m : F) *
        ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val)
  let c (s : S.ExtIdeal) (m : S.R) : ℂ :=
    W.W1 (qI s.1 / Y) * ((qI s.1 * X) ^ (-(1 / 2 : ℝ)) : ℝ) *
      (qI s.1 ^ (-(1 / 2 : ℝ)) : ℝ) * finiteGauss R s (-(m : F)) *
        W.W0 (S.diag (m : F) *
          ((t * R.sheets.ellU (qI s.1 * X))⁻¹ : S.FSˣ).val)
  let add (m : S.R) : ℂ := (Y : ℂ)⁻¹ * ∑ s ∈ Q, c s m
  let bm (m : S.R) : ℂ := Bm D S A ϑ (cgen R) (m : F) Z
  have hcOuterZero (s : S.ExtIdeal) (hs : s ∉ Q) (m : S.R) : c s m = 0 := by
    simp only [c, hW1zero s hs, zero_mul]
  have hcRowZero (s : S.ExtIdeal) (hs : s ∈ Q) (m : S.R) (hm : m ∉ P) :
      c s m = 0 := by
    simp only [c, hW0zero s hs m hm, mul_zero]
  have haddzero (m : S.R) (hm : m ∉ P) : add m = 0 := by
    dsimp only [add]
    rw [Finset.sum_eq_zero (fun s hs => hcRowZero s hs m hm), mul_zero]
  have haddFull (m : S.R) : (Y : ℂ)⁻¹ * (∑' s : S.ExtIdeal, c s m) = add m := by
    dsimp only [add]
    congr 1
    exact tsum_eq_sum (fun s hs => hcOuterZero s hs m)
  have hAmass : (∑ m ∈ P, ‖add m‖ ^ 2) ≤ CA / Y := by
    calc
      _ = ∑' m : S.R, ‖add m‖ ^ 2 :=
        (tsum_eq_sum (fun m hm => by simp only [haddzero m hm, norm_zero, zero_pow
          (by decide : 2 ≠ 0)])).symm
      _ = ∑' m : S.R, ‖(Y : ℂ)⁻¹ * (∑' s : S.ExtIdeal, c s m)‖ ^ 2 :=
        tsum_congr (fun m => by rw [haddFull])
      _ ≤ CA / Y := by simpa only [Y, X, c] using hAdditive Z hZ t ht
  have hBmass : (∑ m ∈ P, ‖bm m‖ ^ 2) ≤ CB * Z ^ (2 * M0 - 1 + 2 * ε) := by
    apply hReflection Z hZ t ht P
    intro m hm
    exact (hP m).mp hm
  have hProbe : probeIntegrand R W X Y Z t = ∑ m ∈ P, add m * bm m := by
    change (Y : ℂ)⁻¹ * (∑' s : S.ExtIdeal, outer s *
      ∑' m : S.R, inner s m * bm m) = _
    have hOuterFinite :
        (∑' s : S.ExtIdeal, outer s * ∑' m : S.R, inner s m * bm m) =
          ∑ s ∈ Q, outer s * ∑' m : S.R, inner s m * bm m := by
      apply tsum_eq_sum
      intro s hs
      simp only [outer, hW1zero s hs, zero_mul]
    rw [hOuterFinite]
    calc
      _ = (Y : ℂ)⁻¹ * ∑ s ∈ Q, ∑ m ∈ P, c s m * bm m := by
        congr 1
        apply Finset.sum_congr rfl
        intro s hs
        have hInnerFinite : (∑' m : S.R, inner s m * bm m) =
            ∑ m ∈ P, inner s m * bm m := by
          apply tsum_eq_sum
          intro m hm
          simp only [inner, hW0zero s hs m hm, mul_zero, zero_mul]
        rw [hInnerFinite, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        dsimp only [c, outer, inner]
        ring
      _ = (Y : ℂ)⁻¹ * ∑ m ∈ P, ∑ s ∈ Q, c s m * bm m := by
        rw [Finset.sum_comm]
      _ = ∑ m ∈ P, add m * bm m := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m hm
        rw [← Finset.sum_mul]
        dsimp only [add]
        ring
  have hNorm : ‖probeIntegrand R W X Y Z t‖ ≤ ∑ m ∈ P, ‖add m‖ * ‖bm m‖ := by
    rw [hProbe]
    calc
      _ ≤ ∑ m ∈ P, ‖add m * bm m‖ := norm_sum_le _ _
      _ = _ := Finset.sum_congr rfl fun m hm => norm_mul _ _
  have hSq : ‖probeIntegrand R W X Y Z t‖ ^ 2 ≤
      (CA * CB) * (Z ^ (2 * M0 - 1 + 2 * ε) / Y) := by
    calc
      _ ≤ (∑ m ∈ P, ‖add m‖ * ‖bm m‖) ^ 2 :=
        (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg
          (fun m hm => mul_nonneg (norm_nonneg _) (norm_nonneg _)))).mpr hNorm
      _ ≤ (∑ m ∈ P, ‖add m‖ ^ 2) * ∑ m ∈ P, ‖bm m‖ ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq P (fun m => ‖add m‖) (fun m => ‖bm m‖)
      _ ≤ (CA / Y) * (CB * Z ^ (2 * M0 - 1 + 2 * ε)) :=
        mul_le_mul hAmass hBmass (Finset.sum_nonneg (fun m hm => sq_nonneg _))
          (div_nonneg hCA.le hYpos.le)
      _ = _ := by ring
  have hExponent : 2 * M0 - 1 + 2 * ε - b = (933 / 2000 + ε) * 2 := by
    linarith [probe_exponent.1]
  have hScale : Z ^ (2 * M0 - 1 + 2 * ε) / Y = (Z ^ (933 / 2000 + ε)) ^ 2 := by
    dsimp only [Y]
    rw [← Real.rpow_sub hZpos, hExponent, Real.rpow_mul hZpos.le, Real.rpow_two]
  have hFinalSq : ‖probeIntegrand R W X Y Z t‖ ^ 2 ≤
      (Real.sqrt (CA * CB) * Z ^ (933 / 2000 + ε)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hCA.le hCB.le)]
    exact hSq.trans_eq (by rw [hScale])
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hFinalSq


end Poisson

end ArtinPrimitiveRoots.A2
