import ArtinPrimitiveRoots.A2.Reflection.MissingPart086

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
theorem reflectionAux_rf_retained_t_weight_bound (δ₁ : ℝ) (hδ₁ : 0 < δ₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ h (hh : IsPowerful h.1) R0,
      (hR0 : 1 ≤ R0) →
      let Tset :=
        (reflectionAux_rf_retained_frozen_cut_finite R h hh R0 (by linarith : 0 ≤ R0)).toFinset
      (∑ t ∈ Tset, betaIdeal R t.f t.a / qI t.n.1) ≤
        C * qI h.1 ^ δ₁ * Real.log (2 * R0) := by
  obtain ⟨Cact, hCact, hActBound⟩ := (rf_active_support_bounds R).2.2.2 δ₁ hδ₁
  obtain ⟨Charm, hCharm, hHarm⟩ := a2_bridge_COUNT_harmonic S
  letI : Fintype (UnitSix S) := R.sheets.unitSixFinite
  refine ⟨Fintype.card (UnitSix S) * Cact * Charm, by positivity, ?_⟩
  intro h hh R0 hR0
  classical
  let Aset : Finset S.ExtIdeal := bridgeNormFinset S R0
  let Nset : Finset S.ExtIdeal := bridgeNormFinset S R0
  let hcut := a2_bridge_COUNT_finite S R0 (by linarith)
  let AType : Type := {a : S.ExtIdeal // a ∈ Aset}
  let NType : Type := {n : S.ExtIdeal // n ∈ Nset}
  letI : Fintype AType := Aset.finite_toSet.fintype
  letI : Fintype NType := Nset.finite_toSet.fintype
  let F0 : Type := {f : S.ExtIdeal // Squarefree f.1 ∧
    ∀ v ∈ R.exterior.support f, v ∈ R.exterior.support h}
  letI : Finite F0 := reflectionAux_rf_squarefree_support_finite R h hh
  letI : Fintype F0 := Fintype.ofFinite F0
  let Active : Type := {f : F0 // activeFactor R h f.1}
  letI : Fintype Active := Subtype.fintype (fun f : F0 => activeFactor R h f.1)
  let Index : Type := Active × UnitSix S × AType × NType
  letI : Fintype Index := inferInstance
  let Tfin := reflectionAux_rf_retained_frozen_cut_finite R h hh R0 (by linarith : 0 ≤ R0)
  let Tset : Finset (FrozenIndex R h) := Tfin.toFinset
  have hTmem (t : FrozenIndex R h) :
      t ∈ Tset ↔ qI t.a.1 ≤ R0 ∧ qI t.n.1 ≤ R0 := by
    exact Set.Finite.mem_toFinset Tfin
  let Tcut : Type := {t : FrozenIndex R h // qI t.a.1 ≤ R0 ∧ qI t.n.1 ≤ R0}
  letI : Fintype Tcut := Tfin.fintype
  let toIndex (t : Tcut) : Index :=
    (⟨⟨t.1.f, ⟨t.1.active.1, t.1.active.2.1⟩⟩, t.1.active⟩,
      t.1.u,
      ⟨t.1.a, (hcut.2 t.1.a).2 (by
        simpa [qI, idealNorm] using t.2.1)⟩,
      ⟨t.1.n, (hcut.2 t.1.n).2 (by
        simpa [qI, idealNorm] using t.2.2)⟩)
  have htoIndexInj : Function.Injective toIndex := by
    intro x y hxy
    rcases x with ⟨tx, hx⟩
    rcases y with ⟨ty, hy⟩
    apply Subtype.ext
    have hf : tx.f = ty.f := congrArg (fun z : Index => z.1.1.1) hxy
    have hu : tx.u = ty.u := congrArg (fun z : Index => z.2.1) hxy
    have ha : tx.a = ty.a := congrArg (fun z : Index => z.2.2.1.1) hxy
    have hn : tx.n = ty.n := congrArg (fun z : Index => z.2.2.2.1) hxy
    cases tx with
    | mk fx ax nx ux factx numx copx =>
      cases ty with
      | mk fy ay ny uy facty numy copy =>
        have hfx : fx = fy := by simpa using hf
        subst fy
        have hax : ax = ay := by simpa using ha
        subst ay
        have hnx : nx = ny := by simpa using hn
        subst ny
        have hux : ux = uy := by simpa using hu
        subst uy
        rfl
  let imageT : Finset Index := (Finset.univ : Finset Tcut).image toIndex
  let activePred (i : Index) : Prop := activeNumerator R i.1.1.1 i.2.2.1.1
  let weight (i : Index) : ℝ :=
    betaIdeal R i.1.1.1 i.2.2.1.1 / qI i.2.2.2.1.1
  have hImageSub : imageT ⊆ (Finset.univ : Finset Index).filter activePred := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨t, ht, rfl⟩
    apply Finset.mem_filter.mpr
    constructor
    · simp
    · simpa [activePred, toIndex] using t.1.numerator
  have hweightNonneg (i : Index) : 0 ≤ weight i := by
    dsimp [weight]
    apply div_nonneg
    · exact reflectionAux_rf_betaIdeal_nonneg R i.1.1.1 i.2.2.1.1
    · exact le_of_lt (reflectionAux_rf_qI_pos_ge_one i.2.2.2.1.1 i.2.2.2.1.2.1).1
  have hsumT :
      (∑ t ∈ Tset, betaIdeal R t.f t.a / qI t.n.1) =
        ∑ i ∈ imageT, weight i := by
    have hsumTsub (g : FrozenIndex R h → ℝ) :
        (∑ t : Tcut, g t.1) = ∑ t ∈ Tset, g t := by
      change (∑ t ∈ (Finset.univ : Finset Tcut), g t.1) = _
      refine Finset.sum_bij (fun t _ => t.1) ?_ ?_ ?_ ?_
      · intro t ht
        exact (hTmem t.1).2 t.2
      · intro t ht t' ht' he
        exact Subtype.ext he
      · intro t ht
        exact ⟨⟨t, (hTmem t).1 ht⟩, by simp, rfl⟩
      · intro t ht
        rfl
    calc
      _ = ∑ t : Tcut, weight (toIndex t) := (hsumTsub _).symm
      _ = ∑ i ∈ imageT, weight i := by
        dsimp [imageT]
        symm
        exact Finset.sum_image (fun t ht t' ht' he => htoIndexInj he)
  have hImageBound :
      (∑ i ∈ imageT, weight i) ≤
        ∑ i ∈ (Finset.univ : Finset Index).filter activePred, weight i :=
    Finset.sum_le_sum_of_subset_of_nonneg hImageSub (fun i hi hnot => hweightNonneg i)
  have hfilterEq :
      (∑ i ∈ (Finset.univ : Finset Index).filter activePred, weight i) =
        ∑ i : Index, if activePred i then weight i else 0 := by
    rw [Finset.sum_filter]
  have hprodEq :
      (∑ i : Index, if activePred i then weight i else 0) =
        ∑ f : Active, ∑ u : UnitSix S, ∑ a : AType, ∑ n : NType,
          if activeNumerator R f.1.1 a.1 then
            betaIdeal R f.1.1 a.1 / qI n.1.1 else 0 := by
    simp [Index, activePred, weight, Fintype.sum_prod_type]
  have hsumN (g : S.ExtIdeal → ℝ) :
      (∑ n : NType, g n.1) = ∑ n ∈ Nset, g n := by
    change (∑ n ∈ (Finset.univ : Finset NType), g n.1) = _
    refine Finset.sum_bij (fun n _ => n.1) ?_ ?_ ?_ ?_
    · intro n hn
      exact n.2
    · intro n hn n' hn' he
      exact Subtype.ext he
    · intro n hn
      exact ⟨⟨n, hn⟩, by simp, rfl⟩
    · intro n hn
      rfl
  have hsumA (g : S.ExtIdeal → ℝ) :
      (∑ a : AType, g a.1) = ∑ a ∈ Aset, g a := by
    change (∑ a ∈ (Finset.univ : Finset AType), g a.1) = _
    refine Finset.sum_bij (fun a _ => a.1) ?_ ?_ ?_ ?_
    · intro a ha
      exact a.2
    · intro a ha a' ha' he
      exact Subtype.ext he
    · intro a ha
      exact ⟨⟨a, ha⟩, by simp, rfl⟩
    · intro a ha
      rfl
  let Harm : ℝ := ∑ n : NType, (qI n.1.1)⁻¹
  have hHarmNonneg : 0 ≤ Harm := by
    dsimp [Harm]
    apply Finset.sum_nonneg
    intro n hn
    apply inv_nonneg.mpr
    change 0 ≤ (Ideal.absNorm n.1.1 : ℝ)
    exact Nat.cast_nonneg _
  have hHarmBound : Harm ≤ Charm * Real.log (2 * R0) := by
    have h := hHarm R0 hR0
    have hs := hsumN (fun n => (qI n.1)⁻¹)
    have hH : Harm = ∑ n ∈ Nset, (qI n.1)⁻¹ := by
      simpa [Harm] using hs
    have hN' : (∑ n ∈ Nset, (qI n.1)⁻¹) ≤ Charm * Real.log (2 * R0) := by
      simpa [Nset, idealNorm, qI] using h
    rw [hH]
    exact hN'
  have hBetaBound (f : Active) :
      (∑ a ∈ Aset.filter (activeNumerator R f.1.1), betaIdeal R f.1.1 a) ≤
        Eideal R f.1.1 0 := by
    apply reflectionAux_rf_betaIdeal_sum_le_Eideal R f.1.1 _
    intro a ha
    exact (Finset.mem_filter.mp ha).2
  have hA_N (f : Active) :
      (∑ a : AType, ∑ n : NType,
        if activeNumerator R f.1.1 a.1 then
          betaIdeal R f.1.1 a.1 / qI n.1.1 else 0) ≤
        Eideal R f.1.1 0 * Harm := by
    have hterm (a : AType) (n : NType) :
        (if activeNumerator R f.1.1 a.1 then
          betaIdeal R f.1.1 a.1 / qI n.1.1 else 0) =
        (if activeNumerator R f.1.1 a.1 then betaIdeal R f.1.1 a.1 else 0) *
          (qI n.1.1)⁻¹ := by
      by_cases ha : activeNumerator R f.1.1 a.1 <;> simp [ha, div_eq_mul_inv]
    have hsumFactor :
        (∑ a : AType, ∑ n : NType,
          if activeNumerator R f.1.1 a.1 then
            betaIdeal R f.1.1 a.1 / qI n.1.1 else 0) =
          (∑ a : AType,
            if activeNumerator R f.1.1 a.1 then betaIdeal R f.1.1 a.1 else 0) * Harm := by
      calc
        _ = ∑ a : AType, ∑ n : NType,
              (if activeNumerator R f.1.1 a.1 then betaIdeal R f.1.1 a.1 else 0) *
                (qI n.1.1)⁻¹ := by
              apply Finset.sum_congr rfl
              intro a ha
              apply Finset.sum_congr rfl
              intro n hn
              exact hterm a n
        _ = ∑ a : AType,
              (if activeNumerator R f.1.1 a.1 then betaIdeal R f.1.1 a.1 else 0) * Harm := by
              apply Finset.sum_congr rfl
              intro a ha
              rw [Finset.mul_sum]
        _ = _ := by rw [Finset.sum_mul]
    have hsumAfilter :
        (∑ a : AType,
          if activeNumerator R f.1.1 a.1 then betaIdeal R f.1.1 a.1 else 0) =
          ∑ a ∈ Aset.filter (activeNumerator R f.1.1), betaIdeal R f.1.1 a := by
      calc
        _ = ∑ a ∈ Aset,
            if activeNumerator R f.1.1 a then betaIdeal R f.1.1 a else 0 := by
              exact hsumA (fun a =>
                if activeNumerator R f.1.1 a then betaIdeal R f.1.1 a else 0)
        _ = ∑ a ∈ Aset.filter (activeNumerator R f.1.1), betaIdeal R f.1.1 a := by
              rw [← Finset.sum_filter]
    calc
      _ = (∑ a ∈ Aset.filter (activeNumerator R f.1.1),
            betaIdeal R f.1.1 a) * Harm := by
              exact hsumFactor.trans (congrArg (fun x : ℝ => x * Harm) hsumAfilter)
      _ ≤ Eideal R f.1.1 0 * Harm :=
        mul_le_mul_of_nonneg_right (hBetaBound f) hHarmNonneg
  have hActiveSum : (∑ f : Active, Eideal R f.1.1 0) ≤ Cact * qI h.1 ^ δ₁ := by
    have hAllActive : (∑ f : F0, Eideal R f.1 0) ≤ Cact * qI h.1 ^ δ₁ := by
      have h := hActBound h 0 (by norm_num)
      simpa [F0, finsum_eq_sum_of_fintype] using h
    have hsplit := Fintype.sum_subtype_add_sum_subtype
      (fun f : F0 => activeFactor R h f.1) (fun f : F0 => Eideal R f.1 0)
    have hdecomp :
        (∑ f : Active, Eideal R f.1.1 0) +
          ∑ f : {f : F0 // ¬ activeFactor R h f.1}, Eideal R f.1.1 0 =
            ∑ f : F0, Eideal R f.1 0 := by
      simpa [Active] using hsplit
    have hcompl : 0 ≤
        ∑ f : {f : F0 // ¬ activeFactor R h f.1}, Eideal R f.1.1 0 := by
      apply Finset.sum_nonneg
      intro f hf
      exact reflectionAux_rf_Eideal_nonneg R f.1.1 (by norm_num)
    linarith
  calc
    (∑ t ∈ Tset, betaIdeal R t.f t.a / qI t.n.1) =
        ∑ i ∈ imageT, weight i := hsumT
    _ ≤ ∑ i ∈ (Finset.univ : Finset Index).filter activePred, weight i := hImageBound
    _ = ∑ f : Active, ∑ u : UnitSix S, ∑ a : AType, ∑ n : NType,
        if activeNumerator R f.1.1 a.1 then
          betaIdeal R f.1.1 a.1 / qI n.1.1 else 0 := by
      rw [hfilterEq, hprodEq]
    _ ≤ ∑ f : Active, ∑ u : UnitSix S, Eideal R f.1.1 0 * Harm := by
      apply Finset.sum_le_sum
      intro f hf
      exact Finset.sum_le_sum (fun u hu => hA_N f)
    _ = ∑ f : Active, Fintype.card (UnitSix S) *
          (Eideal R f.1.1 0 * Harm) := by
      apply Finset.sum_congr rfl
      intro f hf
      simp [Finset.sum_const, nsmul_eq_mul]
    _ = Fintype.card (UnitSix S) *
          (∑ f : Active, Eideal R f.1.1 0 * Harm) := by rw [Finset.mul_sum]
    _ = Fintype.card (UnitSix S) * Harm *
          (∑ f : Active, Eideal R f.1.1 0) := by
      simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    _ ≤ Fintype.card (UnitSix S) * Harm * (Cact * qI h.1 ^ δ₁) := by
      apply mul_le_mul_of_nonneg_left hActiveSum
      positivity
    _ ≤ Fintype.card (UnitSix S) * (Charm * Real.log (2 * R0)) *
          (Cact * qI h.1 ^ δ₁) := by
      have hcard : 0 ≤ (Fintype.card (UnitSix S) : ℝ) := Nat.cast_nonneg _
      have hpow : 0 ≤ qI h.1 ^ δ₁ :=
        Real.rpow_nonneg (le_of_lt (reflectionAux_rf_qI_pos_ge_one h.1 h.2.1).1) _
      have hnonneg : 0 ≤ Fintype.card (UnitSix S) * (Cact * qI h.1 ^ δ₁) :=
        mul_nonneg hcard (mul_nonneg hCact.le hpow)
      nlinarith [mul_le_mul_of_nonneg_right hHarmBound hnonneg]
    _ = (Fintype.card (UnitSix S) * Cact * Charm) *
          qI h.1 ^ δ₁ * Real.log (2 * R0) := by ring


end FinalSourceClauses

end ArtinPrimitiveRoots.A2
