import ArtinPrimitiveRoots.Theta.LocalWhitPart014

set_option autoImplicit false

open NumberField IsDedekindDomain
open scoped Classical

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1
open ArtinPrimitiveRoots.Proofs.TH_WHITTAKER

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-WHIT -/

section LocalWhit

open MeasureTheory Filter MonoidWithZeroHom

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

theorem localWhitAux_localCoeff_jacquetTrunc_intertwine_bigCell (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (μ : LocHaar v) (s : ℂ)
    (φ : v.adicCompletion F → T.V) (N : ℕ) :
    jacquetTrunc L A μ N (intertwine L μ (bigCell L T s φ)) =
      ∫ y in ball v (-(N : ℤ)), A.ψ v (-y) •
        (∫ x, (if hx : x ≠ 0 then
          ((absFin v (Units.mk0 x hx) : ℂ) ^ (-1 - 2 * s)) •
            T.σa (-((Units.mk0 x hx)⁻¹ * (Units.mk0 x hx)⁻¹))
              (φ ((((Units.mk0 x hx)⁻¹ : (v.adicCompletion F)ˣ) : v.adicCompletion F) + y))
          else 0) ∂μ.μ) ∂μ.μ := by
  unfold jacquetTrunc
  apply integral_congr_ae
  filter_upwards with y
  rw [localWhitAux_localCoeff_intertwine_bigCell_at L T μ s φ y]

set_option maxHeartbeats 1000000 in
theorem localWhitAux_localCoeff_jacquetTrunc_swap (L : FinLocalCover D H v)
    (T : TorusRep D H v) (A : AddCharData F) (μ : LocHaar v) (s : ℂ)
    (φ : v.adicCompletion F → T.V) (hs : 0 < s.re)
    (hf : IsSection L T s (bigCell L T s φ)) (N : ℕ) :
    jacquetTrunc L A μ N (intertwine L μ (bigCell L T s φ)) =
      ∫ x, ∫ y in ball v (-(N : ℤ)), A.ψ v (-y) •
        bigCell L T s φ (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y))
          ∂μ.μ ∂μ.μ := by
  classical
  let K := v.adicCompletion F
  let B : Set K := ball v (-(N : ℤ))
  let f : L.L → T.V := bigCell L T s φ
  let Hfun : K → T.V := fun y => A.ψ v (-y) • intertwine L μ f
    (L.w * L.n (Multiplicative.ofAdd y))
  let G : K → K → T.V := fun x y => A.ψ v (-y) • f
    (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y))
  obtain ⟨hint, _⟩ := intertwine_isSection L T μ s hs f hf
  rcases hf.2.2 with ⟨m, hm, hK⟩
  let U : Set K := ball v (m : ℤ)
  have hUopen : IsOpen U := by
    change IsOpen {x : K | Valued.v x ≤ WithZero.exp (-(m : ℤ))}
    exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hdeltaO {δ : K} (hδ : δ ∈ U) : δ ∈ v.adicCompletionIntegers F := by
    rw [HeightOneSpectrum.mem_adicCompletionIntegers]
    change Valued.v δ ≤ 1
    change Valued.v δ ≤ WithZero.exp (-(m : ℤ)) at hδ
    calc
      Valued.v δ ≤ WithZero.exp (-(m : ℤ)) := hδ
      _ ≤ 1 := by
        rw [← WithZero.exp_zero]
        exact WithZero.exp_le_exp.mpr (by omega)
  have hpsi {y δ : K} (hδ : δ ∈ U) : A.ψ v (-(y + δ)) = A.ψ v (-y) := by
    have hψ0 : A.ψ v (-δ) = 1 := A.integral v (-δ)
      ((v.adicCompletionIntegers F).neg_mem δ (hdeltaO hδ))
    rw [neg_add, AddChar.map_add_eq_mul, hψ0, mul_one]
  have hshiftG (x y δ : K) (hδ : δ ∈ U) : G x (y + δ) = G x y := by
    have hnδ : L.n (Multiplicative.ofAdd δ) ∈ L.Kc m := L.n_Kc m hm δ hδ
    have hnadd : L.n (Multiplicative.ofAdd (y + δ)) =
        L.n (Multiplicative.ofAdd y) * L.n (Multiplicative.ofAdd δ) := by simp
    have hgrp : L.nbar (Multiplicative.ofAdd x) *
        L.n (Multiplicative.ofAdd y * Multiplicative.ofAdd δ) =
        (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y)) *
          L.n (Multiplicative.ofAdd δ) := by
      rw [map_mul L.n]
      group
    dsimp [G]
    rw [hpsi hδ, hgrp]
    change A.ψ v (-y) • bigCell L T s φ
        ((L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y)) *
          L.n (Multiplicative.ofAdd δ)) =
      A.ψ v (-y) • bigCell L T s φ
        (L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y))
    rw [hK _ _ hnδ]
  have hH_G (y : K) : Hfun y = ∫ x, G x y ∂μ.μ := by
    dsimp [Hfun, G, intertwine]
    calc
      A.ψ v (-y) • ∫ x, f (L.w * L.n (Multiplicative.ofAdd x) *
          (L.w * L.n (Multiplicative.ofAdd y))) ∂μ.μ =
        ∫ x, A.ψ v (-y) • f
          (L.w * L.n (Multiplicative.ofAdd x) * (L.w * L.n (Multiplicative.ofAdd y))) ∂μ.μ := by
            symm
            exact integral_smul _ _
      _ = ∫ x, G x y ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards with x
        have hgrp : L.w * L.n (Multiplicative.ofAdd x) *
            (L.w * L.n (Multiplicative.ofAdd y)) =
            L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y) := by
          calc
            _ = (L.w * L.n (Multiplicative.ofAdd x) * L.w) * L.n (Multiplicative.ofAdd y) := by
              exact (mul_assoc (L.w * L.n (Multiplicative.ofAdd x)) L.w
                (L.n (Multiplicative.ofAdd y))).symm
            _ = _ := by rw [L.w_n_w x]
        rw [hgrp]
  have hHshift (y δ : K) (hδ : δ ∈ U) : Hfun (y + δ) = Hfun y := by
    rw [hH_G (y + δ), hH_G y]
    apply integral_congr_ae
    filter_upwards with x
    exact hshiftG x y δ hδ
  have hBcompact : IsCompact B := localWhitAux_localCoeff_adicCompletion_ball_compact v N
  have hBmeas : MeasurableSet B := hBcompact.isClosed.measurableSet
  have hUmeas (x : K) : IsOpen {y : K | y - x ∈ U} := by
    change IsOpen ((fun y : K => y - x) ⁻¹' U)
    exact hUopen.preimage (by fun_prop)
  let I := {x : K // x ∈ B}
  let C' : I → Set K := fun x => {y | y - x.1 ∈ U}
  have hCopen : ∀ x : I, IsOpen (C' x) := fun x => hUmeas x.1
  have hCover : B ⊆ ⋃ x : I, C' x := by
    intro y hy
    refine Set.mem_iUnion.2 ⟨⟨y, hy⟩, ?_⟩
    have hzero : (0 : K) ∈ U := by
      change Valued.v (0 : K) ≤ WithZero.exp (-(m : ℤ))
      simp
    simpa [C'] using hzero
  obtain ⟨t, htcov⟩ := hBcompact.elim_finite_subcover C' hCopen hCover
  let E : I → Set K := fun i => B ∩ C' i
  have hEm (i : I) : MeasurableSet (E i) := hBmeas.inter (hCopen i).measurableSet
  have hEunion : (⋃ i ∈ t, E i) = B := by
    ext y
    constructor
    · intro hy
      rcases Set.mem_iUnion₂.1 hy with ⟨i, hi, hyE⟩
      exact hyE.1
    · intro hy
      rcases Set.mem_iUnion₂.1 (htcov hy) with ⟨i, hi, hyC⟩
      exact Set.mem_iUnion₂.2 ⟨i, hi, ⟨hy, hyC⟩⟩
  have hB0 : (0 : K) ∈ B := by
    change Valued.v (0 : K) ≤ WithZero.exp (-(-(N : ℤ)))
    rw [Valued.v.map_zero]
    exact bot_le
  have hHconst (i : I) : Set.EqOn Hfun (fun _ => Hfun i.1) (E i) := by
    intro y hy
    have hδ : y - i.1 ∈ U := hy.2
    have hyEq : y = i.1 + (y - i.1) := by abel
    rw [hyEq]
    exact hHshift i.1 (y - i.1) hδ
  have hHint (i : I) (hi : i ∈ t) : IntegrableOn Hfun (E i) μ.μ := by
    have hfinite : μ.μ (E i) ≠ ⊤ := by
      apply ne_of_lt
      exact lt_of_le_of_lt (MeasureTheory.measure_mono (Set.inter_subset_left))
        hBcompact.measure_lt_top
    have hc : IntegrableOn (fun _ : K => Hfun i.1) (E i) μ.μ :=
      MeasureTheory.integrableOn_const hfinite
    exact (MeasureTheory.integrableOn_congr_fun (hHconst i) (hEm i)).2 hc
  have hOuter : ∫ y in B, Hfun y ∂μ.μ =
      ∑ u ∈ t.powerset with u.Nonempty,
        (-1 : ℝ) ^ (u.card + 1) • ∫ y in (⋂ i ∈ u, E i), Hfun y ∂μ.μ := by
    rw [← hEunion]
    exact MeasureTheory.integral_biUnion_eq_sum_powerset
      (fun i hi => hEm i) hHint
  -- Split each finite inclusion-exclusion term through the inner intertwining integral.
  let P : Finset (Finset I) := t.powerset.filter fun u => u.Nonempty
  let Vset : Finset I → Set K := fun u => ⋂ i ∈ u, E i
  let rep (u : Finset I) : I :=
    if hu : u.Nonempty then Classical.choose (Finset.Nonempty.exists_mem hu) else ⟨0, hB0⟩
  have hrep (u : Finset I) (hu : u ∈ P) : rep u ∈ u := by
    have hne : u.Nonempty := (Finset.mem_filter.mp hu).2
    dsimp [rep]
    rw [dif_pos hne]
    exact Classical.choose_spec (Finset.Nonempty.exists_mem hne)
  have hrepT (u : Finset I) (hu : u ∈ P) : rep u ∈ t :=
    (Finset.mem_powerset.mp (Finset.mem_filter.mp hu).1) (hrep u hu)
  have hVmeas (u : Finset I) : MeasurableSet (Vset u) := by
    dsimp [Vset]
    exact u.measurableSet_biInter fun i hi => hEm i
  have hVsub (u : Finset I) (hu : u ∈ P) : Vset u ⊆ E (rep u) := by
    intro y hy
    dsimp [Vset] at hy
    simp only [Set.mem_iInter] at hy
    exact hy (rep u) (hrep u hu)
  have hHset (u : Finset I) (hu : u ∈ P) :
      ∫ y in Vset u, Hfun y ∂μ.μ = μ.μ.real (Vset u) • Hfun (rep u).1 := by
    calc
      _ = ∫ y in Vset u, (fun _ => Hfun (rep u).1) y ∂μ.μ := by
        apply MeasureTheory.setIntegral_congr_fun (hVmeas u)
        intro y hy
        exact hHconst (rep u) (hVsub u hu hy)
      _ = _ := MeasureTheory.setIntegral_const _
  have hGconst (i : I) (x : K) : Set.EqOn (G x) (fun _ => G x i.1) (E i) := by
    intro y hy
    have hδ : y - i.1 ∈ U := hy.2
    have hyEq : y = i.1 + (y - i.1) := by abel
    rw [hyEq]
    exact hshiftG x i.1 (y - i.1) hδ
  have hGset (u : Finset I) (hu : u ∈ P) (x : K) :
      ∫ y in Vset u, G x y ∂μ.μ = μ.μ.real (Vset u) • G x (rep u).1 := by
    calc
      _ = ∫ y in Vset u, (fun _ => G x (rep u).1) y ∂μ.μ := by
        apply MeasureTheory.setIntegral_congr_fun (hVmeas u)
        intro y hy
        exact hGconst (rep u) x (hVsub u hu hy)
      _ = _ := MeasureTheory.setIntegral_const _
  have hGint (y : K) : Integrable (fun x => G x y) μ.μ := by
    have hbase := hint (L.w * L.n (Multiplicative.ofAdd y))
    have hgrp (x : K) : L.w * L.n (Multiplicative.ofAdd x) *
        (L.w * L.n (Multiplicative.ofAdd y)) =
        L.nbar (Multiplicative.ofAdd x) * L.n (Multiplicative.ofAdd y) := by
      calc
        _ = (L.w * L.n (Multiplicative.ofAdd x) * L.w) * L.n (Multiplicative.ofAdd y) := by
          exact (mul_assoc (L.w * L.n (Multiplicative.ofAdd x)) L.w
            (L.n (Multiplicative.ofAdd y))).symm
        _ = _ := by rw [L.w_n_w x]
    have hEq : (fun x => A.ψ v (-y) • f
        (L.w * L.n (Multiplicative.ofAdd x) * (L.w * L.n (Multiplicative.ofAdd y)))) =
        (fun x => G x y) := by
      funext x
      dsimp [G]
      rw [hgrp x]
    exact (hbase.smul (A.ψ v (-y))).congr
      (Filter.Eventually.of_forall fun x => congrFun hEq x)
  have hGintOn (x : K) (i : I) (hi : i ∈ t) : IntegrableOn (G x) (E i) μ.μ := by
    have hfinite : μ.μ (E i) ≠ ⊤ := by
      apply ne_of_lt
      exact lt_of_le_of_lt (MeasureTheory.measure_mono (Set.inter_subset_left))
        hBcompact.measure_lt_top
    have hc : IntegrableOn (fun _ : K => G x i.1) (E i) μ.μ :=
      MeasureTheory.integrableOn_const hfinite
    exact (MeasureTheory.integrableOn_congr_fun (hGconst i x) (hEm i)).2 hc
  have hHset (u : Finset I) (hu : u ∈ P) :
      ∫ y in Vset u, Hfun y ∂μ.μ = μ.μ.real (Vset u) • Hfun (rep u).1 := by
    calc
      _ = ∫ y in Vset u, (fun _ => Hfun (rep u).1) y ∂μ.μ := by
        apply MeasureTheory.setIntegral_congr_fun (hVmeas u)
        intro y hy
        exact hHconst (rep u) (hVsub u hu hy)
      _ = _ := MeasureTheory.setIntegral_const _
  have hterm (u : Finset I) (hu : u ∈ P) :
      (-1 : ℝ) ^ (u.card + 1) • ∫ y in Vset u, Hfun y ∂μ.μ =
        ∫ x, (-1 : ℝ) ^ (u.card + 1) • ∫ y in Vset u, G x y ∂μ.μ ∂μ.μ := by
    have hrepMem : rep u ∈ u := hrep u hu
    have hrepTmem : rep u ∈ t := hrepT u hu
    calc
      _ = (-1 : ℝ) ^ (u.card + 1) •
          (μ.μ.real (Vset u) • ∫ x, G x (rep u).1 ∂μ.μ) := by
        rw [hHset u hu, hH_G (rep u).1]
      _ = (-1 : ℝ) ^ (u.card + 1) •
          ∫ x, μ.μ.real (Vset u) • G x (rep u).1 ∂μ.μ := by
        congr 1
        rw [← integral_smul]
      _ = ∫ x, (-1 : ℝ) ^ (u.card + 1) •
          (μ.μ.real (Vset u) • G x (rep u).1) ∂μ.μ := by
        symm
        exact integral_smul _ _
      _ = ∫ x, (-1 : ℝ) ^ (u.card + 1) •
          ∫ y in Vset u, G x y ∂μ.μ ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards with x
        rw [hGset u hu x]
  have htermInt (u : Finset I) (hu : u ∈ P) :
      Integrable (fun x => (-1 : ℝ) ^ (u.card + 1) • ∫ y in Vset u, G x y ∂μ.μ) μ.μ := by
    have hG := hGint (rep u).1
    have hEq : (fun x => (-1 : ℝ) ^ (u.card + 1) • ∫ y in Vset u, G x y ∂μ.μ) =
        (fun x => ((-1 : ℝ) ^ (u.card + 1) * μ.μ.real (Vset u)) • G x (rep u).1) := by
      funext x
      rw [hGset u hu x, smul_smul]
    exact (hG.smul ((-1 : ℝ) ^ (u.card + 1) * μ.μ.real (Vset u))).congr
      (Filter.Eventually.of_forall fun x => (congrFun hEq x).symm)
  have hsum :
      (∑ u ∈ P, (-1 : ℝ) ^ (u.card + 1) • ∫ y in Vset u, Hfun y ∂μ.μ) =
        ∫ x, ∑ u ∈ P, (-1 : ℝ) ^ (u.card + 1) •
          ∫ y in Vset u, G x y ∂μ.μ ∂μ.μ := by
    calc
      _ = ∑ u ∈ P, ∫ x, (-1 : ℝ) ^ (u.card + 1) •
            ∫ y in Vset u, G x y ∂μ.μ ∂μ.μ := by
        apply Finset.sum_congr rfl
        intro u hu
        exact hterm u hu
      _ = ∫ x, ∑ u ∈ P, (-1 : ℝ) ^ (u.card + 1) •
            ∫ y in Vset u, G x y ∂μ.μ ∂μ.μ := by
        symm
        rw [MeasureTheory.integral_finsetSum]
        intro u hu
        exact htermInt u hu
  have hpoint (x : K) :
      (∑ u ∈ P, (-1 : ℝ) ^ (u.card + 1) • ∫ y in Vset u, G x y ∂μ.μ) =
        ∫ y in B, G x y ∂μ.μ := by
    rw [← hEunion]
    symm
    simpa [P, Vset] using
      (MeasureTheory.integral_biUnion_eq_sum_powerset
        (fun i hi => hEm i) (hGintOn x))
  calc
    jacquetTrunc L A μ N (intertwine L μ f) = ∫ y in B, Hfun y ∂μ.μ := by
      rfl
    _ = ∑ u ∈ P, (-1 : ℝ) ^ (u.card + 1) • ∫ y in Vset u, Hfun y ∂μ.μ := by
      simpa [P, Vset] using hOuter
    _ = ∫ x, ∑ u ∈ P, (-1 : ℝ) ^ (u.card + 1) •
          ∫ y in Vset u, G x y ∂μ.μ ∂μ.μ := hsum
    _ = ∫ x, ∫ y in B, G x y ∂μ.μ ∂μ.μ := by
      apply integral_congr_ae
      filter_upwards with x
      exact hpoint x


end LocalWhit

end ArtinPrimitiveRoots.A1.Theta
