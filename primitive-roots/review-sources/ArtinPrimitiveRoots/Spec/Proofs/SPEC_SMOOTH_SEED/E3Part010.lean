import ArtinPrimitiveRoots.Spec.Proofs.SPEC_SMOOTH_SEED.E3Part009

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction Topology Pointwise
open Classical

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.spec_seed_p

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem seedAux_eisTerm_partialLap (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (σ : SL(2,F)) (s : ℂ) (hs : 1 / 2 < s.re)
    (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ)
    (z : ArtinPrimitiveRoots.A1.Spec.X F) (w : InfinitePlace F) :
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
      (fun x => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s x q) z =
      (1 - 4 * s ^ 2) * ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s z q := by
  let γ : SL(2,𝓞 F) := (q.out : Γ)
  let b : SL(2,F) := σ⁻¹ * ArtinPrimitiveRoots.A1.Spec.toSLF F γ
  let a : ℂ := 1 + 2 * s
  have ha : 2 < a.re := by
    dsimp [a]
    simp
    linarith
  have hact (x : ArtinPrimitiveRoots.A1.Spec.X F) :
      σ⁻¹ • ((γ : SL(2,𝓞 F)) • x) = b • x := by
    change σ⁻¹ • (ArtinPrimitiveRoots.A1.Spec.toSLF F γ • x) = b • x
    simpa [b] using
      (smul_smul σ⁻¹ (ArtinPrimitiveRoots.A1.Spec.toSLF F γ) x)
  have hterm (x : ArtinPrimitiveRoots.A1.Spec.X F) :
      ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s x q =
        ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x) : ℝ) : ℂ) ^ a := by
    simp only [ArtinPrimitiveRoots.A1.Spec.eisTerm]
    rw [hact x]
  have hcoef : a * (2 - a) = 1 - 4 * s ^ 2 := by
    dsimp [a]
    ring
  calc
    ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s x q) z =
      ArtinPrimitiveRoots.A1.Spec.partialLap F w
        (fun x => ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x) : ℝ) : ℂ) ^ a) z := by
          rw [show (fun x => ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s x q) =
            (fun x => ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • x) : ℝ) : ℂ) ^ a) from by
              funext x
              exact hterm x]
    _ = a * (2 - a) *
        ((ArtinPrimitiveRoots.A1.Spec.normHeight F (b • z) : ℝ) : ℂ) ^ a :=
          seedAux_partialLap_cpow_normHeight_action b a ha z w
    _ = (1 - 4 * s ^ 2) * ArtinPrimitiveRoots.A1.Spec.eisTerm F Γ σ s z q := by
      rw [hcoef, ← hterm z]

set_option maxHeartbeats 1000000 in
theorem seedAux_localizedSeries_coordinateLap_tsum
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (σ : SL(2,F)) (s : ℂ)
    (hs : 1 / 2 < s.re) (p : seedAux_PosCoord (F := F)) (w : InfinitePlace F) :
    seedAux_coordinateLap (seedAux_localizedSeries Γ σ s p) p.1 w =
      ∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
        seedAux_coordinateLap (fun x => seedAux_rowScalar Γ σ s q *
          seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p)
            (seedAux_normalizedRows Γ σ q) x) p.1 w := by
  classical
  let f : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ →
      ArtinPrimitiveRoots.A1.Spec.Coord F → ℂ := fun q x =>
    seedAux_rowScalar Γ σ s q * seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p)
      (seedAux_normalizedRows Γ σ q) x
  have hterms : ∀ q, ContDiff ℝ (2 : ℕ∞ω) (f q) := by
    intro q
    apply contDiff_iff_contDiffAt.mpr
    intro x
    rcases seedAux_localized_family_data Γ σ s p with ⟨hF, _⟩
    let u := seedAux_normalizedRows Γ σ q
    have hu : u ∈ seedAux_rowUnitSet (F := F) := seedAux_normalizedRows_mem Γ σ q
    have hcut : ContDiffAt ℝ ∞
        (fun y => seedAux_cutoffFamily s (seedAux_localHeightFloor p) (seedAux_localPsi p) u y) x := by
      have hpair : ContDiffAt ℝ ∞ (fun y : ArtinPrimitiveRoots.A1.Spec.Coord F => (u,y)) x :=
        contDiffAt_const.prodMk contDiffAt_id
      exact (hF u hu x).comp x hpair
    have hterm : ContDiffAt ℝ ∞ (f q) x := by
      dsimp [f, u]
      exact contDiffAt_const.mul hcut
    exact hterm.of_le (by norm_num : (2 : ℕ∞ω) ≤ ∞)
  have hConst (k : ℕ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ q x,
        ‖iteratedFDeriv ℝ k (f q) x‖ ≤ C * ‖seedAux_rowScalar Γ σ s q‖ := by
    obtain ⟨C, hC, hbound⟩ := seedAux_localizedDerivativeConstant Γ σ s hs p k
    refine ⟨C, hC, ?_⟩
    intro q x
    simpa [f] using hbound q x
  choose C hC hBound using hConst
  let v (k : ℕ) (q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ) : ℝ :=
    C k * ‖seedAux_rowScalar Γ σ s q‖
  have hv (k : ℕ) (hk : (k : ℕ∞) ≤ (2 : ℕ∞)) : Summable (v k) := by
    exact (seedAux_rowScalar_summable Γ σ s hs).mul_left (C k)
  have h'f : ∀ (k : ℕ) q x, (k : ℕ∞) ≤ (2 : ℕ∞) →
      ‖iteratedFDeriv ℝ k (f q) x‖ ≤ v k q := by
    intro k q x hk
    simpa [v] using hBound k q x
  have hderiv1 := iteratedFDeriv_tsum (f := f) (N := (2 : ℕ∞))
    hterms hv h'f (k := 1) (by norm_num)
  have hderiv2 := iteratedFDeriv_tsum (f := f) (N := (2 : ℕ∞))
    hterms hv h'f (k := 2) (by norm_num)
  have hderiv1' :
      iteratedFDeriv ℝ 1 (seedAux_localizedSeries Γ σ s p) =
        fun x => ∑' q, iteratedFDeriv ℝ 1 (f q) x := by
    change iteratedFDeriv ℝ 1 (fun x => ∑' q, f q x) =
      fun x => ∑' q, iteratedFDeriv ℝ 1 (f q) x
    exact hderiv1
  have hderiv2' :
      iteratedFDeriv ℝ 2 (seedAux_localizedSeries Γ σ s p) =
        fun x => ∑' q, iteratedFDeriv ℝ 2 (f q) x := by
    change iteratedFDeriv ℝ 2 (fun x => ∑' q, f q x) =
      fun x => ∑' q, iteratedFDeriv ℝ 2 (f q) x
    exact hderiv2
  let e0 := ArtinPrimitiveRoots.A1.Spec.placeDirection F w 0
  let e1 := ArtinPrimitiveRoots.A1.Spec.placeDirection F w 1
  let e2 := ArtinPrimitiveRoots.A1.Spec.placeDirection F w 2
  let d1 : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℂ := fun q =>
    fderiv ℝ (f q) p.1 e2
  let d20 : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℂ := fun q =>
    iteratedFDeriv ℝ 2 (f q) p.1 ![e0,e0]
  let d21 : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℂ := fun q =>
    iteratedFDeriv ℝ 2 (f q) p.1 ![e1,e1]
  let d22 : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ → ℂ := fun q =>
    iteratedFDeriv ℝ 2 (f q) p.1 ![e2,e2]
  have hDsum (k : ℕ) (hk : k ≤ 2) :
      Summable (fun q => iteratedFDeriv ℝ k (f q) p.1) := by
    letI : CompleteSpace
        (ContinuousMultilinearMap ℝ (fun _ : Fin k => ArtinPrimitiveRoots.A1.Spec.Coord F) ℂ) := by
      let w₀ : InfinitePlace F := Classical.choice (inferInstance : Nonempty (InfinitePlace F))
      have hm : ∀ i : Fin k,
          (fun _ : InfinitePlace F => ((1 : ℂ), (0 : ℝ))) ≠
            (0 : ArtinPrimitiveRoots.A1.Spec.Coord F) := by
        intro i hi
        have hval := congrFun hi w₀
        norm_num at hval
      exact (SeparatingDual.completeSpace_continuousMultilinearMap_iff ℝ ℂ
        (m := fun _ : Fin k => fun _ : InfinitePlace F => ((1 : ℂ), (0 : ℝ))) hm).2
        inferInstance
    apply Summable.of_norm_bounded
      ((seedAux_rowScalar_summable Γ σ s hs).mul_left (C k))
    intro q
    exact hBound k q p.1
  have hfirst : fderiv ℝ (seedAux_localizedSeries Γ σ s p) p.1 e2 = ∑' q, d1 q := by
    have hMid := congrArg (fun D => D ![e2]) (congrFun hderiv1' p.1)
    have hmap := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 =>
      ArtinPrimitiveRoots.A1.Spec.Coord F) ℂ ![e2]).map_tsum
        (hDsum 1 (by norm_num))
    calc
      fderiv ℝ (seedAux_localizedSeries Γ σ s p) p.1 e2 =
          iteratedFDeriv ℝ 1 (seedAux_localizedSeries Γ σ s p) p.1 ![e2] := by
            simp [iteratedFDeriv_one_apply]
      _ = (∑' q, iteratedFDeriv ℝ 1 (f q) p.1) ![e2] := hMid
      _ = ∑' q, iteratedFDeriv ℝ 1 (f q) p.1 ![e2] := by
            simpa [ContinuousMultilinearMap.apply_apply] using hmap
      _ = ∑' q, d1 q := by simp [d1, iteratedFDeriv_one_apply]
  have hsecond0 :
      iteratedFDeriv ℝ 2 (seedAux_localizedSeries Γ σ s p) p.1 ![e0,e0] = ∑' q, d20 q := by
    have hMid := congrArg (fun D => D ![e0,e0]) (congrFun hderiv2' p.1)
    have hmap := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 =>
      ArtinPrimitiveRoots.A1.Spec.Coord F) ℂ ![e0,e0]).map_tsum
        (hDsum 2 (by norm_num))
    calc
      _ = (∑' q, iteratedFDeriv ℝ 2 (f q) p.1) ![e0,e0] := hMid
      _ = ∑' q, iteratedFDeriv ℝ 2 (f q) p.1 ![e0,e0] := by
            simpa [ContinuousMultilinearMap.apply_apply] using hmap
      _ = ∑' q, d20 q := by simp [d20]
  have hsecond1 :
      iteratedFDeriv ℝ 2 (seedAux_localizedSeries Γ σ s p) p.1 ![e1,e1] = ∑' q, d21 q := by
    have hMid := congrArg (fun D => D ![e1,e1]) (congrFun hderiv2' p.1)
    have hmap := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 =>
      ArtinPrimitiveRoots.A1.Spec.Coord F) ℂ ![e1,e1]).map_tsum
        (hDsum 2 (by norm_num))
    calc
      _ = (∑' q, iteratedFDeriv ℝ 2 (f q) p.1) ![e1,e1] := hMid
      _ = ∑' q, iteratedFDeriv ℝ 2 (f q) p.1 ![e1,e1] := by
            simpa [ContinuousMultilinearMap.apply_apply] using hmap
      _ = ∑' q, d21 q := by simp [d21]
  have hsecond2 :
      iteratedFDeriv ℝ 2 (seedAux_localizedSeries Γ σ s p) p.1 ![e2,e2] = ∑' q, d22 q := by
    have hMid := congrArg (fun D => D ![e2,e2]) (congrFun hderiv2' p.1)
    have hmap := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 =>
      ArtinPrimitiveRoots.A1.Spec.Coord F) ℂ ![e2,e2]).map_tsum
        (hDsum 2 (by norm_num))
    calc
      _ = (∑' q, iteratedFDeriv ℝ 2 (f q) p.1) ![e2,e2] := hMid
      _ = ∑' q, iteratedFDeriv ℝ 2 (f q) p.1 ![e2,e2] := by
            simpa [ContinuousMultilinearMap.apply_apply] using hmap
      _ = ∑' q, d22 q := by simp [d22]
  have hfirstExp :
      fderiv ℝ (fun x => ∑' q, f q x) p.1 e2 = ∑' q, d1 q := by
    change fderiv ℝ (seedAux_localizedSeries Γ σ s p) p.1 e2 = ∑' q, d1 q
    exact hfirst
  have hsecond0Exp :
      iteratedFDeriv ℝ 2 (fun x => ∑' q, f q x) p.1 ![e0,e0] = ∑' q, d20 q := by
    change iteratedFDeriv ℝ 2 (seedAux_localizedSeries Γ σ s p) p.1 ![e0,e0] = ∑' q, d20 q
    exact hsecond0
  have hsecond1Exp :
      iteratedFDeriv ℝ 2 (fun x => ∑' q, f q x) p.1 ![e1,e1] = ∑' q, d21 q := by
    change iteratedFDeriv ℝ 2 (seedAux_localizedSeries Γ σ s p) p.1 ![e1,e1] = ∑' q, d21 q
    exact hsecond1
  have hsecond2Exp :
      iteratedFDeriv ℝ 2 (fun x => ∑' q, f q x) p.1 ![e2,e2] = ∑' q, d22 q := by
    change iteratedFDeriv ℝ 2 (seedAux_localizedSeries Γ σ s p) p.1 ![e2,e2] = ∑' q, d22 q
    exact hsecond2
  have hEvalSummable (k : ℕ) (hk : k ≤ 2) (u : Fin k → ArtinPrimitiveRoots.A1.Spec.Coord F) :
      Summable (fun q => iteratedFDeriv ℝ k (f q) p.1 u) := by
    let V : ℝ := ∏ i : Fin k, ‖u i‖
    have hV : 0 ≤ V := by
      dsimp [V]
      exact Finset.prod_nonneg fun i hi => norm_nonneg _
    apply Summable.of_norm_bounded
      ((seedAux_rowScalar_summable Γ σ s hs).mul_left (C k * V))
    intro q
    let D := iteratedFDeriv ℝ k (f q) p.1
    have hEval : ‖D u‖ ≤ ‖D‖ * V := by
      simpa [D, V] using D.le_opNorm u
    calc
      ‖iteratedFDeriv ℝ k (f q) p.1 u‖ ≤ ‖D‖ * V := by simpa [D] using hEval
      _ ≤ (C k * ‖seedAux_rowScalar Γ σ s q‖) * V :=
        mul_le_mul_of_nonneg_right (hBound k q p.1) hV
      _ = (C k * V) * ‖seedAux_rowScalar Γ σ s q‖ := by ring
  have hs1 : Summable d1 := by
    simpa [d1, iteratedFDeriv_one_apply] using
      hEvalSummable 1 (by norm_num) ![e2]
  have hs20 : Summable d20 := by simpa [d20] using hEvalSummable 2 (by norm_num) ![e0,e0]
  have hs21 : Summable d21 := by simpa [d21] using hEvalSummable 2 (by norm_num) ![e1,e1]
  have hs22 : Summable d22 := by simpa [d22] using hEvalSummable 2 (by norm_num) ![e2,e2]
  have hs2 : Summable (fun q => d20 q + d21 q + d22 q) := (hs20.add hs21).add hs22
  have hsum2 :
      (∑' q, d20 q) + (∑' q, d21 q) + (∑' q, d22 q) =
        ∑' q : ArtinPrimitiveRoots.A1.Spec.CuspCosets F Γ σ,
          (d20 q + d21 q + d22 q) := by
    rw [← hs20.tsum_add hs21, ← (hs20.add hs21).tsum_add hs22]
  have hs1sm : Summable (fun q => (p.1 w).2 • d1 q) := hs1.const_smul (p.1 w).2
  have hs2sm : Summable (fun q => (p.1 w).2 ^ 2 • (d20 q + d21 q + d22 q)) :=
    hs2.const_smul ((p.1 w).2 ^ 2)
  calc
    seedAux_coordinateLap (fun x => ∑' q, f q x) p.1 w =
    (p.1 w).2 • (∑' q, d1 q) -
          (p.1 w).2 ^ 2 • ((∑' q, d20 q) + (∑' q, d21 q) + (∑' q, d22 q)) := by
      unfold seedAux_coordinateLap
      rw [hfirstExp, hsecond0Exp, hsecond1Exp, hsecond2Exp]
    _ = (∑' q, (p.1 w).2 • d1 q) -
          ∑' q, (p.1 w).2 ^ 2 • (d20 q + d21 q + d22 q) := by
      rw [← hs1.tsum_const_smul (p.1 w).2, hsum2,
        ← hs2.tsum_const_smul ((p.1 w).2 ^ 2)]
    _ = ∑' q, ((p.1 w).2 • d1 q -
        (p.1 w).2 ^ 2 • (d20 q + d21 q + d22 q)) :=
      (hs1sm.tsum_sub hs2sm).symm
    _ = ∑' q, seedAux_coordinateLap (f q) p.1 w := by
      apply tsum_congr
      intro q
      rfl



end ArtinPrimitiveRoots.Proofs.spec_seed_p
