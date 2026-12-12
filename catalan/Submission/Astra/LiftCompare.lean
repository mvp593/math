/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.LiftTilt
namespace Astra.Tri
open Set Filter CatalanMeasure.GenD.Signed.RouteI.TerminalC CatalanMeasure.GenD.Signed.RouteI.T4Instance
  CatalanMeasure.GenD.Signed.RouteI.T4LeafDefs
  CatalanMeasure.GenD.Signed.RouteI.T4LeafAll CatalanMeasure.GenD.Signed.RouteI.ShiftGAsm
  CatalanMeasure.GenD.Signed.RouteI.ShiftGSecond CatalanMeasure.GenD.Signed.RouteI.ShiftGFirst
  CatalanMeasure.GenD CatalanMeasure.GenD.D58 CatalanMeasure.GenD.Signed.RouteI.UnsignedInstance
  CatalanMeasure.GenD.Signed.RouteI CatalanMeasure.GenD.Signed.RouteI.CompletedGas
  CatalanMeasure.GenD.Signed.RouteI.CapFields CatalanMeasure.GenD.Signed.RouteI.CapSourceData
  CatalanMeasure.GenD.Signed.RouteI.Family
  CatalanMeasure.GenD.Signed.PhysicalPick OAI.InternalCatalan CatalanMeasure.GenD.Analytic CatalanMeasure.Parametric

noncomputable section

open Measure270
open CatalanMeasure.GenD.Signed.RouteI.AnchorE2
set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

open Finset MeasureTheory YCell
variable {S : CapSource} {P : Parameters} [Shape58 P]

theorem selected_tilt (ι : Mode) (hS : S.Admissible) (hSeed : FoldSeed S)
    (hcol : ∀ a, ∀ c ∈ S.refCol a, ColCell c)
    {d : ℝ → ℝ} {G : ℝ → Prop} {gasI : ℝ} {anchI : Fin 2 → ℝ}
    (B : S.CapBundle Trunc.exact d G gasI anchI)
    (hang : ∀ σ, B.angCap σ ≤ kappa σ)
    (hgas : gasConst S ≤ gasI)
    (a : Fin 2) {A V : ℕ → ℝ} {fR fC : ℝ → ℝ} {K : ℝ}
    (hA : ∀ k, k ≠ 0 → |A k| ≤ K / k) (hV : ∀ k, k ≠ 0 → |V k| ≤ K / k)
    {τ : ℝ} (hc : 2 * barrierInner A (da ι) + barrierInner V (dv ι) + barrierTrialNormSq (da ι) +
      barrierTrialNormSq (dv ι) / 2 ≤ offset ι τ)
    (hmR : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 →
      anchorRowField (aB S a) A V x = anchorRowField (aB S a) (aT S a) (aV S a) x + fR x)
    (hmC : ∀ s ∈ Ioo (0 : ℝ) 1,
      anchorColumnField (aB S a) V s = anchorColumnField (aB S a) (aV S a) s + fC s)
    (hfR : ∃ Bf, ∀ x ∈ Ioo (-1 : ℝ) 1, |fR x| ≤ Bf)
    (hfC : ∃ Bf, ∀ s ∈ Ioo (0 : ℝ) 1, |fC s| ≤ Bf)
    {r c I γ ζ : ℝ} (hζ : 0 ≤ ζ) (hγ0 : 0 ≤ γ)
    (hrc : ∀ x ∈ CapSource.rowDom, S.freeRow Trunc.exact a x + fR x ≤ r)
    (hcc : ∀ s ∈ Ioo (0 : ℝ) 1, S.colField a s + fC s + γ * Real.log (1 + ζ * s) ≤ c)
    (hI : anchorIntercept (aB S a) A V ≤ I)
    {target cost : ℝ} {W : Set ℝ} (hWγ : ∀ α ∈ W, α ≤ γ)
    (hbud : ∀ α ∈ W, capBudget B (aB S a) (I + adj ι τ α) r c α ≤ -target + Real.log 2 / 2 + cost * α / 58)
    {δ : ℝ → ℝ} (hdδ : ∀ u, d u = δ (realCoordinateInv u) / 58)
    (hG : ∀ y, G y → (0 < y → y ∈ CapSource.ordDom Sign.pos) ∧
      (y < 0 → -y ∈ CapSource.ordDom Sign.neg))
    {Q : ∀ (N p m : ℕ), (Fin p → ℝ) → (Fin m → ℝ) → (Fin p → ℝ) → Prop}
    (hF : ∀ N p m x y s, Q N p m x y s → (∑ i, F (s i)) ≤ threshold ι * p)
    (hQ : ∀ N p m x y s, Q N p m x y s → ((m : ℝ) / (P.n N : ℝ)) ∈ W) :
    SelectedComparisonOnPick P ζ δ target cost G Q := by
  intro ε hε
  have hAp : S.AngCap Trunc.exact Sign.pos (kappa Sign.pos) := fun i hi θ =>
    (B.ang Sign.pos i hi θ).trans (hang _)
  have hAm : S.AngCap Trunc.exact Sign.neg (kappa Sign.neg) := fun i hi θ =>
    (B.ang Sign.neg i hi θ).trans (hang _)
  obtain ⟨C0, hC0, hgm⟩ := gas_master' hS hSeed hAp hAm (η := ε / 8) (by positivity)
  obtain ⟨ν,hν0,hν⟩ := tilt_tangent ι (aB S a) hA hV hc hε
  obtain ⟨Hr0, hHr0⟩ := free_row_bounded hcol hS a
  obtain ⟨Hc0, hHc0⟩ := free_col_bounded hcol hS a
  obtain ⟨Bf, hBf⟩ := hfR
  obtain ⟨Bc, hBc⟩ := hfC
  set Hr : ℝ := Hr0 + Bf with hHrdef
  set Hc : ℝ := Hc0 + Bc + γ * Real.log (1 + ζ) with hHcdef
  have hHr : ∀ x ∈ Ioo (-1 : ℝ) 1, x ≠ 0 →
      S.freeRow Trunc.exact a x + fR x - 3 / 29 * Real.log (1 - x) - 11 / 29 * Real.log |x| ≤ Hr :=
    fun x hx hx0 => by
      have h1 := hHr0 x hx hx0
      have h2 := (le_abs_self (fR x)).trans (hBf x hx)
      rw [hHrdef]
      linarith
  have hHc : ∀ s ∈ Ioo (0 : ℝ) 1,
      S.colField a s + fC s + γ * Real.log (1 + ζ * s) - 3 / 58 * Real.log (1 - s) ≤ Hc :=
    fun s hs => by
      have h1 := hHc0 s hs
      have h2 := (le_abs_self (fC s)).trans (hBc s hs)
      have h3 : Real.log (1 + ζ * s) ≤ Real.log (1 + ζ) :=
        Real.log_le_log (by have := mul_nonneg hζ hs.1.le; linarith)
          (by have := mul_le_mul_of_nonneg_left hs.2.le hζ; linarith)
      have h4 := mul_le_mul_of_nonneg_left h3 hγ0
      rw [hHcdef]
      linarith
  set M := markCap B with hMdef
  have hop : S.OrdCap Trunc.exact Sign.pos d G M := fun s hs hGs =>
    (B.ord Sign.pos s hs hGs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hom : S.OrdCap Trunc.exact Sign.neg d G M := fun s hs hGs =>
    (B.ord Sign.neg s hs hGs).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hnr : S.NearCap Trunc.exact d G M := fun y hy hGy =>
    (B.near y hy hGy).trans (le_max_right _ _)
  set Et : ℝ := |29 / 6 * (Hr - r) + 2 * Real.log 2| +
    |58 / 3 * (Hc - c)| + |markE| + C0 / 2 with hEt
  have hEt0 : 0 ≤ Et := by
    simp only [hEt]
    positivity
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ⌈ν⌉₊,
    eventually_ge_atTop ⌈Et * 2 / ε⌉₊] with N hN1 hNa hNE
  intro p m hpm x y s hx hx0 hy hy0 hyG hs hzi hsi hcase hQc sel _
  have hn58 : ∀ M : ℕ, P.n M = 58 * M := fun M => Shape58.n_eq (P := P) M
  have hpm' : p + m = 58 * N := by rw [← hn58]; exact hpm
  have hN : 0 < N := hN1
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hNr1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  obtain ⟨D, hD⟩ : ∃ D, D + 1 = 53 * N := ⟨53 * N - 1, by omega⟩
  have hn0 : (0 : ℝ) < 58 * (N : ℝ) := by positivity
  have hpmr : (p : ℝ) + m = 58 * (N : ℝ) := by
    have : ((p + m : ℕ) : ℝ) = ((58 * N : ℕ) : ℝ) := by rw [hpm']
    push_cast at this
    exact this
  set α : ℝ := (m : ℝ) / (58 * (N : ℝ)) with hα
  have hm' : (m : ℝ) = 58 * (N : ℝ) * α := by
    rw [hα]
    field_simp
  have hp' : (p : ℝ) = 58 * (N : ℝ) * (1 - α) := by
    rw [mul_sub, mul_one, ← hm']
    linarith
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    rw [hα, div_le_one hn0]
    have : (0 : ℝ) ≤ p := Nat.cast_nonneg _
    linarith
  have hnR : ((P.n N : ℕ) : ℝ) = 58 * (N : ℝ) := by
    rw [hn58]
    push_cast
    ring
  have hαW : α ∈ W := by
    have h := hQ N p m x y s hQc
    rwa [hnR] at h
  have hmγ : (m : ℝ) ≤ 58 * (N : ℝ) * γ := by
    rw [hm']
    exact mul_le_mul_of_nonneg_left (hWγ α hαW) hn0.le
  have hxi : Function.Injective x := by
    intro i j h
    have h2 : Fin.append x y (Fin.castAdd m i) = Fin.append x y (Fin.castAdd m j) := by
      simpa using h
    exact Fin.castAdd_injective _ _ (hzi h2)
  have hz0 : ∀ i : Fin (p + m), Fin.append x y i ≠ 0 := fun i =>
    Fin.addCases (fun j => by simpa using hx0 j) (fun j => by simpa using hy0 j) i
  have hdom : ∀ j, (0 < y j → y j ∈ CapSource.ordDom Sign.pos) ∧
      (y j < 0 → -y j ∈ CapSource.ordDom Sign.neg) := fun j => hG _ (hyG j)
  have hgN : P.g N = 5 * N := Shape58.g_eq (P := P) N
  rw [hgN]
  by_cases hdet : (comparisonLaurent (5 * N) (Fin.append x y) (selectedRows x y sel)).det = 0
  · rw [hdet, abs_zero, mul_zero, mul_zero]
    unfold selectedCap
    positivity
  have hpos := scalar_pos (P := P) hN hx hx0 hy hy0 hs hxi hsi
  have hg := hgm N D (p + m) hN hD hpm' (Fin.append x y) (selectedRows x y sel) hz0 hdet
  have hνa : ν ≤ 58 * (N : ℝ) := by
    have h0 : ν ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNa)
    linarith
  have hple : (p : ℝ) ≤ 58 * (N : ℝ) := by
    have : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    linarith
  have htan := hν (58 * (N : ℝ)) hνa p hple x s hx hs hxi hsi (hF N p m x y s hQc) α hα0 hp'
  have hcfg := config_bound (P := P) hS hcol a (A := A) (V := V) (fR := fR) (fC := fC) (d := d) (G := G)
    (γ := γ) (ζ := ζ) (r := r) (c := c) (M := M) (C0 := C0) (η := ε / 8) (εt := ε / 4 + adj ι τ α)
    (α := α) hN hD hζ hmγ hmR hmC hrc hcc hop hom hnr hHr hHc hp'
    hx hx0 hy hy0 hyG hdom hs hxi hsi sel htan hg
  have hE : 58 * (N : ℝ) * (|29 / 6 * (Hr - r) + 2 * Real.log 2| +
      |58 / 3 * (Hc - c)| + |markE| + C0 / 2) ≤ (58 * (N : ℝ)) ^ 2 * (ε / 2) := by
    have h1 : Et * 2 / ε ≤ (N : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hNE)
    have h2 : Et ≤ (N : ℝ) * (ε / 2) := by
      rw [div_le_iff₀ hε] at h1
      linarith
    have h4 : Et ≤ 58 * (N : ℝ) * (ε / 2) := by
      have : (N : ℝ) * (ε / 2) ≤ 58 * (N : ℝ) * (ε / 2) := by
        have : 0 < (N : ℝ) * (ε / 2) := by positivity
        linarith
      linarith
    calc 58 * (N : ℝ) * Et ≤ 58 * (N : ℝ) * (58 * (N : ℝ) * (ε / 2)) :=
          mul_le_mul_of_nonneg_left h4 hn0.le
      _ = _ := by ring
  rw [show anchorIntercept (aB S a) A V - 3 / 2 * (1 - α - aB S a)^2 * Real.log 2 +
      (ε / 4 + adj ι τ α) = anchorIntercept (aB S a) A V + adj ι τ α -
        3 / 2 * (1 - α - aB S a)^2 * Real.log 2 + ε / 4 by ring] at hcfg
  have hfin := final_arith
    (X := Real.log (selectedScalar P N x y s) +
      Real.log |(comparisonLaurent (5 * N) (Fin.append x y) (selectedRows x y sel)).det| +
      (m : ℝ) * (∑ i, Real.log (1 + ζ * s i)) + ((58 * N : ℕ) : ℝ) * ∑ j, d (y j))
    (L := Real.log 2) (N := (N : ℝ)) (α := α) (p := (p : ℝ)) (m := (m : ℝ))
    (I := anchorIntercept (aB S a) A V + adj ι τ α) (Ic := I + adj ι τ α) (b := aB S a)
    (r := r) (c := c) (M := M)
    (E1 := 29 / 6 * (Hr - r) + 2 * Real.log 2) (E2 := 58 / 3 * (Hc - c))
    (E3 := markE) (C0 := C0) (η := ε / 8) (εt := ε / 4) (κ := kappa Sign.pos)
    (κm := kappa Sign.neg) (cm := cM S) (Ep := planarEnergy (qP S))
    (Em := planarEnergy (qM S)) (Tau := tauInt S) (Gas := gasConst S) (Gc := B.gasICap)
    (target := target) (cost := cost) (ε := ε)
    hNr (Real.log_nonneg (by norm_num)) hp' hm' hα0 hα1 hcfg (add_le_add_left hI _) rfl
    (hgas.trans B.gasI_le) (hbud α hαW) hE rfl rfl
  -- back to the product
  have hZpos : 0 < (∏ l, (1 + ζ * s l)) ^ m :=
    pow_pos (prod_pos fun i _ => by have := mul_nonneg hζ (hs i).1.le; linarith) _
  have hZlog : Real.log ((∏ l, (1 + ζ * s l)) ^ m) = (m : ℝ) * ∑ i, Real.log (1 + ζ * s i) := by
    rw [Real.log_pow, Real.log_prod (fun i _ => by
      have := mul_nonneg hζ (hs i).1.le; exact (by linarith : (1 + ζ * s i) ≠ 0))]
  have habs : 0 < |(comparisonLaurent (5 * N) (Fin.append x y) (selectedRows x y sel)).det| :=
    abs_pos.mpr hdet
  have hprefix : (1 : ℝ) ≤ (1 + 10 * Real.exp 12 * (P.n N : ℝ)) ^ P.n N :=
    one_le_pow₀ (by
      have : 0 ≤ 10 * Real.exp 12 * (P.n N : ℝ) := by positivity
      linarith)
  have hcast : ((P.n0 : ℝ) * N) = 58 * (N : ℝ) := by rw [Shape58.n0_eq (P := P)]; norm_num
  have hE' : ((58 * N : ℕ) : ℝ) * ∑ j, d (y j) = (N : ℝ) * ∑ j, δ (realCoordinateInv (y j)) := by
    simp only [hdδ, ← Finset.sum_div]
    push_cast
    ring
  unfold selectedCap
  rw [hcast, ← hE']
  calc (∏ l, (1 + ζ * s l)) ^ m * (selectedScalar P N x y s *
        |(comparisonLaurent (5 * N) (Fin.append x y) (selectedRows x y sel)).det|) =
      Real.exp (Real.log ((∏ l, (1 + ζ * s l)) ^ m) + Real.log (selectedScalar P N x y s) +
        Real.log |(comparisonLaurent (5 * N) (Fin.append x y) (selectedRows x y sel)).det|) := by
        rw [Real.exp_add, Real.exp_add, Real.exp_log hZpos, Real.exp_log hpos,
          Real.exp_log habs, mul_assoc]
    _ ≤ Real.exp ((58 * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) + cost * N * m -
          ((58 * N : ℕ) : ℝ) * ∑ j, d (y j)) :=
        Real.exp_le_exp.mpr (by rw [hZlog]; linarith only [hfin])
    _ = 1 * Real.exp ((58 * (N : ℝ)) ^ 2 * (-target + Real.log 2 / 2 + ε) + cost * N * m -
          ((58 * N : ℕ) : ℝ) * ∑ j, d (y j)) := (one_mul _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hprefix (Real.exp_pos _).le

#print axioms selected_tilt

end
end Astra.Tri
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
