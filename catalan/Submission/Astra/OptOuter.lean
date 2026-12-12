/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.Measure270
namespace Astra.Far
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
set_option maxHeartbeats 1600000
theorem firstW_far_1 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-953609 / 390625 : ℚ), (1114753 / 2000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (11 / 50 : ℚ) (3 / 10 : ℚ) := by
  refine polyNonneg_of_ints (D := (21025000000000000 : ℚ)) (zs := [6057597425383, -62577532461376, 168270466421168]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem firstW_far_2 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-24418439 / 10000000 : ℚ), (5593927 / 10000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (3 / 10 : ℚ) (2 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (841000000000000 : ℚ)) (zs := [4470021255407, 13579476325048, 10533860393323]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem firstW_far_3 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-122096657 / 50000000 : ℚ), (2798079 / 5000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (2 / 5 : ℚ) (3 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [14291678986889, 34635939485694, 21071473328646]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem firstW_far_4 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-244193317 / 100000000 : ℚ), (11192317 / 20000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (3 / 5 : ℚ) (4 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [69999091801229, 76778884460986, 21071474169646]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem firstW_far_5 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-244193313 / 100000000 : ℚ), (2798079 / 5000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (4 / 5 : ℚ) (1 / 1 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [167849450431861, 118921833641278, 21071473328646]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem largeW_far_1 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-122133697 / 50000000 : ℚ), (1119397 / 2000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (1 / 5 : ℚ) (3 / 10 : ℚ) := by
  refine polyNonneg_of_ints (D := (1943122595441000000000000 : ℚ)) (zs := [29221581265719920688382, 56291622754066354327602, 24344327499915813235123]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem largeW_far_2 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-48852457 / 20000000 : ℚ), (2797641 / 5000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (3 / 10 : ℚ) (2 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (1943122595441000000000000 : ℚ)) (zs := [109857531519702088251107, 105003441718358232958848, 24341018362135777212123]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem largeW_far_3 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-244265443 / 100000000 : ℚ), (11192143 / 20000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (2 / 5 : ℚ) (3 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [119600995800098049211039, 153676273870895183366094, 48685104914849755763246]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem largeW_far_4 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-244265737 / 100000000 : ℚ), (11192241 / 20000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (3 / 5 : ℚ) (4 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [321962374585842988340379, 251046102848565988456586, 48685295340864108981246]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

theorem largeW_far_5 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 265 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-244267229 / 100000000 : ℚ), (5596307 / 10000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (4 / 5 : ℚ) (1 / 1 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [621693772775273085778211, 348415968745566106926078, 48686020125592208474246]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring

def First (P : Parameters) (G : ℝ → Prop) (ζ : ℝ) (δ : ℝ → ℝ) (target c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (p m : ℕ) (hpm : p + m = P.n N)
    (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ),
    11/50 * (P.n N:ℝ) ≤ m →
    (∀ i, x i ∈ Ioo (-1 : ℝ) 1) → (∀ i, x i ≠ 0) →
    (∀ j, y j ∈ Ioo (-1 : ℝ) 1) → (∀ j, y j ≠ 0) → (∀ j, G (y j)) →
    (∀ i, s i ∈ Ioo (0 : ℝ) 1) → Function.Injective x → Function.Injective s →
    (-1 < ∑ i : Fin (p + m), paramCaseField P N (Fin.append x y i)) →
    (∏ l, (1 + ζ * s l)) ^ m * markedSheetFree P N hpm x y s ≤
      ((3 / 2 : ℝ) ^ P.n N * (P.n N : ℝ) ^ ((P.n N : ℝ) / 2)) *
        Real.exp (((P.n0 : ℝ) * N) ^ 2 * (-target + Real.log 2 / 2 + ε) + c * N * m -
          N * ∑ j, δ (realCoordinateInv (y j)))

theorem first_fin {P : Parameters} (hP : Admissible P) {ζ : ℝ} (hζ : 0 ≤ ζ)
    {δ : ℝ → ℝ} {G : ℝ → Prop} {target c : ℝ} {ι : Type} [Fintype ι]
    (W : ι → Set ℝ) (γ : ι → ℝ)
    (hcov : ∀ α ∈ Icc (11/50 : ℝ) 1, ∃ i, α ∈ W i) (hWγ : ∀ i, ∀ α ∈ W i, α ≤ γ i)
    (hrec : ∀ i, Nonempty (FirstTrialBoundsEnd P (W i) (colCell P ζ (γ i)) (nodeD P δ) G target c)) :
    First P G ζ δ target ((P.n0 : ℝ) * c) := by
  intro ε hε
  have hall := Filter.eventually_all.mpr
    (fun i : ι => first_cell hP hζ (hWγ i) (hrec i).some hε (by linarith : target - ε / 2 ≤ target))
  filter_upwards [hall, eventually_gt_atTop (0 : ℕ)] with N hN hN0
  intro p m hpm x y s hm hx hx0 hy hy0 hyG hs hxi hsi hcase
  have hn : (0:ℝ) < P.n N := by exact_mod_cast n_pos hP hN0
  obtain ⟨i, hi⟩ := hcov _ ⟨(le_div_iff₀ hn).mpr hm,(frac_mem hP hN0 hpm).2⟩
  exact hN i p m hpm x y s hx hx0 hy hy0 hyG hs hxi hsi hcase hi

theorem firstRaised {P : Parameters} (hP : Admissible P) (hg0 : gC0 P = 6 / 29)
    (hg1 : gC1 P = 47 / 29) {ζ : ℝ} (hζ : 0 ≤ ζ) {δ : ℝ → ℝ} {G : ℝ → Prop} {σ η : ℚ} (hη : 0 < η)
    {κ : ℕ} (A B : Fin κ → ℚ) (hA0 : ∀ k, 0 ≤ A k) (hB1 : ∀ k, B k ≤ 1) (hAB : ∀ k, A k < B k)
    (hcov : ∀ α ∈ Icc (0 : ℝ) 1, ∃ k, (A k : ℝ) ≤ α ∧ α ≤ B k)
    (nC fC rs : Fin κ → QP)
    (hPoly : ∀ k, PolyNonneg (wPq σ η (-16781998/100000000000) (nC k) (fC k) (rs k) (rs k)) (A k) (B k))
    (R : ∀ k, ∀ β ∈ Icc (A k : ℝ) (B k),
      FirstTrialBoundsEnd P ∅ (colCell P ζ β) (nodeD P δ) G ((tQ : ℝ) + 16781998/100000000000) ((c2Q : ℝ) + σ))
    (hN : ∀ k β hβ, (R k β hβ).normCap ≤ evalQ (nC k) β)
    (hF : ∀ k β hβ, (R k β hβ).fieldCap ≤ evalQ (fC k) β)
    (hM : ∀ k β hβ, (R k β hβ).M₁ ≤ evalQ (rs k) β) :
    FreeFirstBoundZ P G ζ δ ((tQ : ℝ) + 16781998/100000000000) ((P.n0 : ℝ) * ((c2Q : ℝ) + σ)) := by
  have hlo := Real.log_two_gt_d9
  choose n hn hcell using fun k => wV_cells (hAB k) hη (hPoly k)
  let ι := Σ k : Fin κ, Fin (n k)
  let lo : ι → ℝ := fun j => (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * (j.2 : ℕ) / n j.1
  let hi : ι → ℝ := fun j => (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * ((j.2 : ℕ) + 1) / n j.1
  have hAB' : ∀ k, (A k : ℝ) < B k := fun k => by exact_mod_cast hAB k
  have hlh : ∀ j : ι, lo j ≤ hi j := fun j => by
    have hnR : (0 : ℝ) < n j.1 := by exact_mod_cast hn j.1
    have : 0 ≤ ((B j.1 : ℝ) - A j.1) / n j.1 := div_nonneg (by linarith [hAB' j.1]) hnR.le
    simp only [lo, hi]
    have e : (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * ((j.2 : ℕ) + 1) / n j.1 =
        ((A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * (j.2 : ℕ) / n j.1) + ((B j.1 : ℝ) - A j.1) / n j.1 := by
      field_simp; ring
    rw [e]; linarith
  have hsub : ∀ j : ι, Icc (lo j) (hi j) ⊆ Icc (A j.1 : ℝ) (B j.1) := fun j =>
    cell_sub j.2.2 (hn j.1) (hAB' j.1).le
  have hhi : ∀ j : ι, hi j ∈ Icc (A j.1 : ℝ) (B j.1) := fun j => hsub j ⟨hlh j, le_rfl⟩
  refine first_of_cells_fintype hP hζ (ι := ι) (fun j => Icc (lo j) (hi j)) hi ?_ (fun j α hα => hα.2) ?_
  · intro α hα
    obtain ⟨k, hk1, hk2⟩ := hcov α hα
    obtain ⟨i, hi', hmem⟩ := cells_cover (hAB' k) (hn k) ⟨hk1, hk2⟩
    exact ⟨⟨k, ⟨i, hi'⟩⟩, hmem⟩
  · intro j
    refine ⟨reWindowFirst (R j.1 (hi j) (hhi j)) (Icc (lo j) (hi j)) ?_⟩
    intro a ha
    have haa := hsub j ha
    have ha0 : 0 ≤ a := le_trans (by exact_mod_cast hA0 j.1) haa.1
    have ha1 : a ≤ 1 := le_trans haa.2 (by exact_mod_cast hB1 j.1)
    have hV := hcell j.1 j.2 j.2.2 a ha
    have hV' : wV (evalQ (nC j.1) (hi j) + 16781998/100000000000) (evalQ (fC j.1) (hi j)) (evalQ (rs j.1) (hi j))
        (evalQ (rs j.1) (hi j)) a ≤ σ * a + 0 := by
      unfold wV at hV ⊢; push_cast at hV; linarith
    have hb := first_budget_of_wV (P := P) hg0 hg1 (ℓ := Real.log 2)
      (by have := Real.log_two_gt_d9; norm_num [loQ] at this ⊢; linarith) hV'
    have h1 := hN j.1 (hi j) (hhi j)
    have h2 := hF j.1 (hi j) (hhi j)
    have h3 := hM j.1 (hi j) (hhi j)
    have e1 : (1 - a) * (R j.1 (hi j) (hhi j)).fieldCap ≤ (1 - a) * evalQ (fC j.1) (hi j) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e2 : a * (R j.1 (hi j) (hhi j)).M₁ ≤ a * evalQ (rs j.1) (hi j) :=
      mul_le_mul_of_nonneg_left h3 ha0
    show (-gC0 P + gC1 P * a - a ^ 2) * Real.log 2 + (R j.1 (hi j) (hhi j)).normCap +
      (1 - a) * (R j.1 (hi j) (hhi j)).fieldCap + a * (R j.1 (hi j) (hhi j)).M₁ ≤ _
    linarith

theorem largeRaised {P : Parameters} (hP : Admissible P) (hg0 : gC0 P = 6 / 29)
    (hg1 : gC1 P = 47 / 29) {ζ : ℝ} (hζ : 0 ≤ ζ) {δ : ℝ → ℝ} {G : ℝ → Prop} {σ η : ℚ} (hη : 0 < η)
    {α₁ : ℝ} (hα₁ : 0 ≤ α₁) {κ : ℕ} (A B : Fin κ → ℚ) (hA0 : ∀ k, α₁ ≤ A k) (hB1 : ∀ k, B k ≤ 1)
    (hAB : ∀ k, A k < B k) (hcov : ∀ α ∈ Icc α₁ 1, ∃ k, (A k : ℝ) ≤ α ∧ α ≤ B k)
    (nC fC rs np : Fin κ → QP)
    (hPoly : ∀ k, PolyNonneg (wPq σ η (-16781998/100000000000) (nC k) (fC k) (rs k) (np k)) (A k) (B k))
    (R : ∀ k, ∀ β ∈ Icc (A k : ℝ) (B k),
      SecondTrialBoundsEnd P ∅ (colCell P ζ β) (nodeD P δ) ((tQ : ℝ) + 16781998/100000000000) (evalQ (rs k) β)
        (evalQ (np k) β - Real.log 2) ((c2Q : ℝ) + σ) G)
    (hN : ∀ k β hβ, (R k β hβ).normCap ≤ evalQ (nC k) β)
    (hF : ∀ k β hβ, (R k β hβ).fieldCap ≤ evalQ (fC k) β) :
    FreeLargeBoundZ P G ζ δ ((tQ : ℝ) + 16781998/100000000000) ((P.n0 : ℝ) * ((c2Q : ℝ) + σ)) α₁ := by
  have hlo := Real.log_two_gt_d9
  choose n hn hcell using fun k => wV_cells (hAB k) hη (hPoly k)
  let ι := Σ k : Fin κ, Fin (n k)
  let lo : ι → ℝ := fun j => (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * (j.2 : ℕ) / n j.1
  let hi : ι → ℝ := fun j => (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * ((j.2 : ℕ) + 1) / n j.1
  have hAB' : ∀ k, (A k : ℝ) < B k := fun k => by exact_mod_cast hAB k
  have hlh : ∀ j : ι, lo j ≤ hi j := fun j => by
    have hnR : (0 : ℝ) < n j.1 := by exact_mod_cast hn j.1
    have : 0 ≤ ((B j.1 : ℝ) - A j.1) / n j.1 := div_nonneg (by linarith [hAB' j.1]) hnR.le
    simp only [lo, hi]
    have e : (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * ((j.2 : ℕ) + 1) / n j.1 =
        ((A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * (j.2 : ℕ) / n j.1) + ((B j.1 : ℝ) - A j.1) / n j.1 := by
      field_simp; ring
    rw [e]; linarith
  have hsub : ∀ j : ι, Icc (lo j) (hi j) ⊆ Icc (A j.1 : ℝ) (B j.1) := fun j =>
    cell_sub j.2.2 (hn j.1) (hAB' j.1).le
  have hhi : ∀ j : ι, hi j ∈ Icc (A j.1 : ℝ) (B j.1) := fun j => hsub j ⟨hlh j, le_rfl⟩
  refine large_of_cells_fintype hP hζ (ι := ι) (fun j => Icc (lo j) (hi j)) hi
    (fun j => evalQ (rs j.1) (hi j)) (fun j => evalQ (np j.1) (hi j) - Real.log 2) ?_
    (fun j α hα => hα.2) ?_
  · intro α hα
    obtain ⟨k, hk1, hk2⟩ := hcov α hα
    obtain ⟨i, hi', hmem⟩ := cells_cover (hAB' k) (hn k) ⟨hk1, hk2⟩
    exact ⟨⟨k, ⟨i, hi'⟩⟩, hmem⟩
  · intro j
    refine ⟨reWindowSecond (R j.1 (hi j) (hhi j)) (Icc (lo j) (hi j)) ?_⟩
    intro a s ha ha0 hs0
    have haa := hsub j ha
    have ha1 : a ≤ 1 := le_trans haa.2 (by exact_mod_cast hB1 j.1)
    have hV := hcell j.1 j.2 j.2.2 a ha
    have hV' : wV (evalQ (nC j.1) (hi j) + 16781998/100000000000) (evalQ (fC j.1) (hi j)) (evalQ (rs j.1) (hi j))
        (evalQ (np j.1) (hi j)) a ≤ σ * a + 0 := by
      unfold wV at hV ⊢; push_cast at hV; linarith
    have hb := oldBound_budget_of_wV (P := P) hg0 hg1 (ℓ := Real.log 2) (β := s) rfl
      (by have := Real.log_two_gt_d9; norm_num [loQ] at this ⊢; linarith) hV'
    have h1 := hN j.1 (hi j) (hhi j)
    have h2 := hF j.1 (hi j) (hhi j)
    have e1 : (1 - a) * (R j.1 (hi j) (hhi j)).fieldCap ≤ (1 - a) * evalQ (fC j.1) (hi j) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    unfold oldBound at hb
    show (-gC0 P + gC1 P * a - a ^ 2 + s - s ^ 2) * Real.log 2 + (R j.1 (hi j) (hhi j)).normCap +
      (1 - a) * (R j.1 (hi j) (hhi j)).fieldCap + (a - s) * evalQ (rs j.1) (hi j) +
        s * (evalQ (np j.1) (hi j) - Real.log 2) ≤ _
    linarith

theorem first_pieces {P : Parameters} (hP : Admissible P) (hg0 : gC0 P = 6 / 29)
    (hg1 : gC1 P = 47 / 29) {ζ : ℝ} (hζ : 0 ≤ ζ) {δ : ℝ → ℝ} {G : ℝ → Prop} {σ η : ℚ} (hη : 0 < η)
    {κ : ℕ} (A B : Fin κ → ℚ) (hA0 : ∀ k, 0 ≤ A k) (hB1 : ∀ k, B k ≤ 1) (hAB : ∀ k, A k < B k)
    (hcov : ∀ α ∈ Icc (11/50 : ℝ) 1, ∃ k, (A k : ℝ) ≤ α ∧ α ≤ B k)
    (nC fC rs : Fin κ → QP)
    (hPoly : ∀ k, PolyNonneg (wPq σ η (-16781998/100000000000) (nC k) (fC k) (rs k) (rs k)) (A k) (B k))
    (R : ∀ k, ∀ β ∈ Icc (A k : ℝ) (B k),
      FirstTrialBoundsEnd P ∅ (colCell P ζ β) (nodeD P δ) G ((tQ : ℝ) + 16781998/100000000000) ((c2Q : ℝ) + σ))
    (hN : ∀ k β hβ, (R k β hβ).normCap ≤ evalQ (nC k) β)
    (hF : ∀ k β hβ, (R k β hβ).fieldCap ≤ evalQ (fC k) β)
    (hM : ∀ k β hβ, (R k β hβ).M₁ ≤ evalQ (rs k) β) :
    First P G ζ δ ((tQ : ℝ) + 16781998/100000000000) ((P.n0 : ℝ) * ((c2Q : ℝ) + σ)) := by
  have hlo := Real.log_two_gt_d9
  choose n hn hcell using fun k => wV_cells (hAB k) hη (hPoly k)
  let ι := Σ k : Fin κ, Fin (n k)
  let lo : ι → ℝ := fun j => (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * (j.2 : ℕ) / n j.1
  let hi : ι → ℝ := fun j => (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * ((j.2 : ℕ) + 1) / n j.1
  have hAB' : ∀ k, (A k : ℝ) < B k := fun k => by exact_mod_cast hAB k
  have hlh : ∀ j : ι, lo j ≤ hi j := fun j => by
    have hnR : (0 : ℝ) < n j.1 := by exact_mod_cast hn j.1
    have : 0 ≤ ((B j.1 : ℝ) - A j.1) / n j.1 := div_nonneg (by linarith [hAB' j.1]) hnR.le
    simp only [lo, hi]
    have e : (A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * ((j.2 : ℕ) + 1) / n j.1 =
        ((A j.1 : ℝ) + ((B j.1 : ℝ) - A j.1) * (j.2 : ℕ) / n j.1) + ((B j.1 : ℝ) - A j.1) / n j.1 := by
      field_simp; ring
    rw [e]; linarith
  have hsub : ∀ j : ι, Icc (lo j) (hi j) ⊆ Icc (A j.1 : ℝ) (B j.1) := fun j =>
    cell_sub j.2.2 (hn j.1) (hAB' j.1).le
  have hhi : ∀ j : ι, hi j ∈ Icc (A j.1 : ℝ) (B j.1) := fun j => hsub j ⟨hlh j, le_rfl⟩
  refine first_fin hP hζ (ι := ι) (fun j => Icc (lo j) (hi j)) hi ?_ (fun j α hα => hα.2) ?_
  · intro α hα
    obtain ⟨k, hk1, hk2⟩ := hcov α hα
    obtain ⟨i, hi', hmem⟩ := cells_cover (hAB' k) (hn k) ⟨hk1, hk2⟩
    exact ⟨⟨k, ⟨i, hi'⟩⟩, hmem⟩
  · intro j
    refine ⟨reWindowFirst (R j.1 (hi j) (hhi j)) (Icc (lo j) (hi j)) ?_⟩
    intro a ha
    have haa := hsub j ha
    have ha0 : 0 ≤ a := le_trans (by exact_mod_cast hA0 j.1) haa.1
    have ha1 : a ≤ 1 := le_trans haa.2 (by exact_mod_cast hB1 j.1)
    have hV := hcell j.1 j.2 j.2.2 a ha
    have hV' : wV (evalQ (nC j.1) (hi j) + 16781998/100000000000) (evalQ (fC j.1) (hi j)) (evalQ (rs j.1) (hi j))
        (evalQ (rs j.1) (hi j)) a ≤ σ * a + 0 := by
      unfold wV at hV ⊢; push_cast at hV; linarith
    have hb := first_budget_of_wV (P := P) hg0 hg1 (ℓ := Real.log 2)
      (by have := Real.log_two_gt_d9; norm_num [loQ] at this ⊢; linarith) hV'
    have h1 := hN j.1 (hi j) (hhi j)
    have h2 := hF j.1 (hi j) (hhi j)
    have h3 := hM j.1 (hi j) (hhi j)
    have e1 : (1 - a) * (R j.1 (hi j) (hhi j)).fieldCap ≤ (1 - a) * evalQ (fC j.1) (hi j) :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    have e2 : a * (R j.1 (hi j) (hhi j)).M₁ ≤ a * evalQ (rs j.1) (hi j) :=
      mul_le_mul_of_nonneg_left h3 ha0
    show (-gC0 P + gC1 P * a - a ^ 2) * Real.log 2 + (R j.1 (hi j) (hhi j)).normCap +
      (1 - a) * (R j.1 (hi j) (hhi j)).fieldCap + a * (R j.1 (hi j) (hhi j)).M₁ ≤ _
    linarith

def idx (i : Fin 5) : Fin 6 := ⟨i.val+1,by omega⟩
def sig : ℚ := 336304/1000000-265/5800
theorem first_cov : ∀ α ∈ Icc (11/50:ℝ) 1, ∃ i : Fin 5, (firstA (idx i):ℝ) ≤ α ∧ α ≤ firstB (idx i) := by
  intro α hα
  refine cover_chain (firstA ∘ idx) (firstB ∘ idx) (by decide) (fun j h => first_chain ⟨j+1,by omega⟩) ?_ ?_
  · simpa [firstA,idx] using hα.1
  · simpa [firstB,idx] using hα.2

theorem first_poly : ∀ i : Fin 5,
    PolyNonneg (wPq sig lC.η (-16781998/100000000000) (firstNC (idx i)) (firstFC (idx i)) (firstRs (idx i)) (firstRs (idx i))) (firstA (idx i)) (firstB (idx i)) := by
  intro i
  fin_cases i
  · simpa [sig, idx, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_far_1
  · simpa [sig, idx, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_far_2
  · simpa [sig, idx, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_far_3
  · simpa [sig, idx, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_far_4
  · simpa [sig, idx, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_far_5
theorem large_cov : ∀ α ∈ Icc (1/5:ℝ) 1, ∃ i : Fin 5, (largeA (idx i):ℝ) ≤ α ∧ α ≤ largeB (idx i) := by
  intro α hα
  refine cover_chain (largeA ∘ idx) (largeB ∘ idx) (by decide) (fun j h => large_chain ⟨j+1,by omega⟩) ?_ ?_
  · simpa [largeA,idx] using hα.1
  · simpa [largeB,idx] using hα.2

theorem large_poly : ∀ i : Fin 5,
    PolyNonneg (wPq sig lC.η (-16781998/100000000000) (largeNC (idx i)) (largeFC (idx i)) (largeRs (idx i)) (largeNp (idx i))) (largeA (idx i)) (largeB (idx i)) := by
  intro i
  fin_cases i
  · simpa [sig, idx, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_far_1
  · simpa [sig, idx, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_far_2
  · simpa [sig, idx, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_far_3
  · simpa [sig, idx, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_far_4
  · simpa [sig, idx, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_far_5

theorem firstSheet : First P58 Gd (3 / 4) δc ((tQ : ℝ) + 16781998/100000000000) ((P58.n0 : ℝ) * ((c2Q : ℝ) + sig)) := by
  apply first_pieces (P := P58) (Shape58.adm (P := P58)) P58_gC0 P58_gC1
    (by norm_num) lC_η_pos (firstA ∘ idx) (firstB ∘ idx) (fun i => first_hA0 (idx i))
    (fun i => first_hB1 (idx i)) (fun i => first_hAB (idx i)) first_cov
    (firstNC ∘ idx) (firstFC ∘ idx) (firstRs ∘ idx) first_poly
    (fun i β hβ =>
      have hb0 : 0 ≤ β := le_trans (by exact_mod_cast first_hA0 (idx i)) hβ.1
      have hb1 : β ≤ 1 := le_trans hβ.2 (by exact_mod_cast first_hB1 (idx i))
      firstRec X1cap hX1 ((tQ : ℝ) + 16781998/100000000000) ((c2Q : ℝ) + sig) (evalQ (firstRs (idx i)) β)
        β (tau1 β) (Y1tot β) (tau1_mem hb0).1 (tau1_mem hb0).2
        (Y1tot_hY hb0 hb1) (first_hM (idx i) β hβ))
    (fun i => first_hN (idx i)) (fun i => first_hF (idx i)) (fun i β hβ => le_rfl)

theorem largeSheet : FreeLargeBoundZ P58 Gd (3 / 4) δc ((tQ : ℝ) + 16781998/100000000000)
      ((P58.n0 : ℝ) * ((c2Q : ℝ) + sig)) (1 / 5 : ℝ) := by
  have ha : ∀ i, (1/5:ℝ) ≤ (largeA (idx i):ℝ) := by intro i; fin_cases i <;> norm_num [largeA,idx]
  apply largeRaised (P := P58) (Shape58.adm (P := P58)) P58_gC0 P58_gC1
    (by norm_num) lC_η_pos (by norm_num) (largeA ∘ idx) (largeB ∘ idx) ha
    (fun i => large_hB1 (idx i)) (fun i => large_hAB (idx i)) large_cov
    (largeNC ∘ idx) (largeFC ∘ idx) (largeRs ∘ idx) (largeNp ∘ idx) large_poly
    (fun i β hβ =>
      secondRec X2cap hX2 ((tQ : ℝ) + 16781998/100000000000) ((c2Q : ℝ) + sig) (evalQ (largeRs (idx i)) β)
        (evalQ (largeNp (idx i)) β - Real.log 2) β 1 (Y2fun β) zero_le_one le_rfl
        (Y2fun_hY (le_trans (large_hA0 (idx i)) hβ.1)
          (le_trans hβ.2 (by exact_mod_cast large_hB1 (idx i))))
        (large_hr (idx i) β hβ) (by linarith [large_hnp (idx i) β hβ]))
    (fun i => large_hN (idx i)) (fun i => large_hF (idx i))
theorem firstW_mid_0 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(67761 / 100000 : ℚ), (-10354269 / 27500000 : ℚ), (4096781 / 48400000 : ℚ)] [(-49767 / 20000 : ℚ), (16973379 / 22000000 : ℚ)] [(1096 / 3125 : ℚ), (223 / 22000 : ℚ)] [(1096 / 3125 : ℚ), (223 / 22000 : ℚ)]) (0 / 1 : ℚ) (11 / 50 : ℚ) := by
  refine polyNonneg_of_ints (D := (21025000000000000 : ℚ)) (zs := [785745922729250, -2087565787568950, 1394007462265083]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem firstW_mid_1 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-953609 / 390625 : ℚ), (1114753 / 2000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (11 / 50 : ℚ) (3 / 10 : ℚ) := by
  refine polyNonneg_of_ints (D := (21025000000000000 : ℚ)) (zs := [92187597425383, -31257532461376, 168270466421168]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem firstW_mid_2 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-24418439 / 10000000 : ℚ), (5593927 / 10000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (3 / 10 : ℚ) (2 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (841000000000000 : ℚ)) (zs := [9168021255407, 15145476325048, 10533860393323]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem firstW_mid_3 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-122096657 / 50000000 : ℚ), (2798079 / 5000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (2 / 5 : ℚ) (3 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [17423678986889, 36201939485694, 21071473328646]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem firstW_mid_4 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-244193317 / 100000000 : ℚ), (11192317 / 20000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (3 / 5 : ℚ) (4 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [74697091801229, 78344884460986, 21071474169646]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem firstW_mid_5 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(598872629 / 1000000000 : ℚ)] [(-244193313 / 100000000 : ℚ), (2798079 / 5000000 : ℚ)] [(7059 / 20000 : ℚ)] [(7059 / 20000 : ℚ)]) (4 / 5 : ℚ) (1 / 1 : ℚ) := by
  refine polyNonneg_of_ints (D := (420500000000000 : ℚ)) (zs := [174113450431861, 120487833641278, 21071473328646]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem largeW_mid_0 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-2992221769 / 1225000000 : ℚ), (5482893 / 9800000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (51 / 500 : ℚ) (1 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (4857806488602500000000000000 : ℚ)) (zs := [2722799858097737132325423, 29981810732501507788634254, 58440483979530556799995323]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem largeW_mid_1 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-122133697 / 50000000 : ℚ), (1119397 / 2000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (1 / 5 : ℚ) (3 / 10 : ℚ) := by
  refine polyNonneg_of_ints (D := (1943122595441000000000000 : ℚ)) (zs := [36458037828051920688382, 59909851035232354327602, 24344327499915813235123]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem largeW_mid_2 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-48852457 / 20000000 : ℚ), (2797641 / 5000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (3 / 10 : ℚ) (2 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (1943122595441000000000000 : ℚ)) (zs := [120712216363200088251107, 108621669999524232958848, 24341018362135777212123]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem largeW_mid_3 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-244265443 / 100000000 : ℚ), (11192143 / 20000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (2 / 5 : ℚ) (3 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [126837452362430049211039, 157294502152061183366094, 48685104914849755763246]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem largeW_mid_4 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-244265737 / 100000000 : ℚ), (11192241 / 20000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (3 / 5 : ℚ) (4 / 5 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [332817059429340988340379, 254664331129731988456586, 48685295340864108981246]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


theorem largeW_mid_5 : PolyNonneg (wPq ((336304 / 1000000 : ℚ) - 157 / 5800) (1 / 10000000 : ℚ) (-16781998/100000000000) [(264475071 / 400000000 : ℚ)] [(-244267229 / 100000000 : ℚ), (5596307 / 10000000 : ℚ)] [(-67 / 2500 : ℚ)] [(233 / 10000 : ℚ)]) (4 / 5 : ℚ) (1 / 1 : ℚ) := by
  refine polyNonneg_of_ints (D := (971561297720500000000000 : ℚ)) (zs := [636166685899937085778211, 352034197026732106926078, 48686020125592208474246]) (f := 8) (by norm_num) (by norm_num) (fun w => ?_) (by decide +kernel)
  simp only [wPq, wVq, loQ, tQ, c2Q, evalQ_addQ, evalQ_smulQ, evalQ_mulQ, evalQ_cons, evalQ_nil, evalZ]
  push_cast
  ring


def midSigma : ℚ := (336304 / 1000000 : ℚ) - 157 / 5800
theorem first_hPoly_mid : ∀ k : Fin 6,
    PolyNonneg (wPq midSigma lC.η (-16781998/100000000000)
      (firstNC k) (firstFC k) (firstRs k) (firstRs k)) (firstA k) (firstB k) := by
  intro k
  fin_cases k
  · simpa [midSigma, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_mid_0
  · simpa [midSigma, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_mid_1
  · simpa [midSigma, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_mid_2
  · simpa [midSigma, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_mid_3
  · simpa [midSigma, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_mid_4
  · simpa [midSigma, lC, firstA, firstB, firstNC, firstFC, firstRs] using firstW_mid_5

theorem firstSheet_mid :
    FreeFirstBoundZ P58 Gd (3 / 4) δc ((tQ : ℝ) + 16781998/100000000000)
      ((P58.n0 : ℝ) * ((c2Q : ℝ) + midSigma)) := by
  apply firstRaised (P := P58) (Shape58.adm (P := P58)) P58_gC0 P58_gC1
    (by norm_num) lC_η_pos firstA firstB first_hA0 first_hB1 first_hAB first_hcov
    firstNC firstFC firstRs first_hPoly_mid
    (fun k β hβ =>
      have hb0 : 0 ≤ β := le_trans (by exact_mod_cast first_hA0 k) hβ.1
      have hb1 : β ≤ 1 := le_trans hβ.2 (by exact_mod_cast first_hB1 k)
      firstRec X1cap hX1 ((tQ : ℝ) + 16781998/100000000000) ((c2Q : ℝ) + midSigma) (evalQ (firstRs k) β)
        β (tau1 β) (Y1tot β) (tau1_mem hb0).1 (tau1_mem hb0).2
        (Y1tot_hY hb0 hb1) (first_hM k β hβ))
    first_hN first_hF (fun k β hβ => le_rfl)

theorem large_hPoly_mid : ∀ k : Fin 6,
    PolyNonneg (wPq midSigma lC.η (-16781998/100000000000)
      (largeNC k) (largeFC k) (largeRs k) (largeNp k)) (largeA k) (largeB k) := by
  intro k
  fin_cases k
  · simpa [midSigma, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_mid_0
  · simpa [midSigma, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_mid_1
  · simpa [midSigma, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_mid_2
  · simpa [midSigma, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_mid_3
  · simpa [midSigma, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_mid_4
  · simpa [midSigma, lC, largeA, largeB, largeNC, largeFC, largeRs, largeNp] using largeW_mid_5

theorem largeSheet_mid :
    FreeLargeBoundZ P58 Gd (3 / 4) δc ((tQ : ℝ) + 16781998/100000000000)
      ((P58.n0 : ℝ) * ((c2Q : ℝ) + midSigma)) (51 / 500 : ℝ) := by
  apply largeRaised (P := P58) (Shape58.adm (P := P58)) P58_gC0 P58_gC1
    (by norm_num) lC_η_pos (by norm_num) largeA largeB large_hA0 large_hB1 large_hAB large_hcov
    largeNC largeFC largeRs largeNp large_hPoly_mid
    (fun k β hβ =>
      secondRec X2cap hX2 ((tQ : ℝ) + 16781998/100000000000) ((c2Q : ℝ) + midSigma) (evalQ (largeRs k) β)
        (evalQ (largeNp k) β - Real.log 2) β 1 (Y2fun β) zero_le_one le_rfl
        (Y2fun_hY (le_trans (large_hA0 k) hβ.1)
          (le_trans hβ.2 (by exact_mod_cast large_hB1 k)))
        (large_hr k β hβ) (by linarith [large_hnp k β hβ]))
    large_hN large_hF


end
#print axioms firstSheet_mid
#print axioms largeSheet_mid
#print axioms firstSheet
#print axioms largeSheet
end Astra.Far
#print axioms Astra.Far.firstSheet
#print axioms Astra.Far.largeSheet
#print axioms Astra.Far.firstSheet_mid
#print axioms Astra.Far.largeSheet_mid
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
