import Artin.MarkedSource
import ArtinPrimitiveRoots.TypeII.Marked
import ArtinPrimitiveRoots.TypeII.MarkedTransfer
import ArtinPrimitiveRoots.TypeII.Proofs.R_TYPEII.FamilyUniformization
import MarkedDefinitionsBridge

open ArtinPrimitiveRoots.TypeII

namespace PrimitiveRootPrimes

/-- Data selected at one scale in the proof of the uniform marked estimate. -/
private structure MarkedSourceSelection (J : Type) where
  index : J
  lo : ℕ
  hi : ℕ
  secondInterval : Finset ℕ
  beta : ℕ → ℂ
  selector : ℕ → ℂ

private noncomputable def selectedSourceScore
    {K : ℕ} {J : Type} (b : Artin.MarkedSource.Bands K)
    (q D : ℝ) (Hm Hn : ℝ → J → ℝ)
    (alpha : ℝ → J → ℕ → ℂ) (x : ℝ) :
    Option (MarkedSourceSelection J) → ℝ
  | none => 0
  | some d =>
      ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
        d.secondInterval (alpha x d.index) d.beta
        (fun h => d.selector h *
          (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ /
        ((Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D))

/-- Xu's increasing-sequence argument uniformizes the normalized score over
all complete source selections, provided each total selection has its own
eventual score bound. -/
theorem uniformizeSelectedSourceScore
    {K : ℕ} {J : Type} (T : ℝ)
    (b : Artin.MarkedSource.Bands K) (q D : ℝ)
    (Hm Hn : ℝ → J → ℝ) (alpha : ℝ → J → ℕ → ℂ)
    (Good : ℝ → Option (MarkedSourceSelection J) → Prop)
    (hdefault : ∀ x, T ≤ x → Good x none)
    (hselection : ∀ f : ℝ → Option (MarkedSourceSelection J),
      (∀ x, T ≤ x → Good x (f x)) →
      ∃ C x₀ : ℝ, 0 < C ∧ T ≤ x₀ ∧
        ∀ x, x₀ ≤ x →
          selectedSourceScore b q D Hm Hn alpha x (f x) ≤ C) :
    ∃ C x₀ : ℝ, 0 < C ∧ T ≤ x₀ ∧
      ∀ x, x₀ ≤ x → ∀ d : Option (MarkedSourceSelection J),
        Good x d → selectedSourceScore b q D Hm Hn alpha x d ≤ C := by
  exact ArtinPrimitiveRoots.Proofs.r_typeii_p.familyUniformization
    (Option (MarkedSourceSelection J)) Good
    (selectedSourceScore b q D Hm Hn alpha) (fun _ => none) T hdefault hselection

private def MarkedSourceSelectionGood
    {C c₁ c₂ δ' : ℝ} {J : Type}
    (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (alpha : ℝ → J → ℕ → ℂ) (x : ℝ)
    (d : MarkedSourceSelection J) : Prop :=
  active x d.index ∧
  1 ≤ Hm x d.index ∧ 1 ≤ Hn x d.index ∧
  Real.rpow x δ' ≤ Hm x d.index ∧ Real.rpow x δ' ≤ Hn x d.index ∧
  c₁ * x ≤ Hm x d.index * Hn x d.index ∧
  Hm x d.index * Hn x d.index ≤ c₂ * x ∧
  Hm x d.index ≤ d.lo ∧ (d.hi : ℝ) ≤ 2 * Hm x d.index ∧
  (∀ n ∈ Finset.Icc d.lo d.hi,
    ‖alpha x d.index n‖ ≤ (Real.log x) ^ C ∧
      (alpha x d.index n ≠ 0 →
        Artin.MarkedCriterion.IsRough (Artin.MarkedSource.W x) n))

private theorem exists_markedSourceSelection_of_interval
    {J : Type} {H : ℝ} (j : J) (s t : Finset ℕ)
    (beta F : ℕ → ℂ) (hS : Artin.MarkedSource.IntervalInDyad H s) :
    ∃ d : MarkedSourceSelection J,
      d.index = j ∧ s = Finset.Icc d.lo d.hi ∧
        H ≤ d.lo ∧ (d.hi : ℝ) ≤ 2 * H ∧
        d.secondInterval = t ∧ d.beta = beta ∧ d.selector = F := by
  obtain ⟨lo, hi, hs, hlo, hhi⟩ := hS
  refine ⟨⟨j, lo, hi, t, beta, F⟩, rfl, ?_, hlo, hhi, rfl, rfl, rfl⟩
  simp [hs]

private def MarkedSourceSelectionCompleteGood
    {C c₁ c₂ δ' : ℝ} {J : Type} {K : ℕ}
    (b : Artin.MarkedSource.Bands K) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (x : ℝ) (d : MarkedSourceSelection J) : Prop :=
  MarkedSourceSelectionGood (C := C) (c₁ := c₁) (c₂ := c₂)
    (δ' := δ') Hm Hn active alpha x d ∧
  Artin.MarkedSource.InDyad (Hn x d.index) d.secondInterval ∧
  Artin.MarkedSource.CoefficientOn x C d.secondInterval d.beta ∧
  Artin.MarkedSource.InvariantSelector b x d.selector

/-- The source scale-product lower bound makes the normalized score a valid
measure of the Xu estimate once the pointwise bilinear bound is known. -/
theorem selectedSourceScore_le_of_sourceBound
    {K : ℕ} {J : Type} {C c₁ c₂ δ' D q : ℝ}
    (b : Artin.MarkedSource.Bands K) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (x : ℝ) (d : MarkedSourceSelection J)
    (hc₁ : 0 < c₁) (hx : 2 ≤ x) (hgood :
      MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
        (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d)
    (C' : ℝ)
    (hsource : ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
        d.secondInterval (alpha x d.index) d.beta
        (fun h => d.selector h *
          (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
      C' * (Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D)) :
    selectedSourceScore b q D Hm Hn alpha x (some d) ≤ C' := by
  classical
  change ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
      d.secondInterval (alpha x d.index) d.beta
      (fun h => d.selector h *
        (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ /
      ((Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D)) ≤ C'
  rcases hgood with ⟨hfirst, _, _, _⟩
  rcases hfirst with ⟨_, _, _, _, _, hprodlo, _, _, _, _⟩
  have hxpos : 0 < x := by linarith
  have hprod : 0 < Hm x d.index * Hn x d.index :=
    (mul_pos hc₁ hxpos).trans_le hprodlo
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hrpow : 0 < Real.rpow (Real.log x) (-D) := Real.rpow_pos_of_pos hlog _
  have hden : 0 < (Hm x d.index * Hn x d.index) *
      Real.rpow (Real.log x) (-D) := mul_pos hprod hrpow
  apply (div_le_iff₀ hden).2
  calc
    ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
        d.secondInterval (alpha x d.index) d.beta
        (fun h => d.selector h *
          (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
        C' * (Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D) := hsource
    _ = C' * ((Hm x d.index * Hn x d.index) *
        Real.rpow (Real.log x) (-D)) := by ring

/-- Undo score normalization at a good selected datum. -/
theorem selectedSourceScore_to_sourceBound
    {K : ℕ} {J : Type} {C c₁ c₂ δ' D q : ℝ}
    (b : Artin.MarkedSource.Bands K) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (x : ℝ) (d : MarkedSourceSelection J) (hc₁ : 0 < c₁)
    (hx : 2 ≤ x)
    (hgood : MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
      (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d)
    (E : ℝ)
    (hscore : selectedSourceScore b q D Hm Hn alpha x (some d) ≤ E) :
    ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
      d.secondInterval (alpha x d.index) d.beta
      (fun h => d.selector h *
        (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
      E * (Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D) := by
  classical
  change ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
      d.secondInterval (alpha x d.index) d.beta
      (fun h => d.selector h *
        (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ /
      ((Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D)) ≤ E at hscore
  rcases hgood with ⟨hfirst, _, _, _⟩
  rcases hfirst with ⟨_, _, _, _, _, hprodlo, _, _, _, _⟩
  have hxpos : 0 < x := by linarith
  have hprod : 0 < Hm x d.index * Hn x d.index :=
    (mul_pos hc₁ hxpos).trans_le hprodlo
  have hlog : 0 < Real.log x := Real.log_pos (by linarith)
  have hrpow : 0 < Real.rpow (Real.log x) (-D) := Real.rpow_pos_of_pos hlog _
  have hden : 0 < (Hm x d.index * Hn x d.index) *
      Real.rpow (Real.log x) (-D) := mul_pos hprod hrpow
  have hmul := (div_le_iff₀ hden).mp hscore
  calc
    ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
        d.secondInterval (alpha x d.index) d.beta
        (fun h => d.selector h *
          (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
        E * ((Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D)) := hmul
    _ = E * (Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D) := by ring

private theorem markedSourceSelectionGood_of_source
    {δ C c₁ c₂ δ' : ℝ} {J : Type}
    (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (alpha : ℝ → J → ℕ → ℂ) (x : ℝ)
    (d : MarkedSourceSelection J)
    (hx : 1 ≤ x) (hδ'δ : δ' ≤ δ)
    (hactive : active x d.index)
    (hscale : 1 ≤ Hm x d.index ∧ 1 ≤ Hn x d.index ∧
      x ^ δ ≤ Hm x d.index ∧ x ^ δ ≤ Hn x d.index ∧
      c₁ * x ≤ Hm x d.index * Hn x d.index ∧
      Hm x d.index * Hn x d.index ≤ c₂ * x)
    (hlo : Hm x d.index ≤ d.lo) (hhi : (d.hi : ℝ) ≤ 2 * Hm x d.index)
    (hcoeff : ∀ n : ℕ, Hm x d.index ≤ (n : ℝ) →
      (n : ℝ) ≤ 2 * Hm x d.index →
      ‖alpha x d.index n‖ ≤ (Real.log x) ^ C ∧
        (alpha x d.index n ≠ 0 →
          Artin.MarkedCriterion.IsRough (Artin.MarkedSource.W x) n)) :
    MarkedSourceSelectionGood (C := C) (c₁ := c₁) (c₂ := c₂)
      (δ' := δ') Hm Hn active alpha x d := by
  have hpow : Real.rpow x δ' ≤ Real.rpow x δ :=
    Real.rpow_le_rpow_of_exponent_le hx hδ'δ
  rcases hscale with ⟨hHmone, hHnone, hHmδ, hHnδ, hprodLo, hprodHi⟩
  refine ⟨hactive, hHmone, hHnone, ?_, ?_, hprodLo, hprodHi, hlo, hhi, ?_⟩
  · exact hpow.trans hHmδ
  · exact hpow.trans hHnδ
  · intro n hn
    have hnI := Finset.mem_Icc.mp hn
    have hnlo : (d.lo : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnI.1
    have hnhi : (n : ℝ) ≤ (d.hi : ℝ) := by exact_mod_cast hnI.2
    exact hcoeff n (hlo.trans hnlo) (hnhi.trans hhi)

private theorem xu_Icc_isNatInterval (lo hi : ℕ) :
    ArtinPrimitiveRoots.TypeII.IsNatInterval (Set.Icc lo hi) := by
  change ∀ ⦃m n k : ℕ⦄, m ∈ Set.Icc lo hi → n ∈ Set.Icc lo hi →
    min m n ≤ k → k ≤ max m n → k ∈ Set.Icc lo hi
  intro m n k hm hn hmk hkn
  simp only [Set.mem_Icc] at hm hn ⊢
  omega

/-- Construct the Xu coefficient family attached to one total selection of
source dyadic data. The `none` branch is the empty fallback family, which is
essential for `familyUniformization` when there are no active source data. -/
noncomputable def selectedSourceCoefficientFamily
    {C c₁ c₂ δ' : ℝ} {J : Type}
    (T : ℝ) (hTtwo : 2 ≤ T) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hgood : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionGood (C := C) (c₁ := c₁) (c₂ := c₂)
          (δ' := δ') Hm Hn active alpha x))
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x) :
    CoefficientFamily δ' C c₁ c₂ := by
  classical
  let famHm : ℝ → ℝ := fun x =>
    (choose x).elim (Real.sqrt (c₁ * x)) (fun d => Hm x d.index)
  let famHn : ℝ → ℝ := fun x =>
    (choose x).elim (Real.sqrt (c₁ * x)) (fun d => Hn x d.index)
  let famI : ℝ → Set ℕ := fun x =>
    (choose x).elim ∅ (fun d => Set.Icc d.lo d.hi)
  let famAlpha : ℝ → ℕ → ℂ := fun x n =>
    (choose x).elim 0 (fun d => if n ∈ Set.Icc d.lo d.hi then alpha x d.index n else 0)
  refine {
    xMin := T
    xMin_ge_two := hTtwo
    Hm := famHm
    Hn := famHn
    interval := famI
    alpha := famAlpha
    interval_property := ?_
    scales := ?_
    interval_bounds := ?_
    rough_support := ?_
    coefficient_bound := ?_ }
  · intro x
    cases hchoose : choose x with
    | none => simp [famI, hchoose, ArtinPrimitiveRoots.TypeII.IsNatInterval]
    | some d => simpa [famI, hchoose] using xu_Icc_isNatInterval d.lo d.hi
  · intro x hx
    cases hchoose : choose x with
    | none =>
        have hf := hfallback x hx
        simpa [famHm, famHn, hchoose] using
          (show Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
            Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
            c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
            Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x from
            ⟨hf.1, hf.1, hf.2.1, hf.2.2⟩)
    | some d =>
        have hg := hgood x hx
        simp only [hchoose, Option.elim_some] at hg
        rcases hg with ⟨_, _, _, hHmδ, hHnδ, hprodLo, hprodHi, _, _, _⟩
        simpa [famHm, famHn, hchoose] using ⟨hHmδ, hHnδ, hprodLo, hprodHi⟩
  · intro x hx m hm
    cases hchoose : choose x with
    | none => simp [famI, hchoose] at hm
    | some d =>
        have hg := hgood x hx
        simp only [hchoose, Option.elim_some] at hg
        rcases hg with ⟨_, _, _, _, _, _, _, hlo, hhi, _⟩
        have hm' : m ∈ Set.Icc d.lo d.hi := by simpa [famI, hchoose] using hm
        simp only [famHm, hchoose]
        have hmlo : (d.lo : ℝ) ≤ (m : ℝ) := by
          exact_mod_cast (Set.mem_Icc.mp hm').1
        have hmhi : (m : ℝ) ≤ (d.hi : ℝ) := by
          exact_mod_cast (Set.mem_Icc.mp hm').2
        exact ⟨hlo.trans hmlo, hmhi.trans hhi⟩
  · intro x hx n hn
    cases hchoose : choose x with
    | none => simp [famAlpha, hchoose] at hn
    | some d =>
        have hg := hgood x hx
        simp only [hchoose, Option.elim_some] at hg
        rcases hg with ⟨_, _, _, _, _, _, _, _, _, hcoeff⟩
        by_cases hmem : n ∈ Set.Icc d.lo d.hi
        · have hn' : d.lo ≤ n ∧ n ≤ d.hi ∧ alpha x d.index n ≠ 0 := by
            simpa [famAlpha, hchoose, Set.mem_Icc] using hn
          have hα : alpha x d.index n ≠ 0 := hn'.2.2
          have hmemFin : n ∈ Finset.Icc d.lo d.hi := by simpa using hmem
          refine ⟨?_, (archived_isRough_iff_roughAbove x n).mp ((hcoeff n hmemFin).2 hα)⟩
          simpa [famI, hchoose] using hmem
        · have hn' : d.lo ≤ n ∧ n ≤ d.hi ∧ alpha x d.index n ≠ 0 := by
            simpa [famAlpha, hchoose, Set.mem_Icc] using hn
          exact (hmem ⟨hn'.1, hn'.2.1⟩).elim
  · intro x hx n hn
    change ‖(choose x).elim 0
      (fun d => if n ∈ Set.Icc d.lo d.hi then alpha x d.index n else 0)‖ ≤
      Real.rpow (Real.log x) C
    cases hchoose : choose x with
    | none =>
        simp only [Option.elim_none, norm_zero]
        exact Real.rpow_nonneg (Real.log_nonneg (by linarith [hTtwo.trans hx])) _
    | some d =>
        have hg := hgood x hx
        simp only [hchoose, Option.elim_some] at hg
        rcases hg with ⟨_, _, _, _, _, _, _, _, _, hcoeff⟩
        have hmem : n ∈ Set.Icc d.lo d.hi := by simpa [famI, hchoose] using hn
        have hmemFin : n ∈ Finset.Icc d.lo d.hi := by simpa using hmem
        change ‖if n ∈ Set.Icc d.lo d.hi then alpha x d.index n else 0‖ ≤
          (Real.log x) ^ C
        simpa [hmem] using (hcoeff n hmemFin).1

/-- Build the selected coefficient family directly from the complete
source-side selection predicate, projecting its first-variable Good fields. -/
noncomputable def selectedSourceCoefficientFamilyOfCompleteGood
    {C c₁ c₂ δ' : ℝ} {J : Type} {K : ℕ}
    (T : ℝ) (hTtwo : 2 ≤ T) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (b : Artin.MarkedSource.Bands K)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hcomplete : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x))
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x) :
    CoefficientFamily δ' C c₁ c₂ := by
  apply selectedSourceCoefficientFamily T hTtwo Hm Hn active alpha choose ?_ hfallback
  intro x hx
  cases hchoose : choose x with
  | none => trivial
  | some d =>
      have hc : MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d := by
        simpa [hchoose] using hcomplete x hx
      exact hc.1

/-- At a selected point, the constructed family recovers precisely the
source index, dyadic interval, and first coefficient encoded in the selector. -/
theorem selectedSourceFamily_fields_of_some
    {C c₁ c₂ δ' : ℝ} {J : Type} {K : ℕ}
    (T : ℝ) (hTtwo : 2 ≤ T) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (b : Artin.MarkedSource.Bands K)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hcomplete : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x))
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x)
    (x : ℝ) (d : MarkedSourceSelection J) (hchoose : choose x = some d) :
    let family := selectedSourceCoefficientFamilyOfCompleteGood T hTtwo
      Hm Hn active alpha b choose hcomplete hfallback
    family.Hm x = Hm x d.index ∧
      family.Hn x = Hn x d.index ∧
      family.interval x = Set.Icc d.lo d.hi := by
  refine ⟨?_, ?_, ?_⟩
  · change (choose x).elim (Real.sqrt (c₁ * x)) (fun e => Hm x e.index) = Hm x d.index
    simp [hchoose]
  · change (choose x).elim (Real.sqrt (c₁ * x)) (fun e => Hn x e.index) = Hn x d.index
    simp [hchoose]
  · change (choose x).elim ∅ (fun e => Set.Icc e.lo e.hi) = Set.Icc d.lo d.hi
    simp [hchoose]

/-- On the selected interval, the family coefficient agrees with the
original source coefficient. -/
theorem selectedSourceFamily_alpha_of_some
    {C c₁ c₂ δ' : ℝ} {J : Type} {K : ℕ}
    (T : ℝ) (hTtwo : 2 ≤ T) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (b : Artin.MarkedSource.Bands K)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hcomplete : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x))
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x)
    (x : ℝ) (d : MarkedSourceSelection J) (hchoose : choose x = some d)
    (m : ℕ) (hm : m ∈ Finset.Icc d.lo d.hi) :
    let family := selectedSourceCoefficientFamilyOfCompleteGood T hTtwo
      Hm Hn active alpha b choose hcomplete hfallback
    family.alpha x m = alpha x d.index m := by
  change (choose x).elim 0
      (fun e => if m ∈ Set.Icc e.lo e.hi then alpha x e.index m else 0) =
      alpha x d.index m
  simp only [hchoose, Option.elim_some]
  rw [ite_eq_left (by simpa using hm)]

/-- A manuscript band family is an admissible Xu band vector once its length
is positive. -/
theorem bands_validBands {K : ℕ} (b : Artin.MarkedSource.Bands K)
    (hK : 1 ≤ K) : ValidBands K b.exponent := by
  refine ⟨Nat.pos_of_ne_zero (by omega), ?_, ?_⟩
  · intro i
    exact ⟨b.lower i, b.upper i⟩
  · intro i j hij
    exact b.increasing (Fin.mk_lt_mk.mpr hij)

/-- If the lower and upper product constants are incompatible, an eventual
scale family has no active indices at sufficiently large `x`. This isolates
the vacuous `c₁ > c₂` case before applying Xu's theorem, which assumes
`c₁ ≤ c₂`. -/
theorem no_active_eventually_of_scale_constants
    {δ c₁ c₂ : ℝ} {J : Type} (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop)
    (hscale : Artin.MarkedSource.ScaleFamily δ c₁ c₂ Hm Hn active)
    (hc : c₂ < c₁) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ j, active x j → False := by
  filter_upwards [hscale, Filter.eventually_atTop.2 ⟨1, fun _ hx => hx⟩]
    with x hscaleAt hx1 j hj
  rcases hscaleAt j hj with ⟨_, _, _, _, hlo, hhi⟩
  have : c₁ * x ≤ c₂ * x := hlo.trans hhi
  nlinarith

/-- In the incompatible-constants case, the complete source marked estimate
is vacuous, regardless of cancellation, coefficient, or selector data. -/
theorem source_marked_bound_vacuous_of_c1_gt_c2
    {δ C c₁ c₂ D q : ℝ} {K : ℕ} (b : Artin.MarkedSource.Bands K)
    {J : Type} (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (α : ℝ → J → ℕ → ℂ)
    (hscale : Artin.MarkedSource.ScaleFamily δ c₁ c₂ Hm Hn active)
    (hc : c₂ < c₁) :
    ∃ E : ℝ, 0 < E ∧ ∀ᶠ x : ℝ in Filter.atTop,
      ∀ j, active x j → ∀ s t : Finset ℕ,
      Artin.MarkedSource.IntervalInDyad (Hm x j) s →
      Artin.MarkedSource.InDyad (Hn x j) t →
      ∀ beta : ℕ → ℂ, Artin.MarkedSource.CoefficientOn x C t beta →
      ∀ F : ℕ → ℂ, Artin.MarkedSource.InvariantSelector b x F →
      ‖Artin.MarkedReplacement.bilinear s t (α x j) beta
        (fun h => F h * (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
        E * (Hm x j * Hn x j) * (Real.log x) ^ (-D) := by
  have hnone := no_active_eventually_of_scale_constants Hm Hn active hscale hc
  refine ⟨1, by norm_num, ?_⟩
  filter_upwards [hnone] with x hnone
  intro j hj
  exact (hnone j hj).elim

/-- Lowering the exponent in an eventual source scale family gives the
`CoefficientFamily.scales` bounds required by Xu. -/
theorem scaleFamily_lower_exponent
    {δ δ' c₁ c₂ : ℝ} {J : Type} {Hm Hn : ℝ → J → ℝ}
    {active : ℝ → J → Prop}
    (hδ'δ : δ' ≤ δ)
    (hscale : Artin.MarkedSource.ScaleFamily δ c₁ c₂ Hm Hn active) :
    ∀ᶠ x : ℝ in Filter.atTop, ∀ j, active x j →
      1 ≤ Hm x j ∧ 1 ≤ Hn x j ∧
        Real.rpow x δ' ≤ Hm x j ∧ Real.rpow x δ' ≤ Hn x j ∧
        c₁ * x ≤ Hm x j * Hn x j ∧ Hm x j * Hn x j ≤ c₂ * x := by
  filter_upwards [hscale, Filter.eventually_atTop.2 ⟨1, fun _ hx => hx⟩]
    with x hscaleAt hx j hj
  rcases hscaleAt j hj with ⟨hHmone, hHnone, hHm, hHn, hprodLo, hprodHi⟩
  have hpow : Real.rpow x δ' ≤ Real.rpow x δ :=
    Real.rpow_le_rpow_of_exponent_le (by linarith) hδ'δ
  exact ⟨hHmone, hHnone, hpow.trans hHm, hpow.trans hHn, hprodLo, hprodHi⟩

/-- A source interval in a dyad is a valid Xu natural interval and lies in
that dyad as a set. -/
theorem source_interval_to_xu
    {H : ℝ} {s : Finset ℕ}
    (h : Artin.MarkedSource.IntervalInDyad H s) :
    ArtinPrimitiveRoots.TypeII.IsNatInterval (s : Set ℕ) ∧
      (s : Set ℕ) ⊆ {m : ℕ | H ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * H} := by
  obtain ⟨lo, hi, hs, hlo, hhi⟩ := h
  constructor
  · change ∀ ⦃m n k : ℕ⦄, m ∈ (s : Set ℕ) → n ∈ (s : Set ℕ) →
      min m n ≤ k → k ≤ max m n → k ∈ (s : Set ℕ)
    intro m n k hm hn hmk hkn
    rw [hs] at hm hn ⊢
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm hn ⊢
    omega
  · intro m hm
    rw [hs] at hm
    simp only [Finset.mem_coe, Finset.mem_Icc] at hm
    have hmlo : (lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm.1
    have hmhi : (m : ℝ) ≤ (hi : ℝ) := by exact_mod_cast hm.2
    exact ⟨hlo.trans hmlo, hmhi.trans hhi⟩

/-- For a coefficient family whose interval is an `Icc` contained in its
first-variable dyad, Xu's finite coefficient domain is exactly that interval.
This is the finite-sum conversion needed to feed the manuscript cancellation
hypothesis into `HasLongCoefficientCancellation`. -/
theorem familyTerms_eq_Icc
    {δ C c₁ c₂ : ℝ} (family : CoefficientFamily δ C c₁ c₂)
    (x : ℝ) (hx : family.xMin ≤ x) (lo hi : ℕ)
    (hI : family.interval x = Set.Icc lo hi) :
    familyTerms family x = Finset.Icc lo hi := by
  classical
  have hxpos : 0 < x := by
    have := family.xMin_ge_two.trans hx
    linarith
  have hHmpos : 0 < family.Hm x :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos δ) (family.scales x hx).1
  ext m
  rw [familyTerms, Finset.mem_filter, mem_xu_dyadicIntegers hHmpos.le,
    Finset.mem_Icc, hI]
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hmI⟩
    exact hmI
  · intro hmI
    have hmFam : m ∈ family.interval x := by simpa [hI] using hmI
    have ⟨hlo, hhi⟩ := family.interval_bounds x hx m hmFam
    exact ⟨⟨hlo, hhi⟩, hmI⟩

/-- Convert the manuscript's uniform cancellation for selected active indices
into Xu's long-cancellation interface for a single coefficient family. The
selection may be empty (then Xu's finite interval is empty); otherwise it
records the source index and its interval endpoints at each `x`. -/
theorem hasLongCoefficientCancellation_of_source
    {δ C c₁ c₂ : ℝ} (family : CoefficientFamily δ C c₁ c₂)
    {J : Type} (Hm X : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (α : ℝ → J → ℕ → ℂ)
    (hcan : Artin.MarkedSource.ScaleCancellation α active Hm X)
    (hselection : ∀ x : ℝ, family.xMin ≤ x →
      family.interval x = ∅ ∨
      ∃ (j : J) (lo hi : ℕ), active x j ∧
        family.Hm x = Hm x j ∧ family.Hm x * family.Hn x = X x j ∧
        Hm x j ≤ lo ∧ (hi : ℝ) ≤ 2 * Hm x j ∧
        family.interval x = Set.Icc lo hi ∧
        ∀ n ∈ Finset.Icc lo hi, family.alpha x n = α x j n) :
    HasLongCoefficientCancellation family := by
  classical
  intro A₀ B A hA₀ hB hA
  obtain ⟨C', hC', hcanEventually⟩ := hcan A₀ B A hA₀ hB hA
  obtain ⟨Tcan, hcanAt⟩ := Filter.eventually_atTop.mp hcanEventually
  let x₀ := max 2 (max family.xMin Tcan)
  have htwo : 2 ≤ x₀ := le_max_left _ _
  have hxmin : family.xMin ≤ x₀ :=
    le_trans (le_max_left _ _) (le_max_right 2 _)
  refine ⟨C', x₀, hC', htwo, hxmin, ?_⟩
  intro x hx k hk hkA χ t ht
  have hxmin' : family.xMin ≤ x := hxmin.trans hx
  have hxcan : Tcan ≤ x :=
    le_trans (le_trans (le_max_right family.xMin Tcan)
      (le_max_right 2 (max family.xMin Tcan))) hx
  have hxpos : 0 < x := by linarith [htwo.trans hx]
  have hHmpos : 0 < family.Hm x :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos hxpos δ) (family.scales x hxmin').1
  rcases hselection x hxmin' with hempty |
    ⟨j, lo, hi, hactive, hHm, hX, hlo, hhi, hI, hα⟩
  · have hterms : familyTerms family x = ∅ := by
      rw [familyTerms, hempty]
      simp
    rw [hterms]
    simp only [Finset.sum_empty, norm_zero, zero_div]
    have hlogpos : 0 < Real.log x := Real.log_pos (by linarith [htwo.trans hx])
    change 0 ≤ C' * Real.rpow (Real.log x) (-A)
    exact mul_nonneg hC'.le (Real.rpow_nonneg hlogpos.le _)
  · have hterms := familyTerms_eq_Icc family x hxmin' lo hi hI
    have hsource := hcanAt x hxcan j hactive lo hi k
      hlo hhi
      (by omega) hkA χ t (by simpa [hX] using ht)
    have hsum :
        (∑ n ∈ familyTerms family x,
          family.alpha x n * χ (n : ZMod k) *
            Complex.exp (Complex.I * t * Real.log (n : ℝ))) =
        ∑ n ∈ Finset.Icc lo hi,
          α x j n * χ (n : ZMod k) * Artin.MarkedReplacement.archimedeanPhase t n := by
      rw [hterms]
      apply Finset.sum_congr rfl
      intro n hn
      rw [hα n hn]
      simp only [Artin.MarkedReplacement.archimedeanPhase]
      congr 1
      push_cast
      ring_nf
    rw [hsum]
    have hdiv := (div_le_iff₀ hHmpos).2 (by
      calc
        ‖∑ n ∈ Finset.Icc lo hi,
            α x j n * χ (n : ZMod k) * Artin.MarkedReplacement.archimedeanPhase t n‖ ≤
            C' * Hm x j * (Real.log x ^ (-A)) := by
              exact hsource
        _ = (C' * Real.rpow (Real.log x) (-A)) * family.Hm x := by
          change C' * Hm x j * Real.rpow (Real.log x) (-A) =
            (C' * Real.rpow (Real.log x) (-A)) * family.Hm x
          rw [← hHm]
          ring)
    simpa [hHm] using hdiv

/-- The total selected family inherits Xu's long-cancellation hypothesis
from the source cancellation bound: the `none` branch has empty interval,
and every selected branch is the matching active source interval. -/
theorem selectedSourceFamily_cancellation
    {C c₁ c₂ δ' : ℝ} {J : Type}
    (T : ℝ) (hTtwo : 2 ≤ T) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hgood : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionGood (C := C) (c₁ := c₁) (c₂ := c₂)
          (δ' := δ') Hm Hn active alpha x))
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x)
    (hcan : Artin.MarkedSource.ScaleCancellation alpha active Hm
      (fun x j => Hm x j * Hn x j)) :
    HasLongCoefficientCancellation
      (selectedSourceCoefficientFamily T hTtwo Hm Hn active alpha choose hgood hfallback) := by
  classical
  let family := selectedSourceCoefficientFamily T hTtwo Hm Hn active alpha choose hgood hfallback
  change HasLongCoefficientCancellation family
  apply hasLongCoefficientCancellation_of_source family Hm
    (fun x j => Hm x j * Hn x j) active alpha hcan
  intro x hx
  cases hchoose : choose x with
  | none =>
      left
      change (choose x).elim ∅ (fun d => Set.Icc d.lo d.hi) = ∅
      simp [hchoose]
  | some d =>
      right
      have hg := hgood x hx
      simp only [hchoose, Option.elim_some] at hg
      rcases hg with ⟨hactive, _, _, _, _, _, _, hlo, hhi, hcoeff⟩
      refine ⟨d.index, d.lo, d.hi, hactive, ?_, ?_, hlo, hhi, ?_, ?_⟩
      · change (choose x).elim (Real.sqrt (c₁ * x)) (fun e => Hm x e.index) = Hm x d.index
        simp [hchoose]
      · change
          (choose x).elim (Real.sqrt (c₁ * x)) (fun e => Hm x e.index) *
            (choose x).elim (Real.sqrt (c₁ * x)) (fun e => Hn x e.index) =
          Hm x d.index * Hn x d.index
        simp [hchoose]
      · change (choose x).elim ∅ (fun e => Set.Icc e.lo e.hi) = Set.Icc d.lo d.hi
        simp [hchoose]
      · intro n hn
        change (choose x).elim 0
          (fun e => if n ∈ Set.Icc e.lo e.hi then alpha x e.index n else 0) =
          alpha x d.index n
        have hn' : n ∈ Set.Icc d.lo d.hi := by simpa using hn
        simp only [hchoose, Option.elim_some]
        rw [ite_eq_left hn']

/-- Complete pointwise source selection data and the source cancellation
assumption give long cancellation for the directly constructed family. -/
theorem selectedSourceFamily_cancellation_of_completeGood
    {C c₁ c₂ δ' : ℝ} {J : Type} {K : ℕ}
    (T : ℝ) (hTtwo : 2 ≤ T) (Hm Hn : ℝ → J → ℝ)
    (active : ℝ → J → Prop) (alpha : ℝ → J → ℕ → ℂ)
    (b : Artin.MarkedSource.Bands K)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hcomplete : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x))
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x)
    (hcan : Artin.MarkedSource.ScaleCancellation alpha active Hm
      (fun x j => Hm x j * Hn x j)) :
    HasLongCoefficientCancellation
      (selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active alpha
        b choose hcomplete hfallback) := by
  classical
  let hgood : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionGood (C := C) (c₁ := c₁) (c₂ := c₂)
          (δ' := δ') Hm Hn active alpha x) := by
    intro x hx
    cases hchoose : choose x with
    | none => trivial
    | some d =>
        have hc : MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
            (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d := by
          simpa [hchoose] using hcomplete x hx
        exact hc.1
  change HasLongCoefficientCancellation
    (selectedSourceCoefficientFamily T hTtwo Hm Hn active alpha choose hgood hfallback)
  exact selectedSourceFamily_cancellation T hTtwo Hm Hn active alpha choose
    hgood hfallback hcan

/-- Xu's marked transfer, specialized to a selected source coefficient family.
The prior selected-family cancellation lemma supplies `hcan`; this wrapper
retains the uniformity in bands, second coefficients, and invariant selectors. -/
theorem marked_transfer_for_selectedSourceFamily
    {δ C D q c₁ c₂ : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D)
    (hq : 0 < q) (hq1 : q < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₁₂ : c₁ ≤ c₂) (family : CoefficientFamily δ C c₁ c₂)
    (hcan : HasLongCoefficientCancellation family) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∀ a : Fin K → ℝ, ValidBands K a →
      ∃ C' x₀ : ℝ, 0 < C' ∧ 2 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          ∀ β : ℕ → ℂ,
            (∀ n, β n ≠ 0 → n ∈ dyadicIntegers (family.Hn x) ∧
              roughAbove n (roughCutoff x)) →
            (∀ n ∈ dyadicIntegers (family.Hn x),
              ‖β n‖ ≤ Real.rpow (Real.log x) C) →
            ∀ F : ℕ → ℂ, IsMarkedInvariant x K a F →
              ‖markedBilinearSum x K a q F (family.Hm x) (family.Hn x)
                (family.interval x) (family.alpha x) β‖ ≤
                  C' * (family.Hm x * family.Hn x) *
                    Real.rpow (Real.log x) (-D) := by
  obtain ⟨K₀, htransfer⟩ :=
    ArtinPrimitiveRoots.TypeII.marked_coefficient_transfer δ C D q c₁ c₂
      hδ hC hD hq hq1 hc₁ hc₂ hc₁₂
  refine ⟨K₀, ?_⟩
  intro K hK a ha
  exact htransfer K hK family hcan a ha

/-- Preserve Xu's threshold-before-family quantifier order, so one band
threshold works for every selected source family. -/
theorem marked_transfer_allFamilies
    {δ C D q c₁ c₂ : ℝ} (hδ : 0 < δ) (hC : 0 < C) (hD : 0 < D)
    (hq : 0 < q) (hq1 : q < 1) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hc₁₂ : c₁ ≤ c₂) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K →
      ∀ family : CoefficientFamily δ C c₁ c₂,
        HasLongCoefficientCancellation family →
        ∀ a : Fin K → ℝ, ValidBands K a →
        ∃ C' x₀ : ℝ, 0 < C' ∧ 2 ≤ x₀ ∧
          ∀ x : ℝ, x₀ ≤ x →
            ∀ beta' : ℕ → ℂ,
              (∀ n, beta' n ≠ 0 →
                n ∈ dyadicIntegers (family.Hn x) ∧ roughAbove n (roughCutoff x)) →
              (∀ n ∈ dyadicIntegers (family.Hn x),
                ‖beta' n‖ ≤ Real.rpow (Real.log x) C) →
              ∀ F : ℕ → ℂ, IsMarkedInvariant x K a F →
                ‖markedBilinearSum x K a q F (family.Hm x) (family.Hn x)
                  (family.interval x) (family.alpha x) beta'‖ ≤
                  C' * (family.Hm x * family.Hn x) *
                    Real.rpow (Real.log x) (-D) := by
  exact ArtinPrimitiveRoots.TypeII.marked_coefficient_transfer δ C D q c₁ c₂
    hδ hC hD hq hq1 hc₁ hc₂ hc₁₂

/-- Convert the source-side second coefficient and selector data of a
selection into Xu's full-dyad support, coefficient-bound, and invariance
hypotheses. -/
theorem selectedSourceAuxiliary_toXu
    {K : ℕ} {C x H : ℝ} (b : Artin.MarkedSource.Bands K)
    (hx : 1 ≤ x) (hH : 0 ≤ H)
    (t : Finset ℕ) (beta F : ℕ → ℂ)
    (ht : Artin.MarkedSource.InDyad H t)
    (hbeta : Artin.MarkedSource.CoefficientOn x C t beta)
    (hF : Artin.MarkedSource.InvariantSelector b x F) :
    let beta' : ℕ → ℂ := fun n => if n ∈ t then beta n else 0
    (∀ n, beta' n ≠ 0 →
      n ∈ dyadicIntegers H ∧ roughAbove n (roughCutoff x)) ∧
    (∀ n ∈ dyadicIntegers H, ‖beta' n‖ ≤ Real.rpow (Real.log x) C) ∧
    IsMarkedInvariant x K b.exponent F := by
  dsimp only
  have hb := archived_beta_on_dyad hx hH ht hbeta
  exact ⟨hb.1, hb.2, archived_markedInvariant (b := b) hF⟩

/-- The two marked bilinear conventions agree after restricting both finite
coefficient domains to the source intervals and extending the second
coefficient by zero to Xu's full dyad. -/
theorem xu_markedBilinear_eq_source
    {K : ℕ} (b : Artin.MarkedSource.Bands K) (x q Hm Hn : ℝ)
    (s t : Finset ℕ) (I : Set ℕ)
    (xuAlpha alpha beta F : ℕ → ℂ)
    (hHm : 0 ≤ Hm) (hHn : 0 ≤ Hn)
    (hI : I = (s : Set ℕ))
    (hSdyad : ∀ m ∈ s, Hm ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * Hm)
    (hSpos : ∀ m ∈ s, 1 < m)
    (hT : Artin.MarkedSource.InDyad Hn t)
    (hTpos : ∀ n ∈ t, 0 < n)
    (hAlpha : ∀ m ∈ s, xuAlpha m = alpha m) :
    markedBilinearSum x K b.exponent q F Hm Hn I xuAlpha
        (fun n => if n ∈ t then beta n else 0) =
      Artin.MarkedReplacement.bilinear s t alpha beta
        (fun h => F h * (Artin.MarkedSource.markedWeight b q x h : ℂ)) := by
  classical
  have hfirst :
      (dyadicIntegers Hm).filter (fun m => m ∈ I) = s := by
    ext m
    rw [Finset.mem_filter]
    constructor
    · rintro ⟨hmD, hmI⟩
      simpa [hI] using hmI
    · intro hmS
      refine ⟨(mem_xu_dyadicIntegers hHm m).mpr (hSdyad m hmS), ?_⟩
      simpa [hI] using hmS
  have hsum :
      markedBilinearSum x K b.exponent q F Hm Hn I xuAlpha
        (fun n => if n ∈ t then beta n else 0) =
      ∑ m ∈ s, ∑ n ∈ dyadicIntegers Hn,
        alpha m * (if n ∈ t then beta n else 0) * F (m * n - 1) *
          (markedWeight x K b.exponent q (m * n - 1) : ℂ) := by
    unfold markedBilinearSum
    rw [hfirst]
    apply Finset.sum_congr rfl
    intro m hm
    apply Finset.sum_congr rfl
    intro n hn
    rw [hAlpha m hm]
  calc
    markedBilinearSum x K b.exponent q F Hm Hn I xuAlpha
        (fun n => if n ∈ t then beta n else 0) =
      ∑ m ∈ s, ∑ n ∈ dyadicIntegers Hn,
        alpha m * (if n ∈ t then beta n else 0) * F (m * n - 1) *
          (markedWeight x K b.exponent q (m * n - 1) : ℂ) := hsum
    _ = Artin.MarkedReplacement.bilinear s t alpha beta
        (fun h => F h * (Artin.MarkedSource.markedWeight b q x h : ℂ)) := by
      symm
      exact archived_bilinear_zeroExtend b q x Hn hHn s t hSpos hT hTpos alpha beta F

/-- A Xu transfer bound for a selected family gives the desired source
bilinear bound for every encoded source datum at the same point. -/
theorem sourceBilinear_le_of_selectedTransfer
    {δ' C D q c₁ c₂ : ℝ} {K : ℕ} {J : Type}
    (hδ' : 0 < δ') (b : Artin.MarkedSource.Bands K)
    (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (alpha : ℝ → J → ℕ → ℂ)
    (family : CoefficientFamily δ' C c₁ c₂)
    (x₀ C' : ℝ)
    (htransfer : ∀ x : ℝ, x₀ ≤ x →
      ∀ beta' : ℕ → ℂ,
        (∀ n, beta' n ≠ 0 → n ∈ dyadicIntegers (family.Hn x) ∧
          roughAbove n (roughCutoff x)) →
        (∀ n ∈ dyadicIntegers (family.Hn x),
          ‖beta' n‖ ≤ Real.rpow (Real.log x) C) →
        ∀ F : ℕ → ℂ, IsMarkedInvariant x K b.exponent F →
          ‖markedBilinearSum x K b.exponent q F (family.Hm x)
            (family.Hn x) (family.interval x) (family.alpha x) beta'‖ ≤
            C' * (family.Hm x * family.Hn x) * Real.rpow (Real.log x) (-D))
    (x : ℝ) (hx : max 2 x₀ ≤ x)
    (d : MarkedSourceSelection J)
    (hgood : MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
      (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d)
    (hHm : family.Hm x = Hm x d.index)
    (hHn : family.Hn x = Hn x d.index)
    (hinterval : family.interval x = Set.Icc d.lo d.hi)
    (halpha : ∀ m ∈ Finset.Icc d.lo d.hi,
      family.alpha x m = alpha x d.index m) :
    ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi) d.secondInterval
      (alpha x d.index) d.beta
      (fun h => d.selector h *
        (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
      C' * (Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D) := by
  classical
  rcases hgood with ⟨hg, ht, hbeta, hF⟩
  rcases hg with ⟨_, hHmone, hHnone, hHmδ, _, _, _, hlo, hhi, _⟩
  have hx2 : 2 ≤ x := (le_max_left 2 x₀).trans hx
  have hxT : 1 ≤ x := le_trans (by norm_num : (1 : ℝ) ≤ 2) hx2
  have hxgt : 1 < x := lt_of_lt_of_le (by norm_num) hx2
  have hHmgt : 1 < Hm x d.index := by
    exact lt_of_lt_of_le (Real.one_lt_rpow hxgt hδ') hHmδ
  have hTpos : ∀ n ∈ d.secondInterval, 0 < n := by
    intro n hn
    have hnH := (ht n hn).1
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := hHnone.trans hnH
    exact_mod_cast hn1
  have hSdyad : ∀ m ∈ Finset.Icc d.lo d.hi,
      Hm x d.index ≤ (m : ℝ) ∧ (m : ℝ) ≤ 2 * Hm x d.index := by
    intro m hm
    have hmI := Finset.mem_Icc.mp hm
    have hmlo : (d.lo : ℝ) ≤ (m : ℝ) := by exact_mod_cast hmI.1
    have hmhi : (m : ℝ) ≤ (d.hi : ℝ) := by exact_mod_cast hmI.2
    exact ⟨hlo.trans hmlo, hmhi.trans hhi⟩
  have hSpos : ∀ m ∈ Finset.Icc d.lo d.hi, 1 < m := by
    intro m hm
    have hmlo : (d.lo : ℝ) ≤ (m : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp hm).1
    have hreal : (1 : ℝ) < (m : ℝ) := hHmgt.trans_le (hlo.trans hmlo)
    exact_mod_cast hreal
  have hI : family.interval x =
      ((Finset.Icc d.lo d.hi : Finset ℕ) : Set ℕ) := by
    simpa using hinterval
  have hbeta' := selectedSourceAuxiliary_toXu b hxT (by linarith [hHn])
    d.secondInterval d.beta d.selector ht hbeta hF
  let beta' : ℕ → ℂ := fun n => if n ∈ d.secondInterval then d.beta n else 0
  have hbound := htransfer x (le_trans (le_max_right 2 x₀) hx)
    beta' (by simpa [beta', hHn] using hbeta'.1)
    (by simpa [beta', hHn] using hbeta'.2.1)
    d.selector (by exact hbeta'.2.2)
  have hmarked := xu_markedBilinear_eq_source b x q (family.Hm x)
    (family.Hn x) (Finset.Icc d.lo d.hi) d.secondInterval
    (family.interval x) (family.alpha x) (alpha x d.index) d.beta d.selector
    (by linarith [hHm]) (by linarith [hHn]) hI
    (by simpa [hHm] using hSdyad) hSpos
    (by simpa [hHn] using ht) hTpos
    halpha
  rw [hmarked] at hbound
  simpa [hHm, hHn] using hbound

/-- Compose the selected-family field identities with the pointwise Xu-to-source
transfer, eliminating all manually supplied family equalities. -/
theorem sourceBilinear_le_of_completeSelection
    {δ' C D q c₁ c₂ : ℝ} {K : ℕ} {J : Type}
    (hδ' : 0 < δ') (T : ℝ) (hTtwo : 2 ≤ T)
    (b : Artin.MarkedSource.Bands K)
    (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (alpha : ℝ → J → ℕ → ℂ)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hcomplete : ∀ y, T ≤ y →
      (choose y).elim True
        (MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha y))
    (hfallback : ∀ y, T ≤ y →
      Real.rpow y δ' ≤ Real.sqrt (c₁ * y) ∧
      c₁ * y ≤ Real.sqrt (c₁ * y) * Real.sqrt (c₁ * y) ∧
      Real.sqrt (c₁ * y) * Real.sqrt (c₁ * y) ≤ c₂ * y)
    (x₀ C' : ℝ)
    (htransfer : ∀ x : ℝ, x₀ ≤ x →
      ∀ beta' : ℕ → ℂ,
        (∀ n, beta' n ≠ 0 → n ∈ dyadicIntegers
          ((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
            alpha b choose hcomplete hfallback).Hn x) ∧
          roughAbove n (roughCutoff x)) →
        (∀ n ∈ dyadicIntegers
          ((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
            alpha b choose hcomplete hfallback).Hn x),
          ‖beta' n‖ ≤ Real.rpow (Real.log x) C) →
        ∀ F : ℕ → ℂ, IsMarkedInvariant x K b.exponent F →
          ‖markedBilinearSum x K b.exponent q F
            ((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
              alpha b choose hcomplete hfallback).Hm x)
            ((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
              alpha b choose hcomplete hfallback).Hn x)
            ((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
              alpha b choose hcomplete hfallback).interval x)
            ((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
              alpha b choose hcomplete hfallback).alpha x) beta'‖ ≤
            C' * (((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
              alpha b choose hcomplete hfallback).Hm x) *
              ((selectedSourceCoefficientFamilyOfCompleteGood T hTtwo Hm Hn active
                alpha b choose hcomplete hfallback).Hn x)) *
              Real.rpow (Real.log x) (-D))
    (x : ℝ) (hx : max 2 x₀ ≤ x)
    (d : MarkedSourceSelection J) (hchoose : choose x = some d)
    (hdgood : MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
      (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d) :
    ‖Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi) d.secondInterval
      (alpha x d.index) d.beta
      (fun h => d.selector h *
        (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
      C' * (Hm x d.index * Hn x d.index) * Real.rpow (Real.log x) (-D) := by
  let family := selectedSourceCoefficientFamilyOfCompleteGood T hTtwo
    Hm Hn active alpha b choose hcomplete hfallback
  have hfields := selectedSourceFamily_fields_of_some T hTtwo Hm Hn active
    alpha b choose hcomplete hfallback x d hchoose
  rcases hfields with ⟨hHm, hHn, hinterval⟩
  have halpha : ∀ m ∈ Finset.Icc d.lo d.hi,
      family.alpha x m = alpha x d.index m := by
    intro m hm
    exact selectedSourceFamily_alpha_of_some T hTtwo Hm Hn active alpha b
      choose hcomplete hfallback x d hchoose m hm
  exact sourceBilinear_le_of_selectedTransfer hδ' b Hm Hn active alpha
    family x₀ C' htransfer x hx d hdgood hHm hHn hinterval halpha

/-- For every total good selector, its selected-family Xu estimate gives an
eventual bound for the normalized source score. This is the per-selector
input needed by `uniformizeSelectedSourceScore`. -/
theorem selectedSourceScore_eventually_bounded
    {δ' C D q c₁ c₂ : ℝ} {K : ℕ} {J : Type}
    (hδ' : 0 < δ') (T : ℝ) (hTtwo : 2 ≤ T)
    (b : Artin.MarkedSource.Bands K)
    (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (alpha : ℝ → J → ℕ → ℂ)
    (choose : ℝ → Option (MarkedSourceSelection J))
    (hcomplete : ∀ x, T ≤ x →
      (choose x).elim True
        (MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x))
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x)
    (hc₁ : 0 < c₁)
    (hcan : Artin.MarkedSource.ScaleCancellation alpha active Hm
      (fun x j => Hm x j * Hn x j))
    (hfamilyTransfer : ∀ family : CoefficientFamily δ' C c₁ c₂,
      HasLongCoefficientCancellation family →
      ∃ C' x₀ : ℝ, 0 < C' ∧ 2 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          ∀ beta' : ℕ → ℂ,
            (∀ n, beta' n ≠ 0 →
              n ∈ dyadicIntegers (family.Hn x) ∧ roughAbove n (roughCutoff x)) →
            (∀ n ∈ dyadicIntegers (family.Hn x),
              ‖beta' n‖ ≤ Real.rpow (Real.log x) C) →
            ∀ F : ℕ → ℂ, IsMarkedInvariant x K b.exponent F →
              ‖markedBilinearSum x K b.exponent q F (family.Hm x)
                (family.Hn x) (family.interval x) (family.alpha x) beta'‖ ≤
                C' * (family.Hm x * family.Hn x) *
                  Real.rpow (Real.log x) (-D)) :
    ∃ Cscore xscore : ℝ, 0 < Cscore ∧ T ≤ xscore ∧
      ∀ x : ℝ, xscore ≤ x →
        selectedSourceScore b q D Hm Hn alpha x (choose x) ≤ Cscore := by
  let family := selectedSourceCoefficientFamilyOfCompleteGood T hTtwo
    Hm Hn active alpha b choose hcomplete hfallback
  have hlong := selectedSourceFamily_cancellation_of_completeGood T hTtwo
    Hm Hn active alpha b choose hcomplete hfallback hcan
  obtain ⟨C', x₀, hC', _h₂, hbound⟩ := hfamilyTransfer family hlong
  let xscore := max T (max 2 x₀)
  refine ⟨C', xscore, hC', le_max_left _ _, ?_⟩
  intro x hx
  have hxT : T ≤ x := (le_max_left T (max 2 x₀)).trans hx
  have hx₂ : 2 ≤ x := (le_trans (le_max_left 2 x₀) (le_max_right T (max 2 x₀))).trans hx
  have hx₀ : x₀ ≤ x := (le_trans (le_max_right 2 x₀) (le_max_right T (max 2 x₀))).trans hx
  have hmax : max 2 x₀ ≤ x := max_le_iff.mpr ⟨hx₂, hx₀⟩
  cases hchoose : choose x with
  | none =>
      change (0 : ℝ) ≤ C'
      exact hC'.le
  | some d =>
      have hdgood : MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
          (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d := by
        simpa [hchoose] using hcomplete x hxT
      have hsource := sourceBilinear_le_of_completeSelection hδ' T hTtwo b
        Hm Hn active alpha choose hcomplete hfallback x₀ C' hbound x
        hmax d hchoose hdgood
      exact selectedSourceScore_le_of_sourceBound b Hm Hn active alpha x d
        hc₁ hx₂ hdgood C' hsource

/-- From pointwise complete-data availability and one source cancellation
profile, obtain one bound for the normalized score over every good datum. -/
theorem uniformizedCompleteSourceScore
    {δ' C D q c₁ c₂ : ℝ} {K : ℕ} {J : Type}
    (hδ' : 0 < δ') (hc₁ : 0 < c₁) (T : ℝ) (hTtwo : 2 ≤ T)
    (b : Artin.MarkedSource.Bands K)
    (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
    (alpha : ℝ → J → ℕ → ℂ)
    (hfallback : ∀ x, T ≤ x →
      Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
      c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
      Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x)
    (hcan : Artin.MarkedSource.ScaleCancellation alpha active Hm
      (fun x j => Hm x j * Hn x j))
    (hfamilyTransfer : ∀ family : CoefficientFamily δ' C c₁ c₂,
      HasLongCoefficientCancellation family →
      ∃ C' x₀ : ℝ, 0 < C' ∧ 2 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          ∀ beta' : ℕ → ℂ,
            (∀ n, beta' n ≠ 0 →
              n ∈ dyadicIntegers (family.Hn x) ∧ roughAbove n (roughCutoff x)) →
            (∀ n ∈ dyadicIntegers (family.Hn x),
              ‖beta' n‖ ≤ Real.rpow (Real.log x) C) →
            ∀ F : ℕ → ℂ, IsMarkedInvariant x K b.exponent F →
              ‖markedBilinearSum x K b.exponent q F (family.Hm x) (family.Hn x)
                (family.interval x) (family.alpha x) beta'‖ ≤
                C' * (family.Hm x * family.Hn x) *
                  Real.rpow (Real.log x) (-D)) :
    ∃ E x₀ : ℝ, 0 < E ∧ T ≤ x₀ ∧
      ∀ x : ℝ, x₀ ≤ x → ∀ d : Option (MarkedSourceSelection J),
        d.elim True (MarkedSourceSelectionCompleteGood (C := C)
          (c₁ := c₁) (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x) →
        selectedSourceScore b q D Hm Hn alpha x d ≤ E := by
  let Good : ℝ → Option (MarkedSourceSelection J) → Prop := fun x d =>
    d.elim True (MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
      (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x)
  have hdefault : ∀ x, T ≤ x → Good x none := by
    intro x hx
    trivial
  have hselection : ∀ f : ℝ → Option (MarkedSourceSelection J),
      (∀ x, T ≤ x → Good x (f x)) →
      ∃ Cscore xscore : ℝ, 0 < Cscore ∧ T ≤ xscore ∧
        ∀ x, xscore ≤ x →
          selectedSourceScore b q D Hm Hn alpha x (f x) ≤ Cscore := by
    intro f hf
    have hcomplete : ∀ x, T ≤ x →
        (f x).elim True (MarkedSourceSelectionCompleteGood (C := C)
          (c₁ := c₁) (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x) := by
      intro x hx
      exact hf x hx
    exact selectedSourceScore_eventually_bounded hδ' T hTtwo b Hm Hn
      active alpha f hcomplete hfallback hc₁ hcan hfamilyTransfer
  obtain ⟨E, x₀, hE, hx₀, hscore⟩ :=
    uniformizeSelectedSourceScore T b q D Hm Hn alpha Good hdefault hselection
  refine ⟨E, x₀, hE, hx₀, ?_⟩
  intro x hx d hd
  exact hscore x hx d hd

/-- Xu's marked theorem, followed by selected-family cancellation and global
uniformization, supplies one normalized score bound for every complete source
datum, with a band threshold independent of the source family. -/
theorem uniformizedCompleteSourceScore_of_markedTransfer
    {δ' C D q c₁ c₂ : ℝ}
    (hδ' : 0 < δ') (hC : 0 < C) (hD : 0 < D)
    (hq : 0 < q) (hq1 : q < 1)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₁₂ : c₁ ≤ c₂) :
    ∃ K₀ : ℕ, ∀ K : ℕ, K₀ ≤ K → ∀ b : Artin.MarkedSource.Bands K,
      ValidBands K b.exponent →
      ∀ T : ℝ, 2 ≤ T →
      ∀ (J : Type) (Hm Hn : ℝ → J → ℝ) (active : ℝ → J → Prop)
        (alpha : ℝ → J → ℕ → ℂ),
      (∀ x, T ≤ x →
        Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
        c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
        Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x) →
      Artin.MarkedSource.ScaleCancellation alpha active Hm
        (fun x j => Hm x j * Hn x j) →
      ∃ E x₀ : ℝ, 0 < E ∧ T ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          ∀ d : Option (MarkedSourceSelection J),
            d.elim True (MarkedSourceSelectionCompleteGood (C := C)
              (c₁ := c₁) (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x) →
            selectedSourceScore b q D Hm Hn alpha x d ≤ E := by
  obtain ⟨K₀, htransferAll⟩ := marked_transfer_allFamilies hδ' hC hD hq hq1
    hc₁ hc₂ hc₁₂
  refine ⟨K₀, ?_⟩
  intro K hK b ha T hTtwo J Hm Hn active alpha hfallback hcan
  have hfamilyTransfer : ∀ family : CoefficientFamily δ' C c₁ c₂,
      HasLongCoefficientCancellation family →
      ∃ C' x₀ : ℝ, 0 < C' ∧ 2 ≤ x₀ ∧
        ∀ x : ℝ, x₀ ≤ x →
          ∀ beta' : ℕ → ℂ,
            (∀ n, beta' n ≠ 0 →
              n ∈ dyadicIntegers (family.Hn x) ∧ roughAbove n (roughCutoff x)) →
            (∀ n ∈ dyadicIntegers (family.Hn x),
              ‖beta' n‖ ≤ Real.rpow (Real.log x) C) →
            ∀ F : ℕ → ℂ, IsMarkedInvariant x K b.exponent F →
              ‖markedBilinearSum x K b.exponent q F (family.Hm x)
                (family.Hn x) (family.interval x) (family.alpha x) beta'‖ ≤
                C' * (family.Hm x * family.Hn x) *
                  Real.rpow (Real.log x) (-D) := by
    intro family hlong
    exact htransferAll K hK family hlong b.exponent ha
  exact uniformizedCompleteSourceScore hδ' hc₁ T hTtwo b Hm Hn active alpha
    hfallback hcan hfamilyTransfer

/-- Discharge the archived marked source criterion by applying Xu's transfer
to the selected coefficient family and then uniformizing the normalized score. -/
theorem sourceLemma10_2_complete : Artin.MarkedSource.SourceLemma10_2 := by
  intro δ C D q c₁ c₂ hδ hC hD hq hq1 hc₁ hc₂
  by_cases hc₁₂ : c₁ ≤ c₂
  · let δ' : ℝ := min δ (1 / 4)
    have hδ' : 0 < δ' := by
      dsimp [δ']
      exact lt_min hδ (by norm_num)
    have hδ'δ : δ' ≤ δ := by
      dsimp [δ']
      exact min_le_left _ _
    have h2δ' : 2 * δ' < 1 := by
      dsimp [δ']
      have hmin := min_le_right δ (1 / 4)
      nlinarith
    obtain ⟨Kbase, hKbase⟩ := uniformizedCompleteSourceScore_of_markedTransfer
      hδ' hC hD hq hq1 hc₁ hc₂ hc₁₂
    refine ⟨max 1 Kbase, by omega, ?_⟩
    intro K hK b J Hm Hn active hscale alpha hcan hcoeff
    have hKbase' : Kbase ≤ K := le_trans (le_max_right 1 Kbase) hK
    have hKpos : 1 ≤ K := le_trans (le_max_left 1 Kbase) hK
    have hbands : ValidBands K b.exponent := bands_validBands b hKpos
    have hfallbackEvent := fallback_scales h2δ' hc₁ hc₁₂
    have hevent : ∀ᶠ x : ℝ in Filter.atTop,
        (∀ j, active x j →
          1 ≤ Hm x j ∧ 1 ≤ Hn x j ∧ x ^ δ ≤ Hm x j ∧ x ^ δ ≤ Hn x j ∧
            c₁ * x ≤ Hm x j * Hn x j ∧ Hm x j * Hn x j ≤ c₂ * x) ∧
        (∀ j, active x j → ∀ n : ℕ, Hm x j ≤ n → (n : ℝ) ≤ 2 * Hm x j →
          ‖alpha x j n‖ ≤ (Real.log x) ^ C ∧
            (alpha x j n ≠ 0 → Artin.MarkedCriterion.IsRough
              (Artin.MarkedSource.W x) n)) ∧
        (Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
          c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
          Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x) := by
      filter_upwards [hscale, hcoeff, hfallbackEvent] with x hs hc hf
      exact ⟨hs, hc, hf⟩
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hevent
    let T : ℝ := max 2 T₀
    have hTtwo : 2 ≤ T := le_max_left _ _
    have hfallback : ∀ x, T ≤ x →
        Real.rpow x δ' ≤ Real.sqrt (c₁ * x) ∧
        c₁ * x ≤ Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ∧
        Real.sqrt (c₁ * x) * Real.sqrt (c₁ * x) ≤ c₂ * x := by
      intro x hx
      exact (hT₀ x (le_trans (le_max_right 2 T₀) hx)).2.2
    obtain ⟨E, x₀, hE, hTx₀, hscore⟩ :=
      hKbase K hKbase' b hbands T hTtwo J Hm Hn active alpha hfallback hcan
    refine ⟨E, hE, ?_⟩
    have hlarge : ∀ᶠ x : ℝ in Filter.atTop, max T x₀ ≤ x :=
      Filter.eventually_atTop.2 ⟨max T x₀, fun _ hx => hx⟩
    filter_upwards [hevent, hlarge] with x hgoodAt hxlarge
    rcases hgoodAt with ⟨hscaleAt, hcoeffAt, _⟩
    have hxT : T ≤ x := (le_max_left T x₀).trans hxlarge
    have hx₀ : x₀ ≤ x := (le_max_right T x₀).trans hxlarge
    intro j hj s t hs ht beta hbeta F hF
    obtain ⟨d, hindex, hsIcc, hlo, hhi, ht', hbeta', hF'⟩ :=
      exists_markedSourceSelection_of_interval j s t beta F hs
    have hcoeffSelection : ∀ n : ℕ, Hm x d.index ≤ (n : ℝ) →
        (n : ℝ) ≤ 2 * Hm x d.index →
        ‖alpha x d.index n‖ ≤ (Real.log x) ^ C ∧
          (alpha x d.index n ≠ 0 →
            Artin.MarkedCriterion.IsRough (Artin.MarkedSource.W x) n) := by
      intro n hnlo hnhi
      have ha := hcoeffAt j hj n (by simpa [hindex] using hnlo)
        (by simpa [hindex] using hnhi)
      simpa [hindex] using ha
    have hfirst := markedSourceSelectionGood_of_source
      (δ := δ) (C := C) (c₁ := c₁) (c₂ := c₂) (δ' := δ')
      Hm Hn active alpha x d (by linarith [hTtwo.trans hxT]) hδ'δ
      (by simpa [hindex] using hj)
      (by simpa [hindex] using hscaleAt j hj)
      (by simpa [hindex] using hlo) (by simpa [hindex] using hhi)
      hcoeffSelection
    have hsecond : Artin.MarkedSource.InDyad (Hn x d.index) d.secondInterval := by
      simpa [hindex, ht'] using ht
    have hsecondCoeff : Artin.MarkedSource.CoefficientOn x C
        d.secondInterval d.beta := by simpa [ht', hbeta'] using hbeta
    have hselector : Artin.MarkedSource.InvariantSelector b x d.selector := by
      simpa [hF'] using hF
    have hdgood : MarkedSourceSelectionCompleteGood (C := C) (c₁ := c₁)
        (c₂ := c₂) (δ' := δ') b Hm Hn active alpha x d :=
      ⟨hfirst, hsecond, hsecondCoeff, hselector⟩
    have hx₂ : 2 ≤ x := hTtwo.trans hxT
    have hscorex := hscore x hx₀ (some d) (by simpa using hdgood)
    have hsource := selectedSourceScore_to_sourceBound b Hm Hn active alpha
      x d hc₁ hx₂ hdgood E hscorex
    have hsource' : ‖Artin.MarkedReplacement.bilinear s t (alpha x j) beta
        (fun h => F h * (Artin.MarkedSource.markedWeight b q x h : ℂ))‖ ≤
        E * (Hm x j * Hn x j) * Real.rpow (Real.log x) (-D) := by
      have hEq : Artin.MarkedReplacement.bilinear s t (alpha x j) beta
          (fun h => F h * (Artin.MarkedSource.markedWeight b q x h : ℂ)) =
        Artin.MarkedReplacement.bilinear (Finset.Icc d.lo d.hi)
          d.secondInterval (alpha x d.index) d.beta
          (fun h => d.selector h *
            (Artin.MarkedSource.markedWeight b q x h : ℂ)) := by
        rw [hsIcc, ← hindex, ← ht', ← hbeta', ← hF']
      rw [hEq]
      simpa [hindex] using hsource
    exact hsource'
  · have hc : c₂ < c₁ := lt_of_not_ge hc₁₂
    refine ⟨1, by norm_num, ?_⟩
    intro K hK b J Hm Hn active hscale alpha hcan hcoeff
    exact source_marked_bound_vacuous_of_c1_gt_c2 b Hm Hn active alpha hscale hc

end PrimitiveRootPrimes
