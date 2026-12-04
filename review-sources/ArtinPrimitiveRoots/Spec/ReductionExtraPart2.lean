import ArtinPrimitiveRoots.Spec.ReductionExtraPart1

set_option autoImplicit false

open NumberField Matrix MeasureTheory
open scoped MatrixGroups ContDiff BoundedContinuousFunction

noncomputable section

namespace ArtinPrimitiveRoots.A1.Spec

variable {F : Type} [Field F] [NumberField F] [IsTotallyComplex F]

theorem reductionExtraAux_borelSpace_X : BorelSpace (X F) := by
  letI : SecondCountableTopology H3 := reductionExtraAux_secondCountable_H3 F
  letI : BorelSpace H3 := ⟨rfl⟩
  letI : Countable (InfinitePlace F) := Finite.to_countable
  change BorelSpace (∀ w : InfinitePlace F, H3)
  exact Pi.borelSpace

theorem reductionExtraAux_opensMeasurable_X : OpensMeasurableSpace (X F) := by
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  exact BorelSpace.opensMeasurable

theorem reductionExtraAux_coordsX_measurable : Measurable (coordsX F) := by
  rcases (G1_h3_basics (F := F)) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e, _, hcoord⟩⟩
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  letI : OpensMeasurableSpace (X F) := reductionExtraAux_opensMeasurable_X (F := F)
  have hcont : Continuous (fun z : X F => (e.symm z).val) :=
    continuous_subtype_val.comp e.symm.continuous
  have heq : (fun z : X F => (e.symm z).val) = coordsX F := funext hcoord
  rw [← heq]
  exact hcont.measurable

theorem reductionExtraAux_ptX_coordsX (z : X F) : ptX F (coordsX F z) = z := by
  rcases (G1_h3_basics (F := F)) with
    ⟨_, _, _, _, _, _, _, _, _, _, _, ⟨e, he, hcoord⟩⟩
  calc
    ptX F (coordsX F z) = ptX F ((e.symm z).val) := congrArg (ptX F) (hcoord z).symm
    _ = e (e.symm z) := (he (e.symm z)).symm
    _ = z := e.apply_symm_apply z

theorem reductionExtraAux_coordsX_ptX (p : Coord F) (hp : p ∈ posSet F) :
    coordsX F (ptX F p) = p := by
  rcases (G1_h3_basics (F := F)) with
    ⟨_, _, _, _, _, _, hcoord, _, _, _, _, _⟩
  exact hcoord p hp

def reductionExtraAux_siegelCoordRegion (P : Set (InfinitePlace F → ℂ)) (B c : ℝ) : Set (Coord F) :=
  {p | (fun w => (p w).1) ∈ P ∧ IsBalancedHeights F B (fun w => (p w).2) ∧
    c ≤ ∏ w : InfinitePlace F, (p w).2}

theorem reductionExtraAux_balancedHeights_measurableSet (B : ℝ) :
    MeasurableSet {y : InfinitePlace F → ℝ | IsBalancedHeights F B y} := by
  have hpos : MeasurableSet {y : InfinitePlace F → ℝ | ∀ w, 0 < y w} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w => measurableSet_Ioi.preimage (measurable_pi_apply w)
  have hlog (w : InfinitePlace F) : Measurable (fun y : InfinitePlace F → ℝ => Real.log (y w)) :=
    Real.measurable_log.comp (measurable_pi_apply w)
  have hsum : Measurable (fun y : InfinitePlace F → ℝ =>
      ∑ w : InfinitePlace F, Real.log (y w)) :=
    Finset.measurable_fun_sum Finset.univ (fun w hw => hlog w)
  have hbalFun (w : InfinitePlace F) : Measurable (fun y : InfinitePlace F → ℝ =>
      |Real.log (y w) - (placeCount F)⁻¹ *
        ∑ w' : InfinitePlace F, Real.log (y w')|) :=
    ((hlog w).sub (measurable_const.mul hsum)).abs
  have hbal : MeasurableSet {y : InfinitePlace F → ℝ |
      ∀ w, |Real.log (y w) - (placeCount F)⁻¹ *
        ∑ w' : InfinitePlace F, Real.log (y w')| ≤ B} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun w => measurableSet_Iic.preimage (hbalFun w)
  change MeasurableSet ({y : InfinitePlace F → ℝ | ∀ w, 0 < y w} ∩
    {y : InfinitePlace F → ℝ | ∀ w, |Real.log (y w) - (placeCount F)⁻¹ *
      ∑ w' : InfinitePlace F, Real.log (y w')| ≤ B})
  exact hpos.inter hbal

theorem reductionExtraAux_siegelCoordRegion_measurableSet (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (B c : ℝ) : MeasurableSet (reductionExtraAux_siegelCoordRegion P B c) := by
  have hhor : Measurable (fun p : Coord F => fun w => (p w).1) := by
    apply measurable_pi_iff.mpr
    intro w
    exact measurable_fst.comp (measurable_pi_apply w)
  have hy : Measurable (fun p : Coord F => fun w => (p w).2) := by
    apply measurable_pi_iff.mpr
    intro w
    exact measurable_snd.comp (measurable_pi_apply w)
  have hprod : Measurable (fun p : Coord F => ∏ w : InfinitePlace F, (p w).2) := by
    simpa using Finset.measurable_fun_prod Finset.univ
      (fun w hw => measurable_snd.comp (measurable_pi_apply w))
  have hlow : MeasurableSet {p : Coord F | c ≤ ∏ w : InfinitePlace F, (p w).2} :=
    measurableSet_Ici.preimage hprod
  dsimp [reductionExtraAux_siegelCoordRegion]
  change MeasurableSet ((fun p : Coord F => fun w => (p w).1) ⁻¹' P ∩
    ((fun p : Coord F => fun w => (p w).2) ⁻¹'
      {y : InfinitePlace F → ℝ | IsBalancedHeights F B y} ∩
    {p : Coord F | c ≤ ∏ w : InfinitePlace F, (p w).2}))
  exact (hP.preimage hhor).inter
    ((reductionExtraAux_balancedHeights_measurableSet (F := F) B).preimage hy |>.inter hlow)

theorem reductionExtraAux_siegelSet_eq_coords_preimage (P : Set (InfinitePlace F → ℂ)) (B c : ℝ) :
    siegelSet F P B c = (coordsX F) ⁻¹' reductionExtraAux_siegelCoordRegion P B c := by
  ext z
  constructor
  · rintro ⟨x, y, hz, hx, hbal, hlo⟩
    have hcoord : coordsX F z = fun w => (x w, y w) := by
      rw [hz]
      exact reductionExtraAux_coordsX_ptX'_eq x y hbal.1
    have hN := reductionExtraAux_normHeight_ptX'_eq x y hbal.1
    refine ⟨?_, ?_, ?_⟩
    · simpa [hcoord] using hx
    · simpa [hcoord] using hbal
    · have hp : c ≤ ∏ w : InfinitePlace F, y w := by simpa [hN] using hlo
      simpa [hcoord] using hp
  · rintro ⟨hx, hbal, hlo⟩
    let x : InfinitePlace F → ℂ := fun w => (coordsX F z w).1
    let y : InfinitePlace F → ℝ := fun w => (coordsX F z w).2
    have hbalY : IsBalancedHeights F B y := by simpa [y] using hbal
    have hrec := reductionExtraAux_ptX_coordsX (F := F) z
    have hN := reductionExtraAux_normHeight_ptX'_eq x y hbalY.1
    refine ⟨x, y, ?_, ?_, hbalY, ?_⟩
    · calc
        z = ptX F (coordsX F z) := hrec.symm
        _ = ptX' F x y := rfl
    · simpa [x] using hx
    · simpa [y, hN] using hlo

theorem reductionExtraAux_measurableSet_siegelSet (P : Set (InfinitePlace F → ℂ))
    (hP : MeasurableSet P) (B c : ℝ) : MeasurableSet (siegelSet F P B c) := by
  rw [reductionExtraAux_siegelSet_eq_coords_preimage (F := F) P B c]
  exact (reductionExtraAux_siegelCoordRegion_measurableSet (F := F) P hP B c).preimage
    (reductionExtraAux_coordsX_measurable (F := F))

def reductionExtraAux_realCoordSeq (ws : List (InfinitePlace F)) (p : Coord F) : List ℝ :=
  ws.flatMap fun w => [(p w).1.re, (p w).1.im, (p w).2]

def reductionExtraAux_lexLEList (l m : List ℝ) : Prop :=
  l = m ∨ List.Lex (· < ·) l m

theorem reductionExtraAux_lexLEList_cons (a b : ℝ) (l m : List ℝ) :
    reductionExtraAux_lexLEList (a :: l) (b :: m) ↔ a < b ∨ a = b ∧ reductionExtraAux_lexLEList l m := by
  constructor
  · rintro (hEq | hLex)
    · simp only [List.cons.injEq] at hEq
      exact Or.inr ⟨hEq.1, Or.inl hEq.2⟩
    · cases hLex with
      | rel hlt => exact Or.inl hlt
      | cons htail => exact Or.inr ⟨rfl, Or.inr htail⟩
  · rintro (hlt | ⟨hab, htail⟩)
    · exact Or.inr (List.Lex.rel hlt)
    · subst b
      rcases htail with hEq | hLex
      · subst m
        exact Or.inl rfl
      · exact Or.inr (List.Lex.cons hLex)

theorem reductionExtraAux_measurableSet_lexCoordSeq (ws : List (InfinitePlace F)) :
    MeasurableSet {p : Coord F × Coord F |
      reductionExtraAux_lexLEList (reductionExtraAux_realCoordSeq ws p.1) (reductionExtraAux_realCoordSeq ws p.2)} := by
  induction ws with
  | nil => simp [reductionExtraAux_realCoordSeq, reductionExtraAux_lexLEList]
  | cons w ws ih =>
    have h1 : Measurable (fun p : Coord F × Coord F => (p.1 w).1.re) := by fun_prop
    have h1' : Measurable (fun p : Coord F × Coord F => (p.2 w).1.re) := by fun_prop
    have h2 : Measurable (fun p : Coord F × Coord F => (p.1 w).1.im) := by fun_prop
    have h2' : Measurable (fun p : Coord F × Coord F => (p.2 w).1.im) := by fun_prop
    have h3 : Measurable (fun p : Coord F × Coord F => (p.1 w).2) := by fun_prop
    have h3' : Measurable (fun p : Coord F × Coord F => (p.2 w).2) := by fun_prop
    have hlt1 : MeasurableSet {p : Coord F × Coord F | (p.1 w).1.re < (p.2 w).1.re} :=
      measurableSet_lt h1 h1'
    have heq1 : MeasurableSet {p : Coord F × Coord F | (p.1 w).1.re = (p.2 w).1.re} :=
      measurableSet_eq_fun h1 h1'
    have hlt2 : MeasurableSet {p : Coord F × Coord F | (p.1 w).1.im < (p.2 w).1.im} :=
      measurableSet_lt h2 h2'
    have heq2 : MeasurableSet {p : Coord F × Coord F | (p.1 w).1.im = (p.2 w).1.im} :=
      measurableSet_eq_fun h2 h2'
    have hlt3 : MeasurableSet {p : Coord F × Coord F | (p.1 w).2 < (p.2 w).2} :=
      measurableSet_lt h3 h3'
    have heq3 : MeasurableSet {p : Coord F × Coord F | (p.1 w).2 = (p.2 w).2} :=
      measurableSet_eq_fun h3 h3'
    change MeasurableSet {p : Coord F × Coord F |
      reductionExtraAux_lexLEList ([((p.1 w).1.re), (p.1 w).1.im, (p.1 w).2] ++ reductionExtraAux_realCoordSeq ws p.1)
        ([((p.2 w).1.re), (p.2 w).1.im, (p.2 w).2] ++ reductionExtraAux_realCoordSeq ws p.2)}
    simp only [reductionExtraAux_lexLEList_cons, List.cons_append]
    exact hlt1.union (heq1.inter (hlt2.union (heq2.inter
      (hlt3.union (heq3.inter ih)))))

theorem reductionExtraAux_measurableSet_coordLexLE :
    MeasurableSet {p : Coord F × Coord F | coordLexLE F p.1 p.2} := by
  simpa [coordLexLE, realCoordList, reductionExtraAux_realCoordSeq, reductionExtraAux_lexLEList] using
    reductionExtraAux_measurableSet_lexCoordSeq (F := F) (Finset.univ.toList)

theorem reductionExtraAux_realCoordSeq_injective_on (ws : List (InfinitePlace F))
    (p q : Coord F) (h : reductionExtraAux_realCoordSeq ws p = reductionExtraAux_realCoordSeq ws q) :
    ∀ w ∈ ws, p w = q w := by
  induction ws with
  | nil => intro w hw; simp at hw
  | cons w ws ih =>
    have hHead : [(p w).1.re, (p w).1.im, (p w).2] =
        [(q w).1.re, (q w).1.im, (q w).2] := by
      simpa [reductionExtraAux_realCoordSeq] using congrArg (List.take 3) h
    have hTail : reductionExtraAux_realCoordSeq ws p = reductionExtraAux_realCoordSeq ws q := by
      simpa [reductionExtraAux_realCoordSeq] using congrArg (List.drop 3) h
    have hparts := hHead
    simp only [List.cons.injEq] at hparts
    rcases hparts with ⟨hre, him, hrest⟩
    have hy := hrest.1
    have hcomplex : (p w).1 = (q w).1 := Complex.ext hre him
    have hplace : p w = q w := Prod.ext hcomplex hy
    intro w' hw'
    rcases List.mem_cons.mp hw' with rfl | hw'
    · exact hplace
    · exact ih hTail w' hw'

theorem reductionExtraAux_realCoordList_injective : Function.Injective (realCoordList F) := by
  intro p q hpq
  have hseq : reductionExtraAux_realCoordSeq (Finset.univ.toList) p = reductionExtraAux_realCoordSeq (Finset.univ.toList) q := by
    simpa [realCoordList, reductionExtraAux_realCoordSeq] using hpq
  funext w
  apply reductionExtraAux_realCoordSeq_injective_on (Finset.univ.toList) p q hseq w
  simp

theorem reductionExtraAux_coordLexLE_iff_listLE (p q : Coord F) :
    coordLexLE F p q ↔ realCoordList F p ≤ realCoordList F q := by
  change (realCoordList F p = realCoordList F q ∨
    List.Lex (· < ·) (realCoordList F p) (realCoordList F q)) ↔ _
  rw [le_iff_lt_or_eq]
  constructor
  · rintro (heq | hlex)
    · exact Or.inr heq
    · exact Or.inl ((List.lt_iff_lex_lt _ _).2 hlex)
  · rintro (hlt | heq)
    · exact Or.inr ((List.lt_iff_lex_lt _ _).1 hlt)
    · exact Or.inl heq

theorem reductionExtraAux_continuous_h3_action (g : SL(2,ℂ)) :
    Continuous (fun z : H3 => g • z) := by
  have hmul : Continuous (fun h : SL(2,ℂ) => g * h) := by
    apply Continuous.subtype_mk
    change Continuous (fun h : SL(2,ℂ) =>
      (g : Matrix (Fin 2) (Fin 2) ℂ) * (h : Matrix (Fin 2) (Fin 2) ℂ))
    exact continuous_const.mul continuous_subtype_val
  apply (QuotientGroup.isQuotientMap_mk SU2).continuous_iff.mpr
  exact continuous_quotient_mk'.comp hmul

theorem reductionExtraAux_continuousSL2FAction (g : SL(2,F)) :
    Continuous (fun z : X F => g • z) := by
  apply continuous_pi
  intro w
  exact (reductionExtraAux_continuous_h3_action (toInf F g w)).comp (continuous_apply w)

theorem reductionExtraAux_siegelUnion_measurable (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex]
    (d : SiegelData F Γ) : MeasurableSet (SiegelData.unionSet F d) := by
  classical
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  letI : OpensMeasurableSpace (X F) := reductionExtraAux_opensMeasurable_X (F := F)
  letI : Fintype d.ι := d.fintype
  have hrepr : SiegelData.unionSet F d =
      ⋃ i : d.ι, (fun z : X F => (d.σ i)⁻¹ • z) ⁻¹' SiegelData.setAt F d i := by
    ext z
    simp only [SiegelData.unionSet, Set.mem_setOf_eq, Set.mem_iUnion, Set.mem_preimage]
    constructor
    · rintro ⟨i, x, hx, rfl⟩
      refine ⟨i, ?_⟩
      simpa using hx
    · rintro ⟨i, hx⟩
      exact ⟨i, (d.σ i)⁻¹ • z, hx, by simp⟩
  rw [hrepr]
  apply MeasurableSet.iUnion
  intro i
  have hset : MeasurableSet (SiegelData.setAt F d i) := by
    simpa [SiegelData.setAt] using
      (reductionExtraAux_measurableSet_siegelSet (F := F) (d.P i) (d.P_measurable i)
        (2 * d.B i) (SiegelData.lowerHeight F d i))
  exact hset.preimage ((reductionExtraAux_continuousSL2FAction (F := F) ((d.σ i)⁻¹)).measurable)

theorem reductionExtraAux_fundamentalDomainCandidate_measurable
    (Γ : Subgroup SL(2,𝓞 F)) [Γ.FiniteIndex] (d : SiegelData F Γ) :
    MeasurableSet (fundamentalDomainCandidate F Γ (SiegelData.unionSet F d)) := by
  classical
  letI : BorelSpace (X F) := reductionExtraAux_borelSpace_X (F := F)
  letI : OpensMeasurableSpace (X F) := reductionExtraAux_opensMeasurable_X (F := F)
  let S := SiegelData.unionSet F d
  have hS : MeasurableSet S := reductionExtraAux_siegelUnion_measurable Γ d
  letI : Countable (𝓞 F) := Finsupp.Countable.of_moduleFinite (R := ℤ) (M := 𝓞 F)
  have hrow : (Set.univ : Set (Fin 2 → 𝓞 F)).Countable := by
    simpa using (Set.countable_univ_pi (π := fun _ : Fin 2 => 𝓞 F)
      (s := fun _ => Set.univ) (fun _ => Set.countable_univ))
  have hmatrix : (Set.univ : Set (Fin 2 → Fin 2 → 𝓞 F)).Countable := by
    simpa using (Set.countable_univ_pi (π := fun _ : Fin 2 => Fin 2 → 𝓞 F)
      (s := fun _ => Set.univ) (fun _ => hrow))
  letI : Countable (Matrix (Fin 2) (Fin 2) (𝓞 F)) := Set.countable_univ_iff.mp hmatrix
  have hSL : {A : Matrix (Fin 2) (Fin 2) (𝓞 F) | A.det = 1}.Countable :=
    Set.Countable.mono (Set.subset_univ _) Set.countable_univ
  letI : Countable (SL(2,𝓞 F)) := hSL.to_subtype
  have hΓ : (Γ : Set SL(2,𝓞 F)).Countable :=
    Set.Countable.mono (Set.subset_univ _) Set.countable_univ
  letI : Countable Γ := hΓ.to_subtype
  have hCond (γ : Γ) : MeasurableSet {z : X F |
      ((γ : SL(2,𝓞 F)) • z ∈ S →
        coordLexLE F (coordsX F z) (coordsX F ((γ : SL(2,𝓞 F)) • z)))} := by
    have hact : Measurable (fun z : X F => (γ : SL(2,𝓞 F)) • z) :=
      (reductionExtraAux_continuousSL2FAction (F := F) (toSLF F (γ : SL(2,𝓞 F)))).measurable
    have htrans : MeasurableSet {z : X F | (γ : SL(2,𝓞 F)) • z ∈ S} :=
      hS.preimage hact
    have hpair : Measurable (fun z : X F =>
        (coordsX F z, coordsX F ((γ : SL(2,𝓞 F)) • z))) :=
      (reductionExtraAux_coordsX_measurable (F := F)).prodMk
        ((reductionExtraAux_coordsX_measurable (F := F)).comp hact)
    have hlex : MeasurableSet {z : X F |
        coordLexLE F (coordsX F z) (coordsX F ((γ : SL(2,𝓞 F)) • z))} :=
      reductionExtraAux_measurableSet_coordLexLE.preimage hpair
    have heq : {z : X F | ((γ : SL(2,𝓞 F)) • z ∈ S →
        coordLexLE F (coordsX F z) (coordsX F ((γ : SL(2,𝓞 F)) • z)))} =
        {z | (γ : SL(2,𝓞 F)) • z ∈ S}ᶜ ∪
          {z | coordLexLE F (coordsX F z) (coordsX F ((γ : SL(2,𝓞 F)) • z))} := by
      ext z
      by_cases hz : (γ : SL(2,𝓞 F)) • z ∈ S <;> simp [hz]
    rw [heq]
    exact htrans.compl.union hlex
  simp only [fundamentalDomainCandidate, Set.setOf_and, Set.ofPred_forall]
  exact hS.inter (MeasurableSet.iInter hCond)


end ArtinPrimitiveRoots.A1.Spec
