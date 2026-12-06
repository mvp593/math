/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateOrderSchedule
import IntegerFactoring.ObservationMinor
import IntegerFactoring.RootAlignment
import IntegerFactoring.RoundedMinorStability

namespace IntegerFactoring

open scoped Matrix

private theorem zip_ofFn_same {α β : Type*} {n : Nat} (f : Fin n → α) (g : Fin n → β) :
    (List.ofFn f).zip (List.ofFn g) = List.ofFn (fun i => (f i, g i)) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [List.ofFn_succ, List.zip_cons_cons, ih]

private theorem scaledPoint_zip_error {point : ScaledRelationPoint} {d Q T : Nat} {x y : Fin d → ℚ}
    (hlen : point.2.length = d) (hpoint : rationalizeRelationPoint point = List.ofFn y)
    (hden : ∀ i, (x i).den ≤ Q) (hnear : ∀ i, |(y i : ℝ) - (x i : ℝ)| ≤ 1 / (T : ℝ)) :
    ∀ ⦃a : Int⦄ ⦃q : ℚ⦄, (a, q) ∈ point.2.zip (List.ofFn x) →
      q.den ≤ Q ∧ |(a : ℝ) / (point.1 : ℝ) - (q : ℝ)| ≤ 1 / (T : ℝ) := by
  let z (i : Fin d) : Int := point.2[i.val]?.getD 0
  have hraw : List.ofFn z = point.2 := ofFn_getD_of_length point.2 0 hlen
  have hy (i : Fin d) : (z i : ℚ) / (point.1 : ℚ) = y i := by
    apply congrFun (f := fun i => (z i : ℚ) / (point.1 : ℚ))
    apply List.ofFn_injective
    calc
      _ = (List.ofFn z).map (fun a : Int => (a : ℚ) / (point.1 : ℚ)) :=
        (List.map_ofFn (f := z) (g := fun a : Int => (a : ℚ) / (point.1 : ℚ))).symm
      _ = rationalizeRelationPoint point := by simp only [hraw, rationalizeRelationPoint]
      _ = _ := hpoint
  intro a q h
  rw [← hraw, zip_ofFn_same] at h
  obtain ⟨i, he⟩ := List.mem_ofFn.mp h
  have ha := congrArg Prod.fst he
  have hq := congrArg Prod.snd he
  change z i = a at ha
  change x i = q at hq
  have hn := hnear i
  rw [← hy i, ha, hq] at hn
  exact ⟨hq ▸ hden i, by simpa only [Rat.cast_div, Rat.cast_intCast] using hn⟩

/-- A nonsingular selected minor gives an actual solver result. A uniform
error bound on its rational solution then suffices for order reconstruction. -/
theorem candidateMinorOrder_of_nonsingular {n target cap Q T : Nat} {family : AffineRelationFamily}
    {rows minor : List RelationEquation} {indices : List Nat}
    (hminor : minor = selectLogarithmicMinor rows indices) (hsize : indices.length = rows.length)
    (hn : 1 < n) (hfamily : family.1 ≠ 0) (hT : 2 * Q * Q < T)
    (x : Fin minor.length → ℚ) (hden : ∀ i, (x i).den ≤ Q)
    (hdet : (relationSquareMatrix minor).det ≠ 0)
    (hnear : ∀ y, relationSquareMatrix minor *ᵥ y = relationSquareRhs minor →
      ∀ i, |(y i : ℝ) - (x i : ℝ)| ≤ 1 / (T : ℝ))
    (hcap : 2 * (family.1.natAbs * commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))) ≤ cap)
    (neutral : ZMod n)
    (hleft : ((target : ZMod n) ^
      (family.1.natAbs * commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))) * neutral) ^ 2 = 1)
    (hright : neutral ^ 2 = 1) :
    candidateMinorOrder n target cap family rows Q T indices =
      some (2 * (family.1.natAbs * commonDenominator ((List.ofFn x).map fun q => (q.num, q.den)))) := by
  have hmSize : minor.length = indices.length := by simp [hminor, selectLogarithmicMinor, hsize]
  have hmWidth : ∀ row ∈ minor, row.1.length = minor.length := by
    intro row hr
    rw [hmSize]
    exact selectLogarithmicMinor_width (hminor ▸ hr)
  obtain ⟨point, hsolve⟩ := solveRelationSystem_of_square_det_ne_zero hmWidth hdet []
  obtain ⟨y, hy, hySolve⟩ := solveRelationSystem_square_solution hmWidth hsolve
  have hlen : point.2.length = minor.length := (solveRelationSystem_sound hsolve).2.1
  have hslots : solveRelationSystemSlots (List.replicate indices.length true)
      (selectLogarithmicMinor rows indices) [] = some point := by
    rw [← hminor, solveRelationSystemSlots_rectangular]
    · simpa only [List.length_replicate, ← hmSize] using hsolve
    · intro row hr
      simpa only [List.length_replicate, ← hmSize] using hmWidth row hr
  exact candidateMinorOrder_of_real_error hn hfamily hsize hslots hT
    (by simpa only [List.length_ofFn] using hlen) (scaledPoint_zip_error hlen hy hden (hnear y hySolve))
    hcap neutral hleft hright

/-- Cast the rounded minor's exact rational equation into the real error model. -/
theorem relationSquareSolution_real {minor : List RelationEquation} {y : Fin minor.length → ℚ}
    (h : relationSquareMatrix minor *ᵥ y = relationSquareRhs minor) :
    (relationSquareMatrix minor).map (Rat.castHom ℝ) *ᵥ (fun i => (y i : ℝ)) =
      fun i => (relationSquareRhs minor i : ℝ) := by
  funext i
  simpa only [Rat.coe_castHom, Function.comp_def, h] using
    (RingHom.map_mulVec (Rat.castHom ℝ) (relationSquareMatrix minor) y i).symm

theorem relationSquareDet_ne_zero_of_real {minor : List RelationEquation}
    (h : ((relationSquareMatrix minor).map (Rat.castHom ℝ)).det ≠ 0) :
    (relationSquareMatrix minor).det ≠ 0 := by
  intro hz
  apply h
  have hcast : ((relationSquareMatrix minor).map (Rat.castHom ℝ)).det =
      ((relationSquareMatrix minor).det : ℝ) := (Rat.cast_det (relationSquareMatrix minor)).symm
  rw [hcast, hz, Rat.cast_zero]

/-- Bound the inverse of the paired Helmert gap by a binary power. -/
theorem pairedUnitGap_pow_lower (degree dimension : Nat) (hd : 0 < degree) :
    1 / (2 : ℝ) ^ (dimension * pairedUnitGapBits degree) ≤
      (Real.log 2 / (4 * (degree : ℝ) * ((degree : ℝ) + 1))) ^ dimension := by
  let z := (degree + 1).size
  let D := 4 * (degree : ℝ) * ((degree : ℝ) + 1)
  have hd' : (0 : ℝ) < degree := by exact_mod_cast hd
  have hD : 0 < D := by dsimp only [D]; positivity
  have hdeg : (degree : ℝ) + 1 ≤ (2 : ℝ) ^ z := by
    change ((degree : ℝ) + 1) ≤ (2 : ℝ) ^ (degree + 1).size
    exact_mod_cast (Nat.lt_size_self (degree + 1)).le
  have hdeg' : (degree : ℝ) ≤ (2 : ℝ) ^ z := by linarith only [hdeg]
  have hupper : D ≤ (2 : ℝ) ^ (2 * z + 2) := by
    calc
      _ ≤ 4 * (2 : ℝ) ^ z * (2 : ℝ) ^ z :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdeg' (by norm_num)) hdeg (by positivity) (by positivity)
      _ = _ := by
        rw [show 2 * z + 2 = 2 + z + z by omega, pow_add, pow_add]
        norm_num
  have hlog : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    norm_num at h ⊢
    exact h
  have hgap : 1 / (2 : ℝ) ^ pairedUnitGapBits degree ≤ Real.log 2 / D := by
    calc
      _ = (1 / 2 : ℝ) / (2 : ℝ) ^ (2 * z + 2) := by
        change 1 / (2 : ℝ) ^ (2 * z + 3) = _
        rw [div_div, ← pow_succ']
      _ ≤ (1 / 2 : ℝ) / D := div_le_div_of_nonneg_left (by norm_num) hD hupper
      _ ≤ _ := div_le_div_of_nonneg_right hlog hD.le
  simpa only [div_pow, one_pow, ← pow_mul, Nat.mul_comm (pairedUnitGapBits degree) dimension] using
    pow_le_pow_left₀ (by positivity : 0 ≤ 1 / (2 : ℝ) ^ pairedUnitGapBits degree) hgap dimension

/-- The number of dyadic bits lost to a finite affine direction follows
from the actual coefficient heights and lengths of the built family. -/
theorem buildAffineRelationFamily_observationMass {width inputBits : Nat} {rows : List RelationEquation}
    {family : AffineRelationFamily}
    (hwidth : ∀ row ∈ rows, row.1.length = width)
    (hheight : ∀ row ∈ rows, ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ 2 ^ inputBits)
    (h : buildAffineRelationFamily width rows = some family) :
    let pivotBits := (width.size + inputBits) * width + 1
    let bits := width * (pivotBits + (width + 1).size + 2)
    let mass := (2 : ℝ) ^ (width.size + bits)
    (family.2.1.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass ∧
      ∀ v ∈ family.2.2, (v.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass := by
  intro pivotBits bits mass
  obtain ⟨_, hbase, hdirs⟩ := buildAffineRelationFamily_height hwidth hheight h
  obtain ⟨_, hwbase, _, hwdirs⟩ := buildAffineRelationFamily_sound h
  have hw : (width : ℝ) ≤ (2 : ℝ) ^ width.size := by
    exact_mod_cast (Nat.lt_size_self width).le
  have bound (v : List Int) (hv : v.length = width) (hc : ∀ a ∈ v, a.natAbs ≤ 2 ^ bits) :
      (v.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass := by
    apply (observationWeight_le_of_natAbs v (2 ^ bits) hc).trans
    dsimp only [mass]
    rw [hv, Nat.cast_pow, Nat.cast_ofNat, pow_add]
    exact mul_le_mul_of_nonneg_right hw (by positivity)
  exact ⟨bound _ hwbase hbase, fun v hv => bound v (hwdirs v hv).1 (hdirs v hv)⟩

private theorem candidateMarkedRows_binaryEntries {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation}
    (hm : candidateMarkedRows n target fields = some (marks, rows)) :
    ∀ row ∈ rows, ∀ a ∈ augmentedCoefficients row, a.natAbs ≤ 2 ^ (0 : Nat) := by
  intro row hr a ha
  obtain ⟨hR, hL⟩ := candidateMarkedRows_coeff_le_one hm row hr
  change a ∈ row.2 :: row.1 at ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact hR
  · exact hL a ha

/-- Actual marked finite equations have binary coefficients and targets.
Their observed base and directions use this budget with zero input bits. -/
theorem candidateFiniteFamily_observationMass {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (h : candidateFiniteFamily n target fields = some (marks, family)) :
    let mass := (2 : ℝ) ^ affineObservationMassBits marks.length 0
    (family.2.1.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass ∧
      ∀ v ∈ family.2.2, (v.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass := by
  unfold candidateFiniteFamily at h
  obtain ⟨⟨actualMarks, rows⟩, hm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨actualFamily, hf, he⟩ := Option.bind_eq_some_iff.mp h
  change some (actualMarks, actualFamily) = some (marks, family) at he
  cases Option.some.inj he
  exact buildAffineRelationFamily_observationMass (candidateMarkedRows_width hm)
    (candidateMarkedRows_binaryEntries hm) hf

theorem candidateFiniteFamily_scale_le {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation} {family : AffineRelationFamily}
    (hm : candidateMarkedRows n target fields = some (marks, rows))
    (hf : candidateFiniteFamily n target fields = some (marks, family)) :
    family.1.natAbs ≤ 2 ^ affineObservationMassBits marks.length 0 := by
  have h := (buildAffineRelationFamily_height (candidateMarkedRows_width hm)
    (candidateMarkedRows_binaryEntries hm) (candidateFiniteFamily_build hm hf)).1
  refine Nat.le_trans h (Nat.pow_le_pow_right (by decide) ?_)
  unfold affineObservationMassBits
  exact Nat.le_add_left _ _

/-- The field width bounds the raw log coordinates. Applying the actual
base and direction coefficient bounds gives the common schedule envelope. -/
theorem candidateExactMinor_entry_envelope {n target dim : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {rows : List RelationEquation} {family : AffineRelationFamily}
    (hm : candidateMarkedRows n target fields = some (marks, rows))
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (hd : 2 ≤ factoringDegree (factoringLog n))
    (roots : Bool → Fin (factoringDegree (factoringLog n)) → ℝ)
    (hroot : ∀ side j, roots side j ∈ dyadicBracketInterval (candidateInitialBracket
      (factoringDegree (factoringLog n)) (factoringWidth (factoringLog n)) side j.val
      (factoringBracketBits (factoringLog n))))
    (indices : List Nat) (hlen : indices.length = dim) (hindices : ∀ k ∈ indices, k < family.2.2.length) :
    let H := (2 : ℝ) ^ candidateOrderEntryBits (factoringLog n) marks.length
    let values (i : Fin dim) := List.ofFn (fun j : Fin marks.length => exactCandidateLogEntry roots marks[j].1 i.val)
    (∀ i j, |exactCandidateMinorMatrix family indices values i j| ≤ H) ∧
      ∀ i, |-realObservationDot family.2.1 (values i)| ≤ H := by
  intro H values
  let bits := factoringLog n
  let upper := 10000 * factoringHeight bits
  let L := (2 : ℝ) ^ (upper.size + 1)
  let mass := (2 : ℝ) ^ affineObservationMassBits marks.length 0
  have hL : 0 ≤ L := by dsimp only [L]; positivity
  obtain ⟨hbase, hdirs⟩ := candidateFiniteFamily_observationMass hf
  have hH : H = mass * L := by
    dsimp only [H, candidateOrderEntryBits, bits, mass, L, upper]
    rw [pow_add]
  have hval (i : Fin dim) (j : Fin marks.length) : |exactCandidateLogEntry roots marks[j].1 i.val| ≤ L := by
    have hmem := List.getElem_mem (l := marks) j.isLt
    have hmem' : marks[j] ∈ candidateRelationColumns n (candidateSieveModulus n fields) fields
        (candidateFactorBase n (candidateSieveModulus n fields)) :=
      Eq.mp (congrArg (fun xs => marks[j] ∈ xs) (candidateMarkedRows_data hm).1) hmem
    obtain ⟨a, ha, he⟩ := candidateRelationColumns_markPoint hmem'
    rw [he]
    have hlog := exactCandidateLogEntry_abs_le hd ha roots hroot i.val
    refine hlog.trans ?_
    change 2 * (10000 * (factoringHeight bits : ℝ)) ≤ (2 : ℝ) ^ (upper.size + 1)
    have hu : (upper : ℝ) ≤ (2 : ℝ) ^ upper.size := by exact_mod_cast (Nat.lt_size_self upper).le
    rw [pow_succ']
    simpa only [upper, Nat.cast_mul, Nat.cast_ofNat] using
      mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2)
  have bound (i : Fin dim) (v : List Int) (hv : (v.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass) :
      |realObservationDot v (values i)| ≤ H := by
    rw [hH]
    have hvec : ∀ a ∈ values i, |a| ≤ L := by
      intro a ha
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
      exact hval i j
    exact (realObservationDot_abs_le v (values i) hL hvec).trans (mul_le_mul_of_nonneg_right hv hL)
  constructor
  · intro i j
    have hj : j.val < indices.length := hlen.symm ▸ j.isLt
    have hk := hindices indices[j.val] (List.getElem_mem hj)
    simp only [exactCandidateMinorMatrix, List.getElem?_eq_getElem hj, Option.getD_some,
      List.getElem?_eq_getElem hk]
    exact bound i _ (hdirs _ (List.getElem_mem hk))
  · intro i
    rw [abs_neg]
    exact bound i _ hbase

theorem affineObservationMassBits_mono {a b c : Nat} (h : a ≤ b) :
    affineObservationMassBits a c ≤ affineObservationMassBits b c := by
  have hs := Nat.size_le_size h
  have hs' := Nat.size_le_size (Nat.add_le_add_right h 1)
  unfold affineObservationMassBits
  have hprod := Nat.mul_le_mul (Nat.add_le_add_right hs c) h
  exact Nat.add_le_add hs
    (Nat.mul_le_mul h (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add_right hprod 1) hs') 2))

/-- Extra input bits equal to the mass bit bound compensate for summing
over the affine coefficients. -/
theorem observationError_mul_mass {eps : ℝ} (massBits precision : Nat)
    (h : eps ≤ 1 / (2 : ℝ) ^ (massBits + precision)) :
    (2 : ℝ) ^ massBits * eps ≤ 1 / (2 : ℝ) ^ precision := by
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
  calc
    _ = ((2 : ℝ) ^ massBits * 1) / ((2 : ℝ) ^ massBits * (2 : ℝ) ^ precision) := by
      rw [pow_add, mul_one_div, mul_one]
    _ = _ := mul_div_mul_left _ _ (by positivity)

/-- The selected square system inherits the affine error bound. Each selected
column corresponds to its original direction index in the affine family. -/
theorem selectedCandidateMinor_error {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily} {precision : List Bool}
    {terms logBits weightBits : Nat} {columns : List (List Int)}
    {rows : List RelationEquation} {indices : List Nat}
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (hc : candidateArchimedeanColumns n fields marks precision terms logBits weightBits = some columns)
    (h : candidateLogSystem n target fields precision terms logBits weightBits = some (family, rows))
    (hsize : indices.length = rows.length)
    (hindices : ∀ k ∈ indices, k < family.2.2.length)
    (values : Nat → Fin marks.length → ℝ) {eps mass : ℝ} (heps : 0 ≤ eps)
    (hclose : ∀ i < rows.length, ∀ j : Fin marks.length,
      |(((columns[j.val]?.getD [])[i]?.getD 0 : Int) : ℝ) / (2 : ℝ) ^ logBits - values i j| ≤ eps)
    (hdirs : ∀ z ∈ family.2.2, (z.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass)
    (hbase : (family.2.1.map (fun (a : Int) => |(a : ℝ)|)).sum ≤ mass) :
    let minor := selectLogarithmicMinor rows indices
    let B := exactCandidateMinorMatrix family indices (fun i : Fin minor.length => List.ofFn (values i.val))
    let b (i : Fin minor.length) := -realObservationDot family.2.1 (List.ofFn (values i.val))
    (∀ i j, |((relationSquareMatrix minor) i j : ℝ) / (2 : ℝ) ^ logBits - B i j| ≤ mass * eps) ∧
    (∀ i, |(relationSquareRhs minor i : ℝ) / (2 : ℝ) ^ logBits - b i| ≤ mass * eps) := by
  intro minor B b
  obtain ⟨out, hout, hlen, _⟩ := candidateLogSystem_of_columns hf hc
  have he : rows = out := congrArg Prod.snd (Option.some.inj (h.symm.trans hout))
  have hrows : rows.length = 2 * (factoringDegree (factoringLog n) - 1) := by
    rw [he]
    exact hlen
  have hminor : minor.length = rows.length := by simp [minor, selectLogarithmicMinor]
  have hi (i : Fin minor.length) : i.val < rows.length := hminor ▸ i.isLt
  have hrow (i : Fin minor.length) : minor[i] =
      (indices.map (fun k => (rows[i.val]'(hi i)).1[k]?.getD 0), (rows[i.val]'(hi i)).2) := by
    cases i with
    | mk i hi' =>
      simp only [minor, selectLogarithmicMinor] at hi' ⊢
      simp only [Fin.getElem_fin, List.getElem_map]
  have herr (i : Fin minor.length) :=
    candidateLogSystem_row_error hf hc h i.val (hrows ▸ hi i) (values i.val) heps (hclose i.val (hi i))
  constructor
  · intro i j
    have hj : j.val < indices.length := hsize.symm ▸ hi j
    let k := indices[j.val]
    have hk : k < family.2.2.length := hindices k (List.getElem_mem hj)
    have ha : relationSquareMatrix minor i j =
        (((rows[i.val]?.getD ([], 0)).1[k]?.getD 0 : Int) : ℚ) := by
      unfold relationSquareMatrix
      rw [hrow i]
      change (((indices.map (fun l => (rows[i.val]'(hi i)).1[l]?.getD 0))[j.val]?.getD 0 : Int) : ℚ) = _
      rw [List.getElem?_map, List.getElem?_eq_getElem hj, Option.map_some,
        List.getElem?_eq_getElem (hi i), Option.getD_some, Option.getD_some]
    have hb : B i j = realObservationDot family.2.2[k] (List.ofFn (values i.val)) := by
      dsimp only [B, exactCandidateMinorMatrix]
      rw [List.getElem?_eq_getElem hj, Option.getD_some, List.getElem?_eq_getElem hk, Option.getD_some]
    rw [ha, Rat.cast_intCast, hb]
    exact ((herr i).1 k hk).trans
      (mul_le_mul_of_nonneg_right (hdirs _ (List.getElem_mem hk)) heps)
  · intro i
    have hread : relationSquareRhs minor i = (((rows[i.val]?.getD ([], 0)).2 : Int) : ℚ) := by
      unfold relationSquareRhs
      rw [hrow i]
      change ((rows[i.val]'(hi i)).2 : ℚ) = _
      rw [List.getElem?_eq_getElem (hi i), Option.getD_some]
    rw [hread, Rat.cast_intCast]
    exact ((herr i).2).trans (mul_le_mul_of_nonneg_right hbase heps)

/-- Request the extra precision for the actual marked affine coefficients.
The selected minor and its right-hand side then have the desired error. -/
theorem selectedCandidateMinor_at_precision {n target : Nat} {fields : List Int × List Int}
    {marks : List RelationColumn} {family : AffineRelationFamily}
    (hf : candidateFiniteFamily n target fields = some (marks, family)) (wantedBits : Nat) :
    let bits := factoringLog n
    let massBits := affineObservationMassBits marks.length 0
    let p := massBits + wantedBits
    ∀ {columns : List (List Int)} {rows : List RelationEquation} {indices : List Nat},
      candidateArchimedeanColumns n fields marks (candidateRootRefinementSlots bits p)
        (candidateLogSeriesTerms bits p) (p + 4) (candidateLogWeightBits bits p) = some columns →
      candidateLogSystem n target fields (candidateRootRefinementSlots bits p)
        (candidateLogSeriesTerms bits p) (p + 4) (candidateLogWeightBits bits p) = some (family, rows) →
      indices.length = rows.length → (∀ k ∈ indices, k < family.2.2.length) →
      ∀ values : Nat → Fin marks.length → ℝ,
        (∀ i < rows.length, ∀ j : Fin marks.length,
          |(((columns[j.val]?.getD [])[i]?.getD 0 : Int) : ℝ) / (2 : ℝ) ^ (p + 4) - values i j| ≤
            1 / (2 : ℝ) ^ p) →
        let minor := selectLogarithmicMinor rows indices
        let B := exactCandidateMinorMatrix family indices (fun i : Fin minor.length => List.ofFn (values i.val))
        let b (i : Fin minor.length) := -realObservationDot family.2.1 (List.ofFn (values i.val))
        (∀ i j, |((relationSquareMatrix minor) i j : ℝ) / (2 : ℝ) ^ (p + 4) - B i j| ≤
          1 / (2 : ℝ) ^ wantedBits) ∧
        (∀ i, |(relationSquareRhs minor i : ℝ) / (2 : ℝ) ^ (p + 4) - b i| ≤ 1 / (2 : ℝ) ^ wantedBits) := by
  intro bits massBits p columns rows indices hc h hsize hindices vals hclose minor B b
  obtain ⟨hbase, hdirs⟩ := candidateFiniteFamily_observationMass hf
  obtain ⟨hentry, hrhs⟩ := selectedCandidateMinor_error hf hc h hsize hindices vals
    (show 0 ≤ 1 / (2 : ℝ) ^ p by positivity) hclose hdirs hbase
  have he := observationError_mul_mass massBits wantedBits (eps := 1 / (2 : ℝ) ^ p) le_rfl
  exact ⟨fun i j => (hentry i j).trans he, fun i => (hrhs i).trans he⟩

/-- Divide both sides of the integer system by the log scale before applying
the real perturbation bound. This preserves the solver's rational solution. -/
theorem roundedSquare_of_dyadic_precision {minor : List RelationEquation}
    (B : Matrix (Fin minor.length) (Fin minor.length) ℝ) (x : Fin minor.length → ℚ) (logBits : Nat)
    {H g : ℝ} {m xBits d t : Nat} (hH : 1 ≤ H) (hg : 0 < g)
    (hB : ∀ i j, |B i j| ≤ H) (hdet : g ≤ |B.det|)
    (hInv : (minor.length : ℝ) * ((minor.length.factorial : ℝ) * H ^ minor.length / g) ≤ (2 : ℝ) ^ m)
    (hx : ∀ i, |(x i : ℝ)| ≤ (2 : ℝ) ^ xBits) (hd : (minor.length : ℝ) ≤ (2 : ℝ) ^ d)
    (hentry : ∀ i j, |((relationSquareMatrix minor) i j : ℝ) / (2 : ℝ) ^ logBits - B i j| ≤
      1 / (2 : ℝ) ^ minorObservationPrecision m xBits d t)
    (hRhs : ∀ i, |(relationSquareRhs minor i : ℝ) / (2 : ℝ) ^ logBits -
      (B *ᵥ (fun j => (x j : ℝ))) i| ≤
      1 / (2 : ℝ) ^ minorObservationPrecision m xBits d t) :
    (relationSquareMatrix minor).det ≠ 0 ∧
      ∀ y, relationSquareMatrix minor *ᵥ y = relationSquareRhs minor →
        ∀ i, |(y i : ℝ) - (x i : ℝ)| ≤ 1 / (2 : ℝ) ^ t := by
  let scale := (2 : ℝ) ^ logBits
  let A := (relationSquareMatrix minor).map (Rat.castHom ℝ)
  let C : Matrix (Fin minor.length) (Fin minor.length) ℝ := scale⁻¹ • A
  let vals (i : Fin minor.length) : ℝ := x i
  let b := B *ᵥ vals
  let c (i : Fin minor.length) : ℝ := (relationSquareRhs minor i : ℝ) / scale
  have hC (i j : Fin minor.length) : C i j = ((relationSquareMatrix minor) i j : ℝ) / scale := by
    change scale⁻¹ * ((relationSquareMatrix minor) i j : ℝ) = _
    rw [div_eq_mul_inv, mul_comm]
  have hnorm : ∀ i j, |C i j - B i j| ≤ 1 / (2 : ℝ) ^ minorObservationPrecision m xBits d t := by
    intro i j
    rw [hC]
    exact hentry i j
  obtain ⟨hn, hclose⟩ := roundedMinor_dyadic_certificate B C vals b c
    (inverseBits := m) (coordinateBits := xBits) (dimensionBits := d) (toleranceBits := t) hH hg hB hdet
    (by simpa only [Fintype.card_fin] using hInv) hx (by simpa only [Fintype.card_fin] using hd)
    rfl hnorm hRhs
  have hnA : A.det ≠ 0 := by
    intro hzero
    apply hn
    change (scale⁻¹ • A).det = 0
    rw [Matrix.det_smul, hzero, mul_zero]
  refine ⟨relationSquareDet_ne_zero_of_real hnA, fun y hy => hclose (fun i => (y i : ℝ)) ?_⟩
  change (scale⁻¹ • (relationSquareMatrix minor).map (Rat.castHom ℝ)) *ᵥ (fun i => (y i : ℝ)) = c
  rw [Matrix.smul_mulVec, relationSquareSolution_real hy]
  funext i
  change scale⁻¹ * (relationSquareRhs minor i : ℝ) = (relationSquareRhs minor i : ℝ) / scale
  rw [div_eq_mul_inv, mul_comm]

/-- A sufficiently accurate rounded minor reconstructs the exact rational
point and returns the exponent certified by the paired modular squares. -/
theorem candidateMinorOrder_of_dyadic_precision {n target cap Q T logBits : Nat}
    {family : AffineRelationFamily} {rows : List RelationEquation} {indices : List Nat}
    (hsize : indices.length = rows.length) (hn : 1 < n) (hfamily : family.1 ≠ 0)
    (hT : 2 * Q * Q < T) {t : Nat} (htol : T ≤ 2 ^ t) :
    let minor := selectLogarithmicMinor rows indices
    ∀ (B : Matrix (Fin minor.length) (Fin minor.length) ℝ) (x : Fin minor.length → ℚ)
      {H g : ℝ} {m xBits d : Nat},
      1 ≤ H → 0 < g → (∀ i j, |B i j| ≤ H) → g ≤ |B.det| →
      (minor.length : ℝ) * ((minor.length.factorial : ℝ) * H ^ minor.length / g) ≤ (2 : ℝ) ^ m →
      (∀ i, |(x i : ℝ)| ≤ (2 : ℝ) ^ xBits) → (minor.length : ℝ) ≤ (2 : ℝ) ^ d →
      (∀ i j, |((relationSquareMatrix minor) i j : ℝ) / (2 : ℝ) ^ logBits - B i j| ≤
        1 / (2 : ℝ) ^ minorObservationPrecision m xBits d t) →
      (∀ i, |(relationSquareRhs minor i : ℝ) / (2 : ℝ) ^ logBits -
        (B *ᵥ (fun j => (x j : ℝ))) i| ≤ 1 / (2 : ℝ) ^ minorObservationPrecision m xBits d t) →
      (∀ i, (x i).den ≤ Q) →
      let e := family.1.natAbs * commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))
      2 * e ≤ cap → ∀ neutral : ZMod n,
      ((target : ZMod n) ^ e * neutral) ^ 2 = 1 → neutral ^ 2 = 1 →
      candidateMinorOrder n target cap family rows Q T indices = some (2 * e) := by
  intro minor B x H g m xBits d hH hg hB hdet hInv hx hd hentry hRhs hden e hcap neutral hleft hright
  obtain ⟨hd', hclose⟩ := roundedSquare_of_dyadic_precision B x logBits hH hg hB hdet hInv hx hd hentry hRhs
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (Nat.zero_lt_of_lt hT)
  have htol' : (T : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast htol
  apply candidateMinorOrder_of_nonsingular (minor := minor) rfl hsize hn hfamily hT x hden hd' ?_
    hcap neutral hleft hright
  intro y hy i
  exact (hclose y hy i).trans (one_div_le_one_div_of_le hTpos htol')

/-- Assemble the scheduled candidate from a full exact observation span and
the quantitative and modular certificates for a nonsingular exact minor. -/
theorem recoverCandidateOrderAtPrecision_of_rank {n target cap Q T : Nat}
    {perturbation : Perturbation} {fields : List Int × List Int} {marks : List RelationColumn}
    {finiteRows : List RelationEquation} {family : AffineRelationFamily}
    (hn : 1 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : perturbation ∈ factoringCoefficientBox (factoringLog n))
    (hfields : factoringCandidateFields n target perturbation = some fields)
    (hm : candidateMarkedRows n target fields = some (marks, finiteRows))
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (hT : 2 * Q * Q < T) (inverseBits coordinateBits : Nat)
    (roots : Bool → Fin (factoringDegree (factoringLog n)) → ℝ) :
    let bits := factoringLog n
    let degree := factoringDegree bits
    let dimension := 2 * (degree - 1)
    let wanted := minorObservationPrecision inverseBits coordinateBits dimension.size T.size
    let precision := affineObservationMassBits marks.length 0 + wanted
    let values (i : Nat) (j : Fin marks.length) := exactCandidateLogEntry roots marks[j].1 i
    (∀ side (j : Fin degree),
      roots side j ∈ dyadicBracketInterval (candidateInitialBracket degree (factoringWidth bits)
          side j.val (factoringBracketBits bits)) ∧
        polynomialRealValue (roots side j) (if side then fields.2 else fields.1) = 0) →
    Submodule.span ℝ {x : Fin dimension → ℝ | ∃ z : List Int, z.length = marks.length ∧
      satisfiesEquations finiteRows z 0 ∧
      x = fun i => realObservationDot z (List.ofFn (values i.val))} = ⊤ →
    (∀ (dim : Nat), dim = dimension → ∀ indices ∈ logarithmicMinorSelections dimension family.2.2.length,
      let B := exactCandidateMinorMatrix family indices (fun i : Fin dim => List.ofFn (values i.val))
      let b (i : Fin dim) := -realObservationDot family.2.1 (List.ofFn (values i.val))
      B.det ≠ 0 →
      ∃ (x : Fin dim → ℚ) (H g : ℝ),
        B *ᵥ (fun j => (x j : ℝ)) = b ∧
        1 ≤ H ∧ 0 < g ∧ (∀ i j, |B i j| ≤ H) ∧ g ≤ |B.det| ∧
        (dim : ℝ) * ((dim.factorial : ℝ) * H ^ dim / g) ≤ (2 : ℝ) ^ inverseBits ∧
        (∀ i, |(x i : ℝ)| ≤ (2 : ℝ) ^ coordinateBits) ∧ (∀ i, (x i).den ≤ Q) ∧
        let e := family.1.natAbs * commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))
        2 * e ≤ cap ∧ (target : ZMod n) ^ (2 * e) = 1) →
    ∃ e, recoverCandidateOrderAtPrecision n precision cap Q T target fields = some (.inr e) ∧
      e ≤ cap ∧ verifyOrder n (target, e) = true := by
  intro bits degree dimension wanted precision values hroots hspan hcertificate
  have hb := candidateFiniteFamily_build hm hf
  obtain ⟨cols, hc, hcols⟩ := candidateArchimedeanColumns_at_precision (by omega : 0 < n)
    hlarge htarget hbox hfields hm precision roots hroots
  obtain ⟨rows, hrows, hlength, _⟩ := candidateLogSystem_of_columns hf hc
  have hrowsDim : rows.length = dimension := hlength
  have hpositive : 0 < rows.length := by
    rw [hrowsDim]
    change 0 < 2 * (degree - 1)
    change 10004 ≤ degree at hlarge
    omega
  obtain ⟨indices, hindices, hdet⟩ := affineObservation_exactMinorMatrix_nonsingular hb
    (fun i : Fin dimension => List.ofFn (values i.val)) hspan
  have hindices' : indices ∈ logarithmicMinorSelections rows.length family.2.2.length := by
    rw [hrowsDim]
    exact hindices
  obtain ⟨hsub, hsize⟩ := List.mem_sublistsLen.mp hindices'
  have hindex (k : Nat) (hk : k ∈ indices) : k < family.2.2.length :=
    List.mem_range.mp (hsub.subset hk)
  let minor := selectLogarithmicMinor rows indices
  have hminor : minor.length = dimension := by
    simpa only [minor, selectLogarithmicMinor, List.length_map] using hrowsDim
  let B := exactCandidateMinorMatrix family indices (fun i : Fin minor.length => List.ofFn (values i.val))
  let b (i : Fin minor.length) := -realObservationDot family.2.1 (List.ofFn (values i.val))
  have hnonsing : B.det ≠ 0 := by
    change (exactCandidateMinorMatrix family indices (fun i : Fin minor.length => List.ofFn (values i.val))).det ≠ 0
    rw [exactCandidateMinorMatrix_det_cast hminor (values := fun i => List.ofFn (values i))]
    exact hdet
  have hclose (i : Nat) (hi : i < rows.length) (j : Fin marks.length) :
      |(((cols[j.val]?.getD [])[i]?.getD 0 : Int) : ℝ) / (2 : ℝ) ^ (precision + 4) - values i j| ≤
        1 / (2 : ℝ) ^ precision := by
    obtain ⟨col, hget, herr⟩ := hcols j.val j.isLt
    have hid : i < dimension := hrowsDim ▸ hi
    obtain ⟨y, hget', hacc⟩ := herr i (by simpa only [dimension, degree, bits] using hid)
    rw [hget, Option.getD_some, hget', Option.getD_some]
    exact hacc
  obtain ⟨hentry, hrhs⟩ := selectedCandidateMinor_at_precision hf wanted hc hrows hsize hindex values hclose
  obtain ⟨x, H, g, heq, hH, hg, hB, hmargin, hinv, hx, hden, hcap, horder⟩ :=
    hcertificate minor.length hminor indices hindices hnonsing
  have hdim : (minor.length : ℝ) ≤ (2 : ℝ) ^ dimension.size := by
    rw [hminor]
    exact_mod_cast (Nat.lt_size_self dimension).le
  have hrhs' (i : Fin minor.length) :
      |(relationSquareRhs minor i : ℝ) / (2 : ℝ) ^ (precision + 4) -
        (B *ᵥ (fun j => (x j : ℝ))) i| ≤ 1 / (2 : ℝ) ^ wanted := by
    rw [heq]
    exact hrhs i
  let e := family.1.natAbs * commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))
  have hleft : ((target : ZMod n) ^ e * 1) ^ 2 = 1 := by
    rw [mul_one, ← pow_mul, Nat.mul_comm e 2]
    exact horder
  have hhit := candidateMinorOrder_of_dyadic_precision (n := n) (target := target) (Q := Q) (cap := cap)
    (logBits := precision + 4) hsize hn (buildAffineRelationFamily_sound hb).1 hT (Nat.lt_size_self T).le
    B x hH hg hB hmargin hinv hx hdim hentry hrhs' hden hcap 1 hleft (by simp)
  exact recoverCandidateOrderAtPrecision_of_minor hf hrows hpositive hindices' (by rw [hhit]; simp)

/-- The fixed budget suffices given rank, the paired regulator margin, and
the exact lattice-and-modular witness. All solver bounds here are computed
from the input and the actual retained marks. -/
theorem recoverFactoringOrder_of_paired_rank {n target : Nat} {perturbation : Perturbation}
    {fields : List Int × List Int} {marks : List RelationColumn}
    {finiteRows : List RelationEquation} {family : AffineRelationFamily}
    (hn : 1 < n) (hlarge : 10004 ≤ factoringDegree (factoringLog n))
    (htarget : target ∈ factoringTargetPrimes (factoringLog n))
    (hbox : perturbation ∈ factoringCoefficientBox (factoringLog n))
    (hfields : factoringCandidateFields n target perturbation = some fields)
    (hm : candidateMarkedRows n target fields = some (marks, finiteRows))
    (hf : candidateFiniteFamily n target fields = some (marks, family))
    (roots : Bool → Fin (factoringDegree (factoringLog n)) → ℝ) :
    let bits := factoringLog n
    let degree := factoringDegree bits
    let dimension := candidateOrderDimension bits
    let height := (2 : ℝ) ^ candidateOrderEntryBits bits marks.length
    let gap := (Real.log 2 / (4 * (degree : ℝ) * ((degree : ℝ) + 1))) ^ dimension
    let values (i : Nat) (j : Fin marks.length) := exactCandidateLogEntry roots marks[j].1 i
    (∀ side (j : Fin degree),
      roots side j ∈ dyadicBracketInterval (candidateInitialBracket degree (factoringWidth bits)
          side j.val (factoringBracketBits bits)) ∧
        polynomialRealValue (roots side j) (if side then fields.2 else fields.1) = 0) →
    Submodule.span ℝ {x : Fin dimension → ℝ | ∃ z : List Int, z.length = marks.length ∧
      satisfiesEquations finiteRows z 0 ∧
      x = fun i => realObservationDot z (List.ofFn (values i.val))} = ⊤ →
    (∀ (dim : Nat), dim = dimension → ∀ indices ∈ logarithmicMinorSelections dimension family.2.2.length,
      let B := exactCandidateMinorMatrix family indices (fun i : Fin dim => List.ofFn (values i.val))
      let b (i : Fin dim) := -realObservationDot family.2.1 (List.ofFn (values i.val))
      B.det ≠ 0 →
      gap ≤ |B.det| ∧ ∃ x : Fin dim → ℚ,
        B *ᵥ (fun j => (x j : ℝ)) = b ∧
        let m := commonDenominator ((List.ofFn x).map fun q => (q.num, q.den))
        (m : ℝ) ≤ (dim.factorial : ℝ) * height ^ dim / gap ∧
        (target : ZMod n) ^ (2 * (family.1.natAbs * m)) = 1) →
    ∃ e, recoverFactoringOrder n target fields = some (.inr e) ∧
      e ≤ candidateOrderExponentCap bits marks.length ∧ verifyOrder n (target, e) = true := by
  intro bits degree dimension height gap values hroots hspan hwitness
  let Q := candidateOrderDenominatorCap bits marks.length
  let T := candidateOrderToleranceDenominator bits marks.length
  let cap := candidateOrderExponentCap bits marks.length
  let inverseBits := candidateOrderInverseBits bits marks.length
  let coordinateBits := candidateOrderCoordinateBits bits marks.length
  have hT : 2 * Q * Q < T := candidateOrderToleranceDenominator_spec bits marks.length
  have hd : 2 ≤ degree := by change 10004 ≤ degree at hlarge; omega
  have hgap := pairedUnitGap_pow_lower degree dimension (by omega)
  have hg : 0 < gap := (by positivity : 0 < 1 / (2 : ℝ) ^ (dimension * pairedUnitGapBits degree)).trans_le hgap
  have hH : 1 ≤ height := by
    change (1 : ℝ) ≤ (2 : ℝ) ^ candidateOrderEntryBits bits marks.length
    exact one_le_pow₀ (by norm_num)
  have h := recoverCandidateOrderAtPrecision_of_rank (cap := cap) hn hlarge htarget hbox hfields
    hm hf hT inverseBits coordinateBits roots hroots hspan (by
      intro dim hdim indices hindices B b hnonsing
      obtain ⟨hmargin, x, heq, hden, horder⟩ := hwitness dim hdim indices hindices hnonsing
      obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.mp hindices
      have hindex (j : Nat) (hj : j ∈ indices) : j < family.2.2.length := List.mem_range.mp (hsub.subset hj)
      obtain ⟨hentry, hrhs⟩ := candidateExactMinor_entry_envelope (dim := dim) hm hf hd roots
        (fun side j => (hroots side j).1) indices (hlen.trans hdim.symm) hindex
      have levels := minorIndexBits_spec dimension (candidateOrderEntryBits bits marks.length)
        (dimension * pairedUnitGapBits degree) hgap
      have hQ : (dim.factorial : ℝ) * height ^ dim / gap ≤ (Q : ℝ) := by
        rw [hdim]
        simpa only [Q, candidateOrderDenominatorCap, Nat.cast_pow, Nat.cast_ofNat, candidateOrderIndexBits,
          dimension, degree, height, gap, candidateOrderDimension, bits] using levels.1
      have hmQ : commonDenominator ((List.ofFn x).map fun q => (q.num, q.den)) ≤ Q := by
        exact_mod_cast hden.trans hQ
      have hInv : (dim : ℝ) * ((dim.factorial : ℝ) * height ^ dim / gap) ≤ (2 : ℝ) ^ inverseBits := by
        rw [hdim]
        exact levels.2
      have hx := exactMinor_solution_bound B (fun j => (x j : ℝ)) b hH hg hentry hmargin
        (zero_le_one.trans hH) hrhs heq
      have hcoord (j : Fin dim) : |(x j : ℝ)| ≤ (2 : ℝ) ^ coordinateBits := by
        have hbound := (hx j).trans (mul_le_mul_of_nonneg_right
          (show (Fintype.card (Fin dim) : ℝ) * (((Fintype.card (Fin dim)).factorial : ℝ) *
            height ^ Fintype.card (Fin dim) / gap) ≤ (2 : ℝ) ^ inverseBits by
            simpa only [Fintype.card_fin] using hInv) (zero_le_one.trans hH))
        simpa only [coordinateBits, candidateOrderCoordinateBits, pow_add, inverseBits, height] using hbound
      let fractions := (List.ofFn x).map fun q => (q.num, q.den)
      have hpos : 0 < commonDenominator fractions := commonDenominator_pos fractions (by
        intro q hq
        obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
        exact v.den_pos)
      have hdenom (i : Fin dim) : (x i).den ≤ Q := by
        apply Nat.le_trans _ hmQ
        exact Nat.le_of_dvd hpos (commonDenominator_dvd
          (List.mem_map.mpr ⟨x i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩))
      have hcap : 2 * (family.1.natAbs * commonDenominator fractions) ≤ cap := by
        refine Nat.le_trans (Nat.mul_le_mul_left 2 (Nat.mul_le_mul (candidateFiniteFamily_scale_le hm hf) hmQ)) ?_
        change 2 * (2 ^ affineObservationMassBits marks.length 0 * 2 ^ candidateOrderIndexBits bits marks.length) ≤
          2 ^ (affineObservationMassBits marks.length 0 + candidateOrderIndexBits bits marks.length + 1)
        rw [Nat.pow_succ, Nat.pow_add, Nat.mul_comm 2]
      exact ⟨x, height, gap, heq, hH, hg, hentry, hmargin, hInv, hcoord, hdenom, hcap, horder⟩)
  obtain ⟨e, he, hecap, hverified⟩ := h
  refine ⟨e, ?_, hecap, hverified⟩
  rw [recoverFactoringOrder_eq_at_precision hf]
  exact he

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
