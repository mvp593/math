/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRepairCorrection
import AdaptiveWalshTapeQuerySign

/-! Emit the tagged predictor values in the order used by the repair solver. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot OAI.LinearAlgebra.FiniteFourier

open private ShiftScanHeader TaggedShift repairScanPayload
  from AdaptiveWalshTapeRepairRows
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow
open private repairDegree_pos repairQuery_count repairShift_count walshRepairHeader_dom
  PackedRepairHeader walshRepairCorrectionVectors walshRepairCorrectionVectors_poly
  from AdaptiveWalshTapeRepairSolve
open private querySign from AdaptiveWalshHermite

private def emitRepairPredictor (p : ShiftScanHeader × TaggedShift) :
    List (Word × HermiteFraction) :=
  let input := (p.1.1,(p.1.2,p.2.2))
  bif walshTapeExceptional input
    then [(p.2.1,walshPredictorFromWindow input)] else []

private theorem emitRepairPredictor_poly : Poly emitRepairPredictor := by
  have pick : Easy (fun p : ShiftScanHeader × TaggedShift => (p.1.1,(p.1.2,p.2.2))) := by fun_prop
  have tag : Easy (fun p : ShiftScanHeader × TaggedShift => p.2.1) := by fun_prop
  have singleton : Easy (fun x : Word × HermiteFraction => [x]) := by fun_prop
  have keep := (tag.poly.pair (pick.poly.compose walshPredictorFromWindow_poly)).compose singleton.poly
  exact Poly.choose (pick.poly.compose walshTapeExceptional_poly) keep (Easy.const []).poly

def scanWalshRepairPredictors (p : ShiftScanHeader × List TaggedShift) :
    List (Word × HermiteFraction) :=
  (polyPush emitRepairPredictor p).flatten

theorem scanWalshRepairPredictors_poly : Poly scanWalshRepairPredictors :=
  (Poly.push ([],[]) ([],[]) emitRepairPredictor_poly).compose Easy.flatten.poly

private theorem scanWalshRepairPredictors_map {I : Type*} (idx : List I) (header : ShiftScanHeader)
    (tag shift : I → Word) (test : I → Bool)
    (h : ∀ i, walshTapeExceptional (header.1,(header.2,shift i)) = test i) :
    scanWalshRepairPredictors (header,idx.map (fun i => (tag i,shift i))) =
      (idx.filter test).map
        (fun i => (tag i,walshPredictorFromWindow (header.1,(header.2,shift i)))) := by
  induction idx with
  | nil => rfl
  | cons i idx ih =>
    change emitRepairPredictor (header,(tag i,shift i)) ++
      scanWalshRepairPredictors (header,idx.map (fun i => (tag i,shift i))) =
      ((i :: idx).filter test).map _
    rw [ih]
    simp only [emitRepairPredictor, h]
    cases ht : test i <;> simp [ht]

def generatedWalshRepairPredictors (p : ℕ × Word) : List (Word × HermiteFraction) :=
  scanWalshRepairPredictors (repairScanPayload p,taggedGeneratedShiftBank p.1)

theorem generatedWalshRepairPredictors_task :
    Task.BT walshRepairRowsScale (fun p => send (generatedWalshRepairHeader p))
      (fun p => send (generatedWalshRepairPredictors p)) := by
  let tagBank (p : ℕ × Word) := (taggedGeneratedShiftBank p.1,repairScanPayload p)
  obtain ⟨s, hs, generate⟩ := taggedGeneratedShiftBank_task
  have first : Task (s ∘ Prod.fst) (fun p => send (generatedWalshRepairHeader p))
      (fun p => send (tagBank p)) :=
    ((generate.on (fun p : ℕ × Word => p.1)).left (fun p => send (repairScanPayload p))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have exchange : Easy (fun p : List TaggedShift × ShiftScanHeader => (p.2,p.1)) := by fun_prop
  obtain ⟨s', hs', scan⟩ := exchange.poly.compose scanWalshRepairPredictors_poly
  have bankDom : Dom walshRepairRowsScale (walshRepairBankScale ∘ Prod.fst) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have firstDom := (hs.map (fun p : ℕ × Word => p.1)).sub bankDom
  have bankSize : Dom walshRepairRowsScale (fun p => size (tagBank p)) :=
    taskOutputDom first walshRepairHeader_dom firstDom
  exact ⟨_, firstDom.add ((hs'.map tagBank).sub bankSize), first.compose (scan.on tagBank)⟩

def generatedWalshRepairPredictorAt (p : ℕ × Word) (r : Fin (walshShiftCount p.1)) :
    HermiteFraction :=
  walshPredictorFromWindow ((repairScanPayload p).1,(p.2,generatedWalshShiftRow ⟨p.1,r⟩))

theorem generatedWalshRepairPredictors_ordered (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    let input := (k,List.ofFn (fun j => sign j == 1))
    generatedWalshRepairPredictors input =
      List.ofFn (fun i => let r := walshTapeRepairEmbedding k sign i
        (walshPackedRowTag k r,generatedWalshRepairPredictorAt input r)) := by
  intro input
  let row (r : Fin (walshShiftCount k)) :=
    (walshPackedRowTag k r,generatedWalshRepairPredictorAt input r)
  have ordered : (walshTapeRepairPositions k sign).map row =
      List.ofFn (fun i => row (walshTapeRepairEmbedding k sign i)) :=
    (List.ofFn_getElem_eq_map _ _).symm
  rw [← ordered]
  unfold input generatedWalshRepairPredictors taggedGeneratedShiftBank row
    walshTapeRepairPositions walshExceptionalRows
  apply scanWalshRepairPredictors_map
  intro r
  have test := generatedWalshExceptional_correct (⟨k,r⟩ : PackedWalshShiftIndex) sign
    (repairDegree_pos k) (repairQuery_count k) (repairShift_count k)
  simpa [generatedWalshExceptional, repairScanPayload, walshExceptionalRows] using test

noncomputable def generatedWalshRepairPredictorValue (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) : ℚ :=
  let g := walshShiftModulus k
  let hg := (walshShiftModulus_spec k).1
  letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  walshCompactPredictor k (shiftFieldProject hg ⟨0,repairDegree_pos k⟩)
    (shiftFieldNodes hg (repairQuery_count k)) sign
    (shiftFieldRowOrder hg (walshShiftMoment k) (r.cast (repairShift_count k)))

theorem generatedWalshRepairPredictorAt_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) :
    let out := generatedWalshRepairPredictorAt (k,List.ofFn (fun j => sign j == 1)) r
    hermiteFractionValid out ∧
      hermiteFractionValue out = generatedWalshRepairPredictorValue k sign r := by
  intro out
  let g := walshShiftModulus k
  let hg := (walshShiftModulus_spec k).1
  let _ : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  let shift := predictorShift (shiftFieldProject hg ⟨0,repairDegree_pos k⟩)
    (shiftFieldNodes hg (repairQuery_count k))
    (shiftFieldRowOrder hg (walshShiftMoment k) (r.cast (repairShift_count k)))
  have rowWord : generatedWalshShiftRow ⟨k,r⟩ = List.ofFn (fun j => shift j == 1) :=
    generatedWalshShiftRow_correct (⟨k,r⟩ : PackedWalshShiftIndex) (repairDegree_pos k)
      (repairQuery_count k) (repairShift_count k)
  have outWord : out = walshPredictorFromWindow (tally (walshWindowDegree k),
      (List.ofFn (fun j => sign j == 1),List.ofFn (fun j => shift j == 1))) := by
    simp only [out, generatedWalshRepairPredictorAt, repairScanPayload, walshWindowDegree, rowWord]
  rw [outWord]
  exact walshPredictorFromWindow_correct k sign shift

abbrev PackedWalshRepairChecks := Tally × (List HermiteFraction × List HermiteFraction)

private abbrev WalshRepairCheckedSign := (Tally × HermiteFraction) ×
  (List HermiteFraction × List HermiteFraction)

private abbrev TaggedPredictors := List (Word × HermiteFraction)

private def repairScannedCorrection (p : TaggedPredictors × (Tally × WalshRepairCheckedSign)) :
    List HermiteFraction × List HermiteFraction :=
  let bank := hermiteTapeBasisBank (p.1.map Prod.fst,p.2.1)
  let data := p.2.2
  walshRepairCorrectionVectors (bank,(data.1,(p.1.map Prod.snd,data.2)))

private theorem repairScannedCorrection_poly : Poly repairScannedCorrection := by
  have input : Easy (fun p : TaggedPredictors × (Tally × WalshRepairCheckedSign) => p.1) :=
    Easy.fst
  have width : Easy (fun p : TaggedPredictors × (Tally × WalshRepairCheckedSign) => p.2.1) := by
    fun_prop
  have head : Easy (fun p : TaggedPredictors × (Tally × WalshRepairCheckedSign) => p.2.2.1) := by
    fun_prop
  have checks : Easy (fun p : TaggedPredictors × (Tally × WalshRepairCheckedSign) => p.2.2.2) := by
    fun_prop
  have bank := ((input.poly.compose (Poly.maps Prod.fst Easy.fst.poly)).pair width.poly).compose
    hermiteTapeBasisBank_poly
  have values := input.poly.compose (Poly.maps Prod.snd Easy.snd.poly)
  exact (bank.pair (head.poly.pair (values.pair checks.poly))).compose walshRepairCorrectionVectors_poly

abbrev GeneratedWalshCorrectionFromChecksInput := (ℕ × Word) × PackedWalshRepairChecks

/-- Generate the predictors and the restricted inverse from the same
exceptional scan, then solve for both correction vectors. -/
def generatedWalshCorrectionFromChecks (p : GeneratedWalshCorrectionFromChecksInput) :
    List HermiteFraction × List HermiteFraction :=
  let data := ((p.2.1,walshTapeQuerySign p.1.2),p.2.2)
  repairScannedCorrection (generatedWalshRepairPredictors p.1,((generatedWalshRepairHeader p.1).1.2,data))

theorem generatedWalshCorrectionFromChecks_bounded :
    ∃ C e : ℕ,
      let budget (p : GeneratedWalshCorrectionFromChecksInput) :=
        C * (walshRepairRowsScale p.1 + size p.2 + 1) ^ e
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (generatedWalshCorrectionFromChecks p)) := by
  let I := GeneratedWalshCorrectionFromChecksInput
  let budgetScale (p : I) := walshRepairRowsScale p.1 + size p.2
  let source (p : I) := (generatedWalshRepairHeader p.1,p.2)
  let aux (p : I) := ((generatedWalshRepairHeader p.1).1.2,
    ((p.2.1,walshTapeQuerySign p.1.2),p.2.2))
  let ready (p : I) := (generatedWalshRepairPredictors p.1,aux p)
  let H := PackedRepairHeader × PackedWalshRepairChecks
  have width : Easy (fun h : H => h.1.1.2) := by fun_prop
  have count : Easy (fun h : H => h.2.1) := by fun_prop
  have bits : Easy (fun h : H => h.1.2.2) := by fun_prop
  have vectors : Easy (fun h : H => h.2.2) := by fun_prop
  have unpack := Easy.fst.poly.pair (width.poly.pair
    ((count.poly.pair (bits.poly.compose walshTapeQuerySign_poly)).pair vectors.poly))
  obtain ⟨_, hscan, scan⟩ := generatedWalshRepairPredictors_task
  have select := ((scan.on (fun p : I => p.1)).left (fun p => send (aux p))).conform
    (fun _ => rfl) (fun p => (send_prod ((source p).1,aux p)).symm)
    (fun p => (send_prod (ready p)).symm)
  have rows : Dom budgetScale (walshRepairRowsScale ∘ Prod.fst) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have checks : Dom budgetScale (fun p => size p.2) :=
    (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  have input : Dom budgetScale (fun p => size (source p)) := by
    have header := (walshRepairHeader_dom.map (fun p : I => p.1)).sub rows
    simpa only [source,size_prod] using (header.add checks).add (Dom.const budgetScale 1)
  obtain ⟨_, hattach, attach⟩ := unpack.on input
  have setup := attach.compose select
  have setupDom := hattach.add ((hscan.map (fun p : I => p.1)).sub rows)
  obtain ⟨_, hfinish, finish⟩ := repairScannedCorrection_poly.on (taskOutputDom setup input setupDom)
  obtain ⟨e,C,charge⟩ := setupDom.add hfinish
  exact ⟨C,e,BoundedTask.of_time ((setup.compose finish).mono charge)⟩

theorem generatedWalshCorrectionFromChecks_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (c₁ c₂ : Fin (walshRepairChecks k) → HermiteFraction)
    (h₁ : ∀ i, hermiteFractionValid (c₁ i)) (h₂ : ∀ i, hermiteFractionValid (c₂ i)) :
    let out := generatedWalshCorrectionFromChecks ((k,List.ofFn (fun i => sign i == 1)),
      (tally (walshRepairChecks k),(List.ofFn c₁,List.ofFn c₂)))
    let expected := binaryHermiteCorrection (fun i => (i.val : ℚ))
      (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
      (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
      (hermiteFractionValue ∘ c₁,hermiteFractionValue ∘ c₂)
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue,out.2.map hermiteFractionValue) =
        (List.ofFn expected.1,List.ofFn expected.2) := by
  intro out expected
  let input := (k,List.ofFn (fun i => sign i == 1))
  let z := walshTapeQuerySign input.2
  let e := walshTapeRepairEmbedding k sign
  let p := generatedWalshRepairPredictorAt input ∘ e
  have order : generatedWalshRepairPredictors input =
      List.ofFn (fun i => (walshPackedRowTag k (e i),p i)) :=
    generatedWalshRepairPredictors_ordered k sign
  have tags : (generatedWalshRepairPredictors input).map Prod.fst = generatedWalshRepairTags input := by
    rw [order, List.map_ofFn, generatedWalshRepairTags_eq_positions]
    exact List.ofFn_getElem_eq_map (walshTapeRepairPositions k sign) (walshPackedRowTag k)
  have values : (generatedWalshRepairPredictors input).map Prod.snd = List.ofFn p := by
    rw [order,List.map_ofFn]
    rfl
  have outEq : out = generatedWalshRepairCorrection (input,
      ((tally (walshRepairChecks k),z),(List.ofFn p,List.ofFn c₁,List.ofFn c₂))) := by
    change repairScannedCorrection (generatedWalshRepairPredictors input,
      ((generatedWalshRepairHeader input).1.2,((tally (walshRepairChecks k),z),
        (List.ofFn c₁,List.ofFn c₂)))) = _
    simp only [repairScannedCorrection, tags, values, generatedWalshRepairCorrection,
      generatedWalshRepairBasisBank]
  rw [outEq]
  have hz := walshTapeQuerySign_correct sign
  have proof := generatedWalshRepairCorrection_correct k sign z (generatedWalshRepairPredictorValue k sign)
    p c₁ c₂ hz.1 (fun i => (generatedWalshRepairPredictorAt_correct k sign (e i)).1) h₁ h₂
    (fun i => (generatedWalshRepairPredictorAt_correct k sign (e i)).2)
  dsimp only at proof
  rw [show hermiteFractionValue z = (querySign sign : ℚ) from hz.2] at proof
  exact proof

open private repairDegree_pos repairQuery_count repairShift_count
  from AdaptiveWalshTapeRepairSolve
open private querySign querySign_eq_prod from AdaptiveWalshHermite

/-- The rational primitive root of order `2` used to read the compact predictor. -/
theorem isPrimitiveRoot_neg_one_rat : IsPrimitiveRoot (-1 : ℚ) 2 :=
  IsPrimitiveRoot.neg_one (R := ℚ) 0 (by norm_num)

set_option maxHeartbeats 800000 in
set_option linter.style.haveILetI false in
/-- **Support of the pinned predictor, unconditionally.**  Off the scan's exceptional
rows the emitted predictor is the constant `querySign sign`. -/
theorem walshPredictorSupport (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    ∀ j : Fin (walshShiftCount k), j ∉ Set.range (walshTapeRepairEmbedding k sign) →
      generatedWalshRepairPredictorValue k sign j = (querySign sign : ℚ) := by
  intro j hj
  let g := walshShiftModulus k
  let hg : g.Monic := (walshShiftModulus_spec k).1
  let _ : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  letI : Fintype (AdjoinRoot g) := shiftFieldFintype hg
  let project := shiftFieldProject hg ⟨0, repairDegree_pos k⟩
  let node := shiftFieldNodes hg (repairQuery_count k)
  let row : WalshShiftOrder k (AdjoinRoot g) :=
    (finCongr (repairShift_count k)).trans (shiftFieldRowOrder hg (walshShiftMoment k))
  have hunfold : generatedWalshRepairPredictorValue k sign j
      = (walshCompactPredictor k project node sign (row j) : ℚ) := rfl
  rw [hunfold]
  have hgood : row j ∉ compactExceptionalShifts project node sign (walshWindowRadius k) := by
    intro hmem
    apply hj
    have hin : j ∈ (walshTapeRepairPositions k sign) := by
      rw [← List.mem_toFinset, walshTapeRepairPositions, walshExceptionalRows_toFinset,
        Finset.mem_map_equiv]
      simpa only [Equiv.symm_symm] using hmem
    obtain ⟨i, hi⟩ := List.mem_iff_get.mp hin
    exact ⟨i, hi⟩
  have hval := walshCompactPredictor_good isPrimitiveRoot_neg_one_rat k project node sign
    (row j) hgood
  rw [hval]
  exact (querySign_eq_prod isPrimitiveRoot_neg_one_rat sign).symm

#print axioms walshPredictorSupport

#print axioms generatedWalshRepairPredictors_task
#print axioms generatedWalshRepairPredictors_ordered
#print axioms generatedWalshRepairPredictorAt_correct
#print axioms generatedWalshCorrectionFromChecks_bounded
#print axioms generatedWalshCorrectionFromChecks_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
