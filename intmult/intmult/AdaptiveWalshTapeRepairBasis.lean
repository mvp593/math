/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRepairRows
import AdaptiveHermiteTapeBasis
import AdaptiveHermiteTapeMatrix

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open Matrix
open private walshExceptionalEmbedding from AdaptiveWalshHermite
open private repairScanPayload walshRepairBankHeader_dom from AdaptiveWalshTapeRepairRows
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow

theorem walshPackedRowTag_value (k : ℕ) (r : Fin (walshShiftCount k)) :
    value (walshPackedRowTag k r) = r.val := by
  unfold walshPackedRowTag
  apply value_phrase
  rw [pow_mul, ← walshShiftCount]
  exact r.isLt

/-- Use the scan's row indices as integer Vandermonde nodes. -/
theorem walshTapeRepairBasisRow_correct {F : Type*} [Field F]
    (k : ℕ) (project : F →+ ZMod 2) (node : Fin (walshQueryCount k) → F)
    (row : WalshShiftOrder k F) (sign : Fin (walshQueryCount k) → ZMod 2)
    (hfit : (walshExceptionalRows k project node row sign).length ≤ walshRepairChecks k) :
    let e := walshExceptionalEmbedding k project node row sign
    let j := (walshExceptionalRows k project node row sign).length
    let b := walshShiftDegree k * walshShiftMoment k
    let width := tally (b * j + 2)
    let words : Fin j → Word := walshPackedRowTag k ∘ e
    ∀ i : Fin j,
      let peers := ((List.finRange j).filter (fun h => h != i)).map words
      let weights := hermiteTapeBasisRow ((words i,peers),width)
      (∀ q ∈ weights, hermiteFractionValid q) ∧
        weights.map hermiteFractionValue =
          List.ofFn (fun t : Fin j =>
            lagrangeCheckDecode (fun h => ((e h).val : ℚ)) hfit i (t.castLE hfit)) := by
  intro e j b width words i
  have values (h : Fin j) : value (words h) = (e h).val := walshPackedRowTag_value k (e h)
  have injective : Function.Injective (value ∘ words) := by
    intro x y h
    apply e.injective
    apply Fin.ext
    simpa only [Function.comp_apply, values] using h
  have hb : 0 < b := by
    dsimp [b]
    rw [walshShiftMoment]
    have hd : 0 < walshShiftDegree k := by
      rw [walshShiftDegree, walshQueryCount_clog]
      omega
    positivity
  have nodeBound (t : Fin j) : value (words t) < 2 ^ b := by
    rw [values]
    change (e t).val < 2 ^ (walshShiftDegree k * walshShiftMoment k)
    rw [pow_mul, ← walshShiftCount]
    exact (e t).isLt
  simpa only [values] using hermiteTapeBasisRow_correct words i hfit injective width b hb
    (by simp [width, tally_length]) nodeBound

abbrev WalshIndexedRepairInput := (ℕ × Word) × (Tally × Tally)

def generatedWalshIndexedRepairRow (p : WalshIndexedRepairInput) : List HermiteFraction :=
  hermiteTapeBasisRow
    (hermiteIndexBasisRowInput ((generatedWalshRepairTags p.1,p.2.1),p.2.2))

def walshIndexedRepairScale (p : WalshIndexedRepairInput) : ℕ :=
  walshRepairBankScale p.1.1 + size (repairScanPayload p.1) + size p.2

theorem generatedWalshIndexedRepairRow_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshIndexedRepairInput) := C * (walshIndexedRepairScale p + 1) ^ e
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (generatedWalshIndexedRepairRow p)) := by
  let parked (p : WalshIndexedRepairInput) := (generatedWalshRepairTags p.1,p.2)
  let reorder (p : List Word × (Tally × Tally)) := ((p.1,p.2.1),p.2.2)
  have pack : Easy reorder := by unfold reorder; fun_prop
  obtain ⟨C, e, tags⟩ := generatedWalshRepairTags_bounded
  have scan := ((tags.on (fun p : WalshIndexedRepairInput => p.1)).left
      (fun p => send p.2)).conform (fun _ => rfl) (fun _ => rfl)
      (fun p => (send_prod (generatedWalshRepairHeader p.1,p.2)).symm)
      (fun p => (send_prod (parked p)).symm)
  let scale := walshIndexedRepairScale
  have bank : Dom scale (fun p => walshRepairBankScale p.1.1) :=
    (Dom.base _).mono (fun p => by simp [scale, walshIndexedRepairScale]; omega)
  have payload : Dom scale (fun p => size (repairScanPayload p.1)) :=
    (Dom.base _).mono (fun p => by simp [scale, walshIndexedRepairScale]; omega)
  have rest : Dom scale (fun p => size p.2) :=
    (Dom.base _).mono (fun p => by simp [scale, walshIndexedRepairScale])
  have head := (walshRepairBankHeader_dom.map (fun p : WalshIndexedRepairInput => p.1.1)).sub bank
  have input : Dom scale (fun p => size (generatedWalshRepairHeader p.1,p.2)) := by
    simpa only [generatedWalshRepairHeader, size_prod] using
      (((head.add payload).add (Dom.const scale 1)).add rest).add (Dom.const scale 1)
  have invoices : Dom scale (fun p => C * (walshRepairBankScale p.1.1 + size (repairScanPayload p.1) + 1) ^ e) := by
    apply ((Dom.const scale C).mul (((Dom.base scale).add (Dom.const scale 1)).pow e)).mono
    intro p
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold scale walshIndexedRepairScale
    omega
  have ready : Dom scale (fun p => size (parked p)) := taskOutputDom scan.forget input invoices
  have after := (pack.compose hermiteIndexBasisRowInput_easy).poly.compose hermiteTapeBasisRow_poly
  obtain ⟨_, work, run⟩ := after.on ready
  obtain ⟨power, coefficient, bound⟩ := invoices.add work
  exact ⟨coefficient,power,BoundedTask.of_time ((scan.forget.compose run).mono bound)⟩

private instance (k : ℕ) : Fact (Irreducible (walshShiftModulus k)) :=
  ⟨(walshShiftModulus_spec k).2.1⟩

set_option maxHeartbeats 2000000 in
theorem generatedWalshIndexedRepairRow_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hp : 0 < (walshShiftModulus k).natDegree)
    (hm : walshQueryCount k ≤ 2 ^ (walshShiftModulus k).natDegree)
    (hr : walshShiftCount k = (2 ^ (walshShiftModulus k).natDegree) ^ walshShiftMoment k) :
    let hg := (walshShiftModulus_spec k).1
    let project := shiftFieldProject hg ⟨0,hp⟩
    let node := shiftFieldNodes hg hm
    let row := (finCongr hr).trans (shiftFieldRowOrder hg (walshShiftMoment k))
    let e := walshExceptionalEmbedding k project node row sign
    let j := (walshExceptionalRows k project node row sign).length
    ∀ (hfit : j ≤ walshRepairChecks k) (i : Fin j),
      let weights := generatedWalshIndexedRepairRow
        ((k, List.ofFn (fun q => sign q == 1)),
          (tally i.val, tally (walshShiftDegree k * walshShiftMoment k * j + 2)))
      (∀ q ∈ weights, hermiteFractionValid q) ∧
        weights.map hermiteFractionValue =
          List.ofFn (fun t : Fin j =>
            lagrangeCheckDecode (fun h => ((e h).val : ℚ)) hfit i (t.castLE hfit)) := by
  intro hg project node row e j hfit i
  let tags := walshExceptionalRows k project node row sign
  let words : Fin j → Word := walshPackedRowTag k ∘ e
  have tags_eq : tags.map (walshPackedRowTag k) = (List.finRange j).map words := by
    calc
      _ = List.ofFn words := (List.ofFn_getElem_eq_map tags (walshPackedRowTag k)).symm
      _ = _ := List.ofFn_eq_map
  have scan : generatedWalshRepairTags (k, List.ofFn (fun q => sign q == 1)) =
      (List.finRange j).map words := by
    unfold generatedWalshRepairTags repairScanPayload
    exact (scanWalshRepairTags_correct k sign hp hm hr).trans tags_eq
  let width := tally (walshShiftDegree k * walshShiftMoment k * j + 2)
  let weights := generatedWalshIndexedRepairRow
    ((k, List.ofFn (fun q => sign q == 1)),(tally i.val,width))
  change (∀ q ∈ weights, hermiteFractionValid q) ∧ weights.map hermiteFractionValue = _
  have weights_eq : weights =
      hermiteTapeBasisRow
        ((words i,((List.finRange j).filter (fun h => h != i)).map words),width) := by
    unfold weights generatedWalshIndexedRepairRow
    rw [scan, hermiteIndexBasisRowInput_eq words i]
  rw [weights_eq]
  exact walshTapeRepairBasisRow_correct k project node row sign hfit i

def generatedWalshIndexedRepairApply (p : WalshIndexedRepairInput × List HermiteFraction) :
    HermiteFraction :=
  hermiteRestrictedCheckRow (p.2,generatedWalshIndexedRepairRow p.1)

theorem generatedWalshIndexedRepairApply_bounded :
    ∃ time space : WalshIndexedRepairInput × List HermiteFraction → ℕ,
      BoundedTask time space
        (fun p => send ((generatedWalshRepairHeader p.1.1,p.1.2),p.2))
        (fun p => send (generatedWalshIndexedRepairApply p)) := by
  let parked (p : WalshIndexedRepairInput × List HermiteFraction) :=
    (generatedWalshIndexedRepairRow p.1,p.2)
  obtain ⟨_, _, weights⟩ := generatedWalshIndexedRepairRow_bounded
  have run := ((weights.on (fun p : WalshIndexedRepairInput × List HermiteFraction => p.1)).left
    (fun p => send p.2)).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => (send_prod ((generatedWalshRepairHeader p.1.1,p.1.2),p.2)).symm)
    (fun p => (send_prod (parked p)).symm)
  obtain ⟨_, _, applyRow⟩ := Easy.exchange.poly.compose hermiteRestrictedCheckRow_poly
  exact ⟨_, _, run.compose ((BoundedTask.of_time applyRow).on parked)⟩

set_option maxHeartbeats 2000000 in
theorem generatedWalshIndexedRepairApply_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (hp : 0 < (walshShiftModulus k).natDegree)
    (hm : walshQueryCount k ≤ 2 ^ (walshShiftModulus k).natDegree)
    (hr : walshShiftCount k = (2 ^ (walshShiftModulus k).natDegree) ^ walshShiftMoment k)
    (x : Fin (walshRepairChecks k) → HermiteFraction) (hx : ∀ t, hermiteFractionValid (x t)) :
    let hg := (walshShiftModulus_spec k).1
    let project := shiftFieldProject hg ⟨0,hp⟩
    let node := shiftFieldNodes hg hm
    let row := (finCongr hr).trans (shiftFieldRowOrder hg (walshShiftMoment k))
    let e := walshExceptionalEmbedding k project node row sign
    let j := (walshExceptionalRows k project node row sign).length
    ∀ (hfit : j ≤ walshRepairChecks k) (i : Fin j),
      let out := generatedWalshIndexedRepairApply
        (((k, List.ofFn (fun q => sign q == 1)),
          (tally i.val, tally (walshShiftDegree k * walshShiftMoment k * j + 2))), List.ofFn x)
      hermiteFractionValid out ∧
        hermiteFractionValue out =
          (lagrangeCheckDecode (fun h => ((e h).val : ℚ)) hfit *ᵥ fun t => hermiteFractionValue (x t)) i := by
  intro hg project node row e j hfit i
  obtain ⟨hvalid, hdecode⟩ := generatedWalshIndexedRepairRow_correct k sign hp hm hr hfit i
  simpa only [generatedWalshIndexedRepairApply, Int.cast_natCast] using
    hermiteRestrictedCheckRow_correct (fun h => ((e h).val : ℤ)) hfit i x _ hx hvalid
      (by simpa only [Int.cast_natCast] using hdecode)

#print axioms walshPackedRowTag_value
#print axioms walshTapeRepairBasisRow_correct
#print axioms generatedWalshIndexedRepairRow_bounded
#print axioms generatedWalshIndexedRepairRow_correct
#print axioms generatedWalshIndexedRepairApply_bounded
#print axioms generatedWalshIndexedRepairApply_correct

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
