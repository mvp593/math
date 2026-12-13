/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRepairBasis
import AdaptiveHermiteTapeTranspose

/-! Build the ordered restricted Vandermonde inverse from one scan of the
exceptional Walsh tags, then apply it to the encoded check coordinates. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open Matrix
open private repairScanPayload walshRepairBankHeader_dom walshPackedRowWidth
  from AdaptiveWalshTapeRepairRows
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow

private def distinctTag (p : Word × Word) : Bool :=
  more (p.1,p.2) || more (p.2,p.1)

private theorem distinctTag_easy : Easy distinctTag := by
  unfold distinctTag
  exact (Easy.identity.pair (easy_more Easy.exchange)).compose
    ((easy_more Easy.fst).pair Easy.snd |>.compose (Easy.finite fun p : Bool × Bool => p.1 || p.2))

private theorem distinctTag_eq (a b : Word) :
    distinctTag (a,b) = (value a != value b) := by
  apply Bool.eq_iff_iff.mpr
  simp only [distinctTag, Bool.or_eq_true, more_lt, bne_iff_ne]
  omega

private def keepPeer (p : Word × Word) : List Word :=
  bif distinctTag p then [p.2] else []

private theorem keepPeer_poly : Poly keepPeer := by
  have singleton : Easy (fun p : Word × Word => [p.2]) := by fun_prop
  exact Poly.choose distinctTag_easy.poly singleton.poly (Easy.const []).poly

private def hermitePeers (p : Word × List Word) : List Word := (polyPush keepPeer p).flatten

private theorem hermitePeers_poly : Poly hermitePeers :=
  (Poly.push [] [] keepPeer_poly).compose Easy.flatten.poly

private theorem hermitePeers_eq {j : ℕ} (nodes : Fin j → Word)
    (hn : Function.Injective (value ∘ nodes)) (i : Fin j) (is : List (Fin j)) :
    hermitePeers (nodes i,is.map nodes) = (is.filter (· != i)).map nodes := by
  induction is with
  | nil => rfl
  | cons a as ih =>
    have test : distinctTag (nodes i,nodes a) = (a != i) := by
      rw [distinctTag_eq]
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne]
      exact ⟨fun h e => h (congrArg nodes e.symm ▸ rfl),
        fun h e => h (hn e).symm⟩
    change keepPeer (nodes i,nodes a) ++ hermitePeers (nodes i,as.map nodes) =
      ((a :: as).filter (· != i)).map nodes
    rw [ih]
    cases h : (a != i) <;> simp [keepPeer, test, h]

private def hermiteBankWidth (p : List Word × Tally) : Tally :=
  (p.1.map (fun _ => p.2)).flatten ++ [(),()]

private theorem hermiteBankWidth_poly : Poly hermiteBankWidth := by
  have get : Easy (fun p : Tally × Word => p.1) := by fun_prop
  have pad : Easy (fun p : Tally => p ++ [(),()]) := by fun_prop
  exact (Easy.exchange.poly.compose (Poly.push [] [] get.poly)).compose
    (Easy.flatten.compose pad).poly

private theorem hermiteBankWidth_eq (tags : List Word) (b : ℕ) :
    hermiteBankWidth (tags,tally b) = tally (b * tags.length + 2) := by
  induction tags with
  | nil => rfl
  | cons a tags ih =>
    change (tally b ++ (tags.map (fun _ => tally b)).flatten) ++ [(),()] = _
    rw [List.append_assoc]
    change tally b ++ hermiteBankWidth (tags,tally b) = _
    rw [ih, List.length_cons, Nat.mul_succ]
    simp [tally, Nat.add_assoc, Nat.add_comm]

private def hermiteBankRow (p : (List Word × Tally) × Word) : List HermiteFraction :=
  hermiteTapeBasisRow ((p.2,hermitePeers (p.2,p.1.1)),p.1.2)

private theorem hermiteBankRow_poly : Poly hermiteBankRow := by
  have key : Easy (fun p : (List Word × Tally) × Word => (p.2,p.1.1)) := by fun_prop
  have width : Easy (fun p : (List Word × Tally) × Word => p.1.2) := by fun_prop
  exact ((Easy.snd.poly.pair (key.poly.compose hermitePeers_poly)).pair width.poly).compose
    hermiteTapeBasisRow_poly

def hermiteTapeBasisBank (p : List Word × Tally) : List (List HermiteFraction) :=
  polyPush hermiteBankRow ((p.1,hermiteBankWidth p),p.1)

theorem hermiteTapeBasisBank_poly : Poly hermiteTapeBasisBank :=
  ((Easy.fst.poly.pair hermiteBankWidth_poly).pair Easy.fst.poly).compose
    (Poly.push ([],[]) [] hermiteBankRow_poly)

private theorem hermiteTapeBasisBank_eq {j : ℕ} (nodes : Fin j → Word)
    (hn : Function.Injective (value ∘ nodes)) (b : ℕ) :
    hermiteTapeBasisBank (List.ofFn nodes,tally b) =
      List.ofFn (fun i : Fin j =>
        hermiteTapeBasisRow ((nodes i,((List.finRange j).filter (· != i)).map nodes),
          tally (b * j + 2))) := by
  unfold hermiteTapeBasisBank polyPush
  simp only [hermiteBankWidth_eq, List.length_ofFn, List.map_ofFn, Function.comp_def]
  congr 1
  funext i
  rw [hermiteBankRow, List.ofFn_eq_map, hermitePeers_eq nodes hn]

private instance (k : ℕ) : Fact (Irreducible (walshShiftModulus k)) :=
  ⟨(walshShiftModulus_spec k).2.1⟩

private theorem repairDegree_pos (k : ℕ) : 0 < (walshShiftModulus k).natDegree := by
  rw [(walshShiftModulus_spec k).2.2, walshShiftDegree, walshQueryCount_clog]
  omega

private theorem repairQuery_count (k : ℕ) :
    walshQueryCount k ≤ 2 ^ (walshShiftModulus k).natDegree := by
  rw [(walshShiftModulus_spec k).2.2, walshShiftDegree]
  exact Nat.le_pow_clog (by decide) _

private theorem repairShift_count (k : ℕ) :
    walshShiftCount k = (2 ^ (walshShiftModulus k).natDegree) ^ walshShiftMoment k := by
  rw [(walshShiftModulus_spec k).2.2, walshShiftCount]

noncomputable def walshTapeRepairPositions (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    List (Fin (walshShiftCount k)) :=
  let hg := (walshShiftModulus_spec k).1
  walshExceptionalRows k (shiftFieldProject hg ⟨0,repairDegree_pos k⟩)
    (shiftFieldNodes hg (repairQuery_count k))
    ((finCongr (repairShift_count k)).trans (shiftFieldRowOrder hg (walshShiftMoment k))) sign

noncomputable def walshTapeRepairEmbedding (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    Fin (walshTapeRepairPositions k sign).length ↪ Fin (walshShiftCount k) :=
  ⟨(walshTapeRepairPositions k sign).get, by
    have h : (walshTapeRepairPositions k sign).Nodup := (List.nodup_finRange _).filter _
    exact h.injective_get⟩

theorem generatedWalshRepairTags_eq_positions (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    generatedWalshRepairTags (k,List.ofFn (fun t => sign t == 1)) =
      (walshTapeRepairPositions k sign).map (walshPackedRowTag k) := by
  exact scanWalshRepairTags_correct k sign (repairDegree_pos k) (repairQuery_count k)
    (repairShift_count k)

theorem walshTapeRepairPositions_fit (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    (walshTapeRepairPositions k sign).length ≤ walshRepairChecks k := by
  have h := generatedWalshRepairTags_length k sign
  rwa [generatedWalshRepairTags_eq_positions, List.length_map] at h

def walshRepairRowsScale (p : ℕ × Word) : ℕ :=
  walshRepairBankScale p.1 + size (repairScanPayload p)

private theorem walshRepairHeader_dom :
    Dom walshRepairRowsScale (fun p => size (generatedWalshRepairHeader p)) := by
  have bank : Dom walshRepairRowsScale (walshRepairBankScale ∘ Prod.fst) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have payload : Dom walshRepairRowsScale (fun p => size (repairScanPayload p)) :=
    (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  have head := (walshRepairBankHeader_dom.map (fun p : ℕ × Word => p.1)).sub bank
  simpa only [generatedWalshRepairHeader, size_prod] using
    (head.add payload).add (Dom.const walshRepairRowsScale 1)

def generatedWalshRepairBasisBank (p : ℕ × Word) : List (List HermiteFraction) :=
  hermiteTapeBasisBank (generatedWalshRepairTags p,(generatedWalshRepairHeader p).1.2)

private abbrev PackedRepairHeader :=
  (((Tally × Tally) × ((Tally × Tally) × Word)) × Tally) × (Tally × Word)

theorem generatedWalshRepairBasisBank_task :
    Task.BT walshRepairRowsScale (fun p => send (generatedWalshRepairHeader p))
      (fun p => send (generatedWalshRepairBasisBank p)) := by
  let width (p : ℕ × Word) := (generatedWalshRepairHeader p).1.2
  let parked (p : ℕ × Word) := (generatedWalshRepairTags p,width p)
  have attachEasy : Easy (fun h : PackedRepairHeader => (h,h.1.2)) := by fun_prop
  have attach : Task (fun p => size (generatedWalshRepairHeader p))
      (fun p => send (generatedWalshRepairHeader p))
      (fun p => send (generatedWalshRepairHeader p,width p)) :=
    attachEasy.on generatedWalshRepairHeader
  obtain ⟨C, e, scan⟩ := generatedWalshRepairTags_bounded
  have tags := (scan.forget.left (fun p => send (width p))).conform (fun _ => rfl)
    (fun p => (send_prod (generatedWalshRepairHeader p,width p)).symm)
    (fun p => (send_prod (parked p)).symm)
  have invoice : Dom walshRepairRowsScale
      (fun p => C * (walshRepairBankScale p.1 + size (repairScanPayload p) + 1) ^ e) :=
    (Dom.const _ C).mul (((Dom.base walshRepairRowsScale).add (Dom.const _ 1)).pow e)
  have first := attach.compose tags
  have firstDom := walshRepairHeader_dom.add invoice
  have ready : Dom walshRepairRowsScale (fun p => size (parked p)) :=
    taskOutputDom first walshRepairHeader_dom firstDom
  obtain ⟨_, hb, build⟩ := hermiteTapeBasisBank_poly.on ready
  exact ⟨_, firstDom.add hb, first.compose build⟩

theorem generatedWalshRepairBasisBank_bounded :
    ∃ C e : ℕ,
      let budget (p : ℕ × Word) := C * (walshRepairRowsScale p + 1) ^ e
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p) + budget p)
        (fun p => send (generatedWalshRepairHeader p))
        (fun p => send (generatedWalshRepairBasisBank p)) := by
  obtain ⟨_, ⟨e,C,ht⟩, task⟩ := generatedWalshRepairBasisBank_task
  exact ⟨C,e,BoundedTask.of_time (task.mono ht)⟩

private noncomputable def walshRepairRowsFor (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshTapeRepairPositions k sign).length) : List HermiteFraction :=
  let j := (walshTapeRepairPositions k sign).length
  let tags : Fin j → Word := walshPackedRowTag k ∘ walshTapeRepairEmbedding k sign
  let peers := ((List.finRange j).filter (· != i)).map tags
  hermiteTapeBasisRow ((tags i,peers),tally (walshPackedRowWidth k * j + 2))

theorem generatedWalshRepairBasisBank_ordered (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) :
    generatedWalshRepairBasisBank (k,List.ofFn (fun t => sign t == 1)) =
      List.ofFn (walshRepairRowsFor k sign) := by
  let words := walshPackedRowTag k ∘ walshTapeRepairEmbedding k sign
  have hinj : Function.Injective (value ∘ words) := by
    intro a b hab
    apply (walshTapeRepairEmbedding k sign).injective
    apply Fin.ext
    simpa only [words,Function.comp_apply,walshPackedRowTag_value] using hab
  have form : (walshTapeRepairPositions k sign).map (walshPackedRowTag k) = List.ofFn words :=
    (List.ofFn_getElem_eq_map _ _).symm
  unfold generatedWalshRepairBasisBank
  rw [generatedWalshRepairTags_eq_positions,form]
  exact hermiteTapeBasisBank_eq words hinj (walshPackedRowWidth k)

theorem walshRepairRowsFor_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (i : Fin (walshTapeRepairPositions k sign).length) :
    let e := walshTapeRepairEmbedding k sign
    let hfit := walshTapeRepairPositions_fit k sign
    (∀ q ∈ walshRepairRowsFor k sign i, hermiteFractionValid q) ∧
      (walshRepairRowsFor k sign i).map hermiteFractionValue =
        List.ofFn (fun t =>
          lagrangeCheckDecode (fun h => ((e h).val : ℚ)) hfit i (t.castLE hfit)) := by
  let hg := (walshShiftModulus_spec k).1
  exact walshTapeRepairBasisRow_correct k (shiftFieldProject hg ⟨0,repairDegree_pos k⟩)
    (shiftFieldNodes hg (repairQuery_count k))
    ((finCongr (repairShift_count k)).trans (shiftFieldRowOrder hg (walshShiftMoment k))) sign
    (walshTapeRepairPositions_fit k sign) i

def generatedWalshRepairSolve (p : (ℕ × Word) × List HermiteFraction) : List HermiteFraction :=
  polyPush hermiteRestrictedCheckRow (p.2,generatedWalshRepairBasisBank p.1)

def walshRepairSolveScale (p : (ℕ × Word) × List HermiteFraction) : ℕ :=
  walshRepairRowsScale p.1 + size p.2

theorem generatedWalshRepairSolve_bounded :
    ∃ C e : ℕ,
      let budget (p : (ℕ × Word) × List HermiteFraction) := C * (walshRepairSolveScale p + 1) ^ e
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (generatedWalshRepairSolve p)) := by
  let parked (p : (ℕ × Word) × List HermiteFraction) := (generatedWalshRepairBasisBank p.1,p.2)
  obtain ⟨_, hb, bank⟩ := generatedWalshRepairBasisBank_task
  have setup := ((bank.on (fun p : (ℕ × Word) × List HermiteFraction => p.1)).left
      (fun p => send p.2)).conform (fun _ => rfl)
    (fun p => (send_prod (generatedWalshRepairHeader p.1,p.2)).symm)
    (fun p => (send_prod (parked p)).symm)
  let scale := walshRepairSolveScale
  have rows : Dom scale (walshRepairRowsScale ∘ Prod.fst) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have checks : Dom scale (fun p => size p.2) :=
    (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  have input : Dom scale (fun p => size (generatedWalshRepairHeader p.1,p.2)) := by
    have h := (walshRepairHeader_dom.map (fun p : (ℕ × Word) × List HermiteFraction => p.1)).sub rows
    simpa only [size_prod] using (h.add checks).add (Dom.const scale 1)
  have setupDom := (hb.map (fun p : (ℕ × Word) × List HermiteFraction => p.1)).sub rows
  have ready : Dom scale (fun p => size (parked p)) := taskOutputDom setup input setupDom
  have solve := Easy.exchange.poly.compose (Poly.push [] [] hermiteRestrictedCheckRow_poly)
  obtain ⟨_, hd, finish⟩ := solve.on ready
  obtain ⟨e,C,charge⟩ := setupDom.add hd
  exact ⟨C,e,BoundedTask.of_time ((setup.compose finish).mono charge)⟩

set_option maxHeartbeats 1500000 in
theorem generatedWalshRepairSolve_correct (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (x : Fin (walshRepairChecks k) → HermiteFraction) (hx : ∀ t, hermiteFractionValid (x t)) :
    let e := walshTapeRepairEmbedding k sign
    let hfit := walshTapeRepairPositions_fit k sign
    let out := generatedWalshRepairSolve ((k,List.ofFn (fun q => sign q == 1)),List.ofFn x)
    (∀ q ∈ out, hermiteFractionValid q) ∧
      out.map hermiteFractionValue =
        List.ofFn ((lagrangeCheckDecode (fun h => ((e h).val : ℚ)) hfit) *ᵥ
          fun t => hermiteFractionValue (x t)) := by
  intro e hfit out
  let row (i : Fin (walshTapeRepairPositions k sign).length) :=
    hermiteRestrictedCheckRow (List.ofFn x,walshRepairRowsFor k sign i)
  have hout : out = List.ofFn row := by
    calc
      _ = polyPush hermiteRestrictedCheckRow (List.ofFn x,List.ofFn (walshRepairRowsFor k sign)) :=
        congrArg (fun bank => polyPush hermiteRestrictedCheckRow (List.ofFn x,bank))
          (generatedWalshRepairBasisBank_ordered k sign)
      _ = _ := by simp only [polyPush, List.map_ofFn, Function.comp_def, row]
  have hr (i : Fin (walshTapeRepairPositions k sign).length) :=
    hermiteRestrictedCheckRow_correct (fun h => ((e h).val : ℤ)) hfit i x
      (walshRepairRowsFor k sign i) hx (walshRepairRowsFor_correct k sign i).1
      (by simpa only [Int.cast_natCast] using (walshRepairRowsFor_correct k sign i).2)
  rw [hout]
  refine ⟨?_, ?_⟩
  · intro q hq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
    exact (hr i).1
  · rw [List.map_ofFn]
    congr 1
    funext i
    simpa only [Function.comp_apply, Int.cast_natCast] using (hr i).2

abbrev GeneratedRepairTransposeInput := (ℕ × Word) × (Tally × List HermiteFraction)

/-- Apply the transpose of the generated restricted inverse to the supplied
compact residual, with a zero suffix to restore the check-vector width. -/
def generatedWalshRepairTranspose (p : GeneratedRepairTransposeInput) : List HermiteFraction :=
  hermiteRestrictedTransposeApply (p.2,generatedWalshRepairBasisBank p.1)

theorem generatedWalshRepairTranspose_bounded :
    ∃ C e : ℕ,
      let budget (p : GeneratedRepairTransposeInput) :=
        C * (walshRepairRowsScale p.1 + size p.2 + 1) ^ e
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (generatedWalshRepairTranspose p)) := by
  let parked (p : GeneratedRepairTransposeInput) := (generatedWalshRepairBasisBank p.1,p.2)
  let scale (p : GeneratedRepairTransposeInput) := walshRepairRowsScale p.1 + size p.2
  obtain ⟨_, hb, bank⟩ := generatedWalshRepairBasisBank_task
  have setup := ((bank.on (fun p : GeneratedRepairTransposeInput => p.1)).left
      (fun p => send p.2)).conform (fun _ => rfl)
    (fun p => (send_prod (generatedWalshRepairHeader p.1,p.2)).symm)
    (fun p => (send_prod (parked p)).symm)
  have rows : Dom scale (walshRepairRowsScale ∘ Prod.fst) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have checks : Dom scale (fun p => size p.2) :=
    (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  have input : Dom scale (fun p => size (generatedWalshRepairHeader p.1,p.2)) := by
    have h := (walshRepairHeader_dom.map (fun p : GeneratedRepairTransposeInput => p.1)).sub rows
    simpa only [size_prod] using (h.add checks).add (Dom.const scale 1)
  have setupDom := (hb.map (fun p : GeneratedRepairTransposeInput => p.1)).sub rows
  have ready : Dom scale (fun p => size (parked p)) := taskOutputDom setup input setupDom
  have solve := Easy.exchange.poly.compose hermiteRestrictedTransposeApply_poly
  obtain ⟨_, hd, finish⟩ := solve.on ready
  obtain ⟨e,C,charge⟩ := setupDom.add hd
  exact ⟨C,e,BoundedTask.of_time ((setup.compose finish).mono charge)⟩

set_option maxHeartbeats 1500000 in
theorem generatedWalshRepairTranspose_correct (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2)
    (y : Fin (walshTapeRepairPositions k sign).length → HermiteFraction)
    (hy : ∀ t, hermiteFractionValid (y t)) :
    let e := walshTapeRepairEmbedding k sign
    let hfit := walshTapeRepairPositions_fit k sign
    let out := generatedWalshRepairTranspose
      ((k,List.ofFn (fun q => sign q == 1)),(tally (walshRepairChecks k),List.ofFn y))
    (∀ q ∈ out, hermiteFractionValid q) ∧
      out.map hermiteFractionValue =
        List.ofFn ((lagrangeCheckDecode (fun h => ((e h).val : ℚ)) hfit)ᵀ *ᵥ
          fun t => hermiteFractionValue (y t)) := by
  intro e hfit out
  let j := (walshTapeRepairPositions k sign).length
  let row := walshRepairRowsFor k sign
  have len (i : Fin j) : (row i).length = j := by
    simpa only [row, List.length_map, List.length_ofFn] using
      congrArg List.length (walshRepairRowsFor_correct k sign i).2
  let A (i t : Fin j) := (row i)[t.val]'(by rw [len i]; exact t.isLt)
  have rows (i : Fin j) : List.ofFn (A i) = row i := by
    apply List.ext_getElem
    · rw [List.length_ofFn, len]
    · intro t ht hs
      rw [List.getElem_ofFn]
  have valid (i t : Fin j) : hermiteFractionValid (A i t) := by
    apply (walshRepairRowsFor_correct k sign i).1
    change A i t ∈ row i
    rw [← rows i]
    exact List.mem_ofFn.mpr ⟨t,rfl⟩
  have decode (i t : Fin j) : hermiteFractionValue (A i t) =
      lagrangeCheckDecode (fun h => (((e h).val : ℤ) : ℚ)) hfit i (t.castLE hfit) := by
    have hm := (walshRepairRowsFor_correct k sign i).2
    rw [show walshRepairRowsFor k sign i = row i from rfl, ← rows i, List.map_ofFn] at hm
    simpa only [Function.comp_apply, Int.cast_natCast] using congrFun (List.ofFn_injective hm) t
  have expr : out = hermiteRestrictedTransposeApply
      ((tally (walshRepairChecks k),List.ofFn y),List.ofFn (fun i => List.ofFn (A i))) := by
    unfold out generatedWalshRepairTranspose
    rw [generatedWalshRepairBasisBank_ordered]
    congr 2
    exact congrArg List.ofFn (funext fun i => (rows i).symm)
  rw [expr]
  simpa only [Int.cast_natCast] using hermiteRestrictedTransposeApply_correct
    (fun h => ((e h).val : ℤ)) hfit A y valid hy decode

private def hermiteAlignedPairs (p : List HermiteFraction × List HermiteFraction) :
    List (HermiteFraction × HermiteFraction) :=
  (cutLists (ruler p.1, zipSafe hermiteFractionZero hermiteFractionZero p)).1

private theorem hermiteAlignedPairs_easy : Easy hermiteAlignedPairs := by
  have ticks : Easy (fun p : List HermiteFraction × List HermiteFraction => ruler p.1) := by
    fun_prop
  have cut : Easy (cutLists : Tally × List (HermiteFraction × HermiteFraction) → _) :=
    easy_cut Easy.identity
  exact (ticks.pair (Easy.zipSafe hermiteFractionZero hermiteFractionZero)).compose
    (cut.compose Easy.fst)

private theorem hermiteAlignedPairs_ofFn {j : ℕ} (d v : Fin j → HermiteFraction) :
    hermiteAlignedPairs (List.ofFn d,List.ofFn v) = List.ofFn (fun i => (d i,v i)) := by
  have pairs : (List.ofFn d).zip (List.ofFn v) = List.ofFn (fun i => (d i,v i)) := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp [List.getElem_zip]
  unfold hermiteAlignedPairs zipSafe
  rw [List.zip_append (by simp : (List.ofFn d).length = (List.ofFn v).length), pairs]
  simp [cutLists, ruler]

private def scaleHermiteResidual (p : List HermiteFraction × List HermiteFraction) :
    List HermiteFraction := (hermiteAlignedPairs p).map hermiteFractionMul

private theorem scaleHermiteResidual_poly : Poly scaleHermiteResidual :=
  hermiteAlignedPairs_easy.poly.compose (Poly.maps hermiteFractionMul hermiteFractionMul_poly)

private theorem scaleHermiteResidual_ofFn {j : ℕ} (d v : Fin j → HermiteFraction) :
    scaleHermiteResidual (List.ofFn d,List.ofFn v) =
      List.ofFn (fun i => hermiteFractionMul (d i,v i)) := by
  rw [scaleHermiteResidual, hermiteAlignedPairs_ofFn, List.map_ofFn]
  rfl

abbrev WalshRepairPassData := Tally × (List HermiteFraction × List HermiteFraction)

private def walshRepairPasses (p : HermiteBank × WalshRepairPassData) : List HermiteFraction :=
  let forward := polyPush hermiteRestrictedCheckRow (p.2.2.2,p.1)
  let scaled := scaleHermiteResidual (p.2.2.1,forward)
  hermiteRestrictedTransposeApply ((p.2.1,scaled),p.1)

private theorem walshRepairPasses_poly : Poly walshRepairPasses := by
  have args : Easy (fun p : HermiteBank × WalshRepairPassData => (p.2.2.2,p.1)) := by
    fun_prop
  have diagonal : Easy (fun p : HermiteBank × WalshRepairPassData => p.2.2.1) := by fun_prop
  have width : Easy (fun p : HermiteBank × WalshRepairPassData => p.2.1) := by fun_prop
  have forward := args.poly.compose (Poly.push [] [] hermiteRestrictedCheckRow_poly)
  have scaled := (diagonal.poly.pair forward).compose scaleHermiteResidual_poly
  exact ((width.poly.pair scaled).pair Easy.fst.poly).compose hermiteRestrictedTransposeApply_poly

abbrev GeneratedWalshRepairPassInput := (ℕ × Word) × WalshRepairPassData

/-- Generate one inverse bank, apply it to the checks, and apply its transpose
to the resulting residual after multiplication by the supplied diagonal. -/
def generatedWalshRepairPasses (p : GeneratedWalshRepairPassInput) : List HermiteFraction :=
  walshRepairPasses (generatedWalshRepairBasisBank p.1,p.2)

private theorem generatedWalshRepairWith_bounded {A B : Type} [Codec A] [Codec B]
    (run : HermiteBank × A → B) (hrun : Poly run) :
    ∃ C m : ℕ,
      let budget (p : (ℕ × Word) × A) :=
        C * (walshRepairRowsScale p.1 + size p.2 + 1) ^ m
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (run (generatedWalshRepairBasisBank p.1,p.2))) := by
  let parked (p : (ℕ × Word) × A) := (generatedWalshRepairBasisBank p.1,p.2)
  let scale (p : (ℕ × Word) × A) := walshRepairRowsScale p.1 + size p.2
  obtain ⟨_, hb, bank⟩ := generatedWalshRepairBasisBank_task
  have setup := ((bank.on (fun p : (ℕ × Word) × A => p.1)).left
      (fun p => send p.2)).conform (fun _ => rfl)
    (fun p => (send_prod (generatedWalshRepairHeader p.1,p.2)).symm)
    (fun p => (send_prod (parked p)).symm)
  have rows : Dom scale (walshRepairRowsScale ∘ Prod.fst) :=
    (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have data : Dom scale (fun p => size p.2) :=
    (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  have input : Dom scale (fun p => size (generatedWalshRepairHeader p.1,p.2)) := by
    have h := (walshRepairHeader_dom.map (fun p : (ℕ × Word) × A => p.1)).sub rows
    simpa only [size_prod] using (h.add data).add (Dom.const scale 1)
  have setupDom := (hb.map (fun p : (ℕ × Word) × A => p.1)).sub rows
  have ready : Dom scale (fun p => size (parked p)) := taskOutputDom setup input setupDom
  obtain ⟨_, hd, finish⟩ := hrun.on ready
  obtain ⟨m,C,charge⟩ := setupDom.add hd
  exact ⟨C,m,BoundedTask.of_time ((setup.compose finish).mono charge)⟩

theorem generatedWalshRepairPasses_bounded :
    ∃ C m : ℕ,
      let budget (p : GeneratedWalshRepairPassInput) :=
        C * (walshRepairRowsScale p.1 + size p.2 + 1) ^ m
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (generatedWalshRepairPasses p)) :=
  generatedWalshRepairWith_bounded walshRepairPasses walshRepairPasses_poly

set_option maxHeartbeats 1500000 in
theorem generatedWalshRepairPasses_correct (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2)
    (d : Fin (walshTapeRepairPositions k sign).length → HermiteFraction)
    (x : Fin (walshRepairChecks k) → HermiteFraction)
    (hd : ∀ t, hermiteFractionValid (d t)) (hx : ∀ t, hermiteFractionValid (x t)) :
    let e := walshTapeRepairEmbedding k sign
    let hfit := walshTapeRepairPositions_fit k sign
    let L := lagrangeCheckDecode (fun h => ((e h).val : ℚ)) hfit
    let out := generatedWalshRepairPasses
      ((k,List.ofFn (fun q => sign q == 1)),(tally (walshRepairChecks k),List.ofFn d,List.ofFn x))
    (∀ q ∈ out, hermiteFractionValid q) ∧ out.map hermiteFractionValue =
      List.ofFn (Lᵀ *ᵥ ((hermiteFractionValue ∘ d) * (L *ᵥ (hermiteFractionValue ∘ x)))) := by
  intro e hfit L out
  let header := (k,List.ofFn (fun q => sign q == 1))
  let v i := hermiteRestrictedCheckRow (List.ofFn x,walshRepairRowsFor k sign i)
  let y i := hermiteFractionMul (d i,v i)
  have hvList : generatedWalshRepairSolve (header,List.ofFn x) = List.ofFn v := by
    unfold generatedWalshRepairSolve header
    rw [generatedWalshRepairBasisBank_ordered]
    simp only [polyPush, List.map_ofFn, Function.comp_def, v]
  have hv := generatedWalshRepairSolve_correct k sign x hx
  change (∀ q ∈ generatedWalshRepairSolve (header,List.ofFn x), hermiteFractionValid q) ∧
    (generatedWalshRepairSolve (header,List.ofFn x)).map hermiteFractionValue = _ at hv
  rw [hvList, List.map_ofFn] at hv
  have hy i : hermiteFractionValid (y i) :=
    hermiteFractionMul_valid _ _ (hd i) (hv.1 _ (List.mem_ofFn.mpr ⟨i,rfl⟩))
  have hval : hermiteFractionValue ∘ y =
      (hermiteFractionValue ∘ d) * (L *ᵥ (hermiteFractionValue ∘ x)) := by
    funext i
    exact (hermiteFractionMul_value (d i) (v i)).trans
      (congrArg (hermiteFractionValue (d i) * ·) (congrFun (List.ofFn_injective hv.2) i))
  have hout : out = generatedWalshRepairTranspose (header,(tally (walshRepairChecks k),List.ofFn y)) := by
    change hermiteRestrictedTransposeApply
      ((tally (walshRepairChecks k),scaleHermiteResidual
        (List.ofFn d,generatedWalshRepairSolve (header,List.ofFn x))),generatedWalshRepairBasisBank header) = _
    rw [hvList, scaleHermiteResidual_ofFn]
    rfl
  obtain ⟨hvalid,hdecoded⟩ := generatedWalshRepairTranspose_correct k sign y hy
  refine ⟨by rwa [hout], ?_⟩
  rw [hout]
  rw [← hval]
  exact hdecoded

/-- The two tape passes compute the first correction vector from a supplied
encoding of the predictor diagonal and the combined checks. -/
theorem generatedWalshRepairPasses_correction (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (z : ℚ)
    (predictor : Fin (walshShiftCount k) → ℚ)
    (checks : (Fin (walshRepairChecks k) → ℚ) × (Fin (walshRepairChecks k) → ℚ))
    (d : Fin (walshTapeRepairPositions k sign).length → HermiteFraction)
    (x : Fin (walshRepairChecks k) → HermiteFraction)
    (hd : ∀ t, hermiteFractionValid (d t)) (hx : ∀ t, hermiteFractionValid (x t))
    (diag : ∀ t, hermiteFractionValue (d t) = -(predictor (walshTapeRepairEmbedding k sign t) + 2*z) / 2)
    (syndrome : ∀ t, hermiteFractionValue (x t) = (checks.1 - z • checks.2) t) :
    let out := generatedWalshRepairPasses
      ((k,List.ofFn (fun q => sign q == 1)),(tally (walshRepairChecks k),List.ofFn d,List.ofFn x))
    (∀ q ∈ out, hermiteFractionValid q) ∧ out.map hermiteFractionValue =
      List.ofFn (binaryHermiteCorrection (fun i => (i.val : ℚ)) predictor z
        (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign) checks).1 := by
  intro out
  obtain ⟨valid, decoded⟩ := generatedWalshRepairPasses_correct k sign d x hd hx
  refine ⟨valid, decoded.trans ?_⟩
  rw [show hermiteFractionValue ∘ d = _ from funext diag,
    show hermiteFractionValue ∘ x = checks.1 - z • checks.2 from funext syndrome]
  rfl

private def hermiteNeg (q : HermiteFraction) : HermiteFraction := ((!q.1.1,q.1.2),q.2)

private theorem hermiteNeg_easy : Easy hermiteNeg := by
  have sign : Easy (fun q : HermiteFraction => q.1.1) := by fun_prop
  have mag : Easy (fun q : HermiteFraction => q.1.2) := by fun_prop
  exact ((sign.compose (Easy.finite (fun b : Bool => !b))).pair mag).pair Easy.snd

private theorem hermiteNeg_value (q : HermiteFraction) :
    hermiteFractionValue (hermiteNeg q) = -hermiteFractionValue q := by
  rcases q with ⟨⟨b,num⟩,den⟩
  cases b <;> simp [hermiteNeg, hermiteFractionValue, Grid.whole, Grid.tag, neg_div]

private def hermiteTwo : HermiteFraction := ((false,[false,true]),[true])
private def hermiteNegHalf : HermiteFraction := ((true,[true]),[false,true])

private theorem hermiteTwo_value : hermiteFractionValue hermiteTwo = 2 := by
  norm_num [hermiteFractionValue, hermiteTwo, Grid.whole, Grid.tag, Bits.value, Bits.digit]

private theorem hermiteNegHalf_value : hermiteFractionValue hermiteNegHalf = -1 / 2 := by
  norm_num [hermiteFractionValue, hermiteNegHalf, Grid.whole, Grid.tag, Bits.value, Bits.digit]

private def hermiteDiagonal (p : HermiteFraction × HermiteFraction) : HermiteFraction :=
  hermiteFractionMul (hermiteNegHalf,hermiteFractionAdd (p.2,hermiteFractionMul (hermiteTwo,p.1)))

private theorem hermiteDiagonal_poly : Poly hermiteDiagonal := by
  have input : Easy (fun p : HermiteFraction × HermiteFraction => (hermiteTwo,p.1)) := by fun_prop
  have doubled := input.poly.compose hermiteFractionMul_poly
  have sum := (Easy.snd.poly.pair doubled).compose hermiteFractionAdd_poly
  have negHalf : Easy (fun _ : HermiteFraction × HermiteFraction => hermiteNegHalf) := Easy.const _
  exact (negHalf.poly.pair sum).compose hermiteFractionMul_poly

private theorem hermiteDiagonal_spec (z p : HermiteFraction)
    (hz : hermiteFractionValid z) (hp : hermiteFractionValid p) :
    hermiteFractionValid (hermiteDiagonal (z,p)) ∧ hermiteFractionValue (hermiteDiagonal (z,p)) =
      -(hermiteFractionValue p + 2 * hermiteFractionValue z) / 2 := by
  have valid₂ : hermiteFractionValid hermiteTwo := by change 0 < 1; decide
  have validHalf : hermiteFractionValid hermiteNegHalf := by change 0 < 2; decide
  have hv := hermiteFractionMul_valid hermiteTwo z valid₂ hz
  refine ⟨hermiteFractionMul_valid _ _ validHalf (hermiteFractionAdd_valid _ _ hp hv), ?_⟩
  unfold hermiteDiagonal
  rw [hermiteFractionMul_value, hermiteFractionAdd_value _ _ hp hv, hermiteFractionMul_value,
    hermiteTwo_value, hermiteNegHalf_value]
  ring

private def hermiteSyndrome (p : HermiteFraction × (HermiteFraction × HermiteFraction)) :
    HermiteFraction := hermiteFractionAdd (p.2.1,hermiteFractionMul (hermiteNeg p.1,p.2.2))

private theorem hermiteSyndrome_poly : Poly hermiteSyndrome := by
  have x : Easy (fun p : HermiteFraction × (HermiteFraction × HermiteFraction) => p.2.1) := by fun_prop
  have y : Easy (fun p : HermiteFraction × (HermiteFraction × HermiteFraction) => p.2.2) := by fun_prop
  have prod := ((Easy.fst.compose hermiteNeg_easy).pair y).poly.compose hermiteFractionMul_poly
  exact (x.poly.pair prod).compose hermiteFractionAdd_poly

private theorem hermiteSyndrome_spec (z x y : HermiteFraction) (hz : hermiteFractionValid z)
    (hx : hermiteFractionValid x) (hy : hermiteFractionValid y) :
    hermiteFractionValid (hermiteSyndrome (z,x,y)) ∧ hermiteFractionValue (hermiteSyndrome (z,x,y)) =
      hermiteFractionValue x - hermiteFractionValue z * hermiteFractionValue y := by
  have hv := hermiteFractionMul_valid (hermiteNeg z) y hz hy
  refine ⟨hermiteFractionAdd_valid _ _ hx hv, ?_⟩
  unfold hermiteSyndrome
  rw [hermiteFractionAdd_value _ _ hx hv, hermiteFractionMul_value, hermiteNeg_value, neg_mul, sub_eq_add_neg]

abbrev WalshRepairCorrectionData := (Tally × HermiteFraction) ×
  (List HermiteFraction × (List HermiteFraction × List HermiteFraction))

private def walshRepairPassData (p : WalshRepairCorrectionData) : WalshRepairPassData :=
  let z := p.1.2
  (p.1.1, polyPush hermiteDiagonal (z,p.2.1), polyPush hermiteSyndrome (z,hermiteAlignedPairs p.2.2))

private theorem walshRepairPassData_poly : Poly walshRepairPassData := by
  have width : Easy (fun p : WalshRepairCorrectionData => p.1.1) := by fun_prop
  have diagonal : Easy (fun p : WalshRepairCorrectionData => (p.1.2,p.2.1)) := by fun_prop
  have scalar : Easy (fun p : WalshRepairCorrectionData => p.1.2) := by fun_prop
  have checks : Easy (fun p : WalshRepairCorrectionData => p.2.2) := by fun_prop
  exact width.poly.pair ((diagonal.poly.compose
    (Poly.push hermiteFractionZero hermiteFractionZero hermiteDiagonal_poly)).pair
    ((scalar.pair (checks.compose hermiteAlignedPairs_easy)).poly.compose
      (Poly.push hermiteFractionZero (hermiteFractionZero,hermiteFractionZero) hermiteSyndrome_poly)))

private def walshRepairCorrectionVectors (p : HermiteBank × WalshRepairCorrectionData) :
    List HermiteFraction × List HermiteFraction :=
  let out := walshRepairPasses (p.1,walshRepairPassData p.2)
  (out,polyPush hermiteFractionMul (p.2.1.2,out))

private theorem walshRepairCorrectionVectors_poly : Poly walshRepairCorrectionVectors := by
  have scalar : Easy (fun p : HermiteBank × WalshRepairCorrectionData => p.2.1.2) := by fun_prop
  have out := (Easy.fst.poly.pair (Easy.snd.poly.compose walshRepairPassData_poly)).compose
    walshRepairPasses_poly
  exact (scalar.poly.pair out).compose (Easy.snd.poly.pair
    (Poly.push hermiteFractionZero hermiteFractionZero hermiteFractionMul_poly))

abbrev GeneratedWalshRepairCorrectionInput := (ℕ × Word) × WalshRepairCorrectionData

/-- From the sign header, exceptional predictor values, and both spectral check
vectors, generate the inverse bank and compute both correction vectors. -/
def generatedWalshRepairCorrection (p : GeneratedWalshRepairCorrectionInput) :
    List HermiteFraction × List HermiteFraction :=
  walshRepairCorrectionVectors (generatedWalshRepairBasisBank p.1,p.2)

theorem generatedWalshRepairCorrection_bounded :
    ∃ C m : ℕ,
      let budget (p : GeneratedWalshRepairCorrectionInput) :=
        C * (walshRepairRowsScale p.1 + size p.2 + 1) ^ m
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (generatedWalshRepairCorrection p)) :=
  generatedWalshRepairWith_bounded walshRepairCorrectionVectors walshRepairCorrectionVectors_poly

private theorem hermiteScaledCorrection_spec {s : ℕ} (z : HermiteFraction)
    (a : List HermiteFraction) (v : Fin s → ℚ) (hz : hermiteFractionValid z)
    (ha : ∀ q ∈ a, hermiteFractionValid q) (hval : a.map hermiteFractionValue = List.ofFn v) :
    let b := polyPush hermiteFractionMul (z,a)
    (∀ q ∈ a, hermiteFractionValid q) ∧ (∀ q ∈ b, hermiteFractionValid q) ∧
      (a.map hermiteFractionValue,b.map hermiteFractionValue) =
        (List.ofFn v,List.ofFn (fun i => hermiteFractionValue z * v i)) := by
  intro b
  have hb (q : HermiteFraction) (hq : q ∈ b) : hermiteFractionValid q := by
    change q ∈ a.map (fun v => hermiteFractionMul (z,v)) at hq
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hq
    exact hermiteFractionMul_valid z v hz (ha v hv)
  have hscaled : b.map hermiteFractionValue = List.ofFn (fun i => hermiteFractionValue z * v i) := by
    have mapMul : b.map hermiteFractionValue =
        (a.map hermiteFractionValue).map (hermiteFractionValue z * ·) := by
      simp only [b, polyPush, List.map_map, Function.comp_def, hermiteFractionMul_value]
    rw [mapMul, hval, List.map_ofFn]
    rfl
  exact ⟨ha,hb,congrArg₂ Prod.mk hval hscaled⟩

#print axioms hermiteTapeBasisBank_poly
#print axioms hermiteTapeBasisBank_eq
#print axioms generatedWalshRepairBasisBank_bounded
#print axioms generatedWalshRepairSolve_bounded
#print axioms generatedWalshRepairSolve_correct
#print axioms generatedWalshRepairTranspose_bounded
#print axioms generatedWalshRepairTranspose_correct
#print axioms generatedWalshRepairPasses_bounded
#print axioms generatedWalshRepairPasses_correct
#print axioms generatedWalshRepairPasses_correction
#print axioms generatedWalshRepairCorrection_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
