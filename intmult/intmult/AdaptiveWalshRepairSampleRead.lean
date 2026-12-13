/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeRepairSolve

/-!
# Reading the live sample fractions of the exceptional rows

`generatedWalshCorrectionFromChecks` consumes the packed check bank
`tally (walshRepairChecks k)` together with two lists of exactly
`walshRepairChecks k` sample fractions.  This file supplies the read that
produces those fractions out of a live sample bank.

The scan walks the packed shift bank against the live sample bank, keeps the
live fraction of every exceptional row in the row order of `walshExceptionalRows`
(equivalently, of `walshTapeRepairPositions`), and pads the selection with the
neutral fraction `walshRepairPadSample` up to the check count.  The live sample
bank is handed back unchanged next to the selection, so that the same bank can
feed the neighbouring check reads.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

open private repairDegree_pos repairQuery_count repairShift_count from AdaptiveWalshTapeRepairSolve
open private repairScanPayload walshRepairBankHeader_dom from AdaptiveWalshTapeRepairRows
open private taskOutputDom from AdaptiveWalshTapeGeneratedRow

/-- A live bank of sample fractions, one entry per packed Walsh row. -/
abbrev WalshSampleBank := List HermiteFraction

/-- The current spectral sign word, in the encoding used by the repair scan. -/
def walshSignWord {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) : Word :=
  List.ofFn (fun t => sign t == 1)

/-- The neutral live sample used to fill check rows without an exceptional row. -/
def walshRepairPadSample : HermiteFraction := hermiteFractionZero

/-- Read the live sample stored at one packed row word. -/
def walshRowSample (p : Word × WalshSampleBank) : HermiteFraction :=
  Iter.pick walshRepairPadSample (p.2,tally (value p.1))

/-- The live samples of the exceptional rows, in scan order. -/
def walshRepairSamples {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) : List HermiteFraction :=
  (generatedWalshRepairTags (k,walshSignWord sign)).map fun t => walshRowSample (t,bank)

/-- The check read: the exceptional live samples, padded with the neutral sample
up to the check count. -/
def walshRepairSampleRead {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) : List HermiteFraction :=
  let sel := walshRepairSamples sign bank
  sel ++ List.replicate (walshRepairChecks k - sel.length) walshRepairPadSample

/-! ### The live bank in positional form

The scan walks the packed shift bank against the live bank positionally, so the
bank has to be recovered from the row enumeration. -/

private theorem bank_eq_map_pick (bank : WalshSampleBank) (n : ℕ) (h : bank.length = n) :
    bank = (List.finRange n).map fun r : Fin n => Iter.pick walshRepairPadSample (bank,tally r.val) := by
  apply List.ext_getElem
  · simp [h]
  · intro i hi₁ hi₂
    rw [List.getElem_map,List.getElem_finRange]
    exact (Iter.search bank walshRepairPadSample i (by simpa [h] using hi₁)).symm

private theorem zip_taggedShiftBank (k : ℕ) (bank : WalshSampleBank)
    (h : bank.length = walshShiftCount k) :
    (taggedGeneratedShiftBank k).zip bank = (List.finRange (walshShiftCount k)).map
      fun r => ((walshPackedRowTag k r,generatedWalshShiftRow ⟨k,r⟩),
        Iter.pick walshRepairPadSample (bank,tally r.val)) := by
  conv_lhs => rw [bank_eq_map_pick bank (walshShiftCount k) h]
  rw [taggedGeneratedShiftBank,List.zip_map']

/-! ### The exceptional test of one row -/

private def walshRowTest (k : ℕ) (word : Word) (r : Fin (walshShiftCount k)) : Bool :=
  walshTapeExceptional (tally (4 * walshWindowRadius k),(word,generatedWalshShiftRow ⟨k,r⟩))

private theorem filter_congr_list {α : Type*} (l : List α) (p q : α → Bool)
    (h : ∀ x, p x = q x) : l.filter p = l.filter q := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.filter_cons,h a,ih]

private theorem walshRowTest_filter (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    (List.finRange (walshShiftCount k)).filter (walshRowTest k (walshSignWord sign)) =
      walshTapeRepairPositions k sign := by
  let g := walshShiftModulus k
  let hg : g.Monic := (walshShiftModulus_spec k).1
  let _ : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  let _ := shiftFieldFintype hg
  apply filter_congr_list
  intro r
  have test := generatedWalshExceptional_correct (⟨k,r⟩ : PackedWalshShiftIndex) sign
    (repairDegree_pos k) (repairQuery_count k) (repairShift_count k)
  simp only [walshRowTest,walshSignWord]
  simpa [generatedWalshExceptional,repairScanPayload,walshTapeRepairPositions,walshExceptionalRows]
    using test

/-! ### The scan step -/

private abbrev ShiftScan := Tally × Word

private abbrev SamplePair := (Word × Word) × HermiteFraction

/-- Emit the live sample of one scanned row, together with the copy of that
sample that the command hands back as the live bank. -/
private def emitRowSample (p : ShiftScan × SamplePair) :
    List HermiteFraction × HermiteFraction :=
  (bif walshTapeExceptional (p.1.1,(p.1.2,p.2.1.2)) then [p.2.2] else [],p.2.2)

private theorem emitRowSample_poly : Poly emitRowSample := by
  have key : Poly (fun p : ShiftScan × SamplePair => (p.1.1,(p.1.2,p.2.1.2))) := by fun_prop
  have yes : Poly (fun p : ShiftScan × SamplePair => ([p.2.2] : List HermiteFraction)) := by fun_prop
  have no : Poly (fun _ : ShiftScan × SamplePair => ([] : List HermiteFraction)) := by fun_prop
  have pickYes : Poly (fun p : ShiftScan × SamplePair =>
      bif walshTapeExceptional (p.1.1,(p.1.2,p.2.1.2)) then [p.2.2] else []) :=
    Poly.choose (key.compose walshTapeExceptional_poly) yes no
  exact pickYes.pair (by fun_prop : Poly (fun p : ShiftScan × SamplePair => p.2.2))

/-- Walk the packed shift bank against the live sample bank, pairing every row
with its live sample and tagging it by whether the row is exceptional. -/
def scanWalshRowSamples (p : ShiftScan × List SamplePair) :
    List (List HermiteFraction × HermiteFraction) :=
  polyPush emitRowSample p

theorem scanWalshRowSamples_poly : Poly scanWalshRowSamples :=
  Poly.push (([],[]) : ShiftScan) (((([],[]) : Word × Word),walshRepairPadSample)) emitRowSample_poly

private theorem scanWalshRowSamples_map {I : Type*} (idx : List I) (header : ShiftScan)
    (tag shift : I → Word) (sample : I → HermiteFraction) (test : I → Bool)
    (h : ∀ i, walshTapeExceptional (header.1,(header.2,shift i)) = test i) :
    scanWalshRowSamples (header,idx.map (fun i => ((tag i,shift i),sample i))) =
      idx.map (fun i => (bif test i then [sample i] else [],sample i)) := by
  induction idx with
  | nil => rfl
  | cons i idx ih =>
    have step : scanWalshRowSamples (header,((tag i,shift i),sample i) ::
        idx.map (fun i => ((tag i,shift i),sample i))) =
        emitRowSample (header,((tag i,shift i),sample i)) ::
          scanWalshRowSamples (header,idx.map (fun i => ((tag i,shift i),sample i))) := rfl
    rw [List.map_cons,step,List.map_cons,ih]
    simp only [emitRowSample,h]

/-- The emitted pairs, one per packed row: the live sample of the row when it is
exceptional, and always the copy of the live bank entry. -/
private theorem scanWalshRowSamples_pairs (k : ℕ) (word : Word) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) :
    scanWalshRowSamples ((tally (4 * walshWindowRadius k),word),
        (taggedGeneratedShiftBank k).zip bank) =
      (List.finRange (walshShiftCount k)).map (fun r =>
        (bif walshRowTest k word r then
          [Iter.pick walshRepairPadSample (bank,tally r.val)] else [],
          Iter.pick walshRepairPadSample (bank,tally r.val))) := by
  rw [zip_taggedShiftBank k bank hb,scanWalshRowSamples_map (idx := List.finRange (walshShiftCount k))
    (header := (tally (4 * walshWindowRadius k),word)) (tag := walshPackedRowTag k)
    (shift := fun r => generatedWalshShiftRow ⟨k,r⟩)
    (sample := fun r => Iter.pick walshRepairPadSample (bank,tally r.val))
    (test := walshRowTest k word) (fun r => rfl)]

/-! ### The selected samples -/

private theorem flatten_select {α β : Type*} (l : List α) (p : α → Bool) (f : α → β) :
    ((l.map (fun a => (bif p a then [f a] else [],f a))).map Prod.fst).flatten =
      (l.filter p).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.filter_cons]
    cases hp : p a <;> simp_all

private theorem scanWalshRowSamples_select {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    ((scanWalshRowSamples ((tally (4 * walshWindowRadius k),walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank)).map Prod.fst).flatten =
      walshRepairSamples sign bank := by
  rw [scanWalshRowSamples_pairs k (walshSignWord sign) bank hb,flatten_select,
    walshRowTest_filter k sign]
  simp only [walshRepairSamples,walshSignWord,List.map_map,Function.comp_def,walshRowSample,
    generatedWalshRepairTags_eq_positions,walshPackedRowTag_value]

private theorem scanWalshRowSamples_bank (k : ℕ) (word : Word) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) :
    (scanWalshRowSamples ((tally (4 * walshWindowRadius k),word),
        (taggedGeneratedShiftBank k).zip bank)).map Prod.snd = bank := by
  rw [scanWalshRowSamples_pairs k word bank hb]
  simpa only [List.map_map,Function.comp_def] using
    (bank_eq_map_pick bank (walshShiftCount k) hb).symm

/-! ### The finishing read -/

/-- Split the emitted pairs into the selected samples and the live bank copy,
then pad the selection out to the check count. -/
private def walshSampleSelect (p : List (List HermiteFraction × HermiteFraction) × Tally) :
    List HermiteFraction :=
  (cutLists (p.2,(p.1.map Prod.fst).flatten ++ fill walshRepairPadSample p.2)).1

private theorem walshSampleSelect_easy : Easy walshSampleSelect := by
  apply Easy.fstCompose
  apply easy_cut
  fun_prop

private def walshSampleFinish (p : List (List HermiteFraction × HermiteFraction) × Tally) :
    List HermiteFraction × (Tally × WalshSampleBank) :=
  (walshSampleSelect p,(p.2,p.1.map Prod.snd))

private theorem walshSampleFinish_easy : Easy walshSampleFinish := by
  have hb : Easy (fun p : List (List HermiteFraction × HermiteFraction) × Tally =>
      (p.2,p.1.map Prod.snd)) := by fun_prop
  exact walshSampleSelect_easy.pair hb

private theorem take_replicate {α : Type*} (a : α) :
    ∀ (n m : ℕ), m ≤ n → (List.replicate n a).take m = List.replicate m a
  | 0,0,_ => rfl
  | 0,_+1,h => by simp at h
  | _+1,0,_ => rfl
  | n+1,m+1,h => by
    rw [List.replicate_succ,List.take_succ_cons,List.replicate_succ,
      take_replicate a n m (by omega)]

private theorem take_append_eq {α : Type*} :
    ∀ (l₁ l₂ : List α) (n : ℕ), l₁.length ≤ n →
      (l₁ ++ l₂).take n = l₁ ++ l₂.take (n - l₁.length)
  | [],_,n,_ => by simp
  | _::_,_,0,h => by simp at h
  | a::l,l₂,n+1,h => by
    rw [List.cons_append,List.take_succ_cons,List.length_cons,Nat.succ_sub_succ_eq_sub,
      take_append_eq l l₂ n (by simpa using h),List.cons_append]

private theorem walshSampleFinish_eq {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    walshSampleFinish (scanWalshRowSamples ((tally (4 * walshWindowRadius k),walshSignWord sign),
        (taggedGeneratedShiftBank k).zip bank),tally (walshRepairChecks k)) =
      (walshRepairSampleRead sign bank,(tally (walshRepairChecks k),bank)) := by
  have sel := scanWalshRowSamples_select sign bank hb
  have snd := scanWalshRowSamples_bank k (walshSignWord sign) bank hb
  have hlen : (walshRepairSamples sign bank).length ≤ walshRepairChecks k := by
    simpa only [walshRepairSamples,walshSignWord,List.length_map] using
      generatedWalshRepairTags_length k sign
  simp only [walshSampleFinish,walshSampleSelect,sel,snd,walshRepairSampleRead,fill_eq,
    tally_length,cutLists,take_append_eq _ _ _ hlen,
    take_replicate walshRepairPadSample _ _ (Nat.sub_le _ _)]


/-! ### The semantics of the read

The selection is exactly the live bank entries of the exceptional rows, taken in
the row order of `walshExceptionalRows`, followed by neutral padding. -/

theorem walshRepairSamples_eq_positions {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) :
    walshRepairSamples sign bank =
      (walshTapeRepairPositions k sign).map (fun r =>
        Iter.pick walshRepairPadSample (bank,tally r.val)) := by
  simp only [walshRepairSamples,walshSignWord,generatedWalshRepairTags_eq_positions,List.map_map,
    Function.comp_def,walshRowSample,walshPackedRowTag_value]

theorem walshRepairSamples_eq_exceptionalRows {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) :
    walshRepairSamples sign bank =
      (walshExceptionalRows k (shiftFieldProject (walshShiftModulus_spec k).1
          ⟨0,repairDegree_pos k⟩)
        (shiftFieldNodes (walshShiftModulus_spec k).1 (repairQuery_count k))
        ((finCongr (repairShift_count k)).trans
          (shiftFieldRowOrder (walshShiftModulus_spec k).1 (walshShiftMoment k))) sign).map
        (fun r => Iter.pick walshRepairPadSample (bank,tally r.val)) := by
  rw [walshRepairSamples_eq_positions]
  simp only [walshTapeRepairPositions]

theorem walshRepairSamples_length {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) :
    (walshRepairSamples sign bank).length ≤ walshRepairChecks k := by
  simpa only [walshRepairSamples,walshSignWord,List.length_map] using
    generatedWalshRepairTags_length k sign

/-- The check read has exactly the width consumed by
`generatedWalshCorrectionFromChecks`. -/
theorem walshRepairSampleRead_length {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) :
    (walshRepairSampleRead sign bank).length = walshRepairChecks k := by
  have h := walshRepairSamples_length sign bank
  unfold walshRepairSampleRead
  rw [List.length_append,List.length_replicate]
  omega

/-- On a full row bank, the exceptional prefix reads the actual indexed fractions,
not the fallback used by the total tape operation. -/
theorem walshRepairSamples_eq_rowValues {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    walshRepairSamples sign bank =
      (walshTapeRepairPositions k sign).map (fun r => bank[r.val]'(by rw [hb]; exact r.isLt)) := by
  rw [walshRepairSamples_eq_positions]
  apply List.map_congr_left
  intro r _
  exact Iter.search bank walshRepairPadSample r.val (by rw [hb]; exact r.isLt)

/-- Valid live fractions, together with the valid neutral padding, give a valid
check vector for the repair solver. -/
theorem walshRepairSampleRead_valid {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k)
    (hvalid : ∀ q ∈ bank, hermiteFractionValid q) :
    ∀ q ∈ walshRepairSampleRead sign bank, hermiteFractionValid q := by
  intro q hq
  simp only [walshRepairSampleRead, List.mem_append] at hq
  rcases hq with hq | hq
  · rw [walshRepairSamples_eq_rowValues sign bank hb] at hq
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp hq
    exact hvalid _ (List.getElem_mem (by rw [hb]; exact r.isLt))
  · obtain rfl := (List.mem_replicate.mp hq).2
    change 0 < (1 : ℕ)
    decide

/-! ### The assembled live selector -/

/-- Input of the live selector: the packed counters with the current spectral
sign word, the requested check count, and the live sample bank. -/
abbrev WalshSampleReadInput := (ℕ × Word) × (Tally × WalshSampleBank)

/-- The payload handed from the packed bank to the scan: the packed row words
with the live bank attached, the scan header, and the requested check count. -/
private abbrev WalshSampleReadPair :=
  (List (Word × Word) × ShiftScan) × (Tally × WalshSampleBank)

private theorem trimZip_eq_zip {X Y : Type*} (xs : List X) (ys : List Y) (c : X) (d : Y)
    (h : xs.length = ys.length) :
    (cutLists (ruler xs,zipSafe c d (xs,ys))).1 = xs.zip ys := by
  have hzip : (xs ++ List.replicate ys.length c).zip
      (ys ++ List.replicate xs.length d) =
      xs.zip ys ++ (List.replicate ys.length c).zip
        (List.replicate xs.length d) :=
    List.zip_append h
  rw [cutLists,ruler_length,zipSafe,hzip]
  change (xs.zip ys ++ (List.replicate ys.length c).zip
    (List.replicate xs.length d)).take xs.length = xs.zip ys
  have hzlen : (xs.zip ys).length = xs.length := by simp [h]
  rw [← hzlen]
  exact List.take_append_length

/-- Attach the live bank to the packed row words, keep the rows the check count
allows, scan them, and finish the read. -/
private def walshSampleReadRun (q : WalshSampleReadPair) :
    List HermiteFraction × (Tally × WalshSampleBank) :=
  walshSampleFinish (scanWalshRowSamples
    (q.1.2,(cutLists (ruler q.1.1,zipSafe (([],[]) : Word × Word) walshRepairPadSample
      (q.1.1,q.2.2))).1),q.2.1)

private theorem walshSampleReadRun_poly : Poly walshSampleReadRun := by
  have pairs : Easy (fun q : WalshSampleReadPair =>
      (cutLists (ruler q.1.1,zipSafe (([],[]) : Word × Word) walshRepairPadSample
        (q.1.1,q.2.2))).1) := by
    apply Easy.fstCompose
    apply easy_cut
    fun_prop
  have header : Easy (fun q : WalshSampleReadPair => q.1.2) := by fun_prop
  have scanned : Poly (fun q : WalshSampleReadPair =>
      scanWalshRowSamples (q.1.2,(cutLists (ruler q.1.1,
        zipSafe (([],[]) : Word × Word) walshRepairPadSample (q.1.1,q.2.2))).1)) :=
    (header.poly.pair pairs.poly).compose scanWalshRowSamples_poly
  have count : Easy (fun q : WalshSampleReadPair => q.2.1) := by fun_prop
  exact (scanned.pair count.poly).compose walshSampleFinish_easy.poly

/-- The executable live selector: enumerate the packed shift bank, attach the
live sample bank, keep the exceptional rows, read their live fractions in row
order, pad the selection to the requested check count, and hand the live bank
back unchanged. -/
def generatedWalshRepairSampleRead (p : WalshSampleReadInput) :
    List HermiteFraction × (Tally × WalshSampleBank) :=
  walshSampleReadRun ((taggedGeneratedShiftBank p.1.1,repairScanPayload p.1),p.2)

private theorem walshSampleReadRun_ready (k : ℕ) (word : Word) (count : Tally)
    (bank : WalshSampleBank) (hb : bank.length = walshShiftCount k) :
    walshSampleReadRun ((taggedGeneratedShiftBank k,repairScanPayload (k,word)),
        (count,bank)) =
      walshSampleFinish (scanWalshRowSamples (repairScanPayload (k,word),
        (taggedGeneratedShiftBank k).zip bank),count) := by
  have hlen : (taggedGeneratedShiftBank k).length = bank.length := by
    simp [taggedGeneratedShiftBank,hb]
  unfold walshSampleReadRun
  rw [trimZip_eq_zip (taggedGeneratedShiftBank k) bank (([],[]) : Word × Word)
    walshRepairPadSample hlen]

/-- The live selector emits exactly the padded read of the exceptional rows and
the unchanged live bank. -/
theorem generatedWalshRepairSampleRead_correct {k : ℕ}
    (sign : Fin (walshQueryCount k) → ZMod 2) (bank : WalshSampleBank)
    (hb : bank.length = walshShiftCount k) :
    generatedWalshRepairSampleRead ((k,walshSignWord sign),(tally (walshRepairChecks k),bank)) =
      (walshRepairSampleRead sign bank,(tally (walshRepairChecks k),bank)) := by
  unfold generatedWalshRepairSampleRead
  rw [walshSampleReadRun_ready k (walshSignWord sign) (tally (walshRepairChecks k)) bank hb]
  exact walshSampleFinish_eq sign bank hb

/-- The selector runs on a bounded tape, with the packed shift bank charged as
ordinary work. -/
theorem generatedWalshRepairSampleRead_bounded :
    ∃ C e : ℕ,
      let budget (p : WalshSampleReadInput) :=
        C * (walshRepairBankScale p.1.1 + size (repairScanPayload p.1) + size p.2 + 1) ^ e
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p.1,p.2) + budget p)
        (fun p => send (generatedWalshRepairHeader p.1,p.2))
        (fun p => send (generatedWalshRepairSampleRead p)) := by
  let I := WalshSampleReadInput
  let scale (p : I) := walshRepairBankScale p.1.1 + size (repairScanPayload p.1) + size p.2
  let tagBank (p : I) := (taggedGeneratedShiftBank p.1.1,repairScanPayload p.1)
  let ready (p : I) := (tagBank p,p.2)
  obtain ⟨s, hs, generate⟩ := taggedGeneratedShiftBank_task
  have bankT : Task (s ∘ fun p : I => p.1.1) (fun p => send (generatedWalshRepairHeader p.1))
      (fun p => send (tagBank p)) :=
    ((generate.on (fun p : I => p.1.1)).left (fun p => send (repairScanPayload p.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have setup : Task (s ∘ fun p : I => p.1.1)
      (fun p => send (generatedWalshRepairHeader p.1,p.2)) (fun p => send (ready p)) :=
    (bankT.left (fun p => send p.2)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  obtain ⟨s', hs', run⟩ := walshSampleReadRun_poly
  have bankDom : Dom scale (walshRepairBankScale ∘ fun p : I => p.1.1) :=
    (Dom.base scale).mono (fun p => by simp only [Function.comp_apply,scale]; omega)
  have payloadDom : Dom scale (fun p : I => size (repairScanPayload p.1)) :=
    (Dom.base scale).mono (fun p => by dsimp only [scale]; omega)
  have dataDom : Dom scale (fun p : I => size p.2) :=
    (Dom.base scale).mono (fun p => by dsimp only [scale]; omega)
  have headerDom := (walshRepairBankHeader_dom.map (fun p : I => p.1.1)).sub bankDom
  have headerSize : Dom scale (fun p : I => size (generatedWalshRepairHeader p.1)) := by
    simpa only [generatedWalshRepairHeader,size_prod] using
      (headerDom.add payloadDom).add (Dom.const scale 1)
  have inputDom : Dom scale (fun p : I => size (generatedWalshRepairHeader p.1,p.2)) := by
    simpa only [size_prod] using (headerSize.add dataDom).add (Dom.const scale 1)
  have setupDom := (hs.map (fun p : I => p.1.1)).sub bankDom
  have readySize : Dom scale (fun p : I => size (ready p)) := taskOutputDom setup inputDom setupDom
  have runDom := (hs'.map ready).sub readySize
  obtain ⟨e, C, charge⟩ := setupDom.add runDom
  exact ⟨C, e, BoundedTask.of_time ((setup.compose (run.on ready)).mono charge)⟩

end AdaptiveTape
#print axioms AdaptiveTape.walshRepairSamples_eq_exceptionalRows
#print axioms AdaptiveTape.walshRepairSampleRead_length
#print axioms AdaptiveTape.walshRepairSamples_eq_rowValues
#print axioms AdaptiveTape.walshRepairSampleRead_valid
#print axioms AdaptiveTape.generatedWalshRepairSampleRead_correct
#print axioms AdaptiveTape.generatedWalshRepairSampleRead_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
