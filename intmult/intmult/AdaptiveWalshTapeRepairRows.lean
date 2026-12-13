/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTapeExceptional

/-! Scan the compact shift bank and emit the ordered repair row tags. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

open private ShiftRowBank generatedShiftBank generatedShiftBank_task evaluatePackedShift
  evaluatePackedShift_poly taskOutputDom from AdaptiveWalshTapeGeneratedRow

private abbrev ShiftScanHeader := Tally × Word
private abbrev TaggedShift := Word × Word

private def emitRepairTag (p : ShiftScanHeader × TaggedShift) : List Word :=
  bif walshTapeExceptional (p.1.1,(p.1.2,p.2.2)) then [p.2.1] else []

private theorem emitRepairTag_poly : Poly emitRepairTag := by
  have pick : Easy (fun p : ShiftScanHeader × TaggedShift => (p.1.1,(p.1.2,p.2.2))) := by fun_prop
  have keep : Easy (fun p : ShiftScanHeader × TaggedShift => [p.2.1]) := by fun_prop
  exact Poly.choose (pick.poly.compose walshTapeExceptional_poly) keep.poly (Easy.const []).poly

/-- Classify the tagged shifts at one current spectral sign word, preserving
the order of the accepted tags. -/
def scanWalshRepairTags (p : ShiftScanHeader × List TaggedShift) : List Word :=
  (polyPush emitRepairTag p).flatten

theorem scanWalshRepairTags_poly : Poly scanWalshRepairTags :=
  (Poly.push ([],[]) ([],[]) emitRepairTag_poly).compose Easy.flatten.poly

theorem scanWalshRepairTags_bounded :
    ∃ C e : ℕ,
      let budget (p : ShiftScanHeader × List TaggedShift) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (scanWalshRepairTags p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := scanWalshRepairTags_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

private theorem scanWalshRepairTags_map {I : Type*} (idx : List I) (header : ShiftScanHeader)
    (tag shift : I → Word) (test : I → Bool)
    (h : ∀ i, walshTapeExceptional (header.1,(header.2,shift i)) = test i) :
    scanWalshRepairTags (header,idx.map (fun i => (tag i,shift i))) = (idx.filter test).map tag := by
  induction idx with
  | nil => rfl
  | cons i idx ih =>
    change (emitRepairTag (header,(tag i,shift i))) ++
      scanWalshRepairTags (header,idx.map (fun i => (tag i,shift i))) = (List.filter test (i :: idx)).map tag
    rw [ih]
    simp only [emitRepairTag, h]
    cases ht : test i <;> simp [ht]

def walshPackedRowTag (k : ℕ) (r : Fin (walshShiftCount k)) : Word :=
  phrase (walshShiftDegree k * walshShiftMoment k) r.val

def taggedGeneratedShiftBank (k : ℕ) : List TaggedShift :=
  (List.finRange (walshShiftCount k)).map (fun r => (walshPackedRowTag k r,generatedWalshShiftRow ⟨k,r⟩))

private def walshPackedRowWidth (k : ℕ) : ℕ := walshShiftDegree k * walshShiftMoment k

private theorem walshPackedRowWidth_power (k : ℕ) : 2 ^ walshPackedRowWidth k = walshShiftCount k := by
  rw [walshPackedRowWidth, pow_mul, walshShiftCount]

private def seedPackedShiftIndex (k : ℕ) : PackedWalshShiftIndex :=
  ⟨k,⟨0,by rw [← walshPackedRowWidth_power]; positivity⟩⟩

def walshRepairBankHeader (k : ℕ) :=
  (packedWalshShiftHeader (seedPackedShiftIndex k),tally (walshPackedRowWidth k))

private def evalTaggedShift (p : ShiftRowBank × Word) : TaggedShift :=
  let b := p.1
  (p.2,evaluatePackedShift (b.1,(b.2.1,(b.2.2.1,(b.2.2.2.1,p.2)))))

private theorem evalTaggedShift_poly : Poly evalTaggedShift := by
  have replace : Easy (fun p : ShiftRowBank × Word =>
      (p.1.1,(p.1.2.1,(p.1.2.2.1,(p.1.2.2.2.1,p.2))))) := by fun_prop
  exact Easy.snd.poly.pair (replace.poly.compose evaluatePackedShift_poly)

private theorem packedRowWords_eq (k : ℕ) :
    scalingRunWords (walshPackedRowWidth k) = (List.finRange (walshShiftCount k)).map (walshPackedRowTag k) := by
  apply List.ext_getElem
  · simp [walshPackedRowWidth_power]
  · intro i hi hj
    simp [scalingRunWords, walshPackedRowWidth, walshPackedRowTag]

def walshRepairBankScale (k : ℕ) : ℕ := walshQueryCount k + walshShiftCount k

private theorem walshRepairBankHeader_dom : Dom walshRepairBankScale (fun k => size (walshRepairBankHeader k)) := by
  have queries : Dom walshRepairBankScale walshQueryCount := (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have rows : Dom walshRepairBankScale walshShiftCount := (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  refine (((Dom.const _ 64).mul (queries.pow 2)).add ((Dom.const _ 2).mul rows)).add (Dom.const _ 2) |>.mono ?_
  intro k
  have hhead : size (packedWalshShiftHeader (seedPackedShiftIndex k)) ≤ 64 * walshQueryCount k ^ 2 :=
    (Nat.le_add_right ..).trans (packedWalshShiftScale_le (seedPackedShiftIndex k))
  have hwidth : walshPackedRowWidth k ≤ walshShiftCount k := by
    rw [← walshPackedRowWidth_power]
    exact (Nat.lt_two_pow_self (n := walshPackedRowWidth k)).le
  unfold walshRepairBankHeader
  rw [size_prod, size_tally, tally_length]
  change size (packedWalshShiftHeader (seedPackedShiftIndex k)) + (2 * walshPackedRowWidth k + 1) + 1 ≤
    64 * walshQueryCount k ^ 2 + 2 * walshShiftCount k + 2
  omega

/-- Generate the compact field basis once, enumerate the row indices, and
evaluate each indexed shift. Repeated projected shifts keep distinct tags. -/
theorem taggedGeneratedShiftBank_task :
    Task.BT walshRepairBankScale (fun k => send (walshRepairBankHeader k))
      (fun k => send (taggedGeneratedShiftBank k)) := by
  let seed := seedPackedShiftIndex
  let ticks (k : ℕ) := tally (walshPackedRowWidth k)
  let bank (k : ℕ) := generatedShiftBank (seed k)
  let prep (k : ℕ) := (bank k,ticks k)
  let eval (k : ℕ) := (bank k,scalingRunWords (walshPackedRowWidth k))
  obtain ⟨s, hs, setup⟩ := generatedShiftBank_task
  let price (k : ℕ) := 12 * (walshPackedRowWidth k + 1) * walshShiftCount k
  have first : Task (s ∘ seed) (fun k => send (walshRepairBankHeader k)) (fun k => send (prep k)) :=
    ((setup.on seed).left (fun k => send (ticks k))).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have second : Task (fun k => size (bank k) + price k) (fun k => send (prep k)) (fun k => send (eval k)) := by
    refine ((scalingRunWords_task.on ticks).right (fun k => send (bank k))).conform ?_
      (fun _ => rfl) (fun k => by simp [ticks, eval])
    intro k
    change size (bank k) + (12 * ((ticks k).length + 1) * 2 ^ (ticks k).length) = size (bank k) + price k
    simp only [ticks, price, tally_length, walshPackedRowWidth_power]
  let scale := walshRepairBankScale
  have queries : Dom scale walshQueryCount := (Dom.base scale).mono (fun _ => Nat.le_add_right ..)
  have rows : Dom scale walshShiftCount := (Dom.base scale).mono (fun _ => Nat.le_add_left ..)
  have compact : Dom scale (packedWalshShiftScale ∘ seed) :=
    ((Dom.const scale 64).mul (queries.pow 2)).mono (fun k => packedWalshShiftScale_le (seed k))
  have tags : Dom scale walshPackedRowWidth := rows.mono (fun k => by
    rw [← walshPackedRowWidth_power]
    exact (Nat.lt_two_pow_self (n := walshPackedRowWidth k)).le)
  have firstDom := (hs.map seed).sub compact
  have input := walshRepairBankHeader_dom
  have packed : Dom scale (fun k => size (prep k)) := taskOutputDom first input firstDom
  have bankSize : Dom scale (fun k => size (bank k)) := packed.mono (fun k => by
    change size (bank k) ≤ size (bank k,ticks k)
    simp only [size_prod]
    omega)
  have loopDom : Dom scale price := ((Dom.const scale 12).mul (tags.add (Dom.const scale 1))).mul rows
  have build := first.compose second
  have buildDom := firstDom.add (bankSize.add loopDom)
  have evalSize : Dom scale (fun k => size (eval k)) := taskOutputDom build input buildDom
  obtain ⟨t, ht, run⟩ := Poly.push (default : ShiftRowBank) ([] : Word) evalTaggedShift_poly
  have finishDom := (ht.map eval).sub evalSize
  refine ⟨_, buildDom.add finishDom, build.compose ((run.on eval).conform (fun _ => rfl) (fun _ => rfl) ?_)⟩
  intro k
  apply congrArg send
  unfold polyPush taggedGeneratedShiftBank eval
  rw [packedRowWords_eq, List.map_map]
  rfl

private def repairScanPayload (p : ℕ × Word) : ShiftScanHeader :=
  (tally (4 * walshWindowRadius p.1),p.2)

def generatedWalshRepairHeader (p : ℕ × Word) := (walshRepairBankHeader p.1,repairScanPayload p)

def generatedWalshRepairTags (p : ℕ × Word) : List Word :=
  scanWalshRepairTags (repairScanPayload p,taggedGeneratedShiftBank p.1)

/-- The generator and scan run as one command on the compact counters and
the current spectral sign word. The budget charges the queried shift bank. -/
theorem generatedWalshRepairTags_bounded :
    ∃ C e : ℕ,
      let budget (p : ℕ × Word) := C * (walshRepairBankScale p.1 + size (repairScanPayload p) + 1) ^ e
      BoundedTask budget (fun p => size (generatedWalshRepairHeader p) + budget p)
        (fun p => send (generatedWalshRepairHeader p)) (fun p => send (generatedWalshRepairTags p)) := by
  let tagBank (p : ℕ × Word) := (taggedGeneratedShiftBank p.1,repairScanPayload p)
  let scale (p : ℕ × Word) := walshRepairBankScale p.1 + size (repairScanPayload p)
  obtain ⟨s, hs, generate⟩ := taggedGeneratedShiftBank_task
  have first : Task (s ∘ Prod.fst) (fun p => send (generatedWalshRepairHeader p)) (fun p => send (tagBank p)) :=
    ((generate.on (fun p : ℕ × Word => p.1)).left (fun p => send (repairScanPayload p))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have exchange : Easy (fun p : List TaggedShift × ShiftScanHeader => (p.2,p.1)) := by fun_prop
  obtain ⟨s', hs', scan⟩ := exchange.poly.compose scanWalshRepairTags_poly
  have bankDom : Dom scale (walshRepairBankScale ∘ Prod.fst) := (Dom.base _).mono (fun _ => Nat.le_add_right ..)
  have payloadDom : Dom scale (fun p => size (repairScanPayload p)) := (Dom.base _).mono (fun _ => Nat.le_add_left ..)
  have headerDom := (walshRepairBankHeader_dom.map (fun p : ℕ × Word => p.1)).sub bankDom
  have inputDom : Dom scale (fun p => size (generatedWalshRepairHeader p)) := by
    simpa only [generatedWalshRepairHeader, size_prod] using (headerDom.add payloadDom).add (Dom.const scale 1)
  have firstDom := (hs.map (fun p : ℕ × Word => p.1)).sub bankDom
  have bankSize : Dom scale (fun p => size (tagBank p)) := taskOutputDom first inputDom firstDom
  have scanDom := (hs'.map tagBank).sub bankSize
  obtain ⟨e, C, bound⟩ := firstDom.add scanDom
  exact ⟨C, e, BoundedTask.of_time ((first.compose (scan.on tagBank)).mono bound)⟩

/-- The tape scan emits the exact list of indices consumed by the repair
embedding, encoded in the compact row radix. -/
theorem scanWalshRepairTags_correct (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    let g := walshShiftModulus k
    let hg : g.Monic := (walshShiftModulus_spec k).1
    letI : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
    letI := shiftFieldFintype hg
    ∀ (hp : 0 < g.natDegree) (hm : walshQueryCount k ≤ 2 ^ g.natDegree)
      (hr : walshShiftCount k = (2 ^ g.natDegree) ^ walshShiftMoment k),
      scanWalshRepairTags ((tally (4 * walshWindowRadius k),List.ofFn (fun j => sign j == 1)),
        taggedGeneratedShiftBank k) =
      (walshExceptionalRows k (shiftFieldProject hg ⟨0,hp⟩) (shiftFieldNodes hg hm)
        ((finCongr hr).trans (shiftFieldRowOrder hg (walshShiftMoment k))) sign).map (walshPackedRowTag k) := by
  intro g hg hp hm hr
  let _ : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  let _ := shiftFieldFintype hg
  unfold taggedGeneratedShiftBank walshExceptionalRows
  apply scanWalshRepairTags_map
  intro r
  have h := generatedWalshExceptional_correct (⟨k,r⟩ : PackedWalshShiftIndex) sign hp hm hr
  simpa [generatedWalshExceptional, walshExceptionalRows] using h

/-- The generated repair list fits the number of check rows at every spectral
sign pattern. -/
theorem generatedWalshRepairTags_length (k : ℕ) (sign : Fin (walshQueryCount k) → ZMod 2) :
    (generatedWalshRepairTags (k,List.ofFn (fun j => sign j == 1))).length ≤ walshRepairChecks k := by
  let g := walshShiftModulus k
  let hg : g.Monic := (walshShiftModulus_spec k).1
  let _ : Fact (Irreducible g) := ⟨(walshShiftModulus_spec k).2.1⟩
  let _ := shiftFieldFintype hg
  have hd : g.natDegree = walshShiftDegree k := (walshShiftModulus_spec k).2.2
  have hp : 0 < g.natDegree := by
    rw [hd, walshShiftDegree, walshQueryCount_clog]
    omega
  have hm : walshQueryCount k ≤ 2 ^ g.natDegree := by rw [hd]; exact Nat.le_pow_clog (by decide) _
  have hr : walshShiftCount k = (2 ^ g.natDegree) ^ walshShiftMoment k := by rw [hd, walshShiftCount]
  have hc : Fintype.card (AdjoinRoot g) = 2 ^ walshShiftDegree k := (shiftFieldCard hg).trans (by rw [hd])
  unfold generatedWalshRepairTags repairScanPayload
  rw [scanWalshRepairTags_correct k sign hp hm hr, List.length_map]
  exact walshExceptionalRows_length k hc _ (shiftFieldProject_surjective hg _) _
    (shiftFieldNodes_injective hg hm) _ sign

end AdaptiveTape

#print axioms AdaptiveTape.scanWalshRepairTags_bounded
#print axioms AdaptiveTape.scanWalshRepairTags_correct
#print axioms AdaptiveTape.taggedGeneratedShiftBank_task
#print axioms AdaptiveTape.generatedWalshRepairTags_bounded
#print axioms AdaptiveTape.generatedWalshRepairTags_length
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
