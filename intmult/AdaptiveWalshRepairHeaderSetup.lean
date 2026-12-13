/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshWireAssembly
import AdaptiveWalshEmittedRates

/-! Generate the compact spectral repair geometry from the unary address
width. The spectral sign word remains an input; it is not shape data. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.MultiplierWorkDraft (walshQueryCount_le_batch walshShiftCount_le_batch)
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open private liveCheckInput from AdaptiveWalshLiveRepairChecks
open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve
open private clog2_realizes sqrt_realizes from AdaptiveWalshEmittedSweep
open private seedPackedShiftIndex walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private packedShiftPayload from AdaptiveWalshTapeGeneratedRow

private abbrev RepairCounters := Tally × Tally × Tally × Tally × Tally × Tally × Tally

private def repairCounters (k : ℕ) : RepairCounters :=
  (tally (walshShiftDegree k), tally (walshShiftDegree k/2), tally (walshQueryCount k),
    tally (walshShiftMoment k), tally (walshPackedRowWidth k), tally (4*walshWindowRadius k),
    tally (walshRepairChecks k))

private def repairRegime : Regime ℕ where
  scale := walshWireScale
  header k := send (tally k)
  gauge := by
    refine ⟨1, 2, fun k => ?_⟩
    change size (tally k) ≤ _
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega

private theorem repairCounters_task : Task.BT walshWireScale (fun k => send (tally k))
    (fun k => send (repairCounters k)) := by
  let r := repairRegime
  have hk : Realizes r id := Regime.self
  have exDom : Dom r.scale walshQueryExponent := (Dom.base r.scale).mono (fun k =>
    ((Nat.lt_two_pow_self (n := walshQueryExponent k)).le.trans (Nat.le_add_left ..)).trans
      ((walshQueryCount_le_batch k).trans (Nat.le_add_right ..)))
  have qDom : Dom r.scale (fun k => 2 ^ walshQueryExponent k) :=
    (Dom.base r.scale).mono (fun k => (Nat.le_add_left .. : _ ≤ walshQueryCount k).trans
      ((walshQueryCount_le_batch k).trans (Nat.le_add_right ..)))
  have hsDom : Dom r.scale walshShiftCount := (Dom.base r.scale).mono (fun k =>
    (walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
  have he : Realizes r walshQueryExponent := by
    have loglog := clog2_realizes (clog2_realizes ((Realizes.fix 2).plus hk))
    exact ((Figure.natural 2).repeated (((Realizes.fix 2).times loglog).dividing (Realizes.fix 5))).pay exDom
  have hq : Realizes r walshQueryCount := (Realizes.fix 1).plus (((Figure.natural 2).repeated he).pay qDom)
  have hd : Realizes r walshShiftDegree := clog2_realizes hq
  have hm : Realizes r walshShiftMoment := (Realizes.fix 6).times hd
  have hw : Realizes r walshPackedRowWidth := hd.times hm
  have hs : Realizes r walshShiftCount := by
    have step : (fun k => 2 ^ walshPackedRowWidth k) = walshShiftCount := by
      funext k
      simp only [walshPackedRowWidth, walshShiftCount, pow_mul]
    rw [← step] at hsDom ⊢
    exact ((Figure.natural 2).repeated hw).pay hsDom
  have radius : Realizes r walshWindowRadius := (sqrt_realizes (hq.times hm)).plus (Realizes.fix 1)
  have checks : Realizes r walshRepairChecks := by
    change Realizes r (fun k => walshShiftCount k / walshQueryCount k ^ 3)
    simp only [pow_succ, pow_zero, one_mul]
    exact hs.dividing ((hq.times hq).times hq)
  exact hd.pair ((hd.dividing (Realizes.fix 2)).pair (hq.pair (hm.pair
    (hw.pair (((Realizes.fix 4).times radius).pair checks)))))

private def repairHeaderAssemble (p : RepairCounters × Word) : PackedRepairHeader × Tally :=
  let z := p.1
  let row := ((z.1,z.2.1), ((z.2.2.1,z.2.2.2.1), z.2.2.2.2.1.map (fun _ => false)))
  (((row,z.2.2.2.2.1), (z.2.2.2.2.2.1,p.2)), z.2.2.2.2.2.2)

theorem generatedWalshRepairHeader_setup :
    ∃ C d : ℕ,
      let B (p : ℕ × Word) := C*(walshWireScale p.1+1)^d + size p.2
      BoundedTask B B (fun p => send (tally p.1,p.2))
        (fun p => send (generatedWalshRepairHeader p, tally (walshRepairChecks p.1))) := by
  let P := ℕ × Word
  let scale (p : P) := walshWireScale p.1
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  have ctr : Dom walshWireScale (fun k => size (repairCounters k)) := repairCounters_task.length data
  obtain ⟨t,ht,setup⟩ := repairCounters_task
  have assemble : Easy repairHeaderAssemble := by unfold repairHeaderAssemble; fun_prop
  let args (k : ℕ) := (repairCounters k, ([] : Word))
  let fixed (k : ℕ) := repairHeaderAssemble (args k)
  have assembleFixed : Easy (fun z : RepairCounters => repairHeaderAssemble (z,[])) :=
    (Easy.identity.pair (Easy.const ([] : Word))).compose assemble
  have assembled := BoundedTask.of_time (assembleFixed.on repairCounters)
  have adj : Easy (fun p : (PackedRepairHeader × Tally) × Word =>
      ((p.1.1.1, (p.1.1.2.1,p.2)), p.1.2)) := by fun_prop
  let stored (p : P) := (fixed p.1,p.2)
  have first := ((BoundedTask.of_time setup).compose assembled).on (Prod.fst : P → ℕ)
  have e (k : ℕ) : fixed k = (generatedWalshRepairHeader (k,[]),tally (walshRepairChecks k)) := by
    have zero (m : ℕ) : (tally m).map (fun _ => false) = phrase m 0 := by
      induction m with
      | zero => rfl
      | succ m ih => simp [tally, List.replicate_succ, phrase, ← ih]
    unfold fixed args repairHeaderAssemble repairCounters generatedWalshRepairHeader
      walshRepairBankHeader packedWalshShiftHeader packedShiftPayload
    dsimp only
    rw [zero]
    rfl
  have final := (first.left (fun p : P => send p.2)).compose (BoundedTask.of_time (adj.on stored))
  have fixSize : Dom walshWireScale (fun k => size (fixed k)) :=
    (assembleFixed.poly.length.map repairCounters).sub ctr
  let F (k : ℕ) := t k + 2*size (tally k) + 2*size (repairCounters k) + 2*size (fixed k) + 2
  have fDom : Dom walshWireScale F :=
    ((((ht.add ((Dom.const _ 2).mul data)).add ((Dom.const _ 2).mul ctr)).add
      ((Dom.const _ 2).mul fixSize)).add (Dom.const _ 2))
  obtain ⟨d,C,cap⟩ := fDom
  refine ⟨2*C,d,(final.bound 2 2 ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  · intro p
    have h : F p.1 ≤ C*(walshWireScale p.1+1)^d := cap _
    change t p.1 + size (repairCounters p.1) + (size (fixed p.1) + size p.2 + 1) + 1 ≤ _
    unfold F at h
    rw [Nat.mul_assoc]; omega
  · intro p
    have h : F p.1 ≤ C*(walshWireScale p.1+1)^d := cap _
    change max (max (size (tally p.1)+t p.1) (size (repairCounters p.1)+size (repairCounters p.1)) + size p.2)
      ((size (fixed p.1) + size p.2 + 1) + (size (fixed p.1) + size p.2 + 1)) + 1 ≤ _
    unfold F at h
    rw [Nat.mul_assoc]; omega
  · intro p
    change send (((fixed p.1).1.1, ((fixed p.1).1.2.1,p.2)), (fixed p.1).2) = _
    rw [e]
    rfl

/-- Wire assembly now only requires compact raw inputs: no repair geometry,
check count, descriptors, coefficient table, or padding fraction is supplied.
The spectral sign and the two unfiltered banks are still live inputs. -/
theorem walshWireAssembly_fromWidth {I : Type} (k n : I → ℕ)
    (e : ∀ i, WalshPieceEndpoints (k i)) (sign : ∀ i, Fin (walshQueryCount (k i)) → ZMod 2)
    (a b : I → WalshSampleBank) (wire : I → Header.Wire) (records : I → Tree)
    (ha : ∀ i, (a i).length = walshShiftCount (k i))
    (hb : ∀ i, (b i).length = walshShiftCount (k i)) :
    ∃ time space : I → ℕ, BoundedTask time space
      (fun i => .fork (send (wire i, tally (k i), walshSignWord (sign i),
        (a i,b i), walshPieceEndpointWords (k i) (e i), tally (n i))) (records i))
      (fun i => .fork (send (walshPieceSeedOut (wire i) (k i) (walshSignWord (sign i))
        (walshLiveRepairChecks (sign i) (a i) (b i)) (List.ofFn (walshPieceRecordCoeff (k i) (e i) (n i)))))
        (records i)) := by
  let X := Header.Wire × Tally × Word × (WalshSampleBank × WalshSampleBank) × (Word × Word) × Tally
  let input (i : I) : X := (wire i, tally (k i), walshSignWord (sign i),
    (a i,b i), walshPieceEndpointWords (k i) (e i), tally (n i))
  let layout (p : X) := ((p.2.1,p.2.2.1),(p.1,p.2.2.2.1,((p.2.1,p.2.2.2.2.1),p.2.2.2.2.2)))
  have split : Easy layout := by unfold layout; fun_prop
  let park (i : I) := (layout (input i)).2
  obtain ⟨_,_,setup⟩ := generatedWalshRepairHeader_setup
  have geom := (setup.on (fun i => (k i,walshSignWord (sign i)))).left (fun i => send (park i))
  let mid (i : I) := ((generatedWalshRepairHeader (k i,walshSignWord (sign i)),
    tally (walshRepairChecks (k i))),park i)
  let Y := (PackedRepairHeader × Tally) × (Header.Wire × (WalshSampleBank × WalshSampleBank) ×
    ((Tally × (Word × Word)) × Tally))
  let assemble (p : Y) := ((p.2.1,(p.1.1,(p.1.2,p.2.2.1))),p.2.2.2)
  have join : Easy assemble := by unfold assemble; fun_prop
  have start := (((BoundedTask.of_time (split.on input)).compose geom).compose
    (BoundedTask.of_time (join.on mid))).left records
  obtain ⟨_,_,finish⟩ := walshWireAssembly_bounded k n e sign a b wire records ha hb
  exact ⟨_,_,start.compose finish⟩

end AdaptiveTape

#print axioms AdaptiveTape.generatedWalshRepairHeader_setup
#print axioms AdaptiveTape.walshWireAssembly_fromWidth
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
