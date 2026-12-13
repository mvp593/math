/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRepairHeaderSetup
import AdaptiveWalshMomentConversion
import AdaptiveHermiteTapeTranspose

/-! Generate the integer Vandermonde weights on tape from the shift and check
counters. The generation does not inspect or copy the live record bank. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Staff OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Carry
open private tallyRange tallyRange_poly from AdaptiveWalshWireProducersCoeffs
open private walshPackedRowWidth from AdaptiveWalshTapeRepairRows
open private repairRegime repairCounters repairCounters_task from AdaptiveWalshRepairHeaderSetup
open private clog2_realizes from AdaptiveWalshEmittedSweep
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

private def momentPowerWord (p : List Word × Word) : Word :=
  p.1.foldl (fun a x => Carry.times0 (a,x)) p.2

private theorem momentPowerWord_length (xs : List Word) (a : Word) :
    (momentPowerWord (xs,a)).length ≤ a.length + size xs := by
  induction xs generalizing a with
  | nil => simp [momentPowerWord]
  | cons x xs ih =>
    change (momentPowerWord (xs, Carry.times0 (a,x))).length ≤ _
    have h := ih (Carry.times0 (a,x))
    rw [Carry.tm_length] at h
    rw [size_cons, size_word]
    omega

private theorem momentPowerWord_poly : Poly momentPowerWord := by
  apply Poly.fold_left Carry.polyTime 2 1
  intro p xs hp
  obtain ⟨tail, ht⟩ := hp
  have hl := size_append_right xs tail
  rw [ht] at hl
  have h := momentPowerWord_length xs p.2
  change size (momentPowerWord (xs,p.2)) ≤ 2 * (size p + 1)^1
  rw [size_word, size_prod, size_word p.2, pow_one]
  omega

private theorem momentPowerWord_value (n : ℕ) (x a : Word) :
    value (momentPowerWord (List.replicate n x,a)) = value a * value x ^ n := by
  induction n generalizing a with
  | zero => simp [momentPowerWord]
  | succ n ih =>
    change value (momentPowerWord (List.replicate n x,Carry.times0 (a,x))) = _
    rw [ih, Carry.tm_value, pow_succ']
    exact Nat.mul_assoc _ _ _

/-- A positive-denominator packed encoding of `node ^ exponent`. -/
def walshMomentWeight (p : Tally × Word) : HermiteFraction :=
  ((false,momentPowerWord (fill p.2 p.1,[true])),[true])

theorem walshMomentWeight_poly : Poly walshMomentWeight := by
  have repeatWord : Poly (fun p : Word × Tally => fill p.1 p.2) :=
    Poly.push [] () (Easy.fst (X := Word) (Y := Unit)).poly
  have prep := (Easy.exchange.poly.compose repeatWord).pair (Easy.const ([true] : Word)).poly
  have pack : Easy (fun w : Word => ((false,w),[true])) := by fun_prop
  exact (prep.compose momentPowerWord_poly).compose pack.poly

theorem walshMomentWeight_spec (t : Tally) (x : Word) :
    hermiteFractionValid (walshMomentWeight (t,x)) ∧
    hermiteFractionValue (walshMomentWeight (t,x)) = (value x : ℚ)^t.length := by
  constructor
  · change 0 < value [true]
    decide
  · simp [walshMomentWeight, hermiteFractionValue, Grid.whole, Grid.tag, fill_eq, momentPowerWord_value]

/-- The row bank is exponent-major. Each row visits the natural shift tags in
the same order as the physical shift clock. -/
def walshMomentWeights (p : Tally × List Word) : List (List HermiteFraction) :=
  (tallyRange p.1).map (fun t => p.2.map (fun w => walshMomentWeight (t,w)))

theorem walshMomentWeights_poly : Poly walshMomentWeights := by
  have row : Poly (fun p : List Word × Tally => p.1.map (fun w => walshMomentWeight (p.2,w))) :=
    Easy.exchange.poly.compose (Poly.push [] [] walshMomentWeight_poly)
  exact (Easy.snd.poly.pair (Easy.fst.poly.compose tallyRange_poly)).compose (Poly.push [] [] row)

/-- The counters alone suffice: the shift-clock words and exponent counters
are both generated in order. -/
def walshGeneratedMomentWeights (k : ℕ) : List (List HermiteFraction) :=
  walshMomentWeights (tally (walshRepairChecks k), scalingRunWords (walshPackedRowWidth k))

private theorem momentClock_size (k : ℕ) :
    2 ^ walshPackedRowWidth k = walshShiftCount k := by
  simp only [walshPackedRowWidth, walshShiftCount, pow_mul]

theorem walshGeneratedMomentWeights_eq (k : ℕ) :
    walshGeneratedMomentWeights k = List.ofFn (fun i : Fin (walshRepairChecks k) =>
      List.ofFn (fun j : Fin (walshShiftCount k) => walshMomentWeight (tally i.val,walshPackedRowTag k j))) := by
  simp only [walshGeneratedMomentWeights, walshMomentWeights, tallyRange_eq, tally_length,
    scalingRunWords, momentClock_size, List.map_map, Function.comp_def]
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    apply List.ext_getElem
    · simp
    · intro j hj₁ hj₂
      simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
      rfl

theorem walshGeneratedMomentWeights_value (k : ℕ) :
    (walshGeneratedMomentWeights k).map (List.map hermiteFractionValue) =
      List.ofFn (fun i : Fin (walshRepairChecks k) =>
        List.ofFn (fun j : Fin (walshShiftCount k) => repairCheck (fun j : Fin (walshShiftCount k) => (j.val : ℚ)) (walshRepairChecks k) i j)) := by
  rw [walshGeneratedMomentWeights_eq, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply, List.map_ofFn]
  congr 1
  funext j
  simp only [Function.comp_apply]
  rw [(walshMomentWeight_spec _ _).2, walshPackedRowTag_value, tally_length]
  rfl

/-- Generate the entire compact coefficient matrix from the unary address
width. This polynomial setup runs before the live-record scans. -/
theorem walshGeneratedMomentWeights_task :
    Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (walshGeneratedMomentWeights k)) := by
  let ctr (k : ℕ) := (tally (walshPackedRowWidth k),tally (walshRepairChecks k))
  let tags (k : ℕ) := scalingRunWords (walshPackedRowWidth k)
  let coded (k : ℕ) := (tally (walshRepairChecks k),tags k)
  have select : Easy (fun p : Tally × Tally × Tally × Tally × Tally × Tally × Tally =>
      (p.2.2.2.2.1,p.2.2.2.2.2.2)) := by fun_prop
  have counts : Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (ctr k)) := by
    obtain ⟨T,ht,run⟩ := repairCounters_task
    have data : Dom walshWireScale (fun k => size (tally k)) := by
      refine ⟨1,2,fun k => ?_⟩
      simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
    have sz := repairCounters_task.length data
    exact ⟨_,ht.add sz,run.compose (select.on repairCounters)⟩
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  have sz := counts.length data
  have enumBound : Dom walshWireScale (fun k => 12 * (walshPackedRowWidth k + 1) * walshShiftCount k) := by
    have w : Dom walshWireScale (fun k => walshPackedRowWidth k + 1) := by
      apply sz.mono
      intro k
      change _ ≤ size (ctr k)
      simp only [ctr,size_prod,size_tally,tally_length]; omega
    have r : Dom walshWireScale walshShiftCount := (Dom.base _).mono (fun k =>
      (MultiplierWorkDraft.walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
    exact ((Dom.const _ 12).mul w).mul r
  have enumerate : Task (fun k => 12 * (walshPackedRowWidth k + 1) * walshShiftCount k)
      (fun k => send (ctr k)) (fun k => send (tags k,(ctr k).2)) :=
    ((scalingRunWords_task.on (fun k : ℕ => (ctr k).1)).left (fun k => send (ctr k).2)).conform
      (fun k => by simp only [ctr,tally_length,momentClock_size]) (fun _ => rfl)
      (fun k => by simp only [ctr,tally_length,tags]; rfl)
  obtain ⟨C,hc,prepare⟩ := counts
  have ep : Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (tags k,(ctr k).2)) :=
    ⟨_,hc.add enumBound,prepare.compose enumerate⟩
  have emittedSize := ep.length data
  have swap : Easy (Prod.swap : List Word × Tally → Tally × List Word) := Easy.exchange
  obtain ⟨t,ht,emit⟩ := ep
  have arranged : Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (coded k)) :=
    ⟨_,ht.add emittedSize,emit.compose (swap.on (fun k => (tags k,(ctr k).2)))⟩
  have arrangedSize := arranged.length data
  obtain ⟨u,hu,run⟩ := arranged
  obtain ⟨v,hv,matrix⟩ := walshMomentWeights_poly
  exact ⟨_,hu.add ((hv.map coded).sub arrangedSize),run.compose (matrix.on coded)⟩

/-- Coefficient generation is local to the header. The actual record tree is
parked unchanged, with its size charged only to space. -/
theorem walshGeneratedMomentWeights_bounded {I : Type} (k : I → ℕ) (records : I → Tree) :
    ∃ C d : ℕ,
      let budget (i : I) := C * (walshWireScale (k i) + 1)^d
      BoundedTask budget (fun i => budget i + (records i).count)
        (fun i => .fork (send (tally (k i))) (records i))
        (fun i => .fork (send (walshGeneratedMomentWeights (k i))) (records i)) := by
  obtain ⟨T,hT,run⟩ := walshGeneratedMomentWeights_task
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  obtain ⟨d,C,cap⟩ := data.add hT
  have base := (BoundedTask.of_time (run.on k)).left records
  refine ⟨C,d,base.mono ?_ ?_⟩
  · intro i
    have h := cap (k i)
    change size (tally (k i)) + T (k i) ≤ _ at h
    omega
  · intro i
    exact Nat.add_le_add_right (cap (k i)) _

/-- A uniform short-operand width bound for every cell of the generated
matrix. The bound is independent of the physical record width. -/
theorem walshGeneratedMomentWeights_cellWidth :
    ∃ C d : ℕ, ∀ k row, row ∈ walshGeneratedMomentWeights k → ∀ q, q ∈ row →
      q.1.2.length + q.2.length + 1 ≤ C * (walshWireScale k + 1)^d := by
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  obtain ⟨d,C,h⟩ := walshGeneratedMomentWeights_task.length data
  refine ⟨C,d,fun k row hr q hq => ?_⟩
  have bound {X : Type} [Codec X] (xs : List X) (x : X) (hx : x ∈ xs) : size x ≤ size xs := by
    induction xs with
    | nil => simp at hx
    | cons y ys ih =>
      rw [size_cons]
      rcases List.mem_cons.mp hx with rfl | ht
      · omega
      · have := ih ht; omega
  have w : q.1.2.length + q.2.length + 1 ≤ size q := by
    rw [hermiteFraction_size]; omega
  exact w.trans ((bound row q hq).trans ((bound _ row hr).trans (h k)))

/-- The lift matrix is a transpose of the compact coefficient bank, not a
transpose of the full bank of physical records. -/
def walshGeneratedLiftWeights (k : ℕ) : List (List HermiteFraction) :=
  hermiteTranspose (tally (walshShiftCount k),walshGeneratedMomentWeights k)

theorem walshGeneratedLiftWeights_eq (k : ℕ) :
    walshGeneratedLiftWeights k = List.ofFn (fun j : Fin (walshShiftCount k) =>
      List.ofFn (fun i : Fin (walshRepairChecks k) => walshMomentWeight (tally i.val,walshPackedRowTag k j))) := by
  unfold walshGeneratedLiftWeights
  rw [walshGeneratedMomentWeights_eq]
  exact hermiteTranspose_ofFn _

theorem walshGeneratedLiftWeights_task :
    Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (walshGeneratedLiftWeights k)) := by
  let seed (k : ℕ) := (tally (walshShiftCount k),walshGeneratedMomentWeights k)
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  have hr : Dom walshWireScale walshShiftCount := (Dom.base _).mono (fun k =>
    (MultiplierWorkDraft.walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
  have hw : Dom walshWireScale (fun k => size (walshGeneratedMomentWeights k)) :=
    walshGeneratedMomentWeights_task.length data
  have hseed : Dom walshWireScale (fun k => size (seed k)) := by
    have h := (((Dom.const _ 2).mul hr).add (Dom.const _ 1)).add hw
    exact (h.add (Dom.const _ 1)).mono (fun k => by simp only [seed,size_prod,size_tally,tally_length]; rfl)
  have dup : Easy (fun k : Tally => (k,k)) := Easy.identity.pair Easy.identity
  obtain ⟨T,hT,gen⟩ := walshGeneratedMomentWeights_task
  have ct := repairCounters_task
  have csz := repairCounters_task.length data
  -- The existing counter realization is used for the transpose width.
  let rg := repairRegime
  have w : Realizes rg walshPackedRowWidth := by
    have hq : Realizes rg walshQueryCount := by
      have extract : Easy (fun p : Tally × Tally × Tally × Tally × Tally × Tally × Tally => p.2.2.1) := by fun_prop
      obtain ⟨t,ht,run⟩ := ct
      exact ⟨_,ht.add csz,run.compose (extract.on repairCounters)⟩
    have hd := clog2_realizes hq
    exact hd.times ((Realizes.fix 6).times hd)
  have power : (fun k => 2 ^ walshPackedRowWidth k) = walshShiftCount := funext momentClock_size
  have count : Realizes rg walshShiftCount := by
    rw [← power] at hr ⊢
    exact ((Figure.natural 2).repeated w).pay hr
  obtain ⟨S,hS,make⟩ := count
  obtain ⟨U,hU,flip⟩ := hermiteTranspose_poly
  have tail := (gen.right (fun k => send (tally (walshShiftCount k)))).compose (flip.on seed)
  have countSize : Dom walshWireScale (fun k => (send (tally (walshShiftCount k))).count) := by
    apply (((Dom.const _ 2).mul hr).add (Dom.const _ 1)).mono
    intro k
    change size (tally (walshShiftCount k)) ≤ _
    simp only [size_tally,tally_length]; rfl
  exact ⟨_,(data.add hS).add ((countSize.add hT).add ((hU.map seed).sub hseed)),
    (((dup.on tally).compose (make.left (fun k => send (tally k)))).compose tail)⟩

end AdaptiveTape

#print axioms AdaptiveTape.walshGeneratedLiftWeights_task
#print axioms AdaptiveTape.walshGeneratedMomentWeights_cellWidth
#print axioms AdaptiveTape.walshGeneratedMomentWeights_bounded
#print axioms AdaptiveTape.walshGeneratedMomentWeights_task
#print axioms AdaptiveTape.walshMomentWeights_poly
#print axioms AdaptiveTape.walshGeneratedMomentWeights_value
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
