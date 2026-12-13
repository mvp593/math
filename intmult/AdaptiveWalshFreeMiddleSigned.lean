/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeMiddleRoute
import AdaptiveWalshPackedSlice
import AdaptiveWalshFreeAddressStream

namespace AdaptiveTape.FreeMiddleRoute
open OAI.Computability.NearSquareRoot KernelPass KernelPass.Rect KernelPass.Rect.Binary
open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open private packed from AdaptiveWalshFreeMiddleRoute
open scoped Classical
noncomputable section

private theorem packet_flat {a W : ℕ} (t : XorInput W) :
    packed (a := a) t = ((work a W).header t.shape, [laneFlat (a+1) W t.shape t.row]) := by
  change ((work a W).header t.shape, [((coords a W).rows t.shape).map (Dusk.mark ∘ t.row)]) = _
  rw [coords_range a W t.shape t.positive]
  rfl

private theorem mark_inj {w : ℕ} : Function.Injective (@Dusk.mark w) := by
  intro x y h
  ext
  · apply ZMod.val_injective _
    simpa [Dusk.mark] using congrArg (fun p : Dusk.Pair => Bits.value p.1) h
  · apply ZMod.val_injective _
    simpa [Dusk.mark] using congrArg (fun p : Dusk.Pair => Bits.value p.2) h

private theorem columnNegative_sign {A h : ℕ} (phase : Bits A → ZMod 2) (u : Addr A h) :
    (if columnNegative phase u then (-1 : ℚ) else 1) = freeBridgeSign phase u := by
  unfold columnNegative freeBridgeSign
  generalize (Finset.univ : Finset (Fin h × Fin 2)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.fold_insert hc, Finset.prod_insert hc, ← ih]
    by_cases hp : phase (expose h u c) = 0 <;>
      cases s.fold Bool.xor false (fun c => decide (phase (expose h u c) ≠ 0)) <;> simp [hp]

def fractionWidth (q : HermiteFraction) : ℕ := q.1.2.length + q.2.length + 1

theorem signedWeight_width (neg : Bool) (q r : HermiteFraction) :
    fractionWidth (signedWeight neg q r) + 1 = fractionWidth q + fractionWidth r := by
  simp only [fractionWidth, signedWeight, hermiteFractionMul, hermiteSignedMul, Carry.tm_length]
  omega

theorem signedWeight_value (neg : Bool) (q r : HermiteFraction) :
    hermiteFractionValue (signedWeight neg q r) =
      (if neg then -1 else 1) * (hermiteFractionValue q * hermiteFractionValue r) := by
  unfold signedWeight
  rw [← hermiteFractionMul_value]
  generalize hermiteFractionMul (q,r) = p
  obtain ⟨⟨s,m⟩,d⟩ := p
  cases neg <;> cases s <;> simp [hermiteFractionValue, Grid.whole, Grid.tag, neg_div]

abbrev LaneCount (a W : ℕ) (s : Shape) := groups W s * PhysicalWalshNode.inner (a+1) s

private theorem laneFlat_ofFn {a W : ℕ} (s : Shape) (x : Data s) :
    laneFlat (a+1) W s x = List.ofFn (fun j : Fin (LaneCount a W s) => Dusk.mark (x j)) := by
  apply List.ext_getElem
  · simp [laneFlat]
  · intro j hj hk
    simp [laneFlat, Function.comp_def]

private def untag {A B h : ℕ} (eq : A = B) : Addr B h → Addr A h :=
  cast (congrArg (fun n => Addr n h) eq.symm)

private theorem signColumns_untag {A B h : ℕ} (e : A = B) (u : Addr B h) :
    walshSignColumns (List.ofFn u) = walshSignColumns (List.ofFn (untag e u)) := by
  subst A
  rfl

/-- A live source packet, the already reached accumulator, and output-order
query weights. Geometry and encoded fraction data are inputs, not generated
by the MAC. `width` certifies the shape is the fixed-point record ABI. -/
structure SignedInput (a W : ℕ) where
  source : XorInput W
  precision : ℕ
  width : source.shape.w = FixedPoint.componentBits precision
  accum : Fin (LaneCount a W source.shape) → FixedPoint.Record precision
  query : Fin (LaneCount a W source.shape) → HermiteFraction

private def saved {a W : ℕ} (t : SignedInput a W) (x : Data t.source.shape) (j : ℕ) :
    FixedPoint.Record t.precision := cast (congrArg Dusk.Grain t.width) (x j)

private theorem mark_cast {v w : ℕ} (e : v = w) (x : Dusk.Grain v) :
    Dusk.mark (cast (congrArg Dusk.Grain e) x) = Dusk.mark x := by subst w; rfl

private def toSlice {H : Type} (p : (H × List (List Dusk.Pair)) ×
    (List HermiteFraction × List Dusk.Pair)) := ((p.2.1, p.1.2.headD [], p.2.2), p.1.1)


private theorem toSlice_easy {H : Type} [Codec H] : Easy (toSlice (H := H)) :=
  ((Easy.snd.compose Easy.fst).pair
    (((Easy.fst.compose Easy.snd).compose (Iter.leader [])).pair (Easy.snd.compose Easy.snd))).pair
      (Easy.fst.compose Easy.fst)


private theorem anyBudget {I : Type} {T S : I → ℕ} {U V : I → Tree}
    (h : BoundedTask T S U V) : ∃ t s, BoundedTask t s U V := ⟨T,S,h⟩

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxSize 512 in
/-- A single selected contribution executes on the live source packet and
reached accumulator and a serialized query-fraction lane. The live physical header
drives the address decoder and binary counter.
The producer computes the signed products before the MAC. The source is copied on tape and preserved in the output. The updated accumulator has the original physical header and lane stride.
The exact readback here is the action *before* rounding, not a claim that
rounding acts as the identity. -/
theorem selected_signed_task {m b a W : ℕ} (p : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (j : Fin (p+1)) {v w : BitLabel (2*m) b} (hw : w ∈ bitTargets f.val) (hv : v ∈ bitSources f.val)
    (axes : Charged.Axes (m := p) (walshRoutingGeometry m b) = a+1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    (routes : FlatXorRuns a W scan arena) (rect : HermiteFraction)
    (Q : SignedInput a W → ℕ) (hq : ∀ t i, fractionWidth (t.query i) ≤ Q t) :
    ∃ (phase : Matrix (Fin (Charged.Axes (m := p) (walshRoutingGeometry m b)))
      (Fin (Charged.Axes (m := p) (walshRoutingGeometry m b))) (ZMod 2))
      (x : (t : SignedInput a W) → Fin (LaneCount a W t.source.shape) → FixedPoint.Record t.precision)
      (ticks room : SignedInput a W → ℕ),
      let addr t := FlatWalshNode.laneChart a W t.source.shape t.source.positive
      let coeff t i := signedWeight (columnNegative (freePhaseEval phase) (untag axes ((addr t i).2))) (t.query i) rect
      let y t i := walshGrainMulAdd (coeff t i) (x t i) (t.accum i)
      (∀ t i, fractionWidth (coeff t i) ≤ Q t + fractionWidth rect - 1) ∧
      BoundedTask ticks room
        (fun t => send (packed (a := a) t.source,
          (((walshQuadraticRows phase, rect), List.ofFn (t.query)), List.ofFn (fun i => Dusk.mark (t.accum i)))))
        (fun t => send (((work a W).header t.source.shape,
          [List.ofFn (fun i => Dusk.mark (y t i))]), packed (a := a) t.source)) ∧
      ∀ t (g : Fin (groups W t.source.shape)) (q : Fin t.source.shape.suff)
        (u : FlatWalshNode.NodeAddress a t.source.shape),
        let i := (addr t).symm ((g,q),u)
        let A := Charged.Axes (m := p) (walshRoutingGeometry m b)
        let h := (a+1)^(t.source.shape.level-1)
        let un : Addr (a+1) h ≃ Addr A h := Equiv.cast (congrArg (fun n => Addr n h) axes.symm)
        let M := oneRow (((walshFreeKernelFactors p f).middle j w v).eval h)
        (∃ u', x t i = saved t t.source.row (FlatWalshNode.rowPos a t.source.shape g u' q) ∧
          hermiteFractionValue (coeff t i) = freeBridgeSign (freePhaseEval phase) (un u) *
            (hermiteFractionValue (t.query i) * hermiteFractionValue rect) ∧
          ∀ z, M (un u) z = if z = un u' then freeBridgeSign (freePhaseEval phase) (un u) else 0) ∧
        ∀ value : FixedPoint.Record t.precision → ℚ,
          hermiteFractionValue (coeff t i) * value (x t i) + value (t.accum i) =
            (hermiteFractionValue (t.query i) * hermiteFractionValue rect) *
              M.mulVec (fun z => value (saved t t.source.row
                (FlatWalshNode.rowPos a t.source.shape g (un.symm z) q))) (un u) + value (t.accum i) := by
  obtain ⟨e,phase,out,shape,run,read,matrix⟩ := selected_quadratic_task p f j hw hv axes cost fit routes
  let addr (t : SignedInput a W) := FlatWalshNode.laneChart a W t.source.shape t.source.positive
  let x (t : SignedInput a W) (i : Fin (LaneCount a W t.source.shape)) :=
    saved t (fun n => cast (congrArg Dusk.Grain (congrArg Shape.w (shape t.source))) ((out t.source).row n)) i
  let coeff (t : SignedInput a W) (i : Fin (LaneCount a W t.source.shape)) :=
    signedWeight (columnNegative (freePhaseEval phase) (untag axes ((addr t i).2))) (t.query i) rect
  let b' (t : SignedInput a W) := Q t + fractionWidth rect - 1
  have bound t i : fractionWidth (coeff t i) ≤ b' t := by
    have h := signedWeight_width (columnNegative (freePhaseEval phase) (untag axes ((addr t i).2))) (t.query i) rect
    have hh := hq t i
    change fractionWidth (coeff t i) + 1 = _ at h
    unfold b'
    omega
  let parked (t : SignedInput a W) := (List.ofFn (coeff t), List.ofFn (fun i => Dusk.mark (t.accum i)))
  have pkt (t : SignedInput a W) : packed (a := a) (out t.source) =
      ((work a W).header t.source.shape, [List.ofFn (fun i => Dusk.mark (x t i))]) := by
    rw [packet_flat, laneFlat_ofFn]
    apply Prod.ext
    · exact congrArg (work a W).header (shape t.source)
    · apply congrArg (fun l => [l])
      apply List.ext_getElem
      · simp [shape]
      · intro n hn hn'
        simp only [List.getElem_ofFn, x, saved]
        exact ((mark_cast t.width _).trans (mark_cast (congrArg Shape.w (shape t.source)) _)).symm
  have routed := boundedTask_left (run.on (fun t : SignedInput a W => t.source)) (fun t => send (parked t))
  have prep := BoundedTask.of_time (toSlice_easy.on (fun t => (packed (a := a) (out t.source), parked t)))
  have mac := walshFixedPointSlice_bounded (I := SignedInput a W) SignedInput.precision (fun t => LaneCount a W t.source.shape)
    b' coeff x SignedInput.accum bound
  let y (t : SignedInput a W) i := walshGrainMulAdd (coeff t i) (x t i) (t.accum i)
  have body := boundedTask_left mac (fun t : SignedInput a W => send ((work a W).header t.source.shape))
  let swap : (List Dusk.Pair × (PhysicalWalshGrid.Header × Header.Wire)) → (PhysicalWalshGrid.Header × Header.Wire) × List (List Dusk.Pair) :=
    fun p => (p.2, [p.1])
  have sw : Easy swap := Easy.snd.pair ((Easy.fst.pair (Easy.const [])).compose Easy.cons)
  have finish := BoundedTask.of_time (sw.on (fun t => (List.ofFn (fun i => Dusk.mark (y t i)),
    (work a W).header t.source.shape)))
  let macInput (t : SignedInput a W) := (List.ofFn (coeff t), List.ofFn (fun i => Dusk.mark (x t i)),
    List.ofFn (fun i => Dusk.mark (t.accum i)))
  have interchange (t : SignedInput a W) :
      send (toSlice (packed (a := a) (out t.source), parked t)) =
        Tree.fork (send (macInput t)) (send ((work a W).header t.source.shape)) := by
    rw [pkt t]
    rfl
  have ready := prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) interchange
  let composite := boundedTask_left (((routed.compose ready).compose body).compose finish)
    (fun t => send (packed (a := a) t.source))
  let frame (t : SignedInput a W) := (packed (a := a) t.source, parked t)
  have duplicate : Easy (fun z : ((PhysicalWalshGrid.Header × Header.Wire) × List (List Dusk.Pair)) ×
      (List HermiteFraction × List Dusk.Pair) => (z,z.1)) := Easy.identity.pair Easy.fst
  have copy := BoundedTask.of_time (duplicate.on frame)
  obtain ⟨ticks,room,task⟩ := anyBudget (copy.compose composite)
  let bank : PhaseBank := (walshQuadraticRows phase, rect)
  let source (t : SignedInput a W) := packed (a := a) t.source
  let queries (t : SignedInput a W) := List.ofFn t.query
  let acc (t : SignedInput a W) := List.ofFn (fun i => Dusk.mark (t.accum i))
  let H (t : SignedInput a W) := (work a W).header t.source.shape
  have inputCell (t : SignedInput a W) (i : Fin (LaneCount a W t.source.shape)) :
      phaseCell (bank, (walshSignColumns (List.ofFn (addr t i).2), t.query i)) = coeff t i := by
    have same := signColumns_untag axes (addr t i).2
    change phaseCell (bank, (walshSignColumns (List.ofFn (addr t i).2), t.query i)) = _
    rw [same]
    simp only [phaseCell, bank, coeff, quadraticAddress_columnNegative]
    rfl
  obtain ⟨PT,PS,producer⟩ := livePhase_bounded a W
  let stamp (t : SignedInput a W) := (t.source.shape,bank,queries t)
  have run := producer.on stamp
  have genCoeff : BoundedTask (PT ∘ stamp) (PS ∘ stamp) (fun t => send ((H t,bank),queries t))
      (fun t => send (List.ofFn (coeff t))) := by
    refine run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
    intro t
    rw [show _ = _ from livePhase_eq a W t.source.shape t.source.positive bank t.query]
    exact congrArg send (congrArg List.ofFn (funext (inputCell t)))
  let init (t : SignedInput a W) := (source t, ((bank, queries t), acc t))
  let rearrange (z : (LiveWire × List (List Dusk.Pair)) ×
      ((PhaseBank × List HermiteFraction) × List Dusk.Pair)) :=
    ((((z.1.1,z.2.1.1),z.2.1.2),z.2.2),z.1)
  have re : Easy rearrange := by unfold rearrange; fun_prop
  have pre := (BoundedTask.of_time re).on init
  have setup := (genCoeff.left (fun t => send (acc t))).left (fun t => send (source t))
  have swapped : Easy (Prod.swap (α := List HermiteFraction × List Dusk.Pair)
      (β := LiveWire × List (List Dusk.Pair))) := Easy.exchange
  have post := (BoundedTask.of_time swapped).on (fun t => (parked t, source t))
  have gen := (pre.compose setup).compose post
  obtain ⟨ticks',room',full⟩ := anyBudget (gen.compose task)
  refine ⟨phase, x, ticks', room', bound, full, ?_⟩
  intro t g q u i A h un M
  have rx : x t i = saved t t.source.row (FlatWalshNode.rowPos a t.source.shape g (freeBridgeRoute e.toEquiv u) q) := by
    apply mark_inj
    simp only [x, saved, i, FlatWalshNode.laneChart_symm_val]
    rw [mark_cast t.width, mark_cast (congrArg Shape.w (shape t.source)), mark_cast t.width]
    have rr := read t.source g u q
    exact rr
  have ci : hermiteFractionValue (coeff t i) = freeBridgeSign (freePhaseEval phase) (un u) *
      (hermiteFractionValue (t.query i) * hermiteFractionValue rect) := by
    rw [signedWeight_value]
    rw [columnNegative_sign]
    simp only [i, addr, Equiv.apply_symm_apply]
    rfl
  have row (z) : M (un u) z = if z = un (freeBridgeRoute e.toEquiv u) then
      freeBridgeSign (freePhaseEval phase) (un u) else 0 := by
    have H := matrix h u (un.symm z)
    change M (un u) (un (un.symm z)) = _ at H
    rw [Equiv.apply_symm_apply] at H
    rw [H]
    congr 1
    exact propext ⟨fun h => (un.apply_symm_apply z).symm.trans (congrArg un h).symm,
      fun h => un.injective ((un.apply_symm_apply z).trans h).symm⟩
  refine ⟨⟨_,rx,ci,row⟩, ?_⟩
  intro value
  have mv : M.mulVec (fun z => value (saved t t.source.row (FlatWalshNode.rowPos a t.source.shape g (un.symm z) q))) (un u) =
      freeBridgeSign (freePhaseEval phase) (un u) * value (saved t t.source.row
        (FlatWalshNode.rowPos a t.source.shape g (freeBridgeRoute e.toEquiv u) q)) := by
    classical
    rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single (un (freeBridgeRoute e.toEquiv u))]
    all_goals simp only [Matrix.row]
    · have hm := matrix h u (freeBridgeRoute e.toEquiv u)
      change M (un u) (un (freeBridgeRoute e.toEquiv u)) = _ at hm
      rw [hm, ite_eq_left rfl, Equiv.symm_apply_apply]
      rfl
    · intro z _ hz
      have hm := matrix h u (un.symm z)
      change M (un u) (un (un.symm z)) = _ at hm
      rw [Equiv.apply_symm_apply] at hm
      have ne : freeBridgeRoute e.toEquiv u ≠ un.symm z := fun he =>
        hz ((congrArg un he).trans (un.apply_symm_apply z)).symm
      rw [hm, ite_eq_right ne, zero_mul]
    · simp
  rw [ci, rx, mv]
  ring

#print axioms signedWeight_width
#print axioms signedWeight_value
#print axioms selected_quadratic_task
#print axioms walshFixedPointSlice_bounded
#print axioms selected_signed_task
end
end AdaptiveTape.FreeMiddleRoute
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
