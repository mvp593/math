/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ChartBatch
import AdaptiveSignedClockNativeCodec

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

/-- Refine the gathered within-label axis into two clock selectors followed
by untouched spectators. This establishes that reading a clock cell uses the
same padded physical offset as reading the corresponding gathered record. -/
theorem clockAddress_gatherOrder (g : Geometry) [NeZero g.side] (x : Coord g) :
    (x.addr g).val =
      (x.pre.val * g.batches * g.labels + x.batch.val * g.labels + x.label.val) *
        (g.side * g.side * g.suffix) +
      (x.i.val * g.side + x.j.val) * g.suffix + x.tail.val := by
  change fragmentAddress g.paddedWidth g.labels (g.side * g.side) g.suffix
      x.pre x.batch x.label (x.i.val * g.side + x.j.val) x.tail = _
  unfold fragmentAddress Geometry.paddedWidth
  ring

/-- The non-payload part of `flatSourceTape`. These controls must be present on
entry; only the coefficients and geometry, not a signed copy of the bank, are
parked alongside the reached raw bank. -/
abbrev ClockControls := FlatHeader × (CompactControls × Tally × (Tally × Tally × Tally))

def clockControls (p : FlatSource) : ClockControls := ((flatSourceTape p).1.1, (flatSourceTape p).2)

/-- The parked controls cannot contain the source bank: replacing every
payload cell leaves the entire serialized clock-control wire unchanged. -/
theorem clockControls_withNativeRows (p : FlatSource) (rows : NativeRows)
    (hn : rows.length = p.g.prefixes)
    (hd : ∀ row ∈ rows, (row : List Tally).length = liveStripWidth p.g) :
    clockControls (withNativeRows p rows hn hd) = clockControls p := rfl

/-- Lift the restored flat stream in its existing order, without re-cutting it
into rows. The actual row cut is the one performed by `flatEntry`. -/
def packClock (p : List Tally × ClockControls) :=
  ((p.2.1, liftFlat (p.2.1.2.2.2.1, [p.1])), p.2.2)

theorem packClock_poly : Poly packClock := by
  have args : Easy (fun p : List Tally × ClockControls => (p.2.1.2.2.2.1, [p.1])) := by fun_prop
  have h : Easy (fun p : List Tally × ClockControls => p.2.1) := by fun_prop
  have c : Easy (fun p : List Tally × ClockControls => p.2.2) := by fun_prop
  exact (h.poly.pair (args.poly.compose liftFlat_poly)).pair c.poly

open private liftBit_easy from AdaptiveSignedClockNativeCodec

/-- The lift uses one replicated width ruler per input cell, followed by one
zip scan. The explicit intermediate sizes avoid a generic polynomial in the
size of the input bank. -/
theorem packClock_scan :
    let I := List Tally × ClockControls
    let prep (p : I) := ((ruler p.1, p.2.1.2.2.2.1), p)
    let mid (p : I) := (List.replicate p.1.length p.2.1.2.2.2.1, p)
    let pair (p : I) := ((mid p).1, p.1)
    let post (p : I) := (lock liftBit [] [] (pair p), p.2)
    BoundedTask
      (fun p : I => size p + (p.1.length+1) * size p.2.1.2.2.2.1 + size (mid p) +
        size (pair p) + size (post p))
      (fun p : I => max (size p + size p) (max
        (size (prep p).1 + (p.1.length+1) * size p.2.1.2.2.2.1 + size p)
        (max (2 * size (mid p)) (max (2 * size (pair p) + size p.2) (2 * size (post p))))))
      send (fun p : I => send (packClock p)) := by
  intro I prep mid pair post
  have setup : Easy prep := (Easy.fst.ruler.pair (by fun_prop)).pair Easy.identity
  have gen := (((BoundedTask.of_time Code.generate).on (fun p : I => (prep p).1)).left
    (fun p => send p)).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by simp only [prep, ruler_length]; rfl)
  have split : Easy (fun p : List Tally × (List Tally × ClockControls) => ((p.1,p.2.1),p.2.2)) := by fun_prop
  have zip := ((BoundedTask.of_time (easy_lock liftBit liftBit_easy [] [])).on pair).left
    (fun p => send p.2)
  have finish : Easy (fun p : Flat × ClockControls => ((p.2.1, p.1), p.2.2)) := by fun_prop
  have last := ((BoundedTask.of_time finish).on post).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => by
      change send ((p.2.1, lock liftBit [] [] (pair p)), p.2.2) = send (packClock p)
      unfold pair mid packClock liftFlat
      rw [liftRows_eq]
      have eq := fair (fun _ : Tally => p.2.1.2.2.2.1) id p.1 ([] : Tally) ([] : Tally)
      simp only [List.map_id, List.map_const'] at eq
      dsimp only
      rw [lock, eq]
      simp only [List.map_map, List.map_cons, List.map_nil, List.flatten_cons,
        List.flatten_nil, List.append_nil, Function.comp_def, id_eq])
  have all := (((((BoundedTask.of_time setup).on (fun p : I => p)).compose gen).compose
    ((BoundedTask.of_time split).on mid)).compose zip).compose last
  refine all.conform (fun p => ?_) (fun p => ?_) (fun _ => rfl) (fun _ => rfl)
  · simp only [prep, ruler_length]
  · simp only [prep, ruler_length, two_mul, max_assoc]; rfl

theorem liftFlat_flatten (w : Tally) (rows : NativeRows) :
    liftFlat (w, [rows.flatten]) = liftFlat (w, rows) := by
  simp only [liftFlat, liftRows_eq, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  induction rows with
  | nil => rfl
  | cons a rows ih => simp only [List.flatten_cons, List.map_append, List.map_cons, ih]

theorem packClock_exact (p : FlatSource) (rows : NativeRows)
    (hn : rows.length = p.g.prefixes)
    (hd : ∀ r ∈ rows, (r : List Tally).length = liveStripWidth p.g) :
    packClock (rows.flatten, clockControls (withNativeRows p rows hn hd)) =
      flatSourceTape (withNativeRows p rows hn hd) := by
  unfold packClock clockControls flatSourceTape entryHeader
  dsimp only
  rw [liftFlat_flatten]
  rfl

/-- This tape starts with an actual serialized raw bank and terminates with the
signed readback, not a claimed Boolean output. The shape premise identifies
the restored stream with the live unpadded strips of the clock. -/
theorem rawBank_clock_bounded {I : Type*} (bank : I → RawFragmentBank Tally)
    (valid : ∀ i, rawFragmentBankValid (bank i)) (p : I → FlatSource)
    (rows : I → NativeRows)
    (hn : ∀ i, (rows i).length = (p i).g.prefixes)
    (hd : ∀ i, ∀ r ∈ rows i, (r : List Tally).length = liveStripWidth (p i).g)
    (restore : ∀ i, restoreFlatFragmentBank (bank i) = (rows i).flatten) :
    let source i := withNativeRows (p i) (rows i) (hn i) (hd i)
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (bank i, clockControls (source i)))
      (fun i => send (flatSourceReadback (source i))) := by
  intro source
  have read := (restoreFlatFragmentBank_bounded (A := Tally)).on
    (fun i : I => ⟨bank i, valid i⟩)
  change BoundedTask _ _ (fun i => send (bank i))
    (fun i => send (restoreFlatFragmentBank (bank i))) at read
  obtain ⟨_, _, clock⟩ := flatSource_bounded
  have first := read.left (fun i => send (clockControls (source i)))
  have next := (packClock_scan.on
    (fun i => (restoreFlatFragmentBank (bank i), clockControls (source i)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
        rw [restore i, packClock_exact])
  exact ⟨_, _, (first.compose next).compose (clock.on source)⟩

/-- The same entry for a bank already holding signed coefficients (e.g. after
source-chart arithmetic). Do not apply the Boolean lift to such a bank. -/
theorem signedRawBank_clock_bounded {I : Type*} (bank : I → RawFragmentBank Signed)
    (valid : ∀ i, rawFragmentBankValid (bank i)) (p : I → FlatSource)
    (restore : ∀ i, restoreFlatFragmentBank (bank i) = (p i).strips.flatten) :
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (bank i, clockControls (p i)))
      (fun i => send (flatSourceReadback (p i))) := by
  have read := (restoreFlatFragmentBank_bounded (A := Signed)).on
    (fun i : I => ⟨bank i, valid i⟩)
  change BoundedTask _ _ (fun i => send (bank i))
    (fun i => send (restoreFlatFragmentBank (bank i))) at read
  let arrange (x : Flat × ClockControls) := ((x.2.1, x.1), x.2.2)
  have ea : Easy arrange := by unfold arrange; fun_prop
  have frame := ((BoundedTask.of_time ea).on
    (fun i => (restoreFlatFragmentBank (bank i), clockControls (p i)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
        rw [restore i])
  obtain ⟨_, _, run⟩ := flatSource_bounded
  exact ⟨_, _, ((read.left (fun i => send (clockControls (p i)))).compose frame).compose (run.on p)⟩

/-- The converter and geometric padding together produce at most one linear
pass's worth of records per unit of signed word width. -/
theorem packedClock_volume (p : FlatSource) (rows : NativeRows)
    (hn : rows.length = p.g.prefixes)
    (hd : ∀ r ∈ rows, (r : List Tally).length = liveStripWidth p.g) :
    size (sourcePadded (withNativeRows p rows hn hd)).flatten ≤
      2 * ((2 * p.width.length + 4) * rows.flatten.length + 1) := by
  calc
    _ ≤ 2 * size (liftFlat (p.width, rows)) := by
      apply sourcePadded_encoded_volume
      intro x hx
      change x ∈ (liftRows (p.width, rows)).flatten at hx
      rw [liftRows_eq] at hx
      obtain ⟨rs, hrs, hx⟩ := List.mem_flatten.mp hx
      obtain ⟨ts, _, rfl⟩ := List.mem_map.mp hrs
      obtain ⟨t, _, rfl⟩ := List.mem_map.mp hx
      exact liftBit_length _ _
    _ = _ := by rw [liftFlat_encoded_volume]

/-- Compose the actual interval dispatcher and its inverse with the signed
clock. `intervalRows` is a view of the same serialized stream as `strips`;
this equality changes only the proof, not the tape or its order. -/
theorem gatherClock_bounded {I : Type*}
    (w q u : I → ℕ) (intervalRows strips : I → NativeRows) (p : I → FlatSource)
    (shape : ∀ i, 0 < u i ∧ 0 < (intervalRows i).length ∧ u i ≤ w i ∧
      w i ≤ q i * u i ∧ q i * u i ≤ 2 * w i ∧
      ∀ row ∈ intervalRows i, (row : List Tally).length = w i)
    (order : ∀ i, (intervalRows i).flatten = (strips i).flatten)
    (hn : ∀ i, (strips i).length = (p i).g.prefixes)
    (hd : ∀ i, ∀ row ∈ strips i, (row : List Tally).length = liveStripWidth (p i).g) :
    let source i := withNativeRows (p i) (strips i) (hn i) (hd i)
    let gather i : Tally × FragmentGatherState Tally :=
      (tally (q i), (((tally (intervalRows i).length, tally (w i)), (intervalRows i).flatten),
        (tally (u i), []), []))
    ∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (gather i, clockControls (source i)))
      (fun i => send (flatSourceReadback (source i))) := by
  intro source gather
  obtain ⟨_, rt⟩ := generatedFragmentGather_roundTrip_bounded (A := Tally)
  have first := rt.on (fun i : I => ⟨(w i,q i,u i,([] : Tally),intervalRows i), shape i⟩)
  change BoundedTask _ _ (fun i => send (gather i))
    (fun i => send (intervalRows i).flatten) at first
  obtain ⟨_, _, run⟩ := flatSource_bounded
  have packRun := (packClock_scan.on
    (fun i => ((intervalRows i).flatten, clockControls (source i)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => by
        rw [order i, packClock_exact])
  exact ⟨_, _, ((first.left (fun i => send (clockControls (source i)))).compose
    packRun).compose (run.on source)⟩

#print axioms clockAddress_gatherOrder
#print axioms clockControls_withNativeRows
#print axioms gatherClock_bounded
#print axioms packClock_exact
#print axioms packClock_scan
#print axioms rawBank_clock_bounded
#print axioms signedRawBank_clock_bounded
#print axioms packedClock_volume

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
