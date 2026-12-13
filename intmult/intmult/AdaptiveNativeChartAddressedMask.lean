/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartCoefficientInput

/-! Read the mask from the main-slot bank at an explicitly supplied row ordinal.
The active-key tally travels on the same control wire; neither it nor the
ordinal is inferred from the two headers. -/

namespace AdaptiveTape.InterchangeNativeChartAddressedMask

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open InterchangeFrameExec InterchangeNativeFrame InterchangePivotHeader
open InterchangeNativeChartCoefficientInput InterchangeNativeMaskLiveClearBatch
open InterchangeNativeMaskLiveClearWords InterchangeNativeMaskLiveCatalogSeam

private def selectRecord (x : (Tally × Tally) × List (List Bool)) : Tally × List Bool :=
  (x.1.1, Iter.pick [] (x.2, x.1.2))

private theorem selectRecord_easy : Easy selectRecord := by
  unfold selectRecord
  fun_prop

private theorem pick_index (p : Packet) (a : PacketAddress p) :
    Iter.pick [] (p.rows.tab p.bits, tally (p.rows.index a).val) = p.bits a := by
  unfold Iter.pick
  rw [tally_length]
  have h : (p.rows.index a).val < (p.rows.tab p.bits).length := by
    rw [Series.card]
    exact (p.rows.index a).isLt
  change ((p.rows.tab p.bits).drop (p.rows.index a).val).headD [] = p.bits a
  rw [List.drop_eq_getElem_cons h]
  change (p.rows.tab p.bits)[(p.rows.index a).val] = p.bits a
  rw [p.rows.get p.bits (p.rows.index a) h, Equiv.symm_apply_apply]

/-- Decode the actual native main-slot bank, seek its addressed bit record, and
run the row-clear schedule. The extra control is `(active keys, row ordinal)`. -/
theorem bankRowSchedule_bounded {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    let I := (i : WidePacket cutoff) × (Tally × PacketAddress (G.slot i).child)
    ∃ t u : I → ℕ, BoundedTask t u
      (fun p => .fork (G.bankInit p.1)
        (send (p.2.1, tally ((G.slot p.1).child.rows.index p.2.2).val)))
      (fun p => send (rowSchedule (liveInput G p.1 p.2.1 ((G.slot p.1).child.bits p.2.2)))) := by
  intro I
  let child (p : I) := (G.slot p.1).child
  let headers (p : I) := Tree.fork (G.regime.header p.1) (G.childHeader p.1)
  let control (p : I) := (p.2.1, tally ((child p).rows.index p.2.2).val)
  let query (p : I) := (control p, (child p).rows.tab (child p).bits)
  let route (x : (Tree × List (List Bool)) × (Tally × Tally)) :=
    (x.1.1, (x.2, x.1.2))
  have hroute : Easy route := by unfold route; fun_prop
  have start := (AdaptivePacketNative.decodePayload child headers).left (fun p => send (control p))
  have move := (BoundedTask.of_time hroute).on
    (fun p : I => ((headers p, (child p).rows.tab (child p).bits), control p))
  have start' := start.conform
    (input' := fun p => .fork (G.bankInit p.1) (send (control p)))
    (output' := fun p => send ((headers p, (child p).rows.tab (child p).bits), control p)) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      change Tree.fork (.fork (headers p) (stripe (child p).rows
        (fun a => send ((child p).bits a)))) (send (control p)) = _
      rw [stripe_eq']
      rfl)
  have read := ((BoundedTask.of_time selectRecord_easy).on query).right headers
  have read' := read.conform
    (output' := fun p => .fork (headers p) (send (p.2.1, (child p).bits p.2.2))) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => by
      unfold selectRecord query control
      rw [pick_index])
  obtain ⟨_, _, finish⟩ := liveRowSchedule_bounded G
  exact ⟨_, _, ((start'.compose move).compose read').compose finish⟩

/-- Exact ABI alignment with the selected live scan. `r` is the surviving
matrix dimension (`batchLive` scans `r + 1` labels), not a bank row ordinal. -/
theorem prepare_selected_iff {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) (a : PacketAddress (G.slot i).child) (r k : ℕ) :
    prepare (liveInput G i (tally k) ((G.slot i).child.bits a)) =
      (tally (G.slot i).width, batchLive (G.slot i).child a r k) ↔
      stageLabelCount parameter i.1.n = r + 1 := by
  constructor
  · intro h
    have h' := congrArg (fun p => p.2.1.1.length) h
    simpa only [prepare_liveInput, batchLive, tally_length] using h'
  · exact prepare_batchLive G i a r k

/-- On the aligned domain the same bank pass returns the actual selected
live row clear. The alignment proof and scan dimension are not extra tape wires. -/
theorem bankSelectedRowSchedule_bounded {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    let I := (i : WidePacket cutoff) × (a : PacketAddress (G.slot i).child) ×
      (k : ℕ) × {r : ℕ // stageLabelCount parameter i.1.n = r + 1}
    ∃ t u : I → ℕ, BoundedTask t u
      (fun p => .fork (G.bankInit p.1)
        (send (tally p.2.2.1, tally ((G.slot p.1).child.rows.index p.2.1).val)))
      (fun p => send (scheduleOfChart (tally (G.slot p.1).width)
        (chartOfBatch (clearRowWords
          (batchLive (G.slot p.1).child p.2.1 p.2.2.2.val p.2.2.1))))) := by
  intro I
  obtain ⟨_, _, bank⟩ := bankRowSchedule_bounded G
  let select (p : I) : (i : WidePacket cutoff) × (Tally × PacketAddress (G.slot i).child) :=
    ⟨p.1, tally p.2.2.1, p.2.1⟩
  exact ⟨_, _, (bank.on select).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun p => congrArg send (rowSchedule_batchLive G p.1 p.2.1
      p.2.2.2.val p.2.2.1 p.2.2.2.property))⟩

#print axioms bankRowSchedule_bounded
#print axioms prepare_selected_iff
#print axioms bankSelectedRowSchedule_bounded

end AdaptiveTape.InterchangeNativeChartAddressedMask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
