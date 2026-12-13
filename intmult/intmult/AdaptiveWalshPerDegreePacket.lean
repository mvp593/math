/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentPacket
import AdaptiveWalshPerDegreeGenerated

/-! # The per-degree generated sweep on the live Walsh moment packet ABI

`AdaptiveWalshPerDegreeGenerated` generates the per-degree dyadic coefficient
bank on tape from the unary header counter and runs the stored-slice iterator on
it at the per-degree cells `walshEmittedScaledCoeff (walshScaledScale k l) l j`,
with source `send (tally k, (packedBank x, markSlice 0))`.
`AdaptiveWalshMomentPacket` installs the unscaled forward sweep on the pinned
recursive conversion packet: `walshMomentPacketPrep` parks the live compiler
header and reheaders the packed rows, `walshMomentPacketSweep_bounded` restores it
afterwards, and `walshForwardMomentPacket_bounded` is the resulting
`BoundedTask` on `send (tally k, packet L s x)` — live header, full spectator
rows, no supplied coefficient bank.

This file joins the two at the per-degree scale, reusing the unscaled packet
integration verbatim, exactly as `AdaptiveWalshScaledPacket` did at the uniform
scale `d = k`.

## What is proved

* **The packet-level row function.**  `walshForwardPerDegreePacketData` is the
  per-degree analogue of `walshForwardMomentPacketData`: the moment row with the
  per-degree generated weights, extended by zero outside the stored lane extent,
  in the same record layout.
* **Exact finite-extent readback (ABI).**  `walshPerDegreePacketData_readback`:
  on the live lane, the record stored in the packet decodes to exactly the
  per-degree moment row at the generated cells, for every lane index in the
  finite extent `Fin (walshMomentLaneLength a W s)`; hence
  `walshPerDegreePacketData_value`.
* **The emitted-row rounding bound at the per-degree scale.** 
  `walshPerDegreePacketData_accuracy`: transports `walshScaledRow_accuracy` at
  `d = walshScaledScale k l` to the physical packet record — the record the
  packet actually stores is within `J * 2 ^ (-(70k))` of
  `2 ^ (-(walshScaledScale k l))` times the ideal weighted column.  This is the
  first accuracy statement in the lane about an actual emitted packet record at
  the per-degree scale.
* **Bounded exact prep on the live packet feeding the sweep.**
  `walshPerDegreeForwardMoments_zero_bounded`: from the packet's own prep shape
  `send ((tally m, tally (componentBits k + 1)), (tally k, packedBank x))` the
  seed task plus the generated per-degree sweep produces the marked per-degree
  rows, at the verified seeded-sweep budget `walshSeededSweepBudget` with the
  generated per-degree bank's own size as the coefficient-bank charge.
* **The packet ABI.**  `walshPerDegreeForwardMomentPacket_bounded`: the same
  sweep on `send (tally k, packet L s x)` — the live conversion header is parked
  and restored by `walshMomentPacketPrep` / `walshMomentPacketRestore`, the full
  spectator rows are carried unchanged, and the output is
  `send (packet L s (walshForwardPerDegreePacketData …))`.  No coefficient matrix
  and no payload is supplied.
* **Polynomial cost.**  `walshPerDegreeForwardMomentPacketBudget` is the exact
  packet budget (prep + seed + sweep + restore) and
  `walshPerDegreeForwardMomentPacketBudget_poly` bounds it by
  `K * (walshWireScale k + 1) ^ f * (lane extent + 1)` plus twice the parked
  header — the same shape as the uniform-scale packet budget, differing only in
  the generated bank's size.

## ABI note: where the per-degree scale comes from

No ABI change is needed.  The packet prep payload already carries the unary
record-width tally `tally k` (the second component of
`((tally m, tally (componentBits k + 1)), (tally k, packedBank x))`), and the
generator reads exactly that tally to build the repair counters, the row count,
the tag schedule and the scale chain.  The per-degree exponent is therefore
recovered from the existing header metadata: no scale, no schedule and no
coefficient bank is supplied, and the sweep consumes the generated rows in the
slot that previously held the unscaled generated rows.

## What is *not* claimed

The cost claims are the ones the task statements give: a polynomial setup and the
seeded-sweep budget with the generated bank charged in full.  In particular this
file does **not** claim that the scale chain of row `l` is built once per row on
tape: `walshPerDegreeRow` maps `walshPerDegreeCell` over the shift tags, and the
cell computes `walshScaleAt` itself, so the tape computation may recompute the
chain per cell.  Any sharper cost needs a separate task-level witness.

Scope.  The physical packet payload is not changed, no endpoint or runner is
touched, and the weighted-norm readiness argument of `AdaptiveWalshMomentActive`
is untouched.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext
open private markSlice marked_size from AdaptiveWalshMomentFold
open private packedBank momentRow from AdaptiveWalshMomentSweep
open private asRecord fromRecord record_roundtrip from AdaptiveWalshMomentPacket

/-! ## The packet-level scaled row function and its readback -/

/-- Records emitted by the live forward per-degree sweep, extended by zero
outside the stored lane extent.  Same layout as `walshForwardMomentPacketData`,
with the generated per-degree weights
`walshEmittedScaledCoeff (walshScaledScale k l) l` in place of the unscaled
ones. -/
def walshForwardPerDegreePacketData {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (l : Fin (walshRepairChecks k)) (c : ℕ) : Dusk.Grain s.w :=
  let m := walshMomentLaneLength a W s
  fromRecord width (if hc : c < m then
    momentRow (fun j => walshEmittedScaledCoeff (walshScaledScale k l.val) l j)
      (fun j (d : Fin m) => asRecord width (x j d.val)) (fun _ => 0) ⟨c,hc⟩ else 0)

/-- **Exact readback.**  A record stored in the live lane is the per-degree
moment row at the generated cells, unrounded by the packet rearrangement. -/
theorem walshPerDegreePacketData_readback {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (l : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)) :
    asRecord width (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c.val) =
      momentRow (fun j => walshEmittedScaledCoeff (walshScaledScale k l.val) l j)
        (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
        (fun _ => 0) c := by
  simp only [walshForwardPerDegreePacketData, dite_eq_left c.isLt, record_roundtrip]

/-- The value of the stored record is the value of the scaled row. -/
theorem walshPerDegreePacketData_value {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (l : Fin (walshRepairChecks k)) (c : Fin (walshMomentLaneLength a W s)) :
    FixedPoint.value k (asRecord width (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c.val)) =
      FixedPoint.value k (momentRow (fun j => walshEmittedScaledCoeff (walshScaledScale k l.val) l j)
        (fun j (d : Fin (walshMomentLaneLength a W s)) => asRecord width (x j d.val))
        (fun _ => 0) c) :=
  congrArg (FixedPoint.value k) (walshPerDegreePacketData_readback s width x l c)

/-- **The emitted-row rounding bound on the physical packet record.**  The
compensated charge `J * 2 ^ (-(70k))` against `2 ^ (-k)` times the ideal column
is a property of the record the packet actually stores, not of a reference row. -/
theorem walshPerDegreePacketData_accuracy {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (l : Fin (walshRepairChecks k))
    (budget : ∀ c : Fin (walshMomentLaneLength a W s),
      (∑ j : Fin (walshShiftCount k), ‖((j.val : ℂ) ^ l.val) *
        FixedPoint.value k (asRecord width (x j c.val))‖) +
      (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) ≤ (2 : ℝ) ^ (24 * k)) :
    ∀ c : Fin (walshMomentLaneLength a W s),
      ‖FixedPoint.value k (asRecord width (walshForwardPerDegreePacketData (a := a) (W := W) s width x l c.val)) -
        ((2 : ℝ) ^ (walshScaledScale k l.val))⁻¹ * ∑ j : Fin (walshShiftCount k),
          ((j.val : ℂ) ^ l.val) * FixedPoint.value k (asRecord width (x j c.val))‖
      ≤ (walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k)) := by
  intro c
  rw [walshPerDegreePacketData_readback]
  exact walshScaledRow_accuracy (m := walshMomentLaneLength a W s) (walshScaledScale k l.val)
    (fun j c => asRecord width (x j c.val)) l budget c

/-! ## Bounded exact prep on the live packet, feeding the generated sweep -/

set_option maxHeartbeats 600000 in
/-- The generated scaled sweep on the packet's own prep shape: the seed task
installs the generated zero slice beside the live bank and the generated scaled
sweep consumes it.  The coefficient charge is the generated bank's own size, and
nothing else is supplied. -/
theorem walshPerDegreeForwardMoments_zero_bounded {I : Type} (k m : I → ℕ)
    (hcrit : ∀ i, 6 * walshShiftDegree (k i) ^ 2 * walshRepairChecks (k i) + 1 +
      6 * walshShiftDegree (k i) ^ 2 ≤ k i)
    (x : (i : I) → Fin (walshShiftCount (k i)) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C d D e : ℕ,
      let B (i : I) := walshSeededSweepBudget (k i) (m i) (D*(walshWireScale (k i)+1)^e)
        (walshShiftCount (k i)) (walshRepairChecks (k i)) (C*(walshWireScale (k i)+1)^d)
        (size (walshPerDegreeGenerated (k i))) (size (packedBank (x i)))
      BoundedTask (fun i => (B i).1) (fun i => (B i).2)
        (fun i => send ((tally (m i),tally (FixedPoint.componentBits (k i)+1)),(tally (k i),packedBank (x i))))
        (fun i => send (List.ofFn fun l : Fin (walshRepairChecks (k i)) => markSlice (momentRow
          (fun j => walshEmittedScaledCoeff (walshScaledScale (k i) l.val) l j) (x i) (fun _ => 0)))) := by
  obtain ⟨C,d,D,e,run⟩ := walshPerDegreeScaleSweep_bounded k m hcrit x
  refine ⟨C,d,D,e,((walshMomentSeed_bounded k m (tally ∘ k) (fun i => packedBank (x i))).compose run).conform
    ?_ ?_ (fun _ => rfl) (fun _ => rfl)⟩
  all_goals
    intro i
    have zero : size (markSlice (fun _ : Fin (m i) => (0 : FixedPoint.Record (k i)))) =
        m i*(384*k i+24)+1 := marked_size ⟨fun _ => 0,rfl⟩
    simp only [walshSeededSweepBudget,size_prod,Function.comp_apply,size_tally,tally_length,zero]

/-! ## The packet ABI and its exact budget -/

/-- Time and cells of the generated scaled forward sweep including both packet
rearrangements: prep, seed, generated sweep, restore.  Same formula as
`walshForwardMomentPacketBudget`, with the generated scaled bank charged in the
coefficient slot. -/
def walshPerDegreeForwardMomentPacketBudget {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (C d D e : ℕ) : ℕ × ℕ :=
  let L := WalshMomentPacket a W
  let m := walshMomentLaneLength a W s
  let z := fun j (c : Fin m) => asRecord width (x j c.val)
  let y := walshForwardPerDegreePacketData (a := a) (W := W) s width x
  let B := walshSeededSweepBudget k m (D*(walshWireScale k+1)^e)
    (walshShiftCount k) (walshRepairChecks k) (C*(walshWireScale k+1)^d)
    (size (walshPerDegreeGenerated k)) (size (packedBank z))
  let inp := (tally k,packet L s x)
  let out := ((packet L s y).2,L.header s)
  (size inp+B.1+size out,max (max (2*size inp) (B.2+size (L.header s))) (2*size out))

/-- **Ready-to-link generated scaled sweep on the exact recursive packet
format.**  The input is the live conversion packet with its full spectator rows
and the unary width counter; the compiler header is parked during the sweep and
restored afterwards.  The coefficient bank is the generated
`walshPerDegreeGenerated k`, read off the width counter that the prep payload
already carries. -/
theorem walshPerDegreeForwardMomentPacket_bounded {I : Type} {a W : ℕ} (k : I → ℕ) (s : I → Shape)
    (_pos : ∀ i, 0 < (s i).level)
    (hcrit : ∀ i, 6 * walshShiftDegree (k i) ^ 2 * walshRepairChecks (k i) + 1 +
      6 * walshShiftDegree (k i) ^ 2 ≤ k i)
    (width : ∀ i, (s i).w = FixedPoint.componentBits (k i))
    (x : (i : I) → Fin (walshShiftCount (k i)) → Data (s i)) :
    ∃ C d D e : ℕ,
      let L := WalshMomentPacket a W
      let B (i : I) := walshPerDegreeForwardMomentPacketBudget (a := a) (W := W) (s i) (width i) (x i) C d D e
      BoundedTask (fun i => (B i).1) (fun i => (B i).2)
        (fun i => send (tally (k i),packet L (s i) (x i)))
        (fun i => send (packet L (s i)
          (walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i)))) := by
  let m (i : I) := walshMomentLaneLength a W (s i)
  let z (i : I) j (c : Fin (m i)) := asRecord (width i) (x i j c.val)
  let y (i : I) := walshForwardPerDegreePacketData (a := a) (W := W) (s i) (width i) (x i)
  obtain ⟨C,d,D,e,run⟩ := walshPerDegreeForwardMoments_zero_bounded k m hcrit
    (fun i j c => z i j c)
  have same (i : I) (l : Fin (walshRepairChecks (k i))) (c : Fin (m i)) :
      asRecord (width i) (y i l c.val) = momentRow
        (fun j => walshEmittedScaledCoeff (walshScaledScale (k i) l.val) l j) (fun j (d : Fin (m i)) => z i j d)
        (fun _ => 0) c := by
    have hc : c.val < walshMomentLaneLength a W (s i) := c.isLt
    simp only [y,walshForwardPerDegreePacketData,dite_eq_left hc,record_roundtrip]
    rfl
  have adapted := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => show _ = send (packedBank (fun l c => asRecord (width i) (y i l c.val))) from by
      unfold packedBank markSlice
      apply congrArg send
      apply congrArg List.ofFn
      funext l
      apply congrArg List.ofFn
      funext c
      exact congrArg Dusk.mark (same i l c).symm)
  exact ⟨C,d,D,e,walshMomentPacketSweep_bounded _ _ k s _pos width x y _ _ adapted⟩

set_option maxHeartbeats 1000000 in
/-- Apart from the parked compiler header, the forward packet budget is
linear in the lane extent with a coefficient polynomial in the width scale. -/
theorem walshPerDegreeForwardMomentPacketBudget_poly (C d D e : ℕ) :
    ∃ K f : ℕ, ∀ (a W k : ℕ) (s : Shape) (_pos : 0 < s.level)
      (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s),
      let B := walshPerDegreeForwardMomentPacketBudget (a := a) (W := W) s width x C d D e
      let cap := K*(walshWireScale k+1)^f*(walshMomentLaneLength a W s+1) +
        2*size ((WalshMomentPacket a W).header s)
      B.1 ≤ cap ∧ B.2 ≤ cap := by
  let p := walshWireScale
  let b (k : ℕ) := D*(p k+1)^e
  let setup (k : ℕ) := C*(p k+1)^d
  let q (k : ℕ) := size (walshPerDegreeGenerated k)
  have kDom : Dom p id := (Dom.base p).mono (by intro k; simp [p, walshWireScale])
  have rDom : Dom p walshShiftCount := (Dom.base p).mono (fun k =>
    (MultiplierWorkDraft.walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
  have nDom : Dom p walshRepairChecks := rDom.mono (fun k => Nat.div_le_self ..)
  have bDom : Dom p b := ⟨e,D,fun _ => le_rfl⟩
  have sDom : Dom p setup := ⟨d,C,fun _ => le_rfl⟩
  have qDom : Dom p q := walshPerDegreeScale_task.length (by
    apply (((Dom.const p 2).mul kDom).add (Dom.const p 1)).mono
    intro k; change size (tally k) ≤ 2*k+1
    rw [size_tally,tally_length])
  let R := walshShiftCount
  let N := walshRepairChecks
  let F (k : ℕ) := walshSeededSweepRate k (b k) (R k) (N k) (setup k) (q k)
  have vDom := (((Dom.const p 768).mul kDom).add ((Dom.const p 2).mul bDom)).add (Dom.const p 52)
  have stDom := ((rDom.add nDom).add (Dom.const p 5)).mul vDom
  have locDom := (rDom.add (Dom.const p 2)).mul vDom
  have bankDom := (rDom.mul (((Dom.const p 384).mul kDom).add (Dom.const p 26))).add (Dom.const p 1)
  have seedDom := ((Dom.const p 384).mul kDom).add (Dom.const p 25)
  have prepDom := (Dom.const p 12).mul
    ((((Dom.const p 96).mul kDom).add (Dom.const p 4)).add (Dom.const p 2))
  have hdrDom := ((Dom.const p 2).mul kDom).add (Dom.const p 2)
  have pairDom := ((seedDom.add hdrDom).add bankDom).add (Dom.const p 1)
  have scanDom := (((((Dom.const p 16384).mul bDom).add (Dom.const p 12)).mul vDom).add (Dom.const p 1)).mul rDom
  have fourSt := (Dom.const p 4).mul stDom
  have fourLoc := (Dom.const p 4).mul locDom
  have rowsDom := (((fourSt.add fourLoc).add scanDom).add (Dom.const p 1)).mul nDom
  have FDom : Dom p F := (((((((((prepDom.add ((Dom.const p 2).mul pairDom)).add sDom).add rowsDom).add
    ((Dom.const p 16400).mul vDom)).add ((Dom.const p 8).mul stDom)).add fourLoc).add
    ((Dom.const p 2).mul qDom)).add bankDom).add seedDom).add (Dom.const p 1)
  let P (k : ℕ) := 4*(k+1)+(R k+N k)*(384*k+26)+8
  have PDom : Dom p P := (((Dom.const p 4).mul (kDom.add (Dom.const p 1))).add
    ((rDom.add nDom).mul (((Dom.const p 384).mul kDom).add (Dom.const p 26)))).add (Dom.const p 8)
  obtain ⟨f,K,hK⟩ := FDom.add ((Dom.const p 2).mul PDom)
  refine ⟨K,f,?_⟩
  intro a W k s _pos width x B cap
  let m := walshMomentLaneLength a W s
  let hdr := size ((WalshMomentPacket a W).header s)
  let y := walshForwardPerDegreePacketData (a := a) (W := W) s width x
  let inp := (tally k,packet (WalshMomentPacket a W) s x)
  let out := ((packet (WalshMomentPacket a W) s y).2,(WalshMomentPacket a W).header s)
  let bank := size (packedBank (fun j (c : Fin m) => asRecord width (x j c.val)))
  let S := walshSeededSweepBudget k m (b k) (R k) (N k) (setup k) (q k) bank
  let A1 := (m+1)*(F k)
  let A2 := (m+1)*(P k)
  have main : S.1 ≤ A1 ∧ S.2 ≤ A1 :=
    walshSeededSweepBudget_le k m (b k) (R k) (N k) (setup k) (q k) bank
      (walshMomentPackedBank_size (fun j (c : Fin m) => asRecord width (x j c.val))).le
  have rowsIn : size (packet (WalshMomentPacket a W) s x).2 = R k*(m*(384*k+24)+2)+1 := by
    simpa only [R, m] using
      walshMomentPacket_rows_size (a := a) (W := W) (N := walshShiftCount k) s _pos width x
  have rowsOut : size (packet (WalshMomentPacket a W) s y).2 = N k*(m*(384*k+24)+2)+1 := by
    simpa only [N, m] using
      walshMomentPacket_rows_size (a := a) (W := W) (N := walshRepairChecks k) s _pos width y
  have hpairIn : size (tally k,packet (WalshMomentPacket a W) s x) =
      size (tally k) + size (packet (WalshMomentPacket a W) s x) + 1 := rfl
  have hpairPkIn : size (packet (WalshMomentPacket a W) s x) =
      hdr + size (packet (WalshMomentPacket a W) s x).2 + 1 := rfl
  have hpairOut : size ((packet (WalshMomentPacket a W) s y).2,
      (WalshMomentPacket a W).header s) =
      size (packet (WalshMomentPacket a W) s y).2 +
        size ((WalshMomentPacket a W).header s) + 1 := rfl
  have inpEq : size inp = hdr + (2*k+1+(R k*(m*(384*k+24)+2)+1)+2) := by
    rw [show size inp = size (tally k) + size (packet (WalshMomentPacket a W) s x) + 1
        from hpairIn, hpairPkIn, rowsIn, size_tally, tally_length]
    ring
  have outEq : size out = hdr + (N k*(m*(384*k+24)+2)+2) := by
    rw [show size out = size (packet (WalshMomentPacket a W) s y).2 +
        size ((WalshMomentPacket a W).header s) + 1 from hpairOut]
    rw [rowsOut, show size ((WalshMomentPacket a W).header s) = hdr from rfl]
    ring
  have linear (r : ℕ) : r*(m*(384*k+24)+2) ≤ (m+1)*(r*(384*k+26)) := by
    have h0 : m*(384*k+24)+2 ≤ (m+1)*(384*k+26) := by
      have h1 : m*(384*k+26)+(384*k+26) = (m+1)*(384*k+26) := by
        rw [Nat.add_mul, Nat.one_mul]
      have h2 : m*(384*k+24)+2 ≤ m*(384*k+26)+(384*k+26) :=
        Nat.add_le_add (Nat.mul_le_mul_left m (by omega)) (by omega)
      exact h2.trans_eq h1
    exact (Nat.mul_le_mul_left r h0).trans_eq (by ac_rfl)
  have hP : A2 = (m+1)*(4*(k+1))+(m+1)*(R k*(384*k+26))+
      (m+1)*(N k*(384*k+26))+8*(m+1) := by
    simp only [A2, P]; ring
  have hbaseA : 4*(k+1) ≤ (m+1)*(4*(k+1)) := Nat.le_mul_of_pos_left _ (by omega)
  have hbase8 : 8 ≤ 8*(m+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hI : size inp ≤ hdr + A2 := by
    have hsmall : 2*k+1+(R k*(m*(384*k+24)+2)+1)+2 ≤
        (m+1)*(4*(k+1))+(m+1)*(R k*(384*k+26))+
          (m+1)*(N k*(384*k+26))+8*(m+1) := by
      have hR := linear (R k)
      omega
    rw [inpEq, hP]
    omega
  have hO : size out ≤ hdr + A2 := by
    have hsmall : N k*(m*(384*k+24)+2)+2 ≤
        (m+1)*(4*(k+1))+(m+1)*(R k*(384*k+26))+
          (m+1)*(N k*(384*k+26))+8*(m+1) := by
      have hN := linear (N k)
      omega
    rw [outEq, hP]
    omega
  have hA : A1 + 2*A2 ≤ K*(p k+1)^f*(m+1) := by
    have hm := Nat.mul_le_mul_left (m+1) (hK k)
    rw [show (m+1)*(F k+2*P k) = A1+2*A2 from by simp only [A1, A2]; ring] at hm
    exact hm.trans_eq (Nat.mul_comm (m+1) (K*(p k+1)^f))
  have h1 : size inp + S.1 + size out ≤ K*(p k+1)^f*(m+1)+2*hdr := by
    calc size inp + S.1 + size out ≤ (hdr+A2)+A1+(hdr+A2) :=
          Nat.add_le_add (Nat.add_le_add hI main.1) hO
      _ = (A1+2*A2)+2*hdr := by ring
      _ ≤ K*(p k+1)^f*(m+1)+2*hdr := Nat.add_le_add_right hA _
  have h2t : 2*(hdr+A2) ≤ (A1+2*A2)+2*hdr := by rw [Nat.mul_add]; omega
  have h2a : 2*size inp ≤ K*(p k+1)^f*(m+1)+2*hdr :=
    (Nat.mul_le_mul_left 2 hI).trans (h2t.trans (Nat.add_le_add_right hA _))
  have h2b : S.2 + hdr ≤ K*(p k+1)^f*(m+1)+2*hdr := by
    have h : S.2 + hdr ≤ A1 + hdr := Nat.add_le_add_right main.2 _
    have h' : A1 + hdr ≤ (A1+2*A2)+2*hdr := by omega
    exact h.trans (h'.trans (Nat.add_le_add_right hA _))
  have h2c : 2*size out ≤ K*(p k+1)^f*(m+1)+2*hdr :=
    (Nat.mul_le_mul_left 2 hO).trans (h2t.trans (Nat.add_le_add_right hA _))
  exact ⟨h1, max_le (max_le h2a h2b) h2c⟩


end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.walshPerDegreePacketData_readback
#print axioms AdaptiveTape.walshPerDegreePacketData_value
#print axioms AdaptiveTape.walshPerDegreePacketData_accuracy
#print axioms AdaptiveTape.walshPerDegreeForwardMoments_zero_bounded
#print axioms AdaptiveTape.walshPerDegreeForwardMomentPacket_bounded
#print axioms AdaptiveTape.walshPerDegreeForwardMomentPacketBudget_poly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
