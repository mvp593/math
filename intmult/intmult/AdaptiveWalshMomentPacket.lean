/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentSeed
import AdaptiveWalshSpectralCompile
import OAI.Computability.NearSquareRoot.PhysicalWalshNodeIO

/-! Bridge the packed slice convention of the moment sweeps to the pinned
recursive conversion packet. The full physical lane includes both spectator
ranges; the adapter does not take just the active prefix. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode PhysicalWalshContext
open private markSlice from AdaptiveWalshMomentFold
open private packedBank momentRow from AdaptiveWalshMomentSweep

abbrev WalshMomentPacketHeader := PhysicalWalshGrid.Header × Header.Wire

abbrev WalshMomentPacket (a W : ℕ) :=
  routeLayout (coords a W) Shape.w (Header.wire (a+1))

/-- The number of records in a lane preserves both outer and inner spectators. -/
def walshMomentLaneLength (a W : ℕ) (s : Shape) := groups W s * PhysicalWalshNode.inner (a+1) s

private theorem mark_cast {u v : ℕ} (h : u = v) (x : Dusk.Grain u) :
    Dusk.mark (cast (congrArg Dusk.Grain h) x) = Dusk.mark x := by
  subst v; rfl

/-- The stored lanes in the compiler packet are exactly the slice bank used
by the moment sweeps, provided the shape uses the fixed-point width. -/
theorem walshMomentPacket_bank {a W N k : ℕ} (s : Shape)
    (pos : 0 < s.level) (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) :
    (packet (WalshMomentPacket a W) s x).2 =
      packedBank (fun j (c : Fin (walshMomentLaneLength a W s)) =>
        (cast (congrArg Dusk.Grain width) (x j c.val) : FixedPoint.Record k)) := by
  unfold packet packedBank
  apply congrArg List.ofFn
  funext j
  change ((coords a W).rows s).map (fun z => Dusk.mark (x j z)) = _
  rw [coords_range a W s pos]
  apply List.ext_getElem
  · simp [markSlice,walshMomentLaneLength]
  · intro c hm hn
    simp only [markSlice,List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact (mark_cast width _).symm

/-- Use the compiler's lane extent and width rulers to initialize the moment
sweep, parking the original conversion header for the return path. -/
def walshMomentPacketPrep (p : Tally × (WalshMomentPacketHeader × List WalshMomentSlice)) :=
  ((p.2.1.1.1,(p.1,p.2.2)),p.2.1)

theorem walshMomentPacketPrep_easy : Easy walshMomentPacketPrep := by
  unfold walshMomentPacketPrep
  fun_prop

/-- Reheader the output slices without reading or changing a record. -/
def walshMomentPacketRestore (p : List WalshMomentSlice × WalshMomentPacketHeader) := p.swap

theorem walshMomentPacketRestore_easy : Easy walshMomentPacketRestore := Easy.exchange

theorem walshMomentPacketPrep_eq {a W N k : ℕ} (s : Shape)
    (pos : 0 < s.level) (width : s.w = FixedPoint.componentBits k) (x : Fin N → Data s) :
    walshMomentPacketPrep (tally k,packet (WalshMomentPacket a W) s x) =
      (((tally (walshMomentLaneLength a W s),tally (FixedPoint.componentBits k+1)),
        (tally k,packedBank (fun j (c : Fin (walshMomentLaneLength a W s)) =>
          (cast (congrArg Dusk.Grain width) (x j c.val) : FixedPoint.Record k)))), (WalshMomentPacket a W).header s) := by
  have rows : ((coords a W).rows s).length = walshMomentLaneLength a W s := by
    rw [coords_range a W s pos,List.length_range]; rfl
  have bank := walshMomentPacket_bank (a := a) (W := W) s pos width x
  unfold walshMomentPacketPrep
  change (((tally ((coords a W).rows s).length,tally (s.w+1)),
    (tally k,(packet (WalshMomentPacket a W) s x).2)),(WalshMomentPacket a W).header s) = _
  rw [rows,bank]
  exact congrArg (fun w => (((tally (walshMomentLaneLength a W s),tally (w+1)),
    (tally k,packedBank (fun j (c : Fin (walshMomentLaneLength a W s)) =>
      (cast (congrArg Dusk.Grain width) (x j c.val) : FixedPoint.Record k)))),
    (WalshMomentPacket a W).header s)) width

/-- Install a slice sweep on the conversion packet ABI. The same wrapper
works in either direction. Prep reads the live lane extent, and the original
header is restored after the sweep even when the number of lanes changes. -/
theorem walshMomentPacketSweep_bounded {I : Type} {a W : ℕ} (N O k : I → ℕ) (s : I → Shape)
    (pos : ∀ i, 0 < (s i).level) (width : ∀ i, (s i).w = FixedPoint.componentBits (k i))
    (x : (i : I) → Fin (N i) → Data (s i)) (y : (i : I) → Fin (O i) → Data (s i))
    (T S : I → ℕ)
    (sweep : BoundedTask T S
      (fun i => send ((tally (walshMomentLaneLength a W (s i)),tally (FixedPoint.componentBits (k i)+1)),
        (tally (k i),packedBank (fun j (c : Fin (walshMomentLaneLength a W (s i))) =>
          (cast (congrArg Dusk.Grain (width i)) (x i j c.val) : FixedPoint.Record (k i))))))
      (fun i => send (packedBank (fun j (c : Fin (walshMomentLaneLength a W (s i))) =>
        (cast (congrArg Dusk.Grain (width i)) (y i j c.val) : FixedPoint.Record (k i)))))) :
    let h (i : I) := (WalshMomentPacket a W).header (s i)
    let inp (i : I) := (tally (k i),packet (WalshMomentPacket a W) (s i) (x i))
    let out (i : I) := ((packet (WalshMomentPacket a W) (s i) (y i)).2,h i)
    BoundedTask (fun i => size (inp i) + T i + size (out i))
      (fun i => max (max (2*size (inp i)) (S i+size (h i))) (2*size (out i)))
      (fun i => send (inp i)) (fun i => send (packet (WalshMomentPacket a W) (s i) (y i))) := by
  intro h inp out
  have start := BoundedTask.of_time (walshMomentPacketPrep_easy.on inp)
  have finish := BoundedTask.of_time (walshMomentPacketRestore_easy.on out)
  have stage : BoundedTask T (fun i => S i+size (h i))
      (fun i => send (walshMomentPacketPrep (inp i))) (fun i => send (out i)) := by
    refine (sweep.left (fun i => send (h i))).conform (fun _ => rfl) (fun _ => rfl) ?_ ?_
    · intro i
      unfold inp
      rw [walshMomentPacketPrep_eq (s i) (pos i) (width i) (x i)]; rfl
    · intro i
      unfold out
      rw [walshMomentPacket_bank (s i) (pos i) (width i) (y i)]
      rfl
  exact ((start.compose stage).compose finish).conform (fun _ => rfl)
    (fun i => by simp only [Nat.two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)

private def asRecord {s : Shape} {k : ℕ} (h : s.w = FixedPoint.componentBits k)
    (x : Dusk.Grain s.w) : FixedPoint.Record k := cast (congrArg Dusk.Grain h) x

private def fromRecord {s : Shape} {k : ℕ} (h : s.w = FixedPoint.componentBits k)
    (x : FixedPoint.Record k) : Dusk.Grain s.w := cast (congrArg Dusk.Grain h.symm) x

@[simp] private theorem record_roundtrip {s : Shape} {k : ℕ} (h : s.w = FixedPoint.componentBits k)
    (x : FixedPoint.Record k) : asRecord h (fromRecord h x) = x := by
  unfold asRecord fromRecord
  have eq := congrArg Dusk.Grain h
  change cast eq (cast eq.symm x) = x
  exact cast_cast _ _ _

/-- Records emitted by the live forward sweep, extended by zero outside the
stored lane extent. The extension is used by the total-array node model. -/
def walshForwardMomentPacketData {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (l : Fin (walshRepairChecks k)) (c : ℕ) : Dusk.Grain s.w :=
  let m := walshMomentLaneLength a W s
  fromRecord width (if hc : c < m then
    momentRow (fun j => walshMomentWeight (tally l.val,walshPackedRowTag k j))
      (fun j (d : Fin m) => asRecord width (x j d.val)) (fun _ => 0) ⟨c,hc⟩ else 0)

/-- Time and cells of the forward sweep including both packet rearrangements. -/
def walshForwardMomentPacketBudget {a W k : ℕ} (s : Shape)
    (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (C d D e : ℕ) : ℕ × ℕ :=
  let L := WalshMomentPacket a W
  let m := walshMomentLaneLength a W s
  let z := fun j (c : Fin m) => asRecord width (x j c.val)
  let y := walshForwardMomentPacketData (a := a) (W := W) s width x
  let B := walshSeededSweepBudget k m (D*(walshWireScale k+1)^e)
    (walshShiftCount k) (walshRepairChecks k) (C*(walshWireScale k+1)^d)
    (size (walshGeneratedMomentWeights k)) (size (packedBank z))
  let inp := (tally k,packet L s x)
  let out := ((packet L s y).2,L.header s)
  (size inp+B.1+size out,max (max (2*size inp) (B.2+size (L.header s))) (2*size out))

/-- The exact serialized size of a rectangular moment bank. -/
theorem walshMomentPacket_rows_size {a W N k : ℕ} (s : Shape)
    (pos : 0 < s.level) (width : s.w = FixedPoint.componentBits k)
    (x : Fin N → Data s) :
    size (packet (WalshMomentPacket a W) s x).2 =
      N*(walshMomentLaneLength a W s*(384*k+24)+2)+1 := by
  rw [walshMomentPacket_bank s pos width x, walshMomentPackedBank_size]

set_option maxHeartbeats 1000000 in
/-- Apart from the parked compiler header, the forward packet budget is
linear in the lane extent with a coefficient polynomial in the width scale. -/
theorem walshForwardMomentPacketBudget_poly (C d D e : ℕ) :
    ∃ K f : ℕ, ∀ (a W k : ℕ) (s : Shape) (pos : 0 < s.level)
      (width : s.w = FixedPoint.componentBits k) (x : Fin (walshShiftCount k) → Data s),
      let B := walshForwardMomentPacketBudget (a := a) (W := W) s width x C d D e
      let cap := K*(walshWireScale k+1)^f*(walshMomentLaneLength a W s+1) +
        2*size ((WalshMomentPacket a W).header s)
      B.1 ≤ cap ∧ B.2 ≤ cap := by
  let p := walshWireScale
  let b (k : ℕ) := D*(p k+1)^e
  let setup (k : ℕ) := C*(p k+1)^d
  let q (k : ℕ) := size (walshGeneratedMomentWeights k)
  have kDom : Dom p id := (Dom.base p).mono (by intro k; simp [p, walshWireScale])
  have rDom : Dom p walshShiftCount := (Dom.base p).mono (fun k =>
    (MultiplierWorkDraft.walshShiftCount_le_batch k).trans (Nat.le_add_right ..))
  have nDom : Dom p walshRepairChecks := rDom.mono (fun k => Nat.div_le_self ..)
  have bDom : Dom p b := ⟨e,D,fun _ => le_rfl⟩
  have sDom : Dom p setup := ⟨d,C,fun _ => le_rfl⟩
  have qDom : Dom p q := walshGeneratedMomentWeights_task.length (by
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
  intro a W k s pos width x B cap
  let m := walshMomentLaneLength a W s
  let hdr := size ((WalshMomentPacket a W).header s)
  let y := walshForwardMomentPacketData (a := a) (W := W) s width x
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
      walshMomentPacket_rows_size (a := a) (W := W) (N := walshShiftCount k) s pos width x
  have rowsOut : size (packet (WalshMomentPacket a W) s y).2 = N k*(m*(384*k+24)+2)+1 := by
    simpa only [N, m] using
      walshMomentPacket_rows_size (a := a) (W := W) (N := walshRepairChecks k) s pos width y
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

/-- Ready-to-link forward sweep on the exact recursive packet format. It
produces one lane per moment, retaining the compiler's full lane extent. -/
theorem walshForwardMomentPacket_bounded {I : Type} {a W : ℕ} (k : I → ℕ) (s : I → Shape)
    (pos : ∀ i, 0 < (s i).level) (width : ∀ i, (s i).w = FixedPoint.componentBits (k i))
    (x : (i : I) → Fin (walshShiftCount (k i)) → Data (s i)) :
    ∃ C d D e : ℕ,
      let L := WalshMomentPacket a W
      let B (i : I) := walshForwardMomentPacketBudget (a := a) (W := W) (s i) (width i) (x i) C d D e
      BoundedTask (fun i => (B i).1) (fun i => (B i).2)
        (fun i => send (tally (k i),packet L (s i) (x i)))
        (fun i => send (packet L (s i)
          (walshForwardMomentPacketData (a := a) (W := W) (s i) (width i) (x i)))) := by
  let m (i : I) := walshMomentLaneLength a W (s i)
  let z (i : I) j (c : Fin (m i)) := asRecord (width i) (x i j c.val)
  let y (i : I) := walshForwardMomentPacketData (a := a) (W := W) (s i) (width i) (x i)
  obtain ⟨C,d,D,e,run⟩ := walshForwardMoments_zero_bounded k m z
  have same (i : I) (l : Fin (walshRepairChecks (k i))) (c : Fin (m i)) :
      asRecord (width i) (y i l c.val) = momentRow
        (fun j => walshMomentWeight (tally l.val,walshPackedRowTag (k i) j)) (z i) (fun _ => 0) c := by
    have hc : c.val < walshMomentLaneLength a W (s i) := c.isLt
    simp only [y,walshForwardMomentPacketData,dite_eq_left hc,record_roundtrip]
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
  exact ⟨C,d,D,e,walshMomentPacketSweep_bounded _ _ k s pos width x y _ _ adapted⟩

/-- The transpose lift returns a lane per shift in the same packet format.
The input is the actual bank of inverse-converted moments. -/
theorem walshLiftMomentPacket_bounded {I : Type} {a W : ℕ} (k : I → ℕ) (s : I → Shape)
    (pos : ∀ i, 0 < (s i).level) (width : ∀ i, (s i).w = FixedPoint.componentBits (k i))
    (x : (i : I) → Fin (walshRepairChecks (k i)) → Data (s i)) :
    let m (i : I) := walshMomentLaneLength a W (s i)
    let z (i : I) j (c : Fin (m i)) := asRecord (width i) (x i j c.val)
    let y (i : I) (l : Fin (walshShiftCount (k i))) (c : ℕ) :=
      fromRecord (width i) (if hc : c < m i then
        momentRow (fun j => walshMomentWeight (tally j.val,walshPackedRowTag (k i) l))
          (z i) (fun _ => 0) ⟨c,hc⟩ else 0)
    ∃ T S : I → ℕ, BoundedTask T S
      (fun i => send (tally (k i),packet (WalshMomentPacket a W) (s i) (x i)))
      (fun i => send (packet (WalshMomentPacket a W) (s i) (y i))) := by
  intro m z y
  obtain ⟨T,S,run⟩ := walshLiftMoments_zero_bounded k m z
  have same (i : I) (l : Fin (walshShiftCount (k i))) (c : Fin (m i)) :
      asRecord (width i) (y i l c.val) = momentRow
        (fun j => walshMomentWeight (tally j.val,walshPackedRowTag (k i) l)) (z i) (fun _ => 0) c := by
    simp only [y,dite_eq_left c.isLt,record_roundtrip]
  have adapted := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => show _ = send (packedBank (fun l c => asRecord (width i) (y i l c.val))) from by
      unfold packedBank markSlice
      apply congrArg send
      apply congrArg List.ofFn
      funext l
      apply congrArg List.ofFn
      funext c
      exact congrArg Dusk.mark (same i l c).symm)
  exact ⟨_,_,walshMomentPacketSweep_bounded _ _ k s pos width x y T S adapted⟩

end AdaptiveTape

#print axioms AdaptiveTape.walshLiftMomentPacket_bounded
#print axioms AdaptiveTape.walshForwardMomentPacket_bounded
#print axioms AdaptiveTape.walshMomentPacketSweep_bounded
#print axioms AdaptiveTape.walshMomentPacketPrep_eq
#print axioms AdaptiveTape.walshMomentPacket_bank
#print axioms AdaptiveTape.walshForwardMomentPacketBudget_poly
#print axioms AdaptiveTape.walshMomentPacket_rows_size
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
