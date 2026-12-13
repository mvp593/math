/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFrame
import AdaptiveNativeFrameLedger
import AdaptiveNativePacketStep

/-! The sharp reserve certificates for the actual native frame's recursive calls. -/

namespace AdaptiveTape.InterchangeNativeFrame.NativeFrame

open OAI.Computability.NearSquareRoot
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeStepLedger

noncomputable section

variable (F : NativeFrame)

theorem reserve_eq_frameReserve (i : WidePacket F.cutoff) :
    F.base.reserve i = NativeLedger.frameReserve F.parameter i.1.n := by
  exact OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_eq_hammingReserve
    F.parameter i.1.n

/-- The bank consumed by the reserve pass retains the width and the volume of
its input, but contains the records in their post-main order. -/
theorem reserveParent_volume (i : WidePacket F.cutoff) :
    packetVolume (mainRestored F.parameter i.1 (F.geometry.fragment i)
      (F.base.reserve i) (F.geometry.fits i)) = packetVolume i.1 := rfl

/-- Every actual reserve child contracts by the full slot arity. -/
theorem compiled_reserve_contract (i : WidePacket F.cutoff) :
    ∀ q ∈ reserveCalls F.base i,
      q.n * interchangeArity F.parameter i.1.n ≤ i.1.n := by
  intro q hq
  rw [reserveCalls_eq_nativeLedger F.base i (F.reserve_eq_frameReserve i)] at hq
  exact NativeLedger.reserveCalls_contract (parameter := F.parameter)
    (q := mainRestored F.parameter i.1 (F.geometry.fragment i) (F.base.reserve i)
      (F.geometry.fits i)) (F.geometry.fits i) hq

/-- The actual reserve list satisfies the sharp sum bound measured against the
original packet volume. -/
theorem compiled_reserve_volume_sum (i : WidePacket F.cutoff) (wordDeg : ℕ) :
    ((reserveCalls F.base i).map (fun q => (packetVolume q : ℝ))).sum ≤
      ((2 * (NativeLedger.scheduleVolumeConst : ℝ)) * (2 + packetLogWidth i.1) ^ wordDeg *
        NativeLedger.frameTheta F.parameter i.1.n) * (packetVolume i.1 : ℝ) := by
  rw [reserveCalls_eq_nativeLedger F.base i (F.reserve_eq_frameReserve i)]
  exact NativeLedger.reserve_volume_sum_of_geometry F.parameter rfl (F.reserveParent_volume i)
    (F.geometry.fragment i) (F.geometry.fits i) wordDeg

/-- In the zero-fragment layout the number of direct exchanges, including one
unit of overhead, is polynomial in the main arity. This uses the slot
remainder bound, not a comparison of the arity to the sharp recursive charge. -/
theorem zeroFragment_edge_poly (parameter n : ℕ) :
    n - NativeLedger.slotTail parameter n 0 + 1 ≤
      17 * (2 + interchangeArity parameter n) ^ 2301 := by
  let m := interchangeArity parameter n
  let A := (2 + m) ^ 2301
  have hreserve : NativeLedger.frameReserve parameter n ≤ 8 * A := by
    have heq : OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve parameter n =
        NativeLedger.frameReserve parameter n :=
      OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_eq_hammingReserve parameter n
    rw [← heq]
    exact OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_poly_arity parameter n
  have hm : m ≤ A := by
    have hpow : (2 + m) ^ 1 ≤ (2 + m) ^ 2301 :=
      Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at hpow
    exact (Nat.le_add_left m 2).trans hpow
  have hcut := NativeLedger.zero_fragment_edge_count_lt parameter n
  change n - NativeLedger.slotTail parameter n 0 <
    NativeLedger.frameReserve parameter n + m + NativeLedger.frameReserve parameter n at hcut
  change _ ≤ 17 * A
  omega

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.NearSquareRoot.InterchangeROMBinary (Packet)

/-- Count the actual serialized child headers, including list delimiters, of a
physical cut schedule. This applies to recursive reserve and direct edge cuts. -/
theorem cutHeaderForest_le (p : Packet) (cuts : List (Cut p.n)) :
    (Task.forest (fun s : Slice => s.child.description) (Cut.schedule p cuts).1).count ≤
      cuts.length * (NativeLedger.scheduleVolumeConst * (packetVolume p+1)) + 1 := by
  let ss := (Cut.schedule p cuts).1
  let cap := NativeLedger.scheduleVolumeConst * (packetVolume p+1)
  have ln : ss.length = cuts.length := by
    simpa only [ss, List.length_map] using NativeLedger.schedule_length cuts
  have bound (s : Slice) (hs : s ∈ ss) : s.child.description.count + 1 ≤ cap := by
    have v := NativeLedger.schedule_volume_le (p := p) cuts (List.mem_map_of_mem (f := Slice.child) hs)
    exact (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans v
  have run (xs : List Slice) (h : ∀ s ∈ xs, s.child.description.count + 1 ≤ cap) :
      (Task.forest (fun s : Slice => s.child.description) xs).count ≤ xs.length*cap + 1 := by
    induction xs with
    | nil => simp [Tree.count]
    | cons s ss ih =>
      have a := h s (by simp)
      have b := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
      simp only [Task.forest_cons, Tree.count, List.length_cons, Nat.succ_mul]
      omega
  rw [← ln]
  exact run ss bound

/-- Reserve-header serialization is charged to ordinary work independently of
recursive child execution. -/
theorem zeroFragment_reserveForest_le (parameter : ℕ) (p : Packet) :
    (Task.forest (fun s : Slice => s.child.description)
      (Cut.schedule p (NativeLedger.reserveCutList parameter p 0 (Nat.zero_le _))).1).count ≤
    (16 * (2 + interchangeArity parameter p.n)^2301) *
      (NativeLedger.scheduleVolumeConst * (packetVolume p+1)) + 1 := by
  let cuts := NativeLedger.reserveCutList parameter p 0 (Nat.zero_le _)
  have hr : cuts.length = 2*NativeLedger.frameReserve parameter p.n := by
    unfold cuts NativeLedger.reserveCutList
    rw [Cut.reserveCuts_length]
  have r : cuts.length ≤ 16*(2 + interchangeArity parameter p.n)^2301 := by
    have eq : OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve parameter p.n =
        NativeLedger.frameReserve parameter p.n :=
      OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_eq_hammingReserve _ _
    rw [hr, ← eq]
    have h := OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_poly_arity parameter p.n
    change _ ≤ 8*(2+interchangeArity parameter p.n)^2301 at h
    omega
  exact (cutHeaderForest_le p cuts).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ r) 1)

/-- The direct-edge header forest also has a polynomial arity factor, without
counting its width-one exchanges as recursive calls. -/
theorem zeroFragment_edgeForest_le (parameter : ℕ) (p : Packet) :
    (Task.forest (fun s : Slice => s.child.description)
      (Cut.schedule p (NativeLedger.edgeCutList parameter p 0 (Nat.zero_le _))).1).count ≤
    (17 * (2 + interchangeArity parameter p.n)^2301) *
      (NativeLedger.scheduleVolumeConst * (packetVolume p+1)) + 1 := by
  let cuts := NativeLedger.edgeCutList parameter p 0 (Nat.zero_le _)
  have he : cuts.length = p.n - NativeLedger.slotTail parameter p.n 0 := by
    unfold cuts NativeLedger.edgeCutList
    rw [Cut.edgeCuts_length, Nat.zero_add]
  have e : cuts.length ≤ 17*(2 + interchangeArity parameter p.n)^2301 := by
    rw [he]
    exact (Nat.le_succ _).trans (zeroFragment_edge_poly parameter p.n)
  exact (cutHeaderForest_le p cuts).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ e) 1)

set_option maxHeartbeats 1500000 in
/-- Joint serialization allowance for the actual reserve schedule and the
subsequent direct-edge schedule, measured against the pre-reserve packet. -/
theorem zeroFragment_postMainForests_le (parameter : ℕ) (p : Packet) :
    let reserve := NativeLedger.reserveCutList parameter p 0 (Nat.zero_le _)
    let after := (Cut.schedule p reserve).2
    let edges := NativeLedger.edgeCutList parameter after 0 (Nat.zero_le _)
    let H := (Task.forest (fun s : Slice => s.child.description) (Cut.schedule p reserve).1).count
    let J := (Task.forest (fun s : Slice => s.child.description) (Cut.schedule after edges).1).count
    H + J ≤ (33 * (2 + interchangeArity parameter p.n)^2301) *
      (NativeLedger.scheduleVolumeConst * (packetVolume p+1)) + 2 := by
  intro reserve after edges H J
  let A := (2 + interchangeArity parameter p.n)^2301
  let V := NativeLedger.scheduleVolumeConst * (packetVolume p+1)
  have nw : after.n = p.n := (Cut.schedule_result_geometry p reserve).1
  have nv : packetVolume after = packetVolume p := Cut.schedule_result_volume p reserve
  have h : H ≤ (16*A)*V+1 := zeroFragment_reserveForest_le parameter p
  have j := zeroFragment_edgeForest_le parameter after
  have pair : (after.n, packetVolume after) = (p.n, packetVolume p) := Prod.ext nw nv
  have eq := congrArg (fun (x : ℕ × ℕ) => (17*(2+interchangeArity parameter x.1)^2301) *
      (NativeLedger.scheduleVolumeConst * (x.2+1)) + 1) pair
  have j' : J ≤ (17*A)*V+1 := j.trans_eq eq
  have sumEq (a v : ℕ) : (16*a)*v+1 + ((17*a)*v+1) = (33*a)*v+2 := by ring
  exact (Nat.add_le_add h j').trans_eq (sumEq A V)

/-- Uniform ordinary cost of the actual post-main stage. The leading fragment
is charged as ordinary work, not as recursive calls. -/
theorem fragment_postMain_cost (F : NativeFrame) :
    ∃ C : ℕ, ∀ i : WidePacket F.cutoff,
      let st := postMainStage F.base
      max (st.work i) (max (st.cells i) (st.stack i)) ≤
        C * (((2 + interchangeArity F.parameter i.val.n)^2301 + F.geometry.fragment i) *
          packetVolume i.val) := by
  obtain ⟨u,v,hu,hv,C,hC⟩ := postMainStage_cost F.base
  obtain ⟨U,hU⟩ := dom_description_le_volume (p := fun i : WidePacket F.cutoff => i.val) hu
  obtain ⟨V,hV⟩ := dom_description_le_volume (p := fun i : WidePacket F.cutoff => i.val) hv
  have hg : Dom (fun i : WidePacket F.cutoff => i.val.description.count)
      (fun i => (F.base.regime.header i).count) := F.base.regime.gauge
  obtain ⟨D,hD⟩ := dom_description_le_volume hg
  refine ⟨C*(U+V+D+67), fun i => ?_⟩
  let P := packetVolume i.val
  let m := interchangeArity F.parameter i.val.n
  let A := (2+m)^2301
  have r : F.base.reserve i ≤ 8*A :=
    OAI.Computability.NearSquareRoot.AdaptiveTape.stageReserve_poly_arity _ _
  have hm : m ≤ A := by
    have hpow : (2+m)^1 ≤ (2+m)^2301 := Nat.pow_le_pow_right (by omega) (by decide)
    rw [pow_one] at hpow
    exact (Nat.le_add_left _ _).trans hpow
  have e : postMainEdgeCount F.base i + 1 ≤ F.geometry.fragment i + 17*A := by
    have rem := NativeLedger.tail_remainder_lt (parameter := F.parameter) (F.geometry.fits i)
    simp only [NativeLedger.slotTail, NativeLedger.slotCount, NativeLedger.slotWidth,
      NativeLedger.frameArity] at rem
    change i.val.n - (F.geometry.fragment i +
      (NativeLedger.frameReserve F.parameter i.val.n + m + NativeLedger.frameReserve F.parameter i.val.n) *
       slotWidth i.val.n (F.geometry.fragment i) (NativeLedger.frameReserve F.parameter i.val.n) m) < _ at rem
    rw [← F.reserve_eq_frameReserve i] at rem
    change _ < F.base.reserve i + m + F.base.reserve i at rem
    change F.geometry.fragment i + (i.val.n - (F.geometry.fragment i +
      (F.base.reserve i + m + F.base.reserve i) *
       slotWidth i.val.n (F.geometry.fragment i) (F.base.reserve i) m)) + 1 ≤ _
    omega
  let B := A + F.geometry.fragment i
  have count : 2*F.base.reserve i + postMainEdgeCount F.base i + 1 ≤ 33*B := by
    dsimp only [B]
    rw [Nat.mul_add]
    omega
  have pos : 0 < B := (Nat.pow_pos (by omega) : 0 < A).trans_le (Nat.le_add_right ..)
  have vol : P+1 ≤ 2*P := packetVolume_add_one_le i.val
  have cost := Nat.mul_le_mul count vol
  have eq (a p : ℕ) : (33*a)*(2*p) = 66*(a*p) := by ring
  rw [eq] at cost
  have ap : P ≤ B*P := Nat.le_mul_of_pos_left _ pos
  have one : 1 ≤ P := by omega
  have pay : u i + v i + (F.base.regime.header i).count +
      (2*F.base.reserve i + postMainEdgeCount F.base i + 1)*(P+1) + 1 ≤
        (U+V+D+67)*(B*P) := by
    have a := (hU i).trans (Nat.mul_le_mul_left U ap)
    have b := (hV i).trans (Nat.mul_le_mul_left V ap)
    have c := (hD i).trans (Nat.mul_le_mul_left D ap)
    have er (x y z a : ℕ) : (x+y+z+67)*a = x*a+y*a+z*a+67*a := by ring
    rw [er]
    omega
  exact (hC i).trans ((Nat.mul_le_mul_left C pay).trans_eq (Nat.mul_assoc ..).symm)

open OAI.Computability.NearSquareRoot.AdaptivePacketNative in
open private payload_count from AdaptivePacketNative in
private theorem nativePayload_le (p : Packet) :
    (AdaptivePacketNative.payload p).count ≤ 4*(packetVolume p+1) := payload_count p

/-- Header generation and slot selection have uniform linear overhead. -/
theorem nativeEntry_localCost (F : NativeFrame) :
    ∃ C : ℕ, ∀ i : WidePacket F.cutoff,
      let st := FrameStage.onLeftTask (b := fun j : WidePacket F.cutoff => AdaptivePacketNative.payload j.1)
        F.base.prepareHeader
      st.localCost i + (slotViewStage F.base).localCost i + (F.base.regime.header i).count ≤
        C * packetVolume i.val := by
  obtain ⟨setup, hd, C, hC⟩ := slotViewStage_localCost F.base
  obtain ⟨D, hD⟩ := dom_description_le_volume (p := fun i : WidePacket F.cutoff => i.val) hd
  obtain ⟨A, hA⟩ := FrameStage.onLeftTask_localCost
    (b := fun j : WidePacket F.cutoff => AdaptivePacketNative.payload j.1) F.base.prepareHeader
  obtain ⟨B, hB⟩ := stageHeaderCost_le_volume F.cutoff F.parameter F.geometry.fragment F.geometry.realizes
  obtain ⟨H, hH⟩ := dom_description_le_volume (p := fun i : WidePacket F.cutoff => i.val)
    F.base.regime.gauge
  refine ⟨A*(2*B+1)+C*(D+9)+2*H+16, fun i => ?_⟩
  let P := packetVolume i.val
  let data := (AdaptivePacketNative.payload i.val).count
  have hp : P+1 ≤ 2*P := packetVolume_add_one_le i.val
  have pos : 1 ≤ P := by omega
  have sy := (nativePayload_le i.val).trans (Nat.mul_le_mul_left 4 hp)
  have sy' : data ≤ 8*P := by rw [← Nat.mul_assoc] at sy; exact sy
  have s : setup i ≤ D*P := hD i
  have h : (F.base.regime.header i).count ≤ H*P := hH i
  have t : stageHeaderCost F.cutoff F.parameter F.geometry.fragment F.geometry.realizes i ≤ B*P := hB i
  have desc : i.val.description.count ≤ P := Nat.le_add_left _ _
  have one := hA i
  change _ ≤ A*(stageHeaderCost F.cutoff F.parameter F.geometry.fragment F.geometry.realizes i +
    stageHeaderCost F.cutoff F.parameter F.geometry.fragment F.geometry.realizes i + 1) +
    i.val.description.count + (F.base.regime.header i).count + data + 7 at one
  have two := hC i
  change _ ≤ C*(setup i+data+1) at two
  have aa : stageHeaderCost F.cutoff F.parameter F.geometry.fragment F.geometry.realizes i +
      stageHeaderCost F.cutoff F.parameter F.geometry.fragment F.geometry.realizes i + 1 ≤ (2*B+1)*P := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc]
    omega
  have cc : setup i+data+1 ≤ (D+9)*P := by
    rw [Nat.add_mul D 9 P]
    omega
  refine (Nat.add_le_add_right (Nat.add_le_add one two) _).trans ?_
  have al := Nat.mul_le_mul_left A aa
  have cl := Nat.mul_le_mul_left C cc
  have eq (p a c b d h : ℕ) : (a*(2*b+1)+c*(d+9)+2*h+16)*p =
      a*((2*b+1)*p)+c*((d+9)*p)+2*(h*p)+16*p := by ring
  change _ ≤ (A*(2*B+1)+C*(D+9)+2*H+16)*P
  rw [eq P]
  omega

/-- All non-main work of the actual compiled frame is paid by parent volume
 times the post-main arity polynomial. -/
theorem fragment_compiled_localCost (F : NativeFrame) :
    ∃ C : ℕ, ∀ i : WidePacket F.cutoff,
      max (F.compiled.work i.val) (max (F.compiled.cells i.val) (F.compiled.stack i.val)) ≤
        (mainSlotStage F.base).localCost i +
          C * (((2+interchangeArity F.parameter i.val.n)^2301 + F.geometry.fragment i) *
            packetVolume i.val) := by
  obtain ⟨E,hE⟩ := nativeEntry_localCost F
  obtain ⟨R,hR⟩ := F.fragment_postMain_cost
  obtain ⟨B,hB⟩ := Slice.childVolume
  refine ⟨87*E+R+10*B+28, fun i => ?_⟩
  let P := packetVolume i.val
  let a := (2+interchangeArity F.parameter i.val.n)^2301 + F.geometry.fragment i
  let h := (F.base.regime.header i).count
  let x := (AdaptivePacketNative.input (F.geometry.slot i).child).count
  let y := (AdaptivePacketNative.payload (mainRestored F.parameter i.val (F.geometry.fragment i)
    (F.base.reserve i) (F.geometry.fits i))).count
  have v := packetVolume_add_one_le i.val
  have hp : 1 ≤ P := by change P+1 ≤ 2*P at v; omega
  have ap : P ≤ a*P := Nat.le_mul_of_pos_left _
    (Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) (Nat.le_add_right _ _))
  have sx : x ≤ 10*(B*P) := by
    let q := (F.geometry.slot i).child
    have ch : packetVolume q+1 ≤ B*(P+1) := hB (F.geometry.slot i)
    have ch' := ch.trans (Nat.mul_le_mul_left B (show P+1 ≤ 2*P from v))
    have eq : B*(2*P) = 2*(B*P) := by ac_rfl
    rw [eq] at ch'
    have z := nativePayload_le q
    have desc : q.description.count ≤ packetVolume q := Nat.le_add_left _ _
    change q.description.count + (AdaptivePacketNative.payload q).count + 1 ≤ _
    omega
  have sx' := sx.trans (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_left B ap))
  have yr := nativePayload_le (mainRestored F.parameter i.val (F.geometry.fragment i)
    (F.base.reserve i) (F.geometry.fits i))
  rw [F.reserveParent_volume i] at yr
  have sy : y ≤ 8*P := by
    refine yr.trans ?_
    rw [show 8*P = 4*(2*P) by rw [← Nat.mul_assoc]]
    exact Nat.mul_le_mul_left _ v
  have comp := compileWideFrame_localCost F.base i
  have park := FrameStage.withParkedHeader_localCost (mainSlotStage F.base) i
  have entry := hE i
  have post := hR i
  dsimp only at comp entry post
  let st := FrameStage.onLeftTask (b := fun j : WidePacket F.cutoff => AdaptivePacketNative.payload j.1)
    F.base.prepareHeader
  change st.localCost i + (slotViewStage F.base).localCost i + h ≤ E*P at entry
  have entry' := Nat.mul_le_mul_left 87 entry
  have eq (e r b n : ℕ) : (87*e+r+10*b+28)*n = 87*(e*n)+r*n+10*(b*n)+28*n := by ring
  change max _ _ ≤ _ + (87*E+R+10*B+28)*(a*P)
  rw [eq]
  change (FrameStage.withParkedHeader (mainSlotStage F.base)).localCost i ≤
    (mainSlotStage F.base).localCost i + 87*h + x + y + 14 at park
  change (postMainStage F.base).localCost i ≤ R*(a*P) at post
  have pc : 87*(E*P) ≤ 87*(E*(a*P)) := Nat.mul_le_mul_left 87 (Nat.mul_le_mul_left E ap)
  rw [Nat.mul_add, Nat.mul_add] at entry'
  refine comp.trans ?_
  change st.localCost i + (slotViewStage F.base).localCost i +
    (FrameStage.withParkedHeader (mainSlotStage F.base)).localCost i +
    (postMainStage F.base).localCost i + 6 ≤ _
  omega

def emittedMainCalls (F : NativeFrame) (i : WidePacket F.cutoff) : List Packet :=
  F.front.sourceChart.calls i ++ (F.front.predictorRepair.calls i ++ F.pivotSpec.uses i)

/-- Quantitative certificates for the actual main-slot tape program and its
fragment geometry. Reserve descent and volume and the ordinary cost per
direct edge are derived from the compiler. -/
structure MainSlotCertificate (F : NativeFrame) where
  parameter_pos : 1 ≤ F.parameter
  cutoff_ge : adaptiveCutoffAt F.parameter ≤ F.cutoff + 1
  source_contract : ∀ i q, q ∈ F.front.sourceChart.calls i →
    q.n * interchangeArity F.parameter i.val.n ≤ i.val.n
  predictor_contract : ∀ i q, q ∈ F.front.predictorRepair.calls i →
    q.n * interchangeArity F.parameter i.val.n ≤ i.val.n
  wordDeg : ℕ
  mainMul : ℝ
  mainMul_nonneg : 0 ≤ mainMul
  sum_volume : ∀ i, ((F.emittedMainCalls i).map (fun q => (packetVolume q : ℝ))).sum ≤
    mainMul * (2 + packetLogWidth i.val)^wordDeg * NativeLedger.frameTheta F.parameter i.val.n *
      (packetVolume i.val : ℝ)
  childVolConst : ℝ
  childVolConst_ge_one : 1 ≤ childVolConst
  childVolDeg : ℕ
  child_volume : ∀ i q, q ∈ F.emittedMainCalls i → (packetVolume q : ℝ) ≤
    childVolConst * (2 + packetLogWidth i.val)^childVolDeg * (packetVolume i.val : ℝ)
  costConst : ℝ
  costConst_nonneg : 0 ≤ costConst
  logDeg : ℕ
  arityDeg : ℕ
  edgeDeg : 2301 ≤ arityDeg
  setupCoeff : ℝ
  setupCoeff_nonneg : 0 ≤ setupCoeff
  setup_budget : 4 * (setupCoeff + (arityDeg : ℝ)) * Real.log 2 ≤
    (1 / 48 : ℝ) * ((2 : ℝ)^F.parameter)^2
  fragmentConst : ℝ
  fragmentConst_nonneg : 0 ≤ fragmentConst
  fragment_le : ∀ i, (F.geometry.fragment i : ℝ) ≤
    fragmentConst * (interchangeArity F.parameter i.val.n : ℝ)^arityDeg *
      Real.exp (setupCoeff * Real.log (interchangeArity F.parameter i.val.n)^2)
  local_cost : ∀ i, ((mainSlotStage F.base).localCost i : ℝ) ≤
    costConst * (packetVolume i.val : ℝ) * (2 + packetLogWidth i.val)^logDeg *
      (interchangeArity F.parameter i.val.n : ℝ)^arityDeg *
        Real.exp (setupCoeff * Real.log (interchangeArity F.parameter i.val.n)^2)

set_option maxHeartbeats 900000 in
/-- Assemble the sharp ledger directly on the emitted frame and its post-main
reserve parent. Direct fragment and remainder exchanges are not ledger children. -/
def ledgerOfMain (M : MainSlotCertificate F) : NativeLedger.FrameLedgerInputs where
  parameter := F.parameter
  parameter_pos := M.parameter_pos
  cutoff := F.cutoff
  cutoff_ge := M.cutoff_ge
  fragment := fun p => if hi : F.cutoff < p.n then F.geometry.fragment ⟨p,hi⟩ else 0
  fragmentFits := by
    intro p
    split
    · exact F.geometry.fits _
    · exact Nat.zero_le _
  reserveParent := fun p => if hi : F.cutoff < p.n then
    mainRestored F.parameter p (F.geometry.fragment ⟨p,hi⟩) (F.base.reserve ⟨p,hi⟩)
      (F.geometry.fits ⟨p,hi⟩) else p
  reserveParent_width := by intro p; split <;> rfl
  reserveParent_volume := by intro p; split <;> rfl
  wordDeg := M.wordDeg
  mainCalls := fun p => if hi : F.cutoff < p.n then F.emittedMainCalls ⟨p,hi⟩ else []
  main_contract := by
    intro p hi q hq
    simp only [hi, ↓reduceDIte] at hq
    exact F.compiled_main_contract ⟨p,hi⟩ (M.source_contract _) (M.predictor_contract _) q hq
  mainMul := M.mainMul
  mainMul_nonneg := M.mainMul_nonneg
  main_volume_sum := by intro p hi; simpa only [hi, ↓reduceDIte] using M.sum_volume ⟨p,hi⟩
  childVolConst := M.childVolConst
  childVolConst_ge_one := M.childVolConst_ge_one
  childVolDeg := M.childVolDeg
  main_volume_le := by
    intro p hi q hq
    simp only [hi, ↓reduceDIte] at hq
    exact M.child_volume ⟨p,hi⟩ q hq
  edgeCalls := fun _ => []
  edge_contract := by simp
  edgeMul := 0
  edgeMul_nonneg := le_rfl
  edge_volume_le := by simp
  edge_volume_sum := by simp
  work := F.compiled.work
  cells := F.compiled.cells
  stack := F.compiled.stack
  localConst := M.costConst + ((Classical.choose F.fragment_compiled_localCost : ℕ) : ℝ) *
    (2^2301 + M.fragmentConst)
  localConst_nonneg := add_nonneg M.costConst_nonneg
    (mul_nonneg (by positivity) (add_nonneg (by positivity) M.fragmentConst_nonneg))
  logDeg := M.logDeg
  arityDeg := M.arityDeg
  setupCoeff := M.setupCoeff
  setupCoeff_nonneg := M.setupCoeff_nonneg
  setup_budget := M.setup_budget
  local_bound := by
    intro p hi
    let i : WidePacket F.cutoff := ⟨p,hi⟩
    let C := Classical.choose F.fragment_compiled_localCost
    let a := (interchangeArity F.parameter p.n : ℝ)
    let V := (packetVolume p : ℝ)
    let L := (2+packetLogWidth p)^M.logDeg
    let E := Real.exp (M.setupCoeff * Real.log a ^ 2)
    have aa : 2 ≤ interchangeArity F.parameter p.n := NativeLedger.frameArity_ge_two F.parameter p.n
    have a2 : 2 ≤ a := by dsimp only [a]; exact_mod_cast aa
    have ap : a^2301 ≤ a^M.arityDeg := pow_le_pow_right₀ (by linarith) M.edgeDeg
    have ar : (2+a)^2301 ≤ 2^2301*a^M.arityDeg := by
      calc
        _ ≤ (2*a)^2301 := pow_le_pow_left₀ (by positivity) (by linarith) _
        _ = 2^2301*a^2301 := mul_pow ..
        _ ≤ _ := mul_le_mul_of_nonneg_left ap (by positivity)
    have l1 : 1 ≤ L := one_le_pow₀ (by linarith [packetLogWidth_ge_one p])
    have e1 : 1 ≤ E := Real.one_le_exp (mul_nonneg M.setupCoeff_nonneg (sq_nonneg _))
    have arE : (2+a)^2301 ≤ 2^2301*a^M.arityDeg*E :=
      ar.trans (le_mul_of_one_le_right (by positivity) e1)
    have fE : (F.geometry.fragment i : ℝ) ≤ M.fragmentConst*a^M.arityDeg*E := M.fragment_le i
    have hF : (2+a)^2301 + (F.geometry.fragment i : ℝ) ≤ (2^2301+M.fragmentConst)*a^M.arityDeg*E :=
      (add_le_add arE fE).trans_eq (by ring)
    have hV : V ≤ V*L := le_mul_of_one_le_right (by positivity) l1
    have loc := Classical.choose_spec F.fragment_compiled_localCost i
    have castLoc : ((max (F.compiled.work p) (max (F.compiled.cells p) (F.compiled.stack p)) : ℕ) : ℝ) ≤
        ((mainSlotStage F.base).localCost i : ℝ) +
          (C : ℝ) * (((2+a)^2301 + (F.geometry.fragment i : ℝ))*V) := by
      dsimp only [a, V]
      exact_mod_cast loc
    have extra : (C : ℝ) * (((2+a)^2301 + (F.geometry.fragment i : ℝ))*V) ≤
        ((C : ℝ)*(2^2301+M.fragmentConst))*V*L*a^M.arityDeg*E := by
      have nn := add_nonneg (by positivity : 0 ≤ (2 : ℝ)^2301) M.fragmentConst_nonneg
      have hnonneg : 0 ≤ (2^2301+M.fragmentConst)*a^M.arityDeg*E :=
        mul_nonneg (mul_nonneg nn (by positivity)) (by positivity)
      calc
        _ ≤ (C : ℝ) * (((2^2301+M.fragmentConst)*a^M.arityDeg*E)*(V*L)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hF hV (by positivity) hnonneg) (by positivity)
        _ = _ := by ring
    refine castLoc.trans ((add_le_add (M.local_cost i) extra).trans_eq ?_)
    change M.costConst*V*L*a^M.arityDeg*E +
      ((C : ℝ)*(2^2301+M.fragmentConst))*V*L*a^M.arityDeg*E = _
    ring

/-- The instantiated rate ledger charges precisely the children executed by
 the compiled command, including reserve calls on the restored records. -/
theorem ledgerOfMain_calls (M : MainSlotCertificate F) (p : Packet) (hp : F.cutoff < p.n) :
    F.compiled.calls p = (F.ledgerOfMain M).rates.calls p := by
  refine compileWideFrame_calls_eq_ledger F.base (F.ledgerOfMain M) rfl p hp
    (by simp only [ledgerOfMain, hp, ↓reduceDIte]; rfl) (F.reserve_eq_frameReserve _) ?_ rfl ?_
  · simp only [ledgerOfMain, hp, ↓reduceDIte]
    rfl
  · rw [F.base_bankSplit_calls, F.base_sourceChart_calls, F.base_predictorRepair_calls,
      F.base_pivotStage_calls, F.base_destChartRestore_calls]
    simp only [ledgerOfMain, hp, ↓reduceDIte, List.nil_append, List.append_nil, emittedMainCalls]
    rfl

/-- With the main-slot certificate, the actual compiled frame has the sharp
ordinary-work majorant required by the native recursion. -/
theorem ledgerOfMain_prices (M : MainSlotCertificate F) (p : Packet) (hp : F.cutoff < p.n) :
    ((max (F.compiled.work p) (max (F.compiled.cells p) (F.compiled.stack p)) : ℕ) : ℝ) ≤
      (F.ledgerOfMain M).rates.ordinary * (packetVolume p : ℝ) *
        Real.exp ((1/24 : ℝ) * packetLogWidth p) :=
  (F.ledgerOfMain M).prices p hp

open AdaptiveTape.InterchangeNativePacketStep in
/-- The command and all rates are for the same compiled step. In particular,
there is no reordering of callback children at the recursion boundary. -/
theorem nativeStep_of_main (M : MainSlotCertificate F) : Nonempty AdaptiveTape.InterchangeNativePacketStep.Step := by
  let R := (F.ledgerOfMain M).rates
  refine ⟨AdaptiveTape.InterchangeNativePacketStep.Step.mk F.cutoff F.compiled.body F.compiled.calls
    F.compiled.work F.compiled.cells F.compiled.stack ?_ F.compiled.run
    R.descent R.excess R.growth R.ordinary R.descent_pos R.excess_nonneg
    R.growth_nonneg R.ordinary_nonneg ?_ ?_ ?_ (F.ledgerOfMain_prices M)⟩
  · intro p hp q hq
    rw [F.ledgerOfMain_calls M p hp] at hq
    exact R.smaller p hp q hq
  · intro p hp q hq
    rw [F.ledgerOfMain_calls M p hp] at hq
    exact R.drop p hp q hq
  · intro p hp
    rw [F.ledgerOfMain_calls M p hp]
    exact R.charge p hp
  · intro p hp q hq
    rw [F.ledgerOfMain_calls M p hp] at hq
    exact R.inflate p hp q hq

end
end AdaptiveTape.InterchangeNativeFrame.NativeFrame

#print axioms AdaptiveTape.InterchangeNativeFrame.NativeFrame.nativeStep_of_main
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
