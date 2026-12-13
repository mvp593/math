/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMergePost
import AdaptiveNativeEntry
import AdaptiveNativeFullHeader
import AdaptiveNativeRoomDomain
import AdaptiveNativeGatherVolumeClosure
import AdaptiveNativeBankDecode
import AdaptiveNativeStrideSize
import AdaptiveNativePowPrice

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-! # Uniform merge dimensions from the parked stage header

For `D : Radices cutoff parameter`, `G = D.geometry`, `j = D.job i`,
`P = prefixCount j.1.packet.1`, `w = liveWidthStock j.1.packet.1 j.1.fragment`,
this file proves a uniform `BoundedTask`, linear in the parent volume
`AdaptivePacketDirect.volume i.1`, from

  `fork (G.regime.header i) (send (strideLabels j))`

to

  `fork (G.regime.header i)
        (send ((strideLabels j, List.replicate P ([] : List Record)), tally w))`.

`P, w` are generated from the encoded stage header itself:
`G.regime.header i = send (mkStageHeader parameter G.fragment i)`, whose
wire is `((packetHeader i, (tally (G.fragment i), tally reserve)), params)`
with `packetHeader i = (tally i.1.n, shape P₀, shape G₀, shape B₀)`.
Since `j.1.packet.1 = pad i.1` (same `n, P, G, B`) and
`j.1.fragment = G.fragment i`, those components are exactly
`headerVal j.1.packet.1` and `tally j.1.fragment`.  From them:
`P = roomTally (shape P)` by the linear room leaf
(`roomTally_linear_bounded`, admissibility `2 ≤ len`), and
`w = tallyPow b * tailTallyOf` by `powLeaf` at `b` times the priced
tail chain, as in `AdaptiveNativeFullHeader.widthOf`.  The empty bank
`List.replicate P []` is `generate` at `(tally P, [])`, priced by `P`.

All clocks end uniform multiples of `volume i.1 + 1`: header count via
`bankComponents_le_volume` (at the fixed `D.geometry`), labels via
`strideLabels_size_volume_le` (padded volume `≤ 2 * volume i.1`), and
`P, w, 2^b` via the stock factorization of the padded volume.
-/

namespace AdaptiveTape.NativeMergeDims

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.NativeLiveFrame
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativeStrideSize
open AdaptiveTape.NativeRoomDomain
open AdaptiveTape.NativeGatherVolumeClosure
open AdaptiveTape.NativeLinearMulJoin (linearTallyMul linearTallyMul_tally)
open AdaptiveTape.NativeLinearMul (linearMulTally linearMulTally_tally)
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open AdaptiveTape.NativePositivePacket (pad)
open AdaptiveTape.NativeStrideAssemblyPrice

noncomputable section

variable {cutoff parameter : ℕ}

def profP (D : Radices cutoff parameter) (i : WidePacket cutoff) : ℕ :=
  prefixCount (D.job i).1.packet.1

def profW (D : Radices cutoff parameter) (i : WidePacket cutoff) : ℕ :=
  liveWidthStock (D.job i).1.packet.1 (D.job i).1.fragment

def vol (i : WidePacket cutoff) : ℕ := AdaptivePacketDirect.volume i.1

def emptyBank (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    List (List Record) :=
  List.replicate (profP D i) []

def merged (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    (List AdaptiveTape.NativePacketSignedStage.Label × List (List Record)) × Tally :=
  ((strideLabels (D.changed i), emptyBank D i), tally (profW D i))

theorem job_packet (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    (D.job i).1.packet.1 = pad i.1 := rfl

theorem job_fragment (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    (D.job i).1.fragment = (D.geometry).fragment i := rfl

theorem pad_vol_le (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    AdaptivePacketDirect.volume (D.job i).1.packet.1 ≤ 2 * vol i := by
  rw [job_packet]
  exact AdaptiveTape.NativePositivePacket.pad_volume_le _

/-- `P, w, 2^b` for the job are each `≤ 2 * (parent volume + 1)`. -/
theorem pw_le_parentVol (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    profP D i ≤ 2 * (vol i + 1) ∧ profW D i ≤ 2 * (vol i + 1) ∧
      2 ^ (D.job i).1.fragment ≤ 2 * (vol i + 1) := by
  have hb : (D.job i).1.fragment ≤ (D.job i).1.packet.1.n := (D.job i).1.fragmentFits
  have hPpos : 0 < profP D i := prefixCount_pos _
  have hwpos : 0 < profW D i := liveWidthStock_pos _ _ ⟨(D.job i).2, hb⟩
  have hVge : profP D i * profW D i * ((D.job i).1.packet.1.w + 1) ≤
      AdaptivePacketDirect.volume (D.job i).1.packet.1 := by
    have hvol : AdaptivePacketDirect.volume (D.job i).1.packet.1 =
        (D.job i).1.packet.1.rows.count * ((D.job i).1.packet.1.w + 1) +
          (D.job i).1.packet.1.description.count := rfl
    show profP D i * profW D i * _ ≤ _
    rw [hvol, stock_count_factor _ _ hb]
    exact Nat.le_add_right _ _
  have hPWV : profP D i * profW D i ≤
      AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hVge
  have hWV : profW D i ≤ AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
    (Nat.le_mul_of_pos_left _ hPpos).trans hPWV
  have hPV : profP D i ≤ AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
    (Nat.le_mul_of_pos_right _ hwpos).trans hPWV
  have hpad := pad_vol_le D i
  have h2bV : 2 ^ (D.job i).1.fragment ≤
      AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
    pow_fragment_le_volume (D.job i).1
  refine ⟨?_, ?_, ?_⟩ <;> unfold vol at * <;> omega

theorem labels_size_le (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    size (strideLabels (D.changed i)) ≤ 48 * (vol i + 1) := by
  have h1 := strideLabels_size_volume_le (D.changed i)
  have h2 := NativeRetarget.retarget_job_volume_le D i
  unfold Radices.changed at h1 ⊢
  unfold vol at *; omega

/-!## Reduced header input and the generated values -/

/-- Reduced input: only the components the generation consumes,
extracted from the stage header value:
`(tally fragment, headerVal-of-parent)`.  Type:
`Tally × (Tally × List Tally × List Tally × List Tally)`. -/
abbrev RedInput := Tally × (Tally × List Tally × List Tally × List Tally)

/-- The reduced input read off the stage header value. -/
def redOf (z : StageHeader) : RedInput := (z.1.2.1, z.1.1)

/-- `P` from a reduced input: `roomTally` of the `P`-shape. -/
def pOfR (z : RedInput) : Tally := roomTally z.2.2.1

/-- The tail tally `S0` from a reduced input (the `tailTallyOf`
chain minus the leading fragment tally, which is `z.1`). -/
def tailOfR (z : RedInput) : Tally :=
  linearTallyMul (tallyPow (tallySub (z.2.1, z.1)),
    linearTallyMul (roomTally z.2.2.2.1,
      linearTallyMul (tallyPow z.2.1, roomTally z.2.2.2.2)))

/-- `w` from a reduced input: `tallyPow b * S0`. -/
def wOfR (z : RedInput) : Tally :=
  linearTallyMul (tallyPow z.1, tailOfR z)

/-- Materialisation budget for the reduced generation. -/
def budgetR (z : RedInput) : ℕ :=
  size z + size (pOfR z) + size (wOfR z) + size (tallyPow z.1) +
    size (tallyPow (tallySub (z.2.1, z.1))) + size (tallyPow z.2.1) +
    size (roomTally z.2.2.2.1) + size (roomTally z.2.2.2.2) +
    size (linearTallyMul (tallyPow z.2.1, roomTally z.2.2.2.2)) +
    size (linearTallyMul (roomTally z.2.2.2.1,
      linearTallyMul (tallyPow z.2.1, roomTally z.2.2.2.2))) +
    size (tailOfR z)

/-- Rooms hypothesis for a reduced input (the three packet shapes). -/
def RoomsR (z : RedInput) : Prop :=
  (∀ t ∈ z.2.2.1, 2 ≤ t.length) ∧
  (∀ t ∈ z.2.2.2.1, 2 ≤ t.length) ∧
  (∀ t ∈ z.2.2.2.2, 2 ≤ t.length)

/-- Priced assembly predicate for the reduced generation. -/
private def FitsR {Y : Type} [Codec Y] (f : RedInput → Y) :=
  ∃ C : ℕ, ∃ t r, BoundedTask t r send (fun z => send (f z)) ∧
    ∀ z, RoomsR z → t z + r z + size (f z) ≤ C * (budgetR z + 1)

namespace FitsR
variable {Y Z : Type} [Codec Y] [Codec Z] {f : RedInput → Y} {g : RedInput → Z}

private theorem proj (hf : Easy f) (hs : ∀ z, size (f z) ≤ size z) : FitsR f := by
  refine ⟨4, _, _, BoundedTask.of_time hf, fun z _ => ?_⟩
  change size z + (size z + size z) + size (f z) ≤ _
  have := hs z
  unfold budgetR; omega

private theorem pair (hf : FitsR f) (hg : FitsR g) : FitsR (fun z => (f z, g z)) := by
  obtain ⟨C, t, r, a, ha⟩ := hf
  obtain ⟨D, u, s, b, hb⟩ := hg
  refine ⟨20 * (C + D + 1), _, _, boundedTask_pair_bounded a b, fun z hz => ?_⟩
  have h := ha z hz
  have j := hb z hz
  rw [size_prod (f z, g z), Nat.mul_assoc 20, Nat.add_mul, Nat.add_mul, Nat.one_mul]
  dsimp only
  unfold budgetR at *
  omega

private theorem leaf (hf : FitsR f) {F : Y → Z} {t r : Y → ℕ}
    (h : BoundedTask t r send (fun y => send (F y)))
    (hr : ∀ z, RoomsR z → t (f z) + r (f z) ≤ 1000 * (size (f z) + size (F (f z)) + 1))
    (ho : ∀ z, size (F (f z)) ≤ budgetR z) : FitsR (fun z => F (f z)) := by
  obtain ⟨C, u, s, a, ha⟩ := hf
  refine ⟨1001 * (C + 1), _, _, a.compose (h.on f), fun z hz => ?_⟩
  have h1 := ha z hz
  have h2 := hr z hz
  have h3 : size (F (f z)) + 1 ≤ budgetR z + 1 := Nat.succ_le_succ (ho z)
  change u z + t (f z) + max (s z) (r (f z)) + size (F (f z)) ≤ _
  rw [Nat.mul_assoc 1001, Nat.add_mul, Nat.one_mul]
  omega

private theorem power {a : RedInput → Tally} (h : FitsR a)
    (ho : ∀ z, size (tallyPow (a z)) ≤ budgetR z) : FitsR (fun z => tallyPow (a z)) := by
  refine h.leaf powLeaf_bounded (fun z _ => ?_) ho
  have := powLeaf_time_le (a z)
  have := powLeaf_space_le (a z)
  omega

private theorem room {a : RedInput → List Tally} (h : FitsR a)
    (hs : ∀ z, RoomsR z → ∀ t ∈ a z, 2 ≤ t.length)
    (ho : ∀ z, size (roomTally (a z)) ≤ budgetR z) : FitsR (fun z => roomTally (a z)) := by
  obtain ⟨t, r, task, ht, hr⟩ := roomTally_linear_bounded
  refine h.leaf task (fun z hz => ?_) ho
  exact (Nat.add_le_add (ht _ (hs z hz)) (hr _ (hs z hz))).trans (by omega)

private theorem mul {a b : RedInput → Tally} (h : FitsR a) (j : FitsR b)
    (ho : ∀ z, size (linearTallyMul (a z, b z)) ≤ budgetR z) :
    FitsR (fun z => linearTallyMul (a z, b z)) := by
  obtain ⟨t, r, task, ht, hr⟩ := mulLeaf_bounded_ex
  refine (h.pair j).leaf task (fun z _ => ?_) ho
  exact (Nat.add_le_add (ht _) (hr _)).trans (by omega)
end FitsR

open FitsR in
/-- **Priced `(P, w)` generation from a reduced header input.** -/
private theorem pwFitsR : FitsR (fun z => (pOfR z, wOfR z)) := by
  have hf : FitsR (fun z => z.1) :=
    FitsR.proj (by fun_prop) (by intro z; simp only [size_prod]; omega)
  have hn : FitsR (fun z => z.2.1) :=
    FitsR.proj (by fun_prop) (by intro z; simp only [size_prod]; omega)
  have sP : FitsR (fun z => z.2.2.1) :=
    FitsR.proj (by fun_prop) (by intro z; simp only [size_prod]; omega)
  have sG : FitsR (fun z => z.2.2.2.1) :=
    FitsR.proj (by fun_prop) (by intro z; simp only [size_prod]; omega)
  have sB : FitsR (fun z => z.2.2.2.2) :=
    FitsR.proj (by fun_prop) (by intro z; simp only [size_prod]; omega)
  have sub : FitsR (fun z => tallySub (z.2.1, z.1)) := by
    refine FitsR.proj (Easy.compose (by fun_prop) tallySub_easy) ?_
    intro z
    have e := tallySub_tally z.2.1.length z.1.length
    rw [recover_tally, recover_tally] at e
    rw [e]; simp only [size_prod, size_tally, tally_length]; omega
  have pP : FitsR pOfR := sP.room (fun _ h => h.1)
    (by intro z; unfold budgetR pOfR; omega)
  have rG := sG.room (fun _ h => h.2.1)
    (by intro z; unfold budgetR; omega)
  have rB := sB.room (fun _ h => h.2.2)
    (by intro z; unfold budgetR; omega)
  have powN := hn.power (by intro z; unfold budgetR; omega)
  have powNB := sub.power (by intro z; unfold budgetR; omega)
  have a1 := powN.mul rB (by intro z; unfold budgetR; omega)
  have a2 := rG.mul a1 (by intro z; unfold budgetR; omega)
  have tail : FitsR tailOfR := powNB.mul a2 (by intro z; unfold budgetR tailOfR; omega)
  have powb := hf.power (by intro z; unfold budgetR wOfR; omega)
  have widthf : FitsR wOfR := powb.mul tail (by intro z; unfold budgetR wOfR; omega)
  exact pP.pair widthf

open FitsR in
theorem pwGenR_bounded :
    ∃ C : ℕ, ∃ t r, BoundedTask t r send (fun z => send ((pOfR z, wOfR z))) ∧
      ∀ z, RoomsR z → t z + r z + size ((pOfR z, wOfR z)) ≤ C * (budgetR z + 1) :=
  pwFitsR

/-!## Value identities on the actual stage header -/

/-- The stage header value of `D` at `i`. -/
def hdrVal (D : Radices cutoff parameter) (i : WidePacket cutoff) : StageHeader :=
  mkStageHeader parameter (D.geometry).fragment i

theorem reduce_hdrVal (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    redOf (hdrVal D i) =
      (tally (D.job i).1.fragment, headerVal (D.job i).1.packet.1) := by
  unfold redOf hdrVal
  rw [job_fragment, job_packet]; rfl

/-- `tailOfR` on the reduced job input is `tally (tailCount ...)`. -/
theorem tailOfR_job (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    tailOfR (redOf (hdrVal D i)) =
      tally (tailCount (D.job i).1.packet.1 (D.job i).1.fragment) := by
  have hG : roomTally (shape (D.job i).1.packet.1.G) =
      tally (room (D.job i).1.packet.1.G) := room_shape _
  have hB : roomTally (shape (D.job i).1.packet.1.B) =
      tally (room (D.job i).1.packet.1.B) := room_shape _
  unfold tailOfR
  rw [reduce_hdrVal]
  show linearTallyMul (tallyPow (tallySub (tally (D.job i).1.packet.1.n,
      tally (D.job i).1.fragment)),
    linearTallyMul (roomTally (shape (D.job i).1.packet.1.G),
      linearTallyMul (tallyPow (tally (D.job i).1.packet.1.n),
        roomTally (shape (D.job i).1.packet.1.B)))) = _
  rw [tallySub_tally, tallyPow_eq, tallyPow_eq, hG, hB,
    linearTallyMul_tally, linearTallyMul_tally, linearTallyMul_tally]
  congr 1
  unfold tailCount; ring

theorem pOfR_job (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    pOfR (redOf (hdrVal D i)) = tally (profP D i) := by
  unfold pOfR profP
  rw [reduce_hdrVal]
  show roomTally (shape (D.job i).1.packet.1.P) = _
  rw [room_shape]; congr 1
  exact (OAI.Computability.IntegerMultiplication.Strip.Dims.space _).symm

theorem wOfR_job (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    wOfR (redOf (hdrVal D i)) = tally (profW D i) := by
  unfold wOfR profW
  rw [tailOfR_job, reduce_hdrVal]
  show linearTallyMul (tallyPow _, tally (tailCount _ _)) = _
  rw [tallyPow_eq, linearTallyMul_tally]
  congr 1
  unfold liveWidthStock middleExtent; ring

theorem roomsR_job (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    RoomsR (redOf (hdrVal D i)) := by
  rw [reduce_hdrVal]
  refine ⟨?_, ?_, ?_⟩
  · exact two_le_length_shapeP _
  · exact two_le_length_shapeG _
  · exact two_le_length_shapeB _

/-- The reduced budget on the actual input is linear in the parent volume:
every summand is a tally of a quantity dividing the padded volume
(`P`, `w`, `2^b`, `2^(n-b)`, `2^n`, `room G/B`, partial products all
`≤ w` or `≤ P*w ≤ volume`), and `size z ≤ size (redOf hdrVal)`
via the header shapes `≤ volume i.1 + …`. -/
theorem budgetR_job_le (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    budgetR (redOf (hdrVal D i)) ≤ 2000 * (vol i + 1) := by
  have hb : (D.job i).1.fragment ≤ (D.job i).1.packet.1.n := (D.job i).1.fragmentFits
  obtain ⟨hP, hW, h2b⟩ := pw_le_parentVol D i
  have hVge : profP D i * profW D i * ((D.job i).1.packet.1.w + 1) ≤
      AdaptivePacketDirect.volume (D.job i).1.packet.1 := by
    have hvol : AdaptivePacketDirect.volume (D.job i).1.packet.1 =
        (D.job i).1.packet.1.rows.count * ((D.job i).1.packet.1.w + 1) +
          (D.job i).1.packet.1.description.count := rfl
    show profP D i * profW D i * _ ≤ _
    rw [hvol, stock_count_factor _ _ hb]
    exact Nat.le_add_right _ _
  have hpad := pad_vol_le D i
  have hPW : profP D i * profW D i ≤ 2 * vol i :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (hVge.trans hpad)
  -- `2^n ≤ volume (pad)`, `2^(n-b) ≤ 2^n`, rooms and partial products `≤ w`.
  have hPpos : 0 < profP D i := prefixCount_pos _
  have hPWV : profP D i * profW D i ≤
      AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans hVge
  have h2n : 2 ^ (D.job i).1.packet.1.n ≤ 2 * (vol i + 1) := by
    have hS := two_pow_n_le_tailCount (D.job i).1.packet.1 (D.job i).1.fragment
    have hS2 : tailCount (D.job i).1.packet.1 (D.job i).1.fragment ≤
        profW D i := by
      unfold profW liveWidthStock middleExtent
      exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
    have h3 : 2 ^ (D.job i).1.packet.1.n ≤
        AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
      hS.trans (hS2.trans (by
        have hv : profW D i ≤
            AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
          (Nat.le_mul_of_pos_left _ hPpos).trans hPWV
        exact hv))
    omega
  have hGpos : 0 < room (D.job i).1.packet.1.G :=
    room_pos_of_admissible (D.job i).1.packet.1 (D.job i).1.packet.1.G (fun d hd =>
      ((D.job i).1.packet.1.admissible d (by
        simp only [List.mem_append]; exact Or.inl (Or.inr hd))).1)
  have hBpos : 0 < room (D.job i).1.packet.1.B :=
    room_pos_of_admissible (D.job i).1.packet.1 (D.job i).1.packet.1.B (fun d hd =>
      ((D.job i).1.packet.1.admissible d (by
        simp only [List.mem_append]; exact Or.inr hd)).1)
  have hS0 : tailCount (D.job i).1.packet.1 (D.job i).1.fragment ≤ profW D i := by
    unfold profW liveWidthStock middleExtent
    exact Nat.le_mul_of_pos_left _ (pow_pos (by norm_num) _)
  have hroomG : room (D.job i).1.packet.1.G ≤ profW D i := by
    have hle : room (D.job i).1.packet.1.G ≤
        tailCount (D.job i).1.packet.1 (D.job i).1.fragment := by
      have e : tailCount (D.job i).1.packet.1 (D.job i).1.fragment =
          room (D.job i).1.packet.1.G *
            (2 ^ ((D.job i).1.packet.1.n - (D.job i).1.fragment) *
              2 ^ (D.job i).1.packet.1.n * room (D.job i).1.packet.1.B) := by unfold tailCount; ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos
        (pow_pos (by norm_num) _) (pow_pos (by norm_num) _)) hBpos)
    exact hle.trans hS0
  have hroomB : room (D.job i).1.packet.1.B ≤ profW D i := by
    have hle : room (D.job i).1.packet.1.B ≤
        tailCount (D.job i).1.packet.1 (D.job i).1.fragment := by
      have e : tailCount (D.job i).1.packet.1 (D.job i).1.fragment =
          room (D.job i).1.packet.1.B *
            (2 ^ ((D.job i).1.packet.1.n - (D.job i).1.fragment) *
              room (D.job i).1.packet.1.G * 2 ^ (D.job i).1.packet.1.n) := by
        unfold tailCount; ring
      rw [e]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (Nat.mul_pos
        (pow_pos (by norm_num) _) hGpos) (pow_pos (by norm_num) _))
    exact hle.trans hS0
  -- Tally sizes: each summand is `size (tally k)` for `k ≤ 2*(vol+1)`.
  have htally : ∀ k : ℕ, k ≤ 2 * (vol i + 1) → size (tally k) ≤ 5 * (vol i + 1) := by
    intro k hk; rw [size_tally, tally_length]; omega
  have hsub : tallySub (tally (D.job i).1.packet.1.n, tally (D.job i).1.fragment) =
      tally ((D.job i).1.packet.1.n - (D.job i).1.fragment) := tallySub_tally _ _
  have h2nb : 2 ^ ((D.job i).1.packet.1.n - (D.job i).1.fragment) ≤ 2 * (vol i + 1) :=
    (Nat.pow_le_pow_right (by norm_num) (Nat.sub_le _ _)).trans h2n
  have hprod1 : 2 ^ (D.job i).1.packet.1.n * room (D.job i).1.packet.1.B ≤ profW D i := by
    have e : 2 ^ (D.job i).1.packet.1.n * room (D.job i).1.packet.1.B ≤
        tailCount (D.job i).1.packet.1 (D.job i).1.fragment := by
      have e2 : tailCount (D.job i).1.packet.1 (D.job i).1.fragment =
          (2 ^ (D.job i).1.packet.1.n * room (D.job i).1.packet.1.B) *
            (2 ^ ((D.job i).1.packet.1.n - (D.job i).1.fragment) *
              room (D.job i).1.packet.1.G) := by unfold tailCount; ring
      rw [e2]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos
        (pow_pos (by norm_num) _) hGpos)
    exact e.trans hS0
  -- The input size: reduced input is a sub-tuple of the header value.
  have hzin : size (redOf (hdrVal D i)) ≤ 6 * (vol i + 1) := by
    rw [reduce_hdrVal]
    have e1 : size (tally (D.job i).1.fragment,
        headerVal (D.job i).1.packet.1) =
        size (tally (D.job i).1.fragment) + size (headerVal (D.job i).1.packet.1) + 1 :=
      size_prod _
    have e2 : size (headerVal (D.job i).1.packet.1) =
        (D.job i).1.packet.1.description.count := rfl
    have e3 : (D.job i).1.packet.1.description.count ≤
        AdaptivePacketDirect.volume (D.job i).1.packet.1 := Nat.le_add_left _ _
    have e4 : size (tally (D.job i).1.fragment) = 2 * (D.job i).1.fragment + 1 := by
      rw [size_tally, tally_length]
    have e5 : (D.job i).1.fragment ≤ 2 * (vol i + 1) := by
      have h1 : 2 ^ (D.job i).1.fragment ≤
          AdaptivePacketDirect.volume (D.job i).1.packet.1 :=
        pow_fragment_le_volume (D.job i).1
      have h2 := pad_vol_le D i
      have h3 : (D.job i).1.fragment ≤ 2 ^ (D.job i).1.fragment :=
        Nat.lt_two_pow_self.le
      omega
    rw [e1, e2, e4]
    omega
  -- Unfold the budget and bound each summand.
  unfold budgetR
  rw [reduce_hdrVal]
  have eP : pOfR (tally (D.job i).1.fragment, headerVal (D.job i).1.packet.1) =
      tally (profP D i) := by rw [← reduce_hdrVal]; exact pOfR_job D i
  have eW : wOfR (tally (D.job i).1.fragment, headerVal (D.job i).1.packet.1) =
      tally (profW D i) := by rw [← reduce_hdrVal]; exact wOfR_job D i
  have eT : tailOfR (tally (D.job i).1.fragment, headerVal (D.job i).1.packet.1) =
      tally (tailCount (D.job i).1.packet.1 (D.job i).1.fragment) := by
    rw [← reduce_hdrVal]; exact tailOfR_job D i
  rw [show (tally (D.job i).1.fragment, headerVal (D.job i).1.packet.1) =
      redOf (hdrVal D i) from (reduce_hdrVal D i).symm, pOfR_job, wOfR_job, tailOfR_job]
  -- remaining summands are about explicit tallies/shapes
  have s1 : size (tallyPow (tally (D.job i).1.fragment)) ≤ 5 * (vol i + 1) := by
    rw [tallyPow_eq]; exact htally _ h2b
  have s2 : size (tallyPow (tallySub (tally (D.job i).1.packet.1.n,
      tally (D.job i).1.fragment))) ≤ 5 * (vol i + 1) := by
    rw [tallySub_tally, tallyPow_eq]; exact htally _ h2nb
  have s3 : size (tallyPow (tally (D.job i).1.packet.1.n)) ≤ 5 * (vol i + 1) := by
    rw [tallyPow_eq]; exact htally _ h2n
  have s4 : size (roomTally (shape (D.job i).1.packet.1.G)) ≤ 5 * (vol i + 1) := by
    rw [room_shape]; exact htally _ (hroomG.trans hW)
  have s5 : size (roomTally (shape (D.job i).1.packet.1.B)) ≤ 5 * (vol i + 1) := by
    rw [room_shape]; exact htally _ (hroomB.trans hW)
  have s6 : size (linearTallyMul (tallyPow (tally (D.job i).1.packet.1.n),
      roomTally (shape (D.job i).1.packet.1.B))) ≤ 5 * (vol i + 1) := by
    rw [tallyPow_eq, room_shape, linearTallyMul_tally]
    exact htally _ (by rw [Nat.mul_comm]; exact hprod1.trans hW)
  have s7 : size (linearTallyMul (roomTally (shape (D.job i).1.packet.1.G),
      linearTallyMul (tallyPow (tally (D.job i).1.packet.1.n),
        roomTally (shape (D.job i).1.packet.1.B)))) ≤ 5 * (vol i + 1) := by
    rw [tallyPow_eq, room_shape, room_shape, linearTallyMul_tally, linearTallyMul_tally]
    apply htally
    have hle : room (D.job i).1.packet.1.B * 2 ^ (D.job i).1.packet.1.n *
        room (D.job i).1.packet.1.G ≤
        tailCount (D.job i).1.packet.1 (D.job i).1.fragment := by
      have e2 : tailCount (D.job i).1.packet.1 (D.job i).1.fragment =
          (room (D.job i).1.packet.1.B * 2 ^ (D.job i).1.packet.1.n *
            room (D.job i).1.packet.1.G) *
            2 ^ ((D.job i).1.packet.1.n - (D.job i).1.fragment) := by
        unfold tailCount; ring
      rw [e2]
      exact Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)
    exact hle.trans (hS0.trans hW)
  have s8 : size (tally (tailCount (D.job i).1.packet.1 (D.job i).1.fragment)) ≤
      5 * (vol i + 1) := htally _ (hS0.trans hW)
  have s9 : size (tally (profP D i)) ≤ 5 * (vol i + 1) := htally _ hP
  have s10 : size (tally (profW D i)) ≤ 5 * (vol i + 1) := htally _ hW
  rw [reduce_hdrVal] at hzin
  show size (tally (D.job i).1.fragment, headerVal (D.job i).1.packet.1) +
      size (tally (profP D i)) + size (tally (profW D i)) +
      size (tallyPow (tally (D.job i).1.fragment)) +
      size (tallyPow (tallySub (tally (D.job i).1.packet.1.n, tally (D.job i).1.fragment))) +
      size (tallyPow (tally (D.job i).1.packet.1.n)) +
      size (roomTally (shape (D.job i).1.packet.1.G)) +
      size (roomTally (shape (D.job i).1.packet.1.B)) +
      size (linearTallyMul (tallyPow (tally (D.job i).1.packet.1.n),
        roomTally (shape (D.job i).1.packet.1.B))) +
      size (linearTallyMul (roomTally (shape (D.job i).1.packet.1.G),
        linearTallyMul (tallyPow (tally (D.job i).1.packet.1.n),
          roomTally (shape (D.job i).1.packet.1.B)))) +
      size (tally (tailCount (D.job i).1.packet.1 (D.job i).1.fragment)) ≤ _
  omega

/-!## The empty-record bank -/

theorem size_replicate_nil (n : ℕ) :
    size (List.replicate n ([] : List Record)) = 2 * n + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, size_cons, ih]
    show size ([] : List Record) + (2 * n + 1) + 1 = _
    simp; omega

theorem emptyBank_size (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    size (emptyBank D i) = 2 * profP D i + 1 := size_replicate_nil _

theorem emptyBank_le (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    size (emptyBank D i) ≤ 5 * (vol i + 1) := by
  obtain ⟨hP, -, -⟩ := pw_le_parentVol D i
  rw [emptyBank_size]; unfold vol at *; omega

theorem merged_size_le (D : Radices cutoff parameter) (i : WidePacket cutoff) :
    size (merged D i) ≤ 60 * (vol i + 1) := by
  obtain ⟨-, hW, -⟩ := pw_le_parentVol D i
  have h1 := labels_size_le D i
  have h2 := emptyBank_le D i
  have h3 : size (tally (profW D i)) ≤ 5 * (vol i + 1) := by
    rw [size_tally, tally_length]; unfold vol at *; omega
  unfold merged
  simp only [size_prod]
  omega

/-!## Assembly stages -/

/-- Stage 2: the priced `(P, w)` generation on the reduced input,
reindexed along `redOf ∘ hdrVal`. -/
theorem genStage (D : Radices cutoff parameter) :
    ∃ C : ℕ, ∃ t r : WidePacket cutoff → ℕ,
      BoundedTask t r (fun i => send (redOf (hdrVal D i)))
        (fun i => send ((tally (profP D i), tally (profW D i)))) ∧
      ∀ i, t i + r i + size ((tally (profP D i), tally (profW D i))) ≤
        C * (vol i + 1) := by
  obtain ⟨C, t, r, task, hbound⟩ := pwGenR_bounded
  refine ⟨C * 2001 + 1, fun i => t (redOf (hdrVal D i)),
    fun i => r (redOf (hdrVal D i)), ?_, fun i => ?_⟩
  · exact (task.on (fun i => redOf (hdrVal D i))).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun i => by rw [pOfR_job, wOfR_job])
  · have h := hbound _ (roomsR_job D i)
    rw [pOfR_job, wOfR_job] at h
    have hB := budgetR_job_le D i
    have hle : C * (budgetR (redOf (hdrVal D i)) + 1) ≤ (C * 2001 + 1) * (vol i + 1) := by
      have h1 : budgetR (redOf (hdrVal D i)) + 1 ≤ 2001 * (vol i + 1) := by omega
      calc C * (budgetR (redOf (hdrVal D i)) + 1) ≤ C * (2001 * (vol i + 1)) :=
            Nat.mul_le_mul_left C h1
        _ = (C * 2001) * (vol i + 1) := by ring
        _ ≤ (C * 2001 + 1) * (vol i + 1) := Nat.mul_le_mul_right _ (by omega)
    show t (redOf (hdrVal D i)) + r (redOf (hdrVal D i)) +
        size ((tally (profP D i), tally (profW D i))) ≤ (C * 2001 + 1) * (vol i + 1)
    omega

#print axioms genStage
#print axioms labels_size_le
end
end AdaptiveTape.NativeMergeDims
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
