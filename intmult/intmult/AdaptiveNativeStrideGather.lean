/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCompactLabelGeometry
import AdaptiveNativeZeroGeneratedGather
import AdaptiveNativeLinearMulJoin
import AdaptiveNativeLabelPrepLinear
import OAI.Computability.NearSquareRoot.BoundedProduct
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-!
# Native gather stride — runtime `u = J * S0` from compact factors + real packet

Composition owned here (runtime assembly only; pure specs stay in
`AdaptiveNativeLabelControls`):

* `q = B*N` and `J = R*C`: already computed by the checked bounded
  command `AdaptiveNativeCompactLabelGeometry.compactLabel_runtime_bounded_family`
  from the compact header factor tallies `(B, N, R, C)`.  This file
  reuses its exact value lemmas (`compactLabelPair_fst/snd`).
* `S0 = tailCount p b = 2^(n-b) * room G * 2^n * room B`: computed at
  runtime here from the *real* packet header value
  `headerVal p = (tally n, shape P, shape G, shape B)` (read off
  `AdaptivePacketNative.input p`'s description tree) and the explicit
  fragment tally `tally b`, by the checked leaves `tallySub` (Easy),
  `tallyPow` (`tallyPow_bounded`), `roomTally` (`roomTally_bounded`) and
  the output-linear `linearTallyMul` (`AdaptiveNativeLinearMulJoin`,
  repricing of `AdaptiveNativeLinearMulTally.linearMulTally`).
  `tailTallyOf` is exactly `genCtl`'s width chain with the leading
  `2^b` factor dropped — `S0`, not `liveWidthStock`.
* `u = J * S0`: one more output-linear `linearMulTally` on
  `(labelStrideTally i, tailTallyOf ...)`.
* Gather: the assembled `(q, u)` bytes are fed, with `tally b` and the
  untouched real packet input, into the checked zero-generated forward
  gather `AdaptiveNativeZeroGeneratedGather.forward_command_zero_generated_bounded`
  (which itself generates `zeroW = tally p.w` from the live packet and
  `P`/`w` via `genCtl`).  Conformance of `(q, u)` is *proved* here from
  `AdaptiveNativeLabelControls.labelHeaderControls_conform`
  (`HeaderCtlConform` at the stage's own fragment), never assumed.

Final command (`stride_gather_bounded`): one bounded task from

  `fork (send ((tally B, tally N), (tally R, tally C)))`
  `     (fork (send (tally b)) (AdaptivePacketNative.input p))`

(no nominal `q`, `J`, `u`, `S0` or `zeroW` supplied anywhere) to
`send (forwardLabels p b (labelFullControls i))` — the forward gather
over the pure-spec controls of `AdaptiveNativeLabelControls`.
-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeStrideGather

open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeZeroGeneratedGather
open AdaptiveTape.NativeCompactLabelGeometry
open AdaptiveTape.NativeLinearMul (linearMulTally linearMulTally_tally)
open AdaptiveTape.NativeLinearMulJoin (linearTallyMul linearTallyMul_tally
  linearTallyMul_bounded_ex)
open AdaptiveTape.NativePacketFlatRead
open AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.AdaptivePacketNative

variable {cutoff parameter : ℕ}

/-!## §1. Runtime `S0` from `(headerVal p, tally b)` -/

/-- Input value for the stride assembly: the compact factor tallies
`((tally B, tally N), (tally R, tally C))`, the fragment tally, and the
real packet header value `(tally n, shape P, shape G, shape B)`.
Nominal `q`, `J`, `u`, `S0` are **not** fields of this input. -/
abbrev StrideInput :=
  ((Tally × Tally) × (Tally × Tally)) × Tally ×
    (Tally × List Tally × List Tally × List Tally)

/-- The tail count `S0 = 2^(n-b) * room G * 2^n * room B` as a tally,
computed from the header value and fragment tally by the checked
leaves of `genCtl`'s width chain minus the leading `2^b` factor:
`tallySub` (Easy), `tallyPow`, `roomTally`, and the output-linear
`linearTallyMul`. -/
def tailTallyOf (z : StrideInput) : Tally :=
  linearTallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)),
    linearTallyMul (roomTally z.2.2.2.2.1,
      linearTallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))

/-- On the real header value of a packet at fragment `b`, the computed
tail tally is exactly `tally (tailCount p b)`. -/
theorem tailTallyOf_live (p : OAI.Computability.NearSquareRoot.InterchangeROMBinary.Packet)
    (b : ℕ) (f : (Tally × Tally) × (Tally × Tally)) :
    tailTallyOf (f, tally b, headerVal p) = tally (tailCount p b) := by
  have hG : roomTally (shape p.G) = tally (room p.G) := room_shape p.G
  have hB : roomTally (shape p.B) = tally (room p.B) := room_shape p.B
  unfold tailTallyOf headerVal
  rw [tallySub_tally, tallyPow_eq, tallyPow_eq, hG, hB,
    linearTallyMul_tally, linearTallyMul_tally, linearTallyMul_tally]
  congr 1
  unfold tailCount
  ring

/-- **Bounded runtime generation of `S0`.** From `send z` to
`send (tailTallyOf z)`: projections of the parked header pieces
(Easy), the `tallySub` Easy leaf, `tallyPow_bounded`, `roomTally_bounded`,
and the output-linear `linearTallyMul_bounded_ex` leaves, assembled by
`boundedTask_pair` — the same assembly pattern as the checked
`genCtl_bounded`, restricted to the three-factor tail chain. -/
theorem tailTallyOf_bounded :
    ∃ t r, BoundedTask t r send (fun z : StrideInput => send (tailTallyOf z)) := by
  have hid : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z) :=
    ⟨fun _ => 0, fun i => (send i).count, BoundedTask.of_time Task.self⟩
  have hf : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z.2.1) :=
    apply_easy_bounded (fun z : StrideInput => z.2.1) (by fun_prop) hid
  have hn : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z.2.2.1) :=
    apply_easy_bounded (fun z : StrideInput => z.2.2.1) (by fun_prop) hid
  have hshapeG : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z.2.2.2.2.1) :=
    apply_easy_bounded (fun z : StrideInput => z.2.2.2.2.1) (by fun_prop) hid
  have hshapeB : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z.2.2.2.2.2) :=
    apply_easy_bounded (fun z : StrideInput => z.2.2.2.2.2) (by fun_prop) hid
  obtain ⟨tr, rr, hr⟩ := roomTally_bounded
  obtain ⟨tg, rg, hg⟩ := hshapeG
  have hroomG : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (roomTally z.2.2.2.2.1)) :=
    ⟨_, _, (hg.compose (hr.on (fun z : StrideInput => z.2.2.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tb, rb, hb⟩ := hshapeB
  have hroomB : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (roomTally z.2.2.2.2.2)) :=
    ⟨_, _, (hb.compose (hr.on (fun z : StrideInput => z.2.2.2.2.2))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tt, rt, ht⟩ := tallyPow_bounded
  obtain ⟨tnn, rnn, hnn⟩ := hn
  -- `hn` components are consumed below as `hnn`; keep a named copy for the pair
  have hpowN : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (tallyPow z.2.2.1)) :=
    ⟨_, _, (hnn.compose (ht.on (fun z : StrideInput => z.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  have hsubpair : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (z.2.2.1, z.2.1)) :=
    boundedTask_pair ⟨tnn, rnn, hnn⟩ hf
  have hsub : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (tallySub (z.2.2.1, z.2.1))) :=
    apply_easy_bounded tallySub tallySub_easy hsubpair
  obtain ⟨ts, rs, hs⟩ := hsub
  have hpowNB : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (tallyPow (tallySub (z.2.2.1, z.2.1)))) :=
    ⟨_, _, (hs.compose (ht.on (fun z : StrideInput => tallySub (z.2.2.1, z.2.1)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tlin, rlin, hlin, -, -⟩ := linearTallyMul_bounded_ex
  have hmul1 : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (linearTallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2))) := by
    obtain ⟨tp1, rp1, hp1⟩ := boundedTask_pair hpowN hroomB
    exact ⟨_, _, (hp1.compose
      (hlin.on (fun z : StrideInput =>
        (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  have hmul2 : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (linearTallyMul (roomTally z.2.2.2.2.1,
        linearTallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))) := by
    obtain ⟨tp2, rp2, hp2⟩ := boundedTask_pair hroomG hmul1
    exact ⟨_, _, (hp2.compose
      (hlin.on (fun z : StrideInput => (roomTally z.2.2.2.2.1,
        linearTallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2))))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tp3, rp3, hp3⟩ := boundedTask_pair hpowNB hmul2
  exact ⟨_, _, (hp3.compose
    (hlin.on (fun z : StrideInput => (tallyPow (tallySub (z.2.2.1, z.2.1)),
      linearTallyMul (roomTally z.2.2.2.2.1,
        linearTallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩

/-!## §2. Runtime `(q, u)` from compact factors + packet header -/

/-- The two live stride-control bytes computed from a `StrideInput`:
`q = B*N` and `u = J*S0`, both by the output-linear `linearMulTally`
(`J = R*C` is the second factor product, `S0` is `tailTallyOf`). -/
def liveControlsOf (z : StrideInput) : LiveControls :=
  (linearMulTally z.1.1,
    linearMulTally (linearMulTally z.1.2, tailTallyOf z))

/-- The computed bytes on a real stage input are exactly the pure-spec
bytes of `AdaptiveNativeLabelControls`: `q` by the checked compact
geometry value lemma, `u` by `labelStrideTally` times the runtime
`S0` above. -/
theorem liveControlsOf_eq (i : RectStageInput cutoff parameter) :
    liveControlsOf (compactLabelFactors i, tally i.fragment,
        headerVal i.packet.1) =
      ((labelHeaderControls i).1, (labelHeaderControls i).2.1) := by
  have hq : linearMulTally (compactLabelFactors i).1 =
      (labelHeaderControls i).1 := compactLabelPair_fst i
  have hJ : linearMulTally (compactLabelFactors i).2 =
      labelStrideTally i := compactLabelPair_snd i
  have htail : tailTallyOf (compactLabelFactors i, tally i.fragment,
        headerVal i.packet.1) =
      tally (tailCount i.packet.1 i.fragment) :=
    tailTallyOf_live i.packet.1 i.fragment _
  have hu : linearMulTally (labelStrideTally i,
        tally (tailCount i.packet.1 i.fragment)) =
      (labelHeaderControls i).2.1 := by
    simp [labelStrideTally, labelHeaderControls, linearMulTally_tally]
  unfold liveControlsOf
  rw [hq, hJ, htail, hu]

/-- **Bounded runtime generation of `(q, u)`.** From `send z` to
`send (liveControlsOf z)`: the two compact factor products by the
output-linear `linearMulTally_bounded` leaves (the same leaves behind
`compactLabel_runtime_bounded_family`, here kept inside the larger
input value), the `S0` chain of §1, and one further output-linear
product for `u = J*S0`, assembled by `boundedTask_pair`. -/
theorem liveControlsOf_bounded :
    ∃ t r, BoundedTask t r send
      (fun z : StrideInput => send (liveControlsOf z)) := by
  have hid : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z) :=
    ⟨fun _ => 0, fun i => (send i).count, BoundedTask.of_time Task.self⟩
  have hf1 : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z.1.1) :=
    apply_easy_bounded (fun z : StrideInput => z.1.1) (by fun_prop) hid
  have hf2 : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send z.1.2) :=
    apply_easy_bounded (fun z : StrideInput => z.1.2) (by fun_prop) hid
  have hmul : BoundedTask AdaptiveTape.NativeLinearMul.linearMulTime
      (fun p => (send p).count + AdaptiveTape.NativeLinearMul.linearMulTime p) send
      (fun p => send (linearMulTally p)) :=
    AdaptiveTape.NativeLinearMul.linearMulTally_bounded
  obtain ⟨t1, r1, h1⟩ := hf1
  have hq : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (linearMulTally z.1.1)) :=
    ⟨_, _, (h1.compose (hmul.on (fun z : StrideInput => z.1.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨t2, r2, h2⟩ := hf2
  have hJ : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (linearMulTally z.1.2)) :=
    ⟨_, _, (h2.compose (hmul.on (fun z : StrideInput => z.1.2))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tt, rt, ht⟩ := tailTallyOf_bounded
  have hu : ∃ t r, BoundedTask t r (send : StrideInput → Tree)
      (fun z => send (linearMulTally (linearMulTally z.1.2, tailTallyOf z))) := by
    obtain ⟨tp, rp, hp⟩ := boundedTask_pair hJ ⟨tt, rt, ht⟩
    exact ⟨_, _, (hp.compose
      (hmul.on (fun z : StrideInput => (linearMulTally z.1.2, tailTallyOf z)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  exact boundedTask_pair hq hu

/-!## §3. The zero-free job from a stage input, with proved conformance -/

/-- The index of the final command: a rectangular stage input with a
positive fragment (the `LeadingFragment` positivity the gather
requires; `fragment ≤ n` is the stage's own `fragmentFits`). -/
abbrev StrideStage (cutoff parameter : ℕ) : Type :=
  { i : RectStageInput cutoff parameter // 0 < i.fragment }

/-- The zero-free gather job of a stage input: `b` is the stage's own
fragment, `(q, u)` are the pure-spec bytes of
`AdaptiveNativeLabelControls` ( §2 proves the runtime assembly emits
exactly these), and the packet is the stage's real packet. -/
def strideJob (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    ZeroGeneratedJob where
  b := i.fragment
  lu := ((labelHeaderControls i).1, (labelHeaderControls i).2.1)
  packet := ⟨i.packet.1, ⟨hfrag, i.fragmentFits⟩,
    ⟨(labelHeaderControls_conform i).1, (labelHeaderControls_conform i).2.1⟩⟩

/-- **Conformance of the assembled job is proved, not assumed.** The
fit/cover conjuncts of `LiveCtlConform` are the first two conjuncts of
`labelHeaderControls_conform` (the pure spec's `Geometry.Valid`
discharge at word `S0`); the generated header triple fed to the
parent gather conforms by `generatedJob_conforms`, its zero slot
being the live-packet peek `zeroTallyOf`, not a hypothesis. -/
theorem strideJob_liveCtlConform (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) :
    LiveCtlConform i.packet.1 i.fragment (strideJob i hfrag).lu :=
  (strideJob i hfrag).packet.property.2

theorem strideJob_headerCtlConform (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) :
    HeaderCtlConform i.packet.1 i.fragment
      (jobOfZeroGenerated (strideJob i hfrag)).hc :=
  generatedJob_conforms (strideJob i hfrag)

/-- The header triple the gather actually consumes from `strideJob` is
exactly the pure-spec `labelHeaderControls i`: the `(q, u)` slots by
construction, and the zero slot because the live-packet peek
`zeroTallyOf` is `tally p.w` (`zeroTallyOf_eq` on the live bank). -/
theorem strideJob_hc_eq (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) :
    (jobOfZeroGenerated (strideJob i hfrag)).hc = labelHeaderControls i := by
  have hz : zeroTallyOf i.packet.1 = tally i.packet.1.w :=
    zeroTallyOf_eq i.packet.1 (rows_count_pos (strideJob i hfrag))
  show headerOf (strideJob i hfrag) = labelHeaderControls i
  unfold headerOf strideJob labelHeaderControls
  simp only [hz]

/-- Hence the controls the gather generates from `strideJob` are
exactly the pure-spec full controls `labelFullControls i`
(`AdaptiveNativeLabelControls`): same `(q, u, zeroW)` bytes, same
generated `P`/`w` from `genCtl_live`. -/
theorem strideJob_fullControls_eq (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) :
    genCtl ((jobOfZeroGenerated (strideJob i hfrag)).hc, tally i.fragment,
        headerVal i.packet.1) =
      labelFullControls i := by
  rw [strideJob_hc_eq]
  rfl

/-!## §4. Assembly value and its bounded task -/

/-- The assembly input value: the stride input (compact factors,
fragment tally, real packet header value) parked with the packet's
encoded bit rows. Its `send` is exactly the final command's input
tree below — the header value occurs once (the packet's description
tree), as in the checked `genInputOf_send_fork`. -/
abbrev StrideAssemblyInput :=
  StrideInput × List (List Tally)

/-- Assembly on values: emit `(q, u)` from §2, pass the fragment tally
through, and re-park the packet header value as the description tree
in front of the untouched encoded rows — the encoded pair
`(send (headerVal p), bitRows p) = encodedPair p` the zero-generated
gather's stage A consumes. -/
def strideAssemblyValue (w : StrideAssemblyInput) :
    LiveControls × Tally × (Tree × List (List Tally)) :=
  (liveControlsOf w.1, w.1.2.1, (send w.1.2.2, w.2))

/-- On a real stage input the assembled value is exactly the
zero-free gather's stage-A input value for `strideJob`: `(q, u)` by
`liveControlsOf_eq`, the description tree by definition of
`encodedPair`/`headerVal`. -/
theorem strideAssemblyValue_job (i : RectStageInput cutoff parameter)
    (hfrag : 0 < i.fragment) :
    strideAssemblyValue
        ((compactLabelFactors i, tally i.fragment, headerVal i.packet.1),
          bitRows i.packet.1) =
      ((strideJob i hfrag).lu, tally (strideJob i hfrag).b,
        encodedPair i.packet.1) := by
  have hdesc : i.packet.1.description = send (headerVal i.packet.1) := by
    simp only [headerVal,
      OAI.Computability.NearSquareRoot.InterchangeROMBinary.Packet.description,
      OAI.Computability.NearSquareRoot.InterchangeROMBinary.header, send_prod]
  unfold strideAssemblyValue encodedPair
  rw [hdesc, liveControlsOf_eq]
  simp only [strideJob]

/-- **Bounded assembly.** From `send w` to
`send (strideAssemblyValue w)`: the `(q, u)` generation of §2 on the
projected stride input, Easy projections for the fragment tally, the
header-value serialization (the description tree; `send` on a `Tree`
component is the identity, `send_tree`) and the rows, assembled by
`boundedTask_pair`. -/
theorem strideAssemblyValue_bounded :
    ∃ t r, BoundedTask t r send
      (fun w : StrideAssemblyInput => send (strideAssemblyValue w)) := by
  have hid : ∃ t r, BoundedTask t r (send : StrideAssemblyInput → Tree)
      (fun w => send w) :=
    ⟨fun _ => 0, fun i => (send i).count, BoundedTask.of_time Task.self⟩
  -- `(q, u)` bytes: projection to the stride input, then §2.
  have hfst : ∃ t r, BoundedTask t r (send : StrideAssemblyInput → Tree)
      (fun w => send w.1) :=
    apply_easy_bounded (fun w : StrideAssemblyInput => w.1) (by fun_prop) hid
  obtain ⟨tfst, rfst, hfst'⟩ := hfst
  obtain ⟨tlu, rlu, hlu0⟩ := liveControlsOf_bounded
  have hlu : ∃ t r, BoundedTask t r (send : StrideAssemblyInput → Tree)
      (fun w => send (liveControlsOf w.1)) :=
    ⟨_, _, (hfst'.compose (hlu0.on (fun w : StrideAssemblyInput => w.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  -- Fragment tally: Easy projection.
  have htb : ∃ t r, BoundedTask t r (send : StrideAssemblyInput → Tree)
      (fun w => send w.1.2.1) :=
    apply_easy_bounded (fun w : StrideAssemblyInput => w.1.2.1) (by fun_prop) hid
  -- Description tree component: the header-value projection, serialized.
  have hhead0 : ∃ t r, BoundedTask t r (send : StrideAssemblyInput → Tree)
      (fun w => send w.1.2.2) :=
    apply_easy_bounded (fun w : StrideAssemblyInput => w.1.2.2)
      (by fun_prop) hid
  have hhead : ∃ t r, BoundedTask t r (send : StrideAssemblyInput → Tree)
      (fun w => send (send w.1.2.2)) := hhead0
  -- Encoded rows: Easy projection.
  have hrows : ∃ t r, BoundedTask t r (send : StrideAssemblyInput → Tree)
      (fun w => send w.2) :=
    apply_easy_bounded (fun w : StrideAssemblyInput => w.2) (by fun_prop) hid
  exact boundedTask_pair hlu (boundedTask_pair htb (boundedTask_pair hhead hrows))

/-- The assembly input value of a stage input serializes to the final
command's input tree: the nested `send` of `((factors, tally b,
headerVal), bitRows)` — compact factor bytes, the fragment tally, the
real packet description tree and its encoded rows, in that order; no
nominal `q`, `J`, `u`, `S0` or `zeroW` anywhere in it. (Stated in
`send`-of-value form: `send` of a right-nested tuple is not
defeq to the right-nested `Tree.fork` tree, checked pattern
`genInputOf_send_fork`.) -/
theorem strideAssemblyInput_send (j : StrideStage cutoff parameter) :
    send ((compactLabelFactors j.1, tally j.1.fragment,
        headerVal j.1.packet.1), bitRows j.1.packet.1) =
      Tree.fork (send (compactLabelFactors j.1, tally j.1.fragment,
          headerVal j.1.packet.1))
        (send (bitRows j.1.packet.1)) :=
  send_prod _

/-!## §5. The composed command -/

/-- **The native gather stride, composed in one command.** From one
input tree — compact header factor bytes `((tally B, tally N),
(tally R, tally C))`, the fragment tally `tally b` and the real
packet header value, parked in front of the packet's encoded rows
(no nominal `q`, `J`, `u`, `S0` or `zeroW` supplied) — a single
bounded task:

1. generates `q = B*N` and `J = R*C` (the checked
   `linearMulTally` leaves behind `compactLabel_runtime_bounded_family`),
2. generates `S0 = tailCount p b` at runtime from the packet's own
   header value and `tally b` (§1), then `u = J*S0` by one more
   output-linear product (§2),
3. feeds `(q, u, tally b, packet)` into the checked zero-generated
   forward gather (`forward_command_zero_generated_bounded`), whose
   conformance is proved in §3 from the pure spec
   `labelHeaderControls_conform`,

and outputs `send (forwardLabels p b (labelFullControls i))` — the
forward gather over exactly the pure-spec controls of
`AdaptiveNativeLabelControls`. -/
theorem stride_gather_bounded :
    ∃ t s, BoundedTask t s
      (fun j : StrideStage cutoff parameter =>
        send ((compactLabelFactors j.1, tally j.1.fragment,
          headerVal j.1.packet.1), bitRows j.1.packet.1))
      (fun j => send (forwardLabels j.1.packet.1 j.1.fragment
        (labelFullControls j.1))) := by
  obtain ⟨tg, rg, hg⟩ := forward_command_zero_generated_bounded
  obtain ⟨tA, rA, hA0⟩ := strideAssemblyValue_bounded
  -- Stage A reindexed to stage inputs, conformed to the input tree
  -- and to the zero-free gather's input for `strideJob`.
  have hA := hA0.on (fun j : StrideStage cutoff parameter =>
    ((compactLabelFactors j.1, tally j.1.fragment, headerVal j.1.packet.1),
      bitRows j.1.packet.1))
  have hA' := hA.conform (fun _ => rfl) (fun _ => rfl)
    (fun j => strideAssemblyInput_send j)
    (fun j => congrArg send (strideAssemblyValue_job j.1 j.2))
  -- Stage B: the zero-generated gather over `strideJob`, conformed
  -- from `zeroFreeInput (strideJob j)` to the stage-A output tree.
  have hB := hg.on (fun j : StrideStage cutoff parameter =>
    strideJob j.1 j.2)
  have hB' := hB.conform (fun _ => rfl) (fun _ => rfl)
    (fun j => (zeroFreeInput_eq_send (strideJob j.1 j.2)).symm)
    (fun j => by rw [strideJob_hc_eq j.1 j.2])
  exact ⟨_, _, hA'.compose hB'⟩

/-! ## Runtime controls through the actual signed join. -/

open AdaptiveTape.NativePacketSignedStage
open AdaptiveTape.NativeLiveSignedJoin (signedJoin)
open AdaptiveTape.NativeLabelPrepLinear (signedJoin_linearPrep_bounded)

noncomputable def strideInput (j : StrideStage cutoff parameter) : Tree :=
  send ((compactLabelFactors j.1, tally j.1.fragment, headerVal j.1.packet.1),
    bitRows j.1.packet.1)

noncomputable def strideLabels (j : StrideStage cutoff parameter) : List Label :=
  forwardLabels j.1.packet.1 j.1.fragment (labelFullControls j.1)

abbrev RectInputs (cutoff parameter : ℕ) := StrideStage cutoff parameter ×
    StrideStage cutoff parameter × StrideStage cutoff parameter

abbrev RectSignedJob (cutoff parameter : ℕ) :=
  (OAI.Computability.IntegerMultiplication.Bits.Word ×
    OAI.Computability.IntegerMultiplication.Bits.Word × Tally) × RectInputs cutoff parameter

noncomputable def strideSignedInput (x : RectSignedJob cutoff parameter) : Tree :=
  .fork (send x.1) (.fork (strideInput x.2.1)
    (.fork (strideInput x.2.2.1) (strideInput x.2.2.2)))

noncomputable def strideLabelBank (x : RectSignedJob cutoff parameter) : LabelBankInput :=
  (x.1, strideLabels x.2.1, strideLabels x.2.2.1, strideLabels x.2.2.2)

/-- Generate all five gather controls on each actual packet and produce the
three label banks, parking the modulus, pivot, and runtime label. -/
theorem strideLabelBank_bounded :
    ∃ (t s : RectSignedJob cutoff parameter → ℕ), BoundedTask t s strideSignedInput
      (fun x => send (strideLabelBank x)) := by
  obtain ⟨t, s, h⟩ := stride_gather_bounded (cutoff := cutoff) (parameter := parameter)
  change BoundedTask t s strideInput (fun j => send (strideLabels j)) at h
  let L : RectInputs cutoff parameter → Tree := fun x => send (strideLabels x.1)
  let M : RectInputs cutoff parameter → Tree := fun x => send (strideLabels x.2.1)
  let R : RectInputs cutoff parameter → Tree := fun x =>
    .fork (strideInput x.2.1) (strideInput x.2.2)
  have h₁ := (h.on (fun x : RectInputs cutoff parameter => x.1)).left R
  have h₂ := ((h.on (fun x : RectInputs cutoff parameter => x.2.1)).left
    (fun x => strideInput x.2.2)).right L
  have h₃ := ((h.on (fun x : RectInputs cutoff parameter => x.2.2)).right M).right L
  exact ⟨_, _, (((h₁.compose h₂).compose h₃).on
    (fun x : RectSignedJob cutoff parameter => x.2)).right (fun x => send x.1)⟩

/-- A single command generates all five gather controls on each actual
packet from its compact factors, explicit fragment tally, and packet tree;
it then selects the runtime label and runs the metered signed join.
The modulus and pivot words are still inputs and the composite clock
is not yet bounded by the production sharp rate. -/
theorem strideSigned_bounded :
    ∃ (t s : RectSignedJob cutoff parameter → ℕ), BoundedTask t s strideSignedInput
      (fun x => send (signedJoin (selectJoinInput (strideLabelBank x)))) := by
  obtain ⟨_, _, hg⟩ := strideLabelBank_bounded (cutoff := cutoff) (parameter := parameter)
  have hp : Computes size selectJoinInput := selectJoinInput_easy
  obtain ⟨_, _, _, _, hj⟩ := signedJoin_linearPrep_bounded
  exact ⟨_, _, (hg.compose ((BoundedTask.of_time hp).on strideLabelBank)).compose
    (hj.on (selectJoinInput ∘ strideLabelBank))⟩

#print axioms strideSigned_bounded

#print axioms tailTallyOf_live
#print axioms tailTallyOf_bounded
#print axioms liveControlsOf_eq
#print axioms liveControlsOf_bounded
#print axioms strideJob_liveCtlConform
#print axioms strideJob_headerCtlConform
#print axioms strideJob_hc_eq
#print axioms strideJob_fullControls_eq
#print axioms strideAssemblyValue_job
#print axioms strideAssemblyValue_bounded
#print axioms strideAssemblyInput_send
#print axioms stride_gather_bounded

end AdaptiveTape.NativeStrideGather
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
