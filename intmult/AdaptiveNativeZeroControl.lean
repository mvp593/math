/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveFragment

/-! # Native zero control: `zeroW = tally p.w` peeked from the first live row

The open producer obligation (§9 of `AdaptiveNativeLiveFragment`): the
third component (`zeroW`, `ctl.2.2.1`) of the five-tally
`ForwardControls` is a parked explicit byte, and `ControlsConform`
never fixes it. The §9 placeholder `ForwardZeroWidth p ctl`
(`ctl.2.2.1.length = p.w`) is exactly the missing conformance.

This file derives the byte *computationally* from a real native
packet, with no ghost `p.w` supplied anywhere:

* [`bankZeroTally`] peeks only the **first** row of a decoded row
  bank and returns `tally (firstRow.length)` (empty bank ↦ `tally 0`,
  explicit guard). No whole-bank validation pass: width uniformity
  of the live bank is already a theorem (`flatRows_uniform`, via
  `p.exactWidth`), so a single peek suffices for soundness on real
  packets. This is the instruction's preferred shape — "peeking
  first live row once over validating entire bank".
* [`bankZeroTally_easy`] prices the peek from the `Easy` ABI
  (`Easy.listCase` head + `Easy.ruler` length-as-tally).
* The bounded command ([`zeroW_bounded_live`]) runs over the
  conforming subtype `{p : Packet // 0 < p.rows.count}` (the
  `LeadingFragment` regime discharges this by
  [`flatRows_length_ne_zero`]): from the real native packet input
  `AdaptivePacketNative.input p` (tree) to `send (tally p.w)`, in
  time/space linear in the packet's own
  `AdaptivePacketDirect.volume`, with the explicit constant pair
  `(6, 13)` already checked for `flat_read_bounded` and inherited
  from `encodedPair_size_add_one_le`. Derivation path:
  `input p = send (encodedPair p)` (`nativeInput_eq`), decode the
  encoded rows with `decodeRowsOnly` (live rows intact,
  `decodeRowsOnly_bitRows`), peek the head row, ruler it.
* Exactness is `flatRows_uniform` applied to the single head row:
  `bankZeroTally (flatRows p) = tally p.w` (theorem
  [`bankZeroTally_flatRows`]); hence `ForwardZeroWidth` discharges
  and `zeroOfControls ctl = zeroRecord p` for any `ctl` carrying the
  derived byte ([`forwardZeroWidth_of_zeroTally`],
  [`zeroOfControls_eq_zeroRecord_of_zeroTally`]).

Guard honesty: on an **empty** bank `bankZeroTally` returns
`tally 0`. For a real packet the bank is empty iff
`p.rows.count = 0` (`flatRows_length`); the bounded command is
therefore stated over the live subtype, never silently claiming
`tally 0 = tally p.w`. [`zeroW_of_input_empty`] records the empty
value explicitly.

Cost summary (in the file's own lemmas, not wall-clock): the peek
stage is `Easy` (linear in the size of the decoded bank input, but
consulting only the head row); `zeroW_bounded_live` is `O(volume p)`
time and space with constants `(6, 13)` via `BoundedTask.bound`.
-/

namespace AdaptiveTape.NativeZeroControl

open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativePacketFlatRead
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.AdaptivePacketNative
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication.Strip

/-! ## The peek: `tally` of the first row's length -/

/-- Derive the record-width tally from a row bank by peeking at its
first row only. Empty bank ↦ `tally 0` (explicit guard; soundness
for real packets needs a live row, see `flatRows_length_ne_zero`). -/
def bankZeroTally (rows : List (List Bool)) : Tally :=
  tally (rows.headD []).length

theorem bankZeroTally_nil : bankZeroTally ([] : List (List Bool)) = tally 0 := rfl

theorem bankZeroTally_cons (r : List Bool) (rs : List (List Bool)) :
    bankZeroTally (r :: rs) = tally r.length := rfl

theorem bankZeroTally_length (rows : List (List Bool)) :
    (bankZeroTally rows).length = (rows.headD []).length := by
  simp [bankZeroTally]

/-- The peek is `Easy`: head row (`Easy.listCase`), then its length as
a tally (`Easy.ruler`). One head consultation; no bank traversal. -/
theorem bankZeroTally_easy : Easy bankZeroTally := by
  have hhead : Easy (fun rows : List (List Bool) => rows.headD []) := by
    have exactHead :
        (fun rows : List (List Bool) => rows.headD []) =
          fun rows => rows.casesOn [] (fun row _ => row) := by
      funext rows
      cases rows <;> rfl
    rw [exactHead]
    exact Easy.listCase [] Easy.fst
  have heq : (bankZeroTally : List (List Bool) → Tally) =
      fun rows => ruler (rows.headD []) := by
    funext rows
    induction rows with
    | nil => rfl
    | cons r rs => simp [bankZeroTally, ruler, tally]
  rw [heq]
  exact Easy.ruler hhead

/-! ## Exactness on a real packet: the head row has width `p.w` -/

/-- **Exact equality:** on the live bank of a real packet with at
least one row, the peeked tally is exactly `tally p.w`. Soundness is
`flatRows_uniform` (stage-verified, from `p.exactWidth`) applied to
the single head row — width uniformity of the whole bank is already
proved, so no validation pass over the bank is performed or needed. -/
theorem bankZeroTally_flatRows (p : Packet) (hne : 0 < p.rows.count) :
    bankZeroTally (flatRows p) = tally p.w := by
  have hlen : (flatRows p).length ≠ 0 := by
    rw [flatRows_length]
    exact Nat.pos_iff_ne_zero.mp hne
  obtain ⟨r, rs, hr⟩ : ∃ r rs, flatRows p = r :: rs := by
    cases h : flatRows p with
    | nil => rw [h] at hlen; exact absurd rfl hlen
    | cons r rs => exact ⟨r, rs, rfl⟩
  have hrw : r.length = p.w :=
    flatRows_uniform p r (by rw [hr]; simp)
  rw [hr, bankZeroTally_cons, hrw]

/-- Nonemptiness of the live bank under a leading fragment (room
argument as in `forwardInput_conforms`): `p.rows.count` factors as
`prefixCount p * liveWidthStock p b`, both factors positive. -/
theorem flatRows_length_ne_zero (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (hpos : LeadingFragment p b) :
    (flatRows p).length ≠ 0 := by
  rw [flatRows_length, stock_count_factor p b hb]
  have hP : 0 < prefixCount p := by
    unfold prefixCount
    rw [Dims.space]
    exact room_pos_of_admissible p p.P (fun d hd =>
      (p.admissible d (by simp [hd])).1)
  exact Nat.mul_ne_zero (Nat.pos_iff_ne_zero.mp hP)
    (Nat.pos_iff_ne_zero.mp (liveWidthStock_pos p b hpos))

/-- Exactness under the standing `ForwardJob`/`HeaderJob` regime. -/
theorem bankZeroTally_flatRows_leading (p : Packet) (b : ℕ) (hb : b ≤ p.n)
    (hpos : LeadingFragment p b) :
    bankZeroTally (flatRows p) = tally p.w :=
  bankZeroTally_flatRows p
    (Nat.pos_of_ne_zero (by
      rw [← flatRows_length]; exact flatRows_length_ne_zero p b hb hpos))

/-- The empty-bank value, stated explicitly (never conflated with
`tally p.w`): payload packets with `p.rows.count = 0` derive
`tally 0`, and the bounded command below excludes them by subtype. -/
theorem zeroW_of_input_empty (p : Packet) (hempty : p.rows.count = 0) :
    bankZeroTally (flatRows p) = tally 0 := by
  have hr : flatRows p = [] := by
    have hlen : (flatRows p).length = 0 := by rw [flatRows_length, hempty]
    cases h : flatRows p with
    | nil => rfl
    | cons r rs => simp [h] at hlen
  rw [hr, bankZeroTally_nil]

/-! ## Bridge to the existing control ABI -/

/-- With the derived byte at `ctl.2.2.1`, the §9 width condition
`ForwardZeroWidth` is discharged (length form). -/
theorem forwardZeroWidth_of_zeroTally (p : Packet) (ctl : ForwardControls)
    (h : ctl.2.2.1 = bankZeroTally (flatRows p))
    (hne : 0 < p.rows.count) :
    ForwardZeroWidth p ctl := by
  unfold ForwardZeroWidth
  rw [h, bankZeroTally_flatRows p hne, tally_length]

/-- Semantic form: the controls' zero record is exactly the packet's
zero record when the byte is the derived tally. -/
theorem zeroOfControls_eq_zeroRecord_of_zeroTally (p : Packet)
    (ctl : ForwardControls) (hne : 0 < p.rows.count)
    (h : ctl.2.2.1 = bankZeroTally (flatRows p)) :
    zeroOfControls ctl = zeroRecord p := by
  unfold zeroOfControls zeroRecord
  rw [h, bankZeroTally_flatRows p hne, tally_length]

/-- The derived byte satisfies the §9 conformance slot
`hc.2.2.length = p.w` of `HeaderCtlConform` (which `genCtl` passes
through at component 3). -/
theorem zeroTally_headerConform (p : Packet) (hne : 0 < p.rows.count) :
    (bankZeroTally (flatRows p)).length = p.w := by
  rw [bankZeroTally_flatRows p hne, tally_length]

/-! ## Consolidated bridge: `genCtl` with the derived zero byte -/

/-- The §9a generated controls with component 3 (`zeroW`) replaced by
the bank-derived tally, instead of the parked explicit byte
`hc.2.2`. This is exactly `genCtl`'s output shape
(`genCtl_live`: `(hc.1, hc.2.1, hc.2.2, tally (prefixCount p),
tally (liveWidthStock p b))`) with the third slot derived. -/
def genCtlDerivedZero (p : Packet) (b : ℕ) (hc : HeaderControls) :
    ForwardControls :=
  (hc.1, hc.2.1, bankZeroTally (flatRows p),
    tally (prefixCount p), tally (liveWidthStock p b))

/-- The derived controls conform in full: the `P`/`w` slots by
`tally_length` (as in `genCtl_conforms`), the fit/cover slots are the
named hypotheses on `(hc.1, hc.2.1)`, and — unlike `genCtl_conforms`,
which needs `hc.2.2.length = p.w` from `HeaderCtlConform` — the
zero-width slot is *proved* here from the live bank. -/
theorem genCtlDerivedZero_conforms (p : Packet) (b : ℕ) (hc : HeaderControls)
    (hb : b ≤ p.n) (hpos : LeadingFragment p b)
    (hfit : hc.2.1.length ≤ liveWidthStock p b)
    (hcover : hc.1.length * hc.2.1.length ≤ 2 * liveWidthStock p b) :
    ControlsConform p b (genCtlDerivedZero p b hc) ∧
      ForwardZeroWidth p (genCtlDerivedZero p b hc) ∧
      zeroOfControls (genCtlDerivedZero p b hc) = zeroRecord p := by
  have hne : 0 < p.rows.count :=
    Nat.pos_of_ne_zero (by
      rw [← flatRows_length]
      exact flatRows_length_ne_zero p b hb hpos)
  refine ⟨⟨by simp [genCtlDerivedZero, tally_length],
    by simp [genCtlDerivedZero, tally_length], rfl, rfl, hfit, hcover⟩,
    ?_, ?_⟩
  · exact forwardZeroWidth_of_zeroTally p _ rfl hne
  · exact zeroOfControls_eq_zeroRecord_of_zeroTally p _ hne rfl

/-! ## The bounded command: native packet tree ↦ `send (tally p.w)` -/

/-- The runtime derivation on the encoded-pair value: decode the
encoded rows to whole records (`decodeRowsOnly`, live bank intact),
then peek. On `encodedPair p` this is `tally p.w` whenever the bank
is live (theorem below). -/
def zeroTallyOfEncoded (z : Tree × List (List Tally)) : Tally :=
  bankZeroTally (decodeRowsOnly z.2)

theorem zeroTallyOfEncoded_easy : Easy zeroTallyOfEncoded :=
  (Easy.snd.compose decodeRowsOnly_easy).compose bankZeroTally_easy

theorem zeroTallyOfEncoded_encodedPair (p : Packet) (hne : 0 < p.rows.count) :
    zeroTallyOfEncoded (encodedPair p) = tally p.w := by
  unfold zeroTallyOfEncoded
  rw [show (encodedPair p).2 = bitRows p from rfl, decodeRowsOnly_bitRows]
  exact bankZeroTally_flatRows p hne

/-- **Bounded derivation of `zeroW`.** From the real native packet
input `AdaptivePacketNative.input p` (no ghost `p.w` anywhere in the
input; the tally is computed from the first live row) to
`send (tally p.w)`, over the live-packet subtype
`{p : Packet // 0 < p.rows.count}` (discharged in the
`LeadingFragment` regime by `flatRows_length_ne_zero`), in time and
space linear in the packet's own `AdaptivePacketDirect.volume` —
constants `(6, 13)`, the exact budget shape already checked for
`flat_read_bounded`, inherited from `encodedPair_size_add_one_le`. -/
theorem zeroW_bounded_live :
    BoundedTask (fun p : {p : Packet // 0 < p.rows.count} =>
        AdaptivePacketDirect.volume p.val)
      (fun p : {p : Packet // 0 < p.rows.count} =>
        AdaptivePacketDirect.volume p.val)
      (fun p => AdaptivePacketNative.input p.val)
      (fun p => send (tally p.val.w)) := by
  have task : Task
      (fun p : {p : Packet // 0 < p.rows.count} =>
        (AdaptivePacketNative.input p.val).count)
      (fun p => AdaptivePacketNative.input p.val)
      (fun p => send (tally p.val.w)) :=
    (zeroTallyOfEncoded_easy.on
      (fun p : {p : Packet // 0 < p.rows.count} => encodedPair p.val)).conform
      (fun p => by rw [nativeInput_eq p.val]; rfl)
      (fun p => (nativeInput_eq p.val).symm)
      (fun p => by
        rw [zeroTallyOfEncoded_encodedPair p.val p.property])
  refine (BoundedTask.of_time task).bound 6 13 ?_ ?_
  · intro p
    have hcount : (send (encodedPair p.val)).count + 1 ≤
        6 * (AdaptivePacketDirect.volume p.val + 1) :=
      encodedPair_size_add_one_le p.val
    rw [nativeInput_eq p.val]
    exact hcount
  · intro p
    have hcount : (send (encodedPair p.val)).count + 1 ≤
        6 * (AdaptivePacketDirect.volume p.val + 1) :=
      encodedPair_size_add_one_le p.val
    show (AdaptivePacketNative.input p.val).count +
        (AdaptivePacketNative.input p.val).count + 1 ≤
      13 * (AdaptivePacketDirect.volume p.val + 1)
    rw [nativeInput_eq p.val]
    omega

#print axioms bankZeroTally_flatRows
#print axioms zeroTallyOfEncoded_encodedPair
#print axioms genCtlDerivedZero_conforms
#print axioms zeroW_bounded_live
#print axioms AdaptiveTape.NativeZeroControl.genCtlDerivedZero_conforms

end AdaptiveTape.NativeZeroControl

#print axioms AdaptiveTape.NativeZeroControl.zeroW_bounded_live
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
