/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeStageWire
import AdaptiveNativeSlotClock

namespace AdaptiveTape.PackedSignedClock.Stream.Slot

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec AdaptiveTape.InterchangePivotHeader

noncomputable section

/-- The production fragment is an earlier-field digit, followed by the
remaining earlier bits, the middle spectators, the later field and the tail. -/
def fragmentSuffix (p : Packet) (fragment : ℕ) : ℕ :=
  2 ^ (p.n - fragment) * room p.G * 2 ^ p.n * room p.B

/-- Physical row rank with the earlier leading fragment singled out. -/
def leadingRank (suffixCard fragmentCard pre fragment suffix : ℕ) : ℕ :=
  (pre * fragmentCard + fragment) * suffixCard + suffix

/-- Advancing the earlier leading fragment takes a whole suffix block. -/
theorem leadingRank_step (S L p b s : ℕ) :
    leadingRank S L p (b + 1) s = leadingRank S L p b s + S := by
  unfold leadingRank
  ring

/-- The existing square clock can identify its two selectors with the two
physical digits only when they both have the same radix. -/
theorem square_axes_iff (i : Input) (R C : ℕ) :
    R = i.side ∧ C = i.side ↔ R = C ∧ R = i.side := by omega

/-- The clock's contiguous stripes advance by one row within a stripe.
The physical leading digit agrees with this step only for a singleton suffix. -/
theorem leading_contiguous_iff (S L p b s : ℕ) :
    leadingRank S L p (b + 1) s = leadingRank S L p b s + 1 ↔ S = 1 := by
  rw [leadingRank_step]
  omega

/-- Mixed-radix address inside a production batch. The term in parentheses
selects the label and then the shift. The clock digit varies fastest. -/
theorem batch_digit (N R C batch label shift clock : ℕ) :
    batch * (N * (R * C)) + label * (R * C) + (shift * C + clock) =
    ((batch * N + label) * R + shift) * C + clock := by ring

/-- One actual clock-run input indexed by the shared stage wire. The compact
stage parameters supply the label count, and the geometry supplies the slice.
The separate prefix ruler is charged separately by the caller. -/
structure StageInput (cutoff parameter : ℕ) where
  packet : WidePacket cutoff
  fragment : ℕ
  reserve : ℕ
  params : StageParams
  coefficients : Coefficients
  fragmentFits : fragment ≤ packet.1.n
  slotFits : reserve + interchangeArity parameter packet.1.n + reserve ≤ packet.1.n - fragment
  wordPositive : 0 < packet.1.w
  labelsPositive : 0 < params.2.2.2.2.2.1.length
  sidePositive : 0 < coefficients.2.2.2.1.length
  sameRanks : coefficients.2.2.2.2.length = coefficients.2.2.2.1.length
  batchFits : params.2.2.2.2.2.1.length *
    (coefficients.2.2.2.1.length * coefficients.2.2.2.1.length) ≤ 2 ^ fragment

namespace StageInput
variable {cutoff parameter : ℕ}

def core (i : StageInput cutoff parameter) : Input :=
  ⟨i.packet.1, parameter, i.fragment, i.reserve, i.params.2.2.2.2.2.1.length,
    i.coefficients, i.fragmentFits, i.slotFits, i.wordPositive, i.labelsPositive,
    i.sidePositive, i.sameRanks, i.batchFits⟩

def wire (i : StageInput cutoff parameter) : StageHeader :=
  stageWire i.packet i.fragment i.reserve i.params

abbrev child (i : StageInput cutoff parameter) := i.core.child

/-- Count records by a linear ruler scan, independently of stage arithmetic. -/
theorem rowRuler (i : StageInput cutoff parameter) :
    ruler (packetRows i.child) = tally (i.core.prefixes * i.core.live) := by
  rw [← recover_tally (ruler (packetRows i.child)), ruler_length, slotRows, packetRows_count]
  exact congrArg tally (by
    change i.packet.1.rows.count = _
    rw [show i.packet.1.rows.count = room i.packet.1.P * 2^i.packet.1.n *
        room i.packet.1.G * 2^i.packet.1.n * room i.packet.1.B by
      simp only [Packet.rows, stock, Loom.Path, Board, Series.count_cart, space,
        show ∀ k, room (field 2 k) = 2^k from fun k => (space _).symm.trans (lineSize _ _)]
      ring]
    have split : (2 : ℕ)^i.packet.1.n = 2^(i.packet.1.n-i.fragment) * 2^i.fragment := by
      rw [← pow_add, Nat.sub_add_cancel i.fragmentFits]
    conv_lhs => rw (occs := [1]) [split]
    dsimp only [core, Input.prefixes, Input.live]
    ring)

/-- Extract the live label ruler without computing a second stage schedule. -/
def labels (h : StageHeader) : Tally := h.2.2.2.2.2.2.1

theorem labels_wire (i : StageInput cutoff parameter) : labels i.wire = tally i.core.labels :=
  (recover_tally _).symm

/-- Project the label field from the serialized stage header while carrying
only the already materialized rulers and coefficient wire. -/
def prepare (x : StageHeader × (Tally × Tally × Tally) × Coefficients) : Header :=
  ((x.2.1.1, x.2.1.2.1, labels x.1, x.2.1.2.2), x.2.2)

/-- The existing clock command on the shared wire and actual slot child. -/
theorem run (cutoff parameter : ℕ) : ∃ time space : StageInput cutoff parameter → ℕ,
    BoundedTask time space
      (fun i => (send (i.wire, (tally i.core.prefixes, tally i.core.live, tally i.child.w),
        i.coefficients)).fork (AdaptivePacketNative.input i.child))
      (fun i => send (flatSourceReadback i.core.source)) := by
  obtain ⟨_, _, task⟩ := Input.run
  have project : Easy prepare := by unfold prepare labels; fun_prop
  let front := (BoundedTask.of_time (project.on (fun i : StageInput cutoff parameter =>
    (i.wire, (tally i.core.prefixes, tally i.core.live, tally i.child.w), i.coefficients)))).left
      (fun i => AdaptivePacketNative.input i.child)
  refine ⟨_, _, front.compose ((task.on core).conform (fun _ => rfl) (fun _ => rfl) (fun i => ?_) (fun _ => rfl))⟩
  unfold prepare
  rw [labels_wire]
  rfl

#print axioms leadingRank_step
#print axioms leading_contiguous_iff
#print axioms square_axes_iff
#print axioms batch_digit
#print axioms rowRuler
#print axioms run

end StageInput
end
end AdaptiveTape.PackedSignedClock.Stream.Slot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
