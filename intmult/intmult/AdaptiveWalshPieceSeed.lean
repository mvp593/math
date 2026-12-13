/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveLivePacket
import AdaptiveWalshTapeRepairRows
import AdaptiveWalshTapeRepairPredictors
import OAI.Computability.NearSquareRoot.PhysicalWalshNodeHeader

/-! # Spectral seed passer for the Walsh piece wire stage

`WalshPieceNodeInput.wireProducer` must turn the live packet `(wire, records)`
into the repair header, the routed corrections and the coefficient list, while
carrying the record bank to the inner stage. A single command sees only the
tape, so data-dependent checks and bank contents cannot be recovered from the
shape header: the stage has to be split into a spectral *scan* (live packet to
seed) and a seed *emitter*.

This file verifies the emitter half only:

* `walshPieceSeed` is the spectral seed of one piece: the schedule wire, the
  compact repair bank header `walshRepairBankHeader k`, the unary window tally
  `tally (4 * walshWindowRadius k)`, the current spectral sign word `sign`, the
  packed spectral check vectors and the coefficient list. Every component is
  *carried on the tape*; the `def` is notation for that tuple, not a
  computation performed here.
* `walshPieceSeedPass_bounded` is one bounded command that re-serializes the
  seed into the exact first component of the live packet required by
  `wireProducer`: `(wire, ((generatedWalshRepairHeader (k, sign), checks), Q))`,
  where `Q = List.ofFn coeff`. The identification of the reassembled header with
  `generatedWalshRepairHeader` is `walshRepairHeader_eta`, which holds by
  `rfl`/`def`.

**Not claimed here.** The seed is *input* to this command: producing it from the
live record stream is the spectral prepass (charged rectangle routing plus the
repair bank scan), and the per-record coefficient list is still a premise,
because `coeff` is indexed by the `extent` record slots while the generated
schedule has only `(walshRectangleSchedule k).length` committed entries. No part
of this file may be read as a closed producer for those data. -/

set_option maxHeartbeats 800000

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open private PackedRepairHeader from AdaptiveWalshTapeRepairSolve

/-- The compact repair bank header `walshRepairBankHeader k` is the shift bank
header together with the packed row tally. -/
abbrev WalshRepairBank := ((Tally × Tally) × ((Tally × Tally) × Word)) × Tally

example (k : ℕ) : (walshRepairBankHeader k : WalshRepairBank) = walshRepairBankHeader k := rfl

/-- Reassembling the bank header, the unary window tally and the spectral sign
word gives exactly the generated repair scan header. -/
theorem walshRepairHeader_eta (k : ℕ) (sign : Word) :
    (walshRepairBankHeader k, (tally (4 * walshWindowRadius k), sign)) =
      generatedWalshRepairHeader (k, sign) := rfl

/-- The live spectral seed of one piece, as carried on the tape. -/
def walshPieceSeed (W : Header.Wire) (k : ℕ) (sign : Word)
    (checks : PackedWalshRepairChecks) (Q : List HermiteFraction) :=
  (W, walshRepairBankHeader k, tally (4 * walshWindowRadius k), sign, checks, Q)

/-- The emitted record: exactly the first component of the live packet produced by
`WalshPieceNodeInput.wireProducer`. -/
def walshPieceSeedOut (W : Header.Wire) (k : ℕ) (sign : Word)
    (checks : PackedWalshRepairChecks) (Q : List HermiteFraction) :=
  (W, ((generatedWalshRepairHeader (k, sign), checks), Q))

/-- The emitted record, written in the components carried by the seed. -/
theorem walshPieceSeedOut_eq (W : Header.Wire) (k : ℕ) (sign : Word)
    (checks : PackedWalshRepairChecks) (Q : List HermiteFraction) :
    walshPieceSeedOut W k sign checks Q =
      (W, (((walshRepairBankHeader k, (tally (4 * walshWindowRadius k), sign)),
        checks), Q)) := rfl

/-- The seed's tape type. -/
abbrev WalshPieceSeedType :=
  Header.Wire × (WalshRepairBank × (Tally × (Word × (PackedWalshRepairChecks ×
    List HermiteFraction))))

/-- One `Easy` command reindexed along a family of seeds, with the linear
resource bounds used by the piece node. -/
theorem easy_on_boundedTask {I X Y : Type*} [Codec X] [Codec Y] {f : X → Y}
    (h : Easy f) (g : I → X) :
    BoundedTask (fun z => 2 * (size (g z) + 1))
      (fun z => size (g z) + 2 * (size (g z) + 1)) (fun z => send (g z))
      (fun z => send (f (g z))) := by
  have ht : BoundedTask (fun z : I => size (g z))
      (fun z : I => (send (g z)).count + size (g z))
      (fun z => send (g z)) (fun z => send (f (g z))) := BoundedTask.of_time (h.on g)
  refine ht.mono (fun z => by omega) (fun z => by
    show (send (g z)).count + (send (g z)).count ≤
      (send (g z)).count + 2 * ((send (g z)).count + 1)
    omega)

/-- The emitter is a linear-time reassociation of the seed. -/
theorem walshPieceSeedPass_easy :
    Easy (fun p : WalshPieceSeedType =>
      (p.1, (((p.2.1, (p.2.2.1, p.2.2.2.1)), p.2.2.2.2.1), p.2.2.2.2.2))) := by
  fun_prop

/-- **Spectral seed passer.** One bounded command turns the live spectral seed
into the exact record required by the piece wire stage, at a constant multiple of
the seed size. `wireTime`/`wireSpace` of the parent contract are obtained by
instantiation of `C` and `size (walshPieceSeed …)`. -/
theorem walshPieceSeedPass_bounded :
    ∃ C : ℕ, ∀ {I : Type} (W : I → Header.Wire) (k : I → ℕ) (sign : I → Word)
      (checks : I → PackedWalshRepairChecks) (Q : I → List HermiteFraction),
      let seed (z : I) := walshPieceSeed (W z) (k z) (sign z) (checks z) (Q z)
      BoundedTask (fun z => C * (size (seed z) + 1))
        (fun z => size (seed z) + C * (size (seed z) + 1))
        (fun z => send (seed z))
        (fun z => send (walshPieceSeedOut (W z) (k z) (sign z) (checks z) (Q z))) := by
  refine ⟨2, ?_⟩
  intro I W k sign checks Q
  have h := easy_on_boundedTask (f := fun p : WalshPieceSeedType =>
      (p.1, (((p.2.1, (p.2.2.1, p.2.2.2.1)), p.2.2.2.2.1), p.2.2.2.2.2)))
    walshPieceSeedPass_easy (fun z : I => walshPieceSeed (W z) (k z) (sign z) (checks z) (Q z))
  exact h.conform (fun z => rfl) (fun z => rfl) (fun z => rfl) (fun z => rfl)

/-- Unfolding form of the passer: the emitted record is the reassembled repair
header, the check vectors and the coefficient list. -/
theorem walshPieceSeedPass_spec :
    ∃ C : ℕ, ∀ {I : Type} (W : I → Header.Wire) (k : I → ℕ) (sign : I → Word)
      (checks : I → PackedWalshRepairChecks) (Q : I → List HermiteFraction),
      let seed (z : I) := walshPieceSeed (W z) (k z) (sign z) (checks z) (Q z)
      BoundedTask (fun z => C * (size (seed z) + 1))
        (fun z => size (seed z) + C * (size (seed z) + 1))
        (fun z => send (seed z))
        (fun z => send (W z,
          (((walshRepairBankHeader (k z), (tally (4 * walshWindowRadius (k z)), sign z)),
            checks z), Q z))) := by
  obtain ⟨C, h⟩ := walshPieceSeedPass_bounded
  exact ⟨C, fun W k sign checks Q => (h W k sign checks Q).conform
    (fun z => rfl) (fun z => rfl) (fun z => rfl) (fun z => rfl)⟩

/-- A spectral scan that emits the seed alongside the unchanged record bank
can be followed by the checked seed passer without rereading that bank. -/
theorem walshPieceSeedPass_live :
    ∃ C : ℕ, ∀ {I : Type} (W : I → Header.Wire) (k : I → ℕ) (sign : I → Word)
      (checks : I → PackedWalshRepairChecks) (Q : I → List HermiteFraction)
      (records : I → Tree) (scanTime scanRoom : I → ℕ),
      let seed (z : I) := walshPieceSeed (W z) (k z) (sign z) (checks z) (Q z)
      BoundedTask scanTime scanRoom
        (fun z => Tree.fork (send (W z)) (records z))
        (fun z => Tree.fork (send (seed z)) (records z)) →
      BoundedTask (fun z => scanTime z + C * (size (seed z) + 1))
        (fun z => max (scanRoom z) ((size (seed z) + C * (size (seed z) + 1)) + (records z).count))
        (fun z => Tree.fork (send (W z)) (records z))
        (fun z => Tree.fork (send (walshPieceSeedOut (W z) (k z) (sign z) (checks z) (Q z)))
          (records z)) := by
  obtain ⟨C, emit⟩ := walshPieceSeedPass_bounded
  refine ⟨C, ?_⟩
  intro I W k sign checks Q records scanTime scanRoom seed scan
  exact livePacket_compose scan (emit W k sign checks Q)

/-- Size of the seed paid by the parent contract: the wire, the bank header, the
window tally, the spectral sign and checks, and the coefficient list. -/
theorem walshPieceSeed_size (W : Header.Wire) (k : ℕ) (sign : Word)
    (checks : PackedWalshRepairChecks) (Q : List HermiteFraction) :
    size (walshPieceSeed W k sign checks Q) =
      size W + size (walshRepairBankHeader k) + (2 * (4 * walshWindowRadius k) + 1) +
        size sign + size checks + size Q + 5 := by
  simp only [walshPieceSeed, size_prod, size_tally, tally_length, size_word]
  omega

#print axioms walshRepairHeader_eta
#print axioms walshPieceSeedOut_eq
#print axioms easy_on_boundedTask
#print axioms walshPieceSeedPass_easy
#print axioms walshPieceSeedPass_bounded
#print axioms walshPieceSeedPass_spec
#print axioms walshPieceSeedPass_live
#print axioms walshPieceSeed_size

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
