/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PhysicalWalshNodeHeader
import AdaptiveWalshBatchTally
import OAI.Computability.NearSquareRoot.BoundedProgramForget

set_option maxHeartbeats 8000000

/-! # Walsh batch width read from the actual piece wire

`AdaptiveWalshBatchTally.walshBatchWidth_tally_bounded` computes
`send (tally (walshBatchWidth k))` from the abstract tally header
`send (tally k)`: the address width `k` is a ghost parameter of the task
family, not something read off a wire. This file upgrades that producer
to the canonical width bytes carried in an actual Walsh piece header
wire `w : PhysicalWalshNode.Header.Wire`:

* **Exact width decoding** (§1): the third tally field of the wire is
  `tally (σ.w + 1)`, so the address width is
  `innerKOfWire w = (w.1.2.2.length - 5) / 96` (the checked decode of
  stage decoder, here written directly on the physical header); at a canonical wire `Header.wire A σ` with
  `σ.w = componentBits k` it returns exactly `k`
  (`innerKOfWire_canonical`, by the length of the tally).
  `innerKOfWire w ≤ size w` (`innerKOfWire_le_size`): the decoded width
  is charged by the width tally's own bytes.

* **Same-command composition from the actual wire** (§2–§3): in the wire
  regime (header = the wire itself, scale = `size w`), the decoded
  `k = innerKOfWire w` is realized from the third tally field by
  `length`, `minused 5`, `dividing 96` — no fixed `k`, no predecoded
  width input. The BatchTally command is then chained at the runtime
  exponent `k` (`Task.on` at `innerKOfWire`, clock dominated by
  `size w`), giving one `BoundedTask`
  `wireBatchWidth_tally_bounded`: `send w ↦ send (tally (parentWidth w))`
  at clocks `(C+1) * (size w + 1)^(k+1)`, where
  `parentWidth w = walshBatchWidth (innerKOfWire w)` definitionally.
  At a canonical wire the emitted tally is exactly
  `tally (walshBatchWidth k)` (`wireBatchWidthTally_canonical`).

* **Bank spectator separate** (§4): the same construction over a pair
  regime on `Header.Wire × B` (any codec `B`) emits
  `send (tally (parentWidth w), b)` from `send (w, b)`
  (`wirePairBatchWidth_bounded`): the bank component `b` is carried
  untouched as a spectator; the clock is polynomial in
  `size (w, b)`. No bank entry is read, indexed, or edited.

* **Bounded charges checked** (§1, §3): `parentWidth w ≤
  4^112 * (size w + 1)^112` (`parentWidth_le_size`), from
  `walshBatchWidth_le` and `innerKOfWire w ≤ size w`; the BoundedTask
  clocks absorb the decoded-width clock `C * (k+1)^d` into
  `(C+1) * (size w + 1)^(k+1)` explicitly.

No variable child length is duplicated: `childLenOfWire`,
`stageDecode`, and the variable-level supply of
`WalshVariableStageSupply.lean` are untouched — this file only reads
the batch width `W` off the wire. No new axioms.
-/

namespace AdaptiveTape.WalshWireBatchInput


open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open AdaptiveTape
open PhysicalWalshNode (Shape)

/- Use the physical formulas directly. Both are definitionally the live
stage decoders, without importing the multiplier assembly into visits. -/
namespace Widths
noncomputable def innerKOfWire (w : PhysicalWalshNode.Header.Wire) : ℕ :=
  (w.1.2.2.length - 5) / 96
noncomputable def parentWidth (w : PhysicalWalshNode.Header.Wire) : ℕ :=
  walshBatchWidth (innerKOfWire w)
end Widths
open Widths

/-! ## §1 Exact width decoding from the wire -/

/-- The width tally field of a wire has length at most the wire size:
`size w.1.2.2 ≤ size w` and `size (tally n) = 2n + 1`. -/
theorem thirdTally_length_le_size (w : PhysicalWalshNode.Header.Wire) :
    w.1.2.2.length ≤ size w := by
  have h : size w.1.2.2 ≤ size w := by
    simp only [size_prod]
    omega
  rw [size_tally] at h
  omega

/-- **Decoded width is charged by the wire.** `innerKOfWire w =
(w.1.2.2.length - 5) / 96 ≤ size w`: the division and subtraction only
shrink the third tally's length, which the wire size already pays for. -/
theorem innerKOfWire_le_size (w : PhysicalWalshNode.Header.Wire) :
    innerKOfWire w ≤ size w := by
  unfold innerKOfWire
  exact (Nat.div_le_self _ _).trans
    ((Nat.sub_le _ _).trans (thirdTally_length_le_size w))

/-- Exact decode at a canonical wire: if `σ.w = componentBits k` then
`innerKOfWire (Header.wire A σ) = k`. -/
theorem innerKOfWire_canonical {k : ℕ} (A : ℕ) (σ : Shape)
    (hσw : σ.w = FixedPoint.componentBits k) :
    innerKOfWire (PhysicalWalshNode.Header.wire A σ) = k :=
  by
    unfold innerKOfWire
    rw [show (PhysicalWalshNode.Header.wire A σ).1.2.2.length = σ.w + 1 from by
      simp [PhysicalWalshNode.Header.wire, tally_length], hσw]
    change (96 * k + 4 + 1 - 5) / 96 = k
    omega

/-- The generated batch width at a canonical wire is exactly
`walshBatchWidth k`. -/
theorem parentWidth_canonical {k : ℕ} (A : ℕ) (σ : Shape)
    (hσw : σ.w = FixedPoint.componentBits k) :
    parentWidth (PhysicalWalshNode.Header.wire A σ) = walshBatchWidth k :=
  congrArg walshBatchWidth (innerKOfWire_canonical A σ hσw)

/-- **Bounded charge for the generated width.** At every wire,
`parentWidth w = walshBatchWidth (innerKOfWire w) ≤
4^112 * (size w + 1)^112`, from `walshBatchWidth_le` and
`innerKOfWire w ≤ size w`. -/
theorem parentWidth_le_size (w : PhysicalWalshNode.Header.Wire) :
    parentWidth w ≤ 4 ^ 112 * (size w + 1) ^ 112 := by
  unfold parentWidth
  refine (walshBatchWidth_le _).trans ?_
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (show innerKOfWire w + 1 ≤ size w + 1 by
      have h := innerKOfWire_le_size w
      omega) 112)

/-! ## §2 Conform helpers for `Has` / `Realizes` -/

/-- Transport a `Has` certificate along a pointwise equality of the
produced values (the `Task.conform` pattern at the `BT` level). -/
theorem has_conform' {I : Type} {r : Regime I} {Y : Type} [Codec Y]
    {g g' : I → Y} (h : r.Has g) (e : ∀ i, g i = g' i) : r.Has g' := by
  obtain ⟨t, hd, ht⟩ := h
  exact ⟨t, hd, ht.conform (fun _ => rfl) (fun _ => rfl) (fun i => by simp [e i])⟩

/-- Transport a `Realizes` certificate along a pointwise equality of the
realized natural functions. -/
theorem realizes_conform' {I : Type} {r : Regime I} {a b : I → ℕ}
    (h : Realizes r a) (e : ∀ i, a i = b i) : Realizes r b := by
  unfold Realizes at h ⊢
  exact has_conform' h (fun i => by simp [e i])

/-- The length of a produced tally is realized: from `Has g` for a tally
producer `g`, get `Realizes (fun i => (g i).length)`. -/
theorem realizes_length_of_has {I : Type} {r : Regime I} {g : I → Tally}
    (h : r.Has g) : Realizes r (fun i => (g i).length) := by
  unfold Realizes
  exact has_conform' h (fun i => (recover_tally (g i)).symm)

/-! ## §3 The width read off the actual wire, in any regime -/

/-- **Width decoding is realized in any regime that has the third tally
field.** From `Has (fun x => (f x).1.2.2)` (the canonical width bytes
`tally (σ.w + 1)` of the wire `f x`), the decoded address width
`innerKOfWire (f x) = (length - 5) / 96` is realized by
length/minused/dividing — the exact wire decode, with no fixed `k` and
no predecoded width input. -/
theorem innerK_realizes_of {X : Type} {r : Regime X}
    {f : X → PhysicalWalshNode.Header.Wire}
    (hf : r.Has (fun x : X => (f x).1.2.2)) :
    Realizes r (fun x : X => innerKOfWire (f x)) := by
  have hlen : Realizes r (fun x : X => (f x).1.2.2.length) :=
    realizes_length_of_has hf
  have h := (hlen.minused (Realizes.fix 5)).dividing (Realizes.fix 96)
  exact realizes_conform' h (fun x => rfl)

/-- **The BatchTally command at the runtime decoded width.** In any
regime `r` having the wire's third tally field and dominating the
decoded width (`innerKOfWire (f x) ≤ r.scale x`), the checked
`walshBatchWidth_tally_bounded` command chained at `k = innerKOfWire
(f x)` (via `forget` + `Task.on`) realizes
`tally (walshBatchWidth (innerKOfWire (f x)))`. The width is read from
the wire at runtime; nothing is fixed in advance. -/
theorem batchWidth_tally_has_of {X : Type} {r : Regime X}
    {f : X → PhysicalWalshNode.Header.Wire}
    (hf : r.Has (fun x : X => (f x).1.2.2))
    (hdom : ∀ x : X, innerKOfWire (f x) ≤ r.scale x) :
    r.Has (fun x : X => tally (walshBatchWidth (innerKOfWire (f x)))) := by
  have hkHas : r.Has (fun x : X => tally (innerKOfWire (f x))) :=
    innerK_realizes_of hf
  obtain ⟨d, C, htask⟩ := walshBatchWidth_tally_bounded
  have hBT : Code.Task.BT r.scale
      (fun x : X => send (tally (innerKOfWire (f x))))
      (fun x : X => send (tally (walshBatchWidth (innerKOfWire (f x))))) :=
    ⟨fun x => C * (innerKOfWire (f x) + 1) ^ d,
     ⟨d, C, fun x : X => Nat.mul_le_mul_left C (Nat.pow_le_pow_left
       (show innerKOfWire (f x) + 1 ≤ r.scale x + 1 by
         have h := hdom x
         omega) d)⟩,
     htask.forget.on (fun x : X => innerKOfWire (f x))⟩
  exact hkHas.chain hBT

/-- Extract a `BoundedTask` at explicit clocks in `size x` from a `Has`
certificate in a regime whose scale and header are `size`/`send`:
clock `(C+1) * (size x + 1)^(k+1)` for both time and space absorbs the
`Has` clock `C * (size x + 1)^k` and the input count `size x`. -/
theorem boundedTask_of_has {X Y : Type*} [Codec X] [Codec Y]
    {r : Regime X} {g : X → Y}
    (hscale : ∀ x, r.scale x = size x)
    (hheader : ∀ x, r.header x = send x)
    (h : r.Has g) :
    ∃ d C : ℕ,
      Space.BoundedTask (fun x => C * (size x + 1) ^ d)
        (fun x => C * (size x + 1) ^ d)
        (fun x => send x) (fun x => send (g x)) := by
  obtain ⟨t, ⟨k, C, hk⟩, htask⟩ := h
  have htk : ∀ x, t x ≤ C * (size x + 1) ^ k := by
    intro x
    rw [← hscale x]
    exact hk x
  have hbt : Space.BoundedTask t (fun x => (send x).count + t x)
      (fun x => send x) (fun x => send (g x)) :=
    (Space.BoundedTask.of_time htask).conform (fun _ => rfl)
      (fun x => by rw [hheader x])
      (fun x => hheader x) (fun _ => rfl)
  refine ⟨k + 1, C + 1, hbt.mono (fun x => ?_) (fun x => ?_)⟩
  · refine (htk x).trans ?_
    have hpow : (size x + 1) ^ k ≤ (size x + 1) ^ (k + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    calc C * (size x + 1) ^ k ≤ C * (size x + 1) ^ (k + 1) :=
          Nat.mul_le_mul_left C hpow
      _ ≤ (C + 1) * (size x + 1) ^ (k + 1) :=
          Nat.mul_le_mul_right _ (by omega)
  · have hsize : size x ≤ (size x + 1) ^ (k + 1) := by
      calc size x ≤ size x + 1 := by omega
        _ = (size x + 1) ^ 1 := (pow_one _).symm
        _ ≤ (size x + 1) ^ (k + 1) :=
            Nat.pow_le_pow_right (by omega) (by omega)
    have htk' : t x ≤ C * (size x + 1) ^ (k + 1) :=
      (htk x).trans (Nat.mul_le_mul_left C
        (Nat.pow_le_pow_right (by omega) (by omega)))
    have hcount : (send x).count = size x := rfl
    rw [hcount]
    calc size x + t x ≤ (size x + 1) ^ (k + 1) + C * (size x + 1) ^ (k + 1) :=
          Nat.add_le_add hsize htk'
      _ = (C + 1) * (size x + 1) ^ (k + 1) := by ring

/-- The wire regime: header is the wire itself, scale is `size w`
(the canonical width bytes are charged by the wire's own size). -/
def wireWidthRegime : Regime PhysicalWalshNode.Header.Wire where
  scale w := size w
  header w := send w
  gauge := Dom.base _

/-- **The batch width from the actual wire (upgrade of
`walshBatchWidth_tally_bounded`).** One `BoundedTask` (hence one
`Cmd`) and explicit clocks `d, C` with both time and space
`C * (size w + 1)^d`, taking `send w` to
`send (tally (parentWidth w))` on every parked deck — where
`parentWidth w = walshBatchWidth (innerKOfWire w)` is read off the
wire's canonical width bytes at runtime. No fixed `k`, no predecoded
width parameter: the input is the actual piece wire alone. -/
theorem wireBatchWidth_tally_bounded :
    ∃ d C : ℕ,
      Space.BoundedTask (fun w : PhysicalWalshNode.Header.Wire => C * (size w + 1) ^ d)
        (fun w : PhysicalWalshNode.Header.Wire => C * (size w + 1) ^ d)
        (fun w => send w)
        (fun w => send (tally (parentWidth w))) := by
  have hself : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire => w) := Regime.self
  have hthird : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire => w.1.2.2) :=
    hself.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
  have hhas : wireWidthRegime.Has
      (fun w : PhysicalWalshNode.Header.Wire => tally (parentWidth w)) :=
    batchWidth_tally_has_of hthird (fun w => innerKOfWire_le_size w)
  exact boundedTask_of_has (fun _ => rfl) (fun _ => rfl) hhas

/-- **Wire form at a canonical header.** At `w = Header.wire A σ` with
`σ.w = componentBits k`, the emitted tally of
`wireBatchWidth_tally_bounded` is exactly `tally (walshBatchWidth k)`:
the upgrade agrees with the abstract tally producer at the actual
wire, with the same value and no free width. -/
theorem wireBatchWidthTally_canonical {k : ℕ} (A : ℕ) (σ : Shape)
    (hσw : σ.w = FixedPoint.componentBits k) :
    tally (parentWidth (PhysicalWalshNode.Header.wire A σ)) =
      tally (walshBatchWidth k) := by
  rw [parentWidth_canonical A σ hσw]

/-! ## §4 Bank spectator kept separate -/

/-- The pair regime on `(wire, bank)`: header and scale are those of the
whole pair; the bank component is never read by the width decode. -/
def wirePairRegime (B : Type) [Codec B] : Regime (PhysicalWalshNode.Header.Wire × B) where
  scale p := size p
  header p := send p
  gauge := Dom.base _

/-- `innerKOfWire p.1 ≤ size (p.1, p.2)`: the decoded width is charged
by the wire component, hence by the pair size. -/
theorem innerKOfWire_fst_le_size_pair {B : Type} [Codec B]
    (p : PhysicalWalshNode.Header.Wire × B) :
    innerKOfWire p.1 ≤ size p := by
  have h1 := innerKOfWire_le_size p.1
  have h2 : size p.1 ≤ size p := by
    simp only [size_prod]
    omega
  exact h1.trans h2

/-- **Batch width with the bank as spectator.** One `BoundedTask` at
explicit clocks `C * (size (w, b) + 1)^d` taking
`send (w, b)` to `send (tally (parentWidth w), b)`: the bank component
`b` is carried through exactly and untouched (a spectator — never
read, indexed, or edited by the width computation), while the width
tally is read off the actual wire `w` in the same command. -/
theorem wirePairBatchWidth_bounded (B : Type) [Codec B] :
    ∃ d C : ℕ,
      Space.BoundedTask
        (fun p : PhysicalWalshNode.Header.Wire × B => C * (size p + 1) ^ d)
        (fun p : PhysicalWalshNode.Header.Wire × B => C * (size p + 1) ^ d)
        (fun p => send p)
        (fun p => send (tally (parentWidth p.1), p.2)) := by
  have hself : (wirePairRegime B).Has
      (fun p : PhysicalWalshNode.Header.Wire × B => p) := Regime.self
  have hwire : (wirePairRegime B).Has
      (fun p : PhysicalWalshNode.Header.Wire × B => p.1) :=
    hself.ez Easy.fst
  have hthird : (wirePairRegime B).Has
      (fun p : PhysicalWalshNode.Header.Wire × B => p.1.1.2.2) :=
    hwire.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
  have hwidth : (wirePairRegime B).Has
      (fun p : PhysicalWalshNode.Header.Wire × B =>
        tally (walshBatchWidth (innerKOfWire p.1))) :=
    batchWidth_tally_has_of hthird (fun p => innerKOfWire_fst_le_size_pair p)
  have hspect : (wirePairRegime B).Has
      (fun p : PhysicalWalshNode.Header.Wire × B => p.2) :=
    hself.ez Easy.snd
  have hhas : (wirePairRegime B).Has
      (fun p : PhysicalWalshNode.Header.Wire × B =>
        (tally (parentWidth p.1), p.2)) :=
    Regime.Has.pair hwidth hspect
  exact boundedTask_of_has (fun _ => rfl) (fun _ => rfl) hhas

/-- Spectator exactness at the wire: in the pair output the bank
component is the input bank, definitionally unchanged. -/
theorem wirePairBatchWidth_spectator {B : Type} [Codec B]
    (p : PhysicalWalshNode.Header.Wire × B) :
    (tally (parentWidth p.1), p.2).2 = p.2 := rfl

#print axioms innerKOfWire_le_size
#print axioms parentWidth_le_size
#print axioms wireBatchWidth_tally_bounded
#print axioms wireBatchWidthTally_canonical
#print axioms wirePairBatchWidth_bounded

end AdaptiveTape.WalshWireBatchInput
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
