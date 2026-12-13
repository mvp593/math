/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedRectangles
import ScalingRunWords

/-! # Binary wire rows for the charged rectangle table

The outer support list is the pinned binary enumeration of masks on `Fin L`.
Within each support, the assignment code is the pinned binary tuple index.
The only global header data are `(L,b,t)`. -/

namespace AdaptiveTape

open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits

def walshChargedWireAssignments (b : ℕ) {L : ℕ} (S : Finset (Fin L)) :
    Fin ((2^b) ^ S.card) ≃ (↥S → BitLetter b) :=
  (walshTupleIndex (2 ^ b) S.card).symm.trans <|
    (Equiv.piCongrRight fun _ => (walshLetterIndex b).symm).trans <|
      (S.orderIsoOfFin rfl).toEquiv.piCongrLeft' (fun _ => BitLetter b)

/-- One charged candidate stores its support mask and a binary assignment
index for the letters attached to the set bits. -/
structure WalshChargedWireRow (L b t : ℕ) where
  supportMask : Finset (Fin L)
  assignmentCode : Fin ((2^b) ^ supportMask.card)
  withinHeader : supportMask.card ≤ t

/-- Decode the mask and assignment indices to their charged rectangle. -/
def walshChargedWireDecode {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    ChargedRectangle L b t :=
  ⟨⟨r.supportMask.card, Nat.lt_succ_of_le r.withinHeader⟩,
    ⟨r.supportMask, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩⟩,
    walshChargedWireAssignments b r.supportMask r.assignmentCode⟩

/-- Convert one rectangle in the pinned binary enumeration to its wire row. -/
def walshChargedWireEncode {L b t : ℕ} (R : ChargedRectangle L b t) :
    WalshChargedWireRow L b t := by
  obtain ⟨⟨j, hj⟩, ⟨S, hS⟩, a⟩ := R
  have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
  exact ⟨S, (walshChargedWireAssignments b S).symm a, by
    rw [hcard]
    exact Nat.le_of_lt_succ hj⟩

/-- Emit wire rows in the exact support/assignment order of the pinned
binary charged rectangle enumeration. -/
def walshChargedWireRows (L b t : ℕ) : List (WalshChargedWireRow L b t) :=
  (walshChargedRectangles L b t).map walshChargedWireEncode

theorem walshChargedWireDecode_encode {L b t : ℕ} (R : ChargedRectangle L b t) :
    walshChargedWireDecode (walshChargedWireEncode R) = R := by
  obtain ⟨⟨j, hj⟩, ⟨S, hS⟩, a⟩ := R
  have hcard : S.card = j := (Finset.mem_powersetCard.mp hS).2
  subst j
  dsimp [walshChargedWireDecode, walshChargedWireEncode]
  ext <;> simp [Equiv.apply_symm_apply]

/-- Physical descriptor bits: first the support mask in position order, then
the `b` bits for each assignment letter in canonical support order. -/
def walshChargedWireMaskCode {L b t : ℕ} (r : WalshChargedWireRow L b t) : Fin (2^L) :=
  walshLetterIndex L (fun i => decide (i ∈ r.supportMask))

/-- Physical descriptor bits: binary support code followed by the binary
tuple code for all assigned letters in canonical tuple order. -/
def walshChargedWireBits {L b t : ℕ} (r : WalshChargedWireRow L b t) : List Bool :=
  phrase L (walshChargedWireMaskCode r).val ++
    phrase (b * r.supportMask.card) r.assignmentCode.val

private theorem flatten_length_le_mul {α : Type} (xss : List (List α)) (n : ℕ)
    (h : ∀ xs ∈ xss, xs.length ≤ n) :
    xss.flatten.length ≤ n * xss.length := by
  induction xss with
  | nil => simp
  | cons xs xss ih =>
    rw [List.flatten_cons, List.length_append, List.length_cons]
    have hx : xs.length ≤ n := h xs (by simp)
    have htail : ∀ ys ∈ xss, ys.length ≤ n := by
      intro ys hy
      exact h ys (by simp [hy])
    have ih' := ih htail
    calc
      xs.length + xss.flatten.length ≤ n + n * xss.length := Nat.add_le_add hx ih'
      _ = n * (xss.length + 1) := by
        rw [Nat.mul_succ]
        exact Nat.add_comm _ _

/-- The physical row width is at most `L + b * |support|`. -/
theorem walshChargedWireBits_length_le_card {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    (walshChargedWireBits r).length ≤ L + b * r.supportMask.card := by
  simp [walshChargedWireBits, phrase_length]

theorem walshChargedWireBits_length_le {L b t : ℕ} (r : WalshChargedWireRow L b t) :
    (walshChargedWireBits r).length ≤ L + b*t := by
  exact (walshChargedWireBits_length_le_card r).trans <|
    Nat.add_le_add_left (Nat.mul_le_mul_left b r.withinHeader) _

/-- Decoding the emitted binary rows recovers the exact pinned charged
rectangle list, including support and assignment order. -/
theorem walshChargedWireRows_decode (L b t : ℕ) :
    (walshChargedWireRows L b t).map walshChargedWireDecode =
      walshChargedRectangles L b t := by
  simp [walshChargedWireRows, Function.comp_def, walshChargedWireDecode_encode]

/-- The emitted candidate tape has at most the geometric count of support
masks times assignment slots. -/
theorem walshChargedWireRows_length_le (L b t : ℕ) :
    (walshChargedWireRows L b t).length ≤ 2^L * (2^b)^t := by
  calc
    (walshChargedWireRows L b t).length =
        ((walshChargedWireRows L b t).map walshChargedWireDecode).length :=
      by simp
    _ ≤ 2^L * (2^b)^t := by
      rw [walshChargedWireRows_decode]
      exact walshChargedRectangles_length_le L b t

/-- Total descriptor payload bits written by the enumeration. -/
def walshChargedWireTapeBits (L b t : ℕ) : ℕ :=
  ((walshChargedWireRows L b t).map fun r => (walshChargedWireBits r).length).sum

/-- The descriptor tape costs at most the geometric candidate count times
the maximum `(L,b,t)` row width. -/
theorem walshChargedWireTapeBits_le (L b t : ℕ) :
    walshChargedWireTapeBits L b t ≤ (2^L * (2^b)^t) * (L + b*t) := by
  unfold walshChargedWireTapeBits
  have hsum (rows : List (WalshChargedWireRow L b t)) :
      (rows.map fun r => (walshChargedWireBits r).length).sum ≤
        rows.length * (L + b*t) := by
    induction rows with
    | nil => simp
    | cons r rows ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      calc
        (walshChargedWireBits r).length +
            (rows.map fun r => (walshChargedWireBits r).length).sum ≤
            (L + b*t) + rows.length * (L + b*t) :=
          Nat.add_le_add (walshChargedWireBits_length_le r) ih
        _ = (rows.length + 1) * (L + b*t) := by
          rw [Nat.add_comm, Nat.succ_mul]
  exact (hsum _).trans (Nat.mul_le_mul_right _ (walshChargedWireRows_length_le L b t))

#print axioms walshChargedWireRows_decode
#print axioms walshChargedWireRows_length_le
#print axioms walshChargedWireTapeBits_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
