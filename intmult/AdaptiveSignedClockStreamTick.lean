/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockPackedStage
import AdaptiveInterpolationSignedUpdate
import ChartBatch
import Mathlib.Data.List.Rotate

namespace AdaptiveTape.PackedSignedClock.Stream
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

variable {A : Type*}

/-- A predecessor pass on a serialized axis. The reverse scan exposes the
last block, which is carried across a second scan and emitted first. -/
def predecessor (xs : List A) : List A :=
  List.casesOn xs.reverse [] (fun x rest => [x] ++ rest.reverse)

theorem predecessor_easy [Codec A] : Easy (predecessor (A := A)) :=
  Easy.reverse.compose (Easy.listCase [] (easy_append
    (Easy.fstCompose Easy.identity |>.pair (Easy.const ([] : List A)) |>.compose Easy.cons)
    (easy_reverse (Easy.sndCompose Easy.identity))))

theorem predecessor_eq_rotate (xs : List A) : predecessor xs = xs.rotate (xs.length - 1) := by
  cases h : xs.reverse with
  | nil => simp [List.reverse_eq_nil_iff.mp h, predecessor]
  | cons x ys =>
    have e : xs = ys.reverse ++ [x] := by
      simpa using congrArg List.reverse h
    unfold predecessor
    rw [h]
    conv => rhs; rw [e]
    simpa using (List.rotate_append_length_eq ys.reverse [x]).symm

/-- A slab serializes the outer selector, inner selector and suffix in
that order. Slabs serialize the untouched prefix, batch and label. -/
abbrev Slabs (A : Type*) := List (List (List (List A)))

def leftPass (xs : Slabs A) : Slabs A := xs.map predecessor

def rightPass (xs : Slabs A) : Slabs A := xs.map (List.map predecessor)

/-- The two streams are emitted from the same original bank. No address
lookup or caller-supplied predecessor bank is used by this command. -/
theorem route_bounded [Codec A] :
    BoundedTask (fun xs : Slabs A => size xs) (fun xs => 2 * size xs)
      (fun xs => send xs) (fun xs => send (leftPass xs, rightPass xs)) := by
  have h : Easy (fun xs : Slabs A => (leftPass xs, rightPass xs)) :=
    predecessor_easy.mapping.pair predecessor_easy.mapping.mapping
  exact (BoundedTask.of_time h).mono (fun _ => le_rfl) (fun xs => by
    change size xs + size xs ≤ _
    omega)

abbrev Signed := Bool × Word

/-- Width and two effective signed coefficients, followed by the two
routed operands. Effective coefficients include the destination phase. -/
abbrev Cell := (Tally × Signed × Signed) × Signed × Signed

def firstArgs (p : Cell) : SignedMagnitudeUpdateInput :=
  (p.2.1.2, p.1.1, (false, []), (xor p.1.2.1.1 p.2.1.1, p.1.2.1.2))

def update (p : SignedMagnitudeUpdateInput) : Tally × Signed :=
  (p.2.1, signedMagnitudeMerge p.2.1 (p.2.2.1,
    (p.2.2.2.1, longShortWordMul (p.2.1, p.1, p.2.2.2.2))))

def secondArgs (p : Cell) : SignedMagnitudeUpdateInput :=
  (p.2.2.2, p.1.1, (update (firstArgs p)).2,
    (xor p.1.2.2.1 p.2.2.1, p.1.2.2.2))

def compute (p : Cell) : Signed := (update (secondArgs p)).2

@[fun_prop] private theorem sign_easy {X : Type*} [Codec X] {f g : X → Bool}
    (hf : Easy f) (hg : Easy g) : Easy (fun p => xor (f p) (g p)) :=
  (hf.pair hg).compose (Easy.finite (fun p : Bool × Bool => xor p.1 p.2))

private theorem firstArgs_easy : Easy firstArgs := by
  unfold firstArgs
  fun_prop

def secondPrep (p : (Tally × Signed) × Cell) : SignedMagnitudeUpdateInput :=
  (p.2.2.2.2, p.2.1.1, p.1.2, (xor p.2.1.2.2.1 p.2.2.2.1, p.2.1.2.2.2))

private theorem secondPrep_easy : Easy secondPrep := by
  unfold secondPrep
  fun_prop

def cellTime (p : Cell) : ℕ := size p + signedMagnitudeUpdateTime (firstArgs p) +
  size (update (firstArgs p), p) + signedMagnitudeUpdateTime (secondArgs p) +
  size (update (secondArgs p))

def cellPeak (p : Cell) : ℕ := max (size p + size p)
  (max (signedMagnitudeUpdateSpace (firstArgs p) + size p)
    (max (size (update (firstArgs p), p) + size (update (firstArgs p), p))
      (max (signedMagnitudeUpdateSpace (secondArgs p))
        (size (update (secondArgs p)) + size (update (secondArgs p))))))

theorem cell_bounded : BoundedTask cellTime cellPeak (fun p => send p)
    (fun p => send (compute p)) := by
  have setup := BoundedTask.of_time (firstArgs_easy.pair Easy.identity)
  have first := (signedMagnitudeUpdate_boundedWithBudget.on firstArgs).left (fun p => send p)
  have bridge := (BoundedTask.of_time secondPrep_easy).on (fun p => (update (firstArgs p), p))
  have second := signedMagnitudeUpdate_boundedWithBudget.on secondArgs
  have finish := (BoundedTask.of_time (Easy.snd : Easy (Prod.snd : Tally × Signed → Signed))).on
    (fun p => update (secondArgs p))
  exact ((((setup.compose first).compose bridge).compose second).compose finish).conform
    (fun _ => rfl) (fun p => by simp only [cellPeak, ← max_assoc]; rfl) (fun _ => rfl) (fun _ => rfl)

def Fits (p : SignedMagnitudeUpdateInput) : Prop :=
  p.1.length + p.2.2.2.2.length ≤ p.2.1.length ∧
    value p.2.2.1.2 + value p.1 * value p.2.2.2.2 < 2 ^ p.2.1.length

private theorem update_value (p : SignedMagnitudeUpdateInput) (h : Fits p) :
    signedMagnitudeValue (update p).2 = signedMagnitudeValue p.2.2.1 +
      (if p.2.2.2.1 then -((value p.1 * value p.2.2.2.2 : ℕ) : ℤ)
        else (value p.1 * value p.2.2.2.2 : ℕ) : ℤ) :=
  signedMagnitudeUpdate_value_correct p h.1
    ((Nat.le_add_right ..).trans_lt h.2) ((Nat.le_add_left ..).trans_lt h.2) h.2

private theorem signed_product (a b : Signed) :
    (if xor a.1 b.1 then -((value b.2 * value a.2 : ℕ) : ℤ)
      else (value b.2 * value a.2 : ℕ) : ℤ) =
      signedMagnitudeValue a * signedMagnitudeValue b := by
  rcases a with ⟨_ | _, a⟩ <;> rcases b with ⟨_ | _, b⟩ <;>
    simp [signedMagnitudeValue, Nat.cast_mul, mul_comm]

theorem compute_value (p : Cell) (h₁ : Fits (firstArgs p)) (h₂ : Fits (secondArgs p)) :
    signedMagnitudeValue (compute p) =
      signedMagnitudeValue p.1.2.1 * signedMagnitudeValue p.2.1 +
      signedMagnitudeValue p.1.2.2 * signedMagnitudeValue p.2.2 := by
  have h := update_value (firstArgs p) h₁
  simp only [firstArgs] at h
  rw [signed_product p.1.2.1 p.2.1] at h
  unfold compute
  rw [update_value _ h₂]
  simp only [secondArgs]
  rw [signed_product p.1.2.2 p.2.2]
  have h' : signedMagnitudeValue (update (firstArgs p)).2 = _ := h
  rw [h']
  simp [signedMagnitudeValue, value]

abbrev Header := Tally × Signed × Signed
abbrev Wire := List Header × Slabs Signed

def lands (xs : Slabs Signed) := (leftPass xs).flatten.flatten.flatten
def falls (xs : Slabs Signed) := (rightPass xs).flatten.flatten.flatten

def cells (p : Wire) : List Cell := p.1.zip ((lands p.2).zip (falls p.2))

def tick (p : Wire) := (cells p).map compute

#print axioms route_bounded
#print axioms cell_bounded
#print axioms compute_value

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
