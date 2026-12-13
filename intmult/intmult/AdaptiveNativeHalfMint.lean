/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathSem
import AdaptiveNativeRepairABI

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod

noncomputable section

/-- Right shift of a little-endian word: drop the least significant bit.
This is `value w / 2` at the value level. -/
def halfShift : Word → Word
  | [] => []
  | _ :: t => t

theorem halfShift_eq_cutLists (w : Word) :
    halfShift w = (cutLists (([()] : Tally), w)).2 := by
  cases w with
  | nil => rfl
  | cons b t => rfl

theorem halfShift_poly : Poly halfShift := by
  have hpair : Poly (fun w : Word => (([()] : Tally), w)) := by fun_prop
  have hcut : Poly (fun q : Tally × Word => (cutLists q).2) :=
    (easy_cut (X := Bool) Easy.identity).poly.sndCompose
  have heq : halfShift = fun w : Word => (cutLists (([()] : Tally), w)).2 :=
    funext halfShift_eq_cutLists
  rw [heq]
  exact hpair.compose hcut

theorem value_halfShift (w : Word) : value (halfShift w) = value w / 2 := by
  cases w with
  | nil => rfl
  | cons b t => exact (value_half b t).symm

theorem length_halfShift_le (w : Word) :
    (halfShift w).length + 1 ≤ w.length + 1 := by
  cases w with
  | nil => simp [halfShift]
  | cons b t => simp [halfShift]

/-- The uniform half-inverse mint: `(p + 1) / 2` as a word, computed as
the right shift of `p + 1`.  For odd `p`, this is `2⁻¹` in `ZMod (value p)`,
the `half` field required by `AdaptiveNativeRepairABI`'s `Data`. -/
def halfMint (p : Word) : Word :=
  halfShift (add (p, [true]))

theorem halfMint_add_poly : Poly (fun p : Word => add (p, [true])) := by
  have hpair : Easy (fun p : Word => (p, [true])) := by fun_prop
  exact (easy_add hpair).poly

theorem halfMint_poly : Poly halfMint := by
  show Poly (fun p : Word => halfShift (add (p, [true])))
  exact halfMint_add_poly.compose halfShift_poly

theorem value_halfMint (p : Word) :
    value (halfMint p) = (value p + 1) / 2 := by
  show value (halfShift (add (p, [true]))) = _
  rw [value_halfShift, add_val]
  rfl

theorem length_halfMint (p : Word) :
    (halfMint p).length ≤ p.length + 1 := by
  have hne : add (p, [true]) ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [add_length] at this
  have hlen : (halfShift (add (p, [true]))).length
      = (add (p, [true])).length - 1 := by
    cases h : add (p, [true]) with
    | nil => exact absurd h hne
    | cons b t => simp [halfShift]
  show (halfShift (add (p, [true]))).length ≤ p.length + 1
  rw [hlen]
  have hlen2 : (add (p, [true])).length = p.length + 1 + 1 := by
    simp [add_length]
  omega

/-- For an odd modulus word, the minted half is the inverse of `2`
in `ZMod (value p)` — exactly the `inv` field of the repair ABI. -/
theorem halfMint_inv (p : Word) (hodd : value p % 2 = 1) :
    (2 : ZMod (value p)) * wordValZ (value p) (halfMint p) = 1 := by
  have hnat : 2 * value (halfMint p) = value p + 1 := by
    rw [value_halfMint]
    omega
  show (2 : ZMod (value p)) * (value (halfMint p) : ZMod (value p)) = 1
  have hcast : ((2 * value (halfMint p) : ℕ) : ZMod (value p))
      = ((value p + 1 : ℕ) : ZMod (value p)) := by rw [hnat]
  rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
  rw [hcast]
  simp

theorem halfMint_spec (p : Word) (hodd : value p % 2 = 1) :
    value (halfMint p) = (value p + 1) / 2 ∧
      (halfMint p).length ≤ p.length + 1 ∧
      (2 : ZMod (value p)) * wordValZ (value p) (halfMint p) = 1 :=
  ⟨value_halfMint p, length_halfMint p, halfMint_inv p hodd⟩

#print axioms halfMint_poly
#print axioms value_halfMint
#print axioms length_halfMint
#print axioms halfMint_inv
#print axioms halfMint_spec

end

end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
