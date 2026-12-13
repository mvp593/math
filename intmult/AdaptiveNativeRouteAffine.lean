/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeHalfMint
import AdaptiveNativeLiveFieldStep
import AdaptiveNativeChartControlEncode
import Mathlib.Data.ZMod.Basic

/-! Affine half-difference route: `((x - y) / 2 : ZMod p)` as a canonical word.

`affineT (p, x, y) = cut (fpMul (p, halfMint p, fpSub (p, x, y)))`:
`fpSub`/`fpMul` are the verified `F_{value p}` operations, `halfMint p`
is `(value p + 1) / 2` (inverse of `2` for odd modulus), and `cut`
normalizes to the canonical (minimal) word, i.e. `born` of the value. -/

namespace AdaptiveTape.NativeFourier.Route

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativePairLoop.Path
open AdaptiveTape.NativeLiveFieldStep
open private cut_eq_born from AdaptiveNativeChartControlEncode

noncomputable section

/-- Canonical word for `((x - y) / 2 : ZMod (value p))`, on arbitrary
input words `x, y` (read through their values, reduced mod `value p`). -/
def affineT (q : Word × Word × Word) : Word :=
  Carry.cut (fpMul (q.1, halfMint q.1, fpSub (q.1, q.2.1, q.2.2)))

theorem affineT_poly : Poly affineT := by
  have harr : Poly (fun q : Word × Word × Word =>
      (q.1, halfMint q.1, fpSub (q.1, q.2.1, q.2.2))) := by
    have hf1 : Poly (fun q : Word × Word × Word => q.1) := by fun_prop
    have hhalf : Poly (fun q : Word × Word × Word => halfMint q.1) :=
      (by fun_prop : Poly (fun q : Word × Word × Word => q.1)).compose halfMint_poly
    have hsub : Poly (fun q : Word × Word × Word => fpSub (q.1, q.2.1, q.2.2)) :=
      fpSub_poly
    exact hf1.pair (hhalf.pair hsub)
  show Poly (fun q : Word × Word × Word =>
    Carry.cut (fpMul (q.1, halfMint q.1, fpSub (q.1, q.2.1, q.2.2))))
  exact (harr.compose fpMul_poly).compose polyCut

/-- `fpSub` read in `ZMod (value p)` is exactly `x - y`. -/
private theorem fpSub_zmod (p x y : Word) (hP : 0 < value p) :
    (value (fpSub (p, x, y)) : ZMod (value p))
      = (value x : ZMod (value p)) - (value y : ZMod (value p)) := by
  have hcastSub : ((value p - value y % value p : ℕ) : ZMod (value p))
      = -(value y : ZMod (value p)) := by
    rw [Nat.cast_sub (Nat.mod_lt _ hP).le, ZMod.natCast_mod, ZMod.natCast_self]
    simp
  rw [fpSub_value p x y hP]
  simp only [Nat.cast_add, ZMod.natCast_mod]
  rw [hcastSub]
  simp [sub_eq_add_neg]

/-- Main identity: for an odd prime modulus word `p`, `affineT (p, x, y)`
is the canonical word for `((x - y) * 2⁻¹ : ZMod (value p)).val`
(= `((x - y) / 2).val` once `Fact (value p).Prime` supplies the field). -/
theorem affineT_eq_born (p x y : Word) (hp : Nat.Prime (value p))
    (hodd : value p % 2 = 1) :
    affineT (p, x, y)
      = Carry.born
          (ZMod.val (((value x : ZMod (value p)) - (value y : ZMod (value p))) * (2 : ZMod (value p))⁻¹)) := by
  haveI : Fact (value p).Prime := ⟨hp⟩
  have hP : 0 < value p := hp.pos
  have hhalfZ : (value (halfMint p) : ZMod (value p)) = (2 : ZMod (value p))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [mul_comm]
    exact halfMint_inv p hodd
  have hElem : (((value x : ZMod (value p)) - (value y : ZMod (value p))) * (2 : ZMod (value p))⁻¹)
      = ((value (halfMint p) * value (fpSub (p, x, y)) : ℕ) : ZMod (value p)) := by
    calc (((value x : ZMod (value p)) - (value y : ZMod (value p))) / 2)
        = (2 : ZMod (value p))⁻¹
            * ((value x : ZMod (value p)) - (value y : ZMod (value p))) := by
          rw [div_eq_mul_inv, mul_comm]
      _ = (value (halfMint p) : ZMod (value p))
            * (value (fpSub (p, x, y)) : ZMod (value p)) := by
          rw [hhalfZ, fpSub_zmod p x y hP]
      _ = ((value (halfMint p) * value (fpSub (p, x, y)) : ℕ) : ZMod (value p)) := by
          rw [Nat.cast_mul]
  have hval := congrArg ZMod.val hElem
  rw [ZMod.val_natCast] at hval
  unfold affineT
  rw [cut_eq_born]
  apply congrArg Carry.born
  rw [fpMul_value p (halfMint p) (fpSub (p, x, y)) hP]
  exact hval.symm

/-- Value form of the identity. -/
theorem affineT_value (p x y : Word) (hp : Nat.Prime (value p))
    (hodd : value p % 2 = 1) :
    value (affineT (p, x, y))
      = (ZMod.val (((value x : ZMod (value p)) - (value y : ZMod (value p))) * (2 : ZMod (value p))⁻¹)) := by
  rw [affineT_eq_born p x y hp hodd, Carry.birthValue]

/-- Same identity packaged under `PrimeModulusHyp` (odd prime modulus). -/
theorem affineT_eq_born_of_primeModulusHyp (p x y : Word)
    (hp : PrimeModulusHyp p) :
    affineT (p, x, y)
      = Carry.born
          (ZMod.val (((value x : ZMod (value p)) - (value y : ZMod (value p))) * (2 : ZMod (value p))⁻¹)) :=
  affineT_eq_born p x y hp.1 hp.2

/-- Output length is at most the modulus length (canonical residues). -/
theorem affineT_length_le (p x y : Word) :
    (affineT (p, x, y)).length ≤ p.length := by
  unfold affineT
  refine (Carry.cut_v _).2.1.trans ?_
  rw [fpMul_length]

#print axioms affineT_poly
#print axioms affineT_eq_born
#print axioms affineT_value
#print axioms affineT_eq_born_of_primeModulusHyp
#print axioms affineT_length_le

end

end AdaptiveTape.NativeFourier.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
