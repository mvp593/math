/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintAcc
import AdaptiveNativeStrokeAllowance
import AdaptiveNativeRouteSwap

/-! Generic word arithmetic on actual canonical residue banks
(intmult-handoff/completion-proof ch. 03–04): carry-free `ZMod p`
addition/subtraction at every physical record of a full bank, with the
modulus tally header, `p ≤ m+2`, `m` dominated by `R`, physical length
`≤ N`. No clock enumeration: one zipped record sweep
(`Duo.plus_task`, and `Duo.calculate` with `fpSub` for subtraction),
reindexed along `i ↦ mkDuo i` and rescaled from the `m`-scale to
`(R,N)` by `StrokeAllowance.converts`. This is the local arithmetic
underlying `MintAcc.Step.collect` (`u.z + f u.c`) and, pointwise, the
`partialTable`/`mixTable`/`scatterTable`/`finishTable` bank updates. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeWordSum
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativeFourier.Route NativeLiveFieldStep NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {I : Type} {R N m p len : I → ℕ}
  (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
  (hpm : ∀ i, p i ≤ m i + 2)
  (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
  (x y : ∀ i, Fin (len i) → ZMod (p i))

/-- The `Duo` record bundle at family address `i`: scale `m i`,
length `len i`, modulus `p i`, banks `x i`, `y i`. -/
def mkDuo (i : I) : Duo where
  R := m i
  n := len i
  p := p i
  prime := hp i
  odd := hodd i
  small := by have h := hpm i; omega
  x := x i
  y := y i

/-- Modulus domination at scale `R`. -/
theorem pDomR (hm : Dom R m) (hpm : ∀ i, p i ≤ m i + 2) : Dom R p :=
  ((Dom.const _ 2).add hm).mono (fun i => by have h := hpm i; omega)

/-- Canonical `residueBuffer` banks are definitionally `bornBank`. -/
theorem residue_eq_born (f : ∀ i, Fin (len i) → ZMod (p i)) (i : I) :
    residueBuffer (f i) = bornBank (f i) := rfl

/-- Physical length of a canonical bank is at most `N i`. -/
theorem residue_length_le (hp : ∀ i, (p i).Prime) (hlen : ∀ i, len i ≤ N i)
    (f : ∀ i, Fin (len i) → ZMod (p i)) (i : I) :
    (residueBuffer (f i)).length ≤ N i := by
  haveI : NeZero (p i) := ⟨(hp i).pos.ne'⟩
  rw [residueBuffer_length]; exact hlen i

/-- Fast pointwise addition of two full canonical banks, with modulus
header: `(tally p, residueBuffer x, residueBuffer y) ↦
residueBuffer (x + y)`, at clocks `(R, N)`. -/
theorem addBank (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
    (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
    (x y : ∀ i, Fin (len i) → ZMod (p i)) :
    Fast R N (fun i => (tally (p i), residueBuffer (x i), residueBuffer (y i)))
      (fun i => residueBuffer (x i + y i)) := by
  haveI : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  haveI : ∀ i, NeZero (p i) := fun i => ⟨(hp i).pos.ne'⟩
  refine StrokeAllowance.converts hm hlen ?_
  exact (Duo.plus_task.on (mkDuo hp hodd hpm x y)).eq (fun i => rfl)

/-- Fast pointwise subtraction of two full canonical banks, with
modulus header: `(tally p, residueBuffer x, residueBuffer y) ↦
residueBuffer (x - y)`, at clocks `(R, N)`. -/
theorem subBank (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
    (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
    (x y : ∀ i, Fin (len i) → ZMod (p i)) :
    Fast R N (fun i => (tally (p i), residueBuffer (x i), residueBuffer (y i)))
      (fun i => residueBuffer (x i - y i)) := by
  haveI : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  haveI : ∀ i, NeZero (p i) := fun i => ⟨(hp i).pos.ne'⟩
  have hsub : ∀ a : Duo, ∀ k : Fin a.n,
      cut (fpSub (born a.p, born (a.x k).val, born (a.y k).val))
        = born ((a.x - a.y) k).val := by
    intro a k
    exact cut_fpSub a.prime.pos (birthValue _)
      (by rw [birthValue, ZMod.natCast_zmod_val])
      (by rw [birthValue, ZMod.natCast_zmod_val])
  have h := Duo.calculate (f := fun q : Word × Word × Word => cut (fpSub q))
    (fpSub_poly.compose polyCut) (fun a => a.x - a.y) hsub
  refine StrokeAllowance.converts hm hlen ?_
  exact (h.on (mkDuo hp hodd hpm x y)).eq (fun i => rfl)

#print axioms addBank
#print axioms subBank
end
end AdaptiveTape.NativeSite.AstraMint.StrokeWordSum
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
