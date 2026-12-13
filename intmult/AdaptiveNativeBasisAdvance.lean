/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleDim

/-!
Basis-vector actions of the two clock advances on `clockTensorBasis`
(chapters 03 §2 / 04: a sum node applies the first selected stage and
advances its clock, resp. the second with the phase `q ^ i` for the
current first clock `i`).

Here `S` is a general commutative `K`-algebra (the phase/coefficient
ring for the advances), and `M`, `N` are `K`-modules.  The clock rows
are over `S ⊗[K] (M ⊗[K] N)`, acted on by `S` through the left factor.
No downstream or `WalshVisit` imports are used.
-/

namespace AdaptiveTape.NativeCycle

open scoped TensorProduct

variable {K S M N : Type*} [Field K] [CommRing S] [Algebra K S]
  [AddCommGroup M] [Module K M] [AddCommGroup N] [Module K N]
  {b : ℕ} [NeZero b]
  {ιS ιM ιN : Type*}
  (bS : Module.Basis ιS K S) (bM : Module.Basis ιM K M) (bN : Module.Basis ιN K N)

/-- The clock-tensor basis vector at `(i, j, s, k, n)` is the double
`Pi.single` of the pure tensor `bS s ⊗ₜ bM k ⊗ₜ bN n`. -/
theorem clockTensorBasis_apply (i j : ZMod b) (s : ιS) (k : ιM) (n : ιN) :
    clockTensorBasis (b := b) bS bM bN ⟨i, j, s, k, n⟩ =
      Pi.single i (Pi.single j (bS s ⊗ₜ[K] (bM k ⊗ₜ[K] bN n))) := by
  simp [clockTensorBasis, Pi.basis_apply, Module.Basis.tensorProduct_apply]

/-- `leftAdvance` applied to a clock-tensor basis vector is the double
single at the left clock advanced by `1`, with the stage at the
original left clock `i` applied to the pure tensor. -/
theorem leftAdvance_clockTensorBasis_apply
    (L : ZMod b → Module.End S (S ⊗[K] (M ⊗[K] N)))
    (i j : ZMod b) (s : ιS) (k : ιM) (n : ιN) :
    AdaptiveTape.leftAdvance L
        (clockTensorBasis (b := b) bS bM bN ⟨i, j, s, k, n⟩) =
      Pi.single (i + 1)
        (Pi.single j (L i (bS s ⊗ₜ[K] (bM k ⊗ₜ[K] bN n)))) := by
  rw [clockTensorBasis_apply bS bM bN]
  funext p q
  change L (p - 1) ((Pi.single i (Pi.single j (bS s ⊗ₜ[K] (bM k ⊗ₜ[K] bN n))) :
      AdaptiveTape.ClockRows b (S ⊗[K] (M ⊗[K] N))) (p - 1) q) = _
  by_cases hp : p - 1 = i
  · have hpp : p = i + 1 := sub_eq_iff_eq_add.mp hp
    by_cases hq : q = j
    · subst hq
      rw [hpp]
      simp [Pi.single_apply, hp]
    · simp [Pi.single_apply, hp, hq, hpp]
  · have hpp : p ≠ i + 1 := by
      intro h
      apply hp
      rw [h, add_sub_cancel_right]
    simp [Pi.single_apply, hp, hpp]

/-- `rightAdvance q` applied to a clock-tensor basis vector is
`q ^ i.val` (for the original left clock `i`) times the stage at the
original right clock `j`, as a double single at the right clock
advanced by `1`. -/
theorem rightAdvance_clockTensorBasis_apply (q : S)
    (L : ZMod b → Module.End S (S ⊗[K] (M ⊗[K] N)))
    (i j : ZMod b) (s : ιS) (k : ιM) (n : ιN) :
    AdaptiveTape.rightAdvance q L
        (clockTensorBasis (b := b) bS bM bN ⟨i, j, s, k, n⟩) =
      Pi.single i
        (Pi.single (j + 1) (q ^ i.val • L j (bS s ⊗ₜ[K] (bM k ⊗ₜ[K] bN n)))) := by
  rw [clockTensorBasis_apply bS bM bN]
  funext p q'
  change q ^ p.val • L (q' - 1)
      ((Pi.single i (Pi.single j (bS s ⊗ₜ[K] (bM k ⊗ₜ[K] bN n))) :
        AdaptiveTape.ClockRows b (S ⊗[K] (M ⊗[K] N))) p (q' - 1)) = _
  by_cases hp : p = i
  · by_cases hq : q' - 1 = j
    · have hqq : q' = j + 1 := sub_eq_iff_eq_add.mp hq
      subst hp
      subst hqq
      simp [Pi.single_apply]
    · have hqq : q' ≠ j + 1 := by
        intro h
        apply hq
        rw [h, add_sub_cancel_right]
      simp [Pi.single_apply, hp, hq, hqq]
  · simp [Pi.single_apply, hp]

#print axioms clockTensorBasis_apply
#print axioms leftAdvance_clockTensorBasis_apply
#print axioms rightAdvance_clockTensorBasis_apply

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
