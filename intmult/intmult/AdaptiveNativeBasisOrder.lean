/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleDim

namespace AdaptiveTape.NativeCycle

/-- Reassociate the clock-tensor index sigma/product nesting into the
left-nested product `((((Fin b × Fin d) × Fin b) × Fin m) × Fin n)`,
i.e. coordinates in order: left clock `i`, phase `k`, right clock `j`,
left child `u`, right child `v`. The two `ZMod b` clocks are sent to
`Fin b` via their representatives `ZMod.val`. -/
def clockIndexPack (b d m n : ℕ) [NeZero b] :
    ClockTensorIndex b (Fin d) (Fin m) (Fin n) ≃
      ((((Fin b × Fin d) × Fin b) × Fin m) × Fin n) where
  toFun x := ((((⟨x.1.val, x.1.val_lt⟩, x.2.2.1), ⟨x.2.1.val, x.2.1.val_lt⟩),
    x.2.2.2.1), x.2.2.2.2)
  invFun y := ⟨(y.1.1.1.1.val : ZMod b), (y.1.1.2.val : ZMod b),
    y.1.1.1.2, y.1.2, y.2⟩
  left_inv := by
    intro ⟨i, j, k, u, v⟩
    simp [ZMod.natCast_zmod_val]
  right_inv := by
    intro ⟨⟨⟨⟨i, k⟩, j⟩, u⟩, v⟩
    simp [ZMod.val_natCast_of_lt i.isLt, ZMod.val_natCast_of_lt j.isLt]

/-- Pack a left-nested product of `Fin`s into a single `Fin` by repeated
application of `finProdFinEquiv`, then cast the size to `b*b*d*m*n`. -/
def clockIndexFinPack (b d m n : ℕ) :
    ((((Fin b × Fin d) × Fin b) × Fin m) × Fin n) ≃ Fin (b * b * d * m * n) :=
  ((((finProdFinEquiv.prodCongr (Equiv.refl (Fin b))).trans finProdFinEquiv
      |>.prodCongr (Equiv.refl (Fin m))).trans finProdFinEquiv
      |>.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv).trans
    (finCongr (by ring))

/-- The canonical mixed-radix identification of the clock-tensor index
type with `Fin (b*b*d*m*n)`, in the coordinate order
left clock, phase, right clock, left child, right child. -/
def clockIndexEquiv (b d m n : ℕ) [NeZero b] :
    ClockTensorIndex b (Fin d) (Fin m) (Fin n) ≃ Fin (b * b * d * m * n) :=
  (clockIndexPack b d m n).trans (clockIndexFinPack b d m n)

/-- Explicit value of `clockIndexEquiv`: for
`x = ⟨i, j, k, u, v⟩` (left clock `i`, right clock `j`, phase index `k`,
left child `u`, right child `v`) the result is
`((((i.val*d + k.val)*b + j.val)*m + u.val)*n + v.val)`. -/
theorem clockIndexEquiv_val (b d m n : ℕ) [NeZero b]
    (x : ClockTensorIndex b (Fin d) (Fin m) (Fin n)) :
    (clockIndexEquiv b d m n x).val =
      ((((x.1.val * d + x.2.2.1.val) * b + x.2.1.val) * m +
        x.2.2.2.1.val) * n + x.2.2.2.2.val) := by
  obtain ⟨i, j, k, u, v⟩ := x
  simp [clockIndexEquiv, clockIndexPack, clockIndexFinPack, finProdFinEquiv]
  ring

#print axioms clockIndexEquiv
#print axioms clockIndexEquiv_val

end AdaptiveTape.NativeCycle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
