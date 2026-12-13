/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatchABI

namespace AdaptiveTape.NativeMatch

open NativePairLoop.Path NativeCycle NativeSite NativeLarge
open AdaptiveNativeDigitOrdinal

variable {p : ℕ} [Fact p.Prime] {l : Limits}

/-- The `advance` token sends the column at site digit `i` to the column
at the cyclically next digit `(i.val + 1) % s.b`, for `s = a.site id right`.
Stated with the site's own dimensions and `s.count`, with no shape casts
in the statement; the shape cast is confined to the proof and discharged
from `tokAct_advance_single` by comparing flat indices. -/
theorem tokAct_advance_column (a : Compiler l) (id : ℕ) (right : Bool) (w : ℕ)
    (u : Fin (a.site id right).P) (i : Fin (a.site id right).b)
    (v : Fin (a.site id right).S) (z : ZMod p) :
    tokAct (M := p) a.emit w (.advance id right)
        (column (a.site id right).count u i v z)
      = column (a.site id right).count u
          ⟨(i.val + 1) % (a.site id right).b,
            Nat.mod_lt _ (a.site id right).hb⟩ v z := by
  haveI : NeZero (a.site id right).b := ⟨(a.site id right).hb.ne'⟩
  have hc : Legal l (wrapControl l (a.site id right).P (a.site id right).b
      (a.site id right).S) :=
    wrapControl_legal l (a.site id right).hp (a.site id right).hb
      (a.site id right).hs (a.site id right).count (a.site id right).small
      ((Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (a.site id right).steps) a.hw
  have hP : (shape ((a.site id right).advance a.hw).2).P
      = (a.site id right).P := shape_wrapControl_P hc
  have hb : (shape ((a.site id right).advance a.hw).2).b
      = (a.site id right).b := shape_wrapControl_b hc
  have hS : (shape ((a.site id right).advance a.hw).2).S
      = (a.site id right).S := shape_wrapControl_S hc
  haveI : NeZero (shape ((a.site id right).advance a.hw).2).b :=
    ⟨by rw [hb]; exact (a.site id right).hb.ne'⟩
  have hsrc : Fin.cast (shape_volume ((a.site id right).advance a.hw).2)
        (idx (⟨u.val, by rw [hP]; exact u.isLt⟩ :
            Fin (shape ((a.site id right).advance a.hw).2).P)
          (⟨i.val, by rw [hb]; exact i.isLt⟩ :
            Fin (shape ((a.site id right).advance a.hw).2).b)
          (⟨v.val, by rw [hS]; exact v.isLt⟩ :
            Fin (shape ((a.site id right).advance a.hw).2).S))
      = Fin.cast (a.site id right).count (idx u i v) := by
    apply Fin.ext
    simp [idx_val, hP, hb, hS]
  have htgt : Fin.cast (shape_volume ((a.site id right).advance a.hw).2)
        (idx (⟨u.val, by rw [hP]; exact u.isLt⟩ :
            Fin (shape ((a.site id right).advance a.hw).2).P)
          (clockAdvance (⟨i.val, by rw [hb]; exact i.isLt⟩ :
            Fin (shape ((a.site id right).advance a.hw).2).b))
          (⟨v.val, by rw [hS]; exact v.isLt⟩ :
            Fin (shape ((a.site id right).advance a.hw).2).S))
      = Fin.cast (a.site id right).count
          (idx u ⟨(i.val + 1) % (a.site id right).b,
            Nat.mod_lt _ (a.site id right).hb⟩ v) := by
    apply Fin.ext
    simp [idx_val, clockAdvance_val, hP, hb, hS]
  have hsingle := tokAct_advance_single (M := p) a id right w z
    (⟨u.val, by rw [hP]; exact u.isLt⟩ :
      Fin (shape ((a.site id right).advance a.hw).2).P)
    (⟨i.val, by rw [hb]; exact i.isLt⟩ :
      Fin (shape ((a.site id right).advance a.hw).2).b)
    (⟨v.val, by rw [hS]; exact v.isLt⟩ :
      Fin (shape ((a.site id right).advance a.hw).2).S)
  unfold column
  rw [← hsrc, hsingle, htgt]

#print axioms tokAct_advance_column

end AdaptiveTape.NativeMatch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
