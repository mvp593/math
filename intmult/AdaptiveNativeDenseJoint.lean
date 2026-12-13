/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI

/-!
# Dense joint (phase-only) index unpacking on tallies

Per chapters 03 (§2: the operator `V` of `VU = qUV` acts at the current
first clock, with no advance; the joint matrix is diagonal in the clock,
cf. `AdaptiveNativePhaseOnly.phaseOnlyMatrix`) and 04 of
`intmult-handoff/completion-proof`, this file realizes the joint-index
decomposition `(b * d)`-index ↔ `(first clock, second index)` on tallies,
*together with* the diagonal-clock equality test, by a single polynomial
tape operation `jointT`:

* input `(d, q, h)` as tallies (`Tally × Tally × Tally`);
* `Staff.quot (q, d)` gives `(q / d, q % d)`, i.e. the
  `finProdFinEquiv.symm q` components `(q₁, q₂)` with `q = q₂ + d * q₁`;
* `Staff.quot (h, d)` gives `(h / d, h % d) = ((finProdFinEquiv.symm h).1,
  (finProdFinEquiv.symm h).2)`;
* the Bool is the tally-length equality (via `Code.Iter.linked`) of the
  two first-clock tallies, i.e. `decide ((finProdFinEquiv.symm h).1 =
  (finProdFinEquiv.symm q).1)`;
* the three tallies returned are, in order, `q₁`, `h₂`, `q₂` — exactly the
  data of the phase-only joint tile: output clock/first component of `q`,
  second component of `h`, second component of `q`.

`jointT` is `Poly` (composition of `Staff.quot`, projections and the
length-equality test), and on `tally d, tally q.val, tally h.val` for
`q h : Fin (b * d)` with `b, d > 0` it equals the stated tuple built from
`finProdFinEquiv.symm`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff

/-- The dense joint operation on `(d, q, h)` tallies: unpack both joint
indices by division by `d` (`Staff.quot`), test equality of the first
components (by tally length), and return the test together with
`(q₁, h₂, q₂)`. -/
def jointT (x : Tally × Tally × Tally) : Bool × Tally × Tally × Tally :=
  let qd := Staff.quot (x.2.1, x.1)
  let hd := Staff.quot (x.2.2, x.1)
  (decide (qd.1.length = hd.1.length), qd.1, hd.2, qd.2)

/-- **`jointT` is `Poly`**: it is built from `Staff.quot`
(`Staff.stable_q`), projections, and the length-equality test
`Code.Iter.linked`. -/
@[fun_prop]
theorem jointT_poly : Poly jointT := by
  have hproj_q : Poly (fun x : Tally × Tally × Tally => (x.2.1, x.1)) := by fun_prop
  have hproj_h : Poly (fun x : Tally × Tally × Tally => (x.2.2, x.1)) := by fun_prop
  have hqd : Poly (fun x : Tally × Tally × Tally => Staff.quot (x.2.1, x.1)) :=
    hproj_q.compose Staff.stable_q
  have hhd : Poly (fun x : Tally × Tally × Tally => Staff.quot (x.2.2, x.1)) :=
    hproj_h.compose Staff.stable_q
  have hlen : Poly (fun p : Tally × Tally => decide (p.1.length = p.2.length)) :=
    Code.Iter.linked.poly
  have hbool : Poly (fun x : Tally × Tally × Tally =>
      decide ((Staff.quot (x.2.1, x.1)).1.length
        = (Staff.quot (x.2.2, x.1)).1.length)) :=
    (hqd.fstCompose.pair hhd.fstCompose).compose hlen
  unfold jointT
  exact hbool.pair (hqd.fstCompose.pair (hhd.sndCompose.pair hqd.sndCompose))

/-- The first component of `finProdFinEquiv.symm q` is `q.val / d`. -/
theorem finProdFinEquiv_symm_fst_val {b d : ℕ} (q : Fin (b * d)) :
    (finProdFinEquiv.symm q).1.val = q.val / d := by
  simp [finProdFinEquiv, Fin.divNat]

/-- The second component of `finProdFinEquiv.symm q` is `q.val % d`. -/
theorem finProdFinEquiv_symm_snd_val {b d : ℕ} (q : Fin (b * d)) :
    (finProdFinEquiv.symm q).2.val = q.val % d := by
  simp [finProdFinEquiv, Fin.modNat]

/-- **Exact dense joint unpacking.**  For `q h : Fin (b * d)` with `b, d`
positive, `jointT` on `(tally d, tally q.val, tally h.val)` returns the
diagonal-clock equality test and `(q₁, h₂, q₂)` as tallies, where
`q₁ = (finProdFinEquiv.symm q).1`, `q₂ = (finProdFinEquiv.symm q).2` and
`h₂ = (finProdFinEquiv.symm h).2`. -/
theorem jointT_tally {b d : ℕ} (_hb : 0 < b) (_hd : 0 < d)
    (q h : Fin (b * d)) :
    jointT (tally d, tally q.val, tally h.val) =
      (decide ((finProdFinEquiv.symm h).1 = (finProdFinEquiv.symm q).1),
        tally (finProdFinEquiv.symm q).1.val,
        tally (finProdFinEquiv.symm h).2.val,
        tally (finProdFinEquiv.symm q).2.val) := by
  have hquot_q : Staff.quot (tally q.val, tally d) =
      (tally (q.val / d), tally (q.val % d)) := by
    simpa using Staff.quot_r q.val d
  have hquot_h : Staff.quot (tally h.val, tally d) =
      (tally (h.val / d), tally (h.val % d)) := by
    simpa using Staff.quot_r h.val d
  unfold jointT
  simp only []
  rw [hquot_q, hquot_h]
  simp only [tally_length, finProdFinEquiv_symm_fst_val,
    finProdFinEquiv_symm_snd_val, Fin.ext_iff, eq_comm]

#print axioms jointT_poly
#print axioms finProdFinEquiv_symm_fst_val
#print axioms finProdFinEquiv_symm_snd_val
#print axioms jointT_tally

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
