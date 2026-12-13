/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowTab

/-!
# Native row clipping (`clipT`) — guard for cyclotomic table append

Per chapters 03 (§3: reductions mod `p` after every scalar operation; true
scalar encoding keeps coefficients in `[0, p)`) and 04 (§§1–2: trace by
construction / actual stage guard) of
`intmult-handoff/completion-proof`, this file builds, for
`q = (n, p-tally, r)`, the row of length `n.length` whose `i`-th tally is
the `i`-th entry of `r` (`atT r (tally i)`, default `[]`) when that
entry's length does not exceed `p.length`, and `[]` otherwise
(`(0 ≤ p.length)` always, so clipping `[]` leaves `[]`).

`clipT q = tabulateT (clipEntry) ((q.2.1, q.2.2), q.1)`, where the entry
function `clipEntry ((ptally, r), i) = bif decide ((atT (r, i)).length ≤ ptally.length)
then atT (r, i) else []` is `Poly` (`Poly.choose`, with the length test by
negated `Iter.small`, mirroring `leadsLe_poly` in `AdaptiveNativeRowNext`).
Hence `clipT` is `Poly` by `tabulateT_poly`.  No downstream or WalshVisit
imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- One clipped entry: the tally `atT (r, i)` when its length does not
exceed `ptally.length`, else the empty tally. -/
def clipEntry (s : (Tally × Row) × Tally) : Tally :=
  bif decide ((atT (s.1.2, s.2)).length ≤ s.1.1.length)
  then atT (s.1.2, s.2) else []

/-- Length test `decide (a ≤ b) = !decide (b < a)` as `Poly` on the
entry input `((ptally, r), i)`, via negated `Iter.small` on
`(ptally, atT (r, i))`. -/
theorem clipEntry_le_poly :
    Poly (fun s : (Tally × Row) × Tally =>
      decide ((atT (s.1.2, s.2)).length ≤ s.1.1.length)) := by
  have hle : ∀ a b : ℕ, decide (a ≤ b) = !decide (b < a) := by
    intro a b
    by_cases h : a ≤ b
    · simp [h, show ¬ b < a by omega]
    · simp [h, show b < a by omega]
  have hpair : Poly (fun s : (Tally × Row) × Tally =>
      (((s.1.1, atT (s.1.2, s.2)) : Tally × Tally))) := by
    have hpt : Poly (fun s : (Tally × Row) × Tally => s.1.1) := by fun_prop
    have hat : Poly (fun s : (Tally × Row) × Tally => atT (s.1.2, s.2)) := by
      have hri : Poly (fun s : (Tally × Row) × Tally => ((s.1.2, s.2) : Row × Tally)) := by
        fun_prop
      exact hri.compose atT_poly
    exact hpt.pair hat
  have hsmall : Poly (fun s : (Tally × Row) × Tally =>
      !decide (s.1.1.length < (atT (s.1.2, s.2)).length)) := by
    have h := (hpair.compose Iter.small_easy.poly).compose Iter.negate.poly
    simpa [Iter.small] using h
  have heq : (fun s : (Tally × Row) × Tally =>
        decide ((atT (s.1.2, s.2)).length ≤ s.1.1.length)) =
      (fun s : (Tally × Row) × Tally =>
        !decide (s.1.1.length < (atT (s.1.2, s.2)).length)) := by
    funext s
    exact hle _ _
  rw [heq]
  exact hsmall

/-- **`clipEntry` is `Poly`**: `Poly.choose` between `atT` and the
constant `[]` along the length test. -/
theorem clipEntry_poly : Poly clipEntry := by
  have hthen : Poly (fun s : (Tally × Row) × Tally => atT (s.1.2, s.2)) := by
    have hri : Poly (fun s : (Tally × Row) × Tally => ((s.1.2, s.2) : Row × Tally)) := by
      fun_prop
    exact hri.compose atT_poly
  have heq : clipEntry = (fun s : (Tally × Row) × Tally =>
      bif decide ((atT (s.1.2, s.2)).length ≤ s.1.1.length)
      then atT (s.1.2, s.2) else []) := rfl
  rw [heq]
  exact Poly.choose clipEntry_le_poly hthen (by fun_prop)

/-- The clipped row: `n.length` entries, `i`-th entry `clipEntry`
of `((ptally, r), tally i)`, built by the generic `tabulateT` gather
over `rangeT n` with context `(ptally, r)`. -/
def clipT (q : Tally × Tally × Row) : Row :=
  tabulateT clipEntry ((q.2.1, q.2.2), q.1)

/-- **`clipT` is `Poly`**: `tabulateT_poly` of `clipEntry_poly` after the
`Easy` reassociation `q ↦ ((q.2.1, q.2.2), q.1)`. -/
theorem clipT_poly : Poly clipT := by
  have hprep : Poly (fun q : Tally × Tally × Row =>
      (((q.2.1, q.2.2), q.1) : (Tally × Row) × Tally)) := by fun_prop
  have heq : clipT = (fun q : Tally × Tally × Row =>
      tabulateT clipEntry ((q.2.1, q.2.2), q.1)) := rfl
  rw [heq]
  exact hprep.compose (tabulateT_poly clipEntry_poly)

/-- Exact form: `clipT q` is `List.ofFn` over `q.1.length` of the clipped
entries. -/
theorem clipT_eq_ofFn (q : Tally × Tally × Row) :
    clipT q = List.ofFn (fun i : Fin q.1.length =>
      clipEntry ((q.2.1, q.2.2), tally i.val)) := by
  unfold clipT
  exact tabulateT_eq_ofFn clipEntry _

/-- Length: the clipped row has exactly `n.length` entries, for arbitrary
inputs. -/
theorem clipT_length (q : Tally × Tally × Row) :
    (clipT q).length = q.1.length := by
  unfold clipT
  rw [tabulateT_eq_ofFn, List.length_ofFn]

/-- Entrywise bound: every entry of the clipped row has length at most
`ptally.length`, for arbitrary inputs. -/
theorem clipT_entry_le (q : Tally × Tally × Row) :
    ∀ t ∈ clipT q, t.length ≤ q.2.1.length := by
  unfold clipT
  rw [tabulateT_eq_ofFn]
  intro t ht
  rw [List.mem_ofFn] at ht
  obtain ⟨i, rfl⟩ := ht
  unfold clipEntry
  by_cases h : (atT (q.2.2, tally i.val)).length ≤ q.2.1.length
  · have hdec : decide ((atT (q.2.2, tally i.val)).length ≤ q.2.1.length) = true :=
      decide_eq_true h
    rw [hdec]
    exact h
  · have hdec : decide ((atT (q.2.2, tally i.val)).length ≤ q.2.1.length) = false :=
      decide_eq_false h
    rw [hdec]
    exact Nat.zero_le _

/-- Entry characterization: the `i`-th entry is the clipped lookup. -/
theorem clipT_getElem (q : Tally × Tally × Row) (i : Fin q.1.length) :
    (clipT q)[i.val]? = some (clipEntry ((q.2.1, q.2.2), tally i.val)) := by
  rw [clipT_eq_ofFn]
  simp [i.isLt, List.getElem?_ofFn]

/-- **`clipT` fixes a true encoded row**: for prime `p` (the ambient
`[Fact p.Prime]`), `n` arbitrary and `f : (ZMod p)[X]` arbitrary,
`clipT (tally n, tally p, enc n f) = enc n f`, unconditionally.  Each
entry `tally (f.coeff i).val` has length `(f.coeff i).val < p`
(`ZMod.val_lt`), so the guard keeps it; entries past `n` never occur
since the row has length `n`. -/
theorem clipT_enc (n : ℕ) (f : (ZMod p)[X]) :
    clipT (tally n, tally p, enc n f) = enc n f := by
  unfold enc
  rw [clipT_eq_ofFn]
  simp only [tally_length]
  congr 1
  funext i
  show clipEntry (((tally p,
      List.ofFn (fun j : Fin n => tally (f.coeff j.val).val)), tally i.val)) =
    tally (f.coeff i.val).val
  unfold clipEntry
  have hat : atT (List.ofFn (fun j : Fin n => tally (f.coeff j.val).val),
        tally i.val) = tally (f.coeff i.val).val := by
    have hi : i.val < (List.ofFn (fun j : Fin n =>
        tally (f.coeff j.val).val)).length := by
      simpa using i.isLt
    rw [atT_tally_of_lt hi, List.getElem_ofFn]
  rw [hat]
  have hlt : (tally (f.coeff i.val).val).length ≤ (tally p).length := by
    rw [tally_length, tally_length]
    have hp : 0 < p := (Fact.out : p.Prime).pos
    haveI : NeZero p := ⟨hp.ne'⟩
    exact le_of_lt (ZMod.val_lt _)
  have hdec : decide ((tally (f.coeff i.val).val).length ≤ (tally p).length) = true :=
    decide_eq_true hlt
  rw [hdec]
  rfl

#print axioms clipT_poly
#print axioms clipT_length
#print axioms clipT_entry_le
#print axioms clipT_getElem
#print axioms clipT_enc

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
