/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFieldWire

/-!
# Head-row wire for `AdaptiveNativeStrokeMinor.grow`

Per chapters 03 (§3: reductions mod `p` after every scalar operation) and 04
of `intmult-handoff/completion-proof`, the first (head) row of the bordered
inverse in `AdaptiveNativeStrokeMinor.grow` is

`Fin.cons d (fun j => -(d * left j))`,

where `d` is the inverse pivot and `left j` are the entries of the left
residual row.  On tally-encoded `ZMod p` values (`[Fact p.Prime]`, all of
`p`, `d`, `left` varying; nothing hardcoded) this file supplies the compact
polynomial control

`headT (tally p, tally d.val, leftTallies) =
  tally d.val :: leftTallies.map (fun z => tally (-(d * z)).val)`,

realised as `Poly` from the field wires `mulFieldT`/`negFieldT` of
`AdaptiveNativeStrokeFieldWire` (hence the tally primitives of
`AdaptiveNativePolyMul`/`NativePrice`) via one `polyPush` over the left
tallies and one `Poly.cons` prepending `d`.  Exact semantics are stated on
`List.ofFn` tally values, including the empty case.  No downstream or
WalshVisit imports.  No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.HeadWireSlim29

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open AdaptiveTape.StrokeMinor.FieldWire

variable {p : ℕ} [Fact p.Prime]

/-! ## One tail entry: `z ↦ -(d * z)` on tallies -/

/-- Tail entry at common data `(p, d)`: `negFieldT (p, mulFieldT (p, d, z))`,
i.e. the tally of `-(d * z)` on least residues, reduced mod `p` at each
field operation. -/
def entry (q : (Tally × Tally) × Tally) : Tally :=
  negFieldT (q.1.1, mulFieldT (q.1.1, q.1.2, q.2))

theorem entry_poly : Poly entry := by
  unfold entry
  fun_prop

/-- **Pointwise semantics**: on least-residue tallies,
`entry ((tally p, tally d.val), tally z.val) = tally (-(d * z)).val`. -/
theorem entry_tally_val (d z : ZMod p) :
    entry ((tally p, tally d.val), tally z.val) = tally (-(d * z)).val := by
  unfold entry
  rw [mulFieldT_tally_val, negFieldT_tally_val]

/-- The output length is `(-(d * z)).val`, in particular `< p`. -/
theorem entry_tally_val_length (d z : ZMod p) :
    (entry ((tally p, tally d.val), tally z.val)).length = (-(d * z)).val := by
  rw [entry_tally_val, tally_length]

/-! ## The tail: map `entry` over the left tallies -/

/-- Tail entries: `polyPush entry` at common `(p, d)` over the left tallies. -/
def tailT (q : Tally × Tally × List Tally) : List Tally :=
  polyPush entry ((q.1, q.2.1), q.2.2)

/-- **`tailT` is `Poly`**: a `polyPush` of the `Poly` entry after preparing
`(p, d)` as the common data. -/
theorem tailT_poly : Poly tailT := by
  have hpush : Poly (polyPush entry) :=
    Poly.push (([] : Tally), ([] : Tally)) ([] : Tally) entry_poly
  have hprep : Poly (fun q : Tally × Tally × List Tally =>
      (((q.1, q.2.1), q.2.2) : (Tally × Tally) × List Tally)) := by fun_prop
  exact hprep.compose hpush

/-- Exact unfolding: the tail is the tally map `z ↦ -(d * z)` (as tallies). -/
theorem tailT_eq_map (q : Tally × Tally × List Tally) :
    tailT q = q.2.2.map (fun z => negFieldT (q.1, mulFieldT (q.1, q.2.1, z))) := by
  simp [tailT, polyPush, entry]

theorem tailT_length (q : Tally × Tally × List Tally) :
    (tailT q).length = q.2.2.length := by
  simp [tailT_eq_map]

/-! ## The head row: `d :: tail` -/

/-- Head row of the bordered inverse on tallies: prepend the pivot tally
`d` to the tail `-(d * left ·)`.  This is the tally form of `grow`'s first
row `Fin.cons d (fun j => -(d * left j))`. -/
def headT (q : Tally × Tally × List Tally) : List Tally :=
  q.2.1 :: tailT q

/-- **`headT` is `Poly`**: pairing the pivot tally with the `Poly` tail and
composing with `Poly.cons`, uniformly in `p`, `d` and the left tallies. -/
theorem headT_poly : Poly headT := by
  have hpair : Poly (fun q : Tally × Tally × List Tally => (q.2.1, tailT q)) := by
    apply Poly.pair _ tailT_poly
    fun_prop
  have hcons : Poly (fun q : Tally × Tally × List Tally => (q.2.1, tailT q)) :=
    hpair
  have h := hcons.compose Poly.cons
  exact h

theorem headT_cons_map (q : Tally × Tally × List Tally) :
    headT q = q.2.1 ::
      q.2.2.map (fun z => negFieldT (q.1, mulFieldT (q.1, q.2.1, z))) := by
  simp [headT, tailT_eq_map]

theorem headT_length (q : Tally × Tally × List Tally) :
    (headT q).length = q.2.2.length + 1 := by
  simp [headT, tailT_length]

theorem headT_head (q : Tally × Tally × List Tally) :
    (headT q).headD [] = q.2.1 := by
  simp [headT]

/-! ## Exact semantics on `List.ofFn` tally values -/

/-- **Exact head-row semantics**: for every `n`, every `d : ZMod p` and
every left row `left : Fin n → ZMod p`,

`headT (tally p, tally d.val, List.ofFn (fun i => tally (left i).val)) =
  tally d.val :: List.ofFn (fun i => tally (-(d * left i)).val)`,

the tally form of `grow`'s head row `Fin.cons d (fun j => -(d * left j))`. -/
theorem headT_ofFn {n : ℕ} (d : ZMod p) (left : Fin n → ZMod p) :
    headT (tally p, tally d.val, List.ofFn (fun i => tally (left i).val)) =
      tally d.val :: List.ofFn (fun i => tally (-(d * left i)).val) := by
  rw [headT_cons_map]
  simp only [List.map_ofFn]
  congr 1
  congr 1
  funext i
  simp only [Function.comp_apply]
  rw [mulFieldT_tally_val, negFieldT_tally_val]

/-- The `i`-th tail entry (`i` past the prepended head) is the tally of
`-(d * left i)`, for `i : Fin n`. -/
theorem headT_ofFn_get_succ {n : ℕ} (d : ZMod p) (left : Fin n → ZMod p)
    (i : Fin n) :
    (headT (tally p, tally d.val, List.ofFn (fun j => tally (left j).val)))[i.val + 1]'
        (by rw [headT_length]; simp [i.isLt]) =
      tally (-(d * left i)).val := by
  have hhead := headT_ofFn d left
  simp only [hhead, List.getElem_cons_succ, List.getElem_ofFn]

/-- **Empty case**: the head row over no left entries is the singleton
pivot tally `[tally d.val]`. -/
theorem headT_ofFn_zero (d : ZMod p) (left : Fin 0 → ZMod p) :
    headT (tally p, tally d.val, List.ofFn (fun i => tally (left i).val)) =
      [tally d.val] := by
  rw [headT_ofFn]
  simp

/-- Empty left list for arbitrary pivot/modulus tallies: `[d]` is returned. -/
theorem headT_empty (pt dt : Tally) :
    headT (pt, dt, []) = [dt] := by
  simp [headT, tailT_eq_map]

#print axioms entry_poly
#print axioms entry_tally_val
#print axioms tailT_poly
#print axioms headT_poly
#print axioms headT_cons_map
#print axioms headT_ofFn
#print axioms headT_ofFn_get_succ
#print axioms headT_ofFn_zero
#print axioms headT_empty

end AdaptiveTape.StrokeMinor.HeadWireSlim29
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
