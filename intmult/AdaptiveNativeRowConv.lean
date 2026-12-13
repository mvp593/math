/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeRowTab
import AdaptiveNativePolyMul

/-!
# Polynomial convolution of tally coefficient rows (`convT`)

Per chapters 03 (§3: "General products are school polynomial convolution",
reductions mod `p` after every scalar operation) and 04 (trace by
construction: a finite loop is proved by induction on its ordered visits)
of `intmult-handoff/completion-proof`, this file assembles the schoolbook
convolution of two coefficient rows `f`, `g` (rows of tallies) as a single
`Poly` function

`convT (tally n, tally p, f, g) = [c₀, …, c_{n-1}]` (length `n`), where
`cᵢ = polyTally (tally p, [f₀,…,fᵢ], [gᵢ,…,g₀])`
is the dot product of the length-`i+1` prefix of `f` with the reversed
length-`i+1` prefix of `g`, reduced mod `p`.

Construction, exactly as specified: the outer list is `tabulateT` at
`i < n` over the bound tally `tally n`; at each `i` the two prefix lists
are `tabulateT` at `j < i+1` of `atT (f, tally j)` and
`atT (g, subTally (tally i, tally j))`; the entry is `polyTally` of those
two lists with modulus tally `tally p`.

On the encodings `enc n f`, `enc n g` of actual polynomials the output is
exactly `List.ofFn (fun i : Fin n => polyTally (tally p,
List.ofFn (fun j : Fin (i+1) => tally (f.coeff j).val),
List.ofFn (fun j : Fin (i+1) => tally (g.coeff (i-j)).val)))`
(`convT_enc_ofFn`); the scalar identity between this dot product and the
true convolution coefficient is proved elsewhere.  No downstream or
WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open Polynomial

/-! ## Successor tally (the inner bound `i + 1`) -/

/-- Successor on tallies: append one unit. -/
def succT (t : Tally) : Tally := addTally (t, [()])

theorem succT_poly : Poly succT := by
  have hpair : Poly (fun t : Tally => ((t, [()]) : Tally × Tally)) :=
    (show Easy (fun t : Tally => ((t, [()]) : Tally × Tally)) from by
      fun_prop).poly
  exact hpair.compose addTally_poly

theorem succT_tally (i : ℕ) : succT (tally i) = tally (i + 1) := by
  apply tally_eq_of_length
  simp [succT, addTally]

theorem succT_length (t : Tally) : (succT t).length = t.length + 1 := by
  simp [succT, addTally]

/-! ## The two prefix lists at output index `i` -/

/-- Prefix of `f` of length `i+1`: `[f₀, …, fᵢ]` via `tabulateT` of `atT`
at bound `succT (tally i)`. -/
def fPref (s : Row × Tally) : List Tally :=
  tabulateT atT (s.1, succT s.2)

theorem fPref_poly : Poly fPref := by
  have hprep : Poly (fun s : Row × Tally => ((s.1, succT s.2) : Row × Tally)) :=
    (by fun_prop : Poly (fun s : Row × Tally => s.1)).pair
      ((by fun_prop : Poly (fun s : Row × Tally => s.2)).compose succT_poly)
  exact hprep.compose (tabulateT_poly atT_poly)

theorem fPref_tally (F : Row) (i : ℕ) :
    fPref (F, tally i) =
      List.ofFn (fun j : Fin (i + 1) => atT (F, tally j.val)) := by
  unfold fPref
  rw [succT_tally, tabulateT_tally]

theorem fPref_tally_length (F : Row) (i : ℕ) :
    (fPref (F, tally i)).length = i + 1 := by
  rw [fPref_tally, List.length_ofFn]

/-- The `j`-th reversed-prefix entry of `g` at output index `i`:
`atT (g, subTally (tally i, tally j))`. -/
def gPrefFn (s : (Row × Tally) × Tally) : Tally :=
  atT (s.1.1, subTally (s.1.2, s.2))

theorem gPrefFn_poly : Poly gPrefFn := by
  have hpair : Poly (fun s : (Row × Tally) × Tally =>
      ((s.1.2, s.2) : Tally × Tally)) := by
    have h : Easy (fun s : (Row × Tally) × Tally =>
        ((s.1.2, s.2) : Tally × Tally)) := by fun_prop
    exact h.poly
  have hprep : Poly (fun s : (Row × Tally) × Tally =>
      ((s.1.1, subTally (s.1.2, s.2)) : Row × Tally)) :=
    (by fun_prop : Poly (fun s : (Row × Tally) × Tally => s.1.1)).pair
      (hpair.compose subTally_poly)
  exact hprep.compose atT_poly

/-- Reversed prefix of `g` of length `i+1`: `[gᵢ, …, g₀]` via `tabulateT`
of `gPrefFn` at bound `succT (tally i)`. -/
def gPref (s : Row × Tally) : List Tally :=
  tabulateT gPrefFn ((s.1, s.2), succT s.2)

theorem gPref_poly : Poly gPref := by
  have hctx : Poly (fun s : Row × Tally => ((s.1, s.2) : Row × Tally)) := by
    have h : Easy (fun s : Row × Tally => ((s.1, s.2) : Row × Tally)) := by
      fun_prop
    exact h.poly
  have hprep : Poly (fun s : Row × Tally =>
      (((s.1, s.2), succT s.2) : (Row × Tally) × Tally)) :=
    hctx.pair ((by fun_prop : Poly (fun s : Row × Tally => s.2)).compose
      succT_poly)
  exact hprep.compose (tabulateT_poly gPrefFn_poly)

theorem gPref_tally (G : Row) (i : ℕ) :
    gPref (G, tally i) =
      List.ofFn (fun j : Fin (i + 1) => atT (G, tally (i - j.val))) := by
  unfold gPref
  rw [succT_tally, tabulateT_tally]
  congr 1
  funext j
  rw [gPrefFn, subTally_tally]

theorem gPref_tally_length (G : Row) (i : ℕ) :
    (gPref (G, tally i)).length = i + 1 := by
  rw [gPref_tally, List.length_ofFn]

/-! ## One convolution entry and the whole convolution -/

/-- One entry: the dot product mod `p` of the two length-`i+1` prefixes,
from `((n, p, f, g), tally i)`. -/
def rowFn (s : (Tally × Tally × Row × Row) × Tally) : Tally :=
  polyTally (s.1.2.1, fPref (s.1.2.2.1, s.2), gPref (s.1.2.2.2, s.2))

theorem rowFn_poly : Poly rowFn := by
  have hf : Poly (fun s : (Tally × Tally × Row × Row) × Tally =>
      fPref (s.1.2.2.1, s.2)) := by
    have h1 : Poly (fun s : (Tally × Tally × Row × Row) × Tally => s.1.2.2.1) := by
      fun_prop
    have h2 : Poly (fun s : (Tally × Tally × Row × Row) × Tally => s.2) := by
      fun_prop
    exact (h1.pair h2).compose fPref_poly
  have hg : Poly (fun s : (Tally × Tally × Row × Row) × Tally =>
      gPref (s.1.2.2.2, s.2)) := by
    have h1 : Poly (fun s : (Tally × Tally × Row × Row) × Tally => s.1.2.2.2) := by
      fun_prop
    have h2 : Poly (fun s : (Tally × Tally × Row × Row) × Tally => s.2) := by
      fun_prop
    exact (h1.pair h2).compose gPref_poly
  have hprep : Poly (fun s : (Tally × Tally × Row × Row) × Tally =>
      ((s.1.2.1, fPref (s.1.2.2.1, s.2), gPref (s.1.2.2.2, s.2)) :
        Tally × List Tally × List Tally)) :=
    (by fun_prop : Poly (fun s : (Tally × Tally × Row × Row) × Tally =>
      s.1.2.1)).pair (hf.pair hg)
  exact hprep.compose polyTally_poly

/-- **Schoolbook convolution**: from `(tally n, tally p, f, g)`, the outer
`tabulateT` at `i < n` of `rowFn`. -/
def convT (q : Tally × Tally × Row × Row) : Row :=
  tabulateT rowFn (q, q.1)

/-- **`convT` is `Poly`** (arbitrary tally/row inputs). -/
theorem convT_poly : Poly convT := by
  have hprep : Poly (fun q : Tally × Tally × Row × Row =>
      ((q, q.1) : (Tally × Tally × Row × Row) × Tally)) :=
    (show Easy (fun q : Tally × Tally × Row × Row => q) from by
      fun_prop).poly.pair (by fun_prop)
  exact hprep.compose (tabulateT_poly rowFn_poly)

/-- The output has exactly `n` entries on bound `tally n`, for arbitrary
modulus tally and rows. -/
theorem convT_tally_length (n : ℕ) (pt : Tally) (f g : Row) :
    (convT (tally n, pt, f, g)).length = n := by
  unfold convT
  exact tabulateT_tally_length rowFn (tally n, pt, f, g) n

/-- The output length always equals the bound tally's length. -/
theorem convT_length (q : Tally × Tally × Row × Row) :
    (convT q).length = q.1.length := by
  unfold convT
  rw [tabulateT_eq_ofFn, List.length_ofFn]

/-- Every output entry is a dot product mod `p` of two equal-length
(`i+1`) prefix lists, so for a positive modulus its length is
`< p.length` (hence `≤ p.length`), for arbitrary rows. -/
theorem convT_entry_length_lt (q : Tally × Tally × Row × Row)
    (hp : 0 < q.2.1.length) {y : Tally} (hy : y ∈ convT q) :
    y.length < q.2.1.length := by
  unfold convT at hy
  rw [tabulateT_eq_ofFn] at hy
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  unfold rowFn
  rw [polyTally_length _ _ _
    (by rw [fPref_tally_length, gPref_tally_length])]
  exact Nat.mod_lt _ hp

/-- Every output entry length is `≤` the modulus tally length, for
arbitrary rows and positive modulus. -/
theorem convT_entry_length_le (q : Tally × Tally × Row × Row)
    (hp : 0 < q.2.1.length) {y : Tally} (hy : y ∈ convT q) :
    y.length ≤ q.2.1.length :=
  (convT_entry_length_lt q hp hy).le

/-! ## Exact semantics on polynomial encodings -/

/-- Reading the encoding `enc n f` at an in-range index tally gives the
exact coefficient tally (no degree hypothesis needed). -/
theorem atT_enc_of_lt {p : ℕ} [Fact p.Prime] (f : (ZMod p)[X])
    {n k : ℕ} (hk : k < n) :
    atT (enc n f, tally k) = tally (f.coeff k).val := by
  have hlen : k < (enc n f).length := by
    simp only [enc, List.length_ofFn]
    exact hk
  rw [atT_tally_of_lt hlen]
  simp [enc]

/-- **Exact `ofFn` semantics on encodings**: `convT` of
`(tally n, tally p, enc n f, enc n g)` is the list over `i < n` of
`polyTally (tally p, [tally (f.coeff j).val | j ≤ i],
[tally (g.coeff (i-j)).val | j ≤ i])`. -/
theorem convT_enc_ofFn {p : ℕ} [Fact p.Prime] (n : ℕ)
    (f g : (ZMod p)[X]) :
    convT (tally n, tally p, enc n f, enc n g) =
      List.ofFn (fun i : Fin n => polyTally (tally p,
        List.ofFn (fun j : Fin (i.val + 1) => tally (f.coeff j.val).val),
        List.ofFn (fun j : Fin (i.val + 1) =>
          tally (g.coeff (i.val - j.val)).val))) := by
  unfold convT
  rw [tabulateT_tally]
  congr 1
  funext i
  unfold rowFn
  rw [fPref_tally, gPref_tally]
  refine congrArg polyTally ?_
  rw [Prod.mk.injEq, Prod.mk.injEq]
  refine ⟨rfl, ?_, ?_⟩
  · congr 1
    funext j
    exact atT_enc_of_lt f (Nat.lt_of_lt_of_le j.isLt
      (Nat.succ_le_of_lt i.isLt))
  · congr 1
    funext j
    exact atT_enc_of_lt g (Nat.lt_of_le_of_lt
      (Nat.sub_le i.val j.val) i.isLt)

#print axioms succT_poly
#print axioms fPref_poly
#print axioms gPref_poly
#print axioms rowFn_poly
#print axioms convT_poly
#print axioms convT_tally_length
#print axioms convT_entry_length_lt
#print axioms convT_enc_ofFn

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
