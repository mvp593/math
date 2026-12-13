/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul

/-!
# Field operations on tally-encoded `ZMod p` elements (`Poly`)

Per chapters 03 (§3: reductions mod `p` after every scalar operation; the
data field is `F_p`) and 04 of `intmult-handoff/completion-proof`, this file
builds the field-operation wires needed for polynomial compact control of
`AdaptiveNativeStrokeMinor.grow` (whose border update multiplies and adds
field elements): for a variable prime `p` (`[Fact p.Prime]`; no concrete
`p` or `m` is hardcoded, and no inverse is used),

* `addFieldT (tally p, tally a.val, tally b.val) = tally (a + b).val`
* `negFieldT (tally p, tally a.val) = tally (-a).val`
* `subFieldT (tally p, tally a.val, tally b.val) = tally (a - b).val`
* `mulFieldT (tally p, tally a.val, tally b.val) = tally (a * b).val`

for `a b : ZMod p`, each realized as a `Code.Poly` function assembled only
from the checked `AdaptiveTape.NativePrice` tally leaves (`addTally`,
`subTally`, `mulTally`, `modTally`) of `AdaptiveNativePolyMul`'s import
closure.  Reductions mod `p` happen after every operation (chapter 03 §3),
so every output length is `< p` for `p` prime.  No inverse is implemented.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.FieldWire

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice

variable {p : ℕ} [Fact p.Prime]

theorem prime_pos : 0 < p := (Fact.out : p.Prime).pos

theorem prime_neZero : NeZero p := ⟨prime_pos.ne'⟩

/-- If a natural `k` casts to `x : ZMod p`, then `x.val = k % p`. -/
theorem zmod_val_eq_mod_of_cast_eq {k : ℕ} {x : ZMod p}
    (h : ((k : ℕ) : ZMod p) = x) : x.val = k % p := by
  haveI := prime_neZero (p := p)
  have hlt : k % p < p := Nat.mod_lt _ prime_pos
  have hx : x.val = (((k % p : ℕ)) : ZMod p).val := by
    rw [← h, ZMod.natCast_mod]
  rw [hx, ZMod.val_natCast_of_lt hlt]

/-- **Negation value**: `(-a).val = (p - a.val) % p` for `a : ZMod p`. -/
theorem neg_val_eq_mod (a : ZMod p) : (-a).val = (p - a.val) % p := by
  haveI := prime_neZero (p := p)
  apply zmod_val_eq_mod_of_cast_eq
  have hle : a.val ≤ p := (ZMod.val_lt a).le
  rw [Nat.cast_sub hle]
  simp [ZMod.natCast_zmod_val]

/-- **Subtraction value**: `(a - b).val = (a.val + p - b.val) % p`. -/
theorem sub_val_eq_mod (a b : ZMod p) :
    (a - b).val = (a.val + p - b.val) % p := by
  haveI := prime_neZero (p := p)
  apply zmod_val_eq_mod_of_cast_eq
  have hle : b.val ≤ a.val + p := by
    have hb := ZMod.val_lt b
    omega
  rw [Nat.cast_sub hle]
  simp [ZMod.natCast_zmod_val]

/-! ## `addFieldT`: `(a.val + b.val) % p` on tallies -/

/-- Addition of tally-encoded field elements, reduced mod `p`:
`(tally p, tally av, tally bv) ↦ tally ((av + bv) % p)`. -/
def addFieldT (q : Tally × Tally × Tally) : Tally :=
  modTally (addTally (q.2.1, q.2.2), q.1)

@[fun_prop]
theorem addFieldT_poly : Poly addFieldT := by
  unfold addFieldT
  fun_prop

/-- Exact value on tallies, for all naturals (including `p = 0`). -/
theorem addFieldT_tally (pp av bv : ℕ) :
    addFieldT (tally pp, tally av, tally bv) = tally ((av + bv) % pp) := by
  simp [addFieldT, modTally_tally, addTally_tally]

/-- **Pointwise semantics**: on least-residue tallies of `a b : ZMod p`,
`addFieldT` returns `tally (a + b).val`. -/
theorem addFieldT_tally_val (a b : ZMod p) :
    addFieldT (tally p, tally a.val, tally b.val) = tally (a + b).val := by
  haveI := prime_neZero (p := p)
  rw [addFieldT_tally, ZMod.val_add]

/-- The output length is `(a + b).val`, hence `< p`. -/
theorem addFieldT_tally_val_length_lt (a b : ZMod p) :
    (addFieldT (tally p, tally a.val, tally b.val)).length = (a + b).val ∧
      (addFieldT (tally p, tally a.val, tally b.val)).length < p := by
  haveI := prime_neZero (p := p)
  rw [addFieldT_tally_val, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-! ## `negFieldT`: `(p - a.val) % p` on tallies -/

/-- Negation of a tally-encoded field element, reduced mod `p`:
`(tally p, tally av) ↦ tally ((p - av) % p)`.  Truncated subtraction of
tallies (`subTally`) is exact here: no division, no inverse. -/
def negFieldT (q : Tally × Tally) : Tally :=
  modTally (subTally (q.1, q.2), q.1)

@[fun_prop]
theorem negFieldT_poly : Poly negFieldT := by
  unfold negFieldT
  fun_prop

/-- Exact value on tallies, for all naturals (including `p = 0`). -/
theorem negFieldT_tally (pp av : ℕ) :
    negFieldT (tally pp, tally av) = tally ((pp - av) % pp) := by
  simp [negFieldT, modTally_tally, subTally_tally]

/-- **Pointwise semantics**: on the least-residue tally of `a : ZMod p`,
`negFieldT` returns `tally (-a).val`. -/
theorem negFieldT_tally_val (a : ZMod p) :
    negFieldT (tally p, tally a.val) = tally (-a).val := by
  rw [negFieldT_tally, neg_val_eq_mod]

/-- The output length is `(-a).val`, hence `< p`. -/
theorem negFieldT_tally_val_length_lt (a : ZMod p) :
    (negFieldT (tally p, tally a.val)).length = (-a).val ∧
      (negFieldT (tally p, tally a.val)).length < p := by
  haveI := prime_neZero (p := p)
  rw [negFieldT_tally_val, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-! ## `subFieldT`: `(a.val + p - b.val) % p` on tallies -/

/-- Subtraction of tally-encoded field elements, reduced mod `p`:
`(tally p, tally av, tally bv) ↦ tally ((av + p - bv) % p)`, using
truncated tally subtraction `subTally` on `av + p` (never negative:
`bv ≤ p` on least residues, and in general truncated `-` matches the
natural formula). -/
def subFieldT (q : Tally × Tally × Tally) : Tally :=
  modTally (subTally (addTally (q.2.1, q.1), q.2.2), q.1)

@[fun_prop]
theorem subFieldT_poly : Poly subFieldT := by
  unfold subFieldT
  fun_prop

/-- Exact value on tallies, for all naturals (including `p = 0`). -/
theorem subFieldT_tally (pp av bv : ℕ) :
    subFieldT (tally pp, tally av, tally bv) =
      tally ((av + pp - bv) % pp) := by
  simp [subFieldT, modTally_tally, subTally_tally, addTally_tally]

/-- **Pointwise semantics**: on least-residue tallies of `a b : ZMod p`,
`subFieldT` returns `tally (a - b).val`. -/
theorem subFieldT_tally_val (a b : ZMod p) :
    subFieldT (tally p, tally a.val, tally b.val) = tally (a - b).val := by
  rw [subFieldT_tally, sub_val_eq_mod]

/-- The output length is `(a - b).val`, hence `< p`. -/
theorem subFieldT_tally_val_length_lt (a b : ZMod p) :
    (subFieldT (tally p, tally a.val, tally b.val)).length = (a - b).val ∧
      (subFieldT (tally p, tally a.val, tally b.val)).length < p := by
  haveI := prime_neZero (p := p)
  rw [subFieldT_tally_val, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-! ## `mulFieldT`: `(a.val * b.val) % p` on tallies -/

/-- Multiplication of tally-encoded field elements, reduced mod `p`:
`(tally p, tally av, tally bv) ↦ tally ((av * bv) % p)`. -/
def mulFieldT (q : Tally × Tally × Tally) : Tally :=
  modTally (mulTally (q.2.1, q.2.2), q.1)

@[fun_prop]
theorem mulFieldT_poly : Poly mulFieldT := by
  unfold mulFieldT
  fun_prop

/-- Exact value on tallies, for all naturals (including `p = 0`). -/
theorem mulFieldT_tally (pp av bv : ℕ) :
    mulFieldT (tally pp, tally av, tally bv) = tally ((av * bv) % pp) := by
  simp [mulFieldT, modTally_tally, mulTally_tally]

/-- **Pointwise semantics**: on least-residue tallies of `a b : ZMod p`,
`mulFieldT` returns `tally (a * b).val`. -/
theorem mulFieldT_tally_val (a b : ZMod p) :
    mulFieldT (tally p, tally a.val, tally b.val) = tally (a * b).val := by
  rw [mulFieldT_tally, ZMod.val_mul]

/-- The output length is `(a * b).val`, hence `< p`. -/
theorem mulFieldT_tally_val_length_lt (a b : ZMod p) :
    (mulFieldT (tally p, tally a.val, tally b.val)).length = (a * b).val ∧
      (mulFieldT (tally p, tally a.val, tally b.val)).length < p := by
  haveI := prime_neZero (p := p)
  rw [mulFieldT_tally_val, tally_length]
  exact ⟨rfl, ZMod.val_lt _⟩

/-! ## Cast-back readback: output lengths cast to the field operation -/

/-- Casting the `addFieldT` output length back to `ZMod p` gives `a + b`. -/
theorem addFieldT_cast_back (a b : ZMod p) :
    (((addFieldT (tally p, tally a.val, tally b.val)).length : ℕ) : ZMod p) =
      a + b := by
  haveI := prime_neZero (p := p)
  rw [addFieldT_tally_val_length_lt a b |>.1]
  exact ZMod.natCast_zmod_val _

/-- Casting the `negFieldT` output length back to `ZMod p` gives `-a`. -/
theorem negFieldT_cast_back (a : ZMod p) :
    (((negFieldT (tally p, tally a.val)).length : ℕ) : ZMod p) = -a := by
  haveI := prime_neZero (p := p)
  rw [negFieldT_tally_val_length_lt a |>.1]
  exact ZMod.natCast_zmod_val _

/-- Casting the `subFieldT` output length back to `ZMod p` gives `a - b`. -/
theorem subFieldT_cast_back (a b : ZMod p) :
    (((subFieldT (tally p, tally a.val, tally b.val)).length : ℕ) : ZMod p) =
      a - b := by
  haveI := prime_neZero (p := p)
  rw [subFieldT_tally_val_length_lt a b |>.1]
  exact ZMod.natCast_zmod_val _

/-- Casting the `mulFieldT` output length back to `ZMod p` gives `a * b`. -/
theorem mulFieldT_cast_back (a b : ZMod p) :
    (((mulFieldT (tally p, tally a.val, tally b.val)).length : ℕ) : ZMod p) =
      a * b := by
  haveI := prime_neZero (p := p)
  rw [mulFieldT_tally_val_length_lt a b |>.1]
  exact ZMod.natCast_zmod_val _

#print axioms zmod_val_eq_mod_of_cast_eq
#print axioms neg_val_eq_mod
#print axioms sub_val_eq_mod
#print axioms addFieldT_poly
#print axioms negFieldT_poly
#print axioms subFieldT_poly
#print axioms mulFieldT_poly
#print axioms addFieldT_tally_val
#print axioms negFieldT_tally_val
#print axioms subFieldT_tally_val
#print axioms mulFieldT_tally_val
#print axioms addFieldT_cast_back
#print axioms negFieldT_cast_back
#print axioms subFieldT_cast_back
#print axioms mulFieldT_cast_back

end AdaptiveTape.StrokeMinor.FieldWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
