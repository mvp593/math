/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFindWire
import AdaptiveNativeStrokeMinor
import OAI.Computability.IntegerMultiplication.Code.Iter

/-!
# Locate wire for `AdaptiveNativeStrokeMinor.grow` (slim30)

Per chapters 03/04 of `intmult-handoff/completion-proof`, the pivot
search `locate` (`AdaptiveNativeStrokeMinor.locate`, feeding `grow`)
picks the first ordered pair whose residual coefficient is nonzero.
This file is the tape-level `Poly` version: for an arbitrary residual
evaluator `f : C × Tally × Tally → Tally` (with `C` any `Codec` type),
the find on the candidate list

  `(lineup N ×ˢ lineup N).map (fun q => (q, f (z, q.1, q.2)))`

equals `(locate A c (List.finRange N)).toList.map
(fun xy => (tally xy.1.val, tally xy.2.val))`
whenever `f (z, tally i.val, tally j.val) = tally (residual A c i j).val`
for all `i j : Fin N`.

Deliverables (namespace `AdaptiveTape.StrokeMinor.LocateWireSlim30`;
all parameters `C`, `f`, `N`, `p`, `n`, `A`, `c`, `z` vary; no hardcoded
`m`/`p`/`N`):

* `candidates_poly`: `Poly` of the candidate construction, given `Poly f`.
* `locateTally_poly`: `Poly` of the whole locate map
  `(z, tally N) ↦ firstNonzeroPair (candidates …)`, given `Poly f`.
* `locateTally_eq`: correctness — `locateTally f (z, tally N)` equals
  the tally-mapped `locate` result whenever `f` agrees with the residual
  (as a `ZMod p` value, `p` prime, arbitrary) on `Fin N` indices.

The candidate list is built as `polyPush` over the ordered pairs
`(lineup N ×ˢ lineup N)`: the pairs are the outer product obtained by
replicating the inner lineup (via `Packed.chamber`) and flattening, and
each outer element is mapped by the evaluator through `Poly.push`.
Its order is exactly `List.product` order (first coordinate outer).
No downstream imports. Axiom prints at the end.
-/

namespace AdaptiveTape.StrokeMinor.LocateWireSlim30

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot.Interchange

/-- Ordered pairs `(x, y)` with `x` outer, exactly `List.product`:
`xs.flatMap (fun x => ys.map (Prod.mk x))`.  Built by flattening the
chamber-replicated rows: `(xs.map (fun x => ys.map (Prod.mk x))).flatten`
is `xs.flatMap …`. -/
def pairProd (q : List Tally × List Tally) : List (Tally × Tally) :=
  (q.1.map (fun x => q.2.map (Prod.mk x))).flatten

theorem pairProd_eq_product (xs ys : List Tally) :
    pairProd (xs, ys) = xs ×ˢ ys := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [pairProd, List.map_cons, List.flatten_cons, ih, List.product_cons]
    rfl

/-- One candidate entry: `(z, ((x, y))) ↦ ((x, y), f (z, x, y))`. -/
def candEntry {C : Type} [Codec C] (f : C × Tally × Tally → Tally) :
    (C × Tally × Tally) × (Tally × Tally) → Cand :=
  fun w => (w.2, f (w.1.1, w.2.1, w.2.2))

theorem candEntry_poly {C : Type} [Codec C] (f : C × Tally × Tally → Tally)
    (hf : Poly f) : Poly (candEntry f) := by
  -- ((x,y), f (...)) = pair the given pair with `f` applied to the
  -- reassembled triple; the reassembly is `Easy`, the pairing is `Poly`.
  have hmain : Poly (fun w : (C × Tally × Tally) × (Tally × Tally) =>
      (w.2, f (w.1.1, w.2.1, w.2.2))) := by
    have h2 : Poly (fun w : (C × Tally × Tally) × (Tally × Tally) =>
        (w.2 : Tally × Tally)) := by fun_prop
    have h3 : Poly (fun w : (C × Tally × Tally) × (Tally × Tally) =>
        f (w.1.1, w.2.1, w.2.2)) := by
      have htriple : Poly (fun w : (C × Tally × Tally) × (Tally × Tally) =>
          ((w.1.1, w.2.1, w.2.2) : C × Tally × Tally)) := by
        have he : Easy (fun w : (C × Tally × Tally) × (Tally × Tally) =>
            ((w.1.1, w.2.1, w.2.2) : C × Tally × Tally)) := by fun_prop
        exact he.poly
      exact htriple.compose hf
    exact h2.pair h3
  unfold candEntry
  exact hmain

/-- The candidate list for evaluator `f` at context `z` and tally `N`. -/
def candidates {C : Type} [Codec C] (f : C × Tally × Tally → Tally)
    (q : C × Tally) : List Cand :=
  ((Iter.lineup q.2 ×ˢ Iter.lineup q.2).map
    (fun r => (r, f (q.1, r.1, r.2))))

/-- The whole locate map: first nonzero pair among the candidates. -/
def locateTally {C : Type} [Codec C] (f : C × Tally × Tally → Tally)
    (q : C × Tally) : List (Tally × Tally) :=
  firstNonzeroPair (candidates f q)

theorem candidates_eq_push {C : Type} [Codec C]
    (f : C × Tally × Tally → Tally) (q : C × Tally) :
    candidates f q =
      polyPush (candEntry f)
        ((q.1, q.2, q.2), pairProd (Iter.lineup q.2, Iter.lineup q.2)) := by
  simp [candidates, polyPush, candEntry, pairProd_eq_product]

/-- **`candidates_poly`**: the candidate construction is `Poly` whenever
the evaluator `f` is, uniformly in `z` and `N`. -/
theorem candidates_poly {C : Type} [Codec C] (f : C × Tally × Tally → Tally)
    (hf : Poly f) (z0 : C) : Poly (candidates f) := by
  have hpush : Poly (polyPush (candEntry f)) :=
    Poly.push ((z0, ([] : Tally), ([] : Tally))) (([] : Tally), ([] : Tally)) (candEntry_poly f hf)
  have hprep : Poly (fun q : C × Tally =>
      (((q.1, q.2, q.2), pairProd (Iter.lineup q.2, Iter.lineup q.2)) :
        (C × Tally × Tally) × List (Tally × Tally))) := by
    have hline : Poly (fun q : C × Tally => Iter.lineup q.2) := by fun_prop
    have hpair : Poly (fun q : C × Tally =>
        ((Iter.lineup q.2, Iter.lineup q.2) : List Tally × List Tally)) :=
      hline.pair hline
    have hprod : Poly (pairProd) := by
      show Poly (fun q : List Tally × List Tally => pairProd q)
      have hchamber : Poly (fun q : List Tally × List Tally =>
          (q.1.map (fun x => q.2.map (fun y => (x, y))))) := by
        -- `polyPush` with context `ys = q.2`: element map `(ys, x) ↦ ys.map (fun y => (x, y))`
        have hrow : Poly (fun p : List Tally × Tally => p.1.map (fun y => (p.2, y))) := by
          have hpush2 : Poly (polyPush (fun p : Tally × Tally => (p.1, p.2) : Tally × Tally → Tally × Tally)) :=
            Poly.push (([] : Tally)) ([] : Tally) (by fun_prop)
          have heq2 : (fun p : List Tally × Tally => p.1.map (fun y => (p.2, y))) =
              fun p : List Tally × Tally => polyPush (fun r : Tally × Tally => (r.1, r.2)) (p.2, p.1) := by
            funext p
            simp [polyPush]
          rw [heq2]
          have hswap : Poly ((fun p : List Tally × Tally => (p.2, p.1)) : List Tally × Tally → Tally × List Tally) := by fun_prop
          exact hswap.compose hpush2
        have hpushrow : Poly (polyPush (fun p : List Tally × Tally => p.1.map (fun y => (p.2, y)))) :=
          Poly.push (([] : List Tally)) ([] : Tally) hrow
        have heq3 : (fun q : List Tally × List Tally =>
            q.1.map (fun x => q.2.map (fun y => (x, y)))) =
            (fun q : List Tally × List Tally =>
              polyPush (fun p : List Tally × Tally => p.1.map (fun y => (p.2, y))) (q.2, q.1)) := by
          funext q
          simp [polyPush]
        rw [heq3]
        have hprep3 : Poly (fun q : List Tally × List Tally =>
            ((q.2, q.1) : List Tally × List Tally)) := by fun_prop
        exact hprep3.compose hpushrow
      unfold pairProd
      exact hchamber.compose Easy.flatten.poly
    have hctx : Poly (fun q : C × Tally => ((q.1, q.2, q.2) : C × Tally × Tally)) := by
      have he : Easy (fun q : C × Tally => ((q.1, q.2, q.2) : C × Tally × Tally)) := by fun_prop
      exact he.poly
    exact hctx.pair (hpair.compose hprod)
  have heq : candidates f =
      fun q : C × Tally => polyPush (candEntry f)
        ((q.1, q.2, q.2), pairProd (Iter.lineup q.2, Iter.lineup q.2)) := by
    funext q
    exact candidates_eq_push f q
  rw [heq]
  exact hprep.compose hpush

/-- **`locateTally_poly`**: the whole locate map is `Poly` whenever the
evaluator `f` is. -/
theorem locateTally_poly {C : Type} [Codec C] (f : C × Tally × Tally → Tally)
    (hf : Poly f) (z0 : C) : Poly (locateTally f) := by
  unfold locateTally
  exact (candidates_poly f hf z0).compose firstNonzeroPair_poly

/-- `lineup (tally N)` is `tally` mapped over `List.finRange N`
(`Iter.lined` plus `List.ofFn_eq_map`). -/
theorem lineup_tally_eq_finRange_map (N : ℕ) :
    Iter.lineup (tally N) = (List.finRange N).map (fun i => tally i.val) := by
  simp [List.ofFn_eq_map]

/-- The product of the finRange maps, as a mapped product. -/
theorem product_map_tally (N : ℕ) :
    (Iter.lineup (tally N) ×ˢ Iter.lineup (tally N)) =
      ((List.finRange N ×ˢ List.finRange N).map
        (fun xy => (tally xy.1.val, tally xy.2.val))) := by
  rw [lineup_tally_eq_finRange_map]
  suffices h : ∀ (xs ys : List (Fin N)),
      (xs.map (fun i => tally i.val) ×ˢ ys.map (fun j => tally j.val)) =
        ((xs ×ˢ ys).map (fun xy => (tally xy.1.val, tally xy.2.val))) by
    exact h _ _
  intro xs ys
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    show ((a :: xs).map (fun i => tally i.val) ×ˢ ys.map (fun j => tally j.val)) = _
    simp only [List.map_cons, List.product_cons, ih, List.map_append, List.map_map]
    rfl

/-- A tally is `[]` iff its length (the encoded value) is `0`;
with `tally_eq_nil_iff` from the find wire for the `ZMod p` form. -/
theorem tally_val_eq_nil_iff {p : ℕ} [Fact p.Prime] (a : ZMod p) :
    tally a.val = [] ↔ a = 0 := by
  rw [tally_eq_nil_iff, ZMod.val_eq_zero]

/-- **Main correctness**: under agreement of `f` with the residual
(`ZMod p` values, `p` prime and arbitrary) on `Fin N` indices, the
tally locate equals the tally-mapped `locate` result. -/
theorem locateTally_eq {C : Type} [Codec C] {N p n : ℕ} [Fact p.Prime]
    (A : Matrix (Fin N) (Fin N) (ZMod p))
    (code : MinorROM.Code (Fin N) (ZMod p) n)
    (f : C × Tally × Tally → Tally) (z : C)
    (hf : ∀ i j : Fin N,
      f (z, tally i.val, tally j.val) = tally (residual A code i j).val) :
    locateTally f (z, tally N) =
      (locate A code (List.finRange N)).toList.map
        (fun xy => (tally xy.1.val, tally xy.2.val)) := by
  classical
  -- The candidate list, transported to finRange-product order.
  have hcand : candidates f (z, tally N) =
      ((List.finRange N ×ˢ List.finRange N).map
        (fun xy => ((tally xy.1.val, tally xy.2.val),
          f (z, tally xy.1.val, tally xy.2.val)))) := by
    rw [candidates, product_map_tally, List.map_map]
    rfl
  -- Predicate transport: on finRange pairs, `f ≠ [] ↔ residual ≠ 0`.
  have hpred : ∀ xy : Fin N × Fin N,
      f (z, tally xy.1.val, tally xy.2.val) ≠ [] ↔ residual A code xy.1 xy.2 ≠ 0 := by
    intro xy
    rw [hf xy.1 xy.2]
    constructor
    · intro h h0
      exact h (by rw [h0]; simp [tally])
    · intro h h0
      have hval : (residual A code xy.1 xy.2).val = 0 := by
        have hlen := congrArg List.length h0
        simpa using hlen
      have hz : residual A code xy.1 xy.2 = 0 := (ZMod.val_eq_zero _).mp hval
      exact h hz
  -- Transport the mapped find? to the locate find?.
  have hfind : ∀ (g : Fin N × Fin N → Tally),
      (((List.finRange N ×ˢ List.finRange N).map
          (fun xy => ((tally xy.1.val, tally xy.2.val), g xy))).find?
        (fun e => decide (e.2 ≠ []))).map Prod.fst =
      (((List.finRange N ×ˢ List.finRange N).find?
          (fun xy => decide (g xy ≠ []))).map
        (fun xy => (tally xy.1.val, tally xy.2.val))) := by
    intro g
    induction (List.finRange N ×ˢ List.finRange N) with
    | nil => rfl
    | cons a as ih =>
      by_cases ha : g a = []
      · have h1 : ((a :: as).map (fun xy => ((tally xy.1.val, tally xy.2.val), g xy))).find?
            (fun e => decide (e.2 ≠ [])) =
          (as.map (fun xy => ((tally xy.1.val, tally xy.2.val), g xy))).find?
            (fun e => decide (e.2 ≠ [])) := by simp [ha]
        have h2 : (a :: as).find? (fun xy => decide (g xy ≠ [])) =
            as.find? (fun xy => decide (g xy ≠ [])) := by simp [ha]
        rw [h1, h2]
        exact ih
      · have h1 : ((a :: as).map (fun xy => ((tally xy.1.val, tally xy.2.val), g xy))).find?
            (fun e => decide (e.2 ≠ [])) =
          some ((tally a.1.val, tally a.2.val), g a) := by simp [ha]
        have h2 : (a :: as).find? (fun xy => decide (g xy ≠ [])) = some a := by simp [ha]
        rw [h1, h2]
        rfl
  -- The generic mapped form, with `g xy = f (z, tally ↑xy.1, tally ↑xy.2)`.
  have hg : ∀ xy : Fin N × Fin N,
      f (z, tally xy.1.val, tally xy.2.val) =
        (fun w => f (z, tally w.1.val, tally w.2.val)) xy := fun _ => rfl
  unfold locateTally
  rw [hcand, firstNonzeroPair_eq, hfind]
  -- Now both sides are `Option.toList` of mapped finds; show the finds agree.
  have hdec : ∀ xy : Fin N × Fin N,
      decide (f (z, tally xy.1.val, tally xy.2.val) ≠ []) =
        decide (residual A code xy.1 xy.2 ≠ 0) := by
    intro xy
    rw [decide_eq_decide]
    exact hpred xy
  unfold locate
  have hfindEq : ((List.finRange N ×ˢ List.finRange N).find?
        (fun xy => decide (f (z, tally xy.1.val, tally xy.2.val) ≠ []))) =
      ((List.finRange N ×ˢ List.finRange N).find?
        (fun xy => decide (residual A code xy.1 xy.2 ≠ 0))) := by
    congr 1
    funext xy
    exact hdec xy
  rw [hfindEq]
  cases hf2 : ((List.finRange N ×ˢ List.finRange N).find?
      (fun xy => decide (residual A code xy.1 xy.2 ≠ 0))) with
  | none => rfl
  | some xy => rfl

#print axioms pairProd_eq_product
#print axioms candEntry_poly
#print axioms candidates_poly
#print axioms locateTally_poly
#print axioms product_map_tally
#print axioms locateTally_eq

end AdaptiveTape.StrokeMinor.LocateWireSlim30
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
