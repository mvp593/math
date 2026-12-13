/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFanWire
import AdaptiveNativeAstraMintSpeed
import AdaptiveNativePolyMul
import AdaptiveNativePolyAt
import AdaptiveNativePolySub

/-!
# Any `Code.Poly` gate-control wire is priced: `Fast R N x (g ∘ x)`

Per chapters 03–04 of `intmult-handoff/completion-proof` (priced gate
control expansion; actual callback charge): a `Code.Poly` wire `g`
(realised by the tally primitives of `AdaptiveNativePolyMul` /
`AdaptiveNativePolyAt` / `AdaptiveNativePolySub` / `NativePrice`, e.g.
`polyTally`, `atT`, `zipStep`, and by `StrokeFanWireSlim40.fanWire`
with the `StrokeFanWireSlim40.gateCode` opcode convention) is priced
at the `AstraMint.Fast R N` rate, provided the input family fits

`size (x i) ≤ C * (R i + 1)^a * (b i + 1)^a`,   `1 ≤ b i`,   `(b i)^d ≤ N i`

for a `d` chosen **before** the families `x R N b` (it may depend on
`g`, `C` and `a`, through the global `Poly` degree `e` of `g`:
`d = (e + 1) * a`).  No `Dom R b` is assumed: `b = 2^f` is allowed,
the factor `(b+1)^(a·e)` being absorbed by the single bill factor
`N+1` via `(b+1)^(a·e) ≤ 2^(a·e) · b^(a·e) ≤ 2^(a·e) · b^d ≤ 2^(a·e) · N`.

Proof: `Poly.on` at the identity fixes one global budget `t` for `g`
with `t ≤ K·(size+1)^e`, uniformly over all inputs.  On the family,
`size(x)+1 ≤ (C+1)·(R+1)^a·(b+1)^a`, so `t ∘ x` and `size ∘ x` are
both `AstraMint.Cost R N` (bill exponent `d`), and `Fast.task` prices
`g ∘ x`.  All parameters `C a e d I X Y x R N b p k n m` vary; nothing
is hardcoded.  No downstream / WalshVisit imports.
Namespace `AdaptiveTape.StrokeMinor.StrokePolyFee44`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokePolyFee44

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.StrokeFanWireSlim40
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint.StrokeFan

noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

/-! ## Main theorem: any `Poly` wire priced under the size bound -/

/-- **Any `Code.Poly` wire is `Fast`-priced under the size bound.**
For every `g` with `Poly g` and every `C a`, there is a `d`
(depending only on `g, C, a` — chosen before `x R N b`) such that for
all families with `1 ≤ b i`, `(b i)^d ≤ N i` and
`size (x i) ≤ C * (R i + 1)^a * (b i + 1)^a`,
`Fast R N x (g ∘ x)` (chapter 04 actual callback charge). -/
theorem poly_fast_of_size_le {X Y : Type} [Codec X] [Codec Y] {g : X → Y}
    (hg : Poly g) (C a : ℕ) :
    ∃ d : ℕ, ∀ {I : Type} {x : I → X} {R N b : I → ℕ},
      (∀ i, 1 ≤ b i) → (∀ i, (b i) ^ d ≤ N i) →
      (∀ i, size (x i) ≤ C * (R i + 1) ^ a * (b i + 1) ^ a) →
      Fast R N x (g ∘ x) := by
  -- Global budget for `g` via `Poly.on` at the identity: one `e, K`
  -- fixed before any index family is chosen.
  obtain ⟨t, htDom, htask⟩ := hg.on (q := (id : X → X)) (p := size)
    (show Dom size (fun i => size (id i)) from Dom.base _)
  obtain ⟨e, K, ht⟩ := htDom
  refine ⟨(e + 1) * a, fun {I x R N b} hb1 hbd hsize => ?_⟩
  -- Exponent comparisons: `a ≤ d` and `a * e ≤ d` for `d = (e+1) * a`.
  have had : a ≤ (e + 1) * a := Nat.le_mul_of_pos_left a (Nat.succ_pos e)
  have haed : a * e ≤ (e + 1) * a := by
    calc a * e ≤ a * (e + 1) := Nat.mul_le_mul_left a (Nat.le_succ e)
      _ = (e + 1) * a := Nat.mul_comm _ _
  have h2d : ∀ i, (b i + 1) ^ (a * e) ≤ 2 ^ ((e + 1) * a) * (N i + 1) := by
    intro i
    calc (b i + 1) ^ (a * e) ≤ (2 * b i) ^ (a * e) :=
          Nat.pow_le_pow_left (by have := hb1 i; omega) _
      _ = 2 ^ (a * e) * (b i) ^ (a * e) := mul_pow _ _ _
      _ ≤ 2 ^ (a * e) * (b i) ^ ((e + 1) * a) :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by have := hb1 i; omega) haed)
      _ ≤ 2 ^ ((e + 1) * a) * (N i + 1) :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) haed)
            ((hbd i).trans (Nat.le_succ _))
  have h2a : ∀ i, (b i + 1) ^ a ≤ 2 ^ ((e + 1) * a) * (N i + 1) := by
    intro i
    calc (b i + 1) ^ a ≤ (2 * b i) ^ a :=
          Nat.pow_le_pow_left (by have := hb1 i; omega) _
      _ = 2 ^ a * (b i) ^ a := mul_pow _ _ _
      _ ≤ 2 ^ ((e + 1) * a) * (N i + 1) :=
          Nat.mul_le_mul
            (Nat.pow_le_pow_right (by norm_num) had)
            ((Nat.pow_le_pow_right (by have := hb1 i; omega) had).trans
              ((hbd i).trans (Nat.le_succ _)))
  -- `size (x i) + 1 ≤ (C+1) * (R i + 1)^a * (b i + 1)^a`.
  have hS1 : ∀ i, size (x i) + 1 ≤ (C + 1) * (R i + 1) ^ a * (b i + 1) ^ a := by
    intro i
    have hpos : 0 < (R i + 1) ^ a * (b i + 1) ^ a := by positivity
    calc size (x i) + 1
        ≤ C * (R i + 1) ^ a * (b i + 1) ^ a + (R i + 1) ^ a * (b i + 1) ^ a := by
          have h1 : 1 ≤ (R i + 1) ^ a * (b i + 1) ^ a := hpos
          have := hsize i
          omega
      _ = (C + 1) * (R i + 1) ^ a * (b i + 1) ^ a := by ring
  -- The input family fits: `Cost R N (size ∘ x)`, i.e. `Fits R N x`.
  have hfits : Fits R N x := by
    refine ⟨C * 2 ^ ((e + 1) * a), (e + 1) * a, fun i => ?_⟩
    calc size (x i) ≤ C * (R i + 1) ^ a * (b i + 1) ^ a := hsize i
      _ ≤ C * (R i + 1) ^ ((e + 1) * a) * (2 ^ ((e + 1) * a) * (N i + 1)) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_left C (Nat.pow_le_pow_right (Nat.succ_pos _) had))
            (h2a i)
      _ = (C * 2 ^ ((e + 1) * a)) * bill R N ((e + 1) * a) i := by
          unfold bill; ring
  -- The global budget on the family is a `Cost R N`.
  have hcost : Cost R N (fun i => t (x i)) := by
    refine ⟨K * (C + 1) ^ e * 2 ^ ((e + 1) * a), (e + 1) * a, fun i => ?_⟩
    calc t (x i) ≤ K * (size (x i) + 1) ^ e := ht _
      _ ≤ K * ((C + 1) * (R i + 1) ^ a * (b i + 1) ^ a) ^ e :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hS1 i) e)
      _ = K * (C + 1) ^ e * (R i + 1) ^ (a * e) * (b i + 1) ^ (a * e) := by
          rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul]; ring
      _ ≤ K * (C + 1) ^ e * (R i + 1) ^ ((e + 1) * a) *
            (2 ^ ((e + 1) * a) * (N i + 1)) :=
          Nat.mul_le_mul
            (Nat.mul_le_mul_left _
                (Nat.pow_le_pow_right (Nat.succ_pos _) haed))
            (h2d i)
      _ = (K * (C + 1) ^ e * 2 ^ ((e + 1) * a)) * bill R N ((e + 1) * a) i := by
          unfold bill; ring
  -- `Poly.on`-packaged budget, reindexed onto the family, is the task.
  exact Fast.task hfits hcost (htask.on x)

/-! ## Instances on the actual tally / fan wires -/

/-- The dot-product tally wire `NativePoly.polyTally`
(`AdaptiveNativePolyMul`) is priced under the size bound. -/
theorem polyTally_fast (C a : ℕ) :
    ∃ d : ℕ, ∀ {I : Type} {x : I → Tally × List Tally × List Tally}
        {R N b : I → ℕ},
      (∀ i, 1 ≤ b i) → (∀ i, (b i) ^ d ≤ N i) →
      (∀ i, size (x i) ≤ C * (R i + 1) ^ a * (b i + 1) ^ a) →
      Fast R N x (AdaptiveTape.NativePoly.polyTally ∘ x) :=
  poly_fast_of_size_le AdaptiveTape.NativePoly.polyTally_poly C a

/-- The lookup wire `NativePoly.atT` (`AdaptiveNativePolyAt`) is priced
under the size bound. -/
theorem atT_fast (C a : ℕ) :
    ∃ d : ℕ, ∀ {I : Type} {x : I → List Tally × Tally} {R N b : I → ℕ},
      (∀ i, 1 ≤ b i) → (∀ i, (b i) ^ d ≤ N i) →
      (∀ i, size (x i) ≤ C * (R i + 1) ^ a * (b i + 1) ^ a) →
      Fast R N x (AdaptiveTape.NativePoly.atT ∘ x) :=
  poly_fast_of_size_le AdaptiveTape.NativePoly.atT_poly C a

/-- The listwise step wire `NativePoly.zipStep`
(`AdaptiveNativePolySub`) is priced under the size bound. -/
theorem zipStep_fast (C a : ℕ) :
    ∃ d : ℕ, ∀ {I : Type}
        {x : I → (Tally × Tally) × List Tally × List Tally} {R N b : I → ℕ},
      (∀ i, 1 ≤ b i) → (∀ i, (b i) ^ d ≤ N i) →
      (∀ i, size (x i) ≤ C * (R i + 1) ^ a * (b i + 1) ^ a) →
      Fast R N x (AdaptiveTape.NativePoly.zipStep ∘ x) :=
  poly_fast_of_size_le AdaptiveTape.NativePoly.zipStep_poly C a

/-! ## The priced gate-control expansion: the coded fan -/

variable {p k n m : ℕ}

/-- **Priced gate control expansion for the coded fan.**  Under the
same size/`b^d ≤ N` hypotheses, the `Poly` fan wire `fanWire`
(opcode convention `StrokeFanWireSlim40.gateCode`) is priced:
`Fast R N x (fanWire ∘ x)`. -/
theorem fanWire_fast (C a : ℕ) :
    ∃ d : ℕ, ∀ {I : Type} {x : I → FanInput} {R N b : I → ℕ},
      (∀ i, 1 ≤ b i) → (∀ i, (b i) ^ d ≤ N i) →
      (∀ i, size (x i) ≤ C * (R i + 1) ^ a * (b i + 1) ^ a) →
      Fast R N x (fanWire ∘ x) :=
  poly_fast_of_size_le fanWire_poly C a

/-- Exact priced expansion: on the actual pivot/entry tallies of a
family of axes `L i`, pivots `b i` and reserves `u i`, the priced
output is exactly `(fan (L i) (b i) (u i)).map gateCode` — the actual
gate list in `StrokeFanWireSlim40.gateCode` form, in fan order. -/
theorem fanWire_fast_eq_map (C a : ℕ) :
    ∃ d : ℕ, ∀ {I : Type} {L : I → List (Axis p k)} {b : I → Axis p k}
        {u : I → Reserve p k n} {R N bnd : I → ℕ},
      (∀ i, 1 ≤ bnd i) → (∀ i, (bnd i) ^ d ≤ N i) →
      (∀ i, size (tally (axisIndex p k (b i)).val,
          (L i).map (fun a => (tally (axisIndex p k a).val,
            tally ((u i) a).val)))
        ≤ C * (R i + 1) ^ a * (bnd i + 1) ^ a) →
      Fast R N
        (fun i => ((tally (axisIndex p k (b i)).val,
          (L i).map (fun a => (tally (axisIndex p k a).val,
            tally ((u i) a).val))) : FanInput))
        (fun i => ((fan (m := m) (L i) (b i) (u i)).map (gateCode (p := p) (k := k) (n := n) (m := m)))) := by
  obtain ⟨d, hd⟩ := fanWire_fast C a
  refine ⟨d, fun {I L b u R N bnd} hb1 hbd hsize => ?_⟩
  exact (hd hb1 hbd hsize).eq (fun i => fanWire_eq_map (m := m) (L i) (b i) (u i))

#print axioms poly_fast_of_size_le
#print axioms polyTally_fast
#print axioms atT_fast
#print axioms zipStep_fast
#print axioms fanWire_fast
#print axioms fanWire_fast_eq_map

end
end AdaptiveTape.StrokeMinor.StrokePolyFee44
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
