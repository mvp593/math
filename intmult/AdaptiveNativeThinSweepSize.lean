/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeAstraFourierPacked
import AdaptiveNativeThinCap
import AdaptiveNativeThinGate

/-! # Thin-sweep size invariant for `gateStep` (chapters 03–04)

For a batch `B`, `FitsGate a` says every check entry of the sheet `a` has
`size ≤ 40 * (rows B.m + 1)^2`.  Under the physical small-prime hypothesis
`hs : p ≤ B.m + 2` and a `Generated` solver presentation, every
`AstraSolve.route` output — hence every `Wire.Skinny.gateStep` output, by
`gateStep_eq` — satisfies this bound, via `AstraSolve.route_cap` and the
ThinCap arithmetic (`context_head`, `cap_head_le_rows`,
`8 * thin ≤ rows`).  The route bound proved here is in fact the stronger
`11 * (rows B.m + 1)^2`; this strengthening is what makes the five-tuple
input `(b, signs, a i, a (Q i))` of `gate_boundedTask_route` fit in
`40 * (rows B.m + 1)^2`, so the bounded-task invocation is available at
every row of a sheet already satisfying the invariant, with the direction
bool `b`, the permutation `Q`, and the input sheet accepted as data.
-/

namespace AdaptiveTape.NativeFourier.Batch

open NativeGood NativeLiveFrame.Radices AstraSolve
  OAI.Computability.IntegerMultiplication.Code
  OAI.Computability.IntegerMultiplication.Bits
  OAI.Computability.NearSquareRoot.Space

noncomputable section
set_option maxHeartbeats 1000000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- The size invariant on a sheet: every check entry fits in
`40 * (rows B.m + 1)^2`. -/
def FitsGate (a : B.Sheet) : Prop :=
  ∀ r d, size (a r d) ≤ 40 * (rows B.m + 1) ^ 2

/-- Stronger size invariant, sufficient for the five-tuple input of
`gate_boundedTask_route` to fit in the same `40 * (rows B.m + 1)^2`. -/
def FitsGateStrong (a : B.Sheet) : Prop :=
  ∀ r d, size (a r d) ≤ 11 * (rows B.m + 1) ^ 2

theorem FitsGateStrong.fitsGate (a : B.Sheet) (h : B.FitsGateStrong a) :
    B.FitsGate a := by
  intro r d
  refine (h r d).trans ?_
  exact Nat.mul_le_mul_right _ (by norm_num)

private theorem thin_eight_mul : 8 * B.thin ≤ rows B.m := by
  have hm3 : 8 ≤ B.m ^ 3 := by
    have h := Nat.pow_le_pow_left B.arity 3
    norm_num at h ⊢
    exact h
  calc 8 * B.thin ≤ B.m ^ 3 * B.thin := Nat.mul_le_mul_right B.thin hm3
    _ = B.thin * B.m ^ 3 := by ring
    _ ≤ rows B.m := Nat.div_mul_le_self _ _

/-- Generic route arithmetic (ThinCap `route_bound`, sharpened):
`8 * T ≤ R` and `C ≤ 25 * R + 1` give
`2 * (T * C + 1) + 1 ≤ 11 * (R + 1)^2`. -/
private theorem route_bound11 (T C R : ℕ) (hT : 8 * T ≤ R) (hC : C ≤ 25 * R + 1) :
    2 * (T * C + 1) + 1 ≤ 11 * (R + 1) ^ 2 := by
  have h8 : 8 * (T * C) ≤ R * (25 * R + 1) := by
    calc 8 * (T * C) = (8 * T) * C := by ring
      _ ≤ R * C := Nat.mul_le_mul_right C hT
      _ ≤ R * (25 * R + 1) := Nat.mul_le_mul_left R hC
  have hR2 : R * (25 * R + 1) ≤ 32 * (R + 1) ^ 2 := by
    rw [pow_two]
    nlinarith [Nat.zero_le (R * R), Nat.zero_le R]
  have hTC : T * C ≤ 4 * (R + 1) ^ 2 :=
    Nat.le_of_mul_le_mul_left (by omega : 8 * (T * C) ≤ 8 * (4 * (R + 1) ^ 2)) (by norm_num)
  have hZ : 1 ≤ (R + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  omega

include g hp in
/-- Strong route cap for the generated context header, under `hs`. -/
theorem route_size_le11 (hs : p ≤ B.m + 2) (b : Bool) (Q : Fin B.S → Fin B.S)
    (a : Fin B.S → AstraSolve.Checks) (d : Fin B.S) :
    size (AstraSolve.route (AstraSolve.Setup.context p B.m).1.1 B.thin b Q a d)
      ≤ 11 * (rows B.m + 1) ^ 2 := by
  rw [context_head B g hp]
  refine (AstraSolve.route_cap g.P.d B.thin b Q a d).trans ?_
  exact route_bound11 B.thin (cap g.P.d + 1) (rows B.m) (thin_eight_mul B)
    (by have := cap_head_le_rows B g hp hs; omega)

include g hp in
/-- The `40 * (rows B.m + 1)^2` route cap, under `hs`. -/
theorem route_size_le40 (hs : p ≤ B.m + 2) (b : Bool) (Q : Fin B.S → Fin B.S)
    (a : Fin B.S → AstraSolve.Checks) (d : Fin B.S) :
    size (AstraSolve.route (AstraSolve.Setup.context p B.m).1.1 B.thin b Q a d)
      ≤ 40 * (rows B.m + 1) ^ 2 :=
  (route_size_le11 B g hp hs b Q a d).trans
    (Nat.mul_le_mul_right _ (by norm_num))

/-- Five-tuple input bound for `gate_boundedTask_route` from two entries
bounded by `11 * (rows B.m + 1)^2`. -/
private theorem tuple_size_le40 (b₁ b₂ b₃ : Bool) (x y : AstraSolve.Checks)
    (hx : size x ≤ 11 * (rows B.m + 1) ^ 2)
    (hy : size y ≤ 11 * (rows B.m + 1) ^ 2) :
    size (b₁, b₂, b₃, x, y) ≤ 40 * (rows B.m + 1) ^ 2 := by
  have hb : ∀ b : Bool, size b = 1 := fun b => by cases b <;> rfl
  have hZ : 1 ≤ (rows B.m + 1) ^ 2 := Nat.one_le_pow 2 _ (by omega)
  simp only [size_prod, hb] at hx hy ⊢
  omega

/-- Bounded-task invocation for one route row, accepting the direction
bool, the permutation, and the input row-function as data, from the
strong per-entry bound on the input rows. -/
theorem gate_boundedTask_route_of_strong (b : Bool) (Q : Fin B.S → Fin B.S)
    (a : Fin B.S → AstraSolve.Checks)
    (ha : ∀ i, size (a i) ≤ 11 * (rows B.m + 1) ^ 2) (d : Fin B.S) :
    ∃ C e : ℕ,
      let cost (_ : Unit) := C * (rows B.m + 1) ^ e
      BoundedTask cost cost
        (fun _ => send (tally B.m, tally p, tally B.thin, b,
          decide (d < Q d), decide (Q d < d), a d, a (Q d)))
        (fun _ => send (AstraSolve.route
          (AstraSolve.Setup.context p B.m).1.1 B.thin b Q a d)) :=
  B.gate_boundedTask_route (p := p) b Q a d
    (tuple_size_le40 B b _ _ (a d) (a (Q d)) (ha d) (ha (Q d)))

/-- Bounded-task invocation at every row of a sheet satisfying the strong
invariant, with signs and the swapped input row as data. -/
theorem gate_boundedTask_route_all_of_strong (a : B.Sheet)
    (ha : B.FitsGateStrong a) (b : Bool) (Q : Fin B.S → Fin B.S)
    (r : Fin B.span) (d : Fin B.S) :
    ∃ C e : ℕ,
      let cost (_ : Unit) := C * (rows B.m + 1) ^ e
      BoundedTask cost cost
        (fun _ => send (tally B.m, tally p, tally B.thin, b,
          decide (d < Q d), decide (Q d < d), a r d, a r (Q d)))
        (fun _ => send (AstraSolve.route
          (AstraSolve.Setup.context p B.m).1.1 B.thin b Q (a r) d)) :=
  B.gate_boundedTask_route_of_strong (p := p) b Q (a r) (ha r) d

section Physical

open AdaptiveTape.NativeFourier.Wire
  AdaptiveTape.NativeAstraChart.Layout AdaptiveTape.NativeLarge

variable {cutoff parameter : ℕ}
  (j : AdaptiveTape.NativeStrideGather.StrideStage cutoff parameter)
  (hm : 2 ≤ AdaptiveTape.NativeAstraChart.Layout.m j)
  (hJ : AdaptiveTape.NativeAstraChart.Layout.J j =
    rows (AdaptiveTape.NativeAstraChart.Layout.m j) *
      AdaptiveTape.NativeLarge.capacity (AdaptiveTape.NativeAstraChart.Layout.m j))
  (gj : Generated p (AdaptiveTape.NativeAstraChart.Layout.m j)) (hpj : 2 < p)

include gj hpj in
/-- Strong size invariant for any physical `gateStep` output, under the
physical small-prime hypothesis `hs : p ≤ m j + 2`.  The output size is
independent of the input sheet size by `route_cap`; `gateStep_eq` reduces
the physical step to a single `route`. -/
theorem gateStep_fitsGateStrong
    (hs : p ≤ AdaptiveTape.NativeAstraChart.Layout.m j + 2)
    (k : Fin (AdaptiveTape.NativeAstraChart.Layout.m j))
    (a : (Wire.batch j hm).Sheet) (ha : (Wire.batch j hm).Rectangular a)
    (b : Bool) :
    (Wire.batch j hm).FitsGateStrong
      (Wire.Skinny.gateStep j hm hJ k a p b) := by
  intro r d
  have heq := Wire.Skinny.gateStep_eq j hm hJ k a ha r p b
  have hd : Wire.Skinny.gateStep j hm hJ k a p b r d =
      AstraSolve.route (AstraSolve.Setup.context p (Wire.batch j hm).m).1.1
        (Wire.batch j hm).thin b ((Wire.batch j hm).swaps.Q k) (a r) d :=
    congrFun heq d
  rw [hd]
  exact route_size_le11 (Wire.batch j hm) gj hpj hs b _ (a r) d

include gj hpj in
/-- `FitsGate` (the `40 * (rows B.m + 1)^2` invariant) for any physical
`gateStep` output. -/
theorem gateStep_fitsGate
    (hs : p ≤ AdaptiveTape.NativeAstraChart.Layout.m j + 2)
    (k : Fin (AdaptiveTape.NativeAstraChart.Layout.m j))
    (a : (Wire.batch j hm).Sheet) (ha : (Wire.batch j hm).Rectangular a)
    (b : Bool) :
    (Wire.batch j hm).FitsGate
      (Wire.Skinny.gateStep j hm hJ k a p b) :=
  (gateStep_fitsGateStrong j hm hJ gj hpj hs k a ha b).fitsGate

include gj hpj in
/-- Bounded-task invocation for the next route step on a `gateStep` output
sheet, at every `(r, d)`, with the direction bool and the physical
permutation `Q k` as data. -/
theorem gateStep_gate_boundedTask_route
    (hs : p ≤ AdaptiveTape.NativeAstraChart.Layout.m j + 2)
    (k : Fin (AdaptiveTape.NativeAstraChart.Layout.m j))
    (a : (Wire.batch j hm).Sheet) (ha : (Wire.batch j hm).Rectangular a)
    (b : Bool) (r : Fin (Wire.batch j hm).span) (d : Fin (Wire.batch j hm).S) :
    ∃ C e : ℕ,
      let cost (_ : Unit) := C * (rows (Wire.batch j hm).m + 1) ^ e
      BoundedTask cost cost
        (fun _ => send (tally (Wire.batch j hm).m, tally p, tally (Wire.batch j hm).thin,
          b, decide (d < (Wire.batch j hm).swaps.Q k d),
          decide ((Wire.batch j hm).swaps.Q k d < d),
          Wire.Skinny.gateStep j hm hJ k a p b r d,
          Wire.Skinny.gateStep j hm hJ k a p b r ((Wire.batch j hm).swaps.Q k d)))
        (fun _ => send (AstraSolve.route
          (AstraSolve.Setup.context p (Wire.batch j hm).m).1.1 (Wire.batch j hm).thin b
          ((Wire.batch j hm).swaps.Q k)
          (Wire.Skinny.gateStep j hm hJ k a p b r) d)) :=
  gate_boundedTask_route_all_of_strong (Wire.batch j hm)
    (Wire.Skinny.gateStep j hm hJ k a p b)
    (gateStep_fitsGateStrong j hm hJ gj hpj hs k a ha b)
    b ((Wire.batch j hm).swaps.Q k) r d

end Physical

#print axioms FitsGateStrong.fitsGate
#print axioms route_size_le11
#print axioms route_size_le40
#print axioms gate_boundedTask_route_of_strong
#print axioms gate_boundedTask_route_all_of_strong
#print axioms gateStep_fitsGateStrong
#print axioms gateStep_fitsGate
#print axioms gateStep_gate_boundedTask_route

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
