/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI
import AdaptiveNativeAstraFourierPacked
import AdaptiveNativeThinCap
import AdaptiveNativeThinFormCap

/-! # Pointwise thin-entry bounds for packed skinny sheets (chapters 03–04)

`B.Tiny a` says a sheet `a` is rectangular (both banks have length
`B.thin` at every `(r, d)`) and every `E` entry of both banks has
`size ≤ 25 * (Nat.clog 2 B.m + 2)^3`.  The constant is the explicit
`cap_head_le_clog` constant of `AdaptiveNativeThinFormCap`:
`cap g.P.d ≤ 25 * (clog 2 m + 2)^3`, conditional on `hs : p ≤ B.m + 2`
(without `hs` the generated header cap is not bounded by `clog m`).

- `form_tiny` / `decode_tiny`: the spatial form and the decode of any
  sheet are `Tiny`.
- `pack_tiny_entries`: every pair datum of `Wire.Skinny.pack` of a
  `Tiny` sheet, at a `loc` position, via `Wire.Skinny.pack_at`, has
  both entries `≤ 25 * (clog 2 m + 2)^3` (hence pair size
  `≤ 52 * (clog 2 m + 2)^3`).
- `tiny_gateStep`: `Tiny` is invariant under `Wire.Skinny.gateStep`
  (its output is a `route`, whose entries are gate cells capped by
  `cap g.P.d`), and under iteration and packing after a step.

No downstream or `WalshVisit` imports.
-/

namespace AdaptiveTape.NativeFourier.Batch
open NativeGood NativeLiveFrame.Radices AstraSolve OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Bits
open NativeAstraChart NativeAstraChart.Layout NativeStrideGather NativeGood NativeLarge

noncomputable section
set_option maxHeartbeats 1000000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- A sheet is `Tiny` when it is rectangular and every entry of both
check banks is at most the concrete polylogarithmic bound
`25 * (Nat.clog 2 B.m + 2)^3`. -/
def Tiny (a : B.Sheet) : Prop :=
  B.Rectangular a ∧
    ∀ r d,
      (∀ e ∈ (a r d).1, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3) ∧
      (∀ e ∈ (a r d).2, size e ≤ 25 * (Nat.clog 2 B.m + 2) ^ 3)

include g hn hp in
/-- The spatial form is `Tiny` (lengths from `form_length`, entry cap
from `form_entry_size_le_clog`). -/
theorem form_tiny (hs : p ≤ B.m + 2) (x y : Fin n → ZMod p) :
    B.Tiny (B.form hn x y) := by
  refine ⟨fun r d => form_length B hn g hp x y r d, fun r d => ?_⟩
  exact form_entry_size_le_clog B hn g hp hs x y r d

include g hn hp in
/-- The decode of any sheet is `Tiny`. -/
theorem decode_tiny (hs : p ≤ B.m + 2) (a : B.Sheet) :
    B.Tiny (B.decode p a) := by
  refine ⟨fun r d => decode_length B hn g hp a r d, fun r d => ?_⟩
  exact decode_entry_size_le_clog B hn g hp hs a r d

/-- Every single gate cell has size at most the header cap (copy of the
private argument in `AdaptiveNativeThinCap`, needed here for `route`). -/
private theorem gateCell_size_le_cap' (q : (Gate × AstraSolve.Row × AstraSolve.Row) × Tally) :
    size (gateCell q) ≤ cap q.1.1.1 := by
  obtain ⟨⟨⟨d, b1, b2, b3⟩, x, y⟩, k⟩ := q
  have hh (b : Bool) (z : E) (hz : size z ≤ cap d) :
      size (halve ((d, b), z)) ≤ cap d := by
    cases b
    · exact hz
    · exact timesE_cap _ _ _
  dsimp only [gateCell]
  cases b2
  · cases b3
    · exact clean_cap _ _
    · exact hh _ _ (mac_cap _ _ _ _ _)
  · exact hh _ _ (mac_cap _ _ _ _ _)

private theorem route_elem_size_le_cap' {t : ℕ} (d : Header) (s : ℕ) (b : Bool)
    (Q : Fin t → Fin t) (a : Fin t → Checks) (i : Fin t) :
    (∀ e ∈ (route d s b Q a i).1, size e ≤ cap d) ∧
    (∀ e ∈ (route d s b Q a i).2, size e ≤ cap d) := by
  constructor
  · intro e he
    simp only [route, gate, gateRow, headers, tab_tally, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    exact gateCell_size_le_cap' _
  · intro e he
    simp only [route, gate, gateRow, headers, tab_tally, List.mem_ofFn] at he
    obtain ⟨k, rfl⟩ := he
    exact gateCell_size_le_cap' _

/-! ## Physical batch: `pack` pointwise bounds and `gateStep` invariance

For the physical batch `Wire.batch j hm`, `(Wire.batch j hm).m = m j`
definitionally, and we take `n := (Wire.batch j hm).N` with `hn := rfl`
in the generic theorems above. -/

section Physical
variable {cutoff parameter : ℕ} (j : StrideStage cutoff parameter)
  (hm : 2 ≤ NativeAstraChart.Layout.m j) (hJ : J j = rows (NativeAstraChart.Layout.m j) * capacity (NativeAstraChart.Layout.m j))
variable (g0 : Generated p (NativeAstraChart.Layout.m j)) (hp0 : 2 < p) (hs0 : p ≤ NativeAstraChart.Layout.m j + 2)

-- Pointwise bound (pack_tiny_entries)
include j hm in
theorem pack_tiny_entries (a : (Wire.batch j hm).Sheet)
    (hT : (Wire.batch j hm).Tiny a)
    (i : Fin (Wire.batch j hm).thin) (r : Fin (Wire.batch j hm).span)
    (d : Fin (Wire.batch j hm).S) :
    let z := Wire.Skinny.pack j hm a (Wire.Skinny.loc j hm i r d)
    size z.1 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z.2 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z ≤ 52 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 := by
  have hlen := hT.1 r d
  have hi1 : i.val < (a r d).1.length := by rw [hlen.1]; exact i.isLt
  have hi2 : i.val < (a r d).2.length := by rw [hlen.2]; exact i.isLt
  have heq : (a r d).1.length = (a r d).2.length := hlen.1.trans hlen.2.symm
  have hpack : Wire.Skinny.pack j hm a (Wire.Skinny.loc j hm i r d) =
      (thinPack (a r d))[i.val]?.getD ([], []) :=
    Wire.Skinny.pack_at j hm a r d i
  have hget : (thinPack (a r d))[i.val]?.getD ([], []) =
      ((a r d).1[i.val]'hi1, (a r d).2[i.val]'hi2) := by
    have hlen' : i.val < (thinPack (a r d)).length := by
      rw [thinPack_length heq]; exact hi1
    rw [List.getElem?_eq_getElem hlen', thinPack_getElem heq hi1]; rfl
  have hmem1 := hT.2 r d
  have hb1 : size ((a r d).1[i.val]'hi1) ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 :=
    hmem1.1 _ (List.getElem_mem hi1)
  have hb2 : size ((a r d).2[i.val]'hi2) ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 :=
    hmem1.2 _ (List.getElem_mem hi2)
  rw [hpack, hget]
  have hk : 1 ≤ (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 :=
    Nat.one_le_pow 3 _ (by omega)
  refine ⟨hb1, hb2, by simp only [size_prod]; omega⟩

-- Tiny invariant (tiny_gateStep)
set_option maxHeartbeats 4000000 in
include j hm hJ g0 hp0 hs0 in
theorem tiny_gateStep (k : Fin (NativeAstraChart.Layout.m j)) (a : (Wire.batch j hm).Sheet)
    (hT : (Wire.batch j hm).Tiny a) (b : Bool) :
    (Wire.batch j hm).Tiny (Wire.Skinny.gateStep j hm hJ k a p b) := by
  have hcap : cap g0.P.d ≤ 25 * (Nat.clog 2 (Wire.batch j hm).m + 2) ^ 3 :=
    cap_head_le_clog (Wire.batch j hm) g0 hs0
  have hctx : (AstraSolve.Setup.context p (Wire.batch j hm).m).1.1 = g0.P.d :=
    context_head (Wire.batch j hm) g0 hp0
  have hrect : (Wire.batch j hm).Rectangular
      (Wire.Skinny.gateStep j hm hJ k a p b) :=
    Wire.Skinny.gateStep_rect j hm hJ k a p b
  have hentry : ∀ r d,
      (∀ e ∈ ((Wire.Skinny.gateStep j hm hJ k a p b) r d).1,
        size e ≤ 25 * (Nat.clog 2 (Wire.batch j hm).m + 2) ^ 3) ∧
      (∀ e ∈ ((Wire.Skinny.gateStep j hm hJ k a p b) r d).2,
        size e ≤ 25 * (Nat.clog 2 (Wire.batch j hm).m + 2) ^ 3) := by
    intro r d
    have heq : (Wire.Skinny.gateStep j hm hJ k a p b) r d =
        route (AstraSolve.Setup.context p (Wire.batch j hm).m).1.1
          (Wire.batch j hm).thin b ((Wire.batch j hm).swaps.Q k) (a r) d :=
      congrFun (Wire.Skinny.gateStep_eq j hm hJ k a hT.1 r p b) d
    have hroute := route_elem_size_le_cap'
      (AstraSolve.Setup.context p (Wire.batch j hm).m).1.1
      (Wire.batch j hm).thin b ((Wire.batch j hm).swaps.Q k) (a r) d
    have hcap' : cap (AstraSolve.Setup.context p (Wire.batch j hm).m).1.1 ≤
        25 * (Nat.clog 2 (Wire.batch j hm).m + 2) ^ 3 := hctx.symm ▸ hcap
    rw [heq]
    exact ⟨fun e he => (hroute.1 e he).trans hcap',
      fun e he => (hroute.2 e he).trans hcap'⟩
  exact ⟨hrect, hentry⟩

-- Iteration
include j hm hJ g0 hp0 hs0 in
theorem tiny_gateStep_iterate (k : Fin (NativeAstraChart.Layout.m j)) (a : (Wire.batch j hm).Sheet)
    (hT : (Wire.batch j hm).Tiny a) (b : Bool) (t : ℕ) :
    (Wire.batch j hm).Tiny ((Wire.Skinny.gateStep j hm hJ k · p b)^[t] a) := by
  induction t with
  | zero => exact hT
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    exact tiny_gateStep j hm hJ g0 hp0 hs0 k _ ih b

-- pack form
include j hm g0 hp0 hs0 in
theorem pack_form_entries (x y : Fin (Wire.batch j hm).N → ZMod p)
    (i : Fin (Wire.batch j hm).thin) (r : Fin (Wire.batch j hm).span)
    (d : Fin (Wire.batch j hm).S) :
    let z := Wire.Skinny.pack j hm ((Wire.batch j hm).form rfl x y)
      (Wire.Skinny.loc j hm i r d)
    size z.1 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z.2 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z ≤ 52 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 :=
  pack_tiny_entries j hm ((Wire.batch j hm).form rfl x y)
    (form_tiny (Wire.batch j hm) rfl g0 hp0 hs0 x y) i r d

-- pack decode
include j hm g0 hp0 hs0 in
theorem pack_decode_entries (a : (Wire.batch j hm).Sheet)
    (i : Fin (Wire.batch j hm).thin) (r : Fin (Wire.batch j hm).span)
    (d : Fin (Wire.batch j hm).S) :
    let z := Wire.Skinny.pack j hm ((Wire.batch j hm).decode p a)
      (Wire.Skinny.loc j hm i r d)
    size z.1 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z.2 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z ≤ 52 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 :=
  pack_tiny_entries j hm ((Wire.batch j hm).decode p a) (decode_tiny (Wire.batch j hm) rfl g0 hp0 hs0 a) i r d

-- pack gateStep
include j hm hJ g0 hp0 hs0 in
theorem pack_gateStep_entries (k : Fin (NativeAstraChart.Layout.m j)) (a : (Wire.batch j hm).Sheet)
    (hT : (Wire.batch j hm).Tiny a) (b : Bool)
    (i : Fin (Wire.batch j hm).thin) (r : Fin (Wire.batch j hm).span)
    (d : Fin (Wire.batch j hm).S) :
    let z := Wire.Skinny.pack j hm (Wire.Skinny.gateStep j hm hJ k a p b)
      (Wire.Skinny.loc j hm i r d)
    size z.1 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z.2 ≤ 25 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 ∧
    size z ≤ 52 * (Nat.clog 2 (NativeAstraChart.Layout.m j) + 2) ^ 3 :=
  pack_tiny_entries j hm (Wire.Skinny.gateStep j hm hJ k a p b) (tiny_gateStep j hm hJ g0 hp0 hs0 k a hT b) i r d

end Physical

#print axioms form_tiny
#print axioms decode_tiny
#print axioms pack_tiny_entries
#print axioms tiny_gateStep
#print axioms tiny_gateStep_iterate
#print axioms pack_form_entries
#print axioms pack_decode_entries
#print axioms pack_gateStep_entries

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
