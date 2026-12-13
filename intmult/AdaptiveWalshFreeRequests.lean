/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeRectangleExecution
import OAI.LinearAlgebra.FiniteFourier.PrimeRectangleFreeCounts

/-! The actual free-request ledger.

`scheduledFreeRequests f` is the list of child requests emitted by the free
pipeline for rectangle `f` (`AdaptiveWalshFreeRectangleExecution`): for each
role `(w, b)` one source request per axis of `generatedSourceAxes f w`, and
one target request per axis of `generatedTargetAxes f w`. Off incidence the
generated spine is `[]`; on incidence its child count is `j + j`, where `j`
is the finrank of `G.targetSpan f` (source) or of its orthogonal (target) in
the `D`-dimensional geometry space, the xor/sign spines contributing zero.
Hence each source (resp. target) incidence costs at most `2 * D` requests
per shift. Summing over `walshFreeRectangles L b` and using the upstream
free-incidence sums `PrimeRectangleFreeCounts.sum_card_freeBitSources_le` /
`sum_card_freeBitTargets_le` bounds the total by
`2 * (2 * D) * walshBatchWidth k * (1 + b) ^ L`, since
`walshBatchWidth k = walshShiftCount k * (2 ^ b) ^ L` absorbs the shift
multiplicity and the label count. No product of endpoint counts and no query
factor appear. This counts the actual `scheduledFreeRequests` list, not a
semantic `Plan.calls` surrogate. -/

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical
open private p axes_eq from AdaptiveWalshSharedPencil
open private prefixAxes from AdaptiveWalshFreeSourceFactor

private def childAxis {a : ℕ} : SourceOp a → Option (Fin a)
  | .child i => some i
  | _ => none

private theorem sourceAxes_length {a : ℕ} (xs : List (SourceOp a)) :
    (sourceAxes xs).length = (xs.reverse.filterMap childAxis).length := rfl

private theorem length_filterMap_childAxis_cast {a b : ℕ} (e : a = b)
    (xs : List (SourceOp a)) :
    (((xs.map (fun op => cast (congrArg SourceOp e) op)).reverse.filterMap childAxis).length) =
      (xs.reverse.filterMap childAxis).length := by
  subst b
  simp

private theorem length_filterMap_childAxis_append {a : ℕ} (xs ys : List (SourceOp a)) :
    (((xs ++ ys).reverse.filterMap childAxis).length) =
      (xs.reverse.filterMap childAxis).length + (ys.reverse.filterMap childAxis).length := by
  rw [List.reverse_append, List.filterMap_append, List.length_append, Nat.add_comm]

private theorem length_filterMap_childAxis_map_xor {a : ℕ} (xs : List (Fin a × Fin a)) :
    (((xs.map SourceOp.xor).reverse.filterMap childAxis).length) = 0 := by
  simp [childAxis, List.filterMap_map]

private theorem length_filterMap_childAxis_map_child {a : ℕ} (xs : List (Fin a)) :
    (((xs.map SourceOp.child).reverse.filterMap childAxis).length) = xs.length := by
  simp [childAxis, Function.comp_def]

private theorem length_filterMap_childAxis_sign {a : ℕ} (φ : Bits a → ZMod 2) :
    ((([SourceOp.sign φ] : List (SourceOp a)).reverse.filterMap childAxis).length) = 0 := rfl

private theorem prefixAxes_length (A j : ℕ) (h : j ≤ A) :
    (prefixAxes A j h).length = j := by
  simp [prefixAxes]

/-- The generated source spine contributes no children off incidence, and
exactly `j + j` children on incidence, where `j` is the finrank of the
target span. -/
private theorem generatedSource_childCount {m b : ℕ} (p₀ : ℕ)
    (f : FreeBitRectangle 2 (2 * m) b) (v : BitLabel (2 * m) b) :
    ((generatedSource p₀ f v).reverse.filterMap childAxis).length =
      if v ∈ bitSources f.val then
        (Module.finrank (ZMod 2) ((walshRoutingGeometry m b).targetSpan f.val)) +
          (Module.finrank (ZMod 2) ((walshRoutingGeometry m b).targetSpan f.val))
      else 0 := by
  unfold generatedSource
  split_ifs with hv
  · unfold concreteSource
    dsimp only
    simp only [length_filterMap_childAxis_append, length_filterMap_childAxis_map_xor,
      length_filterMap_childAxis_map_child, length_filterMap_childAxis_sign,
      prefixAxes_length, Nat.zero_add, Nat.add_zero]
  · simp

/-- The generated target spine contributes no children off incidence, and
exactly `j + j` children on incidence, where `j` is the finrank of the
orthogonal of the target span. -/
private theorem generatedTarget_childCount {m b : ℕ} (p₀ : ℕ)
    (f : FreeBitRectangle 2 (2 * m) b) (v : BitLabel (2 * m) b) :
    ((generatedTarget p₀ f v).reverse.filterMap childAxis).length =
      if v ∈ bitTargets f.val then
        (Module.finrank (ZMod 2)
            (((walshRoutingGeometry m b).targetSpan f.val).orthogonalBilin
              (walshRoutingGeometry m b).form)) +
          (Module.finrank (ZMod 2)
            (((walshRoutingGeometry m b).targetSpan f.val).orthogonalBilin
              (walshRoutingGeometry m b).form))
      else 0 := by
  unfold generatedTarget
  split_ifs with hv
  · unfold concreteTarget
    dsimp only
    simp only [length_filterMap_childAxis_append, length_filterMap_childAxis_map_xor,
      length_filterMap_childAxis_map_child, length_filterMap_childAxis_sign,
      prefixAxes_length, Nat.zero_add, Nat.add_zero]
  · simp

private theorem finrank_targetSpan_le (m b : ℕ)
    (f : FreeBitRectangle 2 (2 * m) b) :
    Module.finrank (ZMod 2) ((walshRoutingGeometry m b).targetSpan f.val) ≤
      (walshRoutingGeometry m b).D :=
  (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_fintype_fun_eq_card])

private theorem finrank_orthogonal_le (m b : ℕ)
    (f : FreeBitRectangle 2 (2 * m) b) :
    Module.finrank (ZMod 2)
        (((walshRoutingGeometry m b).targetSpan f.val).orthogonalBilin
          (walshRoutingGeometry m b).form) ≤
      (walshRoutingGeometry m b).D :=
  (Submodule.finrank_le _).trans_eq (by simp [Module.finrank_fintype_fun_eq_card])

/-- Source axes per generated factor: zero off incidence, at most `2 * D`
on incidence. -/
theorem generatedSourceAxes_length_le (k : ℕ)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (w : WalshFilmLabel k) :
    (generatedSourceAxes f w).length ≤
      if w ∈ bitSources f.val then
        2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D
      else 0 := by
  rw [generatedSourceAxes, sourceAxes_length,
    length_filterMap_childAxis_cast (axes_eq k), generatedSource_childCount]
  split_ifs with hv
  · have hle := finrank_targetSpan_le (walshHalfLabels k) (walshAlphabetExponent k) f
    omega
  · exact Nat.zero_le _

/-- Target axes per generated factor: zero off incidence, at most `2 * D`
on incidence. -/
theorem generatedTargetAxes_length_le (k : ℕ)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (w : WalshFilmLabel k) :
    (generatedTargetAxes f w).length ≤
      if w ∈ bitTargets f.val then
        2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D
      else 0 := by
  rw [generatedTargetAxes, sourceAxes_length,
    length_filterMap_childAxis_cast (axes_eq k), generatedTarget_childCount]
  split_ifs with hv
  · have hle := finrank_orthogonal_le (walshHalfLabels k) (walshAlphabetExponent k) f
    omega
  · exact Nat.zero_le _

private theorem scheduledFreeRequests_length_eq (k : ℕ)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    (scheduledFreeRequests f).length =
      (∑ r : WalshFilmLabel k × Fin (walshShiftCount k),
        (generatedSourceAxes f r.1).length) +
      (∑ r : WalshFilmLabel k × Fin (walshShiftCount k),
        (generatedTargetAxes f r.1).length) := by
  have hsum (g : WalshFilmLabel k × Fin (walshShiftCount k) → ℕ) :
      ((scheduledFreeRoles k).map g).sum = ∑ r, g r := by
    unfold scheduledFreeRoles
    rw [← List.sum_toFinset g (Finset.nodup_toList _), Finset.toList_toFinset]
  simp only [scheduledFreeRequests, List.length_append, List.length_flatMap,
    generatedSourceRequests, List.length_map, hsum]

private theorem sum_pair_length (k : ℕ)
    (g : WalshFilmLabel k → ℕ) :
    (∑ r : WalshFilmLabel k × Fin (walshShiftCount k), g r.1) =
      walshShiftCount k * ∑ w, g w := by
  rw [Fintype.sum_prod_type, Finset.mul_sum]
  simp [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- Per-rectangle bound: each incident source/target label contributes at
most `2 * D` requests for each of the `walshShiftCount k` shifts. -/
theorem scheduledFreeRequests_length_le (k : ℕ)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)) :
    (scheduledFreeRequests f).length ≤
      walshShiftCount k *
        (2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D) *
        (Fintype.card {w // w ∈ bitSources f.val} +
          Fintype.card {w // w ∈ bitTargets f.val}) := by
  let D := (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D
  let C := walshShiftCount k * (2 * D)
  have hcard : ∀ (S : Set (BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k))),
      (∑ w, if w ∈ S then 2 * D else 0) =
        (2 * D) * Fintype.card {w // w ∈ S} := by
    intro S
    rw [Fintype.card_subtype, Finset.card_filter, Finset.mul_sum]
    exact Finset.sum_congr rfl fun w _ => by by_cases hw : w ∈ S <;> simp [hw]
  have hsrc : (∑ w, (generatedSourceAxes f w).length) ≤
      (2 * D) * Fintype.card {w // w ∈ bitSources f.val} := by
    rw [← hcard (bitSources f.val)]
    exact Finset.sum_le_sum fun w _ => generatedSourceAxes_length_le k f w
  have htgt : (∑ w, (generatedTargetAxes f w).length) ≤
      (2 * D) * Fintype.card {w // w ∈ bitTargets f.val} := by
    rw [← hcard (bitTargets f.val)]
    exact Finset.sum_le_sum fun w _ => generatedTargetAxes_length_le k f w
  rw [scheduledFreeRequests_length_eq,
    sum_pair_length k (fun w => (generatedSourceAxes f w).length),
    sum_pair_length k (fun w => (generatedTargetAxes f w).length)]
  calc walshShiftCount k * (∑ w, (generatedSourceAxes f w).length) +
        walshShiftCount k * (∑ w, (generatedTargetAxes f w).length)
      ≤ walshShiftCount k * ((2 * D) * Fintype.card {w // w ∈ bitSources f.val}) +
        walshShiftCount k * ((2 * D) * Fintype.card {w // w ∈ bitTargets f.val}) :=
      Nat.add_le_add (Nat.mul_le_mul_left _ hsrc) (Nat.mul_le_mul_left _ htgt)
    _ = C * (Fintype.card {w // w ∈ bitSources f.val} +
        Fintype.card {w // w ∈ bitTargets f.val}) := by ring

/-- The total actual free-request ledger over all free rectangles. The
shift multiplicity and label count are absorbed by `walshBatchWidth k`;
there is no query factor and no product of endpoint counts. -/
theorem sum_scheduledFreeRequests_length_le (k : ℕ) :
    ((walshFreeRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)).map
      fun f => (scheduledFreeRequests f).length).sum ≤
    2 * (2 * (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D) *
      walshBatchWidth k *
      (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
  let L := 2 * walshHalfLabels k
  let b := walshAlphabetExponent k
  let D := (walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)).D
  let C := walshShiftCount k * (2 * D)
  have huniv : ((walshFreeRectangles L b).map
        fun f => (scheduledFreeRequests f).length).sum =
      ∑ f : FreeBitRectangle 2 L b, (scheduledFreeRequests f).length := by
    rw [← List.sum_toFinset _ (walshFreeRectangles_nodup L b)]
    congr 1
    exact Finset.eq_univ_of_forall fun f => by
      simp only [List.mem_toFinset]
      exact walshFreeRectangles_mem f
  have hfactor : (∑ f : FreeBitRectangle 2 L b,
        C * (Fintype.card {w // w ∈ bitSources f.val} +
          Fintype.card {w // w ∈ bitTargets f.val})) =
      C * ((∑ f : FreeBitRectangle 2 L b, Fintype.card {w // w ∈ bitSources f.val}) +
        (∑ f : FreeBitRectangle 2 L b, Fintype.card {w // w ∈ bitTargets f.val})) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun f _ => Nat.mul_add _ _ _
  calc ((walshFreeRectangles L b).map fun f => (scheduledFreeRequests f).length).sum
      = ∑ f : FreeBitRectangle 2 L b, (scheduledFreeRequests f).length := huniv
    _ ≤ ∑ f : FreeBitRectangle 2 L b,
        C * (Fintype.card {w // w ∈ bitSources f.val} +
          Fintype.card {w // w ∈ bitTargets f.val}) :=
      Finset.sum_le_sum fun f _ => scheduledFreeRequests_length_le k f
    _ = C * ((∑ f : FreeBitRectangle 2 L b, Fintype.card {w // w ∈ bitSources f.val}) +
        (∑ f : FreeBitRectangle 2 L b, Fintype.card {w // w ∈ bitTargets f.val})) :=
      hfactor
    _ ≤ C * ((2 ^ b) ^ L * (1 + b) ^ L + (2 ^ b) ^ L * (1 + b) ^ L) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add (sum_card_freeBitSources_le 2 L b)
        (sum_card_freeBitTargets_le 2 L b))
    _ = 2 * (2 * D) * walshBatchWidth k * (1 + b) ^ (2 * walshHalfLabels k) := by
      unfold walshBatchWidth
      ring

end AdaptiveTape.SharedExecution

#print axioms AdaptiveTape.SharedExecution.generatedSourceAxes_length_le
#print axioms AdaptiveTape.SharedExecution.generatedTargetAxes_length_le
#print axioms AdaptiveTape.SharedExecution.scheduledFreeRequests_length_le
#print axioms AdaptiveTape.SharedExecution.sum_scheduledFreeRequests_length_le
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
