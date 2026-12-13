/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSharedExecution
import AdaptiveWalshSparseBridge

/-! The free rectangle's live weighted middle accumulation. No matrix values
are applied to the payload in Lean: the emitted MACs read the source-image
slots from the actual bank. Only routing and coefficients depend on geometry. -/
namespace AdaptiveTape.SharedExecution
open OAI.Computability.NearSquareRoot KernelPass FixedPoint Space
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier Matrix
open private p axes_eq queries_eq queryWeight rectangleDelivery from AdaptiveWalshSharedPencil
open scoped Classical
noncomputable section

variable {I R J : Type} {n precision l k h : ℕ}
variable {x : WalshPieceState (fun _ : I => precision) (fun _ => n)}

/-- Two scratch banks, distinct from one another and the enclosing ABI banks. -/
structure FreeWork (L : IterationLayout R n) extends Layout R n where
  source_abi : ∀ a b, saved a ≠ L.operand b ∧ saved a ≠ L.total b ∧ saved a ≠ L.saved b
  middle_abi : ∀ a b, operand a ≠ L.operand b ∧ operand a ≠ L.total b ∧ operand a ≠ L.saved b

private def edge (L : Layout R n) (s : R → R) (q : R → ℚ)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass l x :=
  mac l x (fun j => if h : ∃ r, L.operand r = j then q (Classical.choose h) else 0)
    (fun j => if h : ∃ r, L.operand r = j then L.saved (s (Classical.choose h)) else j) id

private theorem edge_hit (L : Layout R n) (s : R → R) (q : R → ℚ) (i : I) (v : Vector n) (r : R) :
    (edge (l := l) L s q x).action i v (L.operand r) = (q r : ℂ) * v (L.saved (s r)) + v (L.operand r) := by
  have hh : ∃ a, L.operand a = L.operand r := ⟨r, rfl⟩
  have he : Classical.choose hh = r := L.operand.injective (Classical.choose_spec hh)
  simp [edge]

private theorem edge_miss (L : Layout R n) (s : R → R) (q : R → ℚ) (i : I) (v : Vector n)
    (j : Fin n) (hj : ¬ ∃ r, L.operand r = j) : (edge (l := l) L s q x).action i v j = v j := by
  simp [edge, hj]

private def edges (L : Layout R n) (s : J → R → R) (q : J → R → ℚ) :
    List J → (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) → Pass l x
  | [], x => scale L (fun _ => 0) x
  | e :: es, x =>
    let a := edges L s q es x
    a.thenDo (edge L (s e) (q e) a.out)

private theorem edges_miss (L : Layout R n) (s : J → R → R) (q : J → R → ℚ)
    (es : List J) (i : I) (v : Vector n) (j : Fin n) (hj : ¬ ∃ r, L.operand r = j) :
    (edges (l := l) L s q es x).action i v j = v j := by
  induction es with
  | nil => exact scale_other L _ i v j hj
  | cons e es ih => simpa only [edges, Pass.then_action, edge_miss _ _ _ _ _ _ hj] using ih

private theorem edges_hit (L : Layout R n) (s : J → R → R) (q : J → R → ℚ)
    (es : List J) (i : I) (v : Vector n) (r : R) :
    (edges (l := l) L s q es x).action i v (L.operand r) =
      (es.map fun e => (q e r : ℂ) * v (L.saved (s e r))).sum := by
  induction es with
  | nil => simp [edges]
  | cons e es ih =>
    simp only [edges, Pass.then_action, edge_hit, List.map_cons, List.sum_cons, ih]
    rw [edges_miss L s q es i v _ (fun ⟨t, ht⟩ => L.disjoint _ t ht.symm)]

private theorem edges_length (L : Layout R n) (s : J → R → R) (q : J → R → ℚ)
    (es : List J) (i : I) : ((edges (l := l) L s q es x).code.segment i).1 = es.length + 1 := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    change ((edges (l := l) L s q es x).code.segment i).1 + 1 = _
    rw [ih, List.length_cons]

private theorem edges_calls (L : Layout R n) (s : J → R → R) (q : J → R → ℚ) (es : List J) :
    (edges (l := l) L s q es x).code.calls = [] := by
  induction es with
  | nil => rfl
  | cons e es ih => simp [edges, Pass.thenDo, WalshOpenPiece.calls, ih, edge, mac]

private abbrev FreeRect (k : ℕ) := FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)
private abbrev FilmAddr (k h : ℕ) := Addr (WalshFilmAxes k (p k)) h
private def address (k h : ℕ) : FilmAddr k h ≃ Addr (WalshGeneratedAxes k) h :=
  Equiv.cast (congrArg (fun A => Addr A h) (axes_eq k))
private abbrev SourceLabel (f : FreeRect k) := {v : WalshFilmLabel k // v ∈ bitSources f.val}
private abbrev Entry (f : FreeRect k) := Fin (p k + 1) × SourceLabel f
private def entries (f : FreeRect k) : List (Entry f) := Finset.univ.toList

private abbrev chart (f : FreeRect k) (e : Entry f) (w : WalshFilmLabel k)
    (ht : w ∈ bitTargets f.val) :=
  walshFreeMiddle_routed (p k) f e.1 ht e.2.property

private def sourceOf (f : FreeRect k) (e : Entry f) (r : Coord k h) : Coord k h :=
  (e.2.val, r.2.1, if ht : r.1 ∈ bitTargets f.val then
    address k h (freeBridgeRoute (chart f e r.1 ht).choose ((address k h).symm r.2.2))
    else r.2.2)

private def weight (f : FreeRect k) (q : HermiteFraction) (e : Entry f) (r : Coord k h) : ℚ :=
  if ht : r.1 ∈ bitTargets f.val then
    (queryWeight k r.2.1 (e.1.cast (queries_eq k)) * hermiteFractionValue q) *
      freeBridgeSign (chart f e r.1 ht).choose_spec.choose ((address k h).symm r.2.2)
  else 0

/-- Clear the middle scratch and emit a weighted routed MAC for each query and source label. The same
already-reached source bank is read for every query and target. -/
def emitFreeMiddle {L : IterationLayout (Coord k h) n} (W : FreeWork L)
    (f : FreeRect k) (q : HermiteFraction)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass l x :=
  edges W.toLayout (sourceOf f) (weight f q) (entries f) x

/-- The rational middle bank just before the target factors in `rectangleDelivery`. -/
def freeMiddleRows (f : FreeRect k) (q : HermiteFraction) (src : RationalRows k h) : RationalRows k h :=
  fun w b a => if w ∈ bitTargets f.val then
    (∑ j, ∑ v, (queryWeight k b (j.cast (queries_eq k)) * hermiteFractionValue q) •
      (oneRow (((walshFreeKernelFactors (p k) f).middle j w v).eval h) *ᵥ
        (fun t => if v ∈ bitSources f.val then src v b (address k h t) else 0))) ((address k h).symm a)
  else 0

/-- Weighting is an exact action of the same AST that runs the rounded scans. -/
theorem emitFreeMiddle_action {L : IterationLayout (Coord k h) n} (W : FreeWork L)
    (f : FreeRect k) (q : HermiteFraction) (i : I) (v : Vector n) (src : RationalRows k h)
    (hs : readRows W.saved v src) :
    readRows W.operand ((emitFreeMiddle (l := l) W f q x).action i v) (freeMiddleRows f q src) := by
  intro r
  rw [emitFreeMiddle, edges_hit]
  simp only [show ∀ a, v.ofLp (W.saved a) = (flatten src a : ℂ) from hs, ← Rat.cast_mul]
  change ((entries f).map ((Rat.cast : ℚ → ℂ) ∘ fun e => weight f q e r * flatten src (sourceOf f e r))).sum = _
  rw [← List.map_map, ← Rat.cast_list_sum]
  congr 1
  rw [entries, Finset.sum_map_toList]
  simp only [Fintype.sum_prod_type, flatten, freeMiddleRows]
  by_cases ht : r.1 ∈ bitTargets f.val
  · simp only [ht, ite_true, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    let term (v : WalshFilmLabel k) :=
      (queryWeight k r.2.1 (j.cast (queries_eq k)) * hermiteFractionValue q) *
        (oneRow (((walshFreeKernelFactors (p k) f).middle j r.1 v).eval h) *ᵥ
          fun t => if v ∈ bitSources f.val then src v r.2.1 (address k h t) else 0)
          ((address k h).symm r.2.2)
    change _ = ∑ v, term v
    have hf : (∑ v, term v) = ∑ v : SourceLabel f, term v.val := by
      have univ : (Finset.univ : Finset (SourceLabel f)) =
          Finset.univ.subtype (fun v => v ∈ bitSources f.val) := by ext; simp
      rw [univ, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v _
      by_cases hv : v ∈ bitSources f.val <;> simp [term, hv, mulVec, dotProduct]
    rw [hf]
    apply Finset.sum_congr rfl
    intro v _
    let ch := chart f (j,v) r.1 ht
    have he := ch.choose_spec.choose_spec h ((address k h).symm r.2.2)
    simp only [weight, sourceOf, ht, dite_true, term, v.property, ite_true, mulVec, dotProduct]
    simp_rw [he, ite_mul, zero_mul]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_assoc]
  · simp [weight, ht]

/-- All non-middle slots, in particular the three named ABI banks and the
reached source images, are untouched by the exact middle action. -/
theorem emitFreeMiddle_other {L : IterationLayout (Coord k h) n} (W : FreeWork L)
    (f : FreeRect k) (q : HermiteFraction) (i : I) (v : Vector n) (j : Fin n)
    (hj : ¬ ∃ r, W.operand r = j) : (emitFreeMiddle (l := l) W f q x).action i v j = v j :=
  edges_miss _ _ _ _ i v j hj

/-- The named descriptor ABI banks are unchanged until target delivery. -/
theorem emitFreeMiddle_preserves {L : IterationLayout (Coord k h) n} (W : FreeWork L)
    (f : FreeRect k) (q : HermiteFraction) (i : I) (v : Vector n) (r : Coord k h) :
    let v' := (emitFreeMiddle (l := l) W f q x).action i v
    v' (L.operand r) = v (L.operand r) ∧ v' (L.total r) = v (L.total r) ∧
      v' (L.saved r) = v (L.saved r) ∧ v' (W.saved r) = v (W.saved r) :=
  ⟨emitFreeMiddle_other W f q i v _ (fun ⟨a, ha⟩ => (W.middle_abi a r).1 ha),
   emitFreeMiddle_other W f q i v _ (fun ⟨a, ha⟩ => (W.middle_abi a r).2.1 ha),
   emitFreeMiddle_other W f q i v _ (fun ⟨a, ha⟩ => (W.middle_abi a r).2.2 ha),
   emitFreeMiddle_other W f q i v _ (fun ⟨a, ha⟩ => W.disjoint r a ha.symm)⟩

/-- One clear followed by one routed MAC per query and source label. This
counts AST instructions, not tape ticks or recursive calls. -/
theorem emitFreeMiddle_length {L : IterationLayout (Coord k h) n} (W : FreeWork L)
    (f : FreeRect k) (q : HermiteFraction) (i : I) :
    ((emitFreeMiddle (l := l) W f q x).code.segment i).1 = (p k + 1) * Fintype.card {v : WalshFilmLabel k // v ∈ bitSources f.val} + 1 := by
  rw [emitFreeMiddle, edges_length]
  simp [entries, Fintype.card_prod]

/-- MACs are local instructions; there are no hidden recursive calls in the middle. -/
theorem emitFreeMiddle_calls {L : IterationLayout (Coord k h) n} (W : FreeWork L)
    (f : FreeRect k) (q : HermiteFraction) : (emitFreeMiddle (l := l) W f q x).code.calls = [] :=
  edges_calls _ _ _ _

/-- Source transforms in the free branch, expressed in the ABI coordinates.
This is a specification of the reached source bank, not a tape generator. -/
def freeSourceRows (f : FreeRect k) (u : RationalRows k h) : RationalRows k h :=
  fun v b a => (oneRow (((walshFreeKernelFactors (p k) f).source v).eval h) *ᵥ
    (fun t => u v b (address k h t))) ((address k h).symm a)

/-- With the actual generated source images, targeting the emitted middle
bank is exactly the free branch of the descriptor action. No per-query
pencil is used. This equality does not emit the two endpoint transforms. -/
theorem freeMiddle_target_eq_delivery (f : FreeRect k) (q : HermiteFraction) (u : RationalRows k h) :
    (fun w b a => if w ∈ bitTargets f.val then
      (oneRow (((walshFreeKernelFactors (p k) f).target w).eval h) *ᵥ
        (fun t => freeMiddleRows f q (freeSourceRows f u) w b (address k h t))) ((address k h).symm a)
      else 0) = delivery (.inr f, q) u := by
  funext w b a
  change _ = rectangleDelivery k (p k) h _ _ (.inr f, q) w ((address k h).symm a)
  rw [rectangleDelivery]
  by_cases ht : w ∈ bitTargets f.val
  · simp only [ht, ite_true, freeMiddleRows, Equiv.symm_apply_apply]
    congr 2
    funext t
    simp only [Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ bitSources f.val
    · simp only [hv, ite_true, freeSourceRows, Equiv.symm_apply_apply, address]
    · simp [hv, mulVec, dotProduct]
  · simp [ht]

/-- The tape run of the middle block ends at the rounded AST output, not a
bank supplied by an external action oracle. -/
theorem emitFreeMiddle_rounded {L : IterationLayout (Coord k h) n} (W : FreeWork L)
    (f : FreeRect k) (q : HermiteFraction) :
    let a := emitFreeMiddle (I := I) (l := l) W f q x
    WalshOpenPiece.Runs a.code.command a.ticks a.room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank ((a.code.trajectory i).final))) :=
  (emitFreeMiddle W f q x).rounded

#print axioms freeMiddle_target_eq_delivery
#print axioms emitFreeMiddle_rounded
#print axioms emitFreeMiddle_action
#print axioms emitFreeMiddle_other
#print axioms emitFreeMiddle_calls
#print axioms emitFreeMiddle_preserves
#print axioms emitFreeMiddle_length
end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
