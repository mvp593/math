/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSharedPencil
import AdaptiveWalshGeneratedPhysicalEndpoints
import AdaptiveWalshOpenPiece

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot KernelPass FixedPoint Space
open OAI.Computability.IntegerMultiplication Code
open OAI.LinearAlgebra.FiniteFourier Matrix
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
open private p axes_eq queries_eq queryWeight rectangleDelivery horner numerator phase from AdaptiveWalshSharedPencil

noncomputable section
open scoped Classical
set_option maxHeartbeats 500000

namespace SharedExecution

abbrev Vector (n : ℕ) := EuclideanSpace ℂ (Fin n)

/-- A pass is both an executable family on live records and its exact array action. -/
structure Pass {I : Type} {k n : ℕ} (l : ℕ)
    (x : WalshPieceState (fun _ : I => k) (fun _ => n)) where
  out : WalshPieceState (fun _ : I => k) (fun _ => n)
  ticks : I → ℕ
  room : I → ℕ
  code : WalshOpenPiece (fun _ => k) (fun _ => n) l x out ticks room

def Pass.action {I : Type} {k n l : ℕ} {x : WalshPieceState (fun _ : I => k) (fun _ => n)}
    (a : Pass l x) (i : I) : Vector n →L[ℝ] Vector n :=
  exactInterval (fun t => walshArrayOperator ((a.code.segment i).2 t)) 0 (a.code.segment i).1

def Pass.thenDo {I : Type} {k n l : ℕ} {x : WalshPieceState (fun _ : I => k) (fun _ => n)}
    (a : Pass l x) (b : Pass l a.out) : Pass l x :=
  ⟨b.out, _, _, .seq a.code b.code⟩

@[simp] theorem Pass.then_action {I : Type} {k n l : ℕ}
    {x : WalshPieceState (fun _ : I => k) (fun _ => n)}
    (a : Pass l x) (b : Pass l a.out) (i : I) (v : Vector n) :
    (a.thenDo b).action i v = b.action i (a.action i v) := by
  unfold Pass.action Pass.thenDo
  simp only [WalshOpenPiece.segment]
  rw [exactInterval_append]
  rw [exactInterval_shift_plan _ (a.code.segment i).2 0 0 _ (by
    intro t ht; simp [concatPlan, ht])]
  rw [exactInterval_shift_plan _ (b.code.segment i).2 _ 0 _ (by
    intro t ht; simp [concatPlan, show ¬ ((a.code.segment i).1 + t < (a.code.segment i).1) by omega])]
  rfl

private def read {n : ℕ} (j : Fin n) (xs : List Dusk.Pair) : Dusk.Pair :=
  Iter.pick ([], []) (xs, tally j.val)

private theorem read_easy {n : ℕ} (j : Fin n) : Easy (read j) :=
  (Easy.identity.pair (Easy.const _)).compose (Iter.facile _)

/-- Geometry-specialized routing; the scan reads both operands from the live bank. -/
private theorem prep {I : Type} {k n : ℕ}
    (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → HermiteFraction) (src acc : Fin n → Fin n) :
    BoundedTask (fun i => size (walshPieceProgBank (x i)))
      (fun i => (send (walshPieceProgBank (x i))).count + size (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (List.ofFn fun j => (q j, Dusk.mark (x i (src j)), Dusk.mark (x i (acc j))))) := by
  let f (j : Fin n) (xs : List Dusk.Pair) := (q j, read (src j) xs, read (acc j) xs)
  have e (j : Fin n) : Easy (f j) := (Easy.const _).pair ((read_easy _).pair (read_easy _))
  refine (BoundedTask.of_time ((Toom.easy_ofFn f e).on (fun i => walshPieceProgBank (x i)))).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  simp only [f, read, walshPieceProgBank, Iter.entry]

/-- A simultaneous rational MAC, including zero-coefficient spectator lanes. -/
def macProg {I : Type} {k n : ℕ} (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → ℚ) (src acc : Fin n → Fin n) :=
  let word := exactFraction ∘ q
  let b := ∑ j : Fin n, ((word j).1.2.length + (word j).2.length + 1)
  WalshPieceProg.mac (x := x) (fun _ => b) (fun _ => word) (fun _ => src) (fun _ => acc)
    (fun _ j => (exactFraction_spec (q j)).2)
    (fun _ j => Finset.single_le_sum (fun a _ => Nat.zero_le
      ((word a).1.2.length + (word a).2.length + 1)) (Finset.mem_univ j)) (prep x word src acc)

def mac {I : Type} {k n : ℕ} (l : ℕ) (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → ℚ) (src acc : Fin n → Fin n) : Pass l x :=
  ⟨_, _, _, .basic (macProg x q src acc)⟩

@[simp] theorem mac_action {I : Type} {k n : ℕ} (l : ℕ)
    (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → ℚ) (src acc : Fin n → Fin n) (i : I) (v : Vector n) (j : Fin n) :
    (mac l x q src acc).action i v j = (q j : ℂ) * v (src j) + v (acc j) := by
  simp [mac, macProg, Pass.action, WalshOpenPiece.segment, WalshPieceProg.segment, exactInterval,
    walshArrayOperator_apply, walshArrayMulAddPlan, WalshArrayEntry.eval, (exactFraction_spec _).1]

attribute [irreducible] Pass.action

/-- Two disjoint banks over the same generated film coordinates. Other slots
can be scratch. The source and operand are read, not part of the coefficient schedule. -/
structure Layout (R : Type) (n : ℕ) where
  saved : R ↪ Fin n
  operand : R ↪ Fin n
  disjoint : ∀ a b, saved a ≠ operand b

variable {I R : Type} {k n l : ℕ}
variable {x : WalshPieceState (fun _ : I => k) (fun _ => n)}

/-- Simultaneously update operand := c * saved + d * operand when d = 1.
The source is not overwritten, including when the two records have equal values. -/
def inject (L : Layout R n) (c : R → ℚ) (x : WalshPieceState (fun _ : I => k) (fun _ => n)) : Pass l x :=
  mac l x (fun j => if h : ∃ r, L.operand r = j then c (Classical.choose h) else 0)
    (fun j => if h : ∃ r, L.operand r = j then L.saved (Classical.choose h) else j) id

@[simp] theorem inject_operand (L : Layout R n) (c : R → ℚ) (i : I) (v : Vector n) (r : R) :
    (inject (l := l) L c x).action i v (L.operand r) = (c r : ℂ) * v (L.saved r) + v (L.operand r) := by
  have h : ∃ a, L.operand a = L.operand r := ⟨r, rfl⟩
  have e : Classical.choose h = r := L.operand.injective (Classical.choose_spec h)
  simp [inject]

@[simp] theorem inject_saved (L : Layout R n) (c : R → ℚ) (i : I) (v : Vector n) (r : R) :
    (inject (l := l) L c x).action i v (L.saved r) = v (L.saved r) := by
  have h : ¬ ∃ a, L.operand a = L.saved r := fun ⟨a,ha⟩ => L.disjoint r a ha.symm
  simp [inject, h]

/-- Pointwise scaling by c is a single in-place (c-1) MAC. -/
def scale (L : Layout R n) (c : R → ℚ) (x : WalshPieceState (fun _ : I => k) (fun _ => n)) : Pass l x :=
  mac l x (fun j => if h : ∃ r, L.operand r = j then c (Classical.choose h) - 1 else 0) id id

@[simp] theorem scale_operand (L : Layout R n) (c : R → ℚ) (i : I) (v : Vector n) (r : R) :
    (scale (l := l) L c x).action i v (L.operand r) = (c r : ℂ) * v (L.operand r) := by
  have h : ∃ a, L.operand a = L.operand r := ⟨r, rfl⟩
  have e : Classical.choose h = r := L.operand.injective (Classical.choose_spec h)
  simp [scale]; ring

@[simp] theorem scale_saved (L : Layout R n) (c : R → ℚ) (i : I) (v : Vector n) (r : R) :
    (scale (l := l) L c x).action i v (L.saved r) = v (L.saved r) := by
  have h : ¬ ∃ a, L.operand a = L.saved r := fun ⟨a,ha⟩ => L.disjoint r a ha.symm
  simp [scale, h]

theorem scale_other (L : Layout R n) (c : R → ℚ) (i : I) (v : Vector n) (j : Fin n)
    (e : ¬ ∃ r, L.operand r = j) : (scale (l := l) L c x).action i v j = v j := by
  simp [scale, e]

theorem inject_other (L : Layout R n) (c : R → ℚ) (i : I) (v : Vector n) (j : Fin n)
    (e : ¬ ∃ r, L.operand r = j) : (inject (l := l) L c x).action i v j = v j := by
  simp [inject, e]

theorem Pass.rounded (a : Pass l x) :
    WalshOpenPiece.Runs a.code.command a.ticks a.room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank ((a.code.trajectory i).final))) := a.code.runs_trajectory

/-- A third bank for the running descriptor sum. The descriptor step reads the
operand, not the running sum, for all its input charts. -/
structure IterationLayout (R : Type) (n : ℕ) extends Layout R n where
  total : R ↪ Fin n
  total_operand : ∀ a b, total a ≠ operand b
  total_saved : ∀ a b, total a ≠ saved b

abbrev Coord (k h : ℕ) := WalshFilmLabel k × Fin (walshShiftCount k) × Addr (WalshGeneratedAxes k) h

abbrev RationalRows (k h : ℕ) := WalshFilmLabel k → WalshGeneratedBank k h

def flatten {k h : ℕ} (z : RationalRows k h) (r : Coord k h) : ℚ := z r.1 r.2.1 r.2.2

def readRows {k h n : ℕ} (slot : Coord k h → Fin n) (v : Vector n) (z : RationalRows k h) : Prop :=
  ∀ r, v (slot r) = (flatten z r : ℂ)

/-- Delivery from one descriptor, on the physical address type. This uses the
shared charged/common or free/source-middle-target factorization, not a query
comparator. -/
def delivery {k h : ℕ} (d : WalshRectangleAt k × HermiteFraction) (u : RationalRows k h) : RationalRows k h :=
  fun w b a =>
    let e := Equiv.cast (congrArg (fun A => Addr A h) (axes_eq k))
    rectangleDelivery k (p k) h (fun j => queryWeight k b (j.cast (queries_eq k)))
      (fun w t => u w b (e t)) d w (e.symm a)

/-- Granularity of the remaining rectangle ABI: one descriptor on the live
operand, adding to (not replacing) the running total. The charged and free
cases are separate fields; callers cannot submit a whole-pencil operator. -/
structure RectangleABI {k h : ℕ} (L : IterationLayout (Coord k h) n) (I : Type) (precision l : ℕ) where
  charged : ∀ (_c : ChargedRectangle (2 * walshHalfLabels k) (walshAlphabetExponent k) (walshHalfLabels k))
    (_q : HermiteFraction) (x : WalshPieceState (fun _ : I => precision) (fun _ => n)), Pass l x
  free : ∀ (_f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (_q : HermiteFraction) (x : WalshPieceState (fun _ : I => precision) (fun _ => n)), Pass l x
  spec : ∀ (d : WalshRectangleAt k × HermiteFraction) x i v u z,
    readRows L.operand v u → readRows L.total v z →
    let a := match d.1 with
      | .inl c => charged c d.2 x
      | .inr f => free f d.2 x
    (∀ r, a.action i v (L.saved r) = v (L.saved r)) ∧
    readRows L.operand (a.action i v) u ∧
    readRows L.total (a.action i v) (z + delivery d u)

variable {h precision : ℕ}

/-- Total starts at the half-query multiple of the operand. This is a clear
followed by one injection, not a prepared bank. -/
def init (L : IterationLayout (Coord k h) n)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass l x :=
  let M : Layout (Coord k h) n := ⟨L.operand, L.total, fun a b e => L.total_operand b a e.symm⟩
  let a := scale M (fun _ => 0) x
  a.thenDo (inject M (fun _ => (walshQueryCount k : ℚ) / 2) a.out)

/-- The caller sees the actual transitive lexical call ledger of each block,
not an estimated count or a count of query-film matrix factors. -/
def descriptorCalls (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (d : WalshRectangleAt k × HermiteFraction)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : List (ℕ × ℕ) :=
  match d.1 with
  | .inl c => (B.charged c d.2 x).code.calls
  | .inr f => (B.free f d.2 x).code.calls

/-- A scheduled film walk, accumulating the shared deliveries. -/
def emitFilm (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l) :
    List (WalshRectangleAt k × HermiteFraction) →
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) → Pass l x
  | [], x => scale L.toLayout (fun _ => 1) x
  | d :: ds, x =>
    let a := match d.1 with
      | .inl c => B.charged c d.2 x
      | .inr f => B.free f d.2 x
    a.thenDo (emitFilm L B ds a.out)

theorem emitFilm_calls_cons (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (d : WalshRectangleAt k × HermiteFraction) (ds : List (WalshRectangleAt k × HermiteFraction))
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) :
    let a := match d.1 with
      | .inl c => B.charged c d.2 x
      | .inr f => B.free f d.2 x
    (emitFilm L B (d :: ds) x).code.calls = descriptorCalls L B d x ++ (emitFilm L B ds a.out).code.calls := by
  obtain ⟨r,q⟩ := d
  cases r <;> rfl

theorem emitFilm_action (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (ds : List (WalshRectangleAt k × HermiteFraction))
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n))
    (i : I) (v : Vector n) (u z : RationalRows k h)
    (hu : readRows L.operand v u) (hz : readRows L.total v z) :
    let a := emitFilm L B ds x
    (∀ r, a.action i v (L.saved r) = v (L.saved r)) ∧
    readRows L.operand (a.action i v) u ∧
    readRows L.total (a.action i v) (ds.foldl (fun acc d => acc + delivery d u) z) := by
  induction ds generalizing x v z with
  | nil =>
    refine ⟨fun r => scale_saved .., fun r => ?_, fun r => ?_⟩
    · simpa [emitFilm] using hu r
    · have e : ¬ ∃ a, L.operand a = L.total r := fun ⟨a,ha⟩ => L.total_operand r a ha.symm
      simpa [emitFilm, scale, e, readRows] using hz r
  | cons d ds ih =>
    obtain ⟨hs,ho,ht⟩ := B.spec d x i v u z hu hz
    obtain ⟨hs',ho',ht'⟩ := ih _ _ _ ho ht
    refine ⟨fun r => ?_, ?_, ?_⟩
    · simpa only [emitFilm, Pass.then_action, hs] using hs' r
    · simpa only [emitFilm, Pass.then_action] using ho'
    · simpa only [emitFilm, Pass.then_action, List.foldl_cons] using ht'

/-- Copy total back to operand by clearing and adding, while keeping the
saved source live for the next Horner injection. -/
def finish (L : IterationLayout (Coord k h) n)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass l x :=
  let M : Layout (Coord k h) n := ⟨L.total, L.operand, L.total_operand⟩
  let a := scale M (fun _ => 0) x
  a.thenDo (inject M (fun _ => 1) a.out)

def emitIteration (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass l x :=
  let a := init L x
  let b := a.thenDo (emitFilm L B (walshRectangleDescriptorFilm k) a.out)
  b.thenDo (finish L b.out)

theorem delivery_fold {k h : ℕ} (u : RationalRows k h) :
    (walshRectangleDescriptorFilm k).foldl (fun acc d => acc + delivery d u)
      (fun w b a => ((walshQueryCount k : ℚ) / 2) * u w b a) = walshSharedShiftedCount u := by
  funext w b a
  let e := Equiv.cast (congrArg (fun A => Addr A h) (axes_eq k))
  let ev (z : RationalRows k h) := z w b a
  let T := fun d => rectangleDelivery k (p k) h (fun j => queryWeight k b (j.cast (queries_eq k)))
      (fun w t => u w b (e t)) d
  have eq (ds : List (WalshRectangleAt k × HermiteFraction)) (z : RationalRows k h)
      (y : WalshFilmLabel k → Addr (WalshFilmAxes k (p k)) h → ℚ)
      (hy : ev z = ((walshQueryCount k : ℚ) / 2) * u w b a + y w (e.symm a)) :
      ev (ds.foldl (fun acc d => acc + delivery d u) z) =
        ((walshQueryCount k : ℚ) / 2) * u w b a + (ds.foldl (fun acc d => acc + T d) y) w (e.symm a) := by
    induction ds generalizing z y with
    | nil => exact hy
    | cons d ds ih =>
      simp only [List.foldl_cons]
      apply ih
      change ev z + T d w (e.symm a) = _ + (y w (e.symm a) + T d w (e.symm a))
      rw [hy, add_assoc]
  exact eq _ _ 0 (by simp [ev])

theorem emitIteration_action (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) (i : I) (v : Vector n)
    (u : RationalRows k h) (hu : readRows L.operand v u) :
    let a := emitIteration L B x
    (∀ r, a.action i v (L.saved r) = v (L.saved r)) ∧
    readRows L.operand (a.action i v) (walshSharedShiftedCount u) := by
  let M : Layout (Coord k h) n := ⟨L.operand, L.total, fun a b e => L.total_operand b a e.symm⟩
  let a := init (l := l) L x
  have oa (r : Coord k h) : a.action i v (L.operand r) = v (L.operand r) := by
    change ((scale (l := l) M (fun _ => 0) x).thenDo (inject M _ _)).action i v (M.saved r) = _
    rw [Pass.then_action, inject_saved M, scale_saved M]
  have sa (r : Coord k h) : a.action i v (L.saved r) = v (L.saved r) := by
    have e : ¬ ∃ t, M.operand t = L.saved r := fun ⟨t,ht⟩ => L.total_saved t r ht
    change ((scale (l := l) M (fun _ => 0) x).thenDo (inject M _ _)).action i v (L.saved r) = _
    rw [Pass.then_action, inject_other _ _ _ _ _ e, scale_other _ _ _ _ _ e]
  have ta : readRows L.total (a.action i v) (fun w b z => ((walshQueryCount k : ℚ) / 2) * u w b z) := by
    intro r
    change ((scale (l := l) M (fun _ => 0) x).thenDo (inject M _ _)).action i v (M.operand r) = _
    rw [Pass.then_action, inject_operand, scale_saved, scale_operand]
    change _ * v (L.operand r) + _ = _
    rw [hu r]
    simp [flatten]
  obtain ⟨hs, _, ht⟩ := emitFilm_action L B (walshRectangleDescriptorFilm k) a.out i (a.action i v)
    u _ (fun r => (oa r).trans (hu r)) ta
  rw [delivery_fold] at ht
  let F := emitFilm L B (walshRectangleDescriptorFilm k) a.out
  let b := a.thenDo F
  let N : Layout (Coord k h) n := ⟨L.total, L.operand, L.total_operand⟩
  let zero := scale (l := l) N (fun _ => 0) b.out
  let one := inject (l := l) N (fun _ => 1) zero.out
  have run : (emitIteration L B x).action i v = one.action i (zero.action i (F.action i (a.action i v))) := by
    simp only [emitIteration, finish]
    exact (Pass.then_action b (zero.thenDo one) i v).trans
      ((Pass.then_action zero one i (b.action i v)).trans
        (congrArg (fun z => one.action i (zero.action i z)) (Pass.then_action a F i v)))
  constructor
  · intro r
    rw [run]
    have e : ¬ ∃ t, N.operand t = L.saved r := fun ⟨t,ht⟩ => L.disjoint r t ht.symm
    exact (inject_other N _ _ _ _ e).trans ((scale_other N _ _ _ _ e).trans ((hs r).trans (sa r)))
  · intro r
    rw [run]
    change one.action i (zero.action i (F.action i (a.action i v))) (N.operand r) = _
    rw [show one.action i (zero.action i (F.action i (a.action i v))) (N.operand r) = _ from inject_operand N _ _ _ r]
    rw [show zero.action i (F.action i (a.action i v)) (N.saved r) = _ from scale_saved N _ _ _ r,
      show zero.action i (F.action i (a.action i v)) (N.operand r) = _ from scale_operand N _ _ _ r]
    simpa only [Rat.cast_zero, Rat.cast_one, one_mul, zero_mul, add_zero] using ht r

def emitSharedHorner (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) (f : ℕ → ℚ) : ℕ → Pass l x
  | 0 => let a := scale L.toLayout (fun _ => 0) x; a.thenDo (inject L.toLayout (fun _ => f 0) a.out)
  | d+1 =>
    let a := emitSharedHorner L B x (fun j => f (j+1)) d
    let b := a.thenDo (emitIteration L B a.out)
    b.thenDo (inject L.toLayout (fun _ => f 0) b.out)

theorem emitSharedHorner_action (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) (f : ℕ → ℚ) (d : ℕ)
    (i : I) (v : Vector n) (u : RationalRows k h) (hu : readRows L.saved v u) :
    let a := emitSharedHorner L B x f d
    readRows L.saved (a.action i v) u ∧ readRows L.operand (a.action i v) (horner u f d) := by
  induction d generalizing f with
  | zero =>
    constructor <;> intro r <;> simp [emitSharedHorner, horner, hu r, flatten]
  | succ d ih =>
    let a := emitSharedHorner L B x (fun j => f (j+1)) d
    obtain ⟨hs, ht⟩ := ih (fun j => f (j+1))
    obtain ⟨hs', ht'⟩ := emitIteration_action L B a.out i (a.action i v) _ ht
    let F := emitIteration L B a.out
    let b := a.thenDo F
    let J := inject (l := l) L.toLayout (fun _ => f 0) b.out
    have run : (emitSharedHorner L B x f (d+1)).action i v = J.action i (F.action i (a.action i v)) := by
      simp only [emitSharedHorner]
      exact (Pass.then_action b J i v).trans (congrArg (J.action i) (Pass.then_action a F i v))
    constructor
    · intro r
      rw [run]
      exact (inject_saved L.toLayout _ _ _ r).trans ((hs' r).trans (hs r))
    · intro r
      rw [run]
      rw [show J.action i (F.action i (a.action i v)) (L.toLayout.operand r) = _ from inject_operand L.toLayout _ _ _ r]
      change _ * F.action i (a.action i v) (L.saved r) + F.action i (a.action i v) (L.operand r) = _
      rw [hs' r, hs r, ht' r]
      simp only [flatten, horner, Rat.cast_add, Rat.cast_mul, add_comm]

def emitPredictor (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass l x :=
  let a := emitSharedHorner L B x (fun j => ((numerator k).coeff j : ℚ)) (walshWindowDegree k)
  a.thenDo (scale L.toLayout (fun r => (-1 : ℚ) ^ (phase k r.2.1).val / ((walshWindowDegree k).factorial : ℚ)) a.out)

theorem emitPredictor_action (L : IterationLayout (Coord k h) n) (B : RectangleABI L I precision l)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n))
    (i : I) (v : Vector n) (u : RationalRows k h) (hu : readRows L.saved v u) :
    readRows L.operand ((emitPredictor L B x).action i v) (walshFilmPredictor u) := by
  obtain ⟨_, hv⟩ := emitSharedHorner_action L B x (fun j => ((numerator k).coeff j : ℚ))
    (walshWindowDegree k) i v u hu
  intro r
  rw [emitPredictor, Pass.then_action]
  rw [show L.operand r = L.toLayout.operand r from rfl, scale_operand L.toLayout]
  change _ * _ = _
  rw [hv r]
  simp only [flatten, walshFilmPredictor, Rat.cast_mul]

/-- The scheduled projection is read from the same records used as the live
saved bank. `savedLive` is a physical layout obligation, not a predictor-value
assumption. The operand and total may contain arbitrary records on entry. -/
theorem scheduledPredictor {k n : ℕ} (bits : Finset (Fin k)) (plan : WalshGeneratedPhysical.planned k)
    (j : Fin (WalshGeneratedPhysical.agenda bits).length)
    (hl : 0 < ((WalshGeneratedPhysical.agenda bits).get j).level)
    (g : Fin (PhysicalWalshNode.groups (WalshGeneratedPhysical.W k) ((WalshGeneratedPhysical.agenda bits).get j)))
    (t : Fin ((WalshGeneratedPhysical.agenda bits).get j).suff)
    (L : IterationLayout (Coord k (WalshGeneratedPhysical.H k ((WalshGeneratedPhysical.agenda bits).get j))) n)
    (B : RectangleABI L (Fin (2 ^ k) → Record k) k ((WalshGeneratedPhysical.agenda bits).get j).level)
    (x : WalshPieceState (fun _ : Fin (2 ^ k) → Record k => k) (fun _ => n))
    (savedLive : ∀ i r, x i (L.saved r) = WalshGeneratedPhysical.stage bits i plan j.val
      (WalshGeneratedPhysical.ordinal hl g t r.1 r.2.1 r.2.2))
    (i : Fin (2 ^ k) → Record k) (imag : Bool) :
    readRows L.operand
      ((emitPredictor L B x).action i
        ((WithLp.equiv 2 (Fin n → ℂ)).symm (fun a => (WalshGeneratedPhysical.component imag (x i a) : ℂ))))
      (walshFilmPredictor (WalshGeneratedPhysical.projected bits i plan j hl g t imag)) := by
  apply emitPredictor_action
  intro r
  change (WalshGeneratedPhysical.component imag (x i (L.saved r)) : ℂ) = _
  rw [savedLive i r]
  exact congrArg (fun y : ℚ => (y : ℂ))
    (WalshGeneratedPhysical.projected_ordinal bits i plan j hl g t imag r.1 r.2.1 r.2.2).1.symm

#print axioms emitFilm_calls_cons
#print axioms emitSharedHorner_action
#print axioms emitIteration_action
#print axioms emitPredictor_action
#print axioms scheduledPredictor
#print axioms Pass.rounded

end SharedExecution
end
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
