/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotCompile

/-! Explicit stroke gather for a linear functional on a reserve. -/
namespace AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.AstraPivot
noncomputable section
set_option maxHeartbeats 1400000
variable {p k n m : ℕ}

namespace StrokeGather

/-- One reserve step `y ↦ y + (φ (spike a) * y a) • spike b`. -/
def stepA (b : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (a : Axis p k) :
    Reserve p k n → Reserve p k n :=
  fun y => y + (φ (spike a) * y a) • spike b

/-- Per source `a ≠ b`, the three gates realising `addSlot a b (φ (spike a))`
    on the chosen bank; for `a = b` the empty stroke.  `side` chooses the
    reserve bank (`false` = left, `true` = right, cf. `Compiles.left/right`). -/
def stroke (side : Bool) (b : Axis p k) (a : Axis p k) (c : ZMod n) :
    List (Gate p k n m) :=
  match side with
  | false => if a = b then [] else [.across b, .feed a b c, .across b]
  | true => if a = b then [] else [.across a, .feed a b c, .across a]

/-- The explicit gather list: flatMap off `b` over `L`. -/
def gather (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (L : List (Axis p k)) :
    List (Gate p k n m) :=
  L.flatMap (fun a => stroke side b a (φ (spike a)))

/-- Target reserve map `x ↦ x + φ x • spike b`. -/
def target (b : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n) :
    Reserve p k n → Reserve p k n :=
  fun x => x + φ x • spike b

/-- Target address map on the chosen side. -/
def targetAddr (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) : Addr p k n m → Addr p k n m :=
  match side with
  | false => Compiles.left (target b φ)
  | true => Compiles.right (target b φ)

/-- Intermediate reserve state after processing the prefix list `s`, in flatMap
    (list) order: first the `a`-step, then the rest `s`. -/
def accum (b : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n) :
    List (Axis p k) → Reserve p k n → Reserve p k n
  | [] => id
  | a :: s => accum b φ s ∘ stepA b φ a

/-- `accum` only ever changes the `b`-coordinate. -/
theorem accum_apply_of_ne (b : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n)
    (s : List (Axis p k)) (x : Reserve p k n) {i : Axis p k} (hi : i ≠ b) :
    accum b φ s x i = x i := by
  induction s generalizing x with
  | nil => rfl
  | cons a s ih =>
    have h1 : stepA b φ a x i = x i := by simp [stepA, spike, hi]
    show accum b φ s (stepA b φ a x) i = x i
    rw [ih, h1]

/-- Closed form of `accum`: `x + (list sum over s) • spike b`. -/
theorem accum_eq_list_sum (b : Axis p k) (φ : Reserve p k n →ₗ[ZMod n] ZMod n)
    (hφ : φ (spike b) = 0) (s : List (Axis p k)) (x : Reserve p k n) :
    accum b φ s x = x + ((s.map (fun a => φ (spike a) * x a)).sum) • spike b := by
  induction s generalizing x with
  | nil => simp [accum]
  | cons a s ih =>
    have hfun : (fun j => φ (spike j) * stepA b φ a x j) = (fun j => φ (spike j) * x j) := by
      funext j
      by_cases hj : j = b
      · subst hj; rw [hφ]; simp
      · have : stepA b φ a x j = x j := by simp [stepA, spike, hj]
        rw [this]
    have hstep : stepA b φ a x = x + (φ (spike a) * x a) • spike b := rfl
    show accum b φ s (stepA b φ a x) = _
    rw [ih, hfun, hstep]
    simp only [List.map_cons, List.sum_cons, add_smul]
    abel

/-- One stroke on the left bank realises `addSlot a b c`. -/
theorem stroke_run_false (b a : Axis p k) (c : ZMod n) (h : a ≠ b) (x : Addr p k n m) :
    Gate.run (stroke (m := m) false b a c) x = Compiles.left (addSlot a b c) x := by
  have hseq : stroke (m := m) false b a c =
      ([.across b, .feed a b c, .across b] : List (Gate p k n m)) := by simp [stroke, h]
  rw [hseq]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> funext t <;> by_cases e : t = b <;>
    simp [Gate.run, Gate.step, addSlot, Compiles.left, spike, e, h]

/-- One stroke on the right bank realises `addSlot a b c`. -/
theorem stroke_run_true (b a : Axis p k) (c : ZMod n) (h : a ≠ b) (x : Addr p k n m) :
    Gate.run (stroke (m := m) true b a c) x = Compiles.right (addSlot a b c) x := by
  have hseq : stroke (m := m) true b a c =
      ([.across a, .feed a b c, .across a] : List (Gate p k n m)) := by simp [stroke, h]
  rw [hseq]
  refine Prod.ext ?_ (Prod.ext rfl ?_) <;> funext t <;> by_cases e : t = a <;>
    simp [Gate.run, Gate.step, addSlot, Compiles.right, spike, e, h]

theorem stroke_run (side : Bool) (b a : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (hφ : φ (spike b) = 0) (x : Addr p k n m) :
    Gate.run (stroke (m := m) side b a (φ (spike a))) x =
      (match side with
       | false => Compiles.left (stepA b φ a)
       | true => Compiles.right (stepA b φ a)) x := by
  by_cases h : a = b
  · subst h; rw [hφ]
    cases side with
    | false => simp [stroke, Compiles.left, stepA, Gate.run, hφ]
    | true => simp [stroke, Compiles.right, stepA, Gate.run, hφ]
  · cases side with
    | false => exact stroke_run_false b a (φ (spike a)) h x
    | true => exact stroke_run_true b a (φ (spike a)) h x

theorem stroke_trace_length_le (side : Bool) (b a : Axis p k) (c : ZMod n) :
    (Gate.trace (stroke (m := m) side b a c)).length ≤ 2 := by
  cases side with
  | false => by_cases h : a = b <;> simp [stroke, h, Gate.trace, Gate.calls]
  | true => by_cases h : a = b <;> simp [stroke, h, Gate.trace, Gate.calls]

/-- Gate-run of the gather list equals the `accum` map on the chosen side. -/
theorem gather_run_accum (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (hφ : φ (spike b) = 0)
    (L : List (Axis p k)) (x : Addr p k n m) :
    Gate.run (gather (m := m) side b φ L) x =
      (match side with
       | false => Compiles.left (accum b φ L)
       | true => Compiles.right (accum b φ L)) x := by
  induction L generalizing x with
  | nil => cases side <;> simp [gather, accum, Compiles.left, Compiles.right, Gate.run]
  | cons a s ih =>
    have hfirst : Gate.run (gather (m := m) side b φ (a :: s)) x =
        Gate.run (gather (m := m) side b φ s)
          (Gate.run (stroke (m := m) side b a (φ (spike a))) x) := by
      simp [gather, List.flatMap_cons, Gate.run_append]
    rw [hfirst, stroke_run side b a φ hφ x, ih]
    cases side with
    | false => rfl
    | true => rfl

/-- List sum over a nodup list equals the finset sum over its `toFinset`. -/
theorem list_sum_eq_toFinset_sum {ι : Type} [DecidableEq ι] (f : ι → ZMod n)
    (L : List ι) (hL : L.Nodup) :
    (L.map f).sum = ∑ a ∈ L.toFinset, f a := by
  induction L with
  | nil => simp
  | cons a s ih =>
    rw [List.nodup_cons] at hL
    have hnot : a ∉ s.toFinset := by rw [List.mem_toFinset]; exact hL.1
    simp only [List.map_cons, List.sum_cons]
    rw [ih hL.2, List.toFinset_cons, Finset.sum_insert hnot]

/-- For a nodup full list, `accum` is the target map. -/
theorem accum_eq_target_of_full (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (hφ : φ (spike b) = 0)
    {L : List (Axis p k)} (hL_nodup : L.Nodup) (hL_full : ∀ a : Axis p k, a ∈ L)
    (x : Reserve p k n) :
    accum b φ L x = target b φ x := by
  classical
  rw [accum_eq_list_sum b φ hφ L x]
  have hdecomp : (∑ a, x a • spike a : Reserve p k n) = x := by
    funext i; simp [Finset.sum_apply, spike]
  have hφx : φ x = ∑ a, φ (spike a) * x a := by
    have hw := congrArg φ hdecomp
    rw [map_sum] at hw
    simp only [map_smul, smul_eq_mul] at hw
    rw [← hw]
    apply Finset.sum_congr rfl
    intro a _; rw [mul_comm]
  have htoFinset : L.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro a; rw [List.mem_toFinset]; exact hL_full a
  have hsum : (L.map (fun a => φ (spike a) * x a)).sum = ∑ a, φ (spike a) * x a := by
    rw [list_sum_eq_toFinset_sum _ L hL_nodup, htoFinset]
  simp [target, hsum, hφx]

/-- Gate-run equality for a full list, both sides. -/
theorem gather_run (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (hφ : φ (spike b) = 0)
    {L : List (Axis p k)} (hL_nodup : L.Nodup) (hL_full : ∀ a : Axis p k, a ∈ L)
    (x : Addr p k n m) :
    Gate.run (gather (m := m) side b φ L) x = targetAddr side b φ x := by
  rw [gather_run_accum side b φ hφ L x]
  cases side with
  | false =>
    show Compiles.left (accum b φ L) x = Compiles.left (target b φ) x
    simp only [Compiles.left]
    rw [accum_eq_target_of_full b φ hφ hL_nodup hL_full x.1]
  | true =>
    show Compiles.right (accum b φ L) x = Compiles.right (target b φ) x
    simp only [Compiles.right]
    rw [accum_eq_target_of_full b φ hφ hL_nodup hL_full x.2.2]

/-- Trace length `≤ 2 * L.length` for any list `L`. -/
theorem gather_trace_length_le (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (L : List (Axis p k)) :
    (Gate.trace (gather (m := m) side b φ L)).length ≤ 2 * L.length := by
  induction L with
  | nil => simp [gather, Gate.trace]
  | cons a s ih =>
    have h1 : (Gate.trace (stroke (m := m) side b a (φ (spike a)))).length ≤ 2 :=
      stroke_trace_length_le side b a _
    have htrace : Gate.trace (gather (m := m) side b φ (a :: s)) =
        Gate.trace (stroke (m := m) side b a (φ (spike a))) ++ Gate.trace (gather (m := m) side b φ s) := by
      simp [gather, List.flatMap_cons, Gate.trace_append]
    rw [htrace, List.length_append, List.length_cons]
    omega

/-- Trace length `≤ 3 * Fintype.card (Axis p k)` for a nodup full list. -/
theorem gather_trace_length_le_card (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n)
    {L : List (Axis p k)} (hL_nodup : L.Nodup) (hL_full : ∀ a : Axis p k, a ∈ L) :
    (Gate.trace (gather (m := m) side b φ L)).length ≤ 3 * Fintype.card (Axis p k) := by
  have hlen : L.length ≤ Fintype.card (Axis p k) := by
    have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nodup
    have h2 : L.toFinset.card ≤ Finset.univ.card := Finset.card_le_univ _
    rw [Finset.card_univ] at h2
    omega
  have h3 := gather_trace_length_le (m := m) side b φ L
  have h4 : 2 * L.length ≤ 3 * Fintype.card (Axis p k) := by omega
  omega

/-- The gather list compiles to the target map on the chosen side
    (`false` = `Compiles.left`, `true` = `Compiles.right`) within trace `≤ 2 * L.length`. -/
theorem gather_compiles (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (hφ : φ (spike b) = 0)
    {L : List (Axis p k)} (hL_nodup : L.Nodup) (hL_full : ∀ a : Axis p k, a ∈ L) :
    Compiles (m := m) (targetAddr side b φ) (2 * L.length) := by
  refine ⟨gather (m := m) side b φ L, ?_, gather_trace_length_le (m := m) side b φ L⟩
  funext x
  exact gather_run side b φ hφ hL_nodup hL_full x

/-- The gather list compiles within trace `≤ 3 * Fintype.card (Axis p k)` for full lists. -/
theorem gather_compiles_card (side : Bool) (b : Axis p k)
    (φ : Reserve p k n →ₗ[ZMod n] ZMod n) (hφ : φ (spike b) = 0)
    {L : List (Axis p k)} (hL_nodup : L.Nodup) (hL_full : ∀ a : Axis p k, a ∈ L) :
    Compiles (m := m) (targetAddr side b φ) (3 * Fintype.card (Axis p k)) :=
  (gather_compiles (m := m) side b φ hφ hL_nodup hL_full).weaken
    (by
      have hlen : L.length ≤ Fintype.card (Axis p k) := by
        have h1 : L.toFinset.card = L.length := List.toFinset_card_of_nodup hL_nodup
        have h2 : L.toFinset.card ≤ Finset.univ.card := Finset.card_le_univ _
        rw [Finset.card_univ] at h2; omega
      omega)

#print axioms gather_run
#print axioms gather_trace_length_le
#print axioms gather_trace_length_le_card
#print axioms gather_compiles
#print axioms gather_compiles_card
end StrokeGather
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
