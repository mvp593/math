/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotCompile

/-! Explicit stroke fan: for a full nodup axis list `L`, pivot `b`, and
`u` vanishing at `b`, the flatMap of
`[across a, feed b a (u a), across a]` (empty at `a = b`) realizes
`Compiles.left (fun x => x + x b • u)`. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeFan
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot
noncomputable section
variable {p k n m : ℕ}

def fanBlock (b : Axis p k) (u : Reserve p k n) (a : Axis p k) : List (Gate p k n m) :=
  if a = b then [] else [.across a, .feed b a (u a), .across a]

def fan (L : List (Axis p k)) (b : Axis p k) (u : Reserve p k n) : List (Gate p k n m) :=
  L.flatMap (fanBlock b u)

theorem fanBlock_run (b a : Axis p k) (u : Reserve p k n) (x : Addr p k n m) :
    Gate.run (fanBlock b u a) x =
      ((fun t => x.1 t + (if t = a ∧ a ≠ b then u a * x.1 b else 0)), x.2.1, x.2.2) := by
  by_cases h : a = b
  · subst h; simp [fanBlock, Gate.run]
  · refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext t; by_cases ht : t = a <;> by_cases htb : t = b <;>
        simp [fanBlock, h, ht, htb, Ne.symm h, Gate.run, Gate.step, spike, Function.update]
    · funext j; simp [fanBlock, h, Gate.run, Gate.step, spike, Function.update]
    · funext t; by_cases ht : t = a <;> by_cases htb : t = b <;>
        simp [fanBlock, h, ht, htb, Ne.symm h, Gate.run, Gate.step, spike, Function.update]

theorem fan_run_partial (L : List (Axis p k)) (hnd : L.Nodup)
    (b : Axis p k) (u : Reserve p k n) (x : Addr p k n m) :
    Gate.run (fan L b u) x =
      ((fun t => x.1 t + (if t ∈ L ∧ t ≠ b then u t * x.1 b else 0)), x.2.1, x.2.2) := by
  induction L generalizing x with
  | nil => simp [fan, Gate.run]
  | cons a L ih =>
    rw [List.nodup_cons] at hnd
    have hih := ih hnd.2 (Gate.run (fanBlock b u a) x)
    have hfan : fan (m := m) (a :: L) b u = fanBlock (m := m) b u a ++ fan (m := m) L b u := rfl
    rw [hfan, Gate.run_append, hih, fanBlock_run]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext t
    · by_cases ht : t = a
      · subst ht; simp [hnd.1]
      · by_cases htb : t = b
        · subst htb; simp [ht]
        · by_cases htL : t ∈ L <;> simp [ht, htb, htL, show ¬(b = a ∧ a ≠ b) from fun h => h.2 h.1.symm]
    · rfl
    · rfl

theorem fan_length_le (L : List (Axis p k)) (b : Axis p k) (u : Reserve p k n) :
    (fan (m := m) L b u).length ≤ 3 * L.length := by
  induction L with
  | nil => simp [fan]
  | cons a L ih =>
    have hb : (fanBlock (m := m) b u a).length ≤ 3 := by
      by_cases h : a = b <;> simp [fanBlock, h]
    have hfan : fan (m := m) (a :: L) b u = fanBlock (m := m) b u a ++ fan (m := m) L b u := rfl
    rw [hfan, List.length_append, List.length_cons]
    omega

theorem fanBlock_trace_length_le (b a : Axis p k) (u : Reserve p k n) :
    (Gate.trace (fanBlock (m := m) b u a)).length ≤ 2 := by
  by_cases h : a = b <;> simp [fanBlock, h, Gate.trace, Gate.calls]

theorem fan_trace_length_le (L : List (Axis p k)) (b : Axis p k) (u : Reserve p k n) :
    (Gate.trace (fan (m := m) L b u)).length ≤ 2 * L.length := by
  induction L with
  | nil => simp [fan, Gate.trace]
  | cons a L ih =>
    have hb := fanBlock_trace_length_le (m := m) b a u
    have hfan : fan (m := m) (a :: L) b u = fanBlock (m := m) b u a ++ fan (m := m) L b u := rfl
    rw [hfan, Gate.trace_append, List.length_append, List.length_cons]
    omega

theorem fan_card_length (L : List (Axis p k)) (hnd : L.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ L) :
    L.length = Fintype.card (Axis p k) := by
  have hset : L.toFinset = Finset.univ := by
    ext a; simp [hfull a]
  rw [← List.toFinset_card_of_nodup hnd, hset, Finset.card_univ]

theorem fan_run (L : List (Axis p k)) (hnd : L.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ L) (b : Axis p k) (u : Reserve p k n) (hu : u b = 0)
    (x : Addr p k n m) :
    Gate.run (fan (m := m) L b u) x = Compiles.left (m := m) (fun y : Reserve p k n => y + (y b) • u) x := by
  rw [fan_run_partial L hnd b u x]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext t
  · by_cases ht : t = b
    · subst ht; simp [hu, Compiles.left]
    · simp [hfull t, ht, Compiles.left, mul_comm, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rfl
  · rfl

theorem fan_compiles (L : List (Axis p k)) (hnd : L.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ L) (b : Axis p k) (u : Reserve p k n) (hu : u b = 0) :
    Compiles (Compiles.left (m := m) (fun x : Reserve p k n => x + (x b) • u)) (2 * Fintype.card (Axis p k)) := by
  have hlen := fan_card_length L hnd hfull
  refine ⟨fan (m := m) L b u, funext fun x => fan_run L hnd hfull b u hu x, ?_⟩
  have h := fan_trace_length_le (m := m) L b u
  omega

theorem fan_length_card_le (L : List (Axis p k)) (hnd : L.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ L) (b : Axis p k) (u : Reserve p k n) :
    (fan (m := m) L b u).length ≤ 3 * Fintype.card (Axis p k) := by
  have hlen := fan_card_length L hnd hfull
  have h := fan_length_le (m := m) L b u
  omega

theorem fan_trace_card_le (L : List (Axis p k)) (hnd : L.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ L) (b : Axis p k) (u : Reserve p k n) :
    (Gate.trace (fan (m := m) L b u)).length ≤ 2 * Fintype.card (Axis p k) := by
  have hlen := fan_card_length L hnd hfull
  have h := fan_trace_length_le (m := m) L b u
  omega

#print axioms fan_run
#print axioms fan_compiles
#print axioms fan_length_card_le
#print axioms fan_trace_card_le
end
end AdaptiveTape.NativeSite.AstraMint.StrokeFan
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
