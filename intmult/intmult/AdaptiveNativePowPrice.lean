/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveFragment

/-! # Standalone extraction: output-linear pow2 tally (§9b cluster)

Verbatim (modulo namespace/header) extraction of the deepest passing
pow2/prefix-doubling cluster from
`build/completion-proof/native-control-a8198fdf.partial.diff`
(`§9b` hunk, `dblTally` .. `pow2TallyOf_linear_bounded`), placed
*after* the current `AdaptiveNativeLiveFragment` (which has
`genCtl_bounded` with the old `tallyPow_bounded` leaves, `tallyPow_eq`,
`tallyPow`, `size_tally`, `size_pos`, `size_append_right`, `Task`,
`Computes`, `send`, `tally` all in scope via its opens). Names are
mirrored in a fresh namespace so the owner's worktree is untouched;
integration = drop the namespace prefix / inline after
`genCtl_conforms` in the owner file.

Additional glue proved here (no multiplication leaf used):
* `tallyPow_bounded_linear`: `tallyPow` realized at the linear
  `pow2Time` budget, via `pow2TallyOf_eq_tallyPow` conformance.
-/

namespace AdaptiveTape.NativePowPrice

open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Loom
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space

noncomputable section

/-! ## §9b. Linear-volume producers for `P` and `w`

The §9a generation priced `tallyPow`/`tallyMul`/`roomTally` as
polynomials in the materialized tallies. Here the two exponential
producers are replaced by staged-fill constructions whose budgets
are linear in input+output sizes:

* `pow2TallyOf s`: `2^len` tally by repeated doubling (`dbl t = t ++ t`,
  cost `2·size t` exactly, via `Computes.append` after clone). Fold
  cost `≤ 16·size(output)`; total time `≤ 24·(size out + size in + 1)`.
  Agrees with `tallyPow` on `tally k` (`pow2TallyOf_tally`).
* `roomTally` stays (its fold charges are already output-linear:
  each `tallyMul` step cost is dominated by the running product). -/

/-- One doubling of a tally bank: append the bank to itself. -/
def dblTally (t : Tally) : Tally := t ++ t

theorem dblTally_size (t : Tally) : size (dblTally t) + 1 = size t + size t :=
  size_append_right t t

/-- Exact cost of one doubling: clone (`size t`) then append (`size t`). -/
theorem dblTally_computes : Computes (fun t : Tally => size t + size t) dblTally := by
  have hclone : Computes (fun t : Tally => size t) (fun t => (t, t)) := Easy.clone
  have happ : Computes (fun x : Tally × Tally => size x.1) (fun x => x.1 ++ x.2) :=
    Computes.append
  exact (happ.comp hclone).mono (fun t => by simp)

/-- The power-of-two tally of `s.length`, by staged doublings. -/
def pow2TallyOf (s : Tally) : Tally := s.foldl (fun acc _ => dblTally acc) (tally 1)

theorem pow2TallyOf_cons (x : Unit) (l : List Unit) :
    pow2TallyOf (x :: l) = dblTally (pow2TallyOf l) := by
  have h : ∀ (t : List Unit) (a : Tally),
      t.foldl (fun acc _ => dblTally acc) (dblTally a) =
        dblTally (t.foldl (fun acc _ => dblTally acc) a) := by
    intro t
    induction t with
    | nil => intro a; simp
    | cons y t ih => intro a; simp only [List.foldl_cons]; exact ih _
  unfold pow2TallyOf
  simp only [List.foldl_cons]
  exact h l (tally 1)

theorem pow2TallyOf_pos (s : Tally) : 0 < (pow2TallyOf s).length := by
  induction s with
  | nil => simp [pow2TallyOf]
  | cons x s ih => rw [pow2TallyOf_cons]; simp [dblTally]; omega

theorem foldl_dblTally_length (l : List Unit) (acc : Tally) :
    (l.foldl (fun a _ => dblTally a) acc).length = acc.length * 2 ^ l.length := by
  induction l generalizing acc with
  | nil => simp
  | cons x l ih =>
    simp only [List.foldl_cons]
    rw [ih]
    simp [dblTally]
    ring

theorem pow2TallyOf_length (s : Tally) : (pow2TallyOf s).length = 2 ^ s.length := by
  unfold pow2TallyOf
  rw [foldl_dblTally_length]
  simp

/-- The staged-fill producer agrees with `tallyPow` on tally inputs. -/
theorem pow2TallyOf_tally (k : ℕ) : pow2TallyOf (tally k) = tally (2 ^ k) := by
  have hlen : (pow2TallyOf (tally k)).length = 2 ^ k := by
    rw [pow2TallyOf_length]; simp
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi1 hi2
    simp only [hlen] at hi1
    simp [tally]

/-- Tallies are determines by length (entries are `()`). -/
theorem tally_ext_length {a b : Tally} (h : a.length = b.length) : a = b := by
  apply List.ext_getElem
  · exact h
  · intro i _ _; rfl

/-- The staged-fill producer equals `tallyPow` on every tally. -/
theorem pow2TallyOf_eq_tallyPow (t : Tally) : pow2TallyOf t = tallyPow t := by
  have ht : t = tally t.length := tally_ext_length (by simp)
  have h1 : tallyPow t = tally (2 ^ t.length) := by
    conv_lhs => rw [ht]
    exact tallyPow_eq t.length
  have h2 : pow2TallyOf t = tally (2 ^ t.length) := by
    conv_lhs => rw [ht]
    exact pow2TallyOf_tally t.length
  rw [h2, h1]

/-- **Output size of the producer**: `size = 2·2^len + 1`, i.e. linear
in the produced tally length. -/
theorem pow2TallyOf_size (s : Tally) : size (pow2TallyOf s) = 2 * 2 ^ s.length + 1 := by
  rw [size_tally, pow2TallyOf_length]

/-- Exact per-step fold cost. -/
def pow2Step (x : Unit) (ts : Tally) : ℕ :=
  size (x, pow2TallyOf ts) + (size (pow2TallyOf ts) + size (pow2TallyOf ts)) +
    (send x).count

theorem pow2Step_eq (x : Unit) (ts : Tally) :
    pow2Step x ts = 3 * size (pow2TallyOf ts) + 3 := by
  have hsc : (send x).count = 1 := rfl
  have hsx : size x = 1 := rfl
  unfold pow2Step
  rw [size_prod, hsc, hsx]
  simp only []
  omega

/-- **Fold cost is linear in the output size** (geometric bank growth:
each step charges the current bank, banks double). -/
theorem foldCost_pow2_le (s : Tally) :
    Task.foldCost pow2Step s ≤ 16 * size (pow2TallyOf s) := by
  induction s with
  | nil =>
    have h1 : size (tally 1 : Tally) = 3 := by rw [size_tally]; simp
    show Task.foldCost pow2Step ([] : Tally) ≤ _
    simp only [Task.foldCost, pow2TallyOf, List.foldl_nil, h1]
    omega
  | cons x s ih =>
    have hds := dblTally_size (pow2TallyOf s)
    have hge : 3 ≤ size (pow2TallyOf s) := by
      rw [size_tally]
      have := pow2TallyOf_pos s
      omega
    have hstep : Task.foldCost pow2Step (x :: s)
        = pow2Step x s + 1 + Task.foldCost pow2Step s := rfl
    rw [pow2TallyOf_cons, hstep, pow2Step_eq]
    omega

/-- Total time budget of the doubling fold. -/
def pow2Time (s : Tally) : ℕ :=
  Task.foldCost pow2Step s + (size s + (send (tally 1)).count)

/-- **The doubling fold as a priced task** (step: `dblTally` on the
bank branch, via the pair computation; mirror of `roomTally_bounded`). -/
theorem pow2TallyOf_task : Task pow2Time send (fun s => send (pow2TallyOf s)) := by
  let ans (l : Tally) (_ : Unit) := send (pow2TallyOf l)
  let side (_ : Unit) := send (tally 1)
  let D (_ : Tally) (_ : Unit) := True
  have hstep : Task (fun i : {s : Unit × Tally × Unit // D (s.1 :: s.2.1) s.2.2} =>
        size (i.val.1, pow2TallyOf i.val.2.1) +
          (size (pow2TallyOf i.val.2.1) + size (pow2TallyOf i.val.2.1)))
      (fun i => .fork (send i.val.1) (ans i.val.2.1 i.val.2.2))
      (fun i => ans (i.val.1 :: i.val.2.1) i.val.2.2) := by
    have hdbl2 : Computes (fun p : Unit × Tally =>
        size p + (size p.2 + size p.2)) (fun p : Unit × Tally => dblTally p.2) := by
      have h1 : Computes (fun p : Unit × Tally => size p) Prod.snd := Easy.snd
      have h2 := dblTally_computes.comp h1
      exact h2.mono (fun p => by simp)
    have h := hdbl2.on (fun i : {s : Unit × Tally × Unit // D (s.1 :: s.2.1) s.2.2} =>
      (i.val.1, pow2TallyOf i.val.2.1))
    refine h.conform (fun i => by simp) (fun i => ?_) (fun i => ?_)
    · obtain ⟨⟨x, ts, _⟩, _⟩ := i
      simp [ans, send_prod]
    · obtain ⟨⟨x, ts, _⟩, _⟩ := i
      simp [ans, pow2TallyOf_cons]
  have hfold := Task.foldRight (p := fun _ : Unit => (send : Unit → Tree)) (f := ans)
    (seed := side) (b := fun _ : Unit => 0)
    (a := fun x ts _ => size (x, pow2TallyOf ts) +
      (size (pow2TallyOf ts) + size (pow2TallyOf ts))) (D := D)
    (fun _ _ _ _ => trivial) Task.self hstep
  have h := hfold.on (fun s : Tally => (⟨(s, ()), trivial⟩ : {s : Tally × Unit // D s.1 s.2}))
  have h' : Task (fun s : Tally => 0 +
      Task.foldCost (fun x ts => (size (x, pow2TallyOf ts) +
        (size (pow2TallyOf ts) + size (pow2TallyOf ts))) + (send x).count) s)
      (fun s => .fork (send s) (send (tally 1)))
      (fun s => send (pow2TallyOf s)) := by
    refine h.conform (fun _ => rfl) (fun s => ?_) (fun _ => rfl)
    simp [Task.forest_send, side]
  have hsupply := Task.supply (send (tally 1)) (fun s : Tally => send s)
  have hexch := Task.exchange (fun _ : List Unit => send (tally 1)) (fun s : Tally => send s)
  have hcomp := (hsupply.compose hexch).compose h'
  refine hcomp.mono (fun s => ?_)
  have hsz : (send s).count = size s := rfl
  have hseed : (send (tally 1)).count = 3 := by decide
  have hfc_eq : Task.foldCost (fun x ts => (size (x, pow2TallyOf ts) +
        (size (pow2TallyOf ts) + size (pow2TallyOf ts))) + (send x).count) s
      = Task.foldCost pow2Step s := rfl
  show _ ≤ pow2Time s
  rw [hfc_eq]
  unfold pow2Time
  simp only [hsz, hseed]
  omega

/-- **Linear time rate for the power-of-two producer.**
`pow2Time s ≤ 24·(size(output) + size(input) + 1)`. -/
theorem pow2Time_le (s : Tally) :
    pow2Time s ≤ 24 * (size (pow2TallyOf s) + size s + 1) := by
  unfold pow2Time
  have hfc := foldCost_pow2_le s
  have hseed : (send (tally 1)).count = 3 := by decide
  rw [hseed]
  have hpos := size_pos s
  omega

/-- **First checked linear-volume control producer.**
`pow2TallyOf` is realized with time `pow2Time` (≤ 24·(out+in+1)) and
space `count + time` (≤ 25·(out+in+1)); output size `2·2^len+1`. -/
theorem pow2TallyOf_linear_bounded :
    BoundedTask pow2Time (fun s => (send s).count + pow2Time s) send
      (fun s => send (pow2TallyOf s)) ∧
    (∀ s, pow2Time s ≤ 24 * (size (pow2TallyOf s) + size s + 1)) ∧
    (∀ s, (send s).count + pow2Time s ≤ 25 * (size (pow2TallyOf s) + size s + 1)) := by
  refine ⟨BoundedTask.of_time pow2TallyOf_task, pow2Time_le, fun s => ?_⟩
  have h1 := pow2Time_le s
  have h2 : (send s).count = size s := rfl
  have hpos := size_pos s
  omega

/-- Glue: the original `tallyPow` leaf at the *output-linear* budget.
This is exactly the `hpow` replacement the diff's `genCtl_bounded`
hunk needs (no `tallyMul` involved for this leaf). -/
theorem tallyPow_bounded_linear :
    ∃ t r, BoundedTask t r send (fun k : Tally => send (tallyPow k)) :=
  ⟨pow2Time, fun s => (send s).count + pow2Time s,
    (BoundedTask.of_time pow2TallyOf_task).conform (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun k => by rw [pow2TallyOf_eq_tallyPow])⟩

/-- Pointwise linear rate for the `tallyPow` leaf itself. -/
theorem tallyPow_linear_rate (k : Tally) :
    pow2Time k ≤ 24 * (size (tallyPow k) + size k + 1) ∧
    (send k).count + pow2Time k ≤ 25 * (size (tallyPow k) + size k + 1) := by
  obtain ⟨_, h1, h2⟩ := pow2TallyOf_linear_bounded
  rw [← pow2TallyOf_eq_tallyPow]
  exact ⟨h1 k, h2 k⟩

end

#print axioms pow2TallyOf_linear_bounded
#print axioms pow2Time_le
#print axioms pow2TallyOf_eq_tallyPow
#print axioms tallyPow_bounded_linear
#print axioms tallyPow_linear_rate

end AdaptiveTape.NativePowPrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
