/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshActualSolveRouting
import OAI.Computability.IntegerMultiplication.Code.FoldLeft

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.KernelPass

section
set_option linter.unusedSectionVars false
variable {A : Type} [Codec A] [Inhabited A]

abbrev ColumnSweepState (A : Type) := List (List A) × List (List A)

def columnSweepStep (s : ColumnSweepState A) : ColumnSweepState A :=
  (s.1.map List.tail, s.1.map (fun r => r.headD default) :: s.2)

theorem columnSweepStep_easy : Easy (columnSweepStep (A := A)) := by
  have pop : Easy (List.tail : List A → List A) := by
    suffices h : (List.tail : List A → List A) =
        (fun r => List.casesOn r [] (fun _ t => t)) from
      h ▸ Easy.listCase ([] : List A) (Easy.snd : Easy (fun p : A × List A => p.2))
    funext r
    cases r <;> rfl
  exact (Easy.fst.compose pop.mapping).pair
    (((Easy.fst.compose (Iter.leader (default : A)).mapping).pair Easy.snd).compose Easy.cons)

/-- Taking a genuine column moves every head once and adds two separators. -/
theorem columnSweepStep_size (s : ColumnSweepState A)
    (h : ∀ r ∈ s.1, r ≠ []) : size (columnSweepStep s) = size s + 2 := by
  have split (rows : List (List A)) (hr : ∀ r ∈ rows, r ≠ []) :
      size (rows.map List.tail) + size (rows.map fun r => r.headD (default : A)) =
        size rows + 1 := by
    induction rows with
    | nil => rfl
    | cons r rs ih =>
      have hn := hr r (by simp)
      have hi := ih (fun t ht => hr t (by simp [ht]))
      cases r with
      | nil => contradiction
      | cons x xs =>
        simp only [List.map_cons, List.tail_cons, List.headD_cons, size_cons]
        omega
  have hs := split s.1 h
  change size (s.1.map List.tail, s.1.map (fun r => r.headD default) :: s.2) = _
  rw [size_prod, size_prod s]
  change size (s.1.map List.tail) + size (_ :: _) + 1 = _
  rw [size_cons]
  rw [← Nat.add_assoc, ← Nat.add_assoc, hs]
  omega

def columnSweepRun : ℕ → ColumnSweepState A → ColumnSweepState A
  | 0, s => s
  | n + 1, s => columnSweepRun n (columnSweepStep s)

theorem columnSweepRun_step (n : ℕ) (s : ColumnSweepState A) :
    columnSweepRun (n + 1) s = columnSweepStep (columnSweepRun n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih (columnSweepStep s)

theorem columnSweepRun_bound (n m : ℕ) (s : ColumnSweepState A) (hn : n ≤ m)
    (hr : ∀ r ∈ s.1, r.length = m) :
    size (columnSweepRun n s) = size s + 2 * n ∧
    ∀ r ∈ (columnSweepRun n s).1, r.length = m - n := by
  induction n with
  | zero => simpa [columnSweepRun] using hr
  | succ n ih =>
    obtain ⟨hs, hrect⟩ := ih (by omega)
    rw [columnSweepRun_step, columnSweepStep_size _ (fun r hm => by
      have he := hrect r hm
      intro e
      rw [e, List.length_nil] at he
      omega)]
    refine ⟨by omega, ?_⟩
    intro r hm
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hm
    have he := hrect t ht
    rw [List.length_tail, he]
    omega

/-- Explicit ruler permits even an empty address bank, without any dummy addresses. -/
def columnSweep (p : Tally × List (List A)) : List (List A) :=
  (columnSweepRun p.1.length (p.2, [])).2.reverse

private theorem columnSweepRun_read {m : ℕ} (rows : List (List A))
    (hm : ∀ r ∈ rows, r.length = m) (out : List (List A)) :
    (columnSweepRun m (rows, out)).2.reverse = out.reverse ++
      List.ofFn (fun c : Fin m => rows.map (fun r => r.getD c.val default)) := by
  induction m generalizing rows out with
  | zero => simp [columnSweepRun]
  | succ m ih =>
    have ht : ∀ r ∈ rows.map List.tail, r.length = m := by
      intro r hr
      obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
      rw [List.length_tail, hm t ht, Nat.add_sub_cancel]
    rw [columnSweepRun, columnSweepStep, ih _ ht, List.ofFn_succ]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append, List.map_map,
      Function.comp_def, Fin.val_zero, Fin.val_succ]
    congr 2
    · apply List.map_congr_left
      intro r _
      cases r <;> rfl
    · apply congrArg List.ofFn
      funext c
      apply List.map_congr_left
      intro r _
      cases r <;> rfl

theorem columnSweep_eq_rectReblock (p : Tally × List (List A))
    (hr : ∀ r ∈ p.2, r.length = p.1.length) : columnSweep p = rectReblock p.1.length p.2 := by
  rw [rectReblock_eq_map _ hr]
  simpa [columnSweep] using columnSweepRun_read p.2 hr []

/-- One charged pass per degree. The state grows by only two separators per pass. -/
theorem columnSweep_task :
    let I := {p : Tally × List (List A) // ∀ r ∈ p.2, r.length = p.1.length}
    Task (fun p : I => 4 * (p.val.1.length + 1) * (size p.val + 1))
      (fun p => send p.val) (fun p => send (columnSweep p.val)) := by
  intro I
  let state (l : Tally) (p : I) : ColumnSweepState A :=
    columnSweepRun (p.val.1.length - l.length) (p.val.2, [])
  let valid (l : Tally) (p : I) := l.length ≤ p.val.1.length
  let cost (x : Unit) (l : Tally) (p : I) := size (x, state (x :: l) p)
  let f (q : Unit × ColumnSweepState A) := columnSweepStep q.2
  have fe : Easy f := Easy.snd.compose columnSweepStep_easy
  have step := (fe.on (fun q : {s : Unit × Tally × I // valid (s.1 :: s.2.1) s.2.2} =>
    (q.val.1, state (q.val.1 :: q.val.2.1) q.val.2.2)))
  have sweep := Task.sweep (p := fun (_ : I) (x : Unit) => send x)
    (w := fun l p => send (state l p)) (a := cost) (D := valid)
    (fun x l p h => by simpa [valid] using Nat.le_trans (Nat.le_succ l.length) h)
    (step.conform (fun _ => rfl) (fun _ => (send_prod _).symm) (fun q => by
      dsimp only [f, state]
      have h := q.property
      change q.val.2.1.length + 1 ≤ q.val.2.2.val.1.length at h
      rw [show q.val.2.2.val.1.length - q.val.2.1.length =
        (q.val.2.2.val.1.length - (q.val.1 :: q.val.2.1).length) + 1 by
          simp only [List.length_cons]; omega, columnSweepRun_step]))
  have prep : Easy (fun p : Tally × List (List A) => (p.1, (p.2, ([] : List (List A))))) := by
    fun_prop
  have finish : Easy (fun s : ColumnSweepState A => s.2.reverse) := Easy.snd.compose Easy.reverse
  have run := ((prep.on (fun p : I => p.val)).compose
    ((sweep.on (fun p : I => ⟨(p.val.1,p), Nat.le_refl _⟩)).conform
      (fun _ => rfl) (fun p => by simp [state, columnSweepRun, send_prod]) (fun _ => rfl))).compose
    (finish.on (fun p : I => state [] p))
  refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun p => by
    simp [state, columnSweep])).mono ?_
  intro p
  let cap := size p.val + 1
  have ht := size_tally p.val.1
  have hv := size_prod p.val
  have hu : size () = 1 := rfl
  have hstate (l : Tally) : size (state l p) ≤ cap := by
    have h := (columnSweepRun_bound (p.val.1.length - l.length) p.val.1.length
      (p.val.2, []) (Nat.sub_le ..) p.property).1
    rw [size_prod (p.val.2, ([] : List (List A)))] at h
    simp only [size_nil] at h
    have hh := Nat.sub_le p.val.1.length l.length
    change size (columnSweepRun _ _) ≤ size p.val + 1
    omega
  have hfold (l : Tally) : Task.foldCost (fun x xs => cost x xs p + (send x).count) l ≤
      l.length * (cap + 4) + 1 := by
    induction l with
    | nil => simp [Task.foldCost]
    | cons x xs ih =>
      cases x
      have hc := hstate (() :: xs)
      change cost () xs p + (send ()).count + 1 + Task.foldCost _ xs ≤ _
      rw [List.length_cons, Nat.add_mul, Nat.one_mul]
      change size ((), state (() :: xs) p) + (send ()).count + 1 + Task.foldCost (fun x ys => cost x ys p + (send x).count) xs ≤ _
      rw [size_prod]
      change size () + size (state (() :: xs) p) + 1 + size () + 1 + _ ≤ _
      omega
  change size p.val + Task.foldCost (fun x xs => cost x xs p + (send x).count) p.val.1 +
    size (state [] p) ≤ _
  have hcap : 2 ≤ cap := by dsimp [cap]; omega
  have hmul := Nat.mul_le_mul_left p.val.1.length (show cap + 4 ≤ 4 * cap by omega)
  have hf := hfold p.val.1
  have hs := hstate []
  change _ ≤ 4 * (p.val.1.length + 1) * cap
  rw [show 4 * (p.val.1.length + 1) * cap = p.val.1.length * (4 * cap) + 4 * cap by ring]
  omega

#print axioms columnSweep_eq_rectReblock
#print axioms columnSweep_task

end

/-- Route stored solver fractions with one pass per actual degree, not per address. -/
theorem walshActualSolveColumnRouting_bounded (part second : Bool) :
    let J := {p : WalshActualSolveJob // 0 < p.s.level ∧ p.N = laneCount p.a p.W p.s}
    let stage (p : J) := (tally (walshRepairChecks p.val.k), p.val.leg part second)
    let input (p : J) := (tally (walshRepairChecks p.val.k), p.val.output part)
    let route (p : J) := 4 * (walshRepairChecks p.val.k + 1) * (size (stage p) + 1)
    BoundedTask (fun p => size (input p) + route p)
      (fun p => max (size (input p) + size (input p)) (size (stage p) + route p))
      (fun p => send (input p)) (fun p => send (p.val.degreeRows part second)) := by
  intro J stage input route
  let select : List HermiteFraction × List HermiteFraction → List HermiteFraction :=
    if second then Prod.snd else Prod.fst
  have selectEasy : Easy select := by
    cases second
    · exact Easy.fst
    · exact Easy.snd
  have prep : Easy (fun q : Tally × List (List HermiteFraction × List HermiteFraction) =>
      (q.1, q.2.map select)) := Easy.fst.pair (Easy.snd.compose selectEasy.mapping)
  have rect (p : J) : ∀ row ∈ (stage p).2, row.length = (stage p).1.length := by
    intro row hr
    obtain ⟨out, hout, rfl⟩ := List.mem_map.mp hr
    obtain ⟨n, rfl⟩ := List.mem_ofFn.mp hout
    have h := walshActualSolver_shape part p.val.hw p.val.parent p.property.1 p.val.width
      p.val.x p.val.sign (Fin.cast p.property.2 n)
    rw [tally_length]
    cases second
    · exact h.1
    · exact h.2
  let lift (p : J) : {q : Tally × List (List HermiteFraction) //
      ∀ row ∈ q.2, row.length = q.1.length} := ⟨stage p, rect p⟩
  have pass := (BoundedTask.of_time ((columnSweep_task (A := HermiteFraction)).on lift)).conform
    (fun p => show 4 * ((stage p).1.length + 1) * (size (stage p) + 1) = route p by
      simp [stage, route, tally_length])
    (fun p => show size (stage p) + 4 * ((stage p).1.length + 1) * (size (stage p) + 1) =
        size (stage p) + route p by
      simp [stage, route, tally_length])
    (fun _ => rfl)
    (fun p => by
      change send (columnSweep (stage p)) = send (p.val.degreeRows part second)
      rw [columnSweep_eq_rectReblock _ (rect p)]
      have hr := rect p
      change ∀ row ∈ (stage p).2, row.length = (tally (walshRepairChecks p.val.k)).length at hr
      rw [tally_length] at hr
      change send (rectReblock (tally (walshRepairChecks p.val.k)).length (stage p).2) = _
      rw [tally_length, rectReblock_eq_map _ hr]
      apply congrArg send
      apply congrArg List.ofFn
      funext i
      change ((p.val.output part).map select).map (fun row => row.getD i.val default) = _
      rw [List.map_map]
      apply List.map_congr_left
      intro out hout
      have hm := hr (select out) (List.mem_map.mpr ⟨out, hout, rfl⟩)
      have hi : i.val < (select out).length := hm.symm ▸ i.isLt
      have hsel : select out = (if second then out.2 else out.1) := by cases second <;> rfl
      simp only [Function.comp_apply, walshInverseSolverPick, ← hsel]
      change (select out).getD i.val default = (select out).getD i.val hermiteFractionZero
      simp [hi])
  exact (BoundedTask.of_time (prep.on input)).compose pass

private theorem sweep_pow_clog_le {x : ℕ} (hx : 0 < x) : 2 ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases h : x = 1
  · subst x; decide
  have hx' : 1 < x := by omega
  have hp := Nat.clog_pos (by decide : 1 < 2) hx'
  have hl := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hx'
  calc
    2 ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x - 1 + 1) := by congr 1; omega
    _ ≤ 2 * x := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ hl.le

/-- A uniform (deliberately loose) polynomial cap on the number of sweeps. -/
theorem walshRepairChecks_le_columnPolynomial (k : ℕ) :
    walshRepairChecks k ≤ (2 * (k + 2)) ^ 48 := by
  let x := Nat.clog 2 (2 + k)
  let v := Nat.clog 2 x
  let e := walshQueryExponent k
  have hx : 0 < x := Nat.clog_pos (by decide) (by omega)
  have he : 0 < e := Nat.two_pow_pos _
  have hpow : e ^ 2 ≤ 2 * x := by
    change (2 ^ (2 * v / 5)) ^ 2 ≤ _
    rw [← pow_mul]
    exact (Nat.pow_le_pow_right (by decide) (show (2 * v / 5) * 2 ≤ v by omega)).trans
      (sweep_pow_clog_le hx)
  have hd : walshShiftDegree k = e + 1 := walshQueryCount_clog k
  have hs : walshShiftDegree k * (6 * walshShiftDegree k) ≤ x * 48 := by
    calc
      _ ≤ 6 * (2 * e) ^ 2 := by
        rw [hd, Nat.mul_left_comm (e + 1) 6, ← pow_two]
        exact Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2)
      _ = 24 * e ^ 2 := by ring
      _ ≤ 24 * (2 * x) := Nat.mul_le_mul_left _ hpow
      _ = x * 48 := by ring
  unfold walshRepairChecks
  apply (Nat.div_le_self ..).trans
  unfold walshShiftCount walshShiftMoment
  rw [← pow_mul]
  calc
    _ ≤ 2 ^ (x * 48) := Nat.pow_le_pow_right (by decide) hs
    _ = (2 ^ x) ^ 48 := by rw [pow_mul]
    _ ≤ _ := Nat.pow_le_pow_left (by simpa [x, Nat.add_comm] using
        (sweep_pow_clog_le (x := 2 + k) (by omega))) _

#print axioms walshRepairChecks_le_columnPolynomial
#print axioms walshActualSolveColumnRouting_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
