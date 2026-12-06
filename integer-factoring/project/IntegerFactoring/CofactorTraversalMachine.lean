/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CofactorTraversal
import IntegerFactoring.FactorOutputMachine

namespace IntegerFactoring

open Groundwork

private theorem cofactorStep_polyT {α : Type} [Enc α]
    (cut : α → ℕ → Option (ℕ × ℕ))
    (hcut : PolyT (fun p : α × ℕ => cut p.1 p.2)) :
    PolyT (fun p : α × CofactorState => cofactorStep (cut p.1) p.2) := by
  let step (p : α × CofactorState) (m : ℕ) (rest : List ℕ) : CofactorState :=
    (cut p.1 m).elim (rest, m :: p.2.2) (fun ab => (ab.1 :: ab.2 :: rest, p.2.2))
  have hstep : PolyT (fun q : (α × CofactorState) × ℕ × List ℕ => step q.1 q.2.1 q.2.2) := by
    have harg : PolyT (fun q : (α × CofactorState) × ℕ × List ℕ => (q.1.1, q.2.1)) :=
      PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.fst (PolyT.snd PolyT.id'))
    unfold step
    exact PolyT.optionElim (PolyT.comp hcut harg) (by fun_prop) (by fun_prop)
  have hlist := PolyT.listCases (l := fun p : α × CofactorState => p.2.1)
    (d := fun p => (([] : List ℕ), p.2.2)) (f := step)
    (PolyT.fst (PolyT.snd PolyT.id'))
    (PolyT.prodMk (PolyT.const []) (PolyT.snd (PolyT.snd PolyT.id'))) hstep
  exact hlist.congr (fun p => by unfold cofactorStep; cases p.2.1 <;> rfl)

private theorem step_bounds (cut : ℕ → Option (ℕ × ℕ))
    (hcut : ∀ m a b, cut m = some (a, b) → a ≤ m ∧ b ≤ m)
    (n : ℕ) (s : CofactorState) (hs : ∀ x ∈ s.1 ++ s.2, x ≤ n) :
    (cofactorStep cut s).1.length + (cofactorStep cut s).2.length ≤
      s.1.length + s.2.length + 1 ∧
    ∀ x ∈ (cofactorStep cut s).1 ++ (cofactorStep cut s).2, x ≤ n := by
  obtain ⟨pending, out⟩ := s
  rcases pending with _ | ⟨m, rest⟩
  · exact ⟨Nat.le_succ _, hs⟩
  · have hm : m ≤ n := hs m (by simp)
    have hr : ∀ x ∈ rest ++ out, x ≤ n := by
      intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact hs x (List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ hx)))
      · exact hs x (List.mem_append.mpr (Or.inr hx))
    cases h : cut m with
    | none =>
      constructor
      · simp only [cofactorStep, h, Option.elim, List.length_cons]
        omega
      · intro x hx
        simp only [cofactorStep, h, Option.elim, List.mem_append, List.mem_cons] at hx
        rcases hx with hx | rfl | hx
        · exact hr x (List.mem_append.mpr (Or.inl hx))
        · exact hm
        · exact hr x (List.mem_append.mpr (Or.inr hx))
    | some ab =>
      obtain ⟨a, b⟩ := ab
      obtain ⟨ha, hb⟩ := hcut m a b h
      constructor
      · simp only [cofactorStep, h, Option.elim, List.length_cons]
        omega
      · intro x hx
        simp only [cofactorStep, h, Option.elim, List.cons_append, List.mem_cons] at hx
        rcases hx with rfl | rfl | hx
        · exact ha.trans hm
        · exact hb.trans hm
        · exact hr x hx

private theorem fold_bounds (cut : ℕ → Option (ℕ × ℕ))
    (hcut : ∀ m a b, cut m = some (a, b) → a ≤ m ∧ b ≤ m)
    (n : ℕ) (ticks : List Bool) (s : CofactorState) (hs : ∀ x ∈ s.1 ++ s.2, x ≤ n) :
    let out := ticks.foldl (fun state _ => cofactorStep cut state) s
    out.1.length + out.2.length ≤ s.1.length + s.2.length + ticks.length ∧
      ∀ x ∈ out.1 ++ out.2, x ≤ n := by
  induction ticks generalizing s with
  | nil => exact ⟨by simp, hs⟩
  | cons _ ticks ih =>
    obtain ⟨hcount, hmem⟩ := step_bounds cut hcut n s hs
    obtain ⟨hcount', hmem'⟩ := ih (cofactorStep cut s) hmem
    exact ⟨hcount'.trans (by simp only [List.length_cons]; omega), hmem'⟩

private theorem len_bounded_list (n : ℕ) (l : List ℕ) (h : ∀ x ∈ l, x ≤ n) :
    len l ≤ l.length * (len n + 2) + 2 := by
  induction l with
  | nil => rw [len_nil]; simp
  | cons x l ih =>
    have hx := len_nat_mono (h x (List.mem_cons.mpr (Or.inl rfl)))
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem len_fold_prefix {α : Type} [Enc α] (cut : α → ℕ → Option (ℕ × ℕ))
    (hwidth : ∀ c m a b, cut c m = some (a, b) → a ≤ m ∧ b ≤ m) (p : α × ℕ) (k : ℕ) :
    let ticks := (p.2.bits ++ p.2.bits).take k
    let out := ticks.foldl (fun s _ => cofactorStep (cut p.1) s) ([p.2], [])
    len out ≤ (2 * len p + 1) * (len p + 2) + 6 := by
  dsimp only
  let ticks := (p.2.bits ++ p.2.bits).take k
  let out := ticks.foldl (fun s _ => cofactorStep (cut p.1) s) ([p.2], [])
  change len out ≤ _
  have hinit : ∀ x ∈ ([p.2] : List ℕ) ++ [], x ≤ p.2 := by simp
  obtain ⟨hcount, hmem⟩ := fold_bounds (cut p.1) (hwidth p.1) p.2 ticks ([p.2], []) hinit
  have hbit : p.2.bits.length ≤ len p.2 := by
    rw [Nat.size_eq_bits_len, len_nat]
    omega
  have hparent : len p.2 ≤ len p := by rw [len_pair]; omega
  have hticks : ticks.length ≤ 2 * len p := by
    dsimp only [ticks]
    rw [List.length_take, List.length_append]
    have := min_le_right k (p.2.bits.length + p.2.bits.length)
    omega
  have hl := len_bounded_list p.2 out.1
    (fun x hx => hmem x (List.mem_append.mpr (Or.inl hx)))
  have hr := len_bounded_list p.2 out.2
    (fun x hx => hmem x (List.mem_append.mpr (Or.inr hx)))
  have htotal : out.1.length + out.2.length ≤ 2 * len p + 1 := by
    change out.1.length + out.2.length ≤ 1 + 0 + ticks.length at hcount
    omega
  rw [len_pair]
  calc
    len out.1 + len out.2 + 2 ≤ (out.1.length + out.2.length) * (len p.2 + 2) + 6 := by
      rw [Nat.add_mul]
      omega
    _ ≤ (2 * len p + 1) * (len p + 2) + 6 :=
      Nat.add_le_add_right (Nat.mul_le_mul htotal (Nat.add_le_add_right hparent 2)) 6

/-- A polynomial-time cofactor routine in the supplied context gives a
polynomial-time traversal. The cofactor width premise also applies when the
context provides too little fuel for the cofactor routine. -/
theorem cofactorTraversal_polyT {α : Type} [Enc α]
    (cut : α → ℕ → Option (ℕ × ℕ))
    (hcut : PolyT (fun p : α × ℕ => cut p.1 p.2))
    (hwidth : ∀ c m a b, cut c m = some (a, b) → a ≤ m ∧ b ≤ m) :
    PolyT (fun p : α × ℕ => cofactorTraversal (cut p.1) p.2) := by
  unfold cofactorTraversal
  refine PolyT.foldl (l := fun p : α × ℕ => p.2.bits ++ p.2.bits)
    (a := fun p => ([p.2], []))
    (g := fun p s _ => cofactorStep (cut p.1) s) (by fun_prop) (by fun_prop) ?_ ?_
  · have harg : PolyT (fun q : (α × ℕ) × CofactorState × Bool => (q.1.1, q.2.1)) :=
      PolyT.prodMk (PolyT.fst (PolyT.fst PolyT.id')) (PolyT.fst (PolyT.snd PolyT.id'))
    exact PolyT.comp (cofactorStep_polyT cut hcut) harg
  · have hdouble := ((PB.const 2).mul PB.id').add (PB.const 1)
    have hadd := PB.id'.add (PB.const 2)
    exact ⟨_, (hdouble.mul hadd).add (PB.const 6), len_fold_prefix cut hwidth⟩

/-- The bounded cofactor search and the traversal together return the minimum. -/
theorem cofactorMinimum_polyT {α : Type} [Enc α]
    (cut : α → ℕ → Option (ℕ × ℕ))
    (hcut : PolyT (fun p : α × ℕ => cut p.1 p.2))
    (hwidth : ∀ c m a b, cut c m = some (a, b) → a ≤ m ∧ b ≤ m) :
    PolyT (fun p : α × ℕ => cofactorMinimum (cut p.1) p.2) := by
  have harg : PolyT (fun p : α × ℕ => (p.2, (cofactorTraversal (cut p.1) p.2).2)) :=
    PolyT.prodMk (PolyT.snd PolyT.id') (PolyT.snd (cofactorTraversal_polyT cut hcut hwidth))
  have hpost := PolyT.comp leastPrime_polyT harg
  have hsmall : PolyT (fun p : α × ℕ => if p.2 = 0 then (2 : ℕ) else 1) :=
    PolyT.ite' (PolyT.decide_eq (PolyT.snd PolyT.id') (PolyT.const 0)) (PolyT.const 2) (PolyT.const 1)
  unfold cofactorMinimum
  exact PolyT.ite' (PolyT.decide_le (PolyT.const 2) (PolyT.snd PolyT.id')) hpost hsmall

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
