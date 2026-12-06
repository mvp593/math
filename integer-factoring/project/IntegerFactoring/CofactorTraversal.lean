/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.FactorOutput
import Mathlib.Data.Nat.Size

namespace IntegerFactoring

/-- Pending cofactors and emitted primes, with the next cofactor at the head. -/
abbrev CofactorState := List ℕ × List ℕ

/-- A return value of `none` marks a prime. A split supplies both children. -/
def cofactorStep (cut : ℕ → Option (ℕ × ℕ)) (s : CofactorState) : CofactorState :=
  match s.1 with
  | [] => ([], s.2)
  | n :: rest =>
    (cut n).elim (rest, n :: s.2) (fun ab => (ab.1 :: ab.2 :: rest, s.2))

/-- A deterministic preorder traversal, with one slot for each possible node.
Once the pending stack is empty, further slots leave the state unchanged. -/
def cofactorTraversal (cut : ℕ → Option (ℕ × ℕ)) (n : ℕ) : CofactorState :=
  (n.bits ++ n.bits).foldl (fun s _ => cofactorStep cut s) ([n], [])

private def weight (pending : List ℕ) : ℕ :=
  (pending.map fun m => 2 * m.log2 - 1).sum

private theorem log2_mul_bound {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a.log2 + b.log2 ≤ (a * b).log2 := by
  apply (Nat.le_log2 (mul_ne_zero ha hb)).mpr
  rw [pow_add]
  exact Nat.mul_le_mul (Nat.log2_self_le ha) (Nat.log2_self_le hb)

private theorem log2_pos_of_two_le {a : ℕ} (ha : 2 ≤ a) : 1 ≤ a.log2 :=
  (Nat.le_log2 (by omega)).mpr (by simpa using ha)

private theorem weight_split {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (2 * a.log2 - 1) + (2 * b.log2 - 1) < 2 * (a * b).log2 - 1 := by
  have hsum := log2_mul_bound (a := a) (b := b) (by omega) (by omega)
  have ha' := log2_pos_of_two_le ha
  have hb' := log2_pos_of_two_le hb
  omega

private def validCut (n : ℕ) (cut : ℕ → Option (ℕ × ℕ)) : Prop :=
  ∀ m, 2 ≤ m → m ≤ n → (cut m).elim m.Prime (fun ab => 2 ≤ ab.1 ∧ 2 ≤ ab.2 ∧ ab.1 * ab.2 = m)

private structure TraversalInvariant (n : ℕ) (s : CofactorState) : Prop where
  pending : ∀ m ∈ s.1, 2 ≤ m
  emitted : ∀ p ∈ s.2, Nat.Prime p
  product : s.1.prod * s.2.prod = n

private theorem cofactorStep_preserves {cut : ℕ → Option (ℕ × ℕ)} {n : ℕ} (hn : 0 < n)
    (hcut : validCut n cut) {s : CofactorState} (hs : TraversalInvariant n s) :
    TraversalInvariant n (cofactorStep cut s) ∧
      (s.1 ≠ [] → weight (cofactorStep cut s).1 < weight s.1) := by
  obtain ⟨pending, output⟩ := s
  rcases pending with _ | ⟨m, rest⟩
  · exact ⟨hs, fun h => (h rfl).elim⟩
  · have hm : 2 ≤ m := hs.pending m (List.mem_cons.mpr (Or.inl rfl))
    have hrest : ∀ x ∈ rest, 2 ≤ x := fun x hx => hs.pending x (List.mem_cons_of_mem _ hx)
    have hdvd : m ∣ n := by
      refine ⟨rest.prod * output.prod, ?_⟩
      have hprod : (m :: rest).prod * output.prod = n := hs.product
      simpa only [List.prod_cons, Nat.mul_assoc] using hprod.symm
    have hresult := hcut m hm (Nat.le_of_dvd hn hdvd)
    cases h : cut m with
    | none =>
      have hprime : m.Prime := by simpa only [h, Option.elim] using hresult
      change TraversalInvariant n (cofactorStep cut (m :: rest, output)) ∧ _
      simp only [cofactorStep, h, Option.elim, List.cons_ne_nil, true_implies]
      refine ⟨⟨hrest, ?_, ?_⟩, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hprime
        · exact hs.emitted p hp
      · have hproduct := hs.product
        change (m :: rest).prod * output.prod = n at hproduct
        simpa only [List.prod_cons, Nat.mul_left_comm, Nat.mul_assoc] using hproduct
      · have hlog := log2_pos_of_two_le hm
        simp only [weight, List.map_cons, List.sum_cons]
        omega
    | some ab =>
      obtain ⟨a, b⟩ := ab
      have hab : 2 ≤ a ∧ 2 ≤ b ∧ a * b = m := by simpa only [h, Option.elim] using hresult
      obtain ⟨ha, hb, rfl⟩ := hab
      simp only [cofactorStep, h, Option.elim, List.cons_ne_nil, true_implies]
      refine ⟨⟨?_, hs.emitted, ?_⟩, ?_⟩
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ha
        rcases List.mem_cons.mp hp with rfl | hp
        · exact hb
        · exact hrest p hp
      · have hproduct := hs.product
        change (a * b :: rest).prod * output.prod = n at hproduct
        simpa only [List.prod_cons, Nat.mul_assoc] using hproduct
      · have hweight := weight_split ha hb
        simp only [weight, List.map_cons, List.sum_cons]
        omega

private theorem traversal_fold_spec {cut : ℕ → Option (ℕ × ℕ)} {n : ℕ} (hn : 0 < n)
    (hcut : validCut n cut) (ticks : List Bool) {s : CofactorState}
    (hs : TraversalInvariant n s) (hbudget : weight s.1 ≤ ticks.length) :
    let out := ticks.foldl (fun t _ => cofactorStep cut t) s
    out.1 = [] ∧ TraversalInvariant n out := by
  induction ticks generalizing s with
  | nil =>
    refine ⟨?_, hs⟩
    change s.1 = []
    by_contra hp
    obtain ⟨m, rest, hrest⟩ := List.exists_cons_of_ne_nil hp
    have hmem : m ∈ s.1 := hrest.symm ▸ List.mem_cons.mpr (Or.inl rfl)
    have hm := hs.pending m hmem
    have hlog := log2_pos_of_two_le hm
    have hb : weight (m :: rest) ≤ 0 := hrest ▸ hbudget
    simp only [weight, List.map_cons, List.sum_cons] at hb
    omega
  | cons _ ticks ih =>
    by_cases hp : s.1 = []
    · have hf : cofactorStep cut s = s := by
        obtain ⟨l, o⟩ := s
        change l = [] at hp
        subst l
        rfl
      simpa only [List.foldl_cons, hf] using ih hs (by simp [weight, hp])
    · obtain ⟨hnext, hless⟩ := cofactorStep_preserves hn hcut hs
      have hnextBudget : weight (cofactorStep cut s).1 ≤ ticks.length := by
        have := hless hp
        simp only [List.length_cons] at hbudget
        omega
      exact ih hnext hnextBudget

/-- At most twice the input bit length suffices for the traversal, including
prime powers and repeated leaves. The emitted multiset has the original product. -/
theorem cofactorTraversal_correct_on (cut : ℕ → Option (ℕ × ℕ)) {n : ℕ}
    (hn : 2 ≤ n) (hcut : ∀ m, 2 ≤ m → m ≤ n →
      (cut m).elim m.Prime (fun ab => 2 ≤ ab.1 ∧ 2 ≤ ab.2 ∧ ab.1 * ab.2 = m))
    : let out := cofactorTraversal cut n
    out.1 = [] ∧ out.2.prod = n ∧ ∀ p ∈ out.2, Nat.Prime p := by
  have hinit : TraversalInvariant n ([n], []) :=
    ⟨by simpa using hn, by simp, by simp⟩
  have hsize : n.log2 < n.size :=
    Nat.lt_size.mpr (Nat.log2_self_le (by omega))
  have hbudget : weight [n] ≤ (n.bits ++ n.bits).length := by
    simp only [weight, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Nat.add_zero, List.length_append, Nat.size_eq_bits_len]
    omega
  obtain ⟨hdone, hvalid⟩ := traversal_fold_spec (by omega) hcut (n.bits ++ n.bits) hinit hbudget
  change (cofactorTraversal cut n).1 = [] at hdone
  change TraversalInvariant n (cofactorTraversal cut n) at hvalid
  exact ⟨hdone, by simpa [hdone] using hvalid.product, hvalid.emitted⟩

theorem cofactorTraversal_correct (cut : ℕ → Option (ℕ × ℕ))
    (hcut : ∀ m, 2 ≤ m →
      (cut m).elim m.Prime (fun ab => 2 ≤ ab.1 ∧ 2 ≤ ab.2 ∧ ab.1 * ab.2 = m))
    {n : ℕ} (hn : 2 ≤ n) :
    let out := cofactorTraversal cut n
    out.1 = [] ∧ out.2.prod = n ∧ ∀ p ∈ out.2, Nat.Prime p :=
  cofactorTraversal_correct_on cut hn (fun m hm _ => hcut m hm)

/-- Read the smallest emitted prime and extend the routine to the total
reference function at zero and one. -/
def cofactorMinimum (cut : ℕ → Option (ℕ × ℕ)) (n : ℕ) : ℕ :=
  if 2 ≤ n then leastPrime n (cofactorTraversal cut n).2
  else if n = 0 then 2 else 1

theorem cofactorMinimum_correct_on (cut : ℕ → Option (ℕ × ℕ)) (n : ℕ)
    (hcut : ∀ m, 2 ≤ m → m ≤ n →
      (cut m).elim m.Prime (fun ab => 2 ≤ ab.1 ∧ 2 ≤ ab.2 ∧ ab.1 * ab.2 = m))
    : cofactorMinimum cut n = n.minFac := by
  by_cases hn : 2 ≤ n
  · obtain ⟨_, hprod, hprime⟩ := cofactorTraversal_correct_on cut hn hcut
    simpa only [cofactorMinimum, if_pos hn] using leastPrime_eq_minFac hn hprod hprime
  · have hsmall : n = 0 ∨ n = 1 := by omega
    rcases hsmall with rfl | rfl <;> simp [cofactorMinimum]

theorem cofactorMinimum_correct (cut : ℕ → Option (ℕ × ℕ))
    (hcut : ∀ m, 2 ≤ m →
      (cut m).elim m.Prime (fun ab => 2 ≤ ab.1 ∧ 2 ≤ ab.2 ∧ ab.1 * ab.2 = m))
    (n : ℕ) : cofactorMinimum cut n = n.minFac :=
  cofactorMinimum_correct_on cut n (fun m hm _ => hcut m hm)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
