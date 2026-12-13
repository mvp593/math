/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul

/-! # Code.Poly binary list equality (flat and nested)

Per chapters 03 and 04 of `intmult-handoff/completion-proof`, this file
builds, uniformly for arbitrary lists (unequal lengths included, nothing
specialised to a concrete `m` or `p`), the polynomial compact controls

* `boolListEq : List Bool × List Bool → Bool`, equal to `true` iff the two
  lists are equal;
* `nestedListEq : List (List Bool) × List (List Bool) → Bool`, equal to
  `true` iff the two lists of lists are equal.

Both are assembled only from checked primitives: `Easy.zipSafe` (pad both
lists with a tagged invalid element `(false, ·)` and zip), `Poly.maps`, and
one `Carry.trek` AND-fold (`allTrue`) built via `polyTrek`, in the style of
`AdaptiveNativePolyMul.polyTally`.  The padding is *tagged* with a validity
flag, so a one-sided pad (which occurs exactly when the lengths differ) is
detected, while a double pad (both lists exhausted) is accepted.  The
nested equality reuses `boolListEq` as its element test.  These are the
equality tests needed for Outer/Inner incidence.  No downstream imports,
no `sorry`/`admit`, no extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.BinaryEqSlim32

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry

/-! ## Tagged pairs and the generic pairwise test -/

/-- Tag an element as present: `(true, a)`. -/
def tag {α : Type} (a : α) : Bool × α := (true, a)

/-- The pairwise test on tagged elements, relative to an element test `R`:
validities must agree; two present elements must pass `R`; two absent
(padding) elements pass. -/
def pairGood {α : Type} (R : α → α → Bool) (q : (Bool × α) × (Bool × α)) : Bool :=
  bif !(q.1.1 = q.2.1) then false
  else bif q.1.1 then R q.1.2 q.2.2
  else true

theorem pairGood_true_iff {α : Type} {R : α → α → Bool}
    (hR : ∀ a b : α, (R a b = true) ↔ a = b) (q : (Bool × α) × (Bool × α)) :
    pairGood R q = true ↔
      (q.1.1 = q.2.1) ∧ (q.1.1 = false ∨ q.1.2 = q.2.2) := by
  obtain ⟨⟨v₁, a⟩, ⟨v₂, b⟩⟩ := q
  cases v₁ <;> cases v₂ <;> simp [pairGood, hR a b]

/-- `pairGood` for the `Bool` element test is `Easy`: finite domain. -/
theorem pairGood_bool_easy :
    Easy (pairGood (fun a b : Bool => decide (a = b))) :=
  Easy.finite (pairGood (fun a b : Bool => decide (a = b)))

theorem pairGood_bool_poly :
    Poly (pairGood (fun a b : Bool => decide (a = b))) :=
  pairGood_bool_easy.poly

theorem tag_poly {α : Type} [Codec α] : Poly (tag (α := α)) := by
  have h : Easy (fun a : α => ((true, a) : Bool × α)) := by fun_prop
  exact h.poly

/-! ## The AND fold over a list of Booleans -/

/-- One AND-fold step `acc && b` with trivial common data. -/
def andStep (q : Unit × Bool × Bool) : Bool := q.2.1 && q.2.2

theorem andStep_easy : Easy andStep :=
  Easy.finite (fun q : Unit × Bool × Bool => q.2.1 && q.2.2)

theorem andStep_poly : Poly andStep := andStep_easy.poly

theorem andStep_size : ∀ (_ : Unit) (acc b : Bool),
    size (andStep ((), acc, b)) ≤ size acc + 1 * (size (()) + size b) := by
  intro _ acc b
  have h1 : size (andStep ((), acc, b)) = 1 := by cases acc <;> cases b <;> rfl
  have hpos : 0 < size acc := size_pos acc
  omega

/-- `allTrue l`: fold AND over `l` seeded with `true`. -/
def allTrue (l : List Bool) : Bool := trek andStep (l, (), true)

theorem allTrue_poly : Poly allTrue := by
  have hprep : Poly (fun l : List Bool => (l, (), true)) := by fun_prop
  have htrek : Poly (trek andStep) := polyTrek andStep andStep_poly 1 andStep_size
  exact hprep.compose htrek

theorem foldl_and_true (l : List Bool) (acc : Bool) :
    (l.foldl (fun a b => a && b) acc = true) ↔
      acc = true ∧ ∀ b ∈ l, b = true := by
  induction l generalizing acc with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons]
    rw [ih (acc := acc && b)]
    simp only [List.mem_cons, forall_eq_or_imp, Bool.and_eq_true]
    tauto

theorem allTrue_true_iff (l : List Bool) :
    allTrue l = true ↔ ∀ b ∈ l, b = true := by
  have h := foldl_and_true l true
  simp only [allTrue, trek, andStep, true_and] at h ⊢
  exact h

theorem replicate_succ_append {α : Type} (x : α) (n : ℕ) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => simp
  | succ k ih =>
    simp [List.replicate_succ, ih]

theorem zip_left_append_of_length_eq {α β : Type} {l : List α} {m : List β}
    (h : l.length = m.length) (t : List β) :
    l.zip (m ++ t) = l.zip m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp
    | cons _ _ => simp at h
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih h]

theorem zip_right_append_of_length_eq {α β : Type} {l : List α} {m : List β}
    (h : l.length = m.length) (t : List α) :
    (l ++ t).zip m = l.zip m := by
  induction l generalizing m with
  | nil =>
    cases m with
    | nil => simp
    | cons _ _ => simp at h
  | cons a l ih =>
    cases m with
    | nil => simp at h
    | cons b m =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [ih h]

/-! ## Semantics of the tagged `zipSafe` -/

/-- The cons-cons recursion of the tagged `zipSafe`: head pair, then the
tails' `zipSafe`, then one double pad. -/
theorem zipSafe_tagged_cons_cons {α : Type} (d₀ : α) (a b : α)
    (xs ys : List (Bool × α)) :
    zipSafe (false, d₀) (false, d₀) ((true, a) :: xs, (true, b) :: ys) =
      ((true, a), (true, b)) ::
        (zipSafe (false, d₀) (false, d₀) (xs, ys) ++ [((false, d₀), (false, d₀))]) := by
  have hlen : (xs ++ List.replicate ys.length (false, d₀)).length =
      (ys ++ List.replicate xs.length (false, d₀)).length := by
    simp [Nat.add_comm]
  unfold zipSafe
  simp only [List.length_cons, List.replicate_succ]
  have e1 : ((true, a) :: xs) ++ (false, d₀) :: List.replicate ys.length (false, d₀) =
      (true, a) :: (xs ++ List.replicate (ys.length + 1) (false, d₀)) := by
    simp [List.replicate_succ, List.append_assoc]
  have e2 : ((true, b) :: ys) ++ (false, d₀) :: List.replicate xs.length (false, d₀) =
      (true, b) :: (ys ++ List.replicate (xs.length + 1) (false, d₀)) := by
    simp [List.replicate_succ, List.append_assoc]
  rw [e1, e2, List.zip_cons_cons]
  congr 1
  have h1 : (xs ++ List.replicate (ys.length + 1) (false, d₀)) =
      (xs ++ List.replicate ys.length (false, d₀)) ++ [(false, d₀)] := by
    rw [← replicate_succ_append (false, d₀) ys.length, List.append_assoc]
  have h2 : (ys ++ List.replicate (xs.length + 1) (false, d₀)) =
      (ys ++ List.replicate xs.length (false, d₀)) ++ [(false, d₀)] := by
    rw [← replicate_succ_append (false, d₀) xs.length, List.append_assoc]
  rw [h1, h2, List.zip_append hlen]
  simp

/-- All tagged `zipSafe` pairs pass `pairGood R` iff the underlying lists
`xs`, `ys` are equal (arbitrary, possibly unequal, lengths). -/
theorem zipSafe_tagged_all_iff {α : Type} {R : α → α → Bool}
    (hR : ∀ a b : α, (R a b = true) ↔ a = b) (d₀ : α) :
    ∀ xs ys : List α,
      (∀ p ∈ zipSafe (false, d₀) (false, d₀) (xs.map tag, ys.map tag),
          pairGood R p = true) ↔ xs = ys := by
  intro xs
  induction xs with
  | nil =>
    intro ys
    cases ys with
    | nil =>
      have hz : zipSafe (false, d₀) (false, d₀)
          (([] : List α).map tag, ([] : List α).map tag) = [] := by
        simp [zipSafe, tag]
      rw [hz]
      simp
    | cons b ys =>
      have hhead : ((false, d₀), (true, b)) ∈
          zipSafe (false, d₀) (false, d₀)
            (([] : List α).map tag, (b :: ys).map tag) := by
        have hz : zipSafe (false, d₀) (false, d₀)
              (([] : List α).map tag, (b :: ys).map tag) =
            ((false, d₀), (true, b)) ::
              ((List.replicate (ys.length + 1) (false, d₀)).zip
                ((b :: ys).map tag ++
                  List.replicate (ys.length + 1) (false, d₀))).tail := by
          simp [zipSafe, tag, List.replicate_succ, List.zip_cons_cons]
          exact (zip_left_append_of_length_eq (by simp)
            ((false, d₀) :: List.replicate ys.length (false, d₀))).symm
        rw [hz]
        exact List.mem_cons_self
      simp only [List.map_nil]
      constructor
      · intro hall
        exact absurd (hall _ hhead) (by simp [pairGood])
      · intro hnil
        cases hnil
  | cons a xs ih =>
    intro ys
    cases ys with
    | nil =>
      have hhead : ((true, a), (false, d₀)) ∈
          zipSafe (false, d₀) (false, d₀)
            ((a :: xs).map tag, ([] : List α).map tag) := by
        have hz : zipSafe (false, d₀) (false, d₀)
              ((a :: xs).map tag, ([] : List α).map tag) =
            ((true, a), (false, d₀)) ::
              (((a :: xs).map tag ++
                  List.replicate (xs.length + 1) (false, d₀)).zip
                (List.replicate (xs.length + 1) (false, d₀))).tail := by
          simp [zipSafe, tag, List.replicate_succ, List.zip_cons_cons]
          exact (zip_right_append_of_length_eq (by simp)
            ((false, d₀) :: List.replicate xs.length (false, d₀))).symm
        rw [hz]
        exact List.mem_cons_self
      simp only [List.map_nil]
      constructor
      · intro hall
        exact absurd (hall _ hhead) (by simp [pairGood])
      · intro hcons
        cases hcons
    | cons b ys =>
      have hz : zipSafe (false, d₀) (false, d₀)
            ((a :: xs).map tag, (b :: ys).map tag) =
          ((true, a), (true, b)) ::
            (zipSafe (false, d₀) (false, d₀) (xs.map tag, ys.map tag) ++
              [((false, d₀), (false, d₀))]) := by
        simp only [List.map_cons, tag]
        exact zipSafe_tagged_cons_cons d₀ a b _ _
      rw [hz]
      have hdecomp : (∀ p ∈ ((true, a), (true, b)) ::
            (zipSafe (false, d₀) (false, d₀) (xs.map tag, ys.map tag) ++
              [((false, d₀), (false, d₀))]), pairGood R p = true) ↔
          (pairGood R ((true, a), (true, b)) = true) ∧
            (∀ p ∈ zipSafe (false, d₀) (false, d₀) (xs.map tag, ys.map tag),
              pairGood R p = true) := by
        constructor
        · intro h
          refine ⟨h _ (List.mem_cons_self), fun p hp => ?_⟩
          exact h p (List.mem_cons_of_mem _ (List.mem_append_left _ hp))
        · intro h p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · exact h.1
          · rcases List.mem_append.mp hp with hp | hp
            · exact h.2 p hp
            · cases (List.mem_singleton.mp hp)
              simp [pairGood]
      rw [hdecomp, ih ys]
      simp [pairGood, hR a b]

/-! ## Flat binary list equality -/

/-- `boolListEq (xs, ys) = true ↔ xs = ys`, for arbitrary lengths. -/
def boolListEq (q : List Bool × List Bool) : Bool :=
  allTrue ((zipSafe (false, false) (false, false)
    (q.1.map tag, q.2.map tag)).map (pairGood (fun a b : Bool => decide (a = b))))

theorem boolListEq_poly : Poly boolListEq := by
  have hmap₁ : Poly (fun q : List Bool × List Bool => q.1.map (tag (α := Bool))) := by
    have hfst : Poly (fun q : List Bool × List Bool => q.1) := by fun_prop
    exact hfst.compose (Poly.maps (tag (α := Bool)) tag_poly)
  have hmap₂ : Poly (fun q : List Bool × List Bool => q.2.map (tag (α := Bool))) := by
    have hsnd : Poly (fun q : List Bool × List Bool => q.2) := by fun_prop
    exact hsnd.compose (Poly.maps (tag (α := Bool)) tag_poly)
  have hpair : Poly (fun q : List Bool × List Bool =>
      (q.1.map (tag (α := Bool)), q.2.map (tag (α := Bool)))) :=
    hmap₁.pair hmap₂
  have hzip : Poly (fun q : List Bool × List Bool =>
      zipSafe (false, false) (false, false)
        (q.1.map (tag (α := Bool)), q.2.map (tag (α := Bool)))) :=
    hpair.compose (Easy.zipSafe (false, false) (false, false)).poly
  have hgood : Poly (fun l : List ((Bool × Bool) × (Bool × Bool)) =>
      l.map (pairGood (fun a b : Bool => decide (a = b)))) :=
    Poly.maps _ pairGood_bool_poly
  exact (hzip.compose hgood).compose allTrue_poly

theorem boolListEq_iff (xs ys : List Bool) :
    boolListEq (xs, ys) = true ↔ xs = ys := by
  unfold boolListEq
  rw [allTrue_true_iff]
  have hmap : (∀ b ∈ (zipSafe (false, false) (false, false)
        (xs.map tag, ys.map tag)).map
        (pairGood (fun a b : Bool => decide (a = b))), b = true) ↔
      ∀ p ∈ zipSafe (false, false) (false, false) (xs.map tag, ys.map tag),
        pairGood (fun a b : Bool => decide (a = b)) p = true := by
    simp only [List.mem_map]
    constructor
    · intro h p hp
      exact h _ ⟨p, hp, rfl⟩
    · intro h b hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact h p hp
  rw [hmap]
  exact zipSafe_tagged_all_iff (fun a b => by simp) false xs ys

/-! ## Nested binary list equality -/

/-- `pairGood` at the element test `boolListEq` is `Poly`: the validity
test is `Easy` on finite flags, the inner test is `boolListEq` composed
with projections, combined by `Poly.choose`. -/
theorem pairGood_nested_poly :
    Poly (pairGood (fun a b => boolListEq (a, b)) (α := List Bool)) := by
  have htestNe : Poly (fun q : (Bool × List Bool) × (Bool × List Bool) =>
      !(q.1.1 = q.2.1)) := by
    have hp : Easy (fun q : (Bool × List Bool) × (Bool × List Bool) =>
        (q.1.1, q.2.1)) := by fun_prop
    have hneg : Easy (fun b : Bool => !b) := Easy.finite _
    have heq : Easy (fun q : (Bool × Bool) => decide (q.1 = q.2)) :=
      Easy.finite _
    have hcomp : Easy (fun q : (Bool × List Bool) × (Bool × List Bool) =>
        !(q.1.1 = q.2.1)) := (hp.compose heq).compose hneg
    exact hcomp.poly
  have htestVal : Poly (fun q : (Bool × List Bool) × (Bool × List Bool) =>
      q.1.1) := by
    have h : Easy (fun q : (Bool × List Bool) × (Bool × List Bool) =>
        q.1.1) := by fun_prop
    exact h.poly
  have hinner : Poly (fun q : (Bool × List Bool) × (Bool × List Bool) =>
      boolListEq (q.1.2, q.2.2)) := by
    have hpair : Poly (fun q : (Bool × List Bool) × (Bool × List Bool) =>
        ((q.1.2, q.2.2) : List Bool × List Bool)) := by
      have h : Easy (fun q : (Bool × List Bool) × (Bool × List Bool) =>
          ((q.1.2, q.2.2) : List Bool × List Bool)) := by fun_prop
      exact h.poly
    exact hpair.compose boolListEq_poly
  have hfalse : Poly (fun _ : (Bool × List Bool) × (Bool × List Bool) =>
      (false : Bool)) := (Easy.const false).poly
  have htrue : Poly (fun _ : (Bool × List Bool) × (Bool × List Bool) =>
      (true : Bool)) := (Easy.const true).poly
  have hinnerChoose : Poly (fun q : (Bool × List Bool) × (Bool × List Bool) =>
      bif q.1.1 then boolListEq (q.1.2, q.2.2) else true) :=
    htestVal.choose hinner htrue
  have hfull : Poly (fun q : (Bool × List Bool) × (Bool × List Bool) =>
      bif !(q.1.1 = q.2.1) then false
      else bif q.1.1 then boolListEq (q.1.2, q.2.2) else true) :=
    htestNe.choose hfalse hinnerChoose
  exact hfull

/-- `nestedListEq (xs, ys) = true ↔ xs = ys` for lists of binary lists,
arbitrary lengths at both levels. -/
def nestedListEq (q : List (List Bool) × List (List Bool)) : Bool :=
  allTrue ((zipSafe (false, []) (false, [])
    (q.1.map tag, q.2.map tag)).map
      (pairGood (fun a b => boolListEq (a, b))))

theorem nestedListEq_poly : Poly nestedListEq := by
  have hmap₁ : Poly (fun q : List (List Bool) × List (List Bool) =>
      q.1.map (tag (α := List Bool))) := by
    have hfst : Poly (fun q : List (List Bool) × List (List Bool) => q.1) := by fun_prop
    exact hfst.compose (Poly.maps (tag (α := List Bool)) tag_poly)
  have hmap₂ : Poly (fun q : List (List Bool) × List (List Bool) =>
      q.2.map (tag (α := List Bool))) := by
    have hsnd : Poly (fun q : List (List Bool) × List (List Bool) => q.2) := by fun_prop
    exact hsnd.compose (Poly.maps (tag (α := List Bool)) tag_poly)
  have hpair : Poly (fun q : List (List Bool) × List (List Bool) =>
      (q.1.map (tag (α := List Bool)), q.2.map (tag (α := List Bool)))) :=
    hmap₁.pair hmap₂
  have hzip : Poly (fun q : List (List Bool) × List (List Bool) =>
      zipSafe (false, []) (false, [])
        (q.1.map (tag (α := List Bool)), q.2.map (tag (α := List Bool)))) :=
    hpair.compose (Easy.zipSafe (false, []) (false, [])).poly
  have hgood : Poly (fun l : List ((Bool × List Bool) × (Bool × List Bool)) =>
      l.map (pairGood (fun a b => boolListEq (a, b)))) :=
    Poly.maps _ pairGood_nested_poly
  exact (hzip.compose hgood).compose allTrue_poly

theorem nestedListEq_iff (xs ys : List (List Bool)) :
    nestedListEq (xs, ys) = true ↔ xs = ys := by
  unfold nestedListEq
  rw [allTrue_true_iff]
  have hmap : (∀ b ∈ (zipSafe (false, []) (false, [])
        (xs.map tag, ys.map tag)).map
          (pairGood (fun a b => boolListEq (a, b))), b = true) ↔
      ∀ p ∈ zipSafe (false, []) (false, []) (xs.map tag, ys.map tag),
        pairGood (fun a b => boolListEq (a, b)) p = true := by
    simp only [List.mem_map]
    constructor
    · intro h p hp
      exact h _ ⟨p, hp, rfl⟩
    · intro h b hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact h p hp
  rw [hmap]
  exact zipSafe_tagged_all_iff (fun a b => boolListEq_iff a b) [] xs ys

#print axioms boolListEq_poly
#print axioms boolListEq_iff
#print axioms nestedListEq_poly
#print axioms nestedListEq_iff

end AdaptiveTape.StrokeMinor.BinaryEqSlim32
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
