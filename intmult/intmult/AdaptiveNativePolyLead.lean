/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep

/-!
# Leading index of a tally coefficient list (`leadT`)

Per chapters 03 and 04 of `intmult-handoff/completion-proof` (explicit
monic division scans coefficients; a step is only usable once the current
leading index is known), this file computes, on a list of tallies, the
tally of the largest index whose entry is nonempty (nonzero length),
defaulting to `tally 0` when no entry is nonzero, and proves it `Poly`
by a bounded left fold (`trek`/`polyTrek`) whose step only appends one
unit to the running index and conditionally replaces the running answer.

For the coefficient list `List.ofFn (fun i : Fin n => tally (f.coeff i).val)`
of a polynomial `f : (ZMod p)[X]` with `f.natDegree < n`, the result is
proved directly to be `tally f.natDegree` (the same largest-nonzero-index
characterization as `AdaptiveTape.NativeMatrix.leadingIndex` in
`AdaptiveNativeMatrixCoeff`, here proved on tallies).

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.NativePoly

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open Polynomial
open AdaptiveTape.NativePrice

variable {p : ℕ} [Fact p.Prime]

/-! ## The fold step -/

/-- Nonemptiness test on a tally, by list cases. -/
def nonemptyTally (t : Tally) : Bool :=
  match t with
  | [] => false
  | _ :: _ => true

theorem nonemptyTally_eq_true_iff {t : Tally} :
    nonemptyTally t = true ↔ t ≠ [] := by
  cases t <;> simp [nonemptyTally]

theorem nonemptyTally_eq_false_iff {t : Tally} :
    nonemptyTally t = false ↔ t = [] := by
  cases t <;> simp [nonemptyTally]

@[fun_prop]
theorem nonemptyTally_easy : Easy nonemptyTally := by
  have h : nonemptyTally =
      (fun l : Tally => List.casesOn (motive := fun _ : Tally => Bool) l false
        (fun _ _ => true)) := by
    funext l
    cases l <;> rfl
  rw [h]
  exact Easy.listCase false (Easy.const _)

@[fun_prop]
theorem nonemptyTally_poly : Poly nonemptyTally := nonemptyTally_easy.poly

/-- One fold step: state `(idx, ans)` (both tallies), reading coefficient
tally `c`.  The index always advances by one (`() :: idx`); the answer
becomes the old index exactly when `c` is nonempty. -/
def leadStep (q : (Tally × Tally) × Tally) : Tally × Tally :=
  bif nonemptyTally q.2 then (() :: q.1.1, q.1.1) else (() :: q.1.1, q.1.2)

@[fun_prop]
theorem leadStep_poly : Poly leadStep := by
  unfold leadStep
  fun_prop

/-! ## `leadT` and its polynomiality -/

/-- The leading-index tally of a list of tallies: fold `leadStep` from
state `([], [])` and return the answer component. -/
def leadT (xs : List Tally) : Tally :=
  (xs.foldl (fun s t => leadStep (s, t)) (([] : Tally), ([] : Tally))).2

theorem foldl_leadStep_fst_length : ∀ (xs : List Tally) (s : Tally × Tally),
    (xs.foldl (fun s t => leadStep (s, t)) s).1.length = s.1.length + xs.length := by
  intro xs
  induction xs with
  | nil => intro s; simp
  | cons t ts ih =>
    intro s
    show (ts.foldl (fun s t => leadStep (s, t)) (leadStep (s, t))).1.length = _
    rw [ih]
    cases h : nonemptyTally t <;> simp [leadStep, h] <;> omega

theorem foldl_leadStep_snd_length_le : ∀ (xs : List Tally) (s : Tally × Tally),
    (xs.foldl (fun s t => leadStep (s, t)) s).2.length ≤
      max s.2.length (s.1.length + xs.length) := by
  intro xs
  induction xs with
  | nil => intro s; simp
  | cons t ts ih =>
    intro s
    show (ts.foldl (fun s t => leadStep (s, t)) (leadStep (s, t))).2.length ≤ _
    have hstep : (leadStep (s, t)).1.length = s.1.length + 1 := by
      cases h : nonemptyTally t <;> simp [leadStep, h]
    have hstep2 : (leadStep (s, t)).2.length ≤ max s.2.length (s.1.length + 1) := by
      cases h : nonemptyTally t <;> simp [leadStep, h]
    have := ih (leadStep (s, t))
    rw [hstep] at this
    simp only [List.length_cons] at this ⊢
    omega

theorem leadFold_bound (s : List Tally × (Tally × Tally)) (l : List Tally)
    (h : l <+: s.1) :
    size (l.foldl (fun x y => leadStep (x, y)) s.2) ≤ 10 * (size s + 1) ^ 2 := by
  have h1 := foldl_leadStep_fst_length l s.2
  have h2 := foldl_leadStep_snd_length_le l s.2
  have hlen : l.length ≤ size s := by
    have hle := h.length_le
    have hs := costSum_le_length_size s.1
    simp only [size_prod]
    omega
  have hidx : s.2.1.length ≤ size s := by
    have := size_tally s.2.1
    simp only [size_prod] at *
    omega
  have hans : s.2.2.length ≤ size s := by
    have := size_tally s.2.2
    simp only [size_prod] at *
    omega
  have hsz : size (l.foldl (fun x y => leadStep (x, y)) s.2) =
      2 * (l.foldl (fun x y => leadStep (x, y)) s.2).1.length +
        2 * (l.foldl (fun x y => leadStep (x, y)) s.2).2.length + 3 := by
    rw [size_prod, size_tally, size_tally]
    omega
  rw [hsz, h1]
  have hmax : max s.2.2.length (s.2.1.length + l.length) ≤ 2 * size s := by omega
  nlinarith [size_pos s, h2, hmax, hlen, hidx, hans]

theorem leadT_poly : Poly leadT := by
  have hfold := Poly.fold_left (f := fun q : (Tally × Tally) × Tally => leadStep q)
    leadStep_poly 10 2 leadFold_bound
  have hstart : Poly (fun xs : List Tally =>
      (xs, (([] : Tally), ([] : Tally)))) := by fun_prop
  unfold leadT
  exact (hstart.compose hfold).sndCompose

/-! ## The natural-number shadow of the fold -/

/-- Natural shadow of the fold, starting at index `k` with current
answer `a`: advance `k` by one per entry, replacing `a` by `k` exactly
at nonempty entries. -/
def leadFromNat : List Tally → ℕ → ℕ → ℕ
  | [], _, a => a
  | t :: ts, k, a => leadFromNat ts (k + 1) (if nonemptyTally t then k else a)

theorem leadStep_tally (k a : ℕ) (t : Tally) :
    leadStep ((tally k, tally a), t) =
      if nonemptyTally t then (tally (k + 1), tally k)
      else (tally (k + 1), tally a) := by
  unfold leadStep
  cases h : nonemptyTally t <;> simp [h, tally_succ]

/-- The fold's answer length is the natural shadow. -/
theorem foldl_leadStep_length : ∀ (xs : List Tally) (k a : ℕ),
    (xs.foldl (fun s t => leadStep (s, t)) (tally k, tally a)).2.length =
      leadFromNat xs k a := by
  intro xs
  induction xs with
  | nil =>
    intro k a
    simp [leadFromNat]
  | cons t ts ih =>
    intro k a
    show (ts.foldl (fun s t => leadStep (s, t))
      (leadStep ((tally k, tally a), t))).2.length = _
    rw [leadStep_tally]
    cases h : nonemptyTally t <;> simp [h, leadFromNat, ← tally_succ, ih]

theorem leadT_length (xs : List Tally) :
    (leadT xs).length = leadFromNat xs 0 0 := by
  have h : leadT xs =
      (xs.foldl (fun s t => leadStep (s, t)) (tally 0, tally 0)).2 := by
    unfold leadT tally
    rfl
  rw [h, foldl_leadStep_length]

/-! ## Properties of the natural shadow -/

theorem le_leadFromNat {xs : List Tally} {k a : ℕ} (hak : a ≤ k) :
    a ≤ leadFromNat xs k a := by
  induction xs generalizing k a with
  | nil => exact le_rfl
  | cons t ts ih =>
    show a ≤ leadFromNat ts (k + 1) (if nonemptyTally t then k else a)
    by_cases ht : nonemptyTally t <;> simp only [ht, if_true, if_false]
    · exact le_trans hak (ih (Nat.le_succ k))
    · exact ih (le_trans hak (Nat.le_succ k))

theorem leadFromNat_eq_of_all_nil {xs : List Tally} :
    (∀ t ∈ xs, t = []) → ∀ k a, leadFromNat xs k a = a := by
  induction xs with
  | nil => intro _ k a; rfl
  | cons t ts ih =>
    intro hall k a
    have ht : t = [] := hall t List.mem_cons_self
    have hts : ∀ u ∈ ts, u = [] :=
      fun u hu => hall u (List.mem_cons_of_mem t hu)
    have : nonemptyTally t = false := by
      rw [nonemptyTally_eq_false_iff]; exact ht
    show leadFromNat ts (k + 1) (if nonemptyTally t then k else a) = a
    rw [if_neg (by simp [this]), ih hts]

/-- The shadow either keeps the initial answer `a`, or lands on `k + j`
for a nonempty entry at relative index `j`. -/
theorem leadFromNat_spec : ∀ {xs : List Tally} {k a : ℕ}, a ≤ k →
    leadFromNat xs k a = a ∨
      ∃ j, j < xs.length ∧ (xs[j]?).getD ([] : Tally) ≠ [] ∧
        leadFromNat xs k a = k + j := by
  intro xs
  induction xs with
  | nil =>
    intro k a _
    left; rfl
  | cons t ts ih =>
    intro k a hak
    have hunf : leadFromNat (t :: ts) k a =
        leadFromNat ts (k + 1) (if nonemptyTally t then k else a) := rfl
    rw [hunf]
    by_cases ht : nonemptyTally t
    · rw [if_pos ht]
      rcases ih (k := k + 1) (a := k) (Nat.le_succ k) with h | ⟨j, hj, hget, heq⟩
      · refine Or.inr ⟨0, by simp, ?_, ?_⟩
        · simp only [List.getElem?_cons_zero, Option.getD_some]
          exact nonemptyTally_eq_true_iff.mp ht
        · omega
      · refine Or.inr ⟨j + 1, by simp [hj], ?_, ?_⟩
        · have hj' : ((t :: ts)[j + 1]?).getD ([] : Tally) =
              (ts[j]?).getD ([] : Tally) := by
            simp [List.getElem?_cons_succ]
          rw [hj']; exact hget
        · omega
    · rw [if_neg ht]
      have ht' : t = [] := nonemptyTally_eq_false_iff.mp (by
        cases h : nonemptyTally t <;> simp_all)
      rcases ih (k := k + 1) (a := a) (le_trans hak (Nat.le_succ k)) with
        h | ⟨j, hj, hget, heq⟩
      · exact Or.inl h
      · refine Or.inr ⟨j + 1, by simp [hj], ?_, ?_⟩
        · have hj' : ((t :: ts)[j + 1]?).getD ([] : Tally) =
              (ts[j]?).getD ([] : Tally) := by
            simp [List.getElem?_cons_succ]
          rw [hj']; exact hget
        · omega

/-- A nonempty entry at relative index `j` forces the shadow to be at
least `k + j` (assuming the invariant `a ≤ k`). -/
theorem le_leadFromNat_of_nonempty : ∀ {xs : List Tally} {k a j : ℕ},
    a ≤ k → j < xs.length → (xs[j]?).getD ([] : Tally) ≠ [] →
    k + j ≤ leadFromNat xs k a := by
  intro xs
  induction xs with
  | nil =>
    intro k a j _ hj _
    simp at hj
  | cons t ts ih =>
    intro k a j hak hj hget
    cases j with
    | zero =>
      have ht : nonemptyTally t = true := by
        have h0 : (t :: ts)[0]?.getD ([] : Tally) = t := by simp
        rw [h0] at hget
        exact nonemptyTally_eq_true_iff.mpr hget
      show k + 0 ≤ leadFromNat ts (k + 1) (if nonemptyTally t then k else a)
      rw [if_pos ht]
      simpa using le_leadFromNat (xs := ts) (k := k + 1) (a := k) (Nat.le_succ k)
    | succ j =>
      have hj' : j < ts.length := by simpa using hj
      have hget' : (ts[j]?).getD ([] : Tally) ≠ [] := by
        have h1 : ((t :: ts)[j + 1]?).getD ([] : Tally) =
            (ts[j]?).getD ([] : Tally) := by
          simp [List.getElem?_cons_succ]
        rw [h1] at hget; exact hget
      show k + (j + 1) ≤ leadFromNat ts (k + 1) (if nonemptyTally t then k else a)
      by_cases ht : nonemptyTally t
      · rw [if_pos ht]
        have := ih (k := k + 1) (a := k) (Nat.le_succ k) hj' hget'
        omega
      · rw [if_neg ht]
        have := ih (k := k + 1) (a := a) (le_trans hak (Nat.le_succ k)) hj' hget'
        omega

/-! ## Readback on polynomial coefficient lists -/

theorem coeff_ne_zero_of_tally_ne_nil {f : (ZMod p)[X]} {j : ℕ}
    (h : tally (f.coeff j).val ≠ []) : f.coeff j ≠ 0 := by
  have hv : (f.coeff j).val ≠ 0 := by
    intro hv0
    apply h
    simp [tally, hv0]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp.ne'⟩
  intro h0
  apply hv
  rw [h0]
  simp

/-- **`leadT` on a polynomial coefficient list is `tally f.natDegree`**:
if `f.natDegree < n`, the largest index `< n` with `(f.coeff j).val ≠ 0`
is `f.natDegree` (for `f = 0` the list is all empty tallies and both
sides are `tally 0`). -/
theorem leadT_ofFn (f : (ZMod p)[X]) {n : ℕ} (hdeg : f.natDegree < n) :
    leadT (List.ofFn (fun i : Fin n => tally (f.coeff i.val).val)) =
      tally f.natDegree := by
  apply tally_eq_of_length
  rw [leadT_length, tally_length]
  set xs := List.ofFn (fun i : Fin n => tally (f.coeff i.val).val) with hxs
  have hlen : xs.length = n := by simp [hxs]
  have hget : ∀ j, j < n → (xs[j]?).getD ([] : Tally) =
      tally (f.coeff j).val := by
    intro j hj
    have h1 : xs[j]? = some (tally (f.coeff j).val) := by
      simp [hxs, List.getElem?_ofFn, hj]
    rw [h1]; rfl
  by_cases hf : f = 0
  · subst hf
    have hall : ∀ t ∈ xs, t = ([] : Tally) := by
      intro t ht
      rw [hxs, List.mem_ofFn] at ht
      obtain ⟨i, rfl⟩ := ht
      simp [tally]
    rw [leadFromNat_eq_of_all_nil hall]
    simp
  · -- lower bound: index `f.natDegree` itself is nonempty
    have hne : (xs[f.natDegree]?).getD ([] : Tally) ≠ [] := by
      rw [hget f.natDegree hdeg]
      intro hnil
      have hv : (f.coeff f.natDegree).val = 0 := by
        have hlen := congrArg List.length hnil
        simpa using hlen
      have hcoeffne : f.coeff f.natDegree ≠ 0 := by
        rw [coeff_natDegree]
        exact leadingCoeff_ne_zero.mpr hf
      apply hcoeffne
      have hp : 0 < p := (Fact.out : p.Prime).pos
      haveI : NeZero p := ⟨hp.ne'⟩
      have hcast : ((f.coeff f.natDegree).val : ZMod p) =
          f.coeff f.natDegree := ZMod.natCast_zmod_val _
      rw [hv] at hcast
      simp only [Nat.cast_zero] at hcast
      exact hcast.symm
    have hlower : f.natDegree ≤ leadFromNat xs 0 0 := by
      have := le_leadFromNat_of_nonempty (xs := xs) (k := 0) (a := 0)
        (j := f.natDegree) le_rfl (by rw [hlen]; exact hdeg) hne
      simpa using this
    -- upper bound from the spec
    have hupper : leadFromNat xs 0 0 ≤ f.natDegree := by
      rcases leadFromNat_spec (xs := xs) (k := 0) (a := 0) le_rfl with
        h | ⟨j, hj, hgetj, heq⟩
      · omega
      · rw [hlen] at hj
        rw [hget j hj] at hgetj
        have hcoeff : f.coeff j ≠ 0 := coeff_ne_zero_of_tally_ne_nil hgetj
        have hjle : j ≤ f.natDegree := by
          by_contra hgt
          push_neg at hgt
          exact hcoeff (coeff_eq_zero_of_natDegree_lt hgt)
        omega
    exact le_antisymm hupper hlower

/-- Length form of the readback. -/
theorem leadT_ofFn_length (f : (ZMod p)[X]) {n : ℕ} (hdeg : f.natDegree < n) :
    (leadT (List.ofFn (fun i : Fin n => tally (f.coeff i.val).val))).length =
      f.natDegree := by
  rw [leadT_ofFn f hdeg, tally_length]

#print axioms leadT_poly
#print axioms leadT_length
#print axioms leadT_ofFn
#print axioms leadT_ofFn_length

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
