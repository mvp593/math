/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeIncident
import AdaptiveNativeStrokeSupport
import Mathlib.Data.List.Sort

/-!
# Stroke-minor coordinates: `Poly` from a `Bool` mask to active/inactive
# coordinate tallies

Per chapters 03–04 of `intmult-handoff/completion-proof` (nested rectangle
keys for stage routes are generated in increasing coordinate order; the
anchor is the first active coordinate), this file builds, for *arbitrary*
`h p` (no hardcoded values):

* `coordsStep ((idx, acc), b)`: one fold step — append the current ordinal
  tally `idx` to the active list on `b = true`, else to the inactive list;
  `idx` advances by `() :: ·`;
* `coordsTally`: the `Poly.fold_left` fold of `coordsStep` over a mask
  `List Bool`, returning the pair of tallies of ordinal positions;
* Correctness on `maskOfSupport s`:
  - active list equals
    `(StrokeIncident.Incidence.coords (fun i => i ∈ s.val)).map
      (fun j => tally j.val.val)`;
  - inactive list equals
    `(StrokeIncident.Incidence.coords (fun i => i ∉ s.val)).map
      (fun j => tally j.val.val)`;
* Anchor decomposition: the active list's head is
  `tally (FarRectangles.anchor hp s).val.val`, and its tail equals
  `(StrokeIncident.Incidence.coords
     (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
    (fun j => tally j.val.val)`;
* Polynomiality: `coordsStep` and `coordsTally` are `Poly`.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.CoordsPoly

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open AdaptiveTape.StrokeMinor.Incidence
open AdaptiveTape.StrokeMinor.SupportCover

set_option maxHeartbeats 850000

noncomputable section

variable {h p : ℕ} {hp : 0 < p}

/-! ## Max entry length helper -/

/-- Maximum tally length in a list (`0` for `[]`). -/
def maxTallyLen (l : List Tally) : ℕ := (l.map List.length).foldr max 0

theorem tally_eq_len (t : Tally) : t = tally t.length := by
  apply List.eq_replicate_iff.mpr
  simp [tally]

theorem length_le_maxTallyLen {t : Tally} {l : List Tally} (ht : t ∈ l) :
    t.length ≤ maxTallyLen l := by
  induction l with
  | nil => simp at ht
  | cons a l ih =>
    unfold maxTallyLen
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | h
    · exact Nat.le_max_left _ _
    · exact (ih h).trans (Nat.le_max_right _ _)

theorem maxTallyLen_le {l : List Tally} {M : ℕ}
    (h : ∀ t ∈ l, t.length ≤ M) : maxTallyLen l ≤ M := by
  induction l with
  | nil => simp [maxTallyLen]
  | cons a l ih =>
    unfold maxTallyLen
    simp only [List.map_cons, List.foldr_cons]
    exact max_le (h a List.mem_cons_self)
      (ih fun t ht => h t (List.mem_cons_of_mem a ht))

theorem maxTallyLen_append_singleton (l : List Tally) (x : Tally) :
    maxTallyLen (l ++ [x]) = max (maxTallyLen l) x.length := by
  induction l with
  | nil => simp [maxTallyLen]
  | cons a l ih =>
    have e1 : maxTallyLen ((a :: l) ++ [x]) = max a.length (maxTallyLen (l ++ [x])) := rfl
    have e2 : maxTallyLen (a :: l) = max a.length (maxTallyLen l) := rfl
    show maxTallyLen ((a :: l) ++ [x]) = _
    rw [e1, ih, e2]
    omega

theorem maxTallyLen_le_size (l : List Tally) : maxTallyLen l ≤ size l := by
  induction l with
  | nil => simp [maxTallyLen]
  | cons a l ih =>
    have e : maxTallyLen (a :: l) = max a.length (maxTallyLen l) := rfl
    rw [e, size_cons]
    have ha : a.length ≤ size a := by rw [size_tally]; omega
    have ih' : maxTallyLen l ≤ size a + size l + 1 :=
      ih.trans (by have := size_pos a; omega)
    exact max_le (by omega) ih'

/-! ## The fold step and the fold -/

/-- One step: state `(idx, (act, inact))`, reading a mask bit `b`.
Append the ordinal tally `idx` to the active or inactive accumulator,
and advance `idx` by one (`() :: ·`). -/
def coordsStep (q : (Tally × (List Tally × List Tally)) × Bool) :
    Tally × (List Tally × List Tally) :=
  bif q.2 then (() :: q.1.1, q.1.2.1 ++ [q.1.1], q.1.2.2)
  else (() :: q.1.1, q.1.2.1, q.1.2.2 ++ [q.1.1])

@[fun_prop]
theorem coordsStep_poly : Poly coordsStep := by
  unfold coordsStep
  fun_prop

/-- The coordinate conversion: fold `coordsStep` over the mask from
`([], ([], []))`, then return the two accumulator lists. -/
def coordsTally (mask : List Bool) : List Tally × List Tally :=
  (mask.foldl (fun s b => coordsStep (s, b))
    (([] : Tally), (([] : List Tally), ([] : List Tally)))).2

/-! ## Invariants of the fold -/

theorem foldl_coordsStep_fst_length :
    ∀ (bs : List Bool) (s : Tally × (List Tally × List Tally)),
      (bs.foldl (fun s b => coordsStep (s, b)) s).1.length =
        s.1.length + bs.length := by
  intro bs
  induction bs with
  | nil => intro s; simp
  | cons b bs ih =>
    intro s
    show (bs.foldl (fun s b => coordsStep (s, b)) (coordsStep (s, b))).1.length = _
    rw [ih]
    cases b <;> simp [coordsStep] <;> omega

theorem foldl_coordsStep_lists_length :
    ∀ (bs : List Bool) (s : Tally × (List Tally × List Tally)),
      (bs.foldl (fun s b => coordsStep (s, b)) s).2.1.length +
        (bs.foldl (fun s b => coordsStep (s, b)) s).2.2.length =
          s.2.1.length + s.2.2.length + bs.length := by
  intro bs
  induction bs with
  | nil => intro s; simp
  | cons b bs ih =>
    intro s
    have hstep : (coordsStep (s, b)).2.1.length + (coordsStep (s, b)).2.2.length =
        s.2.1.length + s.2.2.length + 1 := by
      cases b <;> simp [coordsStep] <;> omega
    have hst := ih (coordsStep (s, b))
    rw [hstep] at hst
    have e : ((b :: bs).foldl (fun s b => coordsStep (s, b)) s) =
        bs.foldl (fun s b => coordsStep (s, b)) (coordsStep (s, b)) := rfl
    rw [e]
    simp only [List.length_cons]
    omega

/-- Strengthened entry bound: every entry in either accumulator after the
fold has length at most `max M₀ (idx.length + bs.length)` where `M₀` is the
max entry length in the initial accumulators. -/
theorem foldl_coordsStep_entry_bound :
    ∀ (bs : List Bool) (s : Tally × (List Tally × List Tally)) (t : Tally),
      t ∈ (bs.foldl (fun s b => coordsStep (s, b)) s).2.1 ∨
        t ∈ (bs.foldl (fun s b => coordsStep (s, b)) s).2.2 →
      t.length ≤ max (max (maxTallyLen s.2.1) (maxTallyLen s.2.2))
        (s.1.length + bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro s t ht
    rcases ht with ht | ht
    · have h1 := length_le_maxTallyLen ht
      have h2 : maxTallyLen s.2.1 ≤
          max (max (maxTallyLen s.2.1) (maxTallyLen s.2.2)) (s.1.length + ([] : List Bool).length) :=
        le_max_of_le_left (Nat.le_max_left _ _)
      exact h1.trans h2
    · have h1 := length_le_maxTallyLen ht
      have h2 : maxTallyLen s.2.2 ≤
          max (max (maxTallyLen s.2.1) (maxTallyLen s.2.2)) (s.1.length + ([] : List Bool).length) :=
        le_max_of_le_left (Nat.le_max_right _ _)
      exact h1.trans h2
  | cons b bs ih =>
    intro s t ht
    have hstepbound :
        max (max (maxTallyLen (coordsStep (s, b)).2.1)
            (maxTallyLen (coordsStep (s, b)).2.2))
          ((coordsStep (s, b)).1.length + bs.length) ≤
        max (max (maxTallyLen s.2.1) (maxTallyLen s.2.2))
          (s.1.length + (b :: bs).length) := by
      have hidx : (coordsStep (s, b)).1.length = s.1.length + 1 := by
        cases b <;> simp [coordsStep]
      have hlen : (b :: bs).length = bs.length + 1 := rfl
      rw [hidx, hlen]
      cases b with
      | true =>
        show max (max (maxTallyLen ((coordsStep (s, true)).2.1)) (maxTallyLen ((coordsStep (s, true)).2.2)))
            (s.1.length + 1 + bs.length) ≤ _
        have e1 : (coordsStep (s, true)).2.1 = s.2.1 ++ [s.1] := rfl
        have e2 : (coordsStep (s, true)).2.2 = s.2.2 := rfl
        rw [e1, e2, maxTallyLen_append_singleton]
        omega
      | false =>
        show max (max (maxTallyLen ((coordsStep (s, false)).2.1)) (maxTallyLen ((coordsStep (s, false)).2.2)))
            (s.1.length + 1 + bs.length) ≤ _
        have e1 : (coordsStep (s, false)).2.1 = s.2.1 := rfl
        have e2 : (coordsStep (s, false)).2.2 = s.2.2 ++ [s.1] := rfl
        rw [e1, e2, maxTallyLen_append_singleton]
        omega
    exact (ih (coordsStep (s, b)) t ht).trans hstepbound

/-! ## `Poly` for the fold -/

private theorem costSum_const (c : ℕ) (l : List Tally) :
    costSum (fun _ : Tally => c) l = l.length * c := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [costSum_cons, ih, List.length_cons]; ring

theorem coordsFold_bound (s : List Bool × (Tally × (List Tally × List Tally)))
    (l : List Bool) (hl : l <+: s.1) :
    size (l.foldl (fun x b => coordsStep (x, b)) s.2) ≤ 20 * (size s + 1) ^ 2 := by
  have h1 := foldl_coordsStep_fst_length l s.2
  have h2 := foldl_coordsStep_lists_length l s.2
  have hlen : l.length ≤ size s := by
    have hle := hl.length_le
    have hs := costSum_le_length_size s.1
    simp only [size_prod] at hs ⊢
    omega
  set S := size s with hS
  have hidx : s.2.1.length ≤ S := by
    have e := size_tally s.2.1
    simp only [size_prod] at hS
    omega
  have hact_sz : size s.2.2.1 ≤ S := by
    have e := size_pos s.2.2.1
    simp only [size_prod] at hS
    omega
  have hin_sz : size s.2.2.2 ≤ S := by
    have e := size_pos s.2.2.2
    simp only [size_prod] at hS
    omega
  have hM_le : max (max (maxTallyLen s.2.2.1) (maxTallyLen s.2.2.2))
      (s.2.1.length + l.length) ≤ 3 * S := by
    have ha := (maxTallyLen_le_size s.2.2.1).trans hact_sz
    have hb := (maxTallyLen_le_size s.2.2.2).trans hin_sz
    omega
  set M := max (max (maxTallyLen s.2.2.1) (maxTallyLen s.2.2.2))
    (s.2.1.length + l.length) with hM
  set res := l.foldl (fun x b => coordsStep (x, b)) s.2 with hres
  have hentry : ∀ t : Tally, (t ∈ res.2.1 ∨ t ∈ res.2.2) → t.length ≤ M := by
    intro t ht
    have := foldl_coordsStep_entry_bound l s.2 t ht
    rw [hM]; exact this
  have hcost1 : costSum size res.2.1 ≤ res.2.1.length * (2 * M + 1) := by
    refine (costSum_le (s := res.2.1) (t := size) (u := fun _ => 2 * M + 1) ?_).trans_eq
      (costSum_const _ _)
    intro t ht
    rw [size_tally]
    have := hentry t (Or.inl ht)
    omega
  have hcost2 : costSum size res.2.2 ≤ res.2.2.length * (2 * M + 1) := by
    refine (costSum_le (s := res.2.2) (t := size) (u := fun _ => 2 * M + 1) ?_).trans_eq
      (costSum_const _ _)
    intro t ht
    rw [size_tally]
    have := hentry t (Or.inr ht)
    omega
  have hsz1 : size res.2.1 = res.2.1.length + costSum size res.2.1 + 1 :=
    (costSum_le_length_size res.2.1).symm
  have hsz2 : size res.2.2 = res.2.2.length + costSum size res.2.2 + 1 :=
    (costSum_le_length_size res.2.2).symm
  have hidxlen : res.1.length = s.2.1.length + l.length := h1
  have hlists : res.2.1.length + res.2.2.length =
      s.2.2.1.length + s.2.2.2.length + l.length := h2
  have hlen1 : s.2.2.1.length ≤ S := by
    have := costSum_le_length_size s.2.2.1
    omega
  have hlen2 : s.2.2.2.length ≤ S := by
    have := costSum_le_length_size s.2.2.2
    omega
  have hsize_res : size res = size res.1 + size res.2 + 1 := rfl
  have hsize_res2 : size res.2 = size res.2.1 + size res.2.2 + 1 := rfl
  rw [hsize_res, hsize_res2,
    show size res.1 = 2 * res.1.length + 1 from size_tally res.1]
  simp only [size_prod] at hS
  nlinarith [hcost1, hcost2, hsz1, hsz2, hidxlen, hlists, hlen, hlen1, hlen2,
    hidx, hM_le, hS, size_pos s.1, size_pos s.2.1, size_pos s.2.2.1, size_pos s.2.2.2,
    Nat.zero_le (size s)]

theorem coordsTally_poly : Poly coordsTally := by
  have hfold := Poly.fold_left (f := fun q : (Tally × (List Tally × List Tally)) × Bool =>
      coordsStep q) coordsStep_poly 20 2 coordsFold_bound
  have hstart : Poly (fun mask : List Bool =>
      (mask, (([] : Tally), (([] : List Tally), ([] : List Tally))))) := by fun_prop
  unfold coordsTally
  exact (hstart.compose hfold).sndCompose

/-! ## Correctness on a general mask, starting at offset `k` -/

/-- Natural shadow of the fold at offset `k`: pairs of ordinal lists. -/
def natShadow : List Bool → ℕ → List ℕ × List ℕ
  | [], _ => ([], [])
  | b :: bs, k =>
    bif b then ((k :: (natShadow bs (k + 1)).1), (natShadow bs (k + 1)).2)
    else ((natShadow bs (k + 1)).1, (k :: (natShadow bs (k + 1)).2))

theorem foldl_coordsStep_tally :
    ∀ (bs : List Bool) (k : ℕ) (act inact : List Tally),
      (bs.foldl (fun s b => coordsStep (s, b)) (tally k, act, inact)).2 =
        (act ++ (natShadow bs k).1.map tally, inact ++ (natShadow bs k).2.map tally) := by
  intro bs
  induction bs with
  | nil => intro k act inact; simp [natShadow]
  | cons b bs ih =>
    intro k act inact
    cases b with
    | true =>
      have e : coordsStep ((tally k, act, inact), true) =
          (tally (k + 1), act ++ [tally k], inact) := by simp [coordsStep, tally_succ]
      show (bs.foldl (fun s b => coordsStep (s, b)) (coordsStep ((tally k, act, inact), true))).2 = _
      rw [e, ih (k + 1) (act ++ [tally k]) inact]
      show (act ++ [tally k] ++ (natShadow bs (k + 1)).1.map tally,
          inact ++ (natShadow bs (k + 1)).2.map tally) =
        (act ++ (natShadow (true :: bs) k).1.map tally,
         inact ++ (natShadow (true :: bs) k).2.map tally)
      have h1 : (natShadow (true :: bs) k).1 = k :: (natShadow bs (k + 1)).1 := rfl
      have h2 : (natShadow (true :: bs) k).2 = (natShadow bs (k + 1)).2 := rfl
      rw [h1, h2]
      simp only [List.map_cons, List.append_assoc]
      rfl
    | false =>
      have e : coordsStep ((tally k, act, inact), false) =
          (tally (k + 1), act, inact ++ [tally k]) := by simp [coordsStep, tally_succ]
      show (bs.foldl (fun s b => coordsStep (s, b)) (coordsStep ((tally k, act, inact), false))).2 = _
      rw [e, ih (k + 1) act (inact ++ [tally k])]
      show (act ++ (natShadow bs (k + 1)).1.map tally,
          inact ++ [tally k] ++ (natShadow bs (k + 1)).2.map tally) =
        (act ++ (natShadow (false :: bs) k).1.map tally,
         inact ++ (natShadow (false :: bs) k).2.map tally)
      have h1 : (natShadow (false :: bs) k).1 = (natShadow bs (k + 1)).1 := rfl
      have h2 : (natShadow (false :: bs) k).2 = k :: (natShadow bs (k + 1)).2 := rfl
      rw [h1, h2]
      simp only [List.map_cons, List.append_assoc]
      rfl

/-- Membership characterization of the shadow lists at offset `k`:
`n ∈ (natShadow bs k).1` iff some position `j` with `bs[j] = true` has
`n = k + j`; symmetrically for the second list. -/
theorem mem_natShadow_fst :
    ∀ (bs : List Bool) (k n : ℕ),
      n ∈ (natShadow bs k).1 ↔ ∃ j, j < bs.length ∧ bs.getD j false = true ∧ n = k + j := by
  intro bs
  induction bs with
  | nil => intro k n; simp [natShadow]
  | cons b bs ih =>
    intro k n
    simp only [natShadow, List.length_cons]
    have ih' := ih (k + 1) n
    cases b with
    | true =>
      have e1 : (natShadow (true :: bs) k).1 = k :: (natShadow bs (k + 1)).1 := rfl
      have e2 : (natShadow (true :: bs) k).2 = (natShadow bs (k + 1)).2 := rfl
      show n ∈ k :: (natShadow bs (k + 1)).1 ↔ _
      rw [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨0, by simp, by simp, by omega⟩
        · obtain ⟨j, hj, hbj, hn⟩ := ih'.mp h
          exact ⟨j + 1, by simp [hj], by rw [List.getD_cons_succ]; exact hbj, by omega⟩
      · rintro ⟨j, hj, hbj, hn⟩
        cases j with
        | zero =>
          left
          simp at hbj ⊢
          omega
        | succ j =>
          right
          exact ih'.mpr ⟨j, by simpa using hj, by rw [List.getD_cons_succ] at hbj; exact hbj, by omega⟩
    | false =>
      have e1 : (natShadow (false :: bs) k).1 = (natShadow bs (k + 1)).1 := rfl
      show n ∈ (natShadow bs (k + 1)).1 ↔ _
      constructor
      · intro h
        obtain ⟨j, hj, hbj, hn⟩ := ih'.mp h
        exact ⟨j + 1, by simp [hj], by rw [List.getD_cons_succ]; exact hbj, by omega⟩
      · rintro ⟨j, hj, hbj, hn⟩
        cases j with
        | zero =>
          simp at hbj
        | succ j =>
          exact ih'.mpr ⟨j, by simpa using hj, by rw [List.getD_cons_succ] at hbj; exact hbj, by omega⟩

theorem mem_natShadow_snd :
    ∀ (bs : List Bool) (k n : ℕ),
      n ∈ (natShadow bs k).2 ↔ ∃ j, j < bs.length ∧ bs.getD j false = false ∧ n = k + j := by
  intro bs
  induction bs with
  | nil => intro k n; simp [natShadow]
  | cons b bs ih =>
    intro k n
    simp only [natShadow, List.length_cons]
    have ih' := ih (k + 1) n
    cases b with
    | true =>
      have e2 : (natShadow (true :: bs) k).2 = (natShadow bs (k + 1)).2 := rfl
      show n ∈ (natShadow bs (k + 1)).2 ↔ _
      constructor
      · intro h
        obtain ⟨j, hj, hbj, hn⟩ := ih'.mp h
        exact ⟨j + 1, by simp [hj], by rw [List.getD_cons_succ]; exact hbj, by omega⟩
      · rintro ⟨j, hj, hbj, hn⟩
        cases j with
        | zero =>
          simp at hbj
        | succ j =>
          exact ih'.mpr ⟨j, by simpa using hj, by rw [List.getD_cons_succ] at hbj; exact hbj, by omega⟩
    | false =>
      have e2 : (natShadow (false :: bs) k).2 = k :: (natShadow bs (k + 1)).2 := rfl
      show n ∈ k :: (natShadow bs (k + 1)).2 ↔ _
      rw [List.mem_cons]
      constructor
      · rintro (rfl | h)
        · exact ⟨0, by simp, by simp, by omega⟩
        · obtain ⟨j, hj, hbj, hn⟩ := ih'.mp h
          exact ⟨j + 1, by simp [hj], by rw [List.getD_cons_succ]; exact hbj, by omega⟩
      · rintro ⟨j, hj, hbj, hn⟩
        cases j with
        | zero =>
          left
          simp at hbj ⊢
          omega
        | succ j =>
          right
          exact ih'.mpr ⟨j, by simpa using hj, by rw [List.getD_cons_succ] at hbj; exact hbj, by omega⟩

/-- Pairwise (strictly increasing) for the shadow lists. -/
theorem pairwise_natShadow_fst :
    ∀ (bs : List Bool) (k : ℕ),
      ((natShadow bs k).1).Pairwise (· < ·) := by
  intro bs
  induction bs with
  | nil => intro k; simp [natShadow]
  | cons b bs ih =>
    intro k
    cases b with
    | true =>
      show ((k :: (natShadow bs (k + 1)).1)).Pairwise (· < ·)
      rw [List.pairwise_cons]
      refine ⟨?_, ih (k + 1)⟩
      intro a ha
      rw [mem_natShadow_fst] at ha
      obtain ⟨j, _, _, rfl⟩ := ha
      omega
    | false =>
      show ((natShadow bs (k + 1)).1).Pairwise (· < ·)
      exact ih (k + 1)

theorem pairwise_natShadow_snd :
    ∀ (bs : List Bool) (k : ℕ),
      ((natShadow bs k).2).Pairwise (· < ·) := by
  intro bs
  induction bs with
  | nil => intro k; simp [natShadow]
  | cons b bs ih =>
    intro k
    cases b with
    | true =>
      show ((natShadow bs (k + 1)).2).Pairwise (· < ·)
      exact ih (k + 1)
    | false =>
      show ((k :: (natShadow bs (k + 1)).2)).Pairwise (· < ·)
      rw [List.pairwise_cons]
      refine ⟨?_, ih (k + 1)⟩
      intro a ha
      rw [mem_natShadow_snd] at ha
      obtain ⟨j, _, _, rfl⟩ := ha
      omega

/-! ## The `coords` lists are strictly increasing -/

theorem pairwise_coords_val_aux (l : List (Fin h)) (hl : l.Pairwise (· < ·))
    (P : Fin h → Prop) [DecidablePred P] :
    ((l.filterMap (fun i => if hi : P i then some i else none)).map (fun i => i.val)).Pairwise (· < ·) := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.filterMap_cons]
    by_cases ha : P a
    · rw [dif_pos ha]
      simp only [List.map_cons]
      rw [List.pairwise_cons]
      refine ⟨?_, ih hl.2⟩
      intro x hx
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨z, hz, hz2⟩ := List.mem_filterMap.mp hy
      have hzmem : z ∈ l := by
        have hz2' : (if hi : P z then some z else none) = some y := hz2
        by_cases hzP : P z
        · rw [dif_pos hzP] at hz2'
          simp at hz2'
          exact hz
        · rw [dif_neg hzP] at hz2'
          simp at hz2'
      have hlt : a < z := hl.1 z hzmem
      have hy_eq : y = z := by
        by_cases hzP : P z
        · rw [dif_pos hzP] at hz2
          simp at hz2
          exact hz2.symm
        · rw [dif_neg hzP] at hz2
          simp at hz2
      rw [hy_eq]
      exact hlt
    · rw [dif_neg ha]
      exact ih hl.2

theorem pairwise_coords_val {P : Fin h → Prop} [DecidablePred P] :
    ((coords P).map (fun j => j.val.val)).Pairwise (· < ·) := by
  unfold coords
  rw [List.map_filterMap]
  have haux := pairwise_coords_val_aux (List.finRange h) (List.sortedLT_finRange h).pairwise P
  have heq : (List.finRange h).filterMap
        (fun i => Option.map (fun j : {i // P i} => j.val.val)
          (if hi : P i then some ⟨i, hi⟩ else none)) =
      ((List.finRange h).filterMap (fun i => if hi : P i then some i else none)).map
        (fun i => i.val) := by
    rw [List.map_filterMap]
    apply List.filterMap_congr
    intro i _
    by_cases hi : P i <;> simp [hi]
  rw [heq]
  exact haux

theorem pairwise_coords_erase_val {s : Finset (Fin h)} {a : Fin h} :
    (((coords (fun i => i ∈ s.erase a)).map (fun j => j.val.val))).Pairwise (· < ·) :=
  pairwise_coords_val

/-! ## Correctness on `maskOfSupport s` -/

theorem coordsTally_maskOfSupport_fst (s : FarRectangles.Support h p) :
    (coordsTally (maskOfSupport s)).1 =
      (coords (fun i => i ∈ s.val)).map (fun j => tally j.val.val) := by
  have hfold := foldl_coordsStep_tally (maskOfSupport s) 0 [] []
  have hct : coordsTally (maskOfSupport s) =
      ((natShadow (maskOfSupport s) 0).1.map tally,
       (natShadow (maskOfSupport s) 0).2.map tally) := by
    simp only [coordsTally]
    have e : (([] : Tally), (([] : List Tally), ([] : List Tally))) =
        (tally 0, ([] : List Tally), ([] : List Tally)) := by simp [tally]
    rw [e, hfold]
    simp
  rw [hct]
  simp only [Prod.fst]
  have hnat_eq : (natShadow (maskOfSupport s) 0).1 =
      (coords (fun i => i ∈ s.val)).map (fun j => j.val.val) := by
    apply List.Pairwise.eq_of_mem_iff (pairwise_natShadow_fst _ _) pairwise_coords_val
    intro n
    constructor
    · intro hn
      rw [mem_natShadow_fst] at hn
      obtain ⟨j, hj, hbj, hn0⟩ := hn
      have hjh : j < h := by
        have hlen : (maskOfSupport s).length = h := by simp [maskOfSupport]
        omega
      have htrue : (⟨j, hjh⟩ : Fin h) ∈ s.val := by
        have hget : (maskOfSupport s).getD j false = decide (⟨j, hjh⟩ ∈ s.val) := by
          have hlen : (maskOfSupport s).length = h := by simp [maskOfSupport]
          have hjlen : j < (maskOfSupport s).length := by omega
          rw [List.getD_eq_getElem (l := maskOfSupport s) (d := false) hjlen]
          simp [maskOfSupport]
        rw [hget] at hbj
        exact decide_eq_true_eq.mp hbj
      simp only [List.mem_map]
      refine ⟨⟨⟨j, hjh⟩, htrue⟩, ?_, by simp [hn0]⟩
      unfold coords
      exact List.mem_filterMap.mpr ⟨⟨j, hjh⟩, List.mem_finRange _, by simp [htrue]⟩
    · intro hn
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
      have hjmem : j.val ∈ s.val := j.property
      rw [mem_natShadow_fst]
      refine ⟨j.val.val, by simp [maskOfSupport, j.val.isLt], ?_, by simp⟩
      simp [maskOfSupport, hjmem]
  rw [hnat_eq]
  simp [List.map_map]

theorem coordsTally_maskOfSupport_snd (s : FarRectangles.Support h p) :
    (coordsTally (maskOfSupport s)).2 =
      (coords (fun i => i ∉ s.val)).map (fun j => tally j.val.val) := by
  have hfold := foldl_coordsStep_tally (maskOfSupport s) 0 [] []
  have hct : coordsTally (maskOfSupport s) =
      ((natShadow (maskOfSupport s) 0).1.map tally,
       (natShadow (maskOfSupport s) 0).2.map tally) := by
    simp only [coordsTally]
    have e : (([] : Tally), (([] : List Tally), ([] : List Tally))) =
        (tally 0, ([] : List Tally), ([] : List Tally)) := by simp [tally]
    rw [e, hfold]
    simp
  rw [hct]
  simp only [Prod.snd]
  have hnat_eq : (natShadow (maskOfSupport s) 0).2 =
      (coords (fun i => i ∉ s.val)).map (fun j => j.val.val) := by
    apply List.Pairwise.eq_of_mem_iff (pairwise_natShadow_snd _ _) pairwise_coords_val
    intro n
    constructor
    · intro hn
      rw [mem_natShadow_snd] at hn
      obtain ⟨j, hj, hbj, hn0⟩ := hn
      have hjh : j < h := by
        have hlen : (maskOfSupport s).length = h := by simp [maskOfSupport]
        omega
      have hfalse : (⟨j, hjh⟩ : Fin h) ∉ s.val := by
        have hget : (maskOfSupport s).getD j false = decide (⟨j, hjh⟩ ∈ s.val) := by
          have hlen : (maskOfSupport s).length = h := by simp [maskOfSupport]
          have hjlen : j < (maskOfSupport s).length := by omega
          rw [List.getD_eq_getElem (l := maskOfSupport s) (d := false) hjlen]
          simp [maskOfSupport]
        rw [hget] at hbj
        intro hm
        simp [hm] at hbj
      simp only [List.mem_map]
      refine ⟨⟨⟨j, hjh⟩, hfalse⟩, ?_, by simp [hn0]⟩
      unfold coords
      exact List.mem_filterMap.mpr ⟨⟨j, hjh⟩, List.mem_finRange _, by simp [hfalse]⟩
    · intro hn
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
      have hjmem : j.val ∉ s.val := j.property
      rw [mem_natShadow_snd]
      refine ⟨j.val.val, by simp [maskOfSupport, j.val.isLt], ?_, by simp⟩
      simp [maskOfSupport, hjmem]
  rw [hnat_eq]
  simp [List.map_map]

/-! ## Anchor head/tail decomposition -/

/-- The anchor value is the minimum active coordinate: every active
coordinate is at least the anchor, and the anchor itself is active. -/
theorem anchor_le (s : FarRectangles.Support h p) (i : Fin h) (hi : i ∈ s.val) :
    (FarRectangles.anchor hp s).val ≤ i := by
  unfold FarRectangles.anchor
  exact Finset.min'_le s.val i hi

theorem coordsTally_maskOfSupport_anchor (s : FarRectangles.Support h p) :
    ∃ tail : List Tally,
      (coordsTally (maskOfSupport s)).1 =
        tally (FarRectangles.anchor hp s).val.val :: tail ∧
      tail = (coords (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
        (fun j => tally j.val.val) := by
  rw [coordsTally_maskOfSupport_fst]
  set a := (FarRectangles.anchor hp s).val with ha
  have ha_mem : a ∈ s.val := (FarRectangles.anchor hp s).property
  -- Work on the ℕ-list `L = coords.map val`.  It is Pairwise (<), and `a.val ∈ L`.
  set L : List ℕ := (coords (fun i => i ∈ s.val)).map (fun j => j.val.val) with hL
  have hpairL : L.Pairwise (· < ·) := pairwise_coords_val
  have haL : a.val ∈ L := by
    apply List.mem_map.mpr
    exact ⟨⟨a, ha_mem⟩, mem_coords ⟨a, ha_mem⟩, rfl⟩
  have hneL : L ≠ [] := by
    intro hempty; rw [hempty] at haL; simp at haL
  obtain ⟨hdN, tlN, hdecompL⟩ := List.exists_cons_of_ne_nil hneL
  have hhd_le : ∀ n ∈ tlN, hdN < n := (List.pairwise_cons.mp (hdecompL ▸ hpairL)).1
  have hhd_eq_a : hdN = a.val := by
    rcases List.mem_cons.mp (hdecompL ▸ haL) with h | h
    · exact h.symm
    · exfalso
      have hmin : a.val ≤ hdN := by
        have hmem_hd : hdN ∈ L := by rw [hdecompL]; exact List.mem_cons_self
        obtain ⟨j, hj, hjN⟩ := List.mem_map.mp hmem_hd
        have hjactive : j.val ∈ s.val := j.property
        have hle : a ≤ j.val := Finset.min'_le s.val j.val hjactive
        have : a.val ≤ j.val.val := hle
        omega
      have := hhd_le a.val h
      omega
  subst hhd_eq_a
  -- Hence `L = a.val :: tlN` where `tlN` is exactly the erase-coords list.
  have htl_eq : tlN = (coords (fun i => i ∈ s.val.erase a)).map (fun j => j.val.val) := by
    have hp_tl : tlN.Pairwise (· < ·) := (List.pairwise_cons.mp (hdecompL ▸ hpairL)).2
    apply List.Pairwise.eq_of_mem_iff hp_tl pairwise_coords_val
    intro n
    constructor
    · intro hn
      have hnL : n ∈ L := by rw [hdecompL]; exact List.mem_cons_of_mem _ hn
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hnL
      have hjne : j.val ≠ a := by
        intro hjeq
        have : j.val.val = a.val := by rw [hjeq]
        have hlt := hhd_le j.val.val hn
        omega
      apply List.mem_map.mpr
      refine ⟨⟨j.val, Finset.mem_erase.mpr ⟨hjne, j.property⟩⟩, ?_, rfl⟩
      unfold coords
      exact List.mem_filterMap.mpr ⟨j.val, List.mem_finRange _,
        by simp [Finset.mem_erase.mpr ⟨hjne, j.property⟩]⟩
    · intro hn
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hn
      have hjactive : j.val ∈ s.val := (Finset.mem_erase.mp j.property).2
      have hjne : j.val ≠ a := (Finset.mem_erase.mp j.property).1
      have hnL : j.val.val ∈ L := by
        apply List.mem_map.mpr
        exact ⟨⟨j.val, hjactive⟩, mem_coords ⟨j.val, hjactive⟩, rfl⟩
      rw [hdecompL] at hnL
      rcases List.mem_cons.mp hnL with h | h
      · exfalso
        apply hjne
        exact Fin.ext h
      · exact h
  refine ⟨tlN.map tally, ?_, ?_⟩
  · -- (coords...).map tally = L.map tally = (a.val :: tlN).map tally
    show (coords (fun i => i ∈ s.val)).map (fun j => tally j.val.val) =
      tally a.val :: tlN.map tally
    have e : (coords (fun i => i ∈ s.val)).map (fun j => tally j.val.val) = L.map tally := by
      simp [hL, List.map_map]
    rw [e, hdecompL]
    simp
  · show tlN.map tally =
      (coords (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
        (fun j => tally j.val.val)
    have e2 : (coords (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
        (fun j => tally j.val.val) =
        ((coords (fun i => i ∈ s.val.erase a)).map (fun j => j.val.val)).map tally := by
      rw [ha]
      simp [List.map_map]
    rw [e2, ← htl_eq]

/-- Headline: `Poly` conversion, exact on `maskOfSupport s` for the active
and inactive lists, with the anchor head/tail decomposition. -/
theorem coords_main (s : FarRectangles.Support h p) :
    Poly coordsTally ∧
    (coordsTally (maskOfSupport s)).1 =
      (coords (fun i => i ∈ s.val)).map (fun j => tally j.val.val) ∧
    (coordsTally (maskOfSupport s)).2 =
      (coords (fun i => i ∉ s.val)).map (fun j => tally j.val.val) ∧
    ∃ tail : List Tally,
      (coordsTally (maskOfSupport s)).1 =
        tally (FarRectangles.anchor hp s).val.val :: tail ∧
      tail = (coords (fun i => i ∈ s.val.erase (FarRectangles.anchor hp s).val)).map
        (fun j => tally j.val.val) := by
  exact ⟨coordsTally_poly, coordsTally_maskOfSupport_fst s,
    coordsTally_maskOfSupport_snd s, coordsTally_maskOfSupport_anchor s⟩

#print axioms coordsStep_poly
#print axioms coordsTally_poly
#print axioms coordsTally_maskOfSupport_fst
#print axioms coordsTally_maskOfSupport_snd
#print axioms coordsTally_maskOfSupport_anchor
#print axioms coords_main

end
end AdaptiveTape.StrokeMinor.CoordsPoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
