/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeStageRoute

/-! # Ordinal source ranks for `StageRoute.partials` prepare/align

For the actual `Interchange.StageRoute.partials` program (prepare route
`L → L ⊕ Endpoint r false`, then align route
`L ⊕ Endpoint r false → L ⊕ (Q × Endpoint r false)`, then `partialTable`),
this file gives the tally (`rank`) index of each route's source in a bank
listed by sum-append (`Sum.inl` block first, then `Sum.inr` block) and, for
the align block, by product (`Q × Endpoint`).

Generic core (all types/parameters vary, arbitrary ordered lists, in
particular lists permuting `Finset.univ.toList`):

* `rank xs a` is the first index of `a` in `xs` (`xs.length` if absent);
  `rank_get`/`get_rank` are its two `List.get` inversions on nodup lists.
* `rank_append_left`, `rank_append_right`: offsets in sum-append banks.
* `get_prodBank`, `rank_prodBank`: the product offset
  `rank xs a * ys.length + rank ys b` in `xs ×ˢ ys`.

Stage specialisation: `prepareRank` is the index of `.inr e` in the
prepare-output bank, `alignRank` the index of `.inr (j, e)` in the
align-output bank, with explicit `get` inverse equations at those indices,
and the align source `.inr e` ranked in the prepare-output bank.
No `Poly`/price execution is claimed. -/

namespace AdaptiveTape.StrokeMinor.PrepareOrder35

open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute

noncomputable section

/-! ## Generic rank on an ordered list -/

/-- First index of `a` in `xs`, or `xs.length` when absent. -/
def rank {α : Type} [DecidableEq α] : List α → α → ℕ
  | [], _ => 0
  | y :: ys, a => if a = y then 0 else rank ys a + 1

theorem rank_cons_eq {α : Type} [DecidableEq α] (a : α) (ys : List α) :
    rank (a :: ys) a = 0 := by
  simp [rank]

theorem rank_cons_ne {α : Type} [DecidableEq α] {a y : α} (h : a ≠ y) (ys : List α) :
    rank (y :: ys) a = rank ys a + 1 := by
  simp [rank, h]

/-- `List.get` inverse, forward: the entry at `rank xs a` is `a`. -/
theorem get_rank {α : Type} [DecidableEq α] {xs : List α} {a : α}
    (h : rank xs a < xs.length) : xs[rank xs a] = a := by
  induction xs with
  | nil => simp [rank] at h
  | cons y ys ih =>
    by_cases hy : a = y
    · subst hy
      simp [rank_cons_eq]
    · have h' : rank ys a < ys.length := by
        have hh := h
        rw [rank_cons_ne hy] at hh
        simp only [List.length_cons] at hh ⊢
        omega
      simp only [rank_cons_ne hy, List.getElem_cons_succ]
      exact ih h'

/-- `List.get` inverse, backward: on a nodup list, `rank` of the entry at
index `i` is `i` itself. -/
theorem rank_get {α : Type} [DecidableEq α] {xs : List α} (hxs : xs.Nodup)
    (i : Fin xs.length) : rank xs (xs.get i) = i.val := by
  induction xs with
  | nil => exact absurd i.isLt (by simp)
  | cons y ys ih =>
    obtain ⟨hy0, hy1⟩ := List.nodup_cons.mp hxs
    cases i with
    | mk i hi =>
      cases i with
      | zero =>
        simp only [List.get_cons_zero] at *
        rw [List.get_eq_getElem, List.getElem_cons_zero]
        exact rank_cons_eq _ _
      | succ n =>
        have hlt : n < ys.length := by
          simp only [List.length_cons] at hi
          omega
        have hget : (y :: ys).get ⟨n + 1, hi⟩ = ys.get ⟨n, hlt⟩ := by
          rw [List.get_eq_getElem, List.getElem_cons_succ,
            List.get_eq_getElem]
        have hne : ys.get ⟨n, hlt⟩ ≠ y := by
          intro hbad
          apply hy0
          rw [← hbad]
          exact List.get_mem _ _
        rw [hget, rank_cons_ne hne, ih hy1 ⟨n, hlt⟩]

theorem rank_lt_length_iff_mem {α : Type} [DecidableEq α] {xs : List α} {a : α} :
    rank xs a < xs.length ↔ a ∈ xs := by
  induction xs with
  | nil => simp [rank]
  | cons y ys ih =>
    by_cases hy : a = y
    · subst hy
      simp [rank_cons_eq]
    · rw [rank_cons_ne hy]
      simp only [List.length_cons, List.mem_cons, hy, false_or]
      constructor
      · intro h
        have : rank ys a < ys.length := by omega
        exact ih.mp this
      · intro h
        have := ih.mpr h
        omega

/-- Rank is injective on a nodup list: equal ranks of present elements
force the elements equal (both are the entry at that index). -/
theorem eq_of_rank_eq_of_nodup {α : Type} [DecidableEq α] {xs : List α}
    (hxs : xs.Nodup) {a b : α} (ha : a ∈ xs) (hb : b ∈ xs)
    (h : rank xs a = rank xs b) : a = b := by
  have ha' : rank xs a < xs.length := rank_lt_length_iff_mem.mpr ha
  have hb' : rank xs b < xs.length := rank_lt_length_iff_mem.mpr hb
  have e1 := get_rank ha'
  have e2 := get_rank hb'
  simp only [h] at e1
  exact e1.symm.trans e2

/-! ## Append offsets (sum banks) -/

theorem rank_append_left {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (ha : a ∈ xs) : rank (xs ++ ys) a = rank xs a := by
  induction xs with
  | nil => simp at ha
  | cons y ys' ih =>
    by_cases hy : a = y
    · subst hy
      simp [rank_cons_eq]
    · have hmem : a ∈ ys' := (List.mem_cons.mp ha).resolve_left hy
      show rank (y :: (ys' ++ ys)) a = rank (y :: ys') a
      rw [rank_cons_ne hy, rank_cons_ne hy, ih hmem]

theorem rank_append_right {α : Type} [DecidableEq α] {xs ys : List α} {a : α}
    (hax : a ∉ xs) (ha : a ∈ ys) :
    rank (xs ++ ys) a = xs.length + rank ys a := by
  induction xs with
  | nil => simp [ha]
  | cons y ys' ih =>
    have hy : a ≠ y := fun h => hax (h ▸ List.mem_cons_self (a := y) (l := ys'))
    have hax' : a ∉ ys' := fun h => hax (List.mem_cons_of_mem _ h)
    show rank (y :: (ys' ++ ys)) a = _
    rw [rank_cons_ne hy, ih hax']
    simp only [List.length_cons]
    omega

/-! ## Map ranks (inl/inr blocks) -/

theorem rank_map_inl {α β : Type} [DecidableEq α] [DecidableEq β]
    (xs : List α) (a : α) :
    rank (xs.map (Sum.inl : α → α ⊕ β)) (Sum.inl a) = rank xs a := by
  induction xs with
  | nil =>
    show rank (([] : List α).map (Sum.inl : α → α ⊕ β)) (Sum.inl a) = rank ([] : List α) a
    rfl
  | cons y ys ih =>
    by_cases hy : a = y
    · subst hy
      simp [rank_cons_eq]
    · have hne : (Sum.inl a : α ⊕ β) ≠ Sum.inl y :=
        fun h => hy (Sum.inl.inj h)
      show rank ((y :: ys).map (Sum.inl : α → α ⊕ β)) _ = _
      simp only [List.map_cons]
      rw [rank_cons_ne hne, ih, rank_cons_ne hy]

theorem rank_map_inr {α β : Type} [DecidableEq α] [DecidableEq β]
    (ys : List β) (b : β) :
    rank (ys.map (Sum.inr : β → α ⊕ β)) (Sum.inr b) = rank ys b := by
  induction ys with
  | nil =>
    show rank (([] : List β).map (Sum.inr : β → α ⊕ β)) (Sum.inr b) = rank ([] : List β) b
    rfl
  | cons y ys ih =>
    by_cases hy : b = y
    · subst hy
      simp [rank_cons_eq]
    · have hne : (Sum.inr b : α ⊕ β) ≠ Sum.inr y :=
        fun h => hy (Sum.inr.inj h)
      show rank ((y :: ys).map (Sum.inr : β → α ⊕ β)) _ = _
      simp only [List.map_cons]
      rw [rank_cons_ne hne, ih, rank_cons_ne hy]

/-- Sum-append bank: left block first, then right block. -/
def sumBank {α β : Type} (xs : List α) (ys : List β) : List (α ⊕ β) :=
  xs.map Sum.inl ++ ys.map Sum.inr

theorem rank_sumBank_inl {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β} {a : α} (ha : a ∈ xs) :
    rank (sumBank xs ys) (Sum.inl a) = rank xs a := by
  unfold sumBank
  rw [rank_append_left (List.mem_map_of_mem (f := Sum.inl) ha), rank_map_inl]

theorem rank_sumBank_inr {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β} {b : β} (hb : b ∈ ys) :
    rank (sumBank xs ys) (Sum.inr b) = xs.length + rank ys b := by
  unfold sumBank
  have hnot : (Sum.inr b : α ⊕ β) ∉ xs.map Sum.inl := by
    rw [List.mem_map]
    rintro ⟨a, _, h⟩
    cases h
  rw [rank_append_right hnot (List.mem_map_of_mem (f := Sum.inr) hb), rank_map_inr,
    List.length_map]

theorem get_sumBank_inl {α β : Type} {xs : List α} {ys : List β}
    (i : ℕ) (hi : i < xs.length) :
    (sumBank xs ys)[i]'(by
      unfold sumBank
      simp only [List.length_append, List.length_map]
      omega) = Sum.inl xs[i] := by
  unfold sumBank
  rw [List.getElem_append_left (by simpa using hi), List.getElem_map]

theorem get_sumBank_inr {α β : Type} {xs : List α} {ys : List β}
    (i : ℕ) (hi : i < ys.length) :
    (sumBank xs ys)[xs.length + i]'(by
      unfold sumBank
      simp [List.length_append, hi]) = Sum.inr ys[i] := by
  unfold sumBank
  rw [List.getElem_append_right (by simpa using Nat.le_add_right xs.length i)]
  simp only [List.length_map, Nat.add_sub_cancel_left]
  rw [List.getElem_map]

theorem nodup_sumBank {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (sumBank xs ys).Nodup := by
  unfold sumBank
  rw [List.nodup_append]
  refine ⟨hx.map (fun a b h => Sum.inl.inj h), hy.map (fun a b h => Sum.inr.inj h), ?_⟩
  rintro z hz z' hz' rfl
  rw [List.mem_map] at hz hz'
  obtain ⟨a, _, rfl⟩ := hz
  obtain ⟨b, _, h⟩ := hz'
  cases h

/-! ## Product offsets -/

theorem mul_add_lt_of_lt {i j X Y : ℕ} (hi : i < X) (hj : j < Y) :
    i * Y + j < X * Y := by
  have h1 : i * Y + j < (i + 1) * Y := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have h2 : (i + 1) * Y ≤ X * Y :=
    Nat.mul_le_mul (Nat.succ_le_of_lt hi) le_rfl
  exact lt_of_lt_of_le h1 h2

/-- Product bank in `List.product` (first-coordinate-major) order. -/
def prodBank {α β : Type} (xs : List α) (ys : List β) : List (α × β) :=
  xs ×ˢ ys

theorem get_prodBank {α β : Type} {xs : List α} {ys : List β}
    (i j : ℕ) (hi : i < xs.length) (hj : j < ys.length) :
    (prodBank xs ys)[i * ys.length + j]'(by
      unfold prodBank
      rw [List.length_product]
      exact mul_add_lt_of_lt hi hj) = (xs[i], ys[j]) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    show ((x :: xs) ×ˢ ys)[i * ys.length + j]'(by
      rw [List.length_product]
      exact mul_add_lt_of_lt hi hj) = _
    simp only [List.product_cons]
    cases i with
    | zero =>
      have hj' : j < (List.map (fun b => (x, b)) ys).length := by
        simpa using hj
      simp only [Nat.zero_mul, Nat.zero_add,
        List.getElem_append_left hj', List.getElem_map, List.getElem_cons_zero]
    | succ n =>
      have hidx : (n + 1) * ys.length + j = ys.length + (n * ys.length + j) := by ring
      have hlt : n < xs.length := by
        simp only [List.length_cons] at hi
        omega
      have hle : (List.map (fun b => (x, b)) ys).length ≤
          ys.length + (n * ys.length + j) := by simp
      simp only [hidx]
      rw [List.getElem_append_right hle]
      simp only [List.length_map, Nat.add_sub_cancel_left]
      have hrec := ih n hlt
      show (prodBank xs ys)[n * ys.length + j]'(by
        unfold prodBank
        rw [List.length_product]
        exact mul_add_lt_of_lt hlt hj) = _
      simp only [hrec, List.getElem_cons_succ]

theorem nodup_prodBank {α β : Type} {xs : List α} {ys : List β}
    (hx : xs.Nodup) (hy : ys.Nodup) : (prodBank xs ys).Nodup :=
  hx.product hy

/-- The entry at the product-rank index is the pair itself. -/
theorem get_prodBank_rank {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β} {a : α} {b : β} (ha : a ∈ xs) (hb : b ∈ ys) :
    (prodBank xs ys)[rank xs a * ys.length + rank ys b]'(by
      unfold prodBank
      rw [List.length_product]
      have h1 := rank_lt_length_iff_mem.mpr ha
      have h2 := rank_lt_length_iff_mem.mpr hb
      exact mul_add_lt_of_lt h1 h2) = (a, b) := by
  rw [get_prodBank _ _ (rank_lt_length_iff_mem.mpr ha) (rank_lt_length_iff_mem.mpr hb),
    get_rank (rank_lt_length_iff_mem.mpr ha), get_rank (rank_lt_length_iff_mem.mpr hb)]

/-- Product rank: `rank xs a * ys.length + rank ys b`, via the `List.get`
inverse on the nodup product bank. -/
theorem rank_prodBank {α β : Type} [DecidableEq α] [DecidableEq β]
    {xs : List α} {ys : List β} (hx : xs.Nodup) (hy : ys.Nodup)
    {a : α} {b : β} (ha : a ∈ xs) (hb : b ∈ ys) :
    rank (prodBank xs ys) (a, b) = rank xs a * ys.length + rank ys b := by
  have hlen : rank xs a * ys.length + rank ys b < (prodBank xs ys).length := by
    unfold prodBank
    rw [List.length_product]
    have h1 := rank_lt_length_iff_mem.mpr ha
    have h2 := rank_lt_length_iff_mem.mpr hb
    exact mul_add_lt_of_lt h1 h2
  have h := rank_get (nodup_prodBank hx hy) ⟨rank xs a * ys.length + rank ys b, hlen⟩
  rw [List.get_eq_getElem, get_prodBank_rank ha hb] at h
  exact h

/-! ## Permutation-of-univ ordered lists -/

theorem nodup_of_perm_univ {α : Type} [Fintype α] {l : List α}
    (hl : List.Perm l (Finset.univ : Finset α).toList) : l.Nodup :=
  hl.nodup_iff.mpr (Finset.nodup_toList _)

theorem mem_of_perm_univ {α : Type} [Fintype α] {l : List α}
    (hl : List.Perm l (Finset.univ : Finset α).toList) (a : α) : a ∈ l :=
  (List.Perm.mem_iff hl).mpr (Finset.mem_toList.mpr (Finset.mem_univ a))

/-! ## Actual `StageRoute.partials` routes and their source ranks -/

variable {L B Q H E : Type} [DecidableEq L] [DecidableEq B] [DecidableEq Q]
  [Fintype B] [Fintype L] [Fintype H] [Fintype Q]
  [AddCommGroup E] (r : B → Rectangle L) (I J : H → L)

/-- Prepare-route source function of `partials`: `.inr e` reads label `e.1`. -/
def prepareSrc : (L ⊕ Endpoint r false) → L := Sum.elim id Sigma.fst

/-- Prepare-route move function of `partials`. -/
def prepareMove : (L ⊕ Endpoint r false) → Move r Q I J :=
  Sum.elim (fun _ => Move.idle) Move.prepare

theorem prepareMove_inr (e : Endpoint r false) :
    prepareMove (Q := Q) r I J (Sum.inr e) = Move.prepare (Q := Q) e := rfl

theorem prepareSrc_inr (e : Endpoint r false) :
    prepareSrc r (Sum.inr e) = e.1 := rfl

/-- Align-route source function of `partials`: `.inr (j, e)` reads `.inr e`. -/
def alignSrc : (L ⊕ (Q × Endpoint r false)) → (L ⊕ Endpoint r false) :=
  Sum.map id Prod.snd

/-- Align-route move function of `partials`. -/
def alignMove : (L ⊕ (Q × Endpoint r false)) → Move r Q I J :=
  Sum.elim (fun _ => Move.idle) (fun (j, e) => Move.align j e)

theorem alignMove_inr (j : Q) (e : Endpoint r false) :
    alignMove (Q := Q) r I J (Sum.inr (j, e)) = Move.align (Q := Q) j e := rfl

theorem alignSrc_inr (j : Q) (e : Endpoint r false) :
    alignSrc r (Sum.inr (j, e)) = Sum.inr e := rfl

/-- `partials` is definitionally prepare-route, align-route, `partialTable`. -/
theorem partials_eq_slots :
    (partials (Q := Q) (E := E) r I J) =
      (((StageScript.Program.route (prepareSrc r) (prepareMove r I J)).seq
        (StageScript.Program.route (alignSrc r) (alignMove r I J))).seq
        (StageScript.Program.table (partialTable r))) := rfl

/-- Prepare-output bank: labels (inl block) then source endpoints (inr block),
each from an arbitrary permutation-of-univ list. -/
def prepareBank (Llist : List L) (Elist : List (Endpoint r false)) :
    List (L ⊕ Endpoint r false) :=
  sumBank Llist Elist

/-- Tally index of the prepare source `.inr e` in the prepare-output bank:
label-block offset plus the endpoint's own rank. -/
def prepareRank (Llist : List L) (Elist : List (Endpoint r false))
    (e : Endpoint r false) : ℕ :=
  rank (prepareBank r Llist Elist) (Sum.inr e)

theorem prepareRank_eq {Llist : List L} {Elist : List (Endpoint r false)}
    (hL : List.Perm Llist (Finset.univ : Finset L).toList)
    (hE : List.Perm Elist (Finset.univ : Finset (Endpoint r false)).toList)
    (e : Endpoint r false) :
    prepareRank r Llist Elist e = Llist.length + rank Elist e := by
  unfold prepareRank prepareBank
  rw [rank_sumBank_inr (mem_of_perm_univ hE e)]

theorem get_prepareRank {Llist : List L} {Elist : List (Endpoint r false)}
    (hL : List.Perm Llist (Finset.univ : Finset L).toList)
    (hE : List.Perm Elist (Finset.univ : Finset (Endpoint r false)).toList)
    (e : Endpoint r false) :
    (prepareBank r Llist Elist)[prepareRank r Llist Elist e]'(by
      rw [prepareRank_eq r hL hE e]
      unfold prepareBank sumBank
      simp [List.length_append, rank_lt_length_iff_mem.mpr (mem_of_perm_univ hE e)]) =
      Sum.inr e := by
  unfold prepareRank prepareBank
  simp only [rank_sumBank_inr (mem_of_perm_univ hE e)]
  rw [get_sumBank_inr _ (rank_lt_length_iff_mem.mpr (mem_of_perm_univ hE e))]
  congr 1
  exact get_rank (rank_lt_length_iff_mem.mpr (mem_of_perm_univ hE e))

/-- The label read by prepare for `.inr e` is `e.1`, at `rank Llist e.1`
in the input label bank. -/
theorem prepare_source_rank {Llist : List L} (e : Endpoint r false) :
    rank Llist (prepareSrc r (Sum.inr e)) = rank Llist e.1 := rfl

/-- Align-output bank: labels, then query×endpoint pairs in product order. -/
def alignBank (Llist : List L) (Qlist : List Q) (Elist : List (Endpoint r false)) :
    List (L ⊕ (Q × Endpoint r false)) :=
  sumBank Llist (Qlist ×ˢ Elist)

/-- Tally index of the align source `.inr (j, e)` in the align-output bank. -/
def alignRank (Llist : List L) (Qlist : List Q) (Elist : List (Endpoint r false))
    (j : Q) (e : Endpoint r false) : ℕ :=
  rank (alignBank r Llist Qlist Elist) (Sum.inr (j, e))

theorem alignRank_eq {Llist : List L} {Qlist : List Q}
    {Elist : List (Endpoint r false)}
    (hL : List.Perm Llist (Finset.univ : Finset L).toList)
    (hQ : List.Perm Qlist (Finset.univ : Finset Q).toList)
    (hE : List.Perm Elist (Finset.univ : Finset (Endpoint r false)).toList)
    (j : Q) (e : Endpoint r false) :
    alignRank r Llist Qlist Elist j e =
      Llist.length + (rank Qlist j * Elist.length + rank Elist e) := by
  unfold alignRank alignBank
  have hmem : (j, e) ∈ Qlist ×ˢ Elist :=
    List.mem_product.mpr ⟨mem_of_perm_univ hQ j, mem_of_perm_univ hE e⟩
  rw [rank_sumBank_inr hmem]
  congr 1
  change rank (prodBank Qlist Elist) (j, e) = _
  exact rank_prodBank (nodup_of_perm_univ hQ) (nodup_of_perm_univ hE)
    (mem_of_perm_univ hQ j) (mem_of_perm_univ hE e)

theorem get_alignRank {Llist : List L} {Qlist : List Q}
    {Elist : List (Endpoint r false)}
    (hL : List.Perm Llist (Finset.univ : Finset L).toList)
    (hQ : List.Perm Qlist (Finset.univ : Finset Q).toList)
    (hE : List.Perm Elist (Finset.univ : Finset (Endpoint r false)).toList)
    (j : Q) (e : Endpoint r false) :
    (alignBank r Llist Qlist Elist)[alignRank r Llist Qlist Elist j e]'(by
      rw [alignRank_eq r hL hQ hE j e]
      unfold alignBank sumBank
      simp only [List.length_append, List.length_map, List.length_product]
      have h1 := rank_lt_length_iff_mem.mpr (mem_of_perm_univ hQ j)
      have hE' := rank_lt_length_iff_mem.mpr (mem_of_perm_univ hE e)
      have h2 : rank Qlist j * Elist.length + rank Elist e <
          Qlist.length * Elist.length :=
        mul_add_lt_of_lt h1 hE'
      omega) =
      Sum.inr (j, e) := by
  have hmem : (j, e) ∈ Qlist ×ˢ Elist :=
    List.mem_product.mpr ⟨mem_of_perm_univ hQ j, mem_of_perm_univ hE e⟩
  unfold alignRank alignBank
  simp only [rank_sumBank_inr hmem]
  rw [get_sumBank_inr _ (by
    change rank (prodBank Qlist Elist) (j, e) < (prodBank Qlist Elist).length
    · have h := rank_prodBank (nodup_of_perm_univ hQ) (nodup_of_perm_univ hE)
        (mem_of_perm_univ hQ j) (mem_of_perm_univ hE e)
      rw [h]
      unfold prodBank
      rw [List.length_product]
      have h1 := rank_lt_length_iff_mem.mpr (mem_of_perm_univ hQ j)
      have h2 := rank_lt_length_iff_mem.mpr (mem_of_perm_univ hE e)
      exact mul_add_lt_of_lt h1 h2)]
  congr 1
  show (prodBank Qlist Elist)[rank (prodBank Qlist Elist) (j, e)]'(by
    unfold prodBank
    rw [List.length_product]
    have h1 := rank_lt_length_iff_mem.mpr (mem_of_perm_univ hQ j)
    have h2 := rank_lt_length_iff_mem.mpr (mem_of_perm_univ hE e)
    have hrr : rank (prodBank Qlist Elist) (j, e) =
        rank Qlist j * Elist.length + rank Elist e :=
      rank_prodBank (nodup_of_perm_univ hQ) (nodup_of_perm_univ hE)
        (mem_of_perm_univ hQ j) (mem_of_perm_univ hE e)
    change rank (prodBank Qlist Elist) (j, e) < Qlist.length * Elist.length
    rw [hrr]
    exact mul_add_lt_of_lt h1 h2) = (j, e)
  simp only [rank_prodBank (nodup_of_perm_univ hQ) (nodup_of_perm_univ hE)
    (mem_of_perm_univ hQ j) (mem_of_perm_univ hE e)]
  exact get_prodBank_rank (mem_of_perm_univ hQ j) (mem_of_perm_univ hE e)

/-- Align source tally: `.inr (j, e)` reads `.inr e`, whose rank in the
prepare-output bank is the prepare rank (independent of `j`). -/
theorem align_source_rank {Llist : List L} {Elist : List (Endpoint r false)}
    (hL : List.Perm Llist (Finset.univ : Finset L).toList)
    (hE : List.Perm Elist (Finset.univ : Finset (Endpoint r false)).toList)
    (j : Q) (e : Endpoint r false) :
    rank (prepareBank r Llist Elist) (alignSrc r (Sum.inr (j, e))) =
      Llist.length + rank Elist e := by
  rw [alignSrc_inr]
  exact prepareRank_eq r hL hE e

/-- Label block ranks in both banks agree with the label-list rank. -/
theorem rank_prepareBank_inl {Llist : List L} {Elist : List (Endpoint r false)}
    (hL : List.Perm Llist (Finset.univ : Finset L).toList) (v : L) :
    rank (prepareBank r Llist Elist) (Sum.inl v) = rank Llist v := by
  unfold prepareBank
  exact rank_sumBank_inl (mem_of_perm_univ hL v)

theorem rank_alignBank_inl {Llist : List L} {Qlist : List Q}
    {Elist : List (Endpoint r false)}
    (hL : List.Perm Llist (Finset.univ : Finset L).toList) (v : L) :
    rank (alignBank r Llist Qlist Elist) (Sum.inl v) = rank Llist v := by
  unfold alignBank
  exact rank_sumBank_inl (mem_of_perm_univ hL v)

#print axioms rank_get
#print axioms get_rank
#print axioms rank_append_left
#print axioms rank_append_right
#print axioms rank_prodBank
#print axioms get_prodBank
#print axioms partials_eq_slots
#print axioms prepareRank_eq
#print axioms get_prepareRank
#print axioms alignRank_eq
#print axioms get_alignRank
#print axioms align_source_rank

end

end AdaptiveTape.StrokeMinor.PrepareOrder35
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
