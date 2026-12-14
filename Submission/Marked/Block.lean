/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.BP
import Submission.Marked.Loc
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_SoundBlock
open Finset MvPolynomial Matrix
noncomputable section
namespace Distinct67.MarkedPF.LB
attribute [local irreducible] PM OV OZ
set_option exponentiation.threshold 2000
structure LocExtra (ce : Cert) : Prop where
  locK : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.k
  mu : ∀ b ∈ ce.blocks, isLoc b = true → b.mu = b.cls + 1
  bq : ce.bq < ce.coords.length
  tot : (ce.blocks.map fun b => ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 937)).sum ≤ OV
variable (ce : Cert) (bd : Base)
theorem check_facts_blk (hc : check ce = true) :
    ce.blocks.all (blockOK ce) = true ∧ ce.S % ce.Smom = 0 ∧ ce.S % ce.Sloc = 0 ∧
      corrOK (Tsc ce) ce.lam ce.sig ce.cq = true ∧ ce.cq.length = ce.coords.length ∧ ce.lam.length = 3 := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1.1.1.1.1.1.1.1.2, Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.1.2,
    Nat.eq_of_beq_eq_true h.1.1.1.1.1.1.1.1.1.1.1.2, h.1.1.1.2, Nat.eq_of_beq_eq_true h.1.1.2,
    Nat.eq_of_beq_eq_true h.1.2⟩
theorem blockOK_mom {b : Block} (h : blockOK ce b = true) (hm : isMom b = true) :
    1 ≤ b.n ∧ ∀ g ∈ b.groups ++ b.rest, (∀ A ∈ g.rows, rowOK b.n A = true) ∧ g.rows.length = 1 ∧
      g.u.length ≤ 2 := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp only [blockOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    refine ⟨h.1.2, fun g hg => ?_⟩
    obtain ⟨h1, ⟨h2, h3⟩, h4⟩ := h.1.1 g hg
    exact ⟨h1, h2, h4⟩
  · simp [isMom] at hm
theorem blockOK_loc {b : Block} (h : blockOK ce b = true) (hl : isLoc b = true) :
    b.rest = [] ∧ pwOK ce.DL ce.wid ce.Lint b.mu = true ∧ 1 ≤ b.n ∧
      ∀ g ∈ b.groups, (∀ A ∈ g.rows, rowOK b.n A = true) ∧ g.u.length = 1 ∧ g.lo + g.rows.length ≤ 20 := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp [isLoc] at hl
  · simp only [blockOK, Bool.and_eq_true, List.all_eq_true, Nat.ble_eq, Nat.beq_eq, List.isEmpty_iff] at h
    refine ⟨h.2.1, h.2.2, h.1.2, fun g hg => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h.1.1 g (List.mem_append_left _ hg)
    exact ⟨h1, h2, h3⟩
theorem valAt_cons (x : Item) (l : List Item) (n : ℕ) :
    valAt (x :: l) n = (if x.1 = n then iv x else 0) + valAt l n := by
  unfold valAt
  rw [List.filter_cons]
  by_cases h : x.1 = n
  · simp [h]
  · simp [h]
theorem valAt_sum (S : Finset ℕ) (g : ℕ → ℝ) :
    ∀ l : List Item, (∀ x ∈ l, x.1 ∈ S) → ∑ n ∈ S, (valAt l n : ℝ) * g n = lf g l
  | [], _ => by simp [valAt]
  | x :: l, h => by
    rw [lf_cons, ← valAt_sum S g l fun y hy => h y (List.mem_cons_of_mem _ hy)]
    simp only [valAt_cons, Int.cast_add, add_mul, sum_add_distrib]
    congr 1
    have : ∀ n ∈ S, ((if x.1 = n then iv x else 0 : ℤ) : ℝ) * g n = if x.1 = n then (iv x : ℝ) * g n else 0 :=
      fun n _ => by split_ifs <;> simp
    rw [sum_congr rfl this, sum_ite_eq, if_pos (h x List.mem_cons_self)]
theorem corrAt_cons (c : ℕ) (n : ℕ) (e : CPE) (l : List CPE) :
    ((e :: l).filter fun e => e.code = n).map (kOf c) =
      if e.code = n then kOf c e :: (l.filter fun e => e.code = n).map (kOf c)
      else (l.filter fun e => e.code = n).map (kOf c) := by
  rw [List.filter_cons]
  by_cases h : e.code = n <;> simp [h]
theorem corrAt_sum (S : Finset ℕ) (c : ℕ) (g : ℕ → ℝ) (hS : ∀ e ∈ cpsC ce, e.code ∈ S) :
    ∑ n ∈ S, (corrAt ce c n : ℝ) * g n = ((cpsC ce).map fun e => (kOf c e : ℝ) * g e.code).sum := by
  unfold corrAt
  generalize cpsC ce = l at hS
  induction l with
  | nil => simp
  | cons e l ih =>
    rw [List.map_cons, List.sum_cons, ← ih fun y hy => hS y (List.mem_cons_of_mem _ hy)]
    have : ∀ n ∈ S, ((((e :: l).filter fun e => e.code = n).map (kOf c)).sum : ℝ) * g n =
        (if e.code = n then (kOf c e : ℝ) * g n else 0) +
          ((((l.filter fun e => e.code = n).map (kOf c)).sum : ℤ) : ℝ) * g n := by
      intro n _
      rw [corrAt_cons]
      split_ifs <;> simp [add_mul]
    rw [sum_congr rfl this, sum_add_distrib, sum_ite_eq, if_pos (hS e List.mem_cons_self)]
theorem selOuts_map (c : ℕ) (l : Bool) (F : Block → List Item) :
    ∀ bs : List Block, selOuts c l bs (bs.map F) = (bs.filter (selB c l)).map F
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.filter_cons]
    simp only [selOuts]
    by_cases h : selB c l b = true
    · rw [if_pos h, if_pos h, selOuts_map c l F bs, List.map_cons]
    · rw [if_neg h, if_neg h, selOuts_map c l F bs]
theorem lfs_map {R : Type*} [CommRing R] (g : ℕ → R) (F : Block → List Item) (bs : List Block) :
    lfs g (bs.map F) = (bs.map fun b => lf g (F b)).sum := by
  unfold lfs; rw [List.map_map]; rfl
def bndB (b : Block) : ℕ := ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 937)
theorem locSlots_length (Gs : List ℕ) : (locSlots Gs).length = 2 * Gs.length + 1 := by
  simp [locSlots]; ring
theorem lget_eq_getD {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k = l.getD k d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by rw [List.getD_cons_succ, ← lget_eq_getD d l k]; rfl
theorem lget_mem {α : Type} (d : α) {l : List α} {k : ℕ} (h : k < l.length) : lget d l k ∈ l := by
  rw [lget_eq_getD, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
theorem slotsOK_abs : ∀ l : List ℤ, slotsOK l = true → ∀ v ∈ l, |v| < 2 ^ 840
  | [], _ => by simp
  | v :: l, h => by
    simp only [slotsOK, Bool.and_eq_true, Nat.blt_eq, wB_eq] at h
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · have : (w.natAbs : ℤ) < 2 ^ 840 := by exact_mod_cast h.1
      rwa [Int.natCast_natAbs] at this
    · exact slotsOK_abs l h.2 w hw
theorem negL_length : ∀ l : List ℤ, (negL l).length = l.length
  | [] => rfl
  | _ :: l => by simp [negL, negL_length l]
theorem Lint_len (hs : StructOK ce) {a b : ℕ} (ha : a < 20) (hb : b < 20) :
    (lget [] (lget [] ce.Lint a) b).length = ce.Gs.length + 1 := by
  obtain ⟨-, -, -, -, hL, hr⟩ := hs.win
  have h1 := lget_mem [] (show a < ce.Lint.length by rw [hL]; exact ha)
  obtain ⟨hr1, hr2⟩ := hr _ h1
  exact hr2 _ (lget_mem [] (show b < (lget [] ce.Lint a).length by rw [hr1]; exact hb))
theorem wslots_length (hs : StructOK ce) (mu : ℕ) {a b : ℕ} (ha : a < 20) (hb : b < 20) :
    (wslots ce.DL ce.wid ce.Lint mu a b).length = (locSlots ce.Gs).length := by
  simp only [wslots, List.length_cons, List.length_append, negL_length, List.length_drop, Lint_len ce hs ha hb,
    Lint_len ce hs hb ha, locSlots_length]
  omega
theorem slotsOK_of (hs : StructOK ce) {mu : ℕ} (hp : pwOK ce.DL ce.wid ce.Lint mu = true) :
    SlotsOK (wslots ce.DL ce.wid ce.Lint mu) (locSlots ce.Gs).length := by
  intro a ha b hb
  refine ⟨wslots_length ce hs mu ha hb, ?_⟩
  unfold pwOK at hp
  rw [List.all_eq_true] at hp
  have hpa := hp a (by rw [range16_eq]; exact List.mem_range.mpr ha)
  rw [List.all_eq_true] at hpa
  exact slotsOK_abs _ (hpa b (by rw [range16_eq]; exact List.mem_range.mpr hb))
theorem blockOut_of_mom {b : Block} (hm : isMom b = true) : blockOut ce b = momOut b := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · rfl
  · simp [isMom] at hm
theorem blockOut_of_loc {b : Block} (hl : isLoc b = true) :
    blockOut ce b = locOut ce.DL ce.wid ce.Lint ce.Gs b := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · simp [isLoc] at hl
  · rfl
theorem isMom_or_isLoc (b : Block) : isMom b = true ∨ isLoc b = true := by
  obtain ⟨cls, kind, mu, n, sF, du, k, groups, rest⟩ := b
  cases kind
  · left; rfl
  · right; rfl
theorem bndB_le (hx : LocExtra ce) {b : Block} (hb : b ∈ ce.blocks) : bndB ce b ≤ OV := by
  refine le_trans ?_ hx.tot
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨b, hb, rfl⟩)
section
variable {R : Type*} [CommRing R] (g : ℕ → R)
theorem blockOut_mom (hc : check ce = true) (hs : StructOK ce) {b : Block} (hb : b ∈ ce.blocks)
    (hm : isMom b = true) :
    lf g (blockOut ce b) = TL g b.n b.k ((b.groups ++ b.rest).map mrow) ∧ mass (blockOut ce b) ≤ bndB ce b := by
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 b hb
  obtain ⟨-, hg⟩ := blockOK_mom ce hbk hm
  obtain ⟨hn, hn2, hlo, hOV⟩ := hs.mom b hb hm
  rw [blockOut_of_mom ce hm]
  have hg' : ∀ g ∈ b.groups ++ b.rest, g.lo = 0 ∧ g.rows.length = 1 ∧ MRowOK b.n (mrow g) := by
    intro gr hgr
    obtain ⟨h1, h2, h3⟩ := hg gr hgr
    refine ⟨hlo gr hgr, h2, ?_, h3⟩
    show rowOK b.n (gr.rows.headD 0) = true
    match hr : gr.rows, h2 with
    | [A], _ => exact h1 A (by rw [hr]; exact List.mem_singleton_self A)
  obtain ⟨h1, h2⟩ := momOut_lf (f := g) b hn hn2 hg' hOV
  refine ⟨h1, h2.trans ?_⟩
  unfold bndB
  calc (b.groups ++ b.rest).length ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) ≤
      ((b.groups ++ b.rest).length + 1) ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
theorem blockOut_loc (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) {b : Block} (hb : b ∈ ce.blocks)
    (hl : isLoc b = true) :
    lf g (blockOut ce b) = (b.k : R) * LGsum g b.n (wslots ce.DL ce.wid ce.Lint b.mu) (locSlots ce.Gs) b.groups ∧
      mass (blockOut ce b) ≤ bndB ce b := by
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 b hb
  obtain ⟨hrest, hpw, -, hg⟩ := blockOK_loc ce hbk hl
  obtain ⟨hn, hn2, -, hk2, -⟩ := hs.loc b hb hl
  rw [blockOut_of_loc ce hl]
  have hbnd : b.groups.length ^ 2 * ((locSlots ce.Gs).length * 2 ^ 937) ≤ bndB ce b := by
    unfold bndB
    rw [hrest, List.append_nil, locSlots_length]
    calc b.groups.length ^ 2 * ((2 * ce.Gs.length + 1) * 2 ^ 937) ≤
        (b.groups.length + 1) ^ 2 * ((2 * ce.Gs.length + 1) * 2 ^ 937) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) 2)
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨h1, h2⟩ := locOut_lf (f := g) ce.DL ce.wid ce.Lint ce.Gs b hn hn2 (hx.locK b hb hl) hk2
    (fun gr hgr => ⟨(hg gr hgr).2.2, (hg gr hgr).1⟩) (slotsOK_of ce hs hpw) (hbnd.trans (bndB_le ce hx hb))
  exact ⟨h1, h2.trans hbnd⟩
end
theorem masss_outs (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) : masss (outsC ce) ≤ OV := by
  refine le_trans ?_ hx.tot
  unfold masss outsC
  rw [List.map_map]
  refine List.sum_le_sum fun b hb => ?_
  rcases isMom_or_isLoc b with h | h
  · exact (blockOut_mom ce (g := fun _ => (0 : ℤ)) hc hs hb h).2
  · exact (blockOut_loc ce (g := fun _ => (0 : ℤ)) hc hs hx hb h).2
theorem lf_classList (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : ℕ) (l : Bool)
    {R : Type*} [CommRing R] (g : ℕ → R) :
    lf g (classList c l ce.blocks (outsC ce)) =
      ((ce.blocks.filter (selB c l)).map fun b => lf g (blockOut ce b)).sum := by
  rw [(classList_lf g c l ce.blocks (outsC ce) (masss_outs ce hc hs hx)).1, outsC, selOuts_map, lfs_map]
theorem fin_DSum {α : Type*} {R : Type*} [CommRing R] (L : List α) (F : α → α → R) :
    ∑ i : Fin L.length, ∑ l : Fin L.length, F (L.get i) (L.get l) = DSum F L L := by
  simp only [List.get_eq_getElem]
  unfold DSum
  rw [← Fin.sum_univ_fun_getElem]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_fun_getElem]
theorem DSum_map {α β : Type*} {R : Type*} [CommRing R] (F : β → β → R) (h : α → β) (L : List α) :
    DSum F (L.map h) (L.map h) = DSum (fun p q => F (h p) (h q)) L L := by
  unfold DSum; simp only [List.map_map]; rfl
theorem DSum_mul {α : Type*} {R : Type*} [CommRing R] (a : R) (F : α → α → R) (L : List α) :
    DSum (fun p q => a * F p q) L L = a * DSum F L L := by
  unfold DSum
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun p _ => ?_
  rw [List.sum_map_mul_left]
theorem DSum_congr {α : Type*} {R : Type*} [CommRing R] {F F' : α → α → R} {L : List α}
    (h : ∀ p ∈ L, ∀ q ∈ L, F p q = F' p q) : DSum F L L = DSum F' L L := by
  unfold DSum
  congr 1
  refine List.map_congr_left fun p hp => ?_
  congr 1
  exact List.map_congr_left fun q hq => h p hp q hq
theorem fin_zip_sum {α β : Type} {R : Type*} [AddCommMonoid R] (d : β) (F : α → β → R) :
    ∀ (xs : List α) (ys : List β), ys.length = xs.length →
      ∑ a : Fin xs.length, F (xs.get a) (lget d ys a) = ((xs.zip ys).map fun p => F p.1 p.2).sum
  | [], _, _ => by simp [Fin.sum_univ_zero]
  | x :: xs, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    show ∑ a : Fin (xs.length + 1), F ((x :: xs).get a) (lget d (y :: ys) a) = _
    rw [Fin.sum_univ_succ]
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    have ih := fin_zip_sum d F xs ys h
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, ← ih]
    rfl
theorem zipIdx_map_fst {α β : Type*} (G : α → β) : ∀ (bs : List α) (k : ℕ),
    (bs.zipIdx k).map (fun bi => G bi.1) = bs.map G
  | [], _ => rfl
  | b :: bs, k => by rw [List.zipIdx_cons, List.map_cons, zipIdx_map_fst G bs (k + 1), List.map_cons]
theorem sum_map_ite_filter {α : Type*} {R : Type*} [AddCommMonoid R] (P : α → Bool) (F : α → R) :
    ∀ bs : List α, (bs.map fun b => if P b = true then F b else 0).sum = ((bs.filter P).map F).sum
  | [] => rfl
  | b :: bs => by
    rw [List.map_cons, List.sum_cons, List.filter_cons, sum_map_ite_filter P F bs]
    by_cases h : P b = true
    · simp [h]
    · simp [h]
theorem DSum_zipIdx {γ : Type*} {R : Type*} [CommRing R] (F : γ → γ → R) (key : γ → ℕ)
    (rowsOf : Block × ℕ → List γ) (hrow : ∀ bi, ∀ r ∈ rowsOf bi, key r = bi.2)
    (hF : ∀ r s, key r ≠ key s → F r s = 0) : ∀ (bs : List Block) (k : ℕ),
      DSum F ((bs.zipIdx k).flatMap rowsOf) ((bs.zipIdx k).flatMap rowsOf) =
        ((bs.zipIdx k).map fun bi => DSum F (rowsOf bi) (rowsOf bi)).sum
  | [], _ => by simp [DSum]
  | b :: bs, k => by
    rw [List.zipIdx_cons, List.flatMap_cons, DSum_append, DSum_zipIdx F key rowsOf hrow hF bs (k + 1),
      List.map_cons, List.sum_cons]
    have hkey : ∀ s ∈ (bs.zipIdx (k + 1)).flatMap rowsOf, k + 1 ≤ key s := by
      intro s hs
      obtain ⟨bi, hbi, hs⟩ := List.mem_flatMap.mp hs
      rw [hrow bi s hs]
      obtain ⟨x, i⟩ := bi
      exact (List.mem_zipIdx hbi).1
    have h1 : DSum F (rowsOf (b, k)) ((bs.zipIdx (k + 1)).flatMap rowsOf) = 0 := by
      unfold DSum
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      exact hF r s (by rw [hrow _ r hr]; have := hkey s hs; simp only; omega)
    have h2 : DSum F ((bs.zipIdx (k + 1)).flatMap rowsOf) (rowsOf (b, k)) = 0 := by
      unfold DSum
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
      refine List.sum_eq_zero fun y hy => ?_
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact hF s r (by rw [hrow _ r hr]; have := hkey s hs; simp only; omega)
    rw [h1, h2]; ring
theorem sum_fin_lt (n : ℕ) (hn : n ≤ 1000) (H : ℕ → ℝ) :
    ∑ d : Fin 1000, (if (d : ℕ) < n then H d else 0) = ∑ d ∈ range n, H d := by
  rw [Fin.sum_univ_eq_sum_range (fun d => if d < n then H d else 0) 1000,
    show 1000 = n + (1000 - n) by omega, sum_range_add]
  rw [sum_congr rfl fun d hd => if_pos (mem_range.mp hd)]
  rw [sum_congr rfl fun d _ => if_neg (by omega : ¬ n + d < n), sum_const_zero, add_zero]
theorem uVec_sum (hSm : 0 < ce.Smom) (r r' : URow) (hbi : r.bi < ce.blocks.length) (hn : r.n ≤ 1000)
    (hk : r.k = r'.k) (hnn : r.n = r'.n) :
    ∑ x, uVec ce r x * uVec ce r' x = if r.bi = r'.bi then (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0 := by
  have hq : (0 : ℝ) ≤ r.k / ce.Smom := by positivity
  have e : ∀ x : Fin ce.blocks.length × Fin 1000, uVec ce r x * uVec ce r' x =
      if (x.1 : ℕ) = r.bi then (if r.bi = r'.bi then
        (if (x.2 : ℕ) < r.n then (r.k / ce.Smom : ℝ) * (fint r.r.2 x.2 * fint r'.r.2 x.2) else 0) else 0) else 0 := by
    intro x
    unfold uVec
    rw [← hk, ← hnn]
    by_cases h1 : (x.1 : ℕ) = r.bi
    · rw [if_pos h1]
      by_cases h2 : r.bi = r'.bi
      · rw [if_pos h2]
        by_cases h3 : (x.2 : ℕ) < r.n
        · rw [if_pos (show (x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n from ⟨h1, h3⟩),
            if_pos (show (x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r.n from ⟨h1.trans h2, h3⟩), if_pos h3]
          have := Real.mul_self_sqrt hq
          calc √(↑r.k / ↑ce.Smom) * ↑(fint r.r.2 ↑x.2) * (√(↑r.k / ↑ce.Smom) * ↑(fint r'.r.2 ↑x.2)) =
              (√(↑r.k / ↑ce.Smom) * √(↑r.k / ↑ce.Smom)) * (↑(fint r.r.2 ↑x.2) * ↑(fint r'.r.2 ↑x.2)) := by ring
            _ = _ := by rw [this]
        · rw [if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h => h3 h.2), if_neg h3, zero_mul]
      · rw [if_neg h2, if_neg (show ¬ ((x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r.n) from fun h => h2 (h1.symm.trans h.1)),
          mul_zero]
    · rw [if_neg h1, if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h => h1 h.1), zero_mul]
  rw [Fintype.sum_prod_type]
  simp only [e]
  have e2 : ∀ a : Fin ce.blocks.length, (∑ y : Fin 1000, if (a : ℕ) = r.bi then (if r.bi = r'.bi then
      (if (y : ℕ) < r.n then (r.k / ce.Smom : ℝ) * (fint r.r.2 y * fint r'.r.2 y) else 0) else 0) else 0) =
      if (a : ℕ) = r.bi then (if r.bi = r'.bi then (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0) else 0 := by
    intro a
    split_ifs
    · rw [sum_fin_lt r.n hn (fun y => (r.k / ce.Smom : ℝ) * (fint r.r.2 y * fint r'.r.2 y)), ← Finset.mul_sum, zint]
      push_cast; rfl
    · simp
    · simp
  simp only [e2]
  rw [Fin.sum_univ_eq_sum_range (fun a => if a = r.bi then (if r.bi = r'.bi then
    (r.k / ce.Smom : ℝ) * zint r.n r.r.2 r'.r.2 else 0) else 0) ce.blocks.length, sum_ite_eq',
    if_pos (mem_range.mpr hbi)]
theorem uVec_sum_ne (r r' : URow) (h : r.bi ≠ r'.bi) : ∑ x, uVec ce r x * uVec ce r' x = 0 := by
  refine Finset.sum_eq_zero fun x _ => ?_
  unfold uVec
  by_cases h1 : (x.1 : ℕ) = r.bi
  · rw [if_neg (show ¬ ((x.1 : ℕ) = r'.bi ∧ (x.2 : ℕ) < r'.n) from fun h' => h (h1.symm.trans h'.1)), mul_zero]
  · rw [if_neg (show ¬ ((x.1 : ℕ) = r.bi ∧ (x.2 : ℕ) < r.n) from fun h' => h1 h'.1), zero_mul]
def rowsOfC (c : ℕ) (bi : Block × ℕ) : List URow :=
  if bi.1.cls = c ∧ isMom bi.1 = true then (bi.1.groups ++ bi.1.rest).map fun g => ⟨bi.2, bi.1.k, bi.1.n, mrow g⟩
  else []
theorem uRows_eq (c : ℕ) : uRows ce c = (ce.blocks.tail.zipIdx 1).flatMap (rowsOfC c) := by
  unfold uRows rowsOfC
  rcases ce.blocks with _ | ⟨b, bs⟩
  · rfl
  · rw [List.zipIdx_cons, List.drop_one, List.tail_cons, List.tail_cons]
theorem selB_false (c : ℕ) (b : Block) : selB c false b = true ↔ (b.cls = c ∧ isMom b = true) := by
  unfold selB isMom
  simp [Nat.beq_eq]
theorem selB_true (c : ℕ) (b : Block) : selB c true b = true ↔ (b.cls = c ∧ isLoc b = true) := by
  unfold selB isLoc
  simp [Nat.beq_eq]
theorem mem_of_mem_zipIdx {α : Type*} {l : List α} {k : ℕ} {bi : α × ℕ} (h : bi ∈ l.zipIdx k) : bi.1 ∈ l := by
  obtain ⟨x, i⟩ := bi
  obtain ⟨h1, h2, h3⟩ := List.mem_zipIdx h
  rw [h3]; exact List.getElem_mem _
theorem uRows_small (hs : StructOK ce) (c : ℕ) :
    ∀ r ∈ uRows ce c, ∀ t ∈ r.r.1, Small dB t.A ∧ Small dB t.C := by
  intro r hr t ht
  rw [uRows_eq] at hr
  obtain ⟨bi, hbi, hr⟩ := List.mem_flatMap.mp hr
  unfold rowsOfC at hr
  split_ifs at hr with hsel
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hr
    exact hs.codes.1 bi.1 (List.mem_of_mem_tail (mem_of_mem_zipIdx hbi)) g hg t ht
  · simp at hr
theorem Zu_eq (hs : StructOK ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ i, ∑ l, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) =
      (1 / ce.Smom : ℝ) * ((ce.blocks.tail.filter (selB c false)).map fun b =>
        TL (fun n => ι c (dp n)) b.n b.k ((b.groups ++ b.rest).map mrow)).sum := by
  have hSm : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  set f : ℕ → ℝ := fun n => ι c (dp n)
  have hsm := uRows_small ce hs c
  have e1 : ∀ i l : Fin (uRows ce c).length, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) =
      (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) * Ent f r.r.1 r'.r.1)
        ((uRows ce c).get i) ((uRows ce c).get l) := by
    intro i l
    show (∑ x, uVec ce ((uRows ce c).get i) x * uVec ce ((uRows ce c).get l) x) *
      FPoly.expand (ι c) (FPoly.re (uP ((uRows ce c).get i).r.1 * FPoly.conj (uP ((uRows ce c).get l).r.1))) = _
    rw [expand_uEntry (ι c) _ _ (hsm _ (List.get_mem _ _)) (hsm _ (List.get_mem _ _))]
  simp only [e1]
  rw [fin_DSum (uRows ce c) (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) * Ent f r.r.1 r'.r.1), uRows_eq,
    DSum_zipIdx _ URow.bi (rowsOfC c) (fun bi r hr => by
      unfold rowsOfC at hr
      split_ifs at hr
      · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hr; rfl
      · simp at hr)
    (fun r s h => by rw [uVec_sum_ne ce r s h, zero_mul])]
  have e2 : ∀ bi ∈ ce.blocks.tail.zipIdx 1, DSum (fun r r' : URow => (∑ x, uVec ce r x * uVec ce r' x) *
      Ent f r.r.1 r'.r.1) (rowsOfC c bi) (rowsOfC c bi) =
      if selB c false bi.1 = true then (1 / ce.Smom : ℝ) * TL f bi.1.n bi.1.k ((bi.1.groups ++ bi.1.rest).map mrow)
      else 0 := by
    intro bi hbi
    have hb : bi.1 ∈ ce.blocks := List.mem_of_mem_tail (mem_of_mem_zipIdx hbi)
    have hlt : bi.2 < ce.blocks.length := by
      obtain ⟨x, i⟩ := bi
      have := (List.mem_zipIdx hbi).2.1
      have h2 : ce.blocks.tail.length + 1 = ce.blocks.length := by
        rcases h : ce.blocks with _ | ⟨b, bs⟩
        · rw [h] at hb; simp at hb
        · simp
      simp only at this ⊢; omega
    unfold rowsOfC
    by_cases hsel : bi.1.cls = c ∧ isMom bi.1 = true
    · rw [if_pos hsel, if_pos ((selB_false c bi.1).mpr hsel), DSum_map]
      have hn2 := (hs.mom bi.1 hb hsel.2).2.1
      rw [DSum_congr (F' := fun p q => (1 / ce.Smom : ℝ) * pairT f bi.1.n bi.1.k (mrow p) (mrow q))
        (fun p _ q _ => by
          dsimp only
          rw [uVec_sum ce hSm ⟨bi.2, bi.1.k, bi.1.n, mrow p⟩ ⟨bi.2, bi.1.k, bi.1.n, mrow q⟩ hlt hn2 rfl rfl,
            if_pos rfl, pairT]
          push_cast; ring), DSum_mul]
      rw [show TL f bi.1.n bi.1.k ((bi.1.groups ++ bi.1.rest).map mrow) = DSum (pairT f bi.1.n bi.1.k)
        ((bi.1.groups ++ bi.1.rest).map mrow) ((bi.1.groups ++ bi.1.rest).map mrow) from rfl, DSum_map]
    · rw [if_neg hsel, if_neg (fun h => hsel ((selB_false c bi.1).mp h))]
      simp [DSum]
  rw [List.map_congr_left e2, zipIdx_map_fst (fun b => if selB c false b = true then
    (1 / ce.Smom : ℝ) * TL f b.n b.k ((b.groups ++ b.rest).map mrow) else 0), sum_map_ite_filter,
    List.sum_map_mul_left]
theorem z0_rows (hs : StructOK ce) :
    ((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow =
      (ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2) := by
  obtain ⟨-, -, -, hrest, -, -, hg, -⟩ := hs.z0
  rw [hrest, List.append_nil]
  generalize (ce.blocks.headD dfltBlock).groups = gs at hg ⊢
  generalize ce.coords.zip ce.y1m = zs at hg ⊢
  induction gs generalizing zs with
  | nil => cases zs <;> simp_all
  | cons g gs ih =>
    cases zs with
    | nil => simp at hg
    | cons z zs =>
      simp only [List.map_cons, List.cons.injEq, Prod.mk.injEq] at hg ⊢
      obtain ⟨⟨-, hu, hr⟩, hrest'⟩ := hg
      refine ⟨?_, ih zs hrest'⟩
      have key : ∀ (u : List UTerm), u.map (fun t => (t.neg, t.A, t.C)) = [(false, z.1.code, 0)] →
          u = [⟨false, z.1.code, 0⟩] := by
        intro u h
        match u, h with
        | [], h => simp at h
        | [t], h =>
          simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, and_true] at h
          obtain ⟨h1, h2, h3⟩ := h
          cases t; simp_all
        | _ :: _ :: _, h => simp at h
      unfold mrow
      rw [key _ hu, hr]
      rfl
theorem fin_zip_dsum {α β : Type} {R : Type*} [CommRing R] (d : β) (G : α → β → α → β → R) (xs : List α)
    (ys : List β) (h : ys.length = xs.length) :
    ∑ a : Fin xs.length, ∑ b : Fin xs.length, G (xs.get a) (lget d ys a) (xs.get b) (lget d ys b) =
      DSum (fun p q => G p.1 p.2 q.1 q.2) (xs.zip ys) (xs.zip ys) := by
  have e : ∀ a : Fin xs.length, ∑ b : Fin xs.length, G (xs.get a) (lget d ys a) (xs.get b) (lget d ys b) =
      ((xs.zip ys).map fun q => G (xs.get a) (lget d ys a) q.1 q.2).sum :=
    fun a => fin_zip_sum d (G (xs.get a) (lget d ys a)) xs ys h
  simp only [e]
  exact fin_zip_sum d (fun x y => ((xs.zip ys).map fun q => G x y q.1 q.2).sum) xs ys h
theorem Ent_single (f : ℕ → ℝ) (a b : ℕ) :
    Ent f [(⟨false, a, 0⟩ : UTerm)] [(⟨false, b, 0⟩ : UTerm)] = f (pc a b) := by
  simp [Ent, sgn, tcode]
theorem Z0_eq (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ a, ∑ b, Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (1 / ce.Smom : ℝ) * TL (fun n => ι 0 (dp n)) (ce.blocks.headD dfltBlock).n (ce.blocks.headD dfltBlock).k
        (((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow) := by
  obtain ⟨-, -, -, -, hn0, hSm, -, hy⟩ := hs.z0
  have hSm0 : 0 < ce.Smom := hs.dims.2.2.2.2.2.2.2.2.2.2.1
  have hk0 : ((ce.blocks.headD dfltBlock).k : ℝ) ≠ 0 := by
    intro h; rw [hSm] at hSm0; have : (ce.blocks.headD dfltBlock).k = 0 := by exact_mod_cast h
    rw [this] at hSm0; simp at hSm0
  rw [z0_rows ce hs, hn0]
  rw [show TL (fun n => ι 0 (dp n)) ce.coords.length (ce.blocks.headD dfltBlock).k
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2)) =
    DSum (pairT (fun n => ι 0 (dp n)) ce.coords.length (ce.blocks.headD dfltBlock).k)
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2))
      ((ce.coords.zip ce.y1m).map fun x => ([⟨false, x.1.code, 0⟩], x.2)) from rfl, DSum_map, ← DSum_mul]
  have e : ∀ a b : Fin ce.coords.length, Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (fun (x : Coord) (y : ℕ) (x' : Coord) (y' : ℕ) => (zint ce.coords.length y y' : ℝ) / 2 ^ 64 *
        ι 0 s(kd x.code, kd x'.code)) (ce.coords.get a) (lget 0 ce.y1m a) (ce.coords.get b) (lget 0 ce.y1m b) := by
    intro a b
    show (∑ d : Fin ce.coords.length, ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) *
      ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)) * ι 0 s(kd (ce.coords.get a).code, kd (ce.coords.get b).code) = _
    congr 1
    rw [Fin.sum_univ_eq_sum_range (fun d => ((fint (lget 0 ce.y1m a) d : ℝ) / 2 ^ 32) *
      ((fint (lget 0 ce.y1m b) d : ℝ) / 2 ^ 32)), zint]
    push_cast
    rw [Finset.sum_div]
    refine sum_congr rfl fun d _ => by ring
  simp only [e]
  rw [fin_zip_dsum 0 (fun (x : Coord) (y : ℕ) (x' : Coord) (y' : ℕ) => (zint ce.coords.length y y' : ℝ) / 2 ^ 64 *
    ι 0 s(kd x.code, kd x'.code)) ce.coords ce.y1m hy]
  refine DSum_congr fun p hp q hq => ?_
  have hpc : p.1.code < PM := (hs.codes.2.1 p.1 (List.of_mem_zip hp).1).lt_PM
  have hqc : q.1.code < PM := (hs.codes.2.1 q.1 (List.of_mem_zip hq).1).lt_PM
  simp only [pairT, Ent_single, dp_pc hpc hqc, hSm]
  push_cast
  field_simp
  ring
theorem conj_conj' (p : FPoly 28) : FPoly.conj (FPoly.conj p) = p := by
  unfold FPoly.conj
  rw [rename_rename, Sum.swap_swap_eq, rename_id_apply]
theorem re_conj' (p : FPoly 28) : FPoly.re (FPoly.conj p) = FPoly.re p := by
  unfold FPoly.re; rw [conj_conj', add_comm]
theorem X_inl_eq (i : Fin 28) : (X (Sum.inl i) : FPoly 28) = monoK (Finsupp.single i 1) 0 := by
  unfold monoK
  rw [X]
  congr 1
  ext x
  rcases x with j | j <;> simp
theorem X_inr_eq (i : Fin 28) : (X (Sum.inr i) : FPoly 28) = monoK 0 (Finsupp.single i 1) := by
  unfold monoK
  rw [X]
  congr 1
  ext x
  rcases x with j | j <;> simp
theorem expand_neg' (ι : Sym2 K24 → ℝ) (p : FPoly 28) : FPoly.expand ι (-p) = -FPoly.expand ι p := by
  rw [show -p = (-1 : ℚ) • p by simp, expand_smul]; push_cast; ring
theorem expand_sub' (ι : Sym2 K24 → ℝ) (p q : FPoly 28) : FPoly.expand ι (p - q) = FPoly.expand ι p - FPoly.expand ι q := by
  rw [sub_eq_add_neg, expand_add, expand_neg']; ring
theorem expand_CM (ι : Sym2 K24 → ℝ) (x : ℚ) (A C : K24) : FPoly.expand ι (MvPolynomial.C x * monoK A C) = (x : ℝ) * ι s(A, C) := by
  rw [C_mul', expand_smul, expand_monoK]
theorem kd_zero : kd 0 = 0 := by ext i; simp [dg]
theorem fac_eq {G : ℕ} (h : G < 28) : fac G = ⟨G, h⟩ := by ext; simp [fac, Nat.mod_eq_of_lt h]
def locE (c : Fin 3) (r s : LRow) : FPoly 28 :=
  FPoly.re ((-FPoly.holo (qexpC ce (winOf r.w) (winOf s.w)) - FPoly.conj (FPoly.holo (qexpC ce (winOf s.w) (winOf r.w))) -
      MvPolynomial.C ((classMu c : ℚ) * cvalC ce (winOf r.w) * cvalC ce (winOf s.w))) * locP r.u * FPoly.conj (locP s.u))
theorem locEntry_eq (c : Fin 3) (j : Fin (locB ce c).length) (p q : Fin ((toProgramme bd ce).nl c j.succ)) :
    (toProgramme bd ce).locEntry c j.succ p q =
      locE ce c ((lRows (locB ce c)[j]).get p) ((lRows (locB ce c)[j]).get q) := rfl
theorem locE_symm (c : Fin 3) (r s : LRow) : locE ce c r s = locE ce c s r := by
  unfold locE
  conv_lhs => rw [← re_conj']
  congr 1
  simp only [FPoly.conj, map_mul, map_sub, map_neg, rename_C]
  rw [rename_rename (R := ℚ) Sum.swap Sum.swap, Sum.swap_swap_eq, rename_id_apply,
    rename_rename (R := ℚ) Sum.swap Sum.swap, Sum.swap_swap_eq, rename_id_apply]
  ring
theorem winOf_eq {a : ℕ} (h : a < 20) : winOf a = Fin.succ ⟨a, h⟩ := by
  ext; simp [winOf]; omega
theorem qexpC_win {a b : ℕ} (ha : a < 20) (hb : b < 20) : qexpC ce (winOf a) (winOf b) = qab ce a b := by
  unfold qexpC
  rw [winOf_eq ha, winOf_eq hb, if_neg (fun h => Fin.succ_ne_zero _ h.1), if_pos ⟨Fin.succ_ne_zero _, Fin.succ_ne_zero _⟩]
  simp
theorem cvalC_win {a : ℕ} (ha : a < 20) : cvalC ce (winOf a) = (lget 0 ce.wid a : ℚ) / 20 := by
  rw [winOf_eq ha, cvalC, Fin.cases_succ]
theorem locP_mul (u u' : List UTerm) :
    locP u * FPoly.conj (locP u') = monoK (kd (uA u) + kd (uC u')) (kd (uC u) + kd (uA u')) := by
  unfold locP; rw [conj_monoK, monoK_mul]
theorem kd_pow {G : ℕ} (hG : G < 28) : kd (257 ^ G) = Finsupp.single (⟨G, hG⟩ : Fin 28) 1 := by
  have e : enc (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) = 257 ^ G := by
    unfold enc
    rw [Finset.sum_eq_single (⟨G, hG⟩ : Fin 28)]
    · simp
    · intro i _ hi; rw [Finsupp.single_apply, if_neg (fun h => hi h.symm)]; simp
    · simp
  have hK : ∀ i, (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) i < 257 := fun i => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  rw [← e, kd_enc _ hK]
theorem dp_slot {x y : ℕ} (hx : Small 1 x) (hy : Small 1 y) {u u' : List UTerm} (hu : TS u) (hu' : TS u') :
    dp (pc (x + (uA u + uC u')) (y + (uC u + uA u'))) =
      s(kd x + (kd (uA u) + kd (uC u')), kd y + (kd (uC u) + kd (uA u'))) := by
  obtain ⟨h1, h1'⟩ := kd_add (uA_small hu) (uC_small hu') (by norm_num)
  obtain ⟨h2, h2'⟩ := kd_add (uC_small hu) (uA_small hu') (by norm_num)
  obtain ⟨h3, h3'⟩ := kd_add hx h1' (by norm_num)
  obtain ⟨h4, h4'⟩ := kd_add hy h2' (by norm_num)
  rw [dp_pc h3'.lt_PM h4'.lt_PM, h3, h4, h1, h2]
theorem zipIdx_sum_range {M : Type*} [AddCommMonoid M] (F : ℕ → ℕ → M) :
    ∀ (l : List ℕ) (k : ℕ), ((l.zipIdx k).map fun gi => F gi.1 gi.2).sum = ∑ i ∈ range l.length, F (l.getD i 0) (k + i)
  | [], _ => by simp
  | x :: l, k => by
    rw [List.zipIdx_cons, List.map_cons, List.sum_cons, zipIdx_sum_range F l (k + 1), List.length_cons,
      sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega
theorem expand_sumX_inl (ι : Sym2 K24 → ℝ) (A C : K24) (F : ℕ × ℕ → ℚ) (I : ℕ × ℕ → Fin 28) :
    ∀ l : List (ℕ × ℕ), FPoly.expand ι ((l.map fun gi => MvPolynomial.C (F gi) * X (Sum.inl (I gi))).sum * monoK A C) =
      (l.map fun gi => (F gi : ℝ) * ι s(Finsupp.single (I gi) 1 + A, C)).sum
  | [] => by simp [expand_zero]
  | gi :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, expand_add, expand_sumX_inl ι A C F I l, List.map_cons, List.sum_cons,
      mul_assoc, X_inl_eq, monoK_mul, expand_CM, zero_add]
theorem expand_sumX_inr (ι : Sym2 K24 → ℝ) (A C : K24) (F : ℕ × ℕ → ℚ) (I : ℕ × ℕ → Fin 28) :
    ∀ l : List (ℕ × ℕ), FPoly.expand ι ((l.map fun gi => MvPolynomial.C (F gi) * X (Sum.inr (I gi))).sum * monoK A C) =
      (l.map fun gi => (F gi : ℝ) * ι s(A, Finsupp.single (I gi) 1 + C)).sum
  | [] => by simp [expand_zero]
  | gi :: l => by
    rw [List.map_cons, List.sum_cons, add_mul, expand_add, expand_sumX_inr ι A C F I l, List.map_cons, List.sum_cons,
      mul_assoc, X_inr_eq, monoK_mul, expand_CM, zero_add]
theorem holo_qab (a b : ℕ) : FPoly.holo (qab ce a b) =
    MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 40) +
    ((ce.Gs.zipIdx).map fun gi =>
      MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) *
        X (Sum.inl (fac gi.1))).sum := by
  unfold FPoly.holo qab
  rw [map_add, rename_C, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun gi _ => ?_
  simp [rename_X]
theorem conj_holo_qab (a b : ℕ) : FPoly.conj (FPoly.holo (qab ce a b)) =
    MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL -
      (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 40) +
    ((ce.Gs.zipIdx).map fun gi =>
      MvPolynomial.C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) *
        X (Sum.inr (fac gi.1))).sum := by
  rw [holo_qab]
  unfold FPoly.conj
  rw [map_add, rename_C, map_list_sum, List.map_map]
  congr 2
  refine List.map_congr_left fun gi _ => ?_
  simp [rename_X]
theorem coe_list_eq (l : List ℕ) : (do let a ← l; pure (a : ℚ) : List ℚ) = l.map (fun a => (a : ℚ)) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    show [(x : ℚ)] ++ (do let a ← l; pure (a : ℚ) : List ℚ) = _
    rw [ih]; rfl
theorem lget_map_cast (l : List ℕ) (k : ℕ) : lget 0 (l.map (fun a => (a : ℚ))) k = ((lget 0 l k : ℕ) : ℚ) := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons x l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k
theorem lget_coe (l : List ℕ) (k : ℕ) : lget 0 (do let a ← l; pure (a : ℚ) : List ℚ) k = ((lget 0 l k : ℕ) : ℚ) := by
  rw [coe_list_eq]; exact lget_map_cast l k
theorem negL_getD : ∀ (l : List ℤ) (i : ℕ), (negL l).getD i 0 = -(l.getD i 0)
  | [], i => by simp [negL]
  | v :: l, 0 => rfl
  | v :: l, i + 1 => by
    show (negL l).getD i 0 = -((v :: l).getD (i + 1) 0)
    rw [List.getD_cons_succ, negL_getD l i]
theorem drop1_getD {α : Type} (l : List α) (d : α) (i : ℕ) : (l.drop 1).getD i d = l.getD (i + 1) d := by
  cases l <;> simp
theorem isub (a b : ℤ) : Int.sub a b = a - b := rfl
theorem W_zero (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) :
    (wslots DL wid Lint mu a b).getD 0 0 =
      Int.sub (Int.sub (Int.sub (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul 20 (Nat.min (lget 0 wid a) (lget 0 wid b)))) 400))
        (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul mu (Nat.mul (lget 0 wid a) (lget 0 wid b)))) 400)))
        (lget 0 (lget [] (lget [] Lint a) b) 0)) (lget 0 (lget [] (lget [] Lint b) a) 0) := rfl
theorem W_succ (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) {g x : ℕ}
    (hl : (lget [] (lget [] Lint a) b).length = g + 1) (hx : x < g) :
    (wslots DL wid Lint mu a b).getD (x + 1) 0 = -(lget 0 (lget [] (lget [] Lint a) b) (x + 1)) := by
  have hlen : (negL ((lget [] (lget [] Lint a) b).drop 1)).length = g := by
    rw [negL_length, List.length_drop, hl]; omega
  unfold wslots
  simp only [List.getD_cons_succ]
  rw [List.getD_append _ _ _ _ (by rw [hlen]; exact hx), negL_getD, drop1_getD]
  simp only [lget_eq_getD]
theorem W_succ' (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (mu a b : ℕ) {g x : ℕ}
    (hl : (lget [] (lget [] Lint a) b).length = g + 1) :
    (wslots DL wid Lint mu a b).getD (g + x + 1) 0 = -(lget 0 (lget [] (lget [] Lint b) a) (x + 1)) := by
  have hlen : (negL ((lget [] (lget [] Lint a) b).drop 1)).length = g := by
    rw [negL_length, List.length_drop, hl]; omega
  unfold wslots
  simp only [List.getD_cons_succ]
  rw [List.getD_append_right _ _ _ _ (by rw [hlen]; omega), hlen, show g + x - g = x by omega, negL_getD, drop1_getD]
  simp only [lget_eq_getD]
theorem slot_zero (Gs : List ℕ) : (locSlots Gs).getD 0 (0, 0) = (0, 0) := rfl
theorem slot_succ (Gs : List ℕ) {x : ℕ} (hx : x < Gs.length) :
    (locSlots Gs).getD (x + 1) (0, 0) = (257 ^ Gs.getD x 0, 0) := by
  unfold locSlots
  rw [List.getD_cons_succ, List.getD_append _ _ _ _ (by rw [List.length_map]; exact hx),
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx), List.getElem_map, List.getD_eq_getElem _ _ hx]
  rfl
theorem slot_succ' (Gs : List ℕ) {x : ℕ} (hx : x < Gs.length) :
    (locSlots Gs).getD (Gs.length + x + 1) (0, 0) = (0, 257 ^ Gs.getD x 0) := by
  unfold locSlots
  rw [List.getD_cons_succ, List.getD_append_right _ _ _ _ (by rw [List.length_map]; omega), List.length_map,
    show Gs.length + x - Gs.length = x by omega,
    List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hx), List.getElem_map, List.getD_eq_getElem _ _ hx]
  rfl
theorem locE_expand (hs : StructOK ce) (c : Fin 3) (ι : Sym2 K24 → ℝ) (r s : LRow) (hr : r.w < 20) (hs' : s.w < 20)
    (hru : TS r.u) (hsu : TS s.u) :
    (ce.DL : ℝ) * FPoly.expand ι (locE ce c r s) = ∑ i ∈ range (locSlots ce.Gs).length,
      (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD i 0 : ℤ) : ℝ) *
        ι (dp (pc (((locSlots ce.Gs).getD i (0, 0)).1 + (uA r.u + uC s.u))
          (((locSlots ce.Gs).getD i (0, 0)).2 + (uC r.u + uA s.u)))) := by
  obtain ⟨hDL, hDL0, -, -, -, -⟩ := hs.win
  obtain ⟨D, hD⟩ : 400 ∣ ce.DL := Nat.dvd_of_mod_eq_zero hDL
  have hG : ∀ G ∈ ce.Gs, G < 28 := hs.codes.2.2.2
  have hla := Lint_len ce hs hr hs'
  have hlb := Lint_len ce hs hs' hr
  unfold locE
  rw [qexpC_win ce hr hs', qexpC_win ce hs' hr, cvalC_win ce hr, cvalC_win ce hs', lget_coe, lget_coe, expand_re, mul_assoc, locP_mul,
    sub_mul, sub_mul, neg_mul, expand_sub', expand_sub', expand_neg', holo_qab, conj_holo_qab, add_mul, add_mul,
    expand_add, expand_add, expand_CM, expand_CM, expand_CM, expand_sumX_inl, expand_sumX_inr,
    zipIdx_sum_range (fun G i => ((((((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
      ι s(Finsupp.single (fac G) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u))))),
    zipIdx_sum_range (fun G i => ((((((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
      ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac G) 1 + (kd (uC r.u) + kd (uA s.u))))))]
  simp only [lget_coe]
  rw [locSlots_length, sum_range_succ', two_mul, sum_range_add]
  have hgx : ∀ x < ce.Gs.length, ce.Gs.getD x 0 < 28 := fun x hx =>
    hG _ (by rw [List.getD_eq_getElem _ _ hx]; exact List.getElem_mem hx)
  have e1 : ∀ x ∈ range ce.Gs.length, (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD (x + 1) 0 : ℤ) : ℝ) *
      ι (dp (pc (((locSlots ce.Gs).getD (x + 1) (0, 0)).1 + (uA r.u + uC s.u))
        (((locSlots ce.Gs).getD (x + 1) (0, 0)).2 + (uC r.u + uA s.u)))) =
      -(((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (x + 1) : ℤ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD x 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u))) := by
    intro x hx
    rw [mem_range] at hx
    rw [W_succ _ _ _ _ _ _ hla hx, slot_succ _ hx, dp_slot (small_pow _ (hgx x hx)) (small_zero 1) hru hsu,
      kd_pow (hgx x hx), kd_zero, zero_add, fac_eq (hgx x hx)]
    push_cast; ring
  have e2 : ∀ x ∈ range ce.Gs.length,
      (((wslots ce.DL ce.wid ce.Lint (c.val + 1) r.w s.w).getD (ce.Gs.length + x + 1) 0 : ℤ) : ℝ) *
      ι (dp (pc (((locSlots ce.Gs).getD (ce.Gs.length + x + 1) (0, 0)).1 + (uA r.u + uC s.u))
        (((locSlots ce.Gs).getD (ce.Gs.length + x + 1) (0, 0)).2 + (uC r.u + uA s.u)))) =
      -(((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (x + 1) : ℤ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD x 0)) 1 + (kd (uC r.u) + kd (uA s.u)))) := by
    intro x hx
    rw [mem_range] at hx
    rw [W_succ' _ _ _ _ _ _ hla, slot_succ' _ hx, dp_slot (small_zero 1) (small_pow _ (hgx x hx)) hru hsu,
      kd_pow (hgx x hx), kd_zero, zero_add, fac_eq (hgx x hx)]
    push_cast; ring
  rw [sum_congr rfl e1, sum_congr rfl e2, W_zero, slot_zero, dp_slot (small_zero 1) (small_zero 1) hru hsu, kd_zero,
    zero_add, zero_add, sum_neg_distrib, sum_neg_distrib]
  simp only [zero_add]
  set ι0 := ι s(kd (uA r.u) + kd (uC s.u), kd (uC r.u) + kd (uA s.u))
  have hDLr : (ce.DL : ℝ) ≠ 0 := by positivity
  have hs1 : (ce.DL : ℝ) * ∑ i ∈ range ce.Gs.length,
      ((((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u)) =
      ∑ i ∈ range ce.Gs.length, ((lget 0 (lget [] (lget [] ce.Lint r.w) s.w) (i + 1) : ℤ) : ℝ) *
        ι s(Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uA r.u) + kd (uC s.u)), kd (uC r.u) + kd (uA s.u)) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; field_simp
  have hs2 : (ce.DL : ℝ) * ∑ i ∈ range ce.Gs.length,
      ((((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℚ) / ce.DL : ℚ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uC r.u) + kd (uA s.u))) =
      ∑ i ∈ range ce.Gs.length, ((lget 0 (lget [] (lget [] ce.Lint s.w) r.w) (i + 1) : ℤ) : ℝ) *
        ι s(kd (uA r.u) + kd (uC s.u), Finsupp.single (fac (ce.Gs.getD i 0)) 1 + (kd (uC r.u) + kd (uA s.u))) := by
    rw [mul_sum]; refine sum_congr rfl fun i _ => ?_; push_cast; field_simp
  set la0 : ℤ := lget 0 (lget [] (lget [] ce.Lint r.w) s.w) 0 with hla0
  set lb0 : ℤ := lget 0 (lget [] (lget [] ce.Lint s.w) r.w) 0 with hlb0
  set ka : ℕ := lget 0 ce.wid r.w with hka
  set kb : ℕ := lget 0 ce.wid s.w with hkb
  have hc0 : (ce.DL : ℝ) * (-((((la0 : ℚ) / ce.DL - (min (ka : ℚ) (kb : ℚ)) / 40 : ℚ) : ℝ)) -
      ((((lb0 : ℚ) / ce.DL - (min (kb : ℚ) (ka : ℚ)) / 40 : ℚ) : ℝ)) -
      ((((classMu c : ℚ) * ((ka : ℚ) / 20) * ((kb : ℚ) / 20) : ℚ) : ℝ))) =
      ((Int.sub (Int.sub (Int.sub (Int.ofNat (Nat.div (Nat.mul ce.DL (Nat.mul 20 (Nat.min ka kb))) 400))
        (Int.ofNat (Nat.div (Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb))) 400))) la0) lb0 : ℤ) : ℝ) := by
    have h1 : Nat.div (Nat.mul ce.DL (Nat.mul 20 (Nat.min ka kb))) 400 = D * (20 * min ka kb) := by
      rw [show Nat.mul ce.DL (Nat.mul 20 (Nat.min ka kb)) = 400 * (D * (20 * min ka kb)) by
        rw [hD]; simp only [Nat.mul_eq]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    have h2 : Nat.div (Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb))) 400 = D * ((c.val + 1) * (ka * kb)) := by
      rw [show Nat.mul ce.DL (Nat.mul (c.val + 1) (Nat.mul ka kb)) = 400 * (D * ((c.val + 1) * (ka * kb))) by
        rw [hD]; simp only [Nat.mul_eq]; ring]
      exact Nat.mul_div_cancel_left _ (by norm_num)
    rw [h1, h2]
    simp only [isub, Int.ofNat_eq_natCast]
    rw [min_comm (kb : ℚ)]
    have hD' : (ce.DL : ℝ) = 400 * D := by rw [hD]; push_cast; ring
    unfold classMu
    push_cast [Nat.cast_min]
    rw [hD']
    have hD0 : (D : ℝ) ≠ 0 := by
      intro h; rw [h, mul_zero] at hD'; exact hDLr hD'
    field_simp
    ring
  linear_combination (-1 : ℝ) * hs1 + (-1 : ℝ) * hs2 + ι0 * hc0
theorem lVec_sum (blk : Block) (r s : LRow) (hn : blk.n ≤ 1000) :
    ∑ d, lVec ce blk r d * lVec ce blk s d = (blk.k * ce.DL / ce.Sloc : ℝ) * zint blk.n r.A s.A := by
  have hq : (0 : ℝ) ≤ blk.k * ce.DL / ce.Sloc := by positivity
  have e : ∀ d : Fin 1000, lVec ce blk r d * lVec ce blk s d =
      if (d : ℕ) < blk.n then (blk.k * ce.DL / ce.Sloc : ℝ) * (fint r.A d * fint s.A d) else 0 := by
    intro d
    unfold lVec
    split_ifs with h
    · have := Real.mul_self_sqrt hq
      calc √(↑blk.k * ↑ce.DL / ↑ce.Sloc) * ↑(fint r.A ↑d) * (√(↑blk.k * ↑ce.DL / ↑ce.Sloc) * ↑(fint s.A ↑d)) =
          (√(↑blk.k * ↑ce.DL / ↑ce.Sloc) * √(↑blk.k * ↑ce.DL / ↑ce.Sloc)) * (↑(fint r.A ↑d) * ↑(fint s.A ↑d)) := by ring
        _ = _ := by rw [this]
    · simp
  simp only [e]
  rw [sum_fin_lt blk.n hn (fun d => (blk.k * ce.DL / ce.Sloc : ℝ) * (fint r.A d * fint s.A d)), ← Finset.mul_sum, zint]
  push_cast; rfl
theorem mem_lRows {blk : Block} {r : LRow} (h : r ∈ lRows blk) :
    ∃ g ∈ blk.groups, r.w < g.lo + g.rows.length ∧ r.u = g.u ∧ r.A ∈ g.rows := by
  obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp h
  obtain ⟨-, h2, h3, h4⟩ := mem_rowsFrom hr
  exact ⟨g, hg, h2, h3, h4⟩
theorem locB_mem {c : ℕ} {b : Block} (h : b ∈ locB ce c) : b ∈ ce.blocks ∧ b.cls = c ∧ isLoc b = true := by
  unfold locB at h
  rw [List.mem_filter] at h
  simpa using h
theorem H_loc_eq (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ)
    (j : Fin (locB ce c).length) :
    ∑ p, ∑ q, HW ce c j.succ p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c j.succ p q) =
      lf (fun n => ι c (dp n)) (blockOut ce (locB ce c)[j]) / ce.Sloc := by
  have hmem : (locB ce c)[j] ∈ locB ce c := List.getElem_mem j.2
  set B := (locB ce c)[j] with hB
  obtain ⟨hBb, hBc, hBl⟩ := locB_mem ce hmem
  have hbk := List.all_eq_true.mp (check_facts_blk ce hc).1 B hBb
  obtain ⟨-, -, -, hg⟩ := blockOK_loc ce hbk hBl
  obtain ⟨-, hn2, -, -, -⟩ := hs.loc B hBb hBl
  have hmu : B.mu = c.val + 1 := by rw [hx.mu B hBb hBl, hBc]
  have hSl : 0 < ce.Sloc := hs.dims.2.2.2.2.2.2.2.2.2.2.2
  set f : ℕ → ℝ := fun n => ι c (dp n)
  have hrow : ∀ r ∈ lRows B, r.w < 20 ∧ TS r.u ∧ rowOK B.n r.A = true := by
    intro r hr
    obtain ⟨g, hgm, h1, h2, h3⟩ := mem_lRows hr
    obtain ⟨g1, -, g3⟩ := hg g hgm
    exact ⟨by omega, h2 ▸ fun t ht => hs.codes.1 B hBb g (List.mem_append_left _ hgm) t ht, g1 _ h3⟩
  have key : ∀ r ∈ lRows B, ∀ s ∈ lRows B,
      locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) r s =
        (zint B.n r.A s.A : ℝ) * ((ce.DL : ℝ) * FPoly.expand (ι c) (locE ce c r s)) := by
    intro r hr s hs'
    obtain ⟨h1, h2, -⟩ := hrow r hr
    obtain ⟨h1', h2', -⟩ := hrow s hs'
    rw [locE_expand ce hs c (ι c) r s h1 h1' h2 h2', hmu]
    rfl
  have hsym : ∀ r ∈ B.groups.flatMap rowsG, ∀ s ∈ B.groups.flatMap rowsG,
      locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) r s =
        locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu) (locSlots ce.Gs) s r := by
    intro r hr s hs'
    rw [key r hr s hs', key s hs' r hr, zint_comm, locE_symm]
  obtain ⟨h1, -⟩ := blockOut_loc ce (g := f) hc hs hx hBb hBl
  rw [h1, LGsum_eq_DSum f B.groups hsym]
  have e : ∀ p q : Fin (lRows B).length, HW ce c j.succ p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c j.succ p q) =
      (fun r s : LRow => (∑ d, lVec ce B r d * lVec ce B s d) * FPoly.expand (ι c) (locE ce c r s))
        ((lRows B).get p) ((lRows B).get q) := by
    intro p q
    rw [show HW ce c j.succ p q = ∑ d, lVec ce B ((lRows B).get p) d * lVec ce B ((lRows B).get q) d from by
      simp only [HW, Fin.cases_succ]; exact Matrix.of_apply _ _ _]
    rfl
  show ∑ p : Fin (lRows B).length, ∑ q : Fin (lRows B).length, _ = _
  simp only [e]
  rw [fin_DSum (lRows B) (fun r s : LRow => (∑ d, lVec ce B r d * lVec ce B s d) * FPoly.expand (ι c) (locE ce c r s))]
  rw [DSum_congr (F' := fun r s => (B.k / ce.Sloc : ℝ) * locT f B.n (wslots ce.DL ce.wid ce.Lint B.mu)
    (locSlots ce.Gs) r s) (fun r hr s hs' => by
      rw [lVec_sum ce B r s hn2, key r hr s hs']
      have : (ce.DL : ℝ) ≠ 0 := by have := hs.win.2.1; positivity
      field_simp), DSum_mul]
  show _ = _ / _
  rw [show B.groups.flatMap rowsG = lRows B from rfl]
  ring
theorem monoK_zero : monoK (0 : K24) 0 = 1 := by
  unfold monoK
  rw [show Finsupp.sumFinsuppEquivProdFinsupp.symm ((0 : K24), (0 : K24)) = 0 from by ext x; rcases x with i | i <;> simp]
  rfl
theorem mapDomain_inl (K : K24) :
    Finsupp.mapDomain Sum.inl K = Finsupp.sumFinsuppEquivProdFinsupp.symm (K, (0 : K24)) := by
  ext y
  rcases y with i | i
  · rw [Finsupp.mapDomain_apply_of_injective Sum.inl_injective]; simp
  · rw [Finsupp.mapDomain_of_notMem_range]
    · simp
    · simp
theorem holo_CM (x : ℚ) (K : K24) : FPoly.holo (MvPolynomial.C x * monomial K 1) = MvPolynomial.C x * monoK K 0 := by
  unfold FPoly.holo monoK
  rw [map_mul, rename_C, rename_monomial, mapDomain_inl]
theorem expand_C (ι : Sym2 K24 → ℝ) (x : ℚ) : FPoly.expand ι (MvPolynomial.C x) = (x : ℝ) * ι s(0, 0) := by
  rw [← mul_one (MvPolynomial.C x), ← monoK_zero, expand_CM]
theorem expand_holo_q00 (ι : Sym2 K24 → ℝ) : FPoly.expand ι (FPoly.holo (q00 ce)) =
    -ι s(0, 0) + (dy ce.sig : ℝ) * ι s(kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code, 0) +
      ((ce.coords.zip ce.cq).map fun x => (dy x.2 : ℝ) * ι s(kd x.1.code, 0)).sum := by
  unfold q00
  have h1 : FPoly.holo (nF := 28) (MvPolynomial.C (-1 : ℚ)) = MvPolynomial.C (-1) := by unfold FPoly.holo; rw [rename_C]
  have hsum : ∀ l : List (Coord × (ℤ × ℕ)), FPoly.expand ι (FPoly.holo ((l.map fun x =>
      MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum)) =
      (l.map fun x => (dy x.2 : ℝ) * ι s(kd x.1.code, 0)).sum := by
    intro l
    induction l with
    | nil => simp [FPoly.holo, expand_zero]
    | cons x l ih =>
      rw [List.map_cons, List.sum_cons, show FPoly.holo (MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1 +
        (l.map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) =
        FPoly.holo (MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1) +
          FPoly.holo ((l.map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) from map_add _ _ _,
        expand_add, ih, holo_CM, expand_CM, List.map_cons, List.sum_cons]
  rw [show FPoly.holo (MvPolynomial.C (-1) + MvPolynomial.C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1 +
      ((ce.coords.zip ce.cq).map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) =
      FPoly.holo (MvPolynomial.C (-1)) + FPoly.holo (MvPolynomial.C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1) +
      FPoly.holo (((ce.coords.zip ce.cq).map fun x => MvPolynomial.C (dy x.2) * monomial (kd x.1.code) 1).sum) from by
        unfold FPoly.holo; rw [map_add, map_add],
    expand_add, expand_add, hsum, h1, expand_C, holo_CM, expand_CM]
  push_cast; ring
def locE0 (c : Fin 3) : FPoly 28 :=
  FPoly.re ((-FPoly.holo (qexpC ce 0 0) - FPoly.conj (FPoly.holo (qexpC ce 0 0)) -
    MvPolynomial.C ((classMu c : ℚ) * cvalC ce 0 * cvalC ce 0)) * 1 * FPoly.conj 1)
theorem locEntry_zero (c : Fin 3) (p q : Fin 1) :
    (toProgramme bd ce).locEntry c (0 : Fin ((locB ce c).length + 1)) p q = locE0 ce c := rfl
theorem lam_eq (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ p, ∑ q, HW ce c (0 : Fin ((locB ce c).length + 1)) p q *
      FPoly.expand (ι c) ((toProgramme bd ce).locEntry c (0 : Fin ((locB ce c).length + 1)) p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) := by
  show ∑ p : Fin 1, ∑ q : Fin 1, _ = _
  rw [Fin.sum_univ_one, Fin.sum_univ_one]
  rw [show HW ce c 0 (0 : Fin 1) (0 : Fin 1) = (dy (lget (0, 0) ce.lam c) : ℝ) / 2 from by
    simp only [HW, Fin.cases_zero]; exact Matrix.of_apply _ _ _, locEntry_zero]
  congr 1
  unfold locE0
  rw [show qexpC ce 0 0 = q00 ce from by unfold qexpC; rw [if_pos ⟨rfl, rfl⟩],
    show cvalC ce 0 = 1 from by rw [cvalC, Fin.cases_zero],
    show FPoly.conj (1 : FPoly 28) = 1 from map_one _, mul_one, mul_one, mul_one, mul_one, expand_re, expand_sub',
    expand_sub', expand_neg', expand_conj, expand_C]
  unfold classMu
  push_cast; ring
def kOfT (c : ℕ) (k : ℤ × ℤ × ℤ) : ℤ := if c = 0 then k.1 else if c = 1 then k.2.1 else k.2.2
theorem cpRow_sum (x : Coord) (F : ℕ → ℝ) (c : ℕ) : ∀ (ys : List Coord) (ks : List (ℤ × ℤ × ℤ))
    (os : List (ℤ × ℕ)) (tail : List CPE), os.length = ys.length → ks.length = ys.length →
    ((cpRow x ks ys os tail).map fun e => (kOf c e : ℝ) * F e.code).sum =
      ((ys.zip ks).map fun p => (kOfT c p.2 : ℝ) * F (pc x.code p.1.code)).sum +
        (tail.map fun e => (kOf c e : ℝ) * F e.code).sum
  | [], ks, os, tail, _, _ => by
    show (tail.map fun e => (kOf c e : ℝ) * F e.code).sum = _
    simp
  | y :: ys, [], _, _, _, h2 => by simp at h2
  | y :: ys, _ :: _, [], _, h1, _ => by simp at h1
  | y :: ys, k :: ks, o :: os, tail, h1, h2 => by
    have e : cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail := rfl
    rw [e, List.map_cons, List.sum_cons, cpRow_sum x F c ys ks os tail (by simpa using h1) (by simpa using h2),
      List.zip_cons_cons, List.map_cons, List.sum_cons]
    simp only [kOf, kOfT]
    ring
theorem cpRow_zero (x : Coord) (F : ℕ → ℝ) (c : ℕ) : ∀ (ys : List Coord) (os : List (ℤ × ℕ)) (tail : List CPE),
    ((cpRow x [] ys os tail).map fun e => (kOf c e : ℝ) * F e.code).sum =
      (tail.map fun e => (kOf c e : ℝ) * F e.code).sum
  | [], os, tail => rfl
  | y :: ys, [], tail => rfl
  | y :: ys, o :: os, tail => by
    have e : cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail := rfl
    rw [e, List.map_cons, List.sum_cons, cpRow_zero x F c ys os tail]
    simp [kOf]
theorem cpList_zero (F : ℕ → ℝ) (c : ℕ) : ∀ ds : List Coord,
    ((cpList ds []).map fun e => (kOf c e : ℝ) * F e.code).sum = 0
  | [] => rfl
  | x :: ys => by
    rw [show cpList (x :: ys) [] = cpRow x [] (x :: ys) x.orow (cpList ys []) from rfl, cpRow_zero, cpList_zero F c ys]
theorem corrRow_eq (T : ℕ) (lam : List (ℤ × ℕ)) (bq : ℕ) (sig : ℤ × ℕ) : ∀ (cq : List (ℤ × ℕ)) (b0 : ℕ),
    (List.rec (motive := fun _ => Nat → List (Int × Int × Int)) (fun _ => [])
      (fun cb _ ih b => (corr T (lam.getD 0 (0, 0)) 0 b bq sig cb, corr T (lam.getD 1 (0, 0)) 1 b bq sig cb,
        corr T (lam.getD 2 (0, 0)) 2 b bq sig cb) :: ih (Nat.add b 1)) cq) b0 =
      (cq.zipIdx b0).map fun p => (corr T (lam.getD 0 (0, 0)) 0 p.2 bq sig p.1,
        corr T (lam.getD 1 (0, 0)) 1 p.2 bq sig p.1, corr T (lam.getD 2 (0, 0)) 2 p.2 bq sig p.1)
  | [], _ => rfl
  | cb :: cq, b0 => by
    rw [List.zipIdx_cons, List.map_cons, ← corrRow_eq T lam bq sig cq (b0 + 1)]
theorem zip_zipIdx_sum {α β : Type} (dy' : α) (dc : β) (H : α → β → ℕ → ℝ) : ∀ (ys : List α) (cs : List β) (k : ℕ),
    ys.length = cs.length →
    ((ys.zip (cs.zipIdx k)).map fun p => H p.1 p.2.1 p.2.2).sum =
      ∑ b ∈ range ys.length, H (ys.getD b dy') (cs.getD b dc) (k + b)
  | [], _, _, _ => by simp
  | y :: ys, [], _, h => by simp at h
  | y :: ys, c :: cs, k, h => by
    rw [List.zipIdx_cons, List.zip_cons_cons, List.map_cons, List.sum_cons,
      zip_zipIdx_sum dy' dc H ys cs (k + 1) (by simpa using h), List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, add_zero]
    rw [add_comm]
    congr 1
    refine sum_congr rfl fun i _ => ?_
    congr 1; omega
theorem zip_sum {α β : Type} (dy' : α) (dc : β) (H : α → β → ℝ) : ∀ (ys : List α) (cs : List β),
    ys.length = cs.length →
    ((ys.zip cs).map fun p => H p.1 p.2).sum = ∑ b ∈ range ys.length, H (ys.getD b dy') (cs.getD b dc)
  | [], _, _ => by simp
  | y :: ys, [], h => by simp at h
  | y :: ys, c :: cs, h => by
    rw [List.zip_cons_cons, List.map_cons, List.sum_cons, zip_sum dy' dc H ys cs (by simpa using h),
      List.length_cons, sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    rw [add_comm]
theorem iadd (a b : ℤ) : Int.add a b = a + b := rfl
theorem imul (a b : ℤ) : Int.mul a b = a * b := rfl
theorem cond_beq {α : Type*} (x y : ℕ) (a b : α) : cond (Nat.beq x y) a b = if x = y then a else b := by
  by_cases h : x = y
  · rw [show Nat.beq x y = true from Nat.beq_eq.mpr h, cond_true, if_pos h]
  · rw [show Nat.beq x y = false from by
      rcases h' : Nat.beq x y with _ | _
      · rfl
      · exact absurd (Nat.beq_eq.mp h') h, cond_false, if_neg h]
theorem div_pow_cast {T e : ℕ} (h : T % 2 ^ e = 0) :
    ((Nat.div T (Nat.shiftLeft 1 e) : ℕ) : ℝ) = (T : ℝ) / 2 ^ e := by
  rw [shiftLeft_one, ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by positivity)]
  push_cast; ring
theorem classA_val (c : Fin 3) : classA c = if (c : ℕ) = 0 then 1 else if (c : ℕ) = 1 then 1 / 2 else 0 := by
  fin_cases c <;> simp [classA]
theorem corr_val (T : ℕ) (lam sig cb : ℤ × ℕ) (c : Fin 3) (b bq : ℕ) (h2 : T % 2 = 0)
    (h1 : T % 2 ^ (lam.2 + 1) = 0) (hs : T % 2 ^ (lam.2 + sig.2) = 0) (hb : T % 2 ^ (lam.2 + cb.2) = 0) :
    (corr T lam c b bq sig cb : ℝ) = T * ((if b = 0 then classA c - (dy lam : ℝ) * (1 - c) / 2 else 0) +
      (if b = bq then (dy lam : ℝ) * dy sig else 0) + (dy lam : ℝ) * dy cb) := by
  unfold corr
  generalize hq1 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 1)) = q1
  generalize hq2 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 sig.2)) = q2
  generalize hq3 : Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 cb.2)) = q3
  generalize hq4 : Nat.div T 2 = q4
  have e1 : (q1 : ℝ) = T / 2 ^ (lam.2 + 1) := by rw [← hq1]; exact div_pow_cast h1
  have e2 : (q2 : ℝ) = T / 2 ^ (lam.2 + sig.2) := by rw [← hq2]; exact div_pow_cast hs
  have e3 : (q3 : ℝ) = T / 2 ^ (lam.2 + cb.2) := by rw [← hq3]; exact div_pow_cast hb
  have e4 : (q4 : ℝ) = T / 2 := by
    rw [← hq4, ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h2) (by norm_num)]; push_cast; ring
  simp only [isub, iadd, imul, cond_beq, Int.subNatNat_eq_coe, Int.ofNat_eq_natCast]
  rw [classA_val]
  unfold dy
  split_ifs <;> push_cast <;> simp only [e1, e2, e3, e4] <;> field_simp <;> ring
theorem check_T_pos (hc : check ce = true) : 0 < Tsc ce := by
  have h := hc
  unfold check checkWith at h
  simp only [Bool.and_eq_true] at h
  have h1 := Nat.ble_eq.mp h.1.1.1.1.1.1.1.1.2
  by_contra h0
  have hT : Tsc ce = 0 := by omega
  rw [show Nat.shiftLeft ce.S KB = Tsc ce from rfl, hT] at h1
  simp [ndiv, Nat.mul_eq] at h1
theorem coords_cons (hs : StructOK ce) : ∃ x0 ys, ce.coords = x0 :: ys ∧ x0.code = 0 := by
  obtain ⟨hne, -, hm, -, hn0, -⟩ := hs.z0
  have hb0 : ce.blocks.headD dfltBlock ∈ ce.blocks := by
    rcases h : ce.blocks with _ | ⟨b, bs⟩
    · exact absurd h hne
    · simp
  have h1 := (hs.mom _ hb0 hm).1
  rw [hn0] at h1
  rcases h : ce.coords with _ | ⟨x0, ys⟩
  · rw [h] at h1; simp at h1
  · refine ⟨x0, ys, rfl, ?_⟩
    have := hs.first
    rw [h] at this
    exact this
theorem kOfT_corr (T : ℕ) (lam : List (ℤ × ℕ)) (bq : ℕ) (sig cb : ℤ × ℕ) (b : ℕ) (c : Fin 3) :
    kOfT c (corr T (lam.getD 0 (0, 0)) 0 b bq sig cb, corr T (lam.getD 1 (0, 0)) 1 b bq sig cb,
      corr T (lam.getD 2 (0, 0)) 2 b bq sig cb) = corr T (lam.getD c (0, 0)) c b bq sig cb := by
  fin_cases c <;> rfl
theorem corr_part (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ((cpsC ce).map fun e => (kOf c e : ℝ) * ι c (dp e.code)).sum / Tsc ce =
      classA c * ι c s(0, 0) - (dy (lget (0, 0) ce.lam c) : ℝ) / 2 *
        (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) - ((c.val : ℝ) + 1) * ι c s(0, 0)) := by
  obtain ⟨-, -, -, hcorr, hcq, hlam⟩ := check_facts_blk ce hc
  have hT := check_T_pos ce hc
  obtain ⟨x0, ys, hco, hx0⟩ := coords_cons ce hs
  have horow : x0.orow.length = (x0 :: ys).length := by
    have := hs.orow; rw [hco] at this
    simp only [OrowOK, Bool.and_eq_true, beq_iff_eq] at this
    rw [this.1, List.length_cons]
  set F : ℕ → ℝ := fun n => ι c (dp n)
  have hks : (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq) = (ce.cq.zipIdx 0).map fun p =>
      (corr (Tsc ce) (ce.lam.getD 0 (0, 0)) 0 p.2 ce.bq ce.sig p.1, corr (Tsc ce) (ce.lam.getD 1 (0, 0)) 1 p.2 ce.bq ce.sig p.1,
        corr (Tsc ce) (ce.lam.getD 2 (0, 0)) 2 p.2 ce.bq ce.sig p.1) := corrRow_eq _ _ _ _ ce.cq 0
  have hcq' : ce.cq.length = (x0 :: ys).length := by rw [hcq, hco]
  rw [show cpsC ce = cpRow x0 (corrRow (Tsc ce) ce.lam ce.bq ce.sig ce.cq) (x0 :: ys) x0.orow (cpList ys []) from by
      unfold cpsC; rw [hco]; rfl,
    cpRow_sum x0 F c (x0 :: ys) _ x0.orow _ horow (by rw [hks, List.length_map, List.length_zipIdx, hcq']),
    cpList_zero F c ys, add_zero, hks, List.zip_map_right, List.map_map]
  have hl : ce.lam.getD c (0, 0) ∈ ce.lam := by
    rw [List.getD_eq_getElem _ _ (by rw [hlam]; exact c.2)]; exact List.getElem_mem _
  unfold corrOK at hcorr
  simp only [Bool.and_eq_true, List.all_eq_true] at hcorr
  obtain ⟨h2, hall⟩ := hcorr
  obtain ⟨⟨h1, hsg⟩, hcb⟩ := hall _ hl
  have h2' : Tsc ce % 2 = 0 := Nat.beq_eq.mp h2
  have h1' : Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + 1) = 0 := by
    have := Nat.beq_eq.mp h1; rwa [shiftLeft_one] at this
  have hsg' : Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + ce.sig.2) = 0 := by
    have := Nat.beq_eq.mp hsg; rwa [shiftLeft_one] at this
  have hcb' : ∀ b < (x0 :: ys).length, Tsc ce % 2 ^ ((ce.lam.getD c (0, 0)).2 + (ce.cq.getD b (0, 0)).2) = 0 := by
    intro b hb
    have hm : ce.cq.getD b (0, 0) ∈ ce.cq := by
      rw [List.getD_eq_getElem _ _ (by rw [hcq']; exact hb)]; exact List.getElem_mem _
    have := Nat.beq_eq.mp (hcb _ hm); rwa [shiftLeft_one] at this
  rw [List.map_congr_left (g := fun p => (corr (Tsc ce) (ce.lam.getD c (0, 0)) c p.2.2 ce.bq ce.sig p.2.1 : ℝ) *
      F (pc x0.code p.1.code)) (fun p _ => by simp only [Function.comp, Prod.map, id, kOfT_corr]),
    zip_zipIdx_sum ⟨0, 1, 0, []⟩ (0, 0) (fun y cb b => (corr (Tsc ce) (ce.lam.getD c (0, 0)) c b ce.bq ce.sig cb : ℝ) *
      F (pc x0.code y.code)) (x0 :: ys) ce.cq 0 hcq'.symm, Finset.sum_div]
  have hTr : (Tsc ce : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  set N := (x0 :: ys).length with hN
  have hbqN : ce.bq < N := by rw [hN, ← hco]; exact hx.bq
  have hF : ∀ b, F (pc x0.code ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) =
      ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) := by
    intro b
    have hP : ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code < PM := by
      rcases Nat.lt_or_ge b N with h | h
      · rw [List.getD_eq_getElem _ _ h]
        exact (hs.codes.2.1 _ (by rw [hco]; exact List.getElem_mem h)).lt_PM
      · rw [List.getD_eq_default _ _ h]; exact (small_zero dB).lt_PM
    simp only [F]
    rw [hx0, dp_pc (small_zero dB).lt_PM hP, kd_zero]
  have hsum : ∀ b ∈ range N, (corr (Tsc ce) (ce.lam.getD c (0, 0)) c (0 + b) ce.bq ce.sig (ce.cq.getD b (0, 0)) : ℝ) *
      F (pc x0.code ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) / Tsc ce =
      (if b = 0 then classA c - (dy (ce.lam.getD c (0, 0)) : ℝ) * (1 - c) / 2 else 0) *
          ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) +
        (if b = ce.bq then (dy (ce.lam.getD c (0, 0)) : ℝ) * dy ce.sig else 0) *
          ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code) +
        (dy (ce.lam.getD c (0, 0)) : ℝ) * (dy (ce.cq.getD b (0, 0)) * ι c s(0, kd ((x0 :: ys).getD b ⟨0, 1, 0, []⟩).code)) := by
    intro b hb
    rw [zero_add, corr_val _ _ _ _ c b ce.bq h2' h1' hsg' (hcb' b (mem_range.mp hb)), hF]
    field_simp
  rw [sum_congr rfl hsum, sum_add_distrib, sum_add_distrib]
  simp only [ite_mul, zero_mul, sum_ite_eq', mem_range, if_pos (show 0 < N by simp [hN]), if_pos hbqN]
  rw [← Finset.mul_sum]
  rw [expand_holo_q00, hco, zip_sum ⟨0, 1, 0, []⟩ (0, 0) (fun x y => (dy y : ℝ) * ι c s(kd x.code, 0)) (x0 :: ys) ce.cq
    hcq'.symm, lget_eq_getD, lget_eq_getD]
  simp only [List.getD_cons_zero, hx0, kd_zero]
  rw [Sym2.eq_swap (a := kd ((x0 :: ys).getD ce.bq ⟨0, 1, 0, []⟩).code)]
  simp only [Sym2.eq_swap (b := (0 : K24))]
  rw [← hN]
  ring
theorem codes_X (c : Fin 3) : ∀ x ∈ Xc ce c, x.1 ∈ codesC ce := by
  intro x hx
  unfold codesC
  rw [List.mem_toFinset]
  fin_cases c <;> simp only [List.map_append, List.mem_append, List.mem_map] <;>
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨x, hx, rfl⟩)))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))))
    | exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))))
theorem codes_Y (c : Fin 3) : ∀ x ∈ Yc ce c, x.1 ∈ codesC ce := by
  intro x hx
  unfold codesC
  rw [List.mem_toFinset]
  fin_cases c <;> simp only [List.map_append, List.mem_append, List.mem_map] <;>
    first
    | exact Or.inl (Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩)))
    | exact Or.inl (Or.inl (Or.inr ⟨x, hx, rfl⟩))
    | exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
theorem codes_cps : ∀ e ∈ cpsC ce, e.code ∈ codesC ce := by
  intro e he
  unfold codesC
  rw [List.mem_toFinset, List.mem_append]
  exact Or.inr (List.mem_map.mpr ⟨e, he, rfl⟩)
theorem div_cast_of_mod {T S : ℕ} (h : T % S = 0) : ((Nat.div T S : ℕ) : ℝ) = (T : ℝ) / S := by
  rcases Nat.eq_zero_or_pos S with h0 | h0
  · subst h0; simp [ndiv]
  · rw [ndiv, Nat.cast_div (Nat.dvd_of_mod_eq_zero h) (by positivity)]
theorem Tsc_mod {S' : ℕ} (h : ce.S % S' = 0) : Tsc ce % S' = 0 := by
  unfold Tsc
  rw [show Nat.shiftLeft ce.S KB = ce.S * 2 ^ KB from shl_eq _ _]
  exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right (Nat.dvd_of_mod_eq_zero h) _)
theorem Vsum (hc : check ce = true) (hs : StructOK ce) (c : Fin 3) (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) =
      ((cpsC ce).map fun e => (kOf c e : ℝ) * ι c (dp e.code)).sum / Tsc ce -
        lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom - lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc := by
  obtain ⟨-, hSm, hSl, -⟩ := check_facts_blk ce hc
  have hT := check_T_pos ce hc
  have hTr : (Tsc ce : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have e : ∀ n, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) = (corrAt ce c n : ℝ) * ι c (dp n) / Tsc ce -
      ((cmS ce : ℝ) / Tsc ce) * ((valAt (Xc ce c) n : ℝ) * ι c (dp n)) -
      ((clS ce : ℝ) / Tsc ce) * ((valAt (Yc ce c) n : ℝ) * ι c (dp n)) := by
    intro n; unfold Vc; push_cast; ring
  simp only [e, sum_sub_distrib, ← sum_div, ← mul_sum]
  rw [corrAt_sum ce _ c _ (codes_cps ce), valAt_sum _ _ _ (codes_X ce c), valAt_sum _ _ _ (codes_Y ce c)]
  have hSm0 : (ce.Smom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.dims.2.2.2.2.2.2.2.2.2.2.1.ne'
  have hSl0 : (ce.Sloc : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs.dims.2.2.2.2.2.2.2.2.2.2.2.ne'
  have h1 : (cmS ce : ℝ) / Tsc ce = 1 / ce.Smom := by
    unfold cmS; rw [div_cast_of_mod (Tsc_mod ce hSm)]
    field_simp
  have h2 : (clS ce : ℝ) / Tsc ce = 1 / ce.Sloc := by
    unfold clS; rw [div_cast_of_mod (Tsc_mod ce hSl)]
    field_simp
  rw [h1, h2]
  ring
theorem blocks_cons (hs : StructOK ce) : ce.blocks = ce.blocks.headD dfltBlock :: ce.blocks.tail := by
  obtain ⟨hne, -⟩ := hs.z0
  rcases h : ce.blocks with _ | ⟨b, bs⟩
  · exact absurd h hne
  · rfl
theorem mom_class (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom =
      (if (c : ℕ) = 0 then (1 / ce.Smom : ℝ) * TL (fun n => ι c (dp n)) (ce.blocks.headD dfltBlock).n
        (ce.blocks.headD dfltBlock).k (((ce.blocks.headD dfltBlock).groups ++
          (ce.blocks.headD dfltBlock).rest).map mrow) else 0) +
      ∑ i, ∑ l, ZuW ce c i l * FPoly.expand (ι c) ((toProgramme bd ce).uEntry c i l) := by
  obtain ⟨-, h0c, h0m, -⟩ := hs.z0
  have hf : ∀ b ∈ ce.blocks.filter (selB c false), lf (fun n => ι c (dp n)) (blockOut ce b) =
      TL (fun n => ι c (dp n)) b.n b.k ((b.groups ++ b.rest).map mrow) := by
    intro b hb
    rw [List.mem_filter] at hb
    exact (blockOut_mom ce (g := fun n => ι c (dp n)) hc hs hb.1 ((selB_false c b).mp hb.2).2).1
  rw [Zu_eq ce bd hs c ι]
  unfold Xc
  rw [lf_classList ce hc hs hx, List.map_congr_left hf, blocks_cons ce hs, List.filter_cons, List.tail_cons]
  by_cases h : (c : ℕ) = 0
  · rw [if_pos ((selB_false _ _).mpr ⟨h0c.trans h.symm, h0m⟩), if_pos h, List.map_cons, List.sum_cons]
    simp only [List.headD_cons]
    ring
  · rw [if_neg (fun h' => h (((selB_false _ _).mp h').1.symm.trans h0c)), if_neg h]
    ring
theorem locB_eq (c : ℕ) : locB ce c = ce.blocks.filter (selB c true) := by
  unfold locB
  refine List.filter_congr fun b _ => ?_
  rw [Bool.eq_iff_iff, decide_eq_true_iff, selB_true]
theorem loc_class (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (c : Fin 3)
    (ι : Fin 3 → Sym2 K24 → ℝ) :
    ∑ b, ∑ p, ∑ q, HW ce c b p q * FPoly.expand (ι c) ((toProgramme bd ce).locEntry c b p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) + lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc := by
  show ∑ b : Fin ((locB ce c).length + 1), _ = _
  rw [Fin.sum_univ_succ, lam_eq ce bd c ι]
  congr 1
  rw [Finset.sum_congr rfl fun j _ => H_loc_eq ce bd hc hs hx c ι j]
  have := Fin.sum_univ_fun_getElem (locB ce c) (fun B => lf (fun n => ι c (dp n)) (blockOut ce B) / ce.Sloc)
  refine this.trans ?_
  unfold Yc
  rw [lf_classList ce hc hs hx, ← locB_eq]
  simp only [div_eq_mul_inv]
  rw [List.sum_map_mul_right]
theorem blockSum_eq_of (hc : check ce = true) (hs : StructOK ce) (hx : LocExtra ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme bd ce).objective ι - (toProgramme bd ce).blockSum (Z0W ce) (ZuW ce) (HW ce) ι =
      (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
        ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) := by
  have hV := fun c => Vsum ce hc hs c ι
  have hC := fun c => corr_part ce hc hs hx c ι
  have hM : ∀ c : Fin 3, lf (fun n => ι c (dp n)) (Xc ce c) / ce.Smom =
      (if (c : ℕ) = 0 then (1 / ce.Smom : ℝ) * TL (fun n => ι c (dp n)) (ce.blocks.headD dfltBlock).n
        (ce.blocks.headD dfltBlock).k (((ce.blocks.headD dfltBlock).groups ++
          (ce.blocks.headD dfltBlock).rest).map mrow) else 0) +
      ∑ i : Fin ((toProgramme bd ce).nu c), ∑ l : Fin ((toProgramme bd ce).nu c),
        ZuW ce c i l * FPoly.expand (nF := (toProgramme bd ce).nF) (ι c) ((toProgramme bd ce).uEntry c i l) :=
    fun c => mom_class ce bd hc hs hx c ι
  have hH : ∀ c : Fin 3, ∑ b : Fin ((toProgramme bd ce).nlb c), ∑ p : Fin ((toProgramme bd ce).nl c b),
      ∑ q : Fin ((toProgramme bd ce).nl c b), HW ce c b p q *
        FPoly.expand (nF := (toProgramme bd ce).nF) (ι c) ((toProgramme bd ce).locEntry c b p q) =
      (dy (lget (0, 0) ce.lam c) : ℝ) / 2 * (-2 * FPoly.expand (ι c) (FPoly.holo (q00 ce)) -
        ((c.val : ℝ) + 1) * ι c s(0, 0)) + lf (fun n => ι c (dp n)) (Yc ce c) / ce.Sloc :=
    fun c => loc_class ce bd hc hs hx c ι
  have hZ : ∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      Z0W ce a b * ι 0 s((toProgramme bd ce).key a, (toProgramme bd ce).key b) =
      (1 / ce.Smom : ℝ) * TL (fun n => ι 0 (dp n)) (ce.blocks.headD dfltBlock).n (ce.blocks.headD dfltBlock).k
        (((ce.blocks.headD dfltBlock).groups ++ (ce.blocks.headD dfltBlock).rest).map mrow) := Z0_eq ce bd hs ι
  have hZM : (∑ a : Fin (toProgramme bd ce).N, ∑ b : Fin (toProgramme bd ce).N,
      Z0W ce a b * (toProgramme bd ce).Mtap a b) =
      ∑ a : Fin ce.coords.length, ∑ b : Fin ce.coords.length, Z0W ce a b * (toProgramme bd ce).Mtap a b := rfl
  have hM0 := hM 0
  have hM1 := hM 1
  have hM2 := hM 2
  rw [if_pos (show ((0 : Fin 3) : ℕ) = 0 from rfl)] at hM0
  rw [if_neg (show ((1 : Fin 3) : ℕ) ≠ 0 by decide)] at hM1
  rw [if_neg (show ((2 : Fin 3) : ℕ) ≠ 0 by decide)] at hM2
  have hO : (toProgramme bd ce).objective ι = ∑ c : Fin 3, classA c * ι c s((0 : K24), 0) := rfl
  rw [hO]
  unfold Programme.blockSum
  simp only [hV, mul_sub, sum_sub_distrib, Fin.sum_univ_three]
  erw [hZ]
  linear_combination -(hC 0 + hC 1 + hC 2) + (hM0 + hM1 + hM2) - (hH 0 + hH 1 + hH 2) + hZM
end Distinct67.MarkedPF.LB
end
end Src_Distinct67_MarkedPF_SoundBlock
section Src_Distinct67_MarkedPF_SoundMain
open MvPolynomial Matrix
noncomputable section
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
variable (ce : Cert) (bd : Base)
theorem blockSum_eq (hc : check ce = true) (hs : StructOK ce) (ι : Fin 3 → Sym2 K24 → ℝ) :
    (toProgramme bd ce).objective ι - (toProgramme bd ce).blockSum (Z0W ce) (ZuW ce) (HW ce) ι =
      (∑ a, ∑ b, Z0W ce a b * (toProgramme bd ce).Mtap a b) +
        ∑ c : Fin 3, ∑ n ∈ codesC ce, (Vc ce c n : ℝ) / Tsc ce * ι c (dp n) := by
  exact LB.blockSum_eq_of ce bd hc hs ⟨hs.locK, hs.mu, hs.bq, hs.tot⟩ ι
theorem verified_of_check (hc : check ce = true) (hs : StructOK ce) (hm : MomentHyp bd ce)
    (hf : finalOK ce = true) :
    (toProgramme bd ce).Verified (1715120912444453 / 2000000000000000) := by
  refine ⟨Z0W ce, ZuW ce, HW ce, betaW ce bd, sW ce, kapW ce, BW ce, Z0W_psd ce, ZuW_psd ce,
    HW_psd ce hs, fun ι => ?_, bounds_ok ce bd hc hs hm, ?_⟩
  · rw [blockSum_eq ce bd hc hs ι, coef_split ce bd hc hs ι, betaW]
    have e : ∀ a b : Fin (toProgramme bd ce).N, (if a ≤ b then sW ce a b * ((∑ c : Fin 3,
        ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b)) - (toProgramme bd ce).Oval a b) else 0) =
        (if a ≤ b then sW ce a b * ∑ c : Fin 3, ι c s((toProgramme bd ce).key a, (toProgramme bd ce).key b) else 0)
          - (if a ≤ b then sW ce a b * (toProgramme bd ce).Oval a b else 0) := by
      intro a b; split_ifs <;> ring
    simp only [e, Finset.sum_sub_distrib]
    abel
  · exact_mod_cast final_ineq ce bd hc hs hm hf
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_SoundMain
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
