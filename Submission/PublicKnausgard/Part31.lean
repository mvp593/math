/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
-- Public proof by Kristian Muri Knausgård, adapted to this package. See NOTICE.
import Submission.PublicKnausgard.Part30
import Lean
section Src_Distinct67_WPF_Base16Check

namespace Distinct67.WPF.B16

set_option maxRecDepth 100000

theorem chk_wid : ∀ a < 16, lget 0 D.cert.wid a = if a = 0 then 16 else a := by decide +kernel

theorem chk_table : ∀ a < 16, ∀ b < 16, ∀ i < 25,
    lhsC (lget 0 D.cert.wid a) (lget 0 D.cert.wid b) i = rhsC D.cert a b i := by
  intro a ha
  interval_cases a
  · exact chk_table0
  · exact chk_table1
  · exact chk_table2
  · exact chk_table3
  · exact chk_table4
  · exact chk_table5
  · exact chk_table6
  · exact chk_table7
  · exact chk_table8
  · exact chk_table9
  · exact chk_table10
  · exact chk_table11
  · exact chk_table12
  · exact chk_table13
  · exact chk_table14
  · exact chk_table15

theorem chk_Gs : ∀ G ∈ D.cert.Gs, G % 24 < 23 := by decide +kernel

theorem chk_coords : ∀ x ∈ D.cert.coords, len16 x.code ≤ 16 := by decide +kernel

theorem chk_loc : ∀ blk ∈ D.cert.blocks, isLoc blk = true → ∀ g ∈ blk.groups,
    g.lo + g.rows.length ≤ 16 ∧ (uA g.u = 0 ∨ uC g.u = 0) ∧ len16 (uA g.u) ≤ 16 ∧ len16 (uC g.u) ≤ 16 := by
  decide +kernel

theorem chk_bq : (lget ⟨0, 1, 0, []⟩ D.cert.coords D.cert.bq).code = 257 ^ 23 := by decide +kernel

theorem chk_cq : ∀ x ∈ D.cert.coords.zip D.cert.cq, x.2.1 = 0 ∨ dg 257 x.1.code 23 = 0 := by decide +kernel

theorem chk_sig : D.cert.sig.1 ≠ 0 := by decide +kernel

end Distinct67.WPF.B16
end Src_Distinct67_WPF_Base16Check

section Src_Distinct67_WPF_Base16

open MvPolynomial

noncomputable section

namespace Distinct67.WPF.B16

structure Facts (ce : Cert) : Prop where
  wid : ∀ a < 16, lget 0 ce.wid a = if a = 0 then 16 else a
  table : ∀ a < 16, ∀ b < 16, ∀ i < 25, lhsC (lget 0 ce.wid a) (lget 0 ce.wid b) i = rhsC ce a b i
  Gs : ∀ G ∈ ce.Gs, G % 24 < 23
  coords : ∀ x ∈ ce.coords, len16 x.code ≤ 16
  loc : ∀ blk ∈ ce.blocks, isLoc blk = true → ∀ g ∈ blk.groups,
    g.lo + g.rows.length ≤ 16 ∧ (uA g.u = 0 ∨ uC g.u = 0) ∧ len16 (uA g.u) ≤ 16 ∧ len16 (uC g.u) ≤ 16
  bq : (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code = 257 ^ 23
  cq : ∀ x ∈ ce.coords.zip ce.cq, x.2.1 = 0 ∨ dg 257 x.1.code 23 = 0
  sig : ce.sig.1 ≠ 0

theorem facts16 : Facts D.cert := ⟨chk_wid, chk_table, chk_Gs, chk_coords, chk_loc, chk_bq, chk_cq, chk_sig⟩

abbrev P (ce : Cert) : Programme := toProgramme (baseOf ce) ce

section Len

variable {L : Fin 24 → Letter}

theorem lenLE_add {p q : MvPolynomial (Fin 24) ℝ} {h : ℝ} (hp : lpLenLE L p h) (hq : lpLenLE L q h) :
    lpLenLE L (p + q) h := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h1
  · exact hp m h1
  · exact hq m h1

theorem lenLE_sub {p q : MvPolynomial (Fin 24) ℝ} {h : ℝ} (hp : lpLenLE L p h) (hq : lpLenLE L q h) :
    lpLenLE L (p - q) h := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_sub (Fin 24) p q hm) with h1 | h1
  · exact hp m h1
  · exact hq m h1

theorem lenLE_zero {h : ℝ} : lpLenLE L (0 : MvPolynomial (Fin 24) ℝ) h := by
  intro m hm; simp at hm

theorem lenLE_C (c : ℝ) {h : ℝ} (hh : 0 ≤ h) : lpLenLE L (C c) h := by
  intro m hm
  have : m = 0 := by
    by_contra hne
    exact (MvPolynomial.mem_support_iff.mp hm) (by rw [MvPolynomial.coeff_C, if_neg (Ne.symm hne)])
  subst this
  rw [monoLen_zero]; exact hh

theorem monoLen_single (i : Fin 24) : monoLen L (Finsupp.single i 1) = (L i).len := by
  unfold monoLen
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Ne.symm hj]
  · simp

theorem lenLE_CX (c : ℝ) (i : Fin 24) {h : ℝ} (hc : c = 0 ∨ (L i).len ≤ h) : lpLenLE L (C c * X i) h := by
  rcases hc with hc | hc
  · rw [hc, map_zero, zero_mul]; exact lenLE_zero
  · intro m hm
    rw [MvPolynomial.C_mul_X_eq_monomial] at hm
    have := MvPolynomial.support_monomial_subset hm
    rw [Finset.mem_singleton.mp this, monoLen_single]; exact hc

theorem lenLE_X (i : Fin 24) {h : ℝ} (hc : (L i).len ≤ h) : lpLenLE L (X i) h := by
  have := lenLE_CX (L := L) 1 i (Or.inr hc)
  rwa [map_one, one_mul] at this

theorem lenLE_sum {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 24) ℝ) {h : ℝ}
    (hf : ∀ i ∈ s, lpLenLE L (f i) h) : lpLenLE L (∑ i ∈ s, f i) h := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact lenLE_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact lenLE_add (hf a (Finset.mem_insert_self a s)) (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem lenLE_pow {p : MvPolynomial (Fin 24) ℝ} {h : ℝ} (hh : 0 ≤ h) (hp : lpLenLE L p h) :
    ∀ n : ℕ, lpLenLE L (p ^ n) (n * h)
  | 0 => by rw [pow_zero, ← map_one C]; exact lenLE_C 1 (by simp)
  | n + 1 => by
    rw [pow_succ]
    have := (lenLE_pow hh hp n).mul L hp
    convert this using 1
    push_cast; ring

theorem lenLE_prod {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial (Fin 24) ℝ) (hl : ι → ℝ)
    (hf : ∀ i ∈ s, lpLenLE L (f i) (hl i)) : lpLenLE L (∏ i ∈ s, f i) (∑ i ∈ s, hl i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, ← map_one C]; exact lenLE_C 1 le_rfl
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul L (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

end Len

variable (ce : Cert)

def fvl (ψ T : ℝ) (s : ℂ) (i : Fin 24) : ℂ := lpEval L16 ψ T s ((factor16 ce i).map (algebraMap ℚ ℝ))

def letv (ψ T : ℝ) (s : ℂ) (i : Fin 24) : ℂ := (L16 i).eval ψ T s

def keyLen24 (m : K24) : ℝ := ∑ i : Fin 24, (m i : ℝ) * (((flen16 i : ℚ) / 16 : ℚ) : ℝ)

theorem flen_nonneg' (i : Fin 24) : (0 : ℝ) ≤ ((flen16 i : ℚ) / 16 : ℚ) := by
  push_cast; positivity

theorem chk_flen : ∀ g : Fin 24, (g : ℕ) < 23 → ∀ k : Fin 24, fcl g (k + 1) = 0 ∨ lenQ k ≤ (flen16 g : ℚ) / 16 := by
  decide +kernel

theorem linPoly_map (f : ℕ → ℚ) : (linPoly f).map (algebraMap ℚ ℝ) =
    C ((f 0 : ℚ) : ℝ) + ∑ i : Fin 24, C ((f (i + 1) : ℚ) : ℝ) * X i := by
  simp [linPoly, map_add, map_sum, map_mul, MvPolynomial.map_C, MvPolynomial.map_X]

theorem fac0_len (i : Fin 24) :
    lpLenLE L16 ((fac0 i).map (algebraMap ℚ ℝ)) (((flen16 i : ℚ) / 16 : ℚ) : ℝ) := by
  by_cases h23 : (i : ℕ) = 23
  · have hi : i = 23 := Fin.ext h23
    subst hi
    simp only [fac0, if_pos h23, MvPolynomial.map_X]
    refine lenLE_X _ ?_
    rw [L16_len]; simp [lenQ, flen16, lenTab]
  · simp only [fac0, if_neg h23]
    rw [linPoly_map]
    refine lenLE_add (lenLE_C _ (flen_nonneg' i)) (lenLE_sum _ _ fun k _ => lenLE_CX _ _ ?_)
    rcases chk_flen i (by omega) k with h | h
    · left; rw [h]; simp
    · right; rw [L16_len]; exact_mod_cast h

theorem keyPolyQ_map (K : K24) : (keyPolyQ K).map (algebraMap ℚ ℝ) =
    ∏ i ∈ K.support, ((fac0 i).map (algebraMap ℚ ℝ)) ^ (K i) := by
  unfold keyPolyQ
  rw [map_finsuppProd]
  simp only [map_pow]
  rfl

theorem keyLen24_kd (n : ℕ) : keyLen24 (kd n) = (len16 n : ℝ) / 16 := by
  unfold keyLen24
  rw [len16_eq]
  push_cast
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

theorem keyLen24_le {n : ℕ} (h : len16 n ≤ 16) : keyLen24 (kd n) ≤ 1 := by
  rw [keyLen24_kd]
  have : (len16 n : ℝ) ≤ 16 := by exact_mod_cast h
  linarith

theorem keyPolyQ_len {n : ℕ} (h : len16 n ≤ 16) : lpLenLE L16 ((keyPolyQ (kd n)).map (algebraMap ℚ ℝ)) 1 := by
  rw [keyPolyQ_map]
  have hp := lenLE_prod (L := L16) (kd n).support (fun i => ((fac0 i).map (algebraMap ℚ ℝ)) ^ (kd n i))
    (fun i => (kd n i : ℝ) * (((flen16 i : ℚ) / 16 : ℚ) : ℝ)) fun i _ => lenLE_pow (flen_nonneg' i) (fac0_len i) _
  refine hp.mono L16 ?_
  have e : ∑ i ∈ (kd n).support, (kd n i : ℝ) * (((flen16 i : ℚ) / 16 : ℚ) : ℝ) = keyLen24 (kd n) := by
    unfold keyLen24
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
    rw [Finsupp.notMem_support_iff.mp hi]; simp
  rw [e]; exact keyLen24_le h

theorem qtil_len (hcoords : ∀ x ∈ ce.coords, len16 x.code ≤ 16) :
    lpLenLE L16 ((qtil ce).map (algebraMap ℚ ℝ)) 1 := by
  unfold qtil
  rw [map_mul, MvPolynomial.map_C, map_sub, map_add, MvPolynomial.map_X, MvPolynomial.map_C, map_list_sum,
    List.map_map]
  have h0 : lpLenLE L16 (C ((algebraMap ℚ ℝ) (1 / dy ce.sig))) 0 := lenLE_C _ le_rfl
  have hmem : ∀ x ∈ ce.coords.zip ce.cq, len16 x.1.code ≤ 16 := fun x hx =>
    hcoords _ (List.of_mem_zip hx).1
  have hin : lpLenLE L16 (X 23 + C ((algebraMap ℚ ℝ) aQ) - (List.map (⇑(MvPolynomial.map (algebraMap ℚ ℝ)) ∘
      fun x => C (dy x.2) * keyPolyQ (kd x.1.code)) (ce.coords.zip ce.cq)).sum) 1 := by
    refine lenLE_sub (lenLE_add (lenLE_X _ (by rw [L16_len]; simp [lenQ])) (lenLE_C _ zero_le_one)) ?_
    generalize ce.coords.zip ce.cq = l at hmem
    induction l with
    | nil => simp only [List.map_nil, List.sum_nil]; exact lenLE_zero
    | cons x l ih =>
      simp only [List.map_cons, List.sum_cons, Function.comp, map_mul, MvPolynomial.map_C]
      refine lenLE_add ?_ (ih fun y hy => hmem y (List.mem_cons_of_mem _ hy))
      have := (lenLE_C (L := L16) ((algebraMap ℚ ℝ) (dy x.2)) le_rfl).mul L16
        (keyPolyQ_len (hmem x (List.mem_cons_self ..)))
      simpa using this
  have := h0.mul L16 hin
  simpa using this

theorem factor_len (hcoords : ∀ x ∈ ce.coords, len16 x.code ≤ 16) (i : Fin 24) :
    lpLenLE L16 ((factor16 ce i).map (algebraMap ℚ ℝ)) (((flen16 i : ℚ) / 16 : ℚ) : ℝ) := by
  by_cases h23 : (i : ℕ) = 23
  · rw [factor16, if_pos h23]
    have hi : i = 23 := Fin.ext h23
    subst hi
    convert qtil_len ce hcoords using 1
    simp [flen16, lenTab]
  · rw [factor16, if_neg h23]; exact fac0_len i

theorem mem_rowsFrom (u : List UTerm) : ∀ (rows : List ℕ) (lo : ℕ) (r : LRow), r ∈ rowsFrom lo u rows →
    r.u = u ∧ lo ≤ r.w ∧ r.w < lo + rows.length
  | [], _, _, h => by simp [rowsFrom] at h
  | A :: rows, lo, r, h => by
    simp only [rowsFrom, List.mem_cons] at h
    rcases h with h | h
    · subst h; simp
    · obtain ⟨h1, h2, h3⟩ := mem_rowsFrom u rows (lo + 1) r h
      refine ⟨h1, by omega, by simp only [List.length_cons]; omega⟩

theorem lRows_mem {blk : Block} {r : LRow} (h : r ∈ lRows blk) :
    ∃ g ∈ blk.groups, r.u = g.u ∧ g.lo ≤ r.w ∧ r.w < g.lo + g.rows.length := by
  obtain ⟨g, hg, hr⟩ := List.mem_flatMap.mp h
  exact ⟨g, hg, mem_rowsFrom g.u g.rows g.lo r hr⟩

theorem locB_mem {c : ℕ} {blk : Block} (h : blk ∈ locB ce c) : blk ∈ ce.blocks ∧ isLoc blk = true := by
  unfold locB at h
  rw [List.mem_filter] at h
  exact ⟨h.1, (of_decide_eq_true h.2).2⟩

variable {ce}

theorem row_facts (hf : Facts ce) (c : ℕ) (b : Fin (locB ce c).length) (p : Fin (lRows (locB ce c)[b]).length) :
    ((lRows (locB ce c)[b]).get p).w < 16 ∧
      (uA ((lRows (locB ce c)[b]).get p).u = 0 ∨ uC ((lRows (locB ce c)[b]).get p).u = 0) ∧
      len16 (uA ((lRows (locB ce c)[b]).get p).u) ≤ 16 ∧ len16 (uC ((lRows (locB ce c)[b]).get p).u) ≤ 16 := by
  obtain ⟨hb, hl⟩ := locB_mem ce (List.getElem_mem b.2)
  obtain ⟨g, hg, hu, -, hw⟩ := lRows_mem (List.get_mem _ p)
  obtain ⟨h1, h2, h3, h4⟩ := hf.loc _ hb hl g hg
  rw [hu]
  exact ⟨by omega, h2, h3, h4⟩

variable (ce)

theorem monoK_right_zero (A : K24) : monoK A 0 = FPoly.holo (monomial A 1) := by
  unfold monoK FPoly.holo
  rw [MvPolynomial.rename_monomial]
  refine congrArg (fun d => monomial d (1 : ℚ)) ?_
  refine Finsupp.ext fun x => ?_
  rcases x with i | i
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.mapDomain_apply Sum.inl_injective]
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr, Finsupp.mapDomain_of_notMem_range]
    · rfl
    · rintro ⟨j, hj⟩; cases hj

theorem monoK_left_zero (C' : K24) : monoK 0 C' = FPoly.conj (FPoly.holo (monomial C' 1)) := by
  unfold monoK FPoly.holo FPoly.conj
  rw [MvPolynomial.rename_monomial, MvPolynomial.rename_monomial, ← Finsupp.mapDomain_comp]
  refine congrArg (fun d => monomial d (1 : ℚ)) ?_
  refine Finsupp.ext fun x => ?_
  rcases x with i | i
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.mapDomain_of_notMem_range]
    · rfl
    · rintro ⟨j, hj⟩; cases hj
  · rw [Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    rw [show (Sum.inr i : Fin 24 ⊕ Fin 24) = (Sum.swap ∘ Sum.inl) i from rfl,
      Finsupp.mapDomain_apply (Function.Injective.comp (Function.LeftInverse.injective (g := Sum.swap) Sum.swap_swap) Sum.inl_injective)]

theorem kd_zero : kd 0 = 0 := by ext i; simp [dg]

theorem locLen_u (u : List UTerm) (hAC : uA u = 0 ∨ uC u = 0) (hA : len16 (uA u) ≤ 16) (hC : len16 (uC u) ≤ 16) :
    ∃ q : MvPolynomial (Fin 24) ℚ, (∀ m ∈ q.support, keyLen24 m ≤ 1) ∧
      (locP u = FPoly.holo q ∨ locP u = FPoly.conj (FPoly.holo q)) := by
  unfold locP
  rcases hAC with h | h
  · refine ⟨monomial (kd (uC u)) 1, fun m hm => ?_, Or.inr ?_⟩
    · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]; exact keyLen24_le hC
    · rw [h, kd_zero, monoK_left_zero]
  · refine ⟨monomial (kd (uA u)) 1, fun m hm => ?_, Or.inl ?_⟩
    · rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm)]; exact keyLen24_le hA
    · rw [h, kd_zero, monoK_right_zero]

theorem locLen_one : ∃ q : MvPolynomial (Fin 24) ℚ, (∀ m ∈ q.support, keyLen24 m ≤ 1) ∧
    ((1 : FPoly 24) = FPoly.holo q ∨ (1 : FPoly 24) = FPoly.conj (FPoly.holo q)) := by
  refine ⟨1, fun m hm => ?_, Or.inl ?_⟩
  · rw [MvPolynomial.support_one, Finset.mem_singleton] at hm
    subst hm
    simp [keyLen24]
  · unfold FPoly.holo; rw [map_one]

theorem lget_cast : ∀ (l : List ℕ) (k : ℕ), (lget 0 l k : ℚ) = ((lget 0 l k : ℕ) : ℚ)
  | [], k => by cases k <;> simp [lget]
  | x :: l, 0 => rfl
  | x :: l, k + 1 => lget_cast l k

theorem cval_eq (hf : Facts ce) (j : Fin 17) : ((cvalC ce j : ℚ) : ℂ) = cvec W16 j := by
  refine Fin.cases ?_ (fun a => ?_) j
  · simp only [cvalC, Fin.cases_zero, cvec, W16_zero]
    rw [show (g0Window).g = g0 from rfl, integral_g0]
    simp
  · simp only [cvalC, Fin.cases_succ, cvec, W16_succ]
    rw [show (stepWindow (wd a) (wd_le a)).g = stepG (wd a) from rfl, integral_stepG (wd_nonneg a),
      lget_cast, hf.wid a a.2]
    unfold wd
    split_ifs <;> push_cast <;> ring

theorem fvl_lin (ψ T : ℝ) (s : ℂ) (i : Fin 24) (hi : (i : ℕ) ≠ 23) :
    fvl ce ψ T s i = evalLin (fcl i) (letv ψ T s) := by
  unfold fvl
  rw [factor16, if_neg hi, fac0, if_neg hi, lpEval_linPoly]
  rfl

theorem qab_eval (hf : Facts ce) (ψ T : ℝ) (s : ℂ) (a b : ℕ) :
    MvPolynomial.aeval (fvl ce ψ T s) (qab ce a b) = evalLin (rhsC ce a b) (letv ψ T s) := by
  unfold qab rhsC
  rw [evalLin_add, evalLin_const, evalLin_list]
  simp only [map_add, MvPolynomial.aeval_C, map_list_sum, List.map_map]
  refine congrArg₂ (· + ·) (by rw [eq_ratCast]) (congrArg List.sum (List.map_congr_left fun gi hgi => ?_))
  simp only [Function.comp_apply, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  rw [evalLin_mul, fvl_lin ce ψ T s _ (by
    have := hf.Gs _ (List.fst_mem_of_mem_zipIdx hgi)
    show gi.1 % 24 ≠ 23
    omega)]
  rw [eq_ratCast]

theorem winOf_eq {w : ℕ} (hw : w < 16) : winOf w = (⟨w, hw⟩ : Fin 16).succ := by
  ext
  simp only [winOf, Fin.val_succ]
  rw [Nat.mod_eq_of_lt (by omega)]
  ring

theorem qexp_succ (a b : Fin 16) : qexpC ce a.succ b.succ = qab ce a b := by
  unfold qexpC
  rw [if_neg (fun h => Fin.succ_ne_zero a h.1), if_pos ⟨Fin.succ_ne_zero a, Fin.succ_ne_zero b⟩]
  congr 1

variable {ce}

theorem wid_bounds (hf : Facts ce) (a : Fin 16) : 1 ≤ lget 0 ce.wid a ∧ lget 0 ce.wid a ≤ 16 := by
  rw [hf.wid a a.2]; split_ifs <;> omega

theorem W16_step (hf : Facts ce) (a : Fin 16) : (W16 a.succ).g = stepG (((lget 0 ce.wid a : ℕ) : ℝ) / 16) := by
  rw [W16_succ, hf.wid a a.2]
  show stepG (wd a) = _
  unfold wd
  split_ifs <;> norm_num

theorem fEval_holo (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin 24) ℚ) :
    MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i)) (FPoly.holo q) =
      MvPolynomial.aeval (fvl ce ψ T s) q := by
  unfold FPoly.holo
  rw [MvPolynomial.aeval_rename]
  rfl

theorem qexp_step (hf : Facts ce) (a b : Fin 16) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W16 ψ T a.succ b.succ s = MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i))
      (FPoly.holo (qexpC ce a.succ b.succ)) := by
  rw [fEval_holo, qexp_succ, qab_eval ce hf,
    witness_lin W16 a.succ b.succ (wid_bounds hf a).1 (wid_bounds hf a).2 (wid_bounds hf b).1 (wid_bounds hf b).2
      (W16_step hf a) (W16_step hf b) hψ hψ1 hT s]
  exact evalLin_congr (hf.table a a.2 b b.2) _

theorem kd_bq : kd (257 ^ 23) = Finsupp.single 23 1 := by
  have e : enc (Finsupp.single (23 : Fin 24) 1) = 257 ^ 23 := by
    unfold enc
    rw [Finset.sum_eq_single (23 : Fin 24)]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  rw [← e, kd_enc]
  intro i; rw [Finsupp.single_apply]; split_ifs <;> norm_num

theorem q00_val (hf : Facts ce) (ψ T : ℝ) (s : ℂ) :
    MvPolynomial.aeval (fvl ce ψ T s) (q00 ce) = letv ψ T s 23 + (aQ : ℂ) - 1 := by
  set fv := fvl ce ψ T s
  have hsig : (dy ce.sig : ℂ) ≠ 0 := by
    unfold dy
    have := hf.sig
    push_cast
    exact div_ne_zero (by exact_mod_cast this) (pow_ne_zero _ (by norm_num))
  have hkey : ∀ x ∈ ce.coords.zip ce.cq,
      (dy x.2 : ℂ) * lpEval L16 ψ T s ((keyPolyQ (kd x.1.code)).map (algebraMap ℚ ℝ)) =
        (dy x.2 : ℂ) * (kd x.1.code).prod fun i k => fv i ^ k := by
    intro x hx
    rcases hf.cq x hx with h | h
    · simp [dy, h]
    · congr 1
      unfold keyPolyQ lpEval
      rw [map_finsuppProd, map_finsuppProd]
      refine Finsupp.prod_congr fun i hi => ?_
      have hi23 : (i : ℕ) ≠ 23 := by
        intro h23
        have : i = 23 := Fin.ext h23
        subst this
        exact (Finsupp.mem_support_iff.mp hi) (by rw [kd_apply]; exact h)
      rw [map_pow, map_pow]
      congr 1
      show _ = lpEval L16 ψ T s ((factor16 ce i).map (algebraMap ℚ ℝ))
      rw [factor16, if_neg hi23]
      rfl
  have h23 : fv 23 = (1 / (dy ce.sig : ℂ)) * (letv ψ T s 23 + (aQ : ℂ) -
      ((ce.coords.zip ce.cq).map fun x => (dy x.2 : ℂ) * (kd x.1.code).prod fun i k => fv i ^ k).sum) := by
    rw [← List.map_congr_left hkey]
    show lpEval L16 ψ T s ((factor16 ce 23).map (algebraMap ℚ ℝ)) = _
    rw [factor16, if_pos (show ((23 : Fin 24) : ℕ) = 23 from rfl), qtil]
    unfold lpEval
    simp [map_mul, MvPolynomial.map_C, map_sub, map_add, MvPolynomial.map_X, map_list_sum, List.map_map,
      MvPolynomial.aeval_X, letv, Function.comp_def]
  unfold q00
  simp only [map_add, MvPolynomial.aeval_C, map_mul, MvPolynomial.aeval_monomial, map_list_sum, List.map_map,
    Function.comp_def]
  rw [hf.bq, kd_bq, Finsupp.prod_single_index (by simp), pow_one, h23]
  simp only [eq_ratCast, map_one, one_mul, Rat.cast_neg, Rat.cast_one]
  field_simp
  ring

theorem Lq_eval {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W16 ψ T 0 0 s = letv ψ T s 23 + (aQ : ℂ) - 1 := by
  unfold Qwin
  rw [Jwin_eq_letter W16 0 0 phiW16_real hψ hψ1 hT s]
  rw [show (W16 0).g = g0 from rfl, integral_g0_sq]
  show qLetter.eval ψ T s - _ = qLetter.eval ψ T s + _ - 1
  unfold aQ
  push_cast
  ring

theorem qexp_zero (hf : Facts ce) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ ≤ 1) {T : ℝ} (hT : 1 < T) (s : ℂ) :
    Qwin W16 ψ T 0 0 s = MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i))
      (FPoly.holo (qexpC ce 0 0)) := by
  rw [fEval_holo, Lq_eval hψ hψ1 hT s, qexpC, if_pos ⟨rfl, rfl⟩, q00_val hf]

theorem taperInd_aux : LinearIndependent ℝ fun i : Fin 4 =>
    (Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ) := by
  have h := (Polynomial.basisMonomials ℝ).linearIndependent.comp (fun i : Fin 4 => (i : ℕ) + 1)
    (fun i j hij => Fin.ext (by simpa using hij))
  convert h using 1
  funext i
  rw [Polynomial.map_pow, Polynomial.map_X, Function.comp, Polynomial.coe_basisMonomials,
    Polynomial.X_pow_eq_monomial]

theorem wellFormed_of (hf : Facts ce) : (P ce).WellFormed where
  letters := L16_regular
  flen_nonneg i := by
    show (0 : ℚ) ≤ (flen16 i : ℚ) / 16
    positivity
  factorLen := factor_len ce hf.coords
  keyLen a := keyLen24_le (hf.coords _ (List.get_mem _ a))
  locLen c b := by
    refine Fin.cases ?_ (fun b' p => ?_) b
    · intro _; exact locLen_one
    · have h := row_facts hf c b' p
      exact locLen_u _ h.2.1 h.2.2.1 h.2.2.2
  cval := cval_eq ce hf
  Qexp c b := by
    refine Fin.cases ?_ (fun b' => ?_) b
    · intro p q ψ hψ hψ1 T hT s
      exact qexp_zero hf hψ hψ1.le hT s
    · intro p q ψ hψ hψ1 T hT s
      have hp := (row_facts hf c b' p).1
      have hq := (row_facts hf c b' q).1
      show Qwin W16 ψ T (winOf ((lRows (locB ce c)[b']).get p).w) (winOf ((lRows (locB ce c)[b']).get q).w) s =
        MvPolynomial.aeval (Sum.elim (fvl ce ψ T s) fun i => star (fvl ce ψ T s i))
          (FPoly.holo (qexpC ce (winOf ((lRows (locB ce c)[b']).get p).w)
            (winOf ((lRows (locB ce c)[b']).get q).w)))
      rw [winOf_eq hp, winOf_eq hq]
      exact qexp_step hf _ _ hψ hψ1.le hT s
  taper0 i := by
    show ((Polynomial.X ^ ((i : ℕ) + 1) : Polynomial ℚ).map (algebraMap ℚ ℝ)).eval 0 = 0
    simp
  taperInd := taperInd_aux

theorem base16_wellFormed : (toProgramme base16 D.cert).WellFormed := wellFormed_of facts16

end Distinct67.WPF.B16
end
end Src_Distinct67_WPF_Base16

section Src_Distinct67_WPF_MomRawData

namespace Distinct67.WPF.Raw

noncomputable def rawW : List (List Nat) := [[], [(nat_lit 0)], [(nat_lit 0), (nat_lit 0)], [(nat_lit 1)], [(nat_lit 0), (nat_lit 1)], [(nat_lit 1), (nat_lit 1)], [(nat_lit 4)], [(nat_lit 0), (nat_lit 4)], [(nat_lit 1), (nat_lit 4)], [(nat_lit 4), (nat_lit 4)], [(nat_lit 23)], [(nat_lit 8)], [(nat_lit 9)], [(nat_lit 10)], [(nat_lit 11)], [(nat_lit 12)], [(nat_lit 13)], [(nat_lit 14)], [(nat_lit 15)], [(nat_lit 16)], [(nat_lit 17)], [(nat_lit 18)], [(nat_lit 19)], [(nat_lit 20)], [(nat_lit 21)], [(nat_lit 22)], [(nat_lit 0), (nat_lit 8)], [(nat_lit 0), (nat_lit 9)], [(nat_lit 0), (nat_lit 10)], [(nat_lit 0), (nat_lit 11)], [(nat_lit 0), (nat_lit 12)], [(nat_lit 0), (nat_lit 13)], [(nat_lit 1), (nat_lit 8)], [(nat_lit 1), (nat_lit 9)], [(nat_lit 1), (nat_lit 10)], [(nat_lit 1), (nat_lit 11)], [(nat_lit 1), (nat_lit 12)], [(nat_lit 1), (nat_lit 13)], [(nat_lit 8), (nat_lit 8)], [(nat_lit 8), (nat_lit 9)], [(nat_lit 8), (nat_lit 10)], [(nat_lit 8), (nat_lit 11)], [(nat_lit 8), (nat_lit 12)], [(nat_lit 8), (nat_lit 13)], [(nat_lit 8), (nat_lit 14)], [(nat_lit 8), (nat_lit 15)], [(nat_lit 8), (nat_lit 16)], [(nat_lit 8), (nat_lit 17)], [(nat_lit 8), (nat_lit 18)], [(nat_lit 8), (nat_lit 19)], [(nat_lit 8), (nat_lit 20)], [(nat_lit 9), (nat_lit 9)], [(nat_lit 9), (nat_lit 10)], [(nat_lit 9), (nat_lit 11)], [(nat_lit 9), (nat_lit 12)], [(nat_lit 9), (nat_lit 13)], [(nat_lit 9), (nat_lit 14)], [(nat_lit 9), (nat_lit 15)], [(nat_lit 9), (nat_lit 16)], [(nat_lit 9), (nat_lit 17)], [(nat_lit 9), (nat_lit 18)], [(nat_lit 9), (nat_lit 19)], [(nat_lit 9), (nat_lit 20)], [(nat_lit 10), (nat_lit 10)], [(nat_lit 10), (nat_lit 11)], [(nat_lit 10), (nat_lit 12)], [(nat_lit 10), (nat_lit 13)], [(nat_lit 10), (nat_lit 14)], [(nat_lit 10), (nat_lit 15)], [(nat_lit 10), (nat_lit 16)], [(nat_lit 10), (nat_lit 17)], [(nat_lit 10), (nat_lit 18)], [(nat_lit 11), (nat_lit 11)], [(nat_lit 11), (nat_lit 12)], [(nat_lit 11), (nat_lit 13)], [(nat_lit 11), (nat_lit 14)], [(nat_lit 11), (nat_lit 15)], [(nat_lit 11), (nat_lit 16)], [(nat_lit 11), (nat_lit 17)], [(nat_lit 11), (nat_lit 18)], [(nat_lit 12), (nat_lit 12)], [(nat_lit 12), (nat_lit 13)], [(nat_lit 12), (nat_lit 14)], [(nat_lit 12), (nat_lit 15)], [(nat_lit 12), (nat_lit 16)], [(nat_lit 13), (nat_lit 13)], [(nat_lit 13), (nat_lit 14)], [(nat_lit 13), (nat_lit 15)], [(nat_lit 13), (nat_lit 16)]]

noncomputable def oDen : Nat := (nat_lit 14734385163854057780065582879425125273749684224000000000000000000000)

noncomputable def oTab : List (List (Int × Nat)) := [[((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 118)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 115)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 115)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14555808135446741809249745654296874)), (nat_lit 107)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 109)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 110)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 111)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 110)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 112)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 110)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 111)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 113)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 110)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 111)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 110)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 112)), ((Int.negSucc (nat_lit 576415807483781657695770263671874)), (nat_lit 110)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 111)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 110)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 115)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 113)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 115)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 113)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 113)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 111)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1025854237678167642498872339068681640625)), (nat_lit 90)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 109)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 110)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 111)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 110)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 112)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 110)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 111)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 109)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 107)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 108)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 109)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 108)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 110)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 108)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 107)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 108)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 109)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 108)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 110)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 108)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 102)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 104)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 102)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 349790789156824766635894775390624)), (nat_lit 100)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 101)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 102)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 192138602494593885898590087890624)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 104)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 1049372367470474299907684326171874)), (nat_lit 101)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 102)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 102)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 576415807483781657695770263671874)), (nat_lit 102)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 106)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 104)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 105)), ((Int.negSucc (nat_lit 1049372367470474299907684326171874)), (nat_lit 102)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 103)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 104)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 103)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 105)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 103)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 104)), ((Int.negSucc (nat_lit 3148117102411422899723052978515624)), (nat_lit 101)), ((Int.negSucc (nat_lit 1197171292466315750598907470703124)), (nat_lit 102)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 103)), ((Int.negSucc (nat_lit 1463209357458830361843109130859374)), (nat_lit 102)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 107)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 105)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 106)), ((Int.negSucc (nat_lit 1049372367470474299907684326171874)), (nat_lit 103)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 104)), ((Int.negSucc (nat_lit 1108491937468810880184173583984374)), (nat_lit 103)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 104)), ((Int.negSucc (nat_lit 5246861837352371499538421630859374)), (nat_lit 101)), ((Int.negSucc (nat_lit 1995285487443859584331512451171874)), (nat_lit 102))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 113)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 113)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 113)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 113)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 111)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 108)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 1025854237678167642498872339068681640624)), (nat_lit 88)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 107)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 108)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 109)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 108)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 110)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 108)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 109)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 107)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 107)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 108)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 109)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 108)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 110)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 108)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 107)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 108)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 109)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 108)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 110)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 108)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 104)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 102)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 103)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 103)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 104)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 104)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 106)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 104)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 105)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 103)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 105)), ((Int.ofNat (nat_lit 665095162481286528110504150390625)), (nat_lit 103)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 104)), ((Int.ofNat (nat_lit 1019812582471306009769439697265625)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 107)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 105)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 106)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1108491937468810880184173583984375)), (nat_lit 103)), ((Int.ofNat (nat_lit 665095162481286528110504150390625)), (nat_lit 104)), ((Int.ofNat (nat_lit 1699687637452176682949066162109375)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 112)), ((Int.negSucc (nat_lit 83752724164310155391693115234374)), (nat_lit 109)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 110)), ((Int.negSucc (nat_lit 2955978499916829013824462890624)), (nat_lit 111)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1278410861283595579655756135661181640625)), (nat_lit 88)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 104)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 105)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 105)), ((Int.ofNat (nat_lit 812894087477127978801727294921875)), (nat_lit 105)), ((Int.ofNat (nat_lit 1433649572459662071704864501953125)), (nat_lit 105)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 105)), ((Int.ofNat (nat_lit 3207236672409759479999542236328125)), (nat_lit 105)), ((Int.ofNat (nat_lit 5217302052353203209400177001953125)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 172432079161815025806427001953124)), (nat_lit 101)), ((Int.negSucc (nat_lit 576415807483781657695770263671874)), (nat_lit 102)), ((Int.negSucc (nat_lit 1315410432462988911151885986328124)), (nat_lit 102)), ((Int.negSucc (nat_lit 2231763767437205905437469482421874)), (nat_lit 102)), ((Int.negSucc (nat_lit 3325475812406432640552520751953124)), (nat_lit 102)), ((Int.negSucc (nat_lit 4596546567370669116497039794921874)), (nat_lit 102)), ((Int.negSucc (nat_lit 64046200831531295299530029296874)), (nat_lit 101)), ((Int.negSucc (nat_lit 211845125827372745990753173828124)), (nat_lit 102)), ((Int.negSucc (nat_lit 477883190819887357234954833984374)), (nat_lit 102)), ((Int.negSucc (nat_lit 803040825810738548755645751953124)), (nat_lit 102)), ((Int.negSucc (nat_lit 1187318030799926320552825927734374)), (nat_lit 102)), ((Int.negSucc (nat_lit 1630714805787450672626495361328124)), (nat_lit 102)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 96)), ((Int.negSucc (nat_lit 24633154165973575115203857421874)), (nat_lit 97)), ((Int.negSucc (nat_lit 152725555829036165714263916015624)), (nat_lit 96)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 102)), ((Int.negSucc (nat_lit 537002760818223937511444091796874)), (nat_lit 96)), ((Int.negSucc (nat_lit 408910359155161346912384033203124)), (nat_lit 97)), ((Int.negSucc (nat_lit 1157758245800758030414581298828124)), (nat_lit 96)), ((Int.negSucc (nat_lit 1975578964111080724239349365234374)), (nat_lit 95)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 96)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 97)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 96)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 98)), ((Int.negSucc (nat_lit 192138602494593885898590087890624)), (nat_lit 96)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 98)), ((Int.negSucc (nat_lit 576415807483781657695770263671874)), (nat_lit 97)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 99)), ((Int.negSucc (nat_lit 1847486562448018133640289306640624)), (nat_lit 97)), ((Int.negSucc (nat_lit 1374530002461325491428375244140624)), (nat_lit 98)), ((Int.negSucc (nat_lit 3827992157392293572902679443359374)), (nat_lit 97)), ((Int.negSucc (nat_lit 6872650012306627457141876220703124)), (nat_lit 96)), ((Int.negSucc (nat_lit 931133227473801139354705810546874)), (nat_lit 97)), ((Int.negSucc (nat_lit 517296237485445077419281005859374)), (nat_lit 98)), ((Int.negSucc (nat_lit 1138051722467979170322418212890624)), (nat_lit 97)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 99)), ((Int.negSucc (nat_lit 1344970217462157201290130615234374)), (nat_lit 97)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 99)), ((Int.negSucc (nat_lit 2734280112423066837787628173828124)), (nat_lit 97)), ((Int.negSucc (nat_lit 2172644197438869325160980224609374)), (nat_lit 98)), ((Int.negSucc (nat_lit 6311014097322429944515228271484374)), (nat_lit 97)), ((Int.negSucc (nat_lit 1078932152469642590045928955078124)), (nat_lit 100)), ((Int.negSucc (nat_lit 8173280552270032223224639892578124)), (nat_lit 97)), ((Int.negSucc (nat_lit 3325475812406432640552520751953124)), (nat_lit 97)), ((Int.negSucc (nat_lit 1847486562448018133640289306640624)), (nat_lit 98)), ((Int.negSucc (nat_lit 4064470437385639894008636474609374)), (nat_lit 97)), ((Int.negSucc (nat_lit 2438682262431383936405181884765624)), (nat_lit 98)), ((Int.negSucc (nat_lit 7552525067287498130321502685546874)), (nat_lit 97)), ((Int.negSucc (nat_lit 1344970217462157201290130615234374)), (nat_lit 100)), ((Int.negSucc (nat_lit 14499074542092046312808990478515624)), (nat_lit 97)), ((Int.negSucc (nat_lit 28658211556693657289028167724609374)), (nat_lit 96)), ((Int.negSucc (nat_lit 7316046787294151809215545654296874)), (nat_lit 97)), ((Int.negSucc (nat_lit 4064470437385639894008636474609374)), (nat_lit 98)), ((Int.negSucc (nat_lit 8941834962248407766819000244140624)), (nat_lit 97)), ((Int.negSucc (nat_lit 1433649572459662071704864501953124)), (nat_lit 100)), ((Int.negSucc (nat_lit 16095302932047133980274200439453124)), (nat_lit 97)), ((Int.negSucc (nat_lit 10715422062198505175113677978515624)), (nat_lit 98)), ((Int.negSucc (nat_lit 10951900342191851496219635009765624)), (nat_lit 98)), ((Int.negSucc (nat_lit 12902846152136958645343780517578124)), (nat_lit 97)), ((Int.negSucc (nat_lit 11158818837186029527187347412109374)), (nat_lit 98)), ((Int.negSucc (nat_lit 29426765966672032832622528076171874)), (nat_lit 97)), ((Int.negSucc (nat_lit 61794730540761310534000396728515624)), (nat_lit 96)), ((Int.negSucc (nat_lit 20085873906934853148937225341796874)), (nat_lit 97))], [((Int.ofNat (nat_lit 83752724164310155391693115234375)), (nat_lit 109)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 110)), ((Int.ofNat (nat_lit 2955978499916829013824462890625)), (nat_lit 111)), ((Int.negSucc (nat_lit 10838587833028373050689697265624)), (nat_lit 108)), ((Int.negSucc (nat_lit 30545111165807233142852783203124)), (nat_lit 105)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 2646216511521152436320919254419423828124)), (nat_lit 85)), ((Int.negSucc (nat_lit 172432079161815025806427001953124)), (nat_lit 101)), ((Int.negSucc (nat_lit 576415807483781657695770263671874)), (nat_lit 102)), ((Int.negSucc (nat_lit 1315410432462988911151885986328124)), (nat_lit 102)), ((Int.negSucc (nat_lit 2231763767437205905437469482421874)), (nat_lit 102)), ((Int.negSucc (nat_lit 3325475812406432640552520751953124)), (nat_lit 102)), ((Int.negSucc (nat_lit 4596546567370669116497039794921874)), (nat_lit 102)), ((Int.negSucc (nat_lit 6044976032329915333271026611328124)), (nat_lit 102)), ((Int.negSucc (nat_lit 8843302345584513466358184814453124)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 172432079161815025806427001953125)), (nat_lit 101)), ((Int.ofNat (nat_lit 576415807483781657695770263671875)), (nat_lit 102)), ((Int.ofNat (nat_lit 1315410432462988911151885986328125)), (nat_lit 102)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 102)), ((Int.ofNat (nat_lit 3325475812406432640552520751953125)), (nat_lit 102)), ((Int.ofNat (nat_lit 4596546567370669116497039794921875)), (nat_lit 102)), ((Int.ofNat (nat_lit 64046200831531295299530029296875)), (nat_lit 101)), ((Int.ofNat (nat_lit 211845125827372745990753173828125)), (nat_lit 102)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 102)), ((Int.ofNat (nat_lit 803040825810738548755645751953125)), (nat_lit 102)), ((Int.ofNat (nat_lit 1187318030799926320552825927734375)), (nat_lit 102)), ((Int.ofNat (nat_lit 1630714805787450672626495361328125)), (nat_lit 102)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 96)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 97)), ((Int.ofNat (nat_lit 152725555829036165714263916015625)), (nat_lit 96)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 102)), ((Int.ofNat (nat_lit 537002760818223937511444091796875)), (nat_lit 96)), ((Int.ofNat (nat_lit 408910359155161346912384033203125)), (nat_lit 97)), ((Int.ofNat (nat_lit 1157758245800758030414581298828125)), (nat_lit 96)), ((Int.ofNat (nat_lit 231551649160151606082916259765625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 576415807483781657695770263671875)), (nat_lit 97)), ((Int.ofNat (nat_lit 280817957492098756313323974609375)), (nat_lit 99)), ((Int.ofNat (nat_lit 1847486562448018133640289306640625)), (nat_lit 97)), ((Int.ofNat (nat_lit 1374530002461325491428375244140625)), (nat_lit 98)), ((Int.ofNat (nat_lit 3827992157392293572902679443359375)), (nat_lit 97)), ((Int.ofNat (nat_lit 1502622404124388082027435302734375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 99)), ((Int.ofNat (nat_lit 2734280112423066837787628173828125)), (nat_lit 97)), ((Int.ofNat (nat_lit 2172644197438869325160980224609375)), (nat_lit 98)), ((Int.ofNat (nat_lit 6311014097322429944515228271484375)), (nat_lit 97)), ((Int.ofNat (nat_lit 1078932152469642590045928955078125)), (nat_lit 100)), ((Int.ofNat (nat_lit 13267416833793367557048797607421875)), (nat_lit 96)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 2438682262431383936405181884765625)), (nat_lit 98)), ((Int.ofNat (nat_lit 7552525067287498130321502685546875)), (nat_lit 97)), ((Int.ofNat (nat_lit 1344970217462157201290130615234375)), (nat_lit 100)), ((Int.ofNat (nat_lit 14499074542092046312808990478515625)), (nat_lit 97)), ((Int.ofNat (nat_lit 10942047080525462066173553466796875)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1433649572459662071704864501953125)), (nat_lit 100)), ((Int.ofNat (nat_lit 16095302932047133980274200439453125)), (nat_lit 97)), ((Int.ofNat (nat_lit 10715422062198505175113677978515625)), (nat_lit 98)), ((Int.ofNat (nat_lit 31860521598270222054004669189453125)), (nat_lit 96)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 11158818837186029527187347412109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 29426765966672032832622528076171875)), (nat_lit 97)), ((Int.ofNat (nat_lit 674948424147675958156585693359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 107)), ((Int.ofNat (nat_lit 985326166638943004608154296875)), (nat_lit 110)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 107)), ((Int.negSucc (nat_lit 3612862611009457683563232421874)), (nat_lit 106)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 426136953761198526551918711887060546874)), (nat_lit 86)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 102)), ((Int.negSucc (nat_lit 34486415832363005161285400390624)), (nat_lit 103)), ((Int.negSucc (nat_lit 123165770829867875576019287109374)), (nat_lit 103)), ((Int.negSucc (nat_lit 270964695825709326267242431640624)), (nat_lit 103)), ((Int.negSucc (nat_lit 477883190819887357234954833984374)), (nat_lit 103)), ((Int.negSucc (nat_lit 743921255812401968479156494140624)), (nat_lit 103)), ((Int.negSucc (nat_lit 1069078890803253159999847412109374)), (nat_lit 103)), ((Int.negSucc (nat_lit 1739100684117734403133392333984374)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 102)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 103)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 103)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 103)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 103)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 103)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 99)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 100)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 100)), ((Int.ofNat (nat_lit 812894087477127978801727294921875)), (nat_lit 100)), ((Int.ofNat (nat_lit 1433649572459662071704864501953125)), (nat_lit 100)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 100)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 91)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 92)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 92)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 92)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 92)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 92)), ((Int.ofNat (nat_lit 1069078890803253159999847412109375)), (nat_lit 92)), ((Int.ofNat (nat_lit 1739100684117734403133392333984375)), (nat_lit 91)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 241404910826541036128997802734375)), (nat_lit 93)), ((Int.ofNat (nat_lit 862160395809075129032135009765625)), (nat_lit 93)), ((Int.ofNat (nat_lit 1896752870779965283870697021484375)), (nat_lit 93)), ((Int.ofNat (nat_lit 3345182335739211500644683837890625)), (nat_lit 93)), ((Int.ofNat (nat_lit 5207448790686813779354095458984375)), (nat_lit 93)), ((Int.ofNat (nat_lit 7483552235622772119998931884765625)), (nat_lit 93)), ((Int.ofNat (nat_lit 12173704788824140821933746337890625)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 3079144270746696889400482177734375)), (nat_lit 93)), ((Int.ofNat (nat_lit 6774117395642733156681060791015625)), (nat_lit 93)), ((Int.ofNat (nat_lit 11947079770497183930873870849609375)), (nat_lit 93)), ((Int.ofNat (nat_lit 18598031395310049211978912353515625)), (nat_lit 93)), ((Int.ofNat (nat_lit 26726972270081328999996185302734375)), (nat_lit 93)), ((Int.ofNat (nat_lit 43477517102943360078334808349609375)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14903058270414012944698333740234375)), (nat_lit 93)), ((Int.ofNat (nat_lit 26283575495093804647922515869140625)), (nat_lit 93)), ((Int.ofNat (nat_lit 40915669069682108266353607177734375)), (nat_lit 93)), ((Int.ofNat (nat_lit 58799338994178923799991607666015625)), (nat_lit 93)), ((Int.ofNat (nat_lit 95650537626475392172336578369140625)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 46354669509529073651790618896484375)), (nat_lit 93)), ((Int.ofNat (nat_lit 72160361813802990942478179931640625)), (nat_lit 93)), ((Int.ofNat (nat_lit 103700652407915556519985198974609375)), (nat_lit 93)), ((Int.ofNat (nat_lit 168692766359420237103939056396484375)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 112332109627672697240352630615234375)), (nat_lit 93)), ((Int.ofNat (nat_lit 161430912511291227159976959228515625)), (nat_lit 93)), ((Int.ofNat (nat_lit 262604203301777894873142242431640625)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 110)), ((Int.negSucc (nat_lit 26603806499251461124420166015624)), (nat_lit 107)), ((Int.negSucc (nat_lit 7741848452163123607635498046874)), (nat_lit 107)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 206042807361309606123485316110771484374)), (nat_lit 87)), ((Int.negSucc (nat_lit 1664215895453174734783172607421874)), (nat_lit 99)), ((Int.negSucc (nat_lit 4153149792383144764423370361328124)), (nat_lit 100)), ((Int.negSucc (nat_lit 3118557317412254609584808349609374)), (nat_lit 101)), ((Int.negSucc (nat_lit 6547492377315776265621185302734374)), (nat_lit 100)), ((Int.negSucc (nat_lit 1404089787460493781566619873046874)), (nat_lit 102)), ((Int.negSucc (nat_lit 3975791082388135023593902587890624)), (nat_lit 100)), ((Int.negSucc (nat_lit 1078932152469642590045928955078124)), (nat_lit 101)), ((Int.negSucc (nat_lit 109371204496922673511505126953124)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1664215895453174734783172607421875)), (nat_lit 99)), ((Int.ofNat (nat_lit 4153149792383144764423370361328125)), (nat_lit 100)), ((Int.ofNat (nat_lit 3118557317412254609584808349609375)), (nat_lit 101)), ((Int.ofNat (nat_lit 6547492377315776265621185302734375)), (nat_lit 100)), ((Int.ofNat (nat_lit 1404089787460493781566619873046875)), (nat_lit 102)), ((Int.ofNat (nat_lit 3975791082388135023593902587890625)), (nat_lit 100)), ((Int.ofNat (nat_lit 2083964842441364454746246337890625)), (nat_lit 97)), ((Int.ofNat (nat_lit 4758140058699455769252777099609375)), (nat_lit 98)), ((Int.ofNat (nat_lit 6206569523658701986026763916015625)), (nat_lit 98)), ((Int.ofNat (nat_lit 5467574898679494732570648193359375)), (nat_lit 98)), ((Int.ofNat (nat_lit 3782667153726902194690704345703125)), (nat_lit 98)), ((Int.ofNat (nat_lit 2038639838775973076534271240234375)), (nat_lit 98)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 100)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 103)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 101)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 66016853164809181308746337890625)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 103)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 102)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 102)), ((Int.ofNat (nat_lit 986311492805581947612762451171875)), (nat_lit 100)), ((Int.ofNat (nat_lit 10838587833028373050689697265625)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 1666186547786452620792388916015625)), (nat_lit 100)), ((Int.ofNat (nat_lit 56163591498419751262664794921875)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 102)), ((Int.ofNat (nat_lit 501531018819221989345550537109375)), (nat_lit 102)), ((Int.ofNat (nat_lit 582327764483615315723419189453125)), (nat_lit 101)), ((Int.ofNat (nat_lit 95576638163977471446990966796875)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 156666860495591937732696533203125)), (nat_lit 103)), ((Int.ofNat (nat_lit 6897283166472601032257080078125)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 26603806499251461124420166015625)), (nat_lit 107)), ((Int.ofNat (nat_lit 7741848452163123607635498046875)), (nat_lit 107)), ((Int.negSucc (nat_lit 1548369690432624721527099609374)), (nat_lit 107)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 1821868082115405615520477294921874)), (nat_lit 97)), ((Int.negSucc (nat_lit 4626106352369837406635284423828124)), (nat_lit 98)), ((Int.negSucc (nat_lit 3591513877398947251796722412109374)), (nat_lit 99)), ((Int.negSucc (nat_lit 7966362057275854192256927490234374)), (nat_lit 98)), ((Int.negSucc (nat_lit 1877046347447186423778533935546874)), (nat_lit 100)), ((Int.negSucc (nat_lit 6340573882321598234653472900390624)), (nat_lit 98)), ((Int.negSucc (nat_lit 4555162868371833510303497314453124)), (nat_lit 94)), ((Int.negSucc (nat_lit 11052403611189023682689666748046874)), (nat_lit 95)), ((Int.negSucc (nat_lit 16036183362048797399997711181640624)), (nat_lit 95)), ((Int.negSucc (nat_lit 16467756223036654436016082763671874)), (nat_lit 95)), ((Int.negSucc (nat_lit 14298068004097701939868927001953124)), (nat_lit 95)), ((Int.negSucc (nat_lit 11123347095187027579021453857421874)), (nat_lit 95)), ((Int.negSucc (nat_lit 870043005142186673069000244140624)), (nat_lit 91)), ((Int.negSucc (nat_lit 2470212699763830112552642822265624)), (nat_lit 92)), ((Int.negSucc (nat_lit 574445155150503771686553955078124)), (nat_lit 95)), ((Int.negSucc (nat_lit 6425311932652547333049774169921874)), (nat_lit 92)), ((Int.negSucc (nat_lit 1006018016138360807704925537109374)), (nat_lit 95)), ((Int.negSucc (nat_lit 9552737185564552429676055908203124)), (nat_lit 92)), ((Int.negSucc (nat_lit 1378471307127881263446807861328124)), (nat_lit 95)), ((Int.negSucc (nat_lit 8510262101260550730800628662109374)), (nat_lit 91)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 6990889152303300617694854736328124)), (nat_lit 93)), ((Int.negSucc (nat_lit 3236796457408927770137786865234374)), (nat_lit 95)), ((Int.negSucc (nat_lit 18016688956993072839260101318359374)), (nat_lit 93)), ((Int.negSucc (nat_lit 1404089787460493781566619873046874)), (nat_lit 97)), ((Int.negSucc (nat_lit 26559466821752708689212799072265624)), (nat_lit 93)), ((Int.negSucc (nat_lit 7329841353627097011280059814453124)), (nat_lit 95)), ((Int.negSucc (nat_lit 16668762761030998808956146240234374)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 5956296677332410462856292724609374)), (nat_lit 95)), ((Int.negSucc (nat_lit 8232400122268368803501129150390624)), (nat_lit 95)), ((Int.negSucc (nat_lit 5099062912356530048847198486328124)), (nat_lit 96)), ((Int.negSucc (nat_lit 11556890608508162501049041748046874)), (nat_lit 95)), ((Int.negSucc (nat_lit 8811771908252067290210723876953124)), (nat_lit 95)), ((Int.negSucc (nat_lit 3002288829748859335041046142578124)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 45182131371228731476306915283203124)), (nat_lit 93)), ((Int.negSucc (nat_lit 3351094292739045158672332763671874)), (nat_lit 97)), ((Int.negSucc (nat_lit 40966906030347333302593231201171874)), (nat_lit 93)), ((Int.negSucc (nat_lit 6102124949994974027538299560546874)), (nat_lit 95)), ((Int.negSucc (nat_lit 25262777586455859695148468017578124)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 2657424671425229283428192138671874)), (nat_lit 97)), ((Int.negSucc (nat_lit 1484886533124887107944488525390624)), (nat_lit 97)), ((Int.negSucc (nat_lit 2645600757425561967372894287109374)), (nat_lit 96)), ((Int.negSucc (nat_lit 2718514893756843749713897705078124)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 19878955411940675117969512939453124)), (nat_lit 93)), ((Int.negSucc (nat_lit 4330508502378154505252838134765624)), (nat_lit 95)), ((Int.negSucc (nat_lit 15513960493730157607555389404296874)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 20410327737520962238311767578125)), (nat_lit 104)), ((Int.negSucc (nat_lit 328442055546314334869384765624)), (nat_lit 107)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 69958157831364953327178955078124)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 2202203982438037615299224853515624)), (nat_lit 98)), ((Int.negSucc (nat_lit 1226731077465484040737152099609374)), (nat_lit 99)), ((Int.negSucc (nat_lit 2350002907433879065990447998046874)), (nat_lit 98)), ((Int.negSucc (nat_lit 517296237485445077419281005859374)), (nat_lit 100)), ((Int.negSucc (nat_lit 3069291009080307459354400634765624)), (nat_lit 93)), ((Int.negSucc (nat_lit 7435599695513010227108001708984374)), (nat_lit 94)), ((Int.negSucc (nat_lit 2692239529313138602924346923828124)), (nat_lit 96)), ((Int.negSucc (nat_lit 11059629336411042598056793212890624)), (nat_lit 94)), ((Int.negSucc (nat_lit 4833681731475108066272735595703124)), (nat_lit 95)), ((Int.negSucc (nat_lit 7715432326838470040416717529296874)), (nat_lit 94)), ((Int.negSucc (nat_lit 3917985280611983700656890869140624)), (nat_lit 86)), ((Int.negSucc (nat_lit 12723516789808671018505096435546874)), (nat_lit 87)), ((Int.negSucc (nat_lit 56306463792582397998332977294921874)), (nat_lit 86)), ((Int.negSucc (nat_lit 23307890471844196774005889892578124)), (nat_lit 88)), ((Int.negSucc (nat_lit 136399686573995519070911407470703124)), (nat_lit 86)), ((Int.negSucc (nat_lit 92994098281216801831912994384765624)), (nat_lit 87)), ((Int.negSucc (nat_lit 242174450562686050615596771240234374)), (nat_lit 86)), ((Int.negSucc (nat_lit 30115837399208200307178497314453124)), (nat_lit 88)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 39959902688042333551883697509765624)), (nat_lit 88)), ((Int.negSucc (nat_lit 170239728441043377621173858642578124)), (nat_lit 87)), ((Int.negSucc (nat_lit 68258470193912776644229888916015624)), (nat_lit 89)), ((Int.negSucc (nat_lit 389543773349872922156810760498046874)), (nat_lit 87)), ((Int.negSucc (nat_lit 260505458566836946273326873779296874)), (nat_lit 88)), ((Int.negSucc (nat_lit 642107174571544441498661041259765624)), (nat_lit 87)), ((Int.negSucc (nat_lit 15741899280279299755954742431640624)), (nat_lit 91)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 86526417323398779949665069580078124)), (nat_lit 89)), ((Int.negSucc (nat_lit 532140176185860753783702850341796874)), (nat_lit 87)), ((Int.negSucc (nat_lit 366388608433857761548519134521484374)), (nat_lit 88)), ((Int.negSucc (nat_lit 915791370617177250458621978759765624)), (nat_lit 87)), ((Int.negSucc (nat_lit 96982698603771243114566802978515624)), (nat_lit 90)), ((Int.negSucc (nat_lit 734811915401824940401554107666015624)), (nat_lit 86)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 392460338803124193450450897216796874)), (nat_lit 88)), ((Int.negSucc (nat_lit 999425855641490732689762115478515624)), (nat_lit 87)), ((Int.negSucc (nat_lit 99997796673686408708667755126953124)), (nat_lit 90)), ((Int.negSucc (nat_lit 545786286709699021768856048583984374)), (nat_lit 87)), ((Int.negSucc (nat_lit 386213370906633294801235198974609374)), (nat_lit 87)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 98874524843718013683414459228515624)), (nat_lit 90)), ((Int.negSucc (nat_lit 448909018005758145555782318115234374)), (nat_lit 87)), ((Int.negSucc (nat_lit 238010462182469877478122711181640624)), (nat_lit 88)), ((Int.negSucc (nat_lit 664394595576806239634227752685546874)), (nat_lit 86)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 200114817813536129520893096923828124)), (nat_lit 88)), ((Int.negSucc (nat_lit 396194724974685787437915802001953124)), (nat_lit 87)), ((Int.negSucc (nat_lit 118330775330170582252407073974609374)), (nat_lit 88)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 9994022547337850475311279296875)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 15493996730705151846377260003796115751)), (nat_lit 96)), ((Int.ofNat (nat_lit 36856169309241509954340319683126679810567708737937772607421875)), (nat_lit 8)), ((Int.ofNat (nat_lit 106801972640861635061725247323813041600797870400069267392578125)), (nat_lit 9)), ((Int.ofNat (nat_lit 202609410063311100596219990771439912930444281181648361435546875)), (nat_lit 9)), ((Int.ofNat (nat_lit 285026496929518885342004832664924770237434029758592409736328125)), (nat_lit 9)), ((Int.ofNat (nat_lit 352401003386690387461588863093564579641084112643762124794921875)), (nat_lit 9)), ((Int.ofNat (nat_lit 403362207712302206977354072890215552282373926710934220673828125)), (nat_lit 9)), ((Int.ofNat (nat_lit 436500714512527362361011123781043939911857728266088433310546875)), (nat_lit 9)), ((Int.ofNat (nat_lit 444873672899164249026502772596114658056590773448862971357421875)), (nat_lit 9)), ((Int.ofNat (nat_lit 422553447886751244332517067756548468714249959752171704580078125)), (nat_lit 9)), ((Int.ofNat (nat_lit 387236377543971106444838471407223850346620616344346717060546875)), (nat_lit 9)), ((Int.ofNat (nat_lit 341670810888400074756266621536468432833492226800238221298828125)), (nat_lit 9)), ((Int.ofNat (nat_lit 286986588708758155516792782859551512639258548773278242294921875)), (nat_lit 9)), ((Int.ofNat (nat_lit 224394357485388536682175718635194243323894423824571694111328125)), (nat_lit 9)), ((Int.ofNat (nat_lit 155467395671704409481824312533079030744231491684195812685546875)), (nat_lit 9)), ((Int.ofNat (nat_lit 80491105928630445895840796094819678304186328007517960517578125)), (nat_lit 9)), ((Int.negSucc (nat_lit 62693287540287747852261443582590816569845983651176812607421874)), (nat_lit 5)), ((Int.negSucc (nat_lit 184313327334000348755488619022205451878632695139786387392578124)), (nat_lit 6)), ((Int.negSucc (nat_lit 357632119449588527983746734168224733486113930661082601435546874)), (nat_lit 6)), ((Int.negSucc (nat_lit 517560561008935026423294947760102001070938503977743769736328124)), (nat_lit 6)), ((Int.negSucc (nat_lit 662446422159245242236642349887134220752423411602630604794921874)), (nat_lit 6)), ((Int.negSucc (nat_lit 790918981177995775446170931382177603671548050409519820673828124)), (nat_lit 6)), ((Int.negSucc (nat_lit 20334889239963392849396058246563800100742304253130190869140624)), (nat_lit 5)), ((Int.negSucc (nat_lit 59749155957602546947756270831169067691925160821475889130859374)), (nat_lit 6)), ((Int.negSucc (nat_lit 115833466842401037386435707036942745293466501770121720478515624)), (nat_lit 6)), ((Int.negSucc (nat_lit 167454327541785634228878509391335751554122288650555869912109374)), (nat_lit 6)), ((Int.negSucc (nat_lit 214060994771491470195921041257447075180331520300398574931640624)), (nat_lit 6)), ((Int.negSucc (nat_lit 255196561290677411961690632912895453219087329010908740224609374)), (nat_lit 6)), ((Int.negSucc (nat_lit 12285389769747169984780106561042226603522569579312590869140624)), (nat_lit 0)), ((Int.negSucc (nat_lit 36228413428097694154124367728865513505416832768980430869140624)), (nat_lit 1)), ((Int.negSucc (nat_lit 141248808639586720107420636290066663931283511203091665693359374)), (nat_lit 0)), ((Int.negSucc (nat_lit 25697167529695519788794487908877703688855975350001348466796874)), (nat_lit 3)), ((Int.negSucc (nat_lit 264891678365862835637890899763694912455965539166338465361328124)), (nat_lit 0)), ((Int.negSucc (nat_lit 159367457891820809382076478022852624906814926296666801630859374)), (nat_lit 1)), ((Int.negSucc (nat_lit 366637254026291513846378959359108058834025495182989446748046874)), (nat_lit 0)), ((Int.negSucc (nat_lit 443140578773653495976890148330384991170071927719789837978515624)), (nat_lit 0)), ((Int.negSucc (nat_lit 236278336539378668849950949866828137266596349279415260830078124)), (nat_lit 1)), ((Int.negSucc (nat_lit 497640485607072135025016020633674748221217292827493298427734374)), (nat_lit 0)), ((Int.negSucc (nat_lit 32456758293611872984364524397492684720463054482337181611328124)), (nat_lit 4)), ((Int.negSucc (nat_lit 537936227947150837957681430484037328606565354446346018720703124)), (nat_lit 0)), ((Int.negSucc (nat_lit 276964160090967904150241364379522459322672510767357470966796874)), (nat_lit 1)), ((Int.negSucc (nat_lit 106801972640861635061725247323813041600797870400069267392578124)), (nat_lit 2)), ((Int.negSucc (nat_lit 416213355345034370719670485419065996132040021981786896220703124)), (nat_lit 1)), ((Int.negSucc (nat_lit 151358103713025947631795143659090973759956910239700052978515624)), (nat_lit 3)), ((Int.negSucc (nat_lit 779608893950136927708489852388816746044275594244039194365234374)), (nat_lit 1)), ((Int.negSucc (nat_lit 468686035458305191142990154754640380143181639355640278818359374)), (nat_lit 2)), ((Int.negSucc (nat_lit 1077312550357697172731362607723922189516644950666504037666015624)), (nat_lit 1)), ((Int.negSucc (nat_lit 1299289454026057329520304751186618990862973736649417110498046874)), (nat_lit 1)), ((Int.negSucc (nat_lit 691885600827252979944022146835432921560715396676397555556640624)), (nat_lit 2)), ((Int.negSucc (nat_lit 1455256103952587457062090944645354266354599320345039390986328124)), (nat_lit 1)), ((Int.negSucc (nat_lit 379123127484469515108811085524602972610567200300250040654296874)), (nat_lit 3)), ((Int.negSucc (nat_lit 1568610260399097776257495750745308011848832993574109451005859374)), (nat_lit 1)), ((Int.negSucc (nat_lit 806410000908294896242301966922381892067133369512736085107421874)), (nat_lit 2)), ((Int.negSucc (nat_lit 202609410063311100596219990771439912930444281181648361435546874)), (nat_lit 3)), ((Int.negSucc (nat_lit 1177881224048971072472669637644169279266200903062129903779296874)), (nat_lit 1)), ((Int.negSucc (nat_lit 757619823513312588654028844636444405501972675007058847666015624)), (nat_lit 2)), ((Int.negSucc (nat_lit 1819771465741159916935808099637630669216969259330110248525390624)), (nat_lit 1)), ((Int.negSucc (nat_lit 261082236175615166037417774023840919675797642952758379404296874)), (nat_lit 4)), ((Int.negSucc (nat_lit 1255311313152408651411382735681874309778367898175456417099609374)), (nat_lit 2)), ((Int.negSucc (nat_lit 2668591586343302394031014052456056153802498450139178662080078124)), (nat_lit 1)), ((Int.negSucc (nat_lit 700141713930263304712969212632211707499421011126294262119140624)), (nat_lit 3)), ((Int.negSucc (nat_lit 2912045132473222256070953141558775907901871546598608418388671874)), (nat_lit 1)), ((Int.negSucc (nat_lit 855079490788556656026014497994774310712302089275777229208984374)), (nat_lit 2)), ((Int.negSucc (nat_lit 2197308997878146703752785919940392819872988456965656013330078124)), (nat_lit 1)), ((Int.negSucc (nat_lit 329402388473062630955260797749408813504286491115720588837890624)), (nat_lit 4)), ((Int.negSucc (nat_lit 3019661125114695399135062367332680441160177363349819758349609374)), (nat_lit 1)), ((Int.negSucc (nat_lit 3614832994133643829815546979107742136069244558415328191962890624)), (nat_lit 1)), ((Int.negSucc (nat_lit 958224704006480925268898674313492084569914036770961700341796874)), (nat_lit 3)), ((Int.negSucc (nat_lit 4011974101927102172754563740870919253414202146618964248544921874)), (nat_lit 1)), ((Int.negSucc (nat_lit 2080151949444953981515426511961788885556125503872615585498046874)), (nat_lit 2)), ((Int.negSucc (nat_lit 352401003386690387461588863093564579641084112643762124794921874)), (nat_lit 4)), ((Int.negSucc (nat_lit 3375453847782660765217360607028685107334916270062547506669921874)), (nat_lit 1)), ((Int.negSucc (nat_lit 1930204439185125887106788836842781618746967794463463241005859374)), (nat_lit 2)), ((Int.negSucc (nat_lit 1149675679672545023949680498783243817338758998736387220947265624)), (nat_lit 3)), ((Int.negSucc (nat_lit 4861822822027218464484368038868275091626756852802545941474609374)), (nat_lit 1)), ((Int.negSucc (nat_lit 2016811038561511034886770364451077761411869633554671103369140624)), (nat_lit 2)), ((Int.negSucc (nat_lit 4602676818836450053669180056246513013253532201596047490595703124)), (nat_lit 1)), ((Int.negSucc (nat_lit 5451266026194238900951346446102297708541945280931788622177734374)), (nat_lit 1)), ((Int.negSucc (nat_lit 2871513554422238042229385997397341157056307569579633254482421874)), (nat_lit 2))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 108)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 477883190819887357234954833984374)), (nat_lit 100)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 102)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 103)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 101)), ((Int.negSucc (nat_lit 5049796604024582898616790771484374)), (nat_lit 95)), ((Int.negSucc (nat_lit 2537214879095278236865997314453124)), (nat_lit 96)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 97)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 96)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 98)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 96)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 100)), ((Int.negSucc (nat_lit 34486415832363005161285400390624)), (nat_lit 99)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 102)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 100)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 101)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 192138602494593885898590087890624)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 102)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 100)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 101)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 192138602494593885898590087890624)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 111)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 101)), ((Int.negSucc (nat_lit 990252797472137719631195068359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 102)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 104)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 102)), ((Int.negSucc (nat_lit 2556921402428057096958160400390624)), (nat_lit 96)), ((Int.negSucc (nat_lit 10193199193879865382671356201171874)), (nat_lit 97)), ((Int.negSucc (nat_lit 1995285487443859584331512451171874)), (nat_lit 98)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 97)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 99)), ((Int.negSucc (nat_lit 517296237485445077419281005859374)), (nat_lit 97)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 100)), ((Int.negSucc (nat_lit 34486415832363005161285400390624)), (nat_lit 100)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 99)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 102)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 100)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 101)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 192138602494593885898590087890624)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 104)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 105)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 104)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 106)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 103)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 104)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.negSucc (nat_lit 192138602494593885898590087890624)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 100)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 100)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 101)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 112)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 102)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 517296237485445077419281005859374)), (nat_lit 104)), ((Int.negSucc (nat_lit 428616882487940207004547119140624)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 123165770829867875576019287109374)), (nat_lit 96)), ((Int.negSucc (nat_lit 4153149792383144764423370361328124)), (nat_lit 97)), ((Int.negSucc (nat_lit 10459237258872379993915557861328124)), (nat_lit 98)), ((Int.negSucc (nat_lit 7414579403958046109676361083984374)), (nat_lit 97)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 99)), ((Int.negSucc (nat_lit 1847486562448018133640289306640624)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 99)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 103)), ((Int.negSucc (nat_lit 24633154165973575115203857421874)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 101)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 101)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 100)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 100)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 101)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 100)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 102)), ((Int.negSucc (nat_lit 576415807483781657695770263671874)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 106)), ((Int.negSucc (nat_lit 428616882487940207004547119140624)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 106)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 104)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 107)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 105)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 104)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 101)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 102)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 100)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 101)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 103)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 100)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 101)), ((Int.negSucc (nat_lit 812894087477127978801727294921874)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 111)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 101)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 102)), ((Int.negSucc (nat_lit 428616882487940207004547119140624)), (nat_lit 103)), ((Int.negSucc (nat_lit 3236796457408927770137786865234374)), (nat_lit 102)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 104)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 102)), ((Int.negSucc (nat_lit 270964695825709326267242431640624)), (nat_lit 96)), ((Int.negSucc (nat_lit 812894087477127978801727294921874)), (nat_lit 97)), ((Int.negSucc (nat_lit 3965937820721745593547821044921874)), (nat_lit 98)), ((Int.negSucc (nat_lit 32707902101579713037967681884765624)), (nat_lit 97)), ((Int.negSucc (nat_lit 3020024700748360309123992919921874)), (nat_lit 99)), ((Int.negSucc (nat_lit 4064470437385639894008636474609374)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 24633154165973575115203857421874)), (nat_lit 99)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 102)), ((Int.negSucc (nat_lit 34486415832363005161285400390624)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 103)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 102)), ((Int.negSucc (nat_lit 931133227473801139354705810546874)), (nat_lit 100)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 101)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 100)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 101)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 103)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 100)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 101)), ((Int.negSucc (nat_lit 812894087477127978801727294921874)), (nat_lit 100)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 1729247422451344973087310791015624)), (nat_lit 100)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 106)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 103)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 104)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 103)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 103)), ((Int.negSucc (nat_lit 517296237485445077419281005859374)), (nat_lit 100)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 101)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 103)), ((Int.negSucc (nat_lit 931133227473801139354705810546874)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 113)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 103)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 104)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 104)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 106)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 104)), ((Int.negSucc (nat_lit 477883190819887357234954833984374)), (nat_lit 96)), ((Int.negSucc (nat_lit 1433649572459662071704864501953124)), (nat_lit 97)), ((Int.negSucc (nat_lit 1433649572459662071704864501953124)), (nat_lit 98)), ((Int.negSucc (nat_lit 13129471170463915536403656005859374)), (nat_lit 97)), ((Int.negSucc (nat_lit 11523389518842438438892364501953124)), (nat_lit 99)), ((Int.negSucc (nat_lit 18519205301978933771610260009765624)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 34486415832363005161285400390624)), (nat_lit 99)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 104)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 105)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 101)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 106)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 101)), ((Int.negSucc (nat_lit 458176667487108497142791748046874)), (nat_lit 102)), ((Int.negSucc (nat_lit 458176667487108497142791748046874)), (nat_lit 101)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 101)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 103)), ((Int.negSucc (nat_lit 931133227473801139354705810546874)), (nat_lit 100)), ((Int.negSucc (nat_lit 517296237485445077419281005859374)), (nat_lit 101)), ((Int.negSucc (nat_lit 1138051722467979170322418212890624)), (nat_lit 100)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 108)), ((Int.negSucc (nat_lit 724214732479623108386993408203124)), (nat_lit 102)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 106)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 108)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 105)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 101)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 101)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 103)), ((Int.negSucc (nat_lit 1197171292466315750598907470703124)), (nat_lit 100))], [((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 111)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 101)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 102)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 102)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 104)), ((Int.negSucc (nat_lit 5838057537335737302303314208984374)), (nat_lit 102)), ((Int.negSucc (nat_lit 743921255812401968479156494140624)), (nat_lit 96)), ((Int.negSucc (nat_lit 2231763767437205905437469482421874)), (nat_lit 97)), ((Int.negSucc (nat_lit 2231763767437205905437469482421874)), (nat_lit 98)), ((Int.negSucc (nat_lit 6695291302311617716312408447265624)), (nat_lit 97)), ((Int.negSucc (nat_lit 5069503127357361758708953857421874)), (nat_lit 99)), ((Int.negSucc (nat_lit 61607518569099911363124847412109374)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 99)), ((Int.negSucc (nat_lit 24633154165973575115203857421874)), (nat_lit 102)), ((Int.negSucc (nat_lit 54192939165141865253448486328124)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 100)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 103)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 101)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 104)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 100)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 103)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 103)), ((Int.negSucc (nat_lit 3029877962414749739170074462890624)), (nat_lit 100)), ((Int.negSucc (nat_lit 724214732479623108386993408203124)), (nat_lit 101)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 103)), ((Int.negSucc (nat_lit 1197171292466315750598907470703124)), (nat_lit 100)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 104)), ((Int.negSucc (nat_lit 4360068287377322795391082763671874)), (nat_lit 100)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 106)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 103))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 112)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 103)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 105)), ((Int.negSucc (nat_lit 1315410432462988911151885986328124)), (nat_lit 103)), ((Int.negSucc (nat_lit 1069078890803253159999847412109374)), (nat_lit 96)), ((Int.negSucc (nat_lit 3207236672409759479999542236328124)), (nat_lit 97)), ((Int.negSucc (nat_lit 3207236672409759479999542236328124)), (nat_lit 98)), ((Int.negSucc (nat_lit 9621710017229278439998626708984374)), (nat_lit 97)), ((Int.negSucc (nat_lit 3207236672409759479999542236328124)), (nat_lit 99)), ((Int.negSucc (nat_lit 29909575788325114904880523681640624)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 54192939165141865253448486328124)), (nat_lit 99)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 101)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 100)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 102)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 106)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 812894087477127978801727294921874)), (nat_lit 101)), ((Int.negSucc (nat_lit 2261323552436374195575714111328124)), (nat_lit 101)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 103)), ((Int.negSucc (nat_lit 1463209357458830361843109130859374)), (nat_lit 100))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 114)), ((Int.ofNat (nat_lit 251258172492930466175079345703125)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 113312509163478445529937744140624)), (nat_lit 100)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 101)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 102)), ((Int.negSucc (nat_lit 1019812582471306009769439697265624)), (nat_lit 101)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 103)), ((Int.negSucc (nat_lit 1699687637452176682949066162109374)), (nat_lit 101)), ((Int.negSucc (nat_lit 1739100684117734403133392333984374)), (nat_lit 95)), ((Int.negSucc (nat_lit 5217302052353203209400177001953124)), (nat_lit 96)), ((Int.negSucc (nat_lit 5217302052353203209400177001953124)), (nat_lit 97)), ((Int.negSucc (nat_lit 15651906157059609628200531005859374)), (nat_lit 96)), ((Int.negSucc (nat_lit 5217302052353203209400177001953124)), (nat_lit 98)), ((Int.negSucc (nat_lit 26086510261766016047000885009765624)), (nat_lit 96)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 4926630833194715023040771484374)), (nat_lit 105)), ((Int.negSucc (nat_lit 83752724164310155391693115234374)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 106)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 107)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 106)), ((Int.negSucc (nat_lit 753774517478791398525238037109374)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 108)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 106)), ((Int.negSucc (nat_lit 1256290862464652330875396728515624)), (nat_lit 100))], [((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 111)), ((Int.ofNat (nat_lit 280817957492098756313323974609375)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 83752724164310155391693115234374)), (nat_lit 99)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 102)), ((Int.negSucc (nat_lit 93605985830699585437774658203124)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 100)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 103)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 101)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 104)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 753774517478791398525238037109374)), (nat_lit 100)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 103)), ((Int.negSucc (nat_lit 842453872476296268939971923828124)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 251258172492930466175079345703124)), (nat_lit 102)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 105)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 1256290862464652330875396728515624)), (nat_lit 100)), ((Int.negSucc (nat_lit 665095162481286528110504150390624)), (nat_lit 103))], [((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 112)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 93605985830699585437774658203124)), (nat_lit 99)), ((Int.negSucc (nat_lit 24633154165973575115203857421874)), (nat_lit 103)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 100)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 104)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 101)), ((Int.negSucc (nat_lit 73899462497920725345611572265624)), (nat_lit 105)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 842453872476296268939971923828124)), (nat_lit 100)), ((Int.negSucc (nat_lit 221698387493762176036834716796874)), (nat_lit 104)), ((Int.negSucc (nat_lit 931133227473801139354705810546874)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 280817957492098756313323974609374)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 1404089787460493781566619873046874)), (nat_lit 100))], [((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 111)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 103459247497089015483856201171874)), (nat_lit 99)), ((Int.negSucc (nat_lit 54192939165141865253448486328124)), (nat_lit 102)), ((Int.negSucc (nat_lit 113312509163478445529937744140624)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 100)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 103)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 310377742491267046451568603515624)), (nat_lit 101)), ((Int.negSucc (nat_lit 162578817495425595760345458984374)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 931133227473801139354705810546874)), (nat_lit 100)), ((Int.negSucc (nat_lit 487736452486276787281036376953124)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 113)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 113312509163478445529937744140624)), (nat_lit 99)), ((Int.negSucc (nat_lit 14779892499584145069122314453124)), (nat_lit 104)), ((Int.negSucc (nat_lit 123165770829867875576019287109374)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 100)), ((Int.negSucc (nat_lit 44339677498752435207366943359374)), (nat_lit 105)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 339937527490435336589813232421874)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 1019812582471306009769439697265624)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 192138602494593885898590087890625)), (nat_lit 111)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 123165770829867875576019287109374)), (nat_lit 99)), ((Int.negSucc (nat_lit 64046200831531295299530029296874)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 369497312489603626728057861328124)), (nat_lit 100)), ((Int.negSucc (nat_lit 192138602494593885898590087890624)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 112)), ((Int.ofNat (nat_lit 428616882487940207004547119140625)), (nat_lit 108)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 133019032496257305622100830078124)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.negSucc (nat_lit 399057097488771916866302490234374)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 111)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 100)), ((Int.ofNat (nat_lit 251258172492930466175079345703125)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 103)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 101)), ((Int.ofNat (nat_lit 5049796604024582898616790771484375)), (nat_lit 95)), ((Int.ofNat (nat_lit 2537214879095278236865997314453125)), (nat_lit 96)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 97)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 96)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 98)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 96)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 100)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 99)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 101)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 100)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 100)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 101)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 100)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 100)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 990252797472137719631195068359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 103)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 102)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 102)), ((Int.ofNat (nat_lit 2556921402428057096958160400390625)), (nat_lit 96)), ((Int.ofNat (nat_lit 10193199193879865382671356201171875)), (nat_lit 97)), ((Int.ofNat (nat_lit 1995285487443859584331512451171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 97)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 99)), ((Int.ofNat (nat_lit 517296237485445077419281005859375)), (nat_lit 97)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 100)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 100)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 99)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 100)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 100)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 104)), ((Int.ofNat (nat_lit 280817957492098756313323974609375)), (nat_lit 100)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 103)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 105)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 100)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 100)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 101)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 517296237485445077419281005859375)), (nat_lit 104)), ((Int.ofNat (nat_lit 428616882487940207004547119140625)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 103)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 96)), ((Int.ofNat (nat_lit 4153149792383144764423370361328125)), (nat_lit 97)), ((Int.ofNat (nat_lit 10459237258872379993915557861328125)), (nat_lit 98)), ((Int.ofNat (nat_lit 7414579403958046109676361083984375)), (nat_lit 97)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 99)), ((Int.ofNat (nat_lit 1847486562448018133640289306640625)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 99)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 103)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 101)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 101)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 100)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 101)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 106)), ((Int.ofNat (nat_lit 428616882487940207004547119140625)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 106)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 104)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 101)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 102)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 100)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 101)), ((Int.ofNat (nat_lit 566562545817392227649688720703125)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 3236796457408927770137786865234375)), (nat_lit 102)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 104)), ((Int.ofNat (nat_lit 665095162481286528110504150390625)), (nat_lit 102)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 96)), ((Int.ofNat (nat_lit 812894087477127978801727294921875)), (nat_lit 97)), ((Int.ofNat (nat_lit 3965937820721745593547821044921875)), (nat_lit 98)), ((Int.ofNat (nat_lit 32707902101579713037967681884765625)), (nat_lit 97)), ((Int.ofNat (nat_lit 3020024700748360309123992919921875)), (nat_lit 99)), ((Int.ofNat (nat_lit 4064470437385639894008636474609375)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 99)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 100)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 103)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 102)), ((Int.ofNat (nat_lit 931133227473801139354705810546875)), (nat_lit 100)), ((Int.ofNat (nat_lit 251258172492930466175079345703125)), (nat_lit 101)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 100)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 101)), ((Int.ofNat (nat_lit 566562545817392227649688720703125)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 104)), ((Int.ofNat (nat_lit 1729247422451344973087310791015625)), (nat_lit 100)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 103)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 104)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 103)), ((Int.ofNat (nat_lit 517296237485445077419281005859375)), (nat_lit 100)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 101)), ((Int.ofNat (nat_lit 793187564144349118709564208984375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 280817957492098756313323974609375)), (nat_lit 106)), ((Int.ofNat (nat_lit 487736452486276787281036376953125)), (nat_lit 104)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 96)), ((Int.ofNat (nat_lit 1433649572459662071704864501953125)), (nat_lit 97)), ((Int.ofNat (nat_lit 1433649572459662071704864501953125)), (nat_lit 98)), ((Int.ofNat (nat_lit 13129471170463915536403656005859375)), (nat_lit 97)), ((Int.ofNat (nat_lit 11523389518842438438892364501953125)), (nat_lit 99)), ((Int.ofNat (nat_lit 18519205301978933771610260009765625)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 99)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 104)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 100)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 105)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 101)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 106)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 101)), ((Int.ofNat (nat_lit 458176667487108497142791748046875)), (nat_lit 102)), ((Int.ofNat (nat_lit 458176667487108497142791748046875)), (nat_lit 101)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 101)), ((Int.ofNat (nat_lit 793187564144349118709564208984375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 108)), ((Int.ofNat (nat_lit 724214732479623108386993408203125)), (nat_lit 102)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 106)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 665095162481286528110504150390625)), (nat_lit 101)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 101)), ((Int.ofNat (nat_lit 1019812582471306009769439697265625)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 5838057537335737302303314208984375)), (nat_lit 102)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 96)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 97)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 98)), ((Int.ofNat (nat_lit 6695291302311617716312408447265625)), (nat_lit 97)), ((Int.ofNat (nat_lit 5069503127357361758708953857421875)), (nat_lit 99)), ((Int.ofNat (nat_lit 61607518569099911363124847412109375)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 99)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 102)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 100)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 103)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 101)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 104)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 100)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 103)), ((Int.ofNat (nat_lit 487736452486276787281036376953125)), (nat_lit 100)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 103)), ((Int.ofNat (nat_lit 3029877962414749739170074462890625)), (nat_lit 100)), ((Int.ofNat (nat_lit 724214732479623108386993408203125)), (nat_lit 101)), ((Int.ofNat (nat_lit 1019812582471306009769439697265625)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 104)), ((Int.ofNat (nat_lit 4360068287377322795391082763671875)), (nat_lit 100)), ((Int.ofNat (nat_lit 566562545817392227649688720703125)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 60543366309129852918148040771484375)), (nat_lit 90)), ((Int.ofNat (nat_lit 30303706254980692106723785400390625)), (nat_lit 91)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 91)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 91)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 91)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 91)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 95)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 94)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 95)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 95)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 95)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 95)), ((Int.ofNat (nat_lit 1069078890803253159999847412109375)), (nat_lit 95)), ((Int.ofNat (nat_lit 1739100684117734403133392333984375)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 96)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 95)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 95)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 95)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 95)), ((Int.ofNat (nat_lit 1069078890803253159999847412109375)), (nat_lit 95)), ((Int.ofNat (nat_lit 1739100684117734403133392333984375)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 121318284267419857442378997802734375)), (nat_lit 92)), ((Int.ofNat (nat_lit 46265990154531568781375885009765625)), (nat_lit 92)), ((Int.ofNat (nat_lit 1896752870779965283870697021484375)), (nat_lit 92)), ((Int.ofNat (nat_lit 3345182335739211500644683837890625)), (nat_lit 92)), ((Int.ofNat (nat_lit 5207448790686813779354095458984375)), (nat_lit 92)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 95)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 95)), ((Int.ofNat (nat_lit 261111434159319896221160888671875)), (nat_lit 94)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 95)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 95)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 95)), ((Int.ofNat (nat_lit 1069078890803253159999847412109375)), (nat_lit 95)), ((Int.ofNat (nat_lit 1739100684117734403133392333984375)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 99)), ((Int.ofNat (nat_lit 1088785414136032020092010498046875)), (nat_lit 95)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 98)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 98)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 98)), ((Int.ofNat (nat_lit 1069078890803253159999847412109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 1739100684117734403133392333984375)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 369497312489603626728057861328125)), (nat_lit 96)), ((Int.ofNat (nat_lit 812894087477127978801727294921875)), (nat_lit 95)), ((Int.ofNat (nat_lit 1433649572459662071704864501953125)), (nat_lit 95)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 95)), ((Int.ofNat (nat_lit 3207236672409759479999542236328125)), (nat_lit 95)), ((Int.ofNat (nat_lit 5217302052353203209400177001953125)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 245232902983933329701900482177734375)), (nat_lit 92)), ((Int.ofNat (nat_lit 82447166993513555910587310791015625)), (nat_lit 92)), ((Int.ofNat (nat_lit 11947079770497183930873870849609375)), (nat_lit 92)), ((Int.ofNat (nat_lit 18598031395310049211978912353515625)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 94)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 98)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 96)), ((Int.ofNat (nat_lit 921279965807411709308624267578125)), (nat_lit 95)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 1433649572459662071704864501953125)), (nat_lit 95)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 95)), ((Int.ofNat (nat_lit 3207236672409759479999542236328125)), (nat_lit 95)), ((Int.ofNat (nat_lit 5217302052353203209400177001953125)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 100)), ((Int.ofNat (nat_lit 4951263987360688598155975341796875)), (nat_lit 95)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 99)), ((Int.ofNat (nat_lit 743921255812401968479156494140625)), (nat_lit 99)), ((Int.ofNat (nat_lit 1069078890803253159999847412109375)), (nat_lit 99)), ((Int.ofNat (nat_lit 1739100684117734403133392333984375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1354823479128546631336212158203125)), (nat_lit 96)), ((Int.ofNat (nat_lit 2389415954099436786174774169921875)), (nat_lit 95)), ((Int.ofNat (nat_lit 3719606279062009842395782470703125)), (nat_lit 95)), ((Int.ofNat (nat_lit 5345394454016265799999237060546875)), (nat_lit 95)), ((Int.ofNat (nat_lit 8695503420588672015666961669921875)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 378133696340193962163448333740234375)), (nat_lit 92)), ((Int.ofNat (nat_lit 132225844932112956503391265869140625)), (nat_lit 92)), ((Int.ofNat (nat_lit 40915669069682108266353607177734375)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 94)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 97)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 172432079161815025806427001953125)), (nat_lit 95)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 241404910826541036128997802734375)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 615828854149339377880096435546875)), (nat_lit 96)), ((Int.ofNat (nat_lit 4310801979045375645160675048828125)), (nat_lit 95)), ((Int.ofNat (nat_lit 812894087477127978801727294921875)), (nat_lit 97)), ((Int.ofNat (nat_lit 3719606279062009842395782470703125)), (nat_lit 95)), ((Int.ofNat (nat_lit 5345394454016265799999237060546875)), (nat_lit 95)), ((Int.ofNat (nat_lit 8695503420588672015666961669921875)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 812894087477127978801727294921875)), (nat_lit 99)), ((Int.ofNat (nat_lit 13365949450457261857509613037109375)), (nat_lit 95)), ((Int.ofNat (nat_lit 2231763767437205905437469482421875)), (nat_lit 98)), ((Int.ofNat (nat_lit 3207236672409759479999542236328125)), (nat_lit 98)), ((Int.ofNat (nat_lit 5217302052353203209400177001953125)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 3345182335739211500644683837890625)), (nat_lit 96)), ((Int.ofNat (nat_lit 5207448790686813779354095458984375)), (nat_lit 95)), ((Int.ofNat (nat_lit 7483552235622772119998931884765625)), (nat_lit 95)), ((Int.ofNat (nat_lit 12173704788824140821933746337890625)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 530662186935902339276790618896484375)), (nat_lit 92)), ((Int.ofNat (nat_lit 208371851089970471899509429931640625)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 94)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 99)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 241404910826541036128997802734375)), (nat_lit 95)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 100)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 862160395809075129032135009765625)), (nat_lit 95)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 100)), ((Int.ofNat (nat_lit 1108491937468810880184173583984375)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1896752870779965283870697021484375)), (nat_lit 96)), ((Int.ofNat (nat_lit 12016052602161909941196441650390625)), (nat_lit 95)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 99)), ((Int.ofNat (nat_lit 7483552235622772119998931884765625)), (nat_lit 95)), ((Int.ofNat (nat_lit 12173704788824140821933746337890625)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 477883190819887357234954833984375)), (nat_lit 101)), ((Int.ofNat (nat_lit 28106428903375849206447601318359375)), (nat_lit 95)), ((Int.ofNat (nat_lit 1069078890803253159999847412109375)), (nat_lit 100)), ((Int.ofNat (nat_lit 1739100684117734403133392333984375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 6695291302311617716312408447265625)), (nat_lit 96)), ((Int.ofNat (nat_lit 9621710017229278439998626708984375)), (nat_lit 95)), ((Int.ofNat (nat_lit 15651906157059609628200531005859375)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 717716506410639279271602630615234375)), (nat_lit 92)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 94)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 97)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 95)), ((Int.ofNat (nat_lit 172432079161815025806427001953125)), (nat_lit 98)), ((Int.ofNat (nat_lit 379350574155993056774139404296875)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 1108491937468810880184173583984375)), (nat_lit 95)), ((Int.ofNat (nat_lit 615828854149339377880096435546875)), (nat_lit 98)), ((Int.ofNat (nat_lit 1354823479128546631336212158203125)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 2438682262431383936405181884765625)), (nat_lit 95)), ((Int.ofNat (nat_lit 1354823479128546631336212158203125)), (nat_lit 98)), ((Int.ofNat (nat_lit 2980611654082802588939666748046875)), (nat_lit 95)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 4300948717378986215114593505859375)), (nat_lit 96)), ((Int.ofNat (nat_lit 25810618935107112005710601806640625)), (nat_lit 95)), ((Int.ofNat (nat_lit 3719606279062009842395782470703125)), (nat_lit 97)), ((Int.ofNat (nat_lit 15651906157059609628200531005859375)), (nat_lit 94)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 3719606279062009842395782470703125)), (nat_lit 99)), ((Int.ofNat (nat_lit 50946289446066548053264617919921875)), (nat_lit 95)), ((Int.ofNat (nat_lit 8695503420588672015666961669921875)), (nat_lit 97)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 99)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 98)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 102)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 102)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 99)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 102)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 101)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 98)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 101)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 98)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 103)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 101)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 98)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 101)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 98)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 104)), ((Int.ofNat (nat_lit 83752724164310155391693115234375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 104)), ((Int.ofNat (nat_lit 83752724164310155391693115234375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 93605985830699585437774658203125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 83752724164310155391693115234375)), (nat_lit 98)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 93605985830699585437774658203125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 102)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 93605985830699585437774658203125)), (nat_lit 98)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 102)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 101)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 101)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 103)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 98)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 103)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 64046200831531295299530029296875)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 64046200831531295299530029296875)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 105)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 674948424147675958156585693359375)), (nat_lit 98)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 103)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 104)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 99)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 106)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 103)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 104)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 98)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 101)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 105)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 98)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 107)), ((Int.ofNat (nat_lit 83752724164310155391693115234375)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 104)), ((Int.ofNat (nat_lit 251258172492930466175079345703125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 93605985830699585437774658203125)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 251258172492930466175079345703125)), (nat_lit 98)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 101)), ((Int.ofNat (nat_lit 280817957492098756313323974609375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 105)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 280817957492098756313323974609375)), (nat_lit 98)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 102)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 104)), ((Int.ofNat (nat_lit 113312509163478445529937744140625)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 98)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 106)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 339937527490435336589813232421875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 64046200831531295299530029296875)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 107)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 2014992010776638444423675537109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 102)), ((Int.ofNat (nat_lit 172432079161815025806427001953125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 107)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 172432079161815025806427001953125)), (nat_lit 99)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 103)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 105)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 98)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 101)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 106)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 98)), ((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 108)), ((Int.ofNat (nat_lit 83752724164310155391693115234375)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 104)), ((Int.ofNat (nat_lit 418763620821550776958465576171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 93605985830699585437774658203125)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 418763620821550776958465576171875)), (nat_lit 98)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 101)), ((Int.ofNat (nat_lit 468029929153497927188873291015625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 106)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 468029929153497927188873291015625)), (nat_lit 98)), ((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 102)), ((Int.ofNat (nat_lit 517296237485445077419281005859375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 105)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 517296237485445077419281005859375)), (nat_lit 98)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 241404910826541036128997802734375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4025057390720082173824310302734375)), (nat_lit 98)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 104)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 104)), ((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 99)), ((Int.ofNat (nat_lit 172432079161815025806427001953125)), (nat_lit 101)), ((Int.ofNat (nat_lit 379350574155993056774139404296875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 105)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 379350574155993056774139404296875)), (nat_lit 98)), ((Int.ofNat (nat_lit 103459247497089015483856201171875)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 107)), ((Int.ofNat (nat_lit 251258172492930466175079345703125)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 34486415832363005161285400390625)), (nat_lit 104)), ((Int.ofNat (nat_lit 586269069150171087741851806640625)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 104)), ((Int.ofNat (nat_lit 280817957492098756313323974609375)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 586269069150171087741851806640625)), (nat_lit 98)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 73899462497920725345611572265625)), (nat_lit 105)), ((Int.ofNat (nat_lit 310377742491267046451568603515625)), (nat_lit 101)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 655241900814897098064422607421875)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 162578817495425595760345458984375)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 109)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 99)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 6705144563978007146358489990234375)), (nat_lit 98)), ((Int.ofNat (nat_lit 54192939165141865253448486328125)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 102)), ((Int.ofNat (nat_lit 487736452486276787281036376953125)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 14779892499584145069122314453125)), (nat_lit 107)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 487736452486276787281036376953125)), (nat_lit 99)), ((Int.ofNat (nat_lit 133019032496257305622100830078125)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 4926630833194715023040771484375)), (nat_lit 109)), ((Int.ofNat (nat_lit 83752724164310155391693115234375)), (nat_lit 103)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 104)), ((Int.ofNat (nat_lit 753774517478791398525238037109375)), (nat_lit 98))], [((Int.ofNat (nat_lit 44339677498752435207366943359375)), (nat_lit 106)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 753774517478791398525238037109375)), (nat_lit 98)), ((Int.ofNat (nat_lit 399057097488771916866302490234375)), (nat_lit 101))], [((Int.ofNat (nat_lit 123165770829867875576019287109375)), (nat_lit 105)), ((Int.ofNat (nat_lit 270964695825709326267242431640625)), (nat_lit 102)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 10055253530550413362026214599609375)), (nat_lit 98)), ((Int.ofNat (nat_lit 0)), (nat_lit 0)), ((Int.ofNat (nat_lit 0)), (nat_lit 0))], [((Int.ofNat (nat_lit 24633154165973575115203857421875)), (nat_lit 107)), ((Int.ofNat (nat_lit 418763620821550776958465576171875)), (nat_lit 101))], [((Int.ofNat (nat_lit 221698387493762176036834716796875)), (nat_lit 104))]]

noncomputable def lDen : Nat := (nat_lit 567817874546098176000000000000)

noncomputable def lTab : List (List (Int × Nat)) := [[((Int.ofNat (nat_lit 396616203626220703125)), (nat_lit 30)), ((Int.ofNat (nat_lit 132205401208740234375)), (nat_lit 27)), ((Int.negSucc (nat_lit 132205401208740234374)), (nat_lit 27)), ((Int.ofNat (nat_lit 132205401208740234375)), (nat_lit 25)), ((Int.negSucc (nat_lit 167460174864404296874)), (nat_lit 25)), ((Int.negSucc (nat_lit 214466539738623046874)), (nat_lit 23)), ((Int.negSucc (nat_lit 132205401208740234374)), (nat_lit 24)), ((Int.negSucc (nat_lit 44068467069580078124)), (nat_lit 24)), ((Int.negSucc (nat_lit 55820058288134765624)), (nat_lit 22)), ((Int.ofNat (nat_lit 9653092786669921875)), (nat_lit 21)), ((Int.negSucc (nat_lit 19985909777824976672992544)), (nat_lit 8)), ((Int.ofNat (nat_lit 1983081018131103515625)), (nat_lit 17)), ((Int.ofNat (nat_lit 5420421449558349609375)), (nat_lit 18)), ((Int.ofNat (nat_lit 9386583485820556640625)), (nat_lit 18)), ((Int.ofNat (nat_lit 11766280707577880859375)), (nat_lit 18)), ((Int.ofNat (nat_lit 12559513114830322265625)), (nat_lit 18)), ((Int.ofNat (nat_lit 11766280707577880859375)), (nat_lit 18)), ((Int.ofNat (nat_lit 9386583485820556640625)), (nat_lit 18)), ((Int.negSucc (nat_lit 749163940182861328124)), (nat_lit 19)), ((Int.negSucc (nat_lit 15115484204865966796874)), (nat_lit 18)), ((Int.negSucc (nat_lit 30715721547497314453124)), (nat_lit 18)), ((Int.negSucc (nat_lit 46844780494963623046874)), (nat_lit 18)), ((Int.negSucc (nat_lit 63502661047264892578124)), (nat_lit 18)), ((Int.negSucc (nat_lit 80689363204401123046874)), (nat_lit 18)), ((Int.negSucc (nat_lit 98404886966372314453124)), (nat_lit 18)), ((Int.negSucc (nat_lit 116649232333178466796874)), (nat_lit 18)), ((Int.negSucc (nat_lit 8117411634216650390624)), (nat_lit 14)), ((Int.negSucc (nat_lit 23047808277390380859374)), (nat_lit 15)), ((Int.negSucc (nat_lit 21373206528746337890624)), (nat_lit 16)), ((Int.negSucc (nat_lit 59272088208585205078124)), (nat_lit 15)), ((Int.negSucc (nat_lit 18288413833875732421874)), (nat_lit 17)), ((Int.negSucc (nat_lit 84919936043080810546874)), (nat_lit 15)), ((Int.negSucc (nat_lit 84890557065034423828124)), (nat_lit 9)), ((Int.negSucc (nat_lit 235410813187892138671874)), (nat_lit 10)), ((Int.negSucc (nat_lit 424993358521225634765624)), (nat_lit 10)), ((Int.negSucc (nat_lit 578439760857503466796874)), (nat_lit 10)), ((Int.negSucc (nat_lit 710028203527269580078124)), (nat_lit 10)), ((Int.negSucc (nat_lit 832979226651397998046874)), (nat_lit 10)), ((Int.negSucc (nat_lit 44068467069580078124)), (nat_lit 14)), ((Int.negSucc (nat_lit 132205401208740234374)), (nat_lit 15)), ((Int.negSucc (nat_lit 132205401208740234374)), (nat_lit 16)), ((Int.negSucc (nat_lit 396616203626220703124)), (nat_lit 15)), ((Int.negSucc (nat_lit 132205401208740234374)), (nat_lit 17)), ((Int.negSucc (nat_lit 661027006043701171874)), (nat_lit 15)), ((Int.negSucc (nat_lit 396616203626220703124)), (nat_lit 16)), ((Int.negSucc (nat_lit 578765867513818359374)), (nat_lit 15)), ((Int.negSucc (nat_lit 4068988459424560546874)), (nat_lit 12)), ((Int.negSucc (nat_lit 20726869011725830078124)), (nat_lit 10)), ((Int.negSucc (nat_lit 12677029027015869140624)), (nat_lit 11)), ((Int.negSucc (nat_lit 30157520964615966796874)), (nat_lit 10)), ((Int.negSucc (nat_lit 4392157217934814453124)), (nat_lit 13)), ((Int.negSucc (nat_lit 396616203626220703124)), (nat_lit 16)), ((Int.negSucc (nat_lit 396616203626220703124)), (nat_lit 17)), ((Int.negSucc (nat_lit 1189848610878662109374)), (nat_lit 16)), ((Int.negSucc (nat_lit 396616203626220703124)), (nat_lit 18)), ((Int.negSucc (nat_lit 1983081018131103515624)), (nat_lit 16)), ((Int.negSucc (nat_lit 18899496577240576171874)), (nat_lit 13)), ((Int.negSucc (nat_lit 24199464216808740234374)), (nat_lit 12)), ((Int.negSucc (nat_lit 3216998096079345703124)), (nat_lit 15)), ((Int.negSucc (nat_lit 64648441191073974609374)), (nat_lit 11)), ((Int.negSucc (nat_lit 39176867224856689453124)), (nat_lit 12)), ((Int.negSucc (nat_lit 92587849313187744140624)), (nat_lit 11)), ((Int.negSucc (nat_lit 26837696445374267578124)), (nat_lit 13)), ((Int.negSucc (nat_lit 396616203626220703124)), (nat_lit 18)), ((Int.negSucc (nat_lit 1189848610878662109374)), (nat_lit 17)), ((Int.negSucc (nat_lit 396616203626220703124)), (nat_lit 19)), ((Int.negSucc (nat_lit 31591215093279638671874)), (nat_lit 13)), ((Int.negSucc (nat_lit 8575723691740283203124)), (nat_lit 15)), ((Int.negSucc (nat_lit 187981391029805419921874)), (nat_lit 10)), ((Int.negSucc (nat_lit 110215236141019775390624)), (nat_lit 11)), ((Int.negSucc (nat_lit 8505214144428955078124)), (nat_lit 15)), ((Int.negSucc (nat_lit 163009259690376708984374)), (nat_lit 11)), ((Int.negSucc (nat_lit 3569545832635986328124)), (nat_lit 16)), ((Int.negSucc (nat_lit 37937074351299169921874)), (nat_lit 13)), ((Int.negSucc (nat_lit 10955420913497607421874)), (nat_lit 15)), ((Int.negSucc (nat_lit 41456675921256298828124)), (nat_lit 13)), ((Int.negSucc (nat_lit 147379643369698974609374)), (nat_lit 11)), ((Int.negSucc (nat_lit 88445413408647216796874)), (nat_lit 12)), ((Int.negSucc (nat_lit 214921913898342041015624)), (nat_lit 11)), ((Int.negSucc (nat_lit 15908716612118408203124)), (nat_lit 15)), ((Int.negSucc (nat_lit 11748653320750048828124)), (nat_lit 15)), ((Int.negSucc (nat_lit 47802535179275830078124)), (nat_lit 13)), ((Int.negSucc (nat_lit 5861106120254150390624)), (nat_lit 16)), ((Int.negSucc (nat_lit 418283199935430908203124)), (nat_lit 10)), ((Int.negSucc (nat_lit 251498741566093505859374)), (nat_lit 11)), ((Int.negSucc (nat_lit 3128861161940185546874)), (nat_lit 17)), ((Int.negSucc (nat_lit 3393271964357666015624)), (nat_lit 17)), ((Int.negSucc (nat_lit 69819141327238037109374)), (nat_lit 13)), ((Int.negSucc (nat_lit 83509745096854248046874)), (nat_lit 13))], [((Int.ofNat (nat_lit 44068467069580078125)), (nat_lit 33)), ((Int.ofNat (nat_lit 132205401208740234375)), (nat_lit 28)), ((Int.negSucc (nat_lit 2937897804638671874)), (nat_lit 32)), ((Int.ofNat (nat_lit 243845517785009765625)), (nat_lit 25)), ((Int.negSucc (nat_lit 132205401208740234374)), (nat_lit 25)), ((Int.negSucc (nat_lit 371434222443603515624)), (nat_lit 22)), ((Int.negSucc (nat_lit 44068467069580078124)), (nat_lit 24)), ((Int.negSucc (nat_lit 55820058288134765624)), (nat_lit 24)), ((Int.negSucc (nat_lit 17207687141455078124)), (nat_lit 24)), ((Int.negSucc (nat_lit 16368287768701171874)), (nat_lit 21)), ((Int.ofNat (nat_lit 477159550535121602231816265)), (nat_lit 4)), ((Int.ofNat (nat_lit 9556981558489599609375)), (nat_lit 16)), ((Int.ofNat (nat_lit 25603779367426025390625)), (nat_lit 17)), ((Int.ofNat (nat_lit 2688176491244384765625)), (nat_lit 21)), ((Int.ofNat (nat_lit 51956722675034912109375)), (nat_lit 17)), ((Int.ofNat (nat_lit 26485148708817626953125)), (nat_lit 18)), ((Int.ofNat (nat_lit 46580369692546142578125)), (nat_lit 17)), ((Int.ofNat (nat_lit 8328940276150634765625)), (nat_lit 19)), ((Int.negSucc (nat_lit 23100690437873876953124)), (nat_lit 16)), ((Int.negSucc (nat_lit 20051152516658935546874)), (nat_lit 18)), ((Int.negSucc (nat_lit 34946294386177001953124)), (nat_lit 18)), ((Int.negSucc (nat_lit 50370257860530029296874)), (nat_lit 18)), ((Int.negSucc (nat_lit 66323042939718017578124)), (nat_lit 18)), ((Int.negSucc (nat_lit 82804649623740966796874)), (nat_lit 18)), ((Int.negSucc (nat_lit 99815077912598876953124)), (nat_lit 18)), ((Int.negSucc (nat_lit 117354327806291748046874)), (nat_lit 18)), ((Int.negSucc (nat_lit 25556773002551806640624)), (nat_lit 11)), ((Int.negSucc (nat_lit 74942835098527880859374)), (nat_lit 12)), ((Int.negSucc (nat_lit 149418544446118212890624)), (nat_lit 12)), ((Int.negSucc (nat_lit 231474030129676318359374)), (nat_lit 12)), ((Int.negSucc (nat_lit 329041616221726611328124)), (nat_lit 12)), ((Int.negSucc (nat_lit 448995983585123583984374)), (nat_lit 12)), ((Int.negSucc (nat_lit 140032380659984033203124)), (nat_lit 7)), ((Int.negSucc (nat_lit 412037229202769091796874)), (nat_lit 8)), ((Int.negSucc (nat_lit 415057388145937646484374)), (nat_lit 9)), ((Int.negSucc (nat_lit 1303542318020374072265624)), (nat_lit 8)), ((Int.negSucc (nat_lit 468127574088930615234374)), (nat_lit 10)), ((Int.negSucc (nat_lit 2563459791539668505859374)), (nat_lit 8)), ((Int.negSucc (nat_lit 3757571292132861328124)), (nat_lit 6)), ((Int.negSucc (nat_lit 11284465467617138671874)), (nat_lit 7)), ((Int.negSucc (nat_lit 22759894292535791015624)), (nat_lit 7)), ((Int.negSucc (nat_lit 34764144722289404296874)), (nat_lit 7)), ((Int.negSucc (nat_lit 47649764493434619140624)), (nat_lit 7)), ((Int.negSucc (nat_lit 61769301342528076171874)), (nat_lit 7)), ((Int.negSucc (nat_lit 77475303006126416015624)), (nat_lit 7)), ((Int.negSucc (nat_lit 518733283473518115234374)), (nat_lit 5)), ((Int.negSucc (nat_lit 384632518481099560546874)), (nat_lit 6)), ((Int.negSucc (nat_lit 522602075182540869140624)), (nat_lit 6)), ((Int.negSucc (nat_lit 666036121800610107421874)), (nat_lit 6)), ((Int.negSucc (nat_lit 814934658335307275390624)), (nat_lit 6)), ((Int.negSucc (nat_lit 969297684786632373046874)), (nat_lit 6)), ((Int.negSucc (nat_lit 33653619352135986328124)), (nat_lit 8)), ((Int.negSucc (nat_lit 67233791259156005859374)), (nat_lit 8)), ((Int.negSucc (nat_lit 101695332507567626953124)), (nat_lit 8)), ((Int.negSucc (nat_lit 138095886307040771484374)), (nat_lit 8)), ((Int.negSucc (nat_lit 177493095867245361328124)), (nat_lit 8)), ((Int.negSucc (nat_lit 221129272259857177734374)), (nat_lit 8)), ((Int.negSucc (nat_lit 1615533634483036962890624)), (nat_lit 6)), ((Int.negSucc (nat_lit 1173087903903198486328124)), (nat_lit 7)), ((Int.negSucc (nat_lit 1563798932942095458984374)), (nat_lit 7)), ((Int.negSucc (nat_lit 1970198336257762939453124)), (nat_lit 7)), ((Int.negSucc (nat_lit 2392286113850200927734374)), (nat_lit 7)), ((Int.negSucc (nat_lit 2830062265719409423828124)), (nat_lit 7)), ((Int.negSucc (nat_lit 132543259456273681640624)), (nat_lit 8)), ((Int.negSucc (nat_lit 197676453785113037109374)), (nat_lit 8)), ((Int.negSucc (nat_lit 264748660665013916015624)), (nat_lit 8)), ((Int.negSucc (nat_lit 336059834377322021484374)), (nat_lit 8)), ((Int.negSucc (nat_lit 424036443236286181640624)), (nat_lit 8)), ((Int.negSucc (nat_lit 3423335472592533544921874)), (nat_lit 6)), ((Int.negSucc (nat_lit 2392286113850200927734374)), (nat_lit 7)), ((Int.negSucc (nat_lit 3110866537886773681640624)), (nat_lit 7)), ((Int.negSucc (nat_lit 3858884697925825927734374)), (nat_lit 7)), ((Int.negSucc (nat_lit 290308371565370361328124)), (nat_lit 8)), ((Int.negSucc (nat_lit 382948683339355224609374)), (nat_lit 8)), ((Int.negSucc (nat_lit 489081500630986376953124)), (nat_lit 8)), ((Int.negSucc (nat_lit 664258273929117333984374)), (nat_lit 8)), ((Int.negSucc (nat_lit 5432910453125868603515624)), (nat_lit 6)), ((Int.negSucc (nat_lit 3648325562267372314453124)), (nat_lit 7)), ((Int.negSucc (nat_lit 4628143859092415771484374)), (nat_lit 7)), ((Int.negSucc (nat_lit 5649033967226307861328124)), (nat_lit 7)), ((Int.negSucc (nat_lit 507237709063653369140624)), (nat_lit 8)), ((Int.negSucc (nat_lit 694224831536431787109374)), (nat_lit 8)), ((Int.negSucc (nat_lit 992407188917920166015624)), (nat_lit 8)), ((Int.negSucc (nat_lit 7611179525601556201171874)), (nat_lit 6)), ((Int.negSucc (nat_lit 4926399244219333740234374)), (nat_lit 7)), ((Int.negSucc (nat_lit 1001044608463557861328124)), (nat_lit 8)), ((Int.negSucc (nat_lit 1409030476593730224609374)), (nat_lit 8)), ((Int.negSucc (nat_lit 9924298107310158837890624)), (nat_lit 6)), ((Int.negSucc (nat_lit 6211700154770706298828124)), (nat_lit 7))], [((Int.ofNat (nat_lit 661027006043701171875)), (nat_lit 29)), ((Int.ofNat (nat_lit 643399619215869140625)), (nat_lit 26)), ((Int.negSucc (nat_lit 149832788036572265624)), (nat_lit 26)), ((Int.ofNat (nat_lit 273224495831396484375)), (nat_lit 25)), ((Int.negSucc (nat_lit 950619789643798828124)), (nat_lit 22)), ((Int.negSucc (nat_lit 711390968408935546874)), (nat_lit 21)), ((Int.ofNat (nat_lit 26441080241748046875)), (nat_lit 24)), ((Int.negSucc (nat_lit 464607552819287109374)), (nat_lit 21)), ((Int.negSucc (nat_lit 307639870114306640624)), (nat_lit 20)), ((Int.negSucc (nat_lit 116816412708251953124)), (nat_lit 19)), ((Int.ofNat (nat_lit 6846041747832274880245797381)), (nat_lit 1)), ((Int.ofNat (nat_lit 233518807001704833984375)), (nat_lit 12)), ((Int.ofNat (nat_lit 603288500489137353515625)), (nat_lit 13)), ((Int.ofNat (nat_lit 960507494555153466796875)), (nat_lit 13)), ((Int.ofNat (nat_lit 1090862020146971337890625)), (nat_lit 13)), ((Int.ofNat (nat_lit 1037186627256222802734375)), (nat_lit 13)), ((Int.ofNat (nat_lit 839142936245529931640625)), (nat_lit 13)), ((Int.ofNat (nat_lit 533219637848505029296875)), (nat_lit 13)), ((Int.negSucc (nat_lit 544765576220735009765624)), (nat_lit 12)), ((Int.negSucc (nat_lit 22518986672555419921874)), (nat_lit 18)), ((Int.negSucc (nat_lit 37061580805516845703124)), (nat_lit 18)), ((Int.negSucc (nat_lit 52132996543313232421874)), (nat_lit 18)), ((Int.negSucc (nat_lit 67733233885944580078124)), (nat_lit 18)), ((Int.negSucc (nat_lit 83862292833410888671874)), (nat_lit 18)), ((Int.negSucc (nat_lit 100520173385712158203124)), (nat_lit 18)), ((Int.negSucc (nat_lit 117706875542848388671874)), (nat_lit 18)), ((Int.ofNat (nat_lit 81877952716220654296875)), (nat_lit 8)), ((Int.ofNat (nat_lit 132954565148923095703125)), (nat_lit 9)), ((Int.negSucc (nat_lit 7623844803037353515624)), (nat_lit 12)), ((Int.negSucc (nat_lit 631457064640012939453124)), (nat_lit 9)), ((Int.negSucc (nat_lit 788693355144274658203124)), (nat_lit 10)), ((Int.negSucc (nat_lit 2875511544757169677734374)), (nat_lit 9)), ((Int.negSucc (nat_lit 718417160858572119140624)), (nat_lit 1)), ((Int.negSucc (nat_lit 6078703199953459130859374)), (nat_lit 2)), ((Int.negSucc (nat_lit 23539987161706829150390624)), (nat_lit 2)), ((Int.negSucc (nat_lit 53899688377442420068359374)), (nat_lit 2)), ((Int.negSucc (nat_lit 96672348613921737744140624)), (nat_lit 2)), ((Int.negSucc (nat_lit 150575046657815166943359374)), (nat_lit 2)), ((Int.ofNat (nat_lit 128277431843938330078125)), (nat_lit 3)), ((Int.ofNat (nat_lit 340846089600764794921875)), (nat_lit 4)), ((Int.ofNat (nat_lit 1114559103839186865234375)), (nat_lit 3)), ((Int.ofNat (nat_lit 315791697122806201171875)), (nat_lit 5)), ((Int.ofNat (nat_lit 1115352336246439306640625)), (nat_lit 3)), ((Int.ofNat (nat_lit 330534068306483056640625)), (nat_lit 4)), ((Int.negSucc (nat_lit 107618134481719189453124)), (nat_lit 3)), ((Int.negSucc (nat_lit 5157786396513930029296874)), (nat_lit 2)), ((Int.negSucc (nat_lit 4115474816387358251953124)), (nat_lit 3)), ((Int.negSucc (nat_lit 5720272113193186376953124)), (nat_lit 3)), ((Int.negSucc (nat_lit 7388633766900176806640624)), (nat_lit 3)), ((Int.negSucc (nat_lit 9120559777508329541015624)), (nat_lit 3)), ((Int.negSucc (nat_lit 10916050145017644580078124)), (nat_lit 3)), ((Int.ofNat (nat_lit 901438121295088330078125)), (nat_lit 5)), ((Int.ofNat (nat_lit 2918046429172728369140625)), (nat_lit 4)), ((Int.ofNat (nat_lit 810657079131753369140625)), (nat_lit 6)), ((Int.ofNat (nat_lit 2738017927500079833984375)), (nat_lit 4)), ((Int.ofNat (nat_lit 685978572098497412109375)), (nat_lit 5)), ((Int.negSucc (nat_lit 881307645537704150390624)), (nat_lit 4)), ((Int.negSucc (nat_lit 15742242311817303369140624)), (nat_lit 3)), ((Int.negSucc (nat_lit 12047428713788387841796874)), (nat_lit 4)), ((Int.negSucc (nat_lit 16404636699439220654296874)), (nat_lit 4)), ((Int.negSucc (nat_lit 20936884636290425537109374)), (nat_lit 4)), ((Int.negSucc (nat_lit 25644172524342002490234374)), (nat_lit 4)), ((Int.negSucc (nat_lit 30526500363593951513671874)), (nat_lit 4)), ((Int.ofNat (nat_lit 1154919943879312939453125)), (nat_lit 6)), ((Int.ofNat (nat_lit 4908301793742759521484375)), (nat_lit 4)), ((Int.ofNat (nat_lit 1850443745945081396484375)), (nat_lit 5)), ((Int.ofNat (nat_lit 927262242997862255859375)), (nat_lit 4)), ((Int.negSucc (nat_lit 26963606351287353515624)), (nat_lit 11)), ((Int.negSucc (nat_lit 32118570687110084912109374)), (nat_lit 3)), ((Int.negSucc (nat_lit 5823568600004282080078124)), (nat_lit 6)), ((Int.negSucc (nat_lit 15422121412429518896484374)), (nat_lit 5)), ((Int.negSucc (nat_lit 604751573595847412109374)), (nat_lit 10)), ((Int.ofNat (nat_lit 2358112486586643896484375)), (nat_lit 5)), ((Int.ofNat (nat_lit 2532764635276803662109375)), (nat_lit 4)), ((Int.negSucc (nat_lit 54311237915609619140624)), (nat_lit 9)), ((Int.negSucc (nat_lit 7992278592423048193359374)), (nat_lit 4)), ((Int.negSucc (nat_lit 48978866522355349658203124)), (nat_lit 3)), ((Int.negSucc (nat_lit 33735195960477388330078124)), (nat_lit 4)), ((Int.negSucc (nat_lit 43391725248179364697265624)), (nat_lit 4)), ((Int.negSucc (nat_lit 53454918349999426025390624)), (nat_lit 4)), ((Int.negSucc (nat_lit 14662208543578857421874)), (nat_lit 10)), ((Int.negSucc (nat_lit 6678685726013005224609374)), (nat_lit 4)), ((Int.negSucc (nat_lit 7145146672647332958984374)), (nat_lit 5)), ((Int.negSucc (nat_lit 66172214204325672802734374)), (nat_lit 3)), ((Int.negSucc (nat_lit 21742473841709177197265624)), (nat_lit 5)), ((Int.negSucc (nat_lit 6789778554198239208984374)), (nat_lit 5)), ((Int.negSucc (nat_lit 21991636954520582958984374)), (nat_lit 4)), ((Int.negSucc (nat_lit 83648904502166568017578124)), (nat_lit 3)), ((Int.negSucc (nat_lit 52702704871895349755859374)), (nat_lit 4))], [((Int.ofNat (nat_lit 79323240725244140625)), (nat_lit 32)), ((Int.ofNat (nat_lit 44068467069580078125)), (nat_lit 30)), ((Int.negSucc (nat_lit 127169004972216796874)), (nat_lit 26)), ((Int.ofNat (nat_lit 280779090186181640625)), (nat_lit 25)), ((Int.negSucc (nat_lit 225378731584423828124)), (nat_lit 24)), ((Int.negSucc (nat_lit 21964283587060546874)), (nat_lit 26)), ((Int.ofNat (nat_lit 76805042606982421875)), (nat_lit 24)), ((Int.negSucc (nat_lit 117096212499169921874)), (nat_lit 23)), ((Int.negSucc (nat_lit 20845084423388671874)), (nat_lit 24)), ((Int.negSucc (nat_lit 37465192003916015624)), (nat_lit 21)), ((Int.ofNat (nat_lit 1073277475179471906012704441)), (nat_lit 4)), ((Int.ofNat (nat_lit 615831645316198974609375)), (nat_lit 11)), ((Int.ofNat (nat_lit 1532251786315885400390625)), (nat_lit 12)), ((Int.ofNat (nat_lit 1156330134825539501953125)), (nat_lit 13)), ((Int.ofNat (nat_lit 2480693334587387841796875)), (nat_lit 12)), ((Int.ofNat (nat_lit 556152868111514501953125)), (nat_lit 14)), ((Int.ofNat (nat_lit 1691427089371208642578125)), (nat_lit 12)), ((Int.ofNat (nat_lit 495038717979420849609375)), (nat_lit 13)), ((Int.negSucc (nat_lit 1305344508473676708984374)), (nat_lit 11)), ((Int.negSucc (nat_lit 23999687166093310546874)), (nat_lit 18)), ((Int.negSucc (nat_lit 38330752657120751953124)), (nat_lit 18)), ((Int.negSucc (nat_lit 53190639752983154296874)), (nat_lit 18)), ((Int.negSucc (nat_lit 68579348453680517578124)), (nat_lit 18)), ((Int.negSucc (nat_lit 84496878759212841796874)), (nat_lit 18)), ((Int.negSucc (nat_lit 100943230669580126953124)), (nat_lit 18)), ((Int.negSucc (nat_lit 117918404184782373046874)), (nat_lit 18)), ((Int.ofNat (nat_lit 5539882669790253662109375)), (nat_lit 4)), ((Int.ofNat (nat_lit 12071065360725765087890625)), (nat_lit 5)), ((Int.ofNat (nat_lit 12543320681230213037109375)), (nat_lit 5)), ((Int.ofNat (nat_lit 2311415860080971337890625)), (nat_lit 5)), ((Int.negSucc (nat_lit 16413117151302153369140624)), (nat_lit 5)), ((Int.negSucc (nat_lit 41518164863208327099609374)), (nat_lit 5)), ((Int.ofNat (nat_lit 11069884629663925634765625)), (nat_lit 0)), ((Int.ofNat (nat_lit 16022077077709136865234375)), (nat_lit 1)), ((Int.negSucc (nat_lit 5708558294946405615234374)), (nat_lit 2)), ((Int.negSucc (nat_lit 78196195555735239404296874)), (nat_lit 1)), ((Int.negSucc (nat_lit 43869505495355278857421874)), (nat_lit 3)), ((Int.negSucc (nat_lit 295337146475288879736328124)), (nat_lit 1)), ((Int.ofNat (nat_lit 1464578569485092724609375)), (nat_lit 1)), ((Int.ofNat (nat_lit 3766667443435709033203125)), (nat_lit 2)), ((Int.ofNat (nat_lit 5901852664306056884765625)), (nat_lit 2)), ((Int.ofNat (nat_lit 6452723611864517431640625)), (nat_lit 2)), ((Int.ofNat (nat_lit 5646232891519428076171875)), (nat_lit 2)), ((Int.ofNat (nat_lit 3720438362380660400390625)), (nat_lit 2)), ((Int.ofNat (nat_lit 922387850840280322265625)), (nat_lit 2)), ((Int.negSucc (nat_lit 25114250187129570263671874)), (nat_lit 0)), ((Int.negSucc (nat_lit 20527858752337411083984374)), (nat_lit 1)), ((Int.negSucc (nat_lit 28829040930630446923828124)), (nat_lit 1)), ((Int.negSucc (nat_lit 37459044382809861474609374)), (nat_lit 1)), ((Int.negSucc (nat_lit 46417869108875654736328124)), (nat_lit 1)), ((Int.negSucc (nat_lit 55705515108827826708984374)), (nat_lit 1)), ((Int.ofNat (nat_lit 9624450381573126708984375)), (nat_lit 3)), ((Int.ofNat (nat_lit 14898106208402946826171875)), (nat_lit 3)), ((Int.ofNat (nat_lit 15968793684325464404296875)), (nat_lit 3)), ((Int.ofNat (nat_lit 13471891967549885009765625)), (nat_lit 3)), ((Int.ofNat (nat_lit 8078211263809356591796875)), (nat_lit 3)), ((Int.ofNat (nat_lit 487627101317794775390625)), (nat_lit 3)), ((Int.negSucc (nat_lit 73931871867276071923828124)), (nat_lit 1)), ((Int.negSucc (nat_lit 57750242456293349853515624)), (nat_lit 2)), ((Int.negSucc (nat_lit 79406914992618054638671874)), (nat_lit 2)), ((Int.negSucc (nat_lit 101933992635727449462890624)), (nat_lit 2)), ((Int.negSucc (nat_lit 125331475385621534326171874)), (nat_lit 2)), ((Int.negSucc (nat_lit 149599363242300309228515624)), (nat_lit 2)), ((Int.ofNat (nat_lit 22529460278228956787109375)), (nat_lit 3)), ((Int.ofNat (nat_lit 23201627792747847802734375)), (nat_lit 3)), ((Int.ofNat (nat_lit 18060300758834562744140625)), (nat_lit 3)), ((Int.ofNat (nat_lit 8327830450279958642578125)), (nat_lit 3)), ((Int.negSucc (nat_lit 4714299530912085791015624)), (nat_lit 3)), ((Int.negSucc (nat_lit 144313221349800774755859374)), (nat_lit 1)), ((Int.negSucc (nat_lit 106237666247582156396484374)), (nat_lit 2)), ((Int.negSucc (nat_lit 141782040241440671337890624)), (nat_lit 2)), ((Int.negSucc (nat_lit 178788041896289362646484374)), (nat_lit 2)), ((Int.ofNat (nat_lit 22168028338711088818359375)), (nat_lit 3)), ((Int.ofNat (nat_lit 14387544337923292529296875)), (nat_lit 3)), ((Int.ofNat (nat_lit 1499142797256771240234375)), (nat_lit 3)), ((Int.negSucc (nat_lit 14840085804559033154296874)), (nat_lit 3)), ((Int.negSucc (nat_lit 211745392059716575048828124)), (nat_lit 1)), ((Int.negSucc (nat_lit 147132093162782315478515624)), (nat_lit 2)), ((Int.negSucc (nat_lit 190215136426526099560546874)), (nat_lit 2)), ((Int.negSucc (nat_lit 235120463685757503369140624)), (nat_lit 2)), ((Int.ofNat (nat_lit 4205757535123068310546875)), (nat_lit 3)), ((Int.negSucc (nat_lit 10641823965934761767578124)), (nat_lit 3)), ((Int.negSucc (nat_lit 28531985047207194287109374)), (nat_lit 3)), ((Int.negSucc (nat_lit 277593883082246289990234374)), (nat_lit 1)), ((Int.negSucc (nat_lit 183021047314351290966796874)), (nat_lit 2)), ((Int.negSucc (nat_lit 26463393575574277587890624)), (nat_lit 3)), ((Int.negSucc (nat_lit 44742006582373735400390624)), (nat_lit 3)), ((Int.negSucc (nat_lit 343425064010911073876953124)), (nat_lit 1)), ((Int.negSucc (nat_lit 216218123223442036962890624)), (nat_lit 2))]]

noncomputable def nDen : Nat := (nat_lit 1)

noncomputable def nTab : List (List Nat × List Nat × (Int × Nat)) := []

end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomRawData

section Src_Distinct67_WPF_MomRaw

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.Raw

open B16

def letterOf (i : ℕ) : Letter := L16 ⟨i % 24, Nat.mod_lt _ (by norm_num)⟩

def wkern (w : List ℕ) : Kern := (w.map fun i => (letterOf i).kern).prod

def tap (t : ℕ) : Polynomial ℝ := Polynomial.X ^ (t + 1)

def ev (x : ℤ × ℕ) (D : ℕ) : ℝ := (x.1 : ℝ) * 2 ^ x.2 / D

def word (i : ℕ) : List ℕ := rawW.getD i []

def oVal (i j : ℕ) : ℝ := ev ((oTab.getD i []).getD (j - i) (0, 0)) oDen

def lVal (t i : ℕ) : ℝ := ev ((lTab.getD t []).getD i (0, 0)) lDen

def isJ (w : List ℕ) : Bool := w.all fun i => decide (i % 24 < 4 ∨ 8 ≤ i % 24)

def PairSlice (P : List ℕ → List ℕ → Prop) : Prop :=
  ∀ i j, i ≤ j → j < 89 → P (word i) (word j) → oVal i j = pairing (wkern (word i)) (wkern (word j))

def DetSlice (P : List ℕ → Prop) : Prop :=
  ∀ t, t < 4 → ∀ i, i < 89 → P (word i) → lVal t i = Delta (tap t) (1 / 2) 1 (wkern (word i))

def NormOK : Prop := ∀ x ∈ nTab, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1)

structure RawOK : Prop where
  pair : PairSlice fun _ _ => True
  det : DetSlice fun _ => True
  norm : NormOK

theorem RawOK.of_slices (hJJ : PairSlice fun a b => isJ a = true ∧ isJ b = true)
    (hAJ : PairSlice fun a b => isJ a ≠ isJ b) (hAA : PairSlice fun a b => isJ a = false ∧ isJ b = false)
    (hdJ : DetSlice fun a => isJ a = true) (hdA : DetSlice fun a => isJ a = false) (hn : NormOK) : RawOK where
  pair i j hij hj _ := by
    cases ha : isJ (word i) <;> cases hb : isJ (word j)
    · exact hAA i j hij hj ⟨ha, hb⟩
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hJJ i j hij hj ⟨ha, hb⟩
  det t ht i hi _ := by
    cases ha : isJ (word i)
    · exact hdA t ht i hi ha
    · exact hdJ t ht i hi ha
  norm := hn

theorem letterOf_regular (i : ℕ) : (letterOf i).Regular := L16_regular _

theorem wkern_regular (w : List ℕ) : (wkern w).Regular := by
  induction w with
  | nil => exact Kern.regular_one
  | cons i w ih =>
    simp only [wkern, List.map_cons, List.prod_cons] at ih ⊢
    exact (Letter.kern_regular (letterOf_regular i)).mul ih

theorem wkern_nil : wkern [] = 1 := rfl

theorem wkern_cons (i : ℕ) (w : List ℕ) : wkern (i :: w) = (letterOf i).kern * wkern w := rfl

end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomRaw

section Src_Distinct67_WPF_MomJ

namespace Distinct67.WPF.Mom

def ieq (a b : Int) : Bool :=
  Int.casesOn (motive := fun _ => Bool) a
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun n => Nat.beq m n) (fun _ => false))
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun _ => false) (fun n => Nat.beq m n))

noncomputable def tl {α : Type} (l : List α) : List α := List.casesOn (motive := fun _ => List α) l [] (fun _ t => t)

noncomputable def lgetI (l : List Int) : Nat → Int :=
  List.rec (motive := fun _ => Nat → Int) (fun _ => 0)
    (fun a _ ih k => Nat.casesOn (motive := fun _ => Int) k a (fun k' => ih k')) l

noncomputable def lgetL (l : List (List Int)) : Nat → List Int :=
  List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List Int) k a (fun k' => ih k')) l

noncomputable def rapp (pre : List Nat) (l : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) (fun acc => acc) (fun a _ ih acc => ih (a :: acc)) pre) l

noncomputable def len (l : List Nat) : Nat := List.rec (motive := fun _ => Nat) 0 (fun _ _ ih => Nat.succ ih) l

section
variable (wts : List Nat)

noncomputable def mrow (c : Nat) : List Int :=
  (List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun w _ ih pw => Int.ofNat (Nat.mul pw w) :: ih (Nat.mul pw c)) wts) (Nat.mul c c)

end

noncomputable def dot (q : List Int) : List Int → Int :=
  List.rec (motive := fun _ => List Int → Int) (fun _ => 0)
    (fun a _ ih m => List.casesOn (motive := fun _ => Int) m 0 (fun b m' => Int.add (Int.mul a b) (ih m'))) q

noncomputable def ipq (p q : List Int) : List Int → Int :=
  List.rec (motive := fun _ => List Int → Int) (fun _ => 0)
    (fun a _ ih m => Int.add (Int.mul a (dot q m)) (ih (tl m))) p

noncomputable def oneP (wts : List Nat) (f g : List (Nat × List Int)) : Int :=
  List.rec (motive := fun _ => Int) 0
    (fun x _ ih => Int.add (List.rec (motive := fun _ => Int) 0
      (fun y _ ih2 => Int.add (ipq x.2 y.2 (mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1))) ih2) g) ih) f

noncomputable def meanP (wts : List Nat) (f : List (Nat × List Int)) : Int :=
  List.rec (motive := fun _ => Int) 0 (fun x _ ih => Int.add (dot x.2 (mrow wts x.1)) ih) f

noncomputable def rowOK (wts : List Nat) (f : List (Nat × List Int)) :
    List (List (Nat × List Int)) → List Int → Bool :=
  List.rec (motive := fun _ => List Int → Bool) (fun r => List.casesOn (motive := fun _ => Bool) r true (fun _ _ => false))
    (fun g _ ih r => List.casesOn (motive := fun _ => Bool) r false (fun x r' => ieq (oneP wts f g) x && ih r'))

noncomputable def picks (F : Nat → List Nat → Int) (C : List Nat) : Int :=
  (List.rec (motive := fun _ => List Nat → Int) (fun _ => 0)
    (fun c C' ih pre => Int.add (F c (rapp pre C')) (ih (c :: pre))) C) []

noncomputable def perm (TI : List (List Int)) (A : List Nat) : List Nat → Int :=
  List.rec (motive := fun _ => List Nat → Int)
    (fun C => List.casesOn (motive := fun _ => Int) C 1 (fun _ _ => 0))
    (fun a _ ih C => let row := lgetL TI a; picks (fun c C' => Int.mul (lgetI row c) (ih C')) C) A

noncomputable def pairN (TI : List (List Int)) (TJ : List Int) (A C : List Nat) : Int :=
  let r := len A
  let s := len C
  cond (Nat.beq r s) (perm TI A C)
    (cond (Nat.beq r (Nat.succ s)) (Int.neg (picks (fun a A' => Int.mul (lgetI TJ a) (perm TI A' C)) A))
      (cond (Nat.beq s (Nat.succ r)) (Int.neg (picks (fun c C' => Int.mul (lgetI TJ c) (perm TI A C')) C)) 0))

end Distinct67.WPF.Mom
end Src_Distinct67_WPF_MomJ

section Src_Distinct67_WPF_MomJData

namespace Distinct67.WPF.Mom

noncomputable def wts : List Nat := [(nat_lit 1549522252122998353200), (nat_lit 1033014834748665568800), (nat_lit 774761126061499176600), (nat_lit 619808900849199341280), (nat_lit 516507417374332784400), (nat_lit 442720643463713815200), (nat_lit 387380563030749588300), (nat_lit 344338278249555189600), (nat_lit 309904450424599670640), (nat_lit 281731318567817882400), (nat_lit 258253708687166392200), (nat_lit 238388038788153592800), (nat_lit 221360321731856907600), (nat_lit 206602966949733113760), (nat_lit 193690281515374794150), (nat_lit 182296735543882159200), (nat_lit 172169139124777594800), (nat_lit 163107605486631405600), (nat_lit 154952225212299835320), (nat_lit 147573547821237938400), (nat_lit 140865659283908941200), (nat_lit 134741065401999856800), (nat_lit 129126854343583196100), (nat_lit 123961780169839868256), (nat_lit 119194019394076796400), (nat_lit 114779426083185063200), (nat_lit 110680160865928453800), (nat_lit 106863603594689541600), (nat_lit 103301483474866556880), (nat_lit 99969177556322474400), (nat_lit 96845140757687397075), (nat_lit 93910439522605960800), (nat_lit 91148367771941079600), (nat_lit 88544128692742763040), (nat_lit 86084569562388797400), (nat_lit 83757959574216127200), (nat_lit 81553802743315702800), (nat_lit 79462679596051197600), (nat_lit 77476112606149917660), (nat_lit 75586451323073090400), (nat_lit 73786773910618969200), (nat_lit 72070802424325504800), (nat_lit 70432829641954470600), (nat_lit 68867655649911037920), (nat_lit 67370532700999928400), (nat_lit 65937117111616951200), (nat_lit 64563427171791598050), (nat_lit 63245806209101973600), (nat_lit 61980890084919934128), (nat_lit 60765578514627386400), (nat_lit 59597009697038398200)]

noncomputable def pfs : List (List (Nat × List Int)) := [[((nat_lit 8), [(Int.ofNat (nat_lit 1))])], [((nat_lit 8), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 8), [(Int.ofNat (nat_lit 192)), (Int.ofNat (nat_lit 8)), (Int.negSucc (nat_lit 0))])], [((nat_lit 8), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 1), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))])], [((nat_lit 1), [(Int.negSucc (nat_lit 1)), (Int.ofNat (nat_lit 2))]), ((nat_lit 2), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 0))])], [((nat_lit 1), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))]), ((nat_lit 2), [(Int.negSucc (nat_lit 3)), (Int.ofNat (nat_lit 2))]), ((nat_lit 3), [(Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 0))])], [((nat_lit 2), [(Int.ofNat (nat_lit 2)), (Int.negSucc (nat_lit 0))]), ((nat_lit 3), [(Int.negSucc (nat_lit 5)), (Int.ofNat (nat_lit 2))]), ((nat_lit 4), [(Int.ofNat (nat_lit 4)), (Int.negSucc (nat_lit 0))])], [((nat_lit 3), [(Int.ofNat (nat_lit 3)), (Int.negSucc (nat_lit 0))]), ((nat_lit 4), [(Int.negSucc (nat_lit 7)), (Int.ofNat (nat_lit 2))]), ((nat_lit 5), [(Int.ofNat (nat_lit 5)), (Int.negSucc (nat_lit 0))])], [((nat_lit 4), [(Int.ofNat (nat_lit 4)), (Int.negSucc (nat_lit 0))]), ((nat_lit 5), [(Int.negSucc (nat_lit 9)), (Int.ofNat (nat_lit 2))]), ((nat_lit 6), [(Int.ofNat (nat_lit 6)), (Int.negSucc (nat_lit 0))])], [((nat_lit 5), [(Int.ofNat (nat_lit 5)), (Int.negSucc (nat_lit 0))]), ((nat_lit 6), [(Int.negSucc (nat_lit 11)), (Int.ofNat (nat_lit 2))]), ((nat_lit 7), [(Int.ofNat (nat_lit 7)), (Int.negSucc (nat_lit 0))])], [((nat_lit 7), [(Int.ofNat (nat_lit 7)), (Int.negSucc (nat_lit 0))]), ((nat_lit 8), [(Int.negSucc (nat_lit 15)), (Int.ofNat (nat_lit 2))]), ((nat_lit 9), [(Int.ofNat (nat_lit 9)), (Int.negSucc (nat_lit 0))])], [((nat_lit 8), [(Int.ofNat (nat_lit 8)), (Int.negSucc (nat_lit 0))]), ((nat_lit 9), [(Int.negSucc (nat_lit 17)), (Int.ofNat (nat_lit 2))]), ((nat_lit 10), [(Int.ofNat (nat_lit 10)), (Int.negSucc (nat_lit 0))])], [((nat_lit 9), [(Int.ofNat (nat_lit 9)), (Int.negSucc (nat_lit 0))]), ((nat_lit 10), [(Int.negSucc (nat_lit 19)), (Int.ofNat (nat_lit 2))]), ((nat_lit 11), [(Int.ofNat (nat_lit 11)), (Int.negSucc (nat_lit 0))])], [((nat_lit 10), [(Int.ofNat (nat_lit 10)), (Int.negSucc (nat_lit 0))]), ((nat_lit 11), [(Int.negSucc (nat_lit 21)), (Int.ofNat (nat_lit 2))]), ((nat_lit 12), [(Int.ofNat (nat_lit 12)), (Int.negSucc (nat_lit 0))])], [((nat_lit 11), [(Int.ofNat (nat_lit 11)), (Int.negSucc (nat_lit 0))]), ((nat_lit 12), [(Int.negSucc (nat_lit 23)), (Int.ofNat (nat_lit 2))]), ((nat_lit 13), [(Int.ofNat (nat_lit 13)), (Int.negSucc (nat_lit 0))])], [((nat_lit 12), [(Int.ofNat (nat_lit 12)), (Int.negSucc (nat_lit 0))]), ((nat_lit 13), [(Int.negSucc (nat_lit 25)), (Int.ofNat (nat_lit 2))]), ((nat_lit 14), [(Int.ofNat (nat_lit 14)), (Int.negSucc (nat_lit 0))])], [((nat_lit 13), [(Int.ofNat (nat_lit 13)), (Int.negSucc (nat_lit 0))]), ((nat_lit 14), [(Int.negSucc (nat_lit 27)), (Int.ofNat (nat_lit 2))]), ((nat_lit 15), [(Int.ofNat (nat_lit 15)), (Int.negSucc (nat_lit 0))])], [((nat_lit 14), [(Int.ofNat (nat_lit 14)), (Int.negSucc (nat_lit 0))]), ((nat_lit 15), [(Int.negSucc (nat_lit 29)), (Int.ofNat (nat_lit 2))]), ((nat_lit 16), [(Int.ofNat (nat_lit 16)), (Int.negSucc (nat_lit 0))])], [((nat_lit 16), [(Int.ofNat (nat_lit 868256638229163333156628605069341828841472)), (Int.negSucc (nat_lit 40806580032769181883367942175552868188159)), (Int.ofNat (nat_lit 1110908844169037009435024544489610936320)), (Int.negSucc (nat_lit 4793742869757735601770227821044144537599)), (Int.ofNat (nat_lit 4107719452882631672100002236939527782400)), (Int.negSucc (nat_lit 2044813629979925513528551797986785492991)), (Int.ofNat (nat_lit 632512034599773832807571983477852078080)), (Int.negSucc (nat_lit 127418803316865336729595063999439831039)), (Int.ofNat (nat_lit 17165094641021827746003017882035814400)), (Int.negSucc (nat_lit 1559212908393791108591410934185983999)), (Int.ofNat (nat_lit 94483251847329898958345268960952320)), (Int.negSucc (nat_lit 3685718583702648821620785052385279)), (Int.ofNat (nat_lit 86104872235519613903831040000000)), (Int.negSucc (nat_lit 1051458638216879976656928767999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 622818009661209367302635520)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2232266139424165095014399)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6425012408818139136000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 12626638111039180799)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 14908450336416000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 7953554892464))])]]

noncomputable def tblI : List (List Int) := [[(Int.ofNat (nat_lit 99169424135871894604800)), (Int.ofNat (nat_lit 528903595391316771225600)), (Int.ofNat (nat_lit 20098336624870037306572800)), (Int.ofNat (nat_lit 20309898063026564015063040)), (Int.ofNat (nat_lit 516507417374332784400)), (Int.ofNat (nat_lit 3099044504245996706400)), (Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 9297133512737990119200)), (Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 15495222521229983532000)), (Int.ofNat (nat_lit 18594267025475980238400)), (Int.ofNat (nat_lit 11879670599609654041200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 58928239121002880942279868017676719955930906478908410379947212800))], [(Int.ofNat (nat_lit 528903595391316771225600)), (Int.ofNat (nat_lit 3173421572347900627353600)), (Int.ofNat (nat_lit 106626964830889461079080960)), (Int.ofNat (nat_lit 135399320420177093433753600)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 3615551921620329490800)), (Int.ofNat (nat_lit 12912685434358319610000)), (Int.ofNat (nat_lit 28407907955588303142000)), (Int.ofNat (nat_lit 50101219485310280086800)), (Int.ofNat (nat_lit 77992620023524250444400)), (Int.ofNat (nat_lit 112082109570230214214800)), (Int.ofNat (nat_lit 91163559166569736446600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 293743489714923824448458767988562384809950983088005777469734912000))], [(Int.ofNat (nat_lit 20098336624870037306572800)), (Int.ofNat (nat_lit 106626964830889461079080960)), (Int.ofNat (nat_lit 4075519544647330512355983360)), (Int.ofNat (nat_lit 4054242508581302683387822080)), (Int.ofNat (nat_lit 101080501580156925907080)), (Int.ofNat (nat_lit 619292393431825008495600)), (Int.ofNat (nat_lit 1265443172567115321780000)), (Int.ofNat (nat_lit 1923990129719389621890000)), (Int.ofNat (nat_lit 2576338997863171928587200)), (Int.ofNat (nat_lit 3203895509972986261633200)), (Int.ofNat (nat_lit 3788065399023356640789600)), (Int.ofNat (nat_lit 2309976122723228511672120)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 11978194200138016308479201831678018721520179987366780567580940697600))], [(Int.ofNat (nat_lit 20309898063026564015063040)), (Int.ofNat (nat_lit 135399320420177093433753600)), (Int.ofNat (nat_lit 4054242508581302683387822080)), (Int.ofNat (nat_lit 6499167380168500484820172800)), (Int.ofNat (nat_lit 103301483474866556880)), (Int.ofNat (nat_lit 6404691975441726526560)), (Int.ofNat (nat_lit 62187493051869667241760)), (Int.ofNat (nat_lit 279120608349089436689760)), (Int.ofNat (nat_lit 843146708121860837254560)), (Int.ofNat (nat_lit 2014585530726847592273760)), (Int.ofNat (nat_lit 4128133882622617346038560)), (Int.ofNat (nat_lit 5383350208325720878687440)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 10456305492955515646822897957917257602402448618555052291287427317760))], [(Int.ofNat (nat_lit 516507417374332784400)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 101080501580156925907080)), (Int.ofNat (nat_lit 103301483474866556880)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 437812701510275590026980405347223935190715522992943768210741000))], [(Int.ofNat (nat_lit 3099044504245996706400)), (Int.ofNat (nat_lit 3615551921620329490800)), (Int.ofNat (nat_lit 619292393431825008495600)), (Int.ofNat (nat_lit 6404691975441726526560)), (Int.ofNat (nat_lit 258253708687166392200)), (Int.ofNat (nat_lit 2066029669497331137600)), (Int.ofNat (nat_lit 774761126061499176600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2537391218072004673533841818807882018020802001901198416196194800))], [(Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 12912685434358319610000)), (Int.ofNat (nat_lit 1265443172567115321780000)), (Int.ofNat (nat_lit 62187493051869667241760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 774761126061499176600)), (Int.ofNat (nat_lit 4132059338994662275200)), (Int.ofNat (nat_lit 1291268543435831961000)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4813575302790846371656650448371137674334486736115628201507878800))], [(Int.ofNat (nat_lit 9297133512737990119200)), (Int.ofNat (nat_lit 28407907955588303142000)), (Int.ofNat (nat_lit 1923990129719389621890000)), (Int.ofNat (nat_lit 279120608349089436689760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1291268543435831961000)), (Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 1807775960810164745400)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6771632698758678548818617838638625575178573741211118782141775600))], [(Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 50101219485310280086800)), (Int.ofNat (nat_lit 2576338997863171928587200)), (Int.ofNat (nat_lit 843146708121860837254560)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1807775960810164745400)), (Int.ofNat (nat_lit 8264118677989324550400)), (Int.ofNat (nat_lit 2324283378184497529800)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 8372309884574591605480775823096667440557223714997183035737053200))], [(Int.ofNat (nat_lit 15495222521229983532000)), (Int.ofNat (nat_lit 77992620023524250444400)), (Int.ofNat (nat_lit 3203895509972986261633200)), (Int.ofNat (nat_lit 2014585530726847592273760)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2324283378184497529800)), (Int.ofNat (nat_lit 10330148347486655688000)), (Int.ofNat (nat_lit 2840790795558830314200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 9583041382512374259976345634254563579645481025059350250077327600))], [(Int.ofNat (nat_lit 18594267025475980238400)), (Int.ofNat (nat_lit 112082109570230214214800)), (Int.ofNat (nat_lit 3788065399023356640789600)), (Int.ofNat (nat_lit 4128133882622617346038560)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 2840790795558830314200)), (Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 10370342909401403736398651354863516603812049000570653724992166800))], [(Int.ofNat (nat_lit 11879670599609654041200)), (Int.ofNat (nat_lit 91163559166569736446600)), (Int.ofNat (nat_lit 2309976122723228511672120)), (Int.ofNat (nat_lit 5383350208325720878687440)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 16528237355978649100800)), (Int.ofNat (nat_lit 4390313047681828667400)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 10569266867023197874999104457957646203641453631538120404481283600))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4390313047681828667400)), (Int.ofNat (nat_lit 18594267025475980238400)), (Int.ofNat (nat_lit 4906820465056161451800)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 10038985061065058877294873692554343983633213907155881873099529200))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 4906820465056161451800)), (Int.ofNat (nat_lit 20660296694973311376000)), (Int.ofNat (nat_lit 5423327882430494236200)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 9199925426491266210114778073289434244915171993041403627785331600))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 5423327882430494236200)), (Int.ofNat (nat_lit 22726326364470642513600)), (Int.ofNat (nat_lit 5939835299804827020600)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 8117382980696720595380349324899662876307947349371362295205698800))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 5939835299804827020600)), (Int.ofNat (nat_lit 24792356033967973651200)), (Int.ofNat (nat_lit 6456342717179159805000)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6818200374844410538800691915312213410677195500311275890425718800))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6456342717179159805000)), (Int.ofNat (nat_lit 26858385703465304788800)), (Int.ofNat (nat_lit 6972850134553492589400)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 5331140034116708629141599664243335633814671809236780892991951600))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6972850134553492589400)), (Int.ofNat (nat_lit 28924415372962635926400)), (Int.ofNat (nat_lit 7489357551927825373800)), (Int.ofNat (nat_lit 3693579759995768566518337967129568500346239362134386468641165200))], [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 7489357551927825373800)), (Int.ofNat (nat_lit 30990445042459967064000)), (Int.ofNat (nat_lit 1912300122049156368041035752918629316515523922952872758686895600))], [(Int.ofNat (nat_lit 58928239121002880942279868017676719955930906478908410379947212800)), (Int.ofNat (nat_lit 293743489714923824448458767988562384809950983088005777469734912000)), (Int.ofNat (nat_lit 11978194200138016308479201831678018721520179987366780567580940697600)), (Int.ofNat (nat_lit 10456305492955515646822897957917257602402448618555052291287427317760)), (Int.ofNat (nat_lit 437812701510275590026980405347223935190715522992943768210741000)), (Int.ofNat (nat_lit 2537391218072004673533841818807882018020802001901198416196194800)), (Int.ofNat (nat_lit 4813575302790846371656650448371137674334486736115628201507878800)), (Int.ofNat (nat_lit 6771632698758678548818617838638625575178573741211118782141775600)), (Int.ofNat (nat_lit 8372309884574591605480775823096667440557223714997183035737053200)), (Int.ofNat (nat_lit 9583041382512374259976345634254563579645481025059350250077327600)), (Int.ofNat (nat_lit 10370342909401403736398651354863516603812049000570653724992166800)), (Int.ofNat (nat_lit 10569266867023197874999104457957646203641453631538120404481283600)), (Int.ofNat (nat_lit 10038985061065058877294873692554343983633213907155881873099529200)), (Int.ofNat (nat_lit 9199925426491266210114778073289434244915171993041403627785331600)), (Int.ofNat (nat_lit 8117382980696720595380349324899662876307947349371362295205698800)), (Int.ofNat (nat_lit 6818200374844410538800691915312213410677195500311275890425718800)), (Int.ofNat (nat_lit 5331140034116708629141599664243335633814671809236780892991951600)), (Int.ofNat (nat_lit 3693579759995768566518337967129568500346239362134386468641165200)), (Int.ofNat (nat_lit 1912300122049156368041035752918629316515523922952872758686895600)), (Int.ofNat (nat_lit 49088942704635026524468028374921267828073698680605089052043800420045841557892548920052748979820430360576000))]]

noncomputable def tblJ : List Int := [(Int.ofNat (nat_lit 99169424135871894604800)), (Int.ofNat (nat_lit 528903595391316771225600)), (Int.ofNat (nat_lit 20098336624870037306572800)), (Int.ofNat (nat_lit 20309898063026564015063040)), (Int.ofNat (nat_lit 516507417374332784400)), (Int.ofNat (nat_lit 3099044504245996706400)), (Int.ofNat (nat_lit 6198089008491993412800)), (Int.ofNat (nat_lit 9297133512737990119200)), (Int.ofNat (nat_lit 12396178016983986825600)), (Int.ofNat (nat_lit 15495222521229983532000)), (Int.ofNat (nat_lit 18594267025475980238400)), (Int.ofNat (nat_lit 24792356033967973651200)), (Int.ofNat (nat_lit 27891400538213970357600)), (Int.ofNat (nat_lit 30990445042459967064000)), (Int.ofNat (nat_lit 34089489546705963770400)), (Int.ofNat (nat_lit 37188534050951960476800)), (Int.ofNat (nat_lit 40287578555197957183200)), (Int.ofNat (nat_lit 43386623059443953889600)), (Int.ofNat (nat_lit 46485667563689950596000)), (Int.ofNat (nat_lit 109593312960105636506737488195081587084258109547123283765231616000))]

noncomputable def wordsJ : List (List Nat) := [[], [(nat_lit 0)], [(nat_lit 0), (nat_lit 0)], [(nat_lit 1)], [(nat_lit 0), (nat_lit 1)], [(nat_lit 1), (nat_lit 1)], [(nat_lit 2)], [(nat_lit 0), (nat_lit 2)], [(nat_lit 1), (nat_lit 2)], [(nat_lit 2), (nat_lit 2)], [(nat_lit 3)], [(nat_lit 0), (nat_lit 3)], [(nat_lit 1), (nat_lit 3)], [(nat_lit 2), (nat_lit 3)], [(nat_lit 3), (nat_lit 3)], [(nat_lit 19)], [(nat_lit 4)], [(nat_lit 5)], [(nat_lit 6)], [(nat_lit 7)], [(nat_lit 8)], [(nat_lit 9)], [(nat_lit 10)], [(nat_lit 11)], [(nat_lit 12)], [(nat_lit 13)], [(nat_lit 14)], [(nat_lit 15)], [(nat_lit 16)], [(nat_lit 17)], [(nat_lit 18)], [(nat_lit 0), (nat_lit 4)], [(nat_lit 1), (nat_lit 4)], [(nat_lit 2), (nat_lit 4)], [(nat_lit 3), (nat_lit 4)], [(nat_lit 4), (nat_lit 4)], [(nat_lit 4), (nat_lit 5)], [(nat_lit 4), (nat_lit 6)], [(nat_lit 4), (nat_lit 7)], [(nat_lit 4), (nat_lit 8)], [(nat_lit 4), (nat_lit 9)], [(nat_lit 4), (nat_lit 10)], [(nat_lit 4), (nat_lit 11)], [(nat_lit 4), (nat_lit 12)], [(nat_lit 4), (nat_lit 13)], [(nat_lit 4), (nat_lit 14)], [(nat_lit 4), (nat_lit 15)], [(nat_lit 4), (nat_lit 16)], [(nat_lit 4), (nat_lit 17)], [(nat_lit 0), (nat_lit 5)], [(nat_lit 0), (nat_lit 6)], [(nat_lit 0), (nat_lit 7)], [(nat_lit 0), (nat_lit 8)], [(nat_lit 1), (nat_lit 8)], [(nat_lit 0), (nat_lit 9)], [(nat_lit 1), (nat_lit 9)], [(nat_lit 0), (nat_lit 10)], [(nat_lit 1), (nat_lit 10)], [(nat_lit 1), (nat_lit 6)], [(nat_lit 2), (nat_lit 6)], [(nat_lit 1), (nat_lit 7)], [(nat_lit 2), (nat_lit 7)], [(nat_lit 2), (nat_lit 9)], [(nat_lit 2), (nat_lit 10)], [(nat_lit 3), (nat_lit 6)], [(nat_lit 3), (nat_lit 7)], [(nat_lit 2), (nat_lit 8)], [(nat_lit 3), (nat_lit 8)], [(nat_lit 3), (nat_lit 9)], [(nat_lit 3), (nat_lit 10)], [(nat_lit 5), (nat_lit 5)], [(nat_lit 5), (nat_lit 6)], [(nat_lit 5), (nat_lit 7)], [(nat_lit 5), (nat_lit 8)], [(nat_lit 5), (nat_lit 9)], [(nat_lit 5), (nat_lit 10)], [(nat_lit 5), (nat_lit 11)], [(nat_lit 5), (nat_lit 12)], [(nat_lit 5), (nat_lit 13)], [(nat_lit 5), (nat_lit 14)], [(nat_lit 5), (nat_lit 15)], [(nat_lit 5), (nat_lit 16)], [(nat_lit 6), (nat_lit 6)], [(nat_lit 6), (nat_lit 7)], [(nat_lit 6), (nat_lit 8)], [(nat_lit 6), (nat_lit 9)], [(nat_lit 6), (nat_lit 10)], [(nat_lit 6), (nat_lit 11)], [(nat_lit 6), (nat_lit 12)], [(nat_lit 6), (nat_lit 13)], [(nat_lit 6), (nat_lit 14)], [(nat_lit 6), (nat_lit 15)], [(nat_lit 7), (nat_lit 7)], [(nat_lit 7), (nat_lit 8)], [(nat_lit 7), (nat_lit 9)], [(nat_lit 7), (nat_lit 10)], [(nat_lit 7), (nat_lit 11)], [(nat_lit 7), (nat_lit 12)], [(nat_lit 7), (nat_lit 13)], [(nat_lit 7), (nat_lit 14)], [(nat_lit 8), (nat_lit 8)], [(nat_lit 8), (nat_lit 9)], [(nat_lit 8), (nat_lit 10)], [(nat_lit 8), (nat_lit 11)], [(nat_lit 8), (nat_lit 12)], [(nat_lit 8), (nat_lit 13)], [(nat_lit 9), (nat_lit 9)], [(nat_lit 9), (nat_lit 10)], [(nat_lit 9), (nat_lit 11)], [(nat_lit 9), (nat_lit 12)], [(nat_lit 10), (nat_lit 10)], [(nat_lit 10), (nat_lit 11)]]

end Distinct67.WPF.Mom
end Src_Distinct67_WPF_MomJData

section Src_Distinct67_WPF_MomJSq

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MJ

open B16

def qc (u : ℝ) : ℕ → ℝ
  | 0 => (8486798330521/6553600000000) + (-23625124499361/4096000000000) * u ^ 2 + (5332204493483/51200000000) * u ^ 4 + (-16069414623339/12800000000) * u ^ 6 + (207115222551237/25600000000) * u ^ 8 + (-82484239664827/3200000000) * u ^ 10 + (25602775265977/800000000) * u ^ 12
  | 1 => (23625124499361/2048000000000) * u ^ 1 + (-5332204493483/12800000000) * u ^ 3 + (48208243870017/6400000000) * u ^ 5 + (-207115222551237/3200000000) * u ^ 7 + (82484239664827/320000000) * u ^ 9 + (-76808325797931/200000000) * u ^ 11
  | 2 => (-23625124499361/2048000000000) + (1665427787386701/2560000000000) * u ^ 2 + (-1234893144824031/64000000000) * u ^ 4 + (7427965718448891/32000000000) * u ^ 6 + (-2391938864592849/2000000000) * u ^ 8 + (278379588601257/125000000) * u ^ 10 + (-71271724581057/500000000) * u ^ 12
  | 3 => (-598986888690101/1280000000000) * u ^ 1 + (431422413657081/16000000000) * u ^ 3 + (-7785831576760083/16000000000) * u ^ 5 + (3381437483509371/1000000000) * u ^ 7 + (-818884069181321/100000000) * u ^ 9 + (213815173743171/125000000) * u ^ 11
  | 4 => (598986888690101/2560000000000) + (-1413015433265667/64000000000) * u ^ 2 + (8429836511574359/12800000000) * u ^ 4 + (-52183729061051973/8000000000) * u ^ 6 + (3465393948536949/160000000) * u ^ 8 + (-2870210442190091/250000000) * u ^ 10 + (16086070152971/6250000) * u ^ 12
  | 5 => (330102363570903/32000000000) * u ^ 1 + (-1914878563517339/3200000000) * u ^ 3 + (36477449425085823/4000000000) * u ^ 5 + (-4432884752550969/100000000) * u ^ 7 + (1302232501406837/25000000) * u ^ 9 + (-48258210458913/1562500) * u ^ 11
  | 6 => (-110034121190301/32000000000) + (11720051865995151/32000000000) * u ^ 2 + (-7640700609869943/800000000) * u ^ 4 + (1462319999412657/20000000) * u ^ 6 + (-17168613141468789/100000000) * u ^ 8 + (1217861252687079/6250000) * u ^ 10 + (-48477835248843/1562500) * u ^ 12
  | 7 => (-2287338566116009/16000000000) * u ^ 1 + (3767112250225401/500000000) * u ^ 3 + (-3063028817118501/31250000) * u ^ 5 + (26524850912332773/62500000) * u ^ 7 + (-102014833191271/125000) * u ^ 9 + (145433505746529/390625) * u ^ 11
  | 8 => (2287338566116009/64000000000) + (-17300682815932197/4000000000) * u ^ 2 + (83522645630021367/800000000) * u ^ 4 + (-198622519870743969/250000000) * u ^ 6 + (244906246647803169/100000000) * u ^ 8 + (-27609275403218223/12500000) * u ^ 10 + (624820372845669/3125000) * u ^ 12
  | 9 => (651097221032093/400000000) * u ^ 1 + (-16839581207936839/200000000) * u ^ 3 + (140195972224419111/125000000) * u ^ 5 + (-68018207314902273/12500000) * u ^ 7 + (10545077395625487/1250000) * u ^ 9 + (-1874461118537007/781250) * u ^ 11
  | 10 => (-651097221032093/2000000000) + (95542872494470467/2000000000) * u ^ 2 + (-117463606973189477/100000000) * u ^ 4 + (226652220147484131/25000000) * u ^ 6 + (-142284616804778877/6250000) * u ^ 8 + (10710373401061763/781250) * u ^ 10 + (-248836530441499/390625) * u ^ 12
  | 11 => (-16871920930526397/1000000000) * u ^ 1 + (4422491379743437/5000000) * u ^ 3 + (-5658047830982547/500000) * u ^ 5 + (3530104989317478/78125) * u ^ 7 + (-3837349299759404/78125) * u ^ 9 + (2986038365297988/390625) * u ^ 11
  | 12 => (5623973643508799/2000000000) + (-226266748389610929/500000000) * u ^ 2 + (521862944007302443/50000000) * u ^ 4 + (-418912419048384261/6250000) * u ^ 6 + (191030804885466117/1562500) * u ^ 8 + (-16672047539580433/390625) * u ^ 10 + (308951421156196/390625) * u ^ 12
  | 13 => (35205821244743149/250000000) * u ^ 1 + (-86318793149314271/12500000) * u ^ 3 + (232369961227995591/3125000) * u ^ 5 + (-17306454446212074/78125) * u ^ 7 + (11446480400308954/78125) * u ^ 9 + (-3707417053874352/390625) * u ^ 11
  | 14 => (-5029403034963307/250000000) + (77497797021199191/25000000) * u ^ 2 + (-19035587938185819/312500) * u ^ 4 + (232883071049996367/781250) * u ^ 6 + (-26874345287681892/78125) * u ^ 8 + (20390793796308936/390625) * u ^ 10
  | 15 => (-10567056938564737/12500000) * u ^ 1 + (27960102539981469/781250) * u ^ 3 + (-116736452909277201/390625) * u ^ 5 + (226938915762647088/390625) * u ^ 7 + (-13593862530872624/78125) * u ^ 9
  | 16 => (10567056938564737/100000000) + (-178361059844775951/12500000) * u ^ 2 + (137945359981742313/625000) * u ^ 4 + (-282180625520659866/390625) * u ^ 6 + (30586190694463404/78125) * u ^ 8
  | 17 => (21607209664378767/6250000) * u ^ 1 + (-91213075619338101/781250) * u ^ 3 + (259785337780924956/390625) * u ^ 5 + (-244689525555707232/390625) * u ^ 7
  | 18 => (-2400801073819863/6250000) + (16360477485871662/390625) * u ^ 2 + (-35085950792251359/78125) * u ^ 4 + (285471113148325104/390625) * u ^ 6
  | 19 => (-713247435531059/78125) * u ^ 1 + (16920884070021932/78125) * u ^ 3 + (-244689525555707232/390625) * u ^ 5
  | 20 => (713247435531059/781250) + (-27620854879006389/390625) * u ^ 2 + (30586190694463404/78125) * u ^ 4
  | 21 => (5474403669712978/390625) * u ^ 1 + (-13593862530872624/78125) * u ^ 3
  | 22 => (-497673060882998/390625) + (20390793796308936/390625) * u ^ 2
  | 23 => (-3707417053874352/390625) * u ^ 1
  | 24 => (308951421156196/390625)
  | _ => 0

def kcoef : ℕ → ℝ
  | 0 => (701372126819953/696150000000000)
  | 1 => (-7576135681/10000000000)
  | 2 => (825003823/2500000000)
  | 3 => (-68352357913/3000000000)
  | 4 => (312376437789/1000000000)
  | 5 => (-62200119068723/25000000000)
  | 6 => (5772016083181/468750000)
  | 7 => (-694558790204367/17500000000)
  | 8 => (2673336622957/31250000)
  | 9 => (-223797552836657/1800000000)
  | 10 => (4708821807547/39062500)
  | 11 => (-188095996962287/2500000000)
  | 12 => (17577014/625)
  | 13 => (-1785800299891/325000000)
  | 14 => (0)
  | 15 => (3124566215657/3750000000)
  | 16 => (0)
  | 17 => (-12996672066863/17000000000)
  | 18 => (0)
  | 19 => (7041435687/12500000)
  | 20 => (0)
  | 21 => (-185983428059/656250000)
  | 22 => (0)
  | 23 => (33461831/390625)
  | 24 => (0)
  | 25 => (-114250591/9765625)
  | _ => 0

theorem xu_mul_shift (z u : ℝ) : xuPoly z * xuPoly (z - u) = ∑ k ∈ Finset.range 25, qc u k * z ^ k := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, qc, xuPoly]
  ring

theorem qc_int (u : ℝ) :
    ∑ k ∈ Finset.range 25, qc u k * (((1 / 2 : ℝ) ^ (k + 1) - (u - 1 / 2) ^ (k + 1)) / ((k : ℝ) + 1)) =
      ∑ n ∈ Finset.range 26, kcoef n * u ^ n := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, qc, kcoef]
  norm_num
  ring

theorem g0R_mul_shift {u : ℝ} (h0 : 0 ≤ u) :
    (fun z => g0R z * g0R (z - u)) =
      Set.indicator (Set.Icc (u - 1 / 2) (1 / 2)) (fun z => xuPoly z * xuPoly (z - u)) := by
  funext z
  simp only [g0R, xuLeg_eq', Set.indicator_apply, Set.mem_Icc]
  by_cases hz : u - 1 / 2 ≤ z ∧ z ≤ 1 / 2
  · rw [if_pos hz, if_pos (show (-1 / 2 : ℝ) ≤ z ∧ z ≤ 1 / 2 from ⟨by linarith [hz.1], hz.2⟩),
      if_pos (show (-1 / 2 : ℝ) ≤ z - u ∧ z - u ≤ 1 / 2 from ⟨by linarith [hz.1], by linarith [hz.2]⟩)]
  · rw [if_neg hz]
    by_cases ha : (-1 / 2 : ℝ) ≤ z ∧ z ≤ 1 / 2
    · rw [if_neg (show ¬((-1 / 2 : ℝ) ≤ z - u ∧ z - u ≤ 1 / 2) from
        fun hb => hz ⟨by linarith [hb.1], ha.2⟩), mul_zero]
    · rw [if_neg ha, zero_mul]

theorem phi00_eq {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1) :
    (phiW W16 1 0 0 u).re = ∑ n ∈ Finset.range 26, kcoef n * u ^ n := by
  have e1 : (phiW W16 1 0 0 u).re = ∫ z, g0R z * g0R (z - u) := by
    unfold phiW
    have e : (fun z => (W16 0).g z * star ((W16 0).g (z - u / 1))) =
        fun z => ((g0R z * g0R (z - u) : ℝ) : ℂ) := by
      funext z
      simp [g0Window, g0]
    rw [e, integral_complex_ofReal]
    simp
  rw [e1, g0R_mul_shift h0, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith)]
  simp_rw [xu_mul_shift]
  rw [integral_poly]
  rw [← qc_int u]

end Distinct67.WPF.MJ
end
end Src_Distinct67_WPF_MomJSq

section Src_Distinct67_WPF_MomJSInt

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MJ

def evalP (p : List ℤ) (t : ℝ) : ℝ := p.foldr (fun a acc => (a : ℝ) + t * acc) 0

theorem evalP_nil (t : ℝ) : evalP [] t = 0 := rfl

theorem evalP_cons (a : ℤ) (p : List ℤ) (t : ℝ) : evalP (a :: p) t = a + t * evalP p t := rfl

theorem evalP_eq_sum (p : List ℤ) (t : ℝ) :
    evalP p t = ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * t ^ i := by
  induction p with
  | nil => simp [evalP_nil]
  | cons a p ih =>
    rw [evalP_cons, ih, List.length_cons, Finset.sum_range_succ', Finset.mul_sum]
    simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

theorem evalP_continuous (p : List ℤ) : Continuous (evalP p) := by
  have : evalP p = fun t => ∑ i ∈ Finset.range p.length, (p.getD i 0 : ℝ) * t ^ i := funext (evalP_eq_sum p)
  rw [this]
  fun_prop

def pv (f : List (ℕ × List ℤ)) (t : ℝ) : ℝ := (f.map fun x => Set.indicator (Set.Iic (x.1 : ℝ)) (evalP x.2) t).sum

theorem integral_tpow (c : ℝ) (n : ℕ) : ∫ t in (0 : ℝ)..c, t ^ (n + 1) = c ^ (n + 2) / ((n : ℝ) + 2) := by
  rw [integral_pow]
  rw [zero_pow (by omega), sub_zero]
  push_cast
  ring

theorem integral_piece2 (p q : List ℤ) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * (evalP p t * evalP q t) =
      ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range q.length,
        (p.getD i 0 : ℝ) * q.getD j 0 * (c ^ (i + j + 2) / ((i + j : ℕ) + 2 : ℝ)) := by
  have h : ∀ t : ℝ, t * (evalP p t * evalP q t) = ∑ i ∈ Finset.range p.length, ∑ j ∈ Finset.range q.length,
      (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1) := by
    intro t
    rw [evalP_eq_sum, evalP_eq_sum, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun i _ => by
    exact (by fun_prop : Continuous fun t : ℝ => ∑ j ∈ Finset.range q.length,
      (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (by fun_prop : Continuous fun t : ℝ => (p.getD i 0 : ℝ) * q.getD j 0 * t ^ (i + j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_tpow]

theorem integral_piece1 (p : List ℤ) (c : ℝ) :
    ∫ t in (0 : ℝ)..c, t * evalP p t =
      ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * (c ^ (j + 2) / ((j : ℕ) + 2 : ℝ)) := by
  have h : ∀ t : ℝ, t * evalP p t = ∑ j ∈ Finset.range p.length, (p.getD j 0 : ℝ) * t ^ (j + 1) := by
    intro t
    rw [evalP_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_finsetSum (fun j _ => by
    exact (by fun_prop : Continuous fun t : ℝ => (p.getD j 0 : ℝ) * t ^ (j + 1)).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [intervalIntegral.integral_const_mul, integral_tpow]

theorem setIntegral_Ici_indicator_Iic {h : ℝ → ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ∫ t in Set.Ici (0 : ℝ), Set.indicator (Set.Iic c) h t = ∫ t in (0 : ℝ)..c, h t := by
  rw [setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hc]

theorem integrableOn_Ici_indicator_Iic {h : ℝ → ℝ} (hh : Continuous h) (c : ℝ) :
    IntegrableOn (Set.indicator (Set.Iic c) h) (Set.Ici (0 : ℝ)) := by
  have h1 : IntegrableOn h (Set.Icc 0 c) := hh.integrableOn_Icc
  have h2 : IntegrableOn (Set.indicator (Set.Iic c) h) (Set.Icc 0 c) := by
    refine h1.congr_fun (fun t ht => ?_) measurableSet_Icc
    rw [Set.indicator_of_mem (Set.mem_Iic.mpr ht.2)]
  refine h2.of_forall_sdiff_eq_zero measurableSet_Ici fun t ht => ?_
  rw [Set.indicator_of_notMem]
  intro htc
  exact ht.2 ⟨ht.1, htc⟩

theorem integrableOn_list_sum {ι : Type*} (l : List ι) (F : ι → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ i ∈ l, IntegrableOn (F i) s) : IntegrableOn (fun t => (l.map fun i => F i t).sum) s := by
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (h i List.mem_cons_self).add (ih fun j hj => h j (List.mem_cons_of_mem i hj))

theorem setIntegral_list_sum {ι : Type*} (l : List ι) (F : ι → ℝ → ℝ) (s : Set ℝ)
    (h : ∀ i ∈ l, IntegrableOn (F i) s) :
    ∫ t in s, (l.map fun i => F i t).sum = (l.map fun i => ∫ t in s, F i t).sum := by
  induction l with
  | nil => simp
  | cons i l ih =>
    have hl : ∀ j ∈ l, IntegrableOn (F j) s := fun j hj => h j (List.mem_cons_of_mem i hj)
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (h i List.mem_cons_self) (integrableOn_list_sum l F s hl), ih hl]

theorem indicator_Iic_mul (a b : ℝ) (P Q : ℝ → ℝ) (t : ℝ) :
    Set.indicator (Set.Iic a) P t * Set.indicator (Set.Iic b) Q t =
      Set.indicator (Set.Iic (min a b)) (fun t => P t * Q t) t := by
  simp only [Set.indicator_apply, Set.mem_Iic, le_min_iff]
  split_ifs <;> simp_all

def pc2 (x y : ℕ × List ℤ) (t : ℝ) : ℝ :=
  Set.indicator (Set.Iic ((min x.1 y.1 : ℕ) : ℝ)) (fun t => t * (evalP x.2 t * evalP y.2 t)) t

def pc1 (x : ℕ × List ℤ) (t : ℝ) : ℝ := Set.indicator (Set.Iic (x.1 : ℝ)) (fun t => t * evalP x.2 t) t

theorem t_pv_pv (f g : List (ℕ × List ℤ)) (t : ℝ) :
    t * (pv f t * pv g t) = (f.map fun x => (g.map fun y => pc2 x y t).sum).sum := by
  unfold pv
  rw [← List.sum_map_mul_right, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  rw [← List.sum_map_mul_left, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun y _ => ?_
  rw [pc2, Nat.cast_min, ← indicator_Iic_mul]
  simp only [Set.indicator_apply, Set.mem_Iic]
  split_ifs <;> ring

theorem t_pv (f : List (ℕ × List ℤ)) (t : ℝ) : t * pv f t = (f.map fun x => pc1 x t).sum := by
  unfold pv
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [pc1, Set.indicator_apply, Set.mem_Iic]
  split_ifs <;> ring

theorem dot_eq (q m : List ℤ) :
    Mom.dot q m = ∑ j ∈ Finset.range q.length, q.getD j 0 * m.getD j 0 := by
  induction q generalizing m with
  | nil => rfl
  | cons a q ih =>
    cases m with
    | nil =>
      show (0 : ℤ) = _
      simp
    | cons b m =>
      show a * b + Mom.dot q m = _
      rw [ih, List.length_cons, Finset.sum_range_succ']
      simp only [List.getD_cons_succ, List.getD_cons_zero]
      ring

theorem tl_getD (m : List ℤ) (n : ℕ) : (Mom.tl m).getD n 0 = m.getD (n + 1) 0 := by
  cases m <;> rfl

theorem ipq_eq (p q m : List ℤ) :
    Mom.ipq p q m = ∑ i ∈ Finset.range p.length, p.getD i 0 *
      ∑ j ∈ Finset.range q.length, q.getD j 0 * m.getD (i + j) 0 := by
  induction p generalizing m with
  | nil => rfl
  | cons a p ih =>
    show a * Mom.dot q m + Mom.ipq p q (Mom.tl m) = _
    rw [ih, dot_eq, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero, tl_getD, zero_add]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    omega

def mrowGo (c : ℕ) (ws : List ℕ) : ℕ → List ℤ :=
  List.rec (motive := fun _ => Nat → List Int) (fun _ => [])
    (fun w _ ih pw => Int.ofNat (Nat.mul pw w) :: ih (Nat.mul pw c)) ws

theorem mrow_eq (wts : List ℕ) (c : ℕ) : Mom.mrow wts c = mrowGo c wts (c * c) := rfl

theorem mrowGo_getD (c : ℕ) (ws : List ℕ) (pw n : ℕ) :
    (mrowGo c ws pw).getD n 0 = if n < ws.length then ((pw * c ^ n * ws.getD n 0 : ℕ) : ℤ) else 0 := by
  induction ws generalizing pw n with
  | nil => simp [mrowGo]
  | cons w ws ih =>
    show (Int.ofNat (Nat.mul pw w) :: mrowGo c ws (Nat.mul pw c)).getD n 0 = _
    cases n with
    | zero => simp [Nat.mul_eq]
    | succ n =>
      rw [List.getD_cons_succ, ih, List.length_cons]
      simp only [Nat.mul_eq, Nat.add_lt_add_iff_right, List.getD_cons_succ]
      split_ifs
      · congr 1; ring
      · rfl

theorem mrow_getD (wts : List ℕ) (c n : ℕ) :
    (Mom.mrow wts c).getD n 0 = if n < wts.length then ((c ^ (n + 2) * wts.getD n 0 : ℕ) : ℤ) else 0 := by
  rw [mrow_eq, mrowGo_getD]
  split_ifs
  · congr 2; ring
  · rfl

theorem cond_ble_min (a b : ℕ) : cond (Nat.ble a b) a b = min a b := by
  by_cases hab : a ≤ b
  · have : Nat.ble a b = true := by rw [Nat.ble_eq]; exact hab
    rw [this, cond_true, min_eq_left hab]
  · have : Nat.ble a b = false := by
      cases h : Nat.ble a b
      · rfl
      · rw [Nat.ble_eq] at h; exact absurd h hab
    rw [this, cond_false, min_eq_right (by omega)]

def onePRow (wts : List ℕ) (x : ℕ × List ℤ) (g : List (ℕ × List ℤ)) : ℤ :=
  List.rec (motive := fun _ => Int) 0
    (fun y _ ih2 => Int.add (Mom.ipq x.2 y.2 (Mom.mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1))) ih2) g

theorem oneP_eq (wts : List ℕ) (f g : List (ℕ × List ℤ)) :
    Mom.oneP wts f g = (f.map fun x => (g.map fun y => Mom.ipq x.2 y.2 (Mom.mrow wts (min x.1 y.1))).sum).sum := by
  have hrow : ∀ x : ℕ × List ℤ, onePRow wts x g =
      (g.map fun y => Mom.ipq x.2 y.2 (Mom.mrow wts (min x.1 y.1))).sum := by
    intro x
    induction g with
    | nil => rfl
    | cons y g ih =>
      show Mom.ipq x.2 y.2 (Mom.mrow wts (cond (Nat.ble x.1 y.1) x.1 y.1)) + onePRow wts x g = _
      rw [ih, cond_ble_min]
      simp
  induction f with
  | nil => rfl
  | cons x f ih =>
    show onePRow wts x g + Mom.oneP wts f g = _
    rw [ih, hrow]
    simp

theorem meanP_eq (wts : List ℕ) (f : List (ℕ × List ℤ)) :
    Mom.meanP wts f = (f.map fun x => Mom.dot x.2 (Mom.mrow wts x.1)).sum := by
  induction f with
  | nil => rfl
  | cons x f ih =>
    show Mom.dot x.2 (Mom.mrow wts x.1) + Mom.meanP wts f = _
    rw [ih]
    simp

section
variable (wts : List ℕ) (LC : ℝ) (hw : ∀ n, n < wts.length → (wts.getD n 0 : ℝ) * ((n : ℝ) + 2) = LC)
include hw

theorem ipq_sound (p q : List ℤ) (c : ℕ) (hl : p.length + q.length ≤ wts.length + 1) :
    LC * ∫ t in (0 : ℝ)..c, t * (evalP p t * evalP q t) = (Mom.ipq p q (Mom.mrow wts c) : ℝ) := by
  rw [integral_piece2, ipq_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  have hij : i + j < wts.length := by omega
  rw [mrow_getD, if_pos hij]
  push_cast
  have h2 := hw (i + j) hij
  have hpos : ((i + j : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  rw [← h2]
  push_cast
  field_simp

theorem dot_sound (p : List ℤ) (c : ℕ) (hl : p.length ≤ wts.length) :
    LC * ∫ t in (0 : ℝ)..c, t * evalP p t = (Mom.dot p (Mom.mrow wts c) : ℝ) := by
  rw [integral_piece1, dot_eq]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have hj' : j < wts.length := by omega
  rw [mrow_getD, if_pos hj']
  push_cast
  have h2 := hw j hj'
  have hpos : ((j : ℕ) : ℝ) + 2 ≠ 0 := by positivity
  rw [← h2]
  field_simp

theorem oneP_sound (f g : List (ℕ × List ℤ))
    (hl : ∀ x ∈ f, ∀ y ∈ g, x.2.length + y.2.length ≤ wts.length + 1) :
    LC * ∫ t in Set.Ici (0 : ℝ), t * (pv f t * pv g t) = (Mom.oneP wts f g : ℝ) := by
  have hint : ∀ x y : ℕ × List ℤ, IntegrableOn (pc2 x y) (Set.Ici 0) := fun x y =>
    integrableOn_Ici_indicator_Iic (continuous_id.mul ((evalP_continuous _).mul (evalP_continuous _))) _
  simp only [t_pv_pv]
  rw [setIntegral_list_sum f (fun x t => (g.map fun y => pc2 x y t).sum) _
    (fun x _ => integrableOn_list_sum g _ _ (fun y _ => hint x y))]
  rw [oneP_eq, Int.cast_list_sum, List.map_map, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply]
  rw [setIntegral_list_sum g (fun y t => pc2 x y t) _ (fun y _ => hint x y), Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun y hy => ?_
  simp only [Function.comp_apply, pc2]
  rw [setIntegral_Ici_indicator_Iic (Nat.cast_nonneg _)]
  exact ipq_sound wts LC hw _ _ _ (hl x hx y hy)

theorem meanP_sound (f : List (ℕ × List ℤ)) (hl : ∀ x ∈ f, x.2.length ≤ wts.length) :
    LC * ∫ t in Set.Ici (0 : ℝ), t * pv f t = (Mom.meanP wts f : ℝ) := by
  have hint : ∀ x : ℕ × List ℤ, IntegrableOn (pc1 x) (Set.Ici 0) := fun x =>
    integrableOn_Ici_indicator_Iic (continuous_id.mul (evalP_continuous _)) _
  simp only [t_pv]
  rw [setIntegral_list_sum f (fun x t => pc1 x t) _ (fun x _ => hint x), meanP_eq, Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply, pc1]
  rw [setIntegral_Ici_indicator_Iic (Nat.cast_nonneg _)]
  exact dot_sound wts LC hw _ _ (hl x hx)

end

end Distinct67.WPF.MJ
end
end Src_Distinct67_WPF_MomJSInt

section Src_Distinct67_WPF_MomJSTbl

namespace Distinct67.WPF.MJ

set_option maxRecDepth 100000

theorem wts_len : Mom.wts.length = 51 := by decide +kernel

theorem wts_ok : ∀ n, n < 51 → Mom.wts.getD n 0 * (n + 2) = 3099044504245996706400 := by decide +kernel

theorem pfs_deg : ∀ a, a < 20 → ∀ x ∈ Mom.pfs.getD a [], x.2.length ≤ 26 := by decide +kernel

theorem tblJ_ok : ∀ a, a < 20 → Mom.tblJ.getD a 0 = Mom.meanP Mom.wts (Mom.pfs.getD a []) := by decide +kernel

theorem tblI_ok : ∀ a, a < 20 → ∀ b, b < 20 →
    (Mom.tblI.getD a []).getD b 0 = Mom.oneP Mom.wts (Mom.pfs.getD a []) (Mom.pfs.getD b []) := by
  decide +kernel

end Distinct67.WPF.MJ
end Src_Distinct67_WPF_MomJSTbl

section Src_Distinct67_WPF_MomWords

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.Raw

open B16 Distinct67.WPF.MJ

def jk (σ : ℝ → ℝ) : Kern := Kern.single 1 (fun u => σ (u 0))

def jprod (σs : List (ℝ → ℝ)) : Kern := (σs.map jk).prod

namespace MJ

theorem jprod_nil : jprod [] = 1 := rfl

theorem jprod_cons (σ : ℝ → ℝ) (σs : List (ℝ → ℝ)) : jprod (σ :: σs) = jk σ * jprod σs := by
  simp [jprod]

theorem jk_f_one (σ : ℝ → ℝ) (u : Fin 1 → ℝ) : (jk σ).f 1 u = σ (u 0) := by
  simp [jk, Kern.single]

theorem jk_f_ne (σ : ℝ → ℝ) {r : ℕ} (hr : r ≠ 1) (u : Fin r → ℝ) : (jk σ).f r u = 0 := by
  simp [jk, Kern.single, hr]

theorem jk_mul_f_zero (σ : ℝ → ℝ) (K : Kern) (u : Fin 0 → ℝ) : (jk σ * K).f 0 u = 0 := by
  rw [Kern.mul_f]
  refine Finset.sum_eq_zero fun S _ => ?_
  have h1 := Finset.card_le_univ S
  rw [Fintype.card_fin] at h1
  rw [jk_f_ne σ (by omega), zero_mul]

theorem jk_mul_f_succ (σ : ℝ → ℝ) (K : Kern) {n : ℕ} (u : Fin (n + 1) → ℝ) :
    (jk σ * K).f (n + 1) u = ∑ a : Fin (n + 1), σ (u a) * K.f n (fun j => u (a.succAbove j)) := by
  rw [Kern.mul_f]
  have hterm : ∀ a : Fin (n + 1), (jk σ).f ({a} : Finset (Fin (n + 1))).card (Kern.restrict u {a}) *
      K.f ({a}ᶜ : Finset (Fin (n + 1))).card (Kern.restrict u {a}ᶜ) =
      σ (u a) * K.f n (fun j => u (a.succAbove j)) := by
    intro a
    congr 1
    · have hc : ({a} : Finset (Fin (n + 1))).card = 1 := Finset.card_singleton a
      have e1 : (jk σ).f ({a} : Finset (Fin (n + 1))).card (Kern.restrict u {a}) =
          (jk σ).f 1 (fun i => Kern.restrict u {a} (Fin.cast hc.symm i)) :=
        (jk σ).f_congr hc _ _ (fun i => rfl)
      rw [e1, jk_f_one]
      congr 1
      have hm := Finset.orderEmbOfFin_mem ({a} : Finset (Fin (n + 1))) rfl (Fin.cast hc.symm 0)
      rw [Finset.mem_singleton] at hm
      simp only [Kern.restrict]
      rw [hm]
    · refine K.f_restrict_eq u _ a.succAbove (Fin.strictMono_succAbove a) (fun x => ?_) ?_
      · simp only [Finset.mem_compl, Finset.mem_singleton]
        exact Fin.succAbove_ne a x
      · rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin, Nat.add_sub_cancel]
  symm
  calc ∑ a : Fin (n + 1), σ (u a) * K.f n (fun j => u (a.succAbove j))
      = ∑ a : Fin (n + 1), (jk σ).f ({a} : Finset (Fin (n + 1))).card (Kern.restrict u {a}) *
          K.f ({a}ᶜ : Finset (Fin (n + 1))).card (Kern.restrict u {a}ᶜ) :=
        Finset.sum_congr rfl fun a _ => (hterm a).symm
    _ = ∑ S ∈ Finset.univ.map ⟨fun a : Fin (n + 1) => ({a} : Finset (Fin (n + 1))), Finset.singleton_injective⟩,
          (jk σ).f S.card (Kern.restrict u S) * K.f Sᶜ.card (Kern.restrict u Sᶜ) := by
        rw [Finset.sum_map]; rfl
    _ = ∑ S : Finset (Fin (n + 1)), (jk σ).f S.card (Kern.restrict u S) * K.f Sᶜ.card (Kern.restrict u Sᶜ) := by
        refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
        have h1 : S.card ≠ 1 := by
          intro h
          obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h
          exact hS (Finset.mem_map_of_mem _ (Finset.mem_univ a))
        rw [jk_f_ne σ h1, zero_mul]

set_option maxHeartbeats 1000000 in
theorem sum_perm_succ {n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ π : Equiv.Perm (Fin (n + 1)), ∏ i, M (π i) i =
      ∑ a : Fin (n + 1), M a 0 * ∑ π : Equiv.Perm (Fin n), ∏ i, M (a.succAbove (π i)) i.succ := by
  change ∑ π : Equiv.Perm (Fin n.succ), ∏ i, M (π i) i =
      ∑ a : Fin n.succ, M a 0 * ∑ π : Equiv.Perm (Fin n), ∏ i, M (a.succAbove (π i)) i.succ
  have hperm : (Finset.univ : Finset (Equiv.Perm (Fin n.succ))) =
      (Finset.univ : Finset (Fin n.succ × Equiv.Perm (Fin n))).map
        Equiv.Perm.decomposeFin.symm.toEmbedding := by
    simpa using (Finset.univ_perm_fin_succ (n := n))
  rw [hperm, ← Finset.univ_product_univ, Finset.sum_map, Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  simp only [Equiv.toEmbedding_apply, Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  refine Fin.cases ?_ (fun a' => ?_) a
  · simp
  · have h : ∀ e : Equiv.Perm (Fin n), M a'.succ 0 * ∏ i, M (@Equiv.swap (Fin (n + 1)) (Classical.decEq (Fin (n + 1))) 0 a'.succ (e i).succ) i.succ =
        (fun π : Equiv.Perm (Fin n) => M a'.succ 0 * ∏ i, M (a'.succ.succAbove (π i)) i.succ)
          (Equiv.mulLeft a'.cycleRange e) := by
      intro e
      simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.succAbove_cycleRange]
      congr 1
      refine Finset.prod_congr rfl (fun i _ => ?_)
      by_cases h₁ : (e i).succ = 0 <;> by_cases h₂ : (e i).succ = a'.succ <;>
        simp [Equiv.swap_apply_def, h₁, h₂]
    trans ∑ e : Equiv.Perm (Fin n),
      (fun π : Equiv.Perm (Fin n) => M a'.succ 0 * ∏ i, M (a'.succ.succAbove (π i)) i.succ)
        (Equiv.mulLeft a'.cycleRange e)
    · refine Finset.sum_congr rfl (fun e _ => ?_)
      first | exact h e | simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.succAbove_cycleRange]
    · exact Equiv.sum_comp (Equiv.mulLeft a'.cycleRange)
        (fun π : Equiv.Perm (Fin n) => M a'.succ 0 * ∏ i, M (a'.succ.succAbove (π i)) i.succ)

end MJ

theorem jprod_f_self (σs : List (ℝ → ℝ)) (u : Fin σs.length → ℝ) :
    (jprod σs).f σs.length u = ∑ π : Equiv.Perm (Fin σs.length), ∏ i, σs.get i (u (π i)) := by
  revert u
  induction σs with
  | nil =>
    intro u
    simp [MJ.jprod_nil, Kern.one_f]
  | cons σ σs ih =>
    intro u
    rw [MJ.jprod_cons]
    change (jk σ * jprod σs).f (σs.length + 1) u =
      ∑ π : Equiv.Perm (Fin (σs.length + 1)), ∏ i : Fin (σs.length + 1), (σ :: σs).get i (u (π i))
    rw [MJ.jk_mul_f_succ, MJ.sum_perm_succ (fun a i => (σ :: σs).get i (u a))]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [ih]
    rfl

theorem jprod_f_ne (σs : List (ℝ → ℝ)) {r : ℕ} (hr : r ≠ σs.length) (u : Fin r → ℝ) : (jprod σs).f r u = 0 := by
  induction σs generalizing r with
  | nil =>
    rw [MJ.jprod_nil, Kern.one_f, if_neg (by simpa using hr)]
  | cons σ σs ih =>
    rw [MJ.jprod_cons]
    cases r with
    | zero => exact MJ.jk_mul_f_zero _ _ _
    | succ n =>
      rw [MJ.jk_mul_f_succ]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [ih (by simp at hr; omega), mul_zero]

def jfun (i : ℕ) : ℝ → ℝ :=
  match letterOf i with
  | Letter.J σ _ => σ
  | Letter.A _ _ _ => fun _ => 0

namespace MJ

theorem L16_J (k : Fin 24) (h : (k : ℕ) < 4 ∨ 8 ≤ (k : ℕ)) : ∃ σ len, L16 k = Letter.J σ len := by
  fin_cases k <;> simp at h <;> exact ⟨_, _, rfl⟩

theorem letterOf_J {i : ℕ} (h : i % 24 < 4 ∨ 8 ≤ i % 24) : ∃ σ len, letterOf i = Letter.J σ len :=
  L16_J ⟨i % 24, Nat.mod_lt _ (by norm_num)⟩ h

end MJ

theorem letterOf_kern_J {i : ℕ} (h : i % 24 < 4 ∨ 8 ≤ i % 24) : (letterOf i).kern = jk (jfun i) := by
  obtain ⟨σ, len, he⟩ := MJ.letterOf_J h
  unfold jfun
  rw [he]
  rfl

theorem wkern_J {w : List ℕ} (h : isJ w = true) : wkern w = jprod (w.map jfun) := by
  induction w with
  | nil => rfl
  | cons i w ih =>
    unfold isJ at h
    rw [List.all_cons, Bool.and_eq_true] at h
    rw [wkern_cons, letterOf_kern_J (of_decide_eq_true h.1), ih h.2, List.map_cons, MJ.jprod_cons]

def ldeg (i : ℕ) : ℕ :=
  match letterOf i with
  | Letter.J _ _ => 1
  | Letter.A d _ _ => d

def wdeg (w : List ℕ) : ℕ := (w.map ldeg).sum

def Conc (K : Kern) (d : ℕ) : Prop := ∀ r, r ≠ d → ∀ u : Fin r → ℝ, K.f r u = 0

namespace MJ

theorem conc_single (d : ℕ) (F : (Fin d → ℝ) → ℝ) : Conc (Kern.single d F) d := fun r hr u => by
  simp [Kern.single, hr]

theorem conc_one : Conc 1 0 := fun r hr u => by rw [Kern.one_f, if_neg hr]

theorem conc_mul {K L : Kern} {a b : ℕ} (hK : Conc K a) (hL : Conc L b) : Conc (K * L) (a + b) := by
  intro r hr u
  rw [Kern.mul_f]
  refine Finset.sum_eq_zero fun S _ => ?_
  by_cases hS : S.card = a
  · have h1 := Finset.card_le_univ S
    rw [Fintype.card_fin] at h1
    have : Sᶜ.card ≠ b := by
      rw [Finset.card_compl, Fintype.card_fin]
      omega
    rw [hL _ this, mul_zero]
  · rw [hK _ hS, zero_mul]

theorem letterOf_kern_conc (i : ℕ) : Conc (letterOf i).kern (ldeg i) := by
  unfold ldeg
  cases letterOf i with
  | J σ len =>
    show Conc (Kern.single 1 fun u => σ (u 0)) 1
    exact conc_single 1 _
  | A d K len =>
    show Conc (Kern.single d K) d
    exact conc_single d K

theorem conc_jprod (σs : List (ℝ → ℝ)) : Conc (jprod σs) σs.length := fun _ hr u => jprod_f_ne σs hr u

end MJ

theorem wkern_conc (w : List ℕ) : Conc (wkern w) (wdeg w) := by
  induction w with
  | nil =>
    rw [wkern_nil]
    exact MJ.conc_one
  | cons i w ih =>
    rw [wkern_cons]
    have : wdeg (i :: w) = ldeg i + wdeg w := by simp [wdeg]
    rw [this]
    exact MJ.conc_mul (MJ.letterOf_kern_conc i) ih

theorem pairing_conc_far {A C : Kern} {a c : ℕ} (hA : Conc A a) (hC : Conc C c) (h : a + 2 ≤ c ∨ c + 2 ≤ a) :
    pairing A C = 0 := by
  have hz : ∀ r, pairTerm A C r = 0 := by
    intro r
    have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by
      unfold pairT1
      by_cases hr : r = a
      · rw [hC r (by omega) u]; ring
      · rw [hA r hr u]; ring
    have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
      unfold pairT2
      have e1 : A.f (r + 1) w * C.f r (Fin.init w) = 0 := by
        by_cases hr : r + 1 = a
        · rw [hC r (by omega)]; ring
        · rw [hA _ hr]; ring
      have e2 : A.f r (Fin.init w) * C.f (r + 1) w = 0 := by
        by_cases hr : r = a
        · rw [hC (r + 1) (by omega)]; ring
        · rw [hA r hr]; ring
      rw [e1, e2]; ring
    simp [pairTerm, h1, h2]
  simp [pairing, hz]

theorem pairing_conc_eq {A C : Kern} {a : ℕ} (hA : Conc A a) (hC : Conc C a) :
    pairing A C = (a.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin a → ℝ), (∏ i, u i) * (A.f a u * C.f a u) := by
  unfold pairing
  rw [tsum_eq_single a]
  · have h2 : ∀ w, pairT2 A C a w = 0 := fun w => by
      unfold pairT2
      rw [hA (a + 1) (by omega), hC (a + 1) (by omega)]; ring
    simp only [pairTerm, h2, integral_zero, sub_zero]
    rfl
  · intro r hr
    have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by
      unfold pairT1
      rw [hA r hr u]; ring
    have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
      unfold pairT2
      have e1 : A.f (r + 1) w * C.f r (Fin.init w) = 0 := by
        by_cases hr' : r + 1 = a
        · rw [hC r hr]; ring
        · rw [hA _ hr']; ring
      rw [e1, hA r hr]; ring
    simp [pairTerm, h1, h2]

theorem pairing_conc_succ {A C : Kern} {a : ℕ} (hA : Conc A (a + 1)) (hC : Conc C a) :
    pairing A C = -((a.factorial : ℝ)⁻¹ *
      ∫ w in Set.Ici (0 : Fin (a + 1) → ℝ), (∏ i, w i) * (A.f (a + 1) w * C.f a (Fin.init w))) := by
  unfold pairing
  rw [tsum_eq_single a]
  · have h1 : ∀ u, pairT1 A C a u = 0 := fun u => by
      unfold pairT1
      rw [hA a (by omega) u]; ring
    have h2 : ∀ w, pairT2 A C a w = (∏ i, w i) * (A.f (a + 1) w * C.f a (Fin.init w)) := fun w => by
      unfold pairT2
      rw [hC (a + 1) (by omega)]; ring
    simp only [pairTerm, h1, h2, integral_zero, zero_sub, mul_neg]
  · intro r hr
    have h1 : ∀ u, pairT1 A C r u = 0 := fun u => by
      unfold pairT1
      rw [hC r hr u]; ring
    have h2 : ∀ w, pairT2 A C r w = 0 := fun w => by
      unfold pairT2
      rw [hC r hr]
      by_cases hr' : r = a + 1
      · rw [hC (r + 1) (by omega)]; ring
      · rw [hA r hr']; ring
    simp [pairTerm, h1, h2]

theorem Delta_conc {K : Kern} {d : ℕ} (hK : Conc K d) (P : Polynomial ℝ) (θ : ℝ) :
    Delta P θ 1 K = (d.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin d → ℝ), K.f d u * Dd P θ d u := by
  have hdil : ∀ r (u : Fin r → ℝ), (K.dilate 1).f r u = K.f r u := fun r u => by
    simp [Kern.dilate]
  unfold Delta
  rw [tsum_eq_single d]
  · simp only [hdil]
  · intro r hr
    simp [hdil, hK r hr]

theorem setIntegral_Ici_comp_perm {r : ℕ} (F : (Fin r → ℝ) → ℝ) (π : Equiv.Perm (Fin r)) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), F (fun i => u (π i)) = ∫ u in Set.Ici (0 : Fin r → ℝ), F u := by
  set e := (MeasurableEquiv.piCongrLeft (fun _ : Fin r => ℝ) π).symm with he_def
  have he : ∀ u : Fin r → ℝ, e u = fun i => u (π i) := fun u => rfl
  have hmp : MeasurePreserving e volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ : Fin r => ℝ) π).symm
  have hpre : e ⁻¹' Set.Ici 0 = Set.Ici 0 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Ici, he, Pi.le_def, Pi.zero_apply]
    exact ⟨fun h i => by simpa using h (π.symm i), fun h i => h (π i)⟩
  have := hmp.setIntegral_preimage_emb e.measurableEmbedding F (Set.Ici 0)
  rw [hpre] at this
  simpa only [he] using this

theorem setIntegral_Ici_prod {r : ℕ} (g : Fin r → ℝ → ℝ) :
    ∫ u in Set.Ici (0 : Fin r → ℝ), ∏ i, g i (u i) = ∏ i, ∫ x in Set.Ici (0 : ℝ), g i x := by
  rw [← Set.pi_univ_Ici, MeasureTheory.volume_pi, Measure.restrict_pi_pi]
  exact integral_fintype_prod_eq_prod (fun i => g i)

theorem setIntegral_Ici_init_last {r : ℕ} (F : (Fin r → ℝ) → ℝ) (g : ℝ → ℝ) :
    ∫ w in Set.Ici (0 : Fin (r + 1) → ℝ), F (Fin.init w) * g (w (Fin.last r)) =
      (∫ u in Set.Ici (0 : Fin r → ℝ), F u) * ∫ x in Set.Ici (0 : ℝ), g x := by
  rw [← Set.pi_univ_Ici, ← Set.pi_univ_Ici, MeasureTheory.volume_pi, MeasureTheory.volume_pi,
    Measure.restrict_pi_pi, Measure.restrict_pi_pi]
  simp only [Pi.zero_apply]
  set ν := (volume : Measure ℝ).restrict (Set.Ici 0)
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (r + 1) => ν) (Fin.last r)
  have h1 : ∫ w, F (Fin.init w) * g (w (Fin.last r)) ∂(Measure.pi fun _ : Fin (r + 1) => ν) =
      ∫ z, g z.1 * F z.2 ∂(ν.prod (Measure.pi fun _ : Fin r => ν)) := by
    rw [← hmp.integral_comp']
    congr 1
    funext w
    simp only [MeasurableEquiv.piFinSuccAbove_apply, Fin.insertNthEquiv_symm_apply, Fin.removeNth_last]
    ring
  rw [h1, integral_prod_mul]
  ring

def I1 (i j : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * (jfun i x * jfun j x)

def M1 (i : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * jfun i x

def pfIdx (i : ℕ) : ℕ := if i < 4 then i else i - 4

def pfScale (i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = 1 then 1 / 16 else if i = 2 then 1 / 192 else if i = 3 then 1 / 4096
  else if i = 23 then 1 / 861791958348517478371025328537600000000000 else 1

def LCq : ℚ := 3099044504245996706400

namespace MJ

def kL : List ℤ := [868256638229163333156628605069341828841472, -40806580032769181883367942175552868188160, 1110908844169037009435024544489610936320, -4793742869757735601770227821044144537600, 4107719452882631672100002236939527782400, -2044813629979925513528551797986785492992, 632512034599773832807571983477852078080, -127418803316865336729595063999439831040, 17165094641021827746003017882035814400, -1559212908393791108591410934185984000, 94483251847329898958345268960952320, -3685718583702648821620785052385280, 86104872235519613903831040000000, -1051458638216879976656928768000, 0, 622818009661209367302635520, 0, -2232266139424165095014400, 0, 6425012408818139136000, 0, -12626638111039180800, 0, 14908450336416000, 0, -7953554892465]

def hatPieces (m : ℕ) : List (ℕ × List ℤ) :=
  [(m - 1, [(m : ℤ) - 1, -1]), (m, [-2 * (m : ℤ), 2]), (m + 1, [(m : ℤ) + 1, -1])]

theorem pv_hatPieces {m : ℕ} (hm : 2 ≤ m) (t : ℝ) : pv (hatPieces m) t = max 0 (1 - |t - m|) := by
  have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
  simp only [pv, hatPieces, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalP_cons, evalP_nil,
    Set.indicator_apply, Set.mem_Iic, hc]
  push_cast
  rcases le_or_gt t ((m : ℝ) - 1) with h1 | h1
  · rw [if_pos h1, if_pos (by linarith), if_pos (by linarith), abs_of_neg (by linarith),
      max_eq_left (by linarith)]
    ring
  · rcases le_or_gt t (m : ℝ) with h2 | h2
    · rw [if_neg (not_le.mpr h1), if_pos h2, if_pos (by linarith), abs_of_nonpos (by linarith),
        max_eq_right (by linarith)]
      ring
    · rcases le_or_gt t ((m : ℝ) + 1) with h3 | h3
      · rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), if_pos h3, abs_of_pos (by linarith),
          max_eq_right (by linarith)]
        ring
      · rw [if_neg (not_le.mpr h1), if_neg (not_le.mpr h2), if_neg (not_le.mpr h3), abs_of_pos (by linarith),
          max_eq_left (by linarith)]
        ring

theorem pv_hat1 {t : ℝ} (ht : 0 ≤ t) : pv [(1, [-2, 2]), (2, [2, -1])] t = max 0 (1 - |t - 1|) := by
  simp only [pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, evalP_cons, evalP_nil,
    Set.indicator_apply, Set.mem_Iic]
  push_cast
  rcases le_or_gt t 1 with h2 | h2
  · rw [if_pos h2, if_pos (by linarith), abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · rcases le_or_gt t 2 with h3 | h3
    · rw [if_neg (not_le.mpr h2), if_pos h3, abs_of_pos (by linarith), max_eq_right (by linarith)]
      ring
    · rw [if_neg (not_le.mpr h2), if_neg (not_le.mpr h3), abs_of_pos (by linarith), max_eq_left (by linarith)]
      ring

theorem kL_eval (x : ℝ) :
    (1 / 861791958348517478371025328537600000000000 : ℝ) * evalP kL (16 * x) =
      ∑ n ∈ Finset.range 26, kcoef n * x ^ n := by
  simp only [kL, evalP_cons, evalP_nil, Finset.sum_range_succ, Finset.sum_range_zero, kcoef]
  push_cast
  ring

theorem jfun_half_case {i : ℕ} (σ : ℝ → ℝ) (p : List ℤ) (hj : jfun i = onHalf σ)
    (hp : Mom.pfs.getD (pfIdx i) [] = [(8, p)]) (hσ : ∀ x, σ x = (pfScale i : ℝ) * evalP p (16 * x))
    {x : ℝ} (hx : 0 < x) : jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (16 * x) := by
  rw [hj, hp]
  simp only [onHalf, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Set.indicator_apply, Set.mem_Iic]
  by_cases h : x ≤ 1 / 2
  · rw [if_pos ⟨hx, h⟩, if_pos (by push_cast; linarith), hσ]
  · rw [if_neg (fun h' => h h'.2), if_neg (by push_cast; intro h'; exact h (by linarith)), mul_zero]

theorem hat_pos {m : ℕ} (hm : m ≠ 0) (x : ℝ) : hat 16 m x = max 0 (1 - |16 * x - m|) := by
  simp [hat, hm]

theorem jfun_hat_case {i m : ℕ} (hj : jfun i = hat 16 m) (hp : Mom.pfs.getD (pfIdx i) [] = hatPieces m)
    (hs : pfScale i = 1) (hm : 2 ≤ m) (x : ℝ) :
    jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (16 * x) := by
  rw [hj, hp, hs, pv_hatPieces hm, hat_pos (by omega)]
  simp

theorem jfun_q : jfun 23 = fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0 := rfl

local instance : DecidableEq Int := Int.decEq

theorem jfun_pv {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 24) {x : ℝ} (hx : 0 < x) :
    jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (16 * x) := by
  obtain ⟨h1, h2⟩ := hi
  have hx' : 0 ≤ 16 * x := by linarith
  interval_cases i
  · exact jfun_half_case (fun _ => 1) [1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => u) [0, 1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) [192, 8, -1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => u ^ 3) [0, 0, 0, 1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  all_goals try omega
  ·
    have hj : jfun 8 = hat 16 0 := rfl
    have hp : Mom.pfs.getD (pfIdx 8) [] = [(1, [1, -1])] := by rfl
    rw [hj, hp]
    simp only [hat, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalP_cons, evalP_nil,
      Set.indicator_apply, Set.mem_Iic, if_true]
    norm_num [pfScale]
    by_cases h : x ≤ 1 / 16
    · rw [if_pos ⟨hx, h⟩, if_pos (by linarith)]
      ring
    · rw [if_neg (fun h' => h h'.2), if_neg (by intro h'; exact h (by linarith))]
  ·
    have hj : jfun 9 = hat 16 1 := rfl
    have hp : Mom.pfs.getD (pfIdx 9) [] = [(1, [-2, 2]), (2, [2, -1])] := by rfl
    rw [hj, hp, pv_hat1 hx', hat_pos (by norm_num)]
    norm_num [pfScale]
  · exact jfun_hat_case (m := 2) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 3) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 4) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 5) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 6) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 8) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 9) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 10) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 11) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 12) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 13) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 14) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  · exact jfun_hat_case (m := 15) rfl (by rfl) (by norm_num [pfScale]) (by decide) x
  ·
    have hp : Mom.pfs.getD (pfIdx 23) [] = [(16, kL)] := by rfl
    rw [jfun_q, hp]
    simp only [if_pos hx, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Set.indicator_apply,
      Set.mem_Iic]
    by_cases h : x ≤ 1
    · rw [phi00_eq hx.le h, if_pos (by push_cast; linarith), ← kL_eval]
      norm_num [pfScale]
    · rw [phiW_eq_zero W16 one_pos 0 0 (by rw [abs_of_pos hx]; exact not_le.mp h),
        if_neg (by push_cast; intro h'; exact h (by linarith))]
      simp

theorem setIntegral_Ici_mul16 (G : ℝ → ℝ) :
    ∫ x in Set.Ici (0 : ℝ), x * G (16 * x) = (1 / 256) * ∫ t in Set.Ici (0 : ℝ), t * G t := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  have e : ∀ x : ℝ, x * G (16 * x) = (1 / 16) * ((16 * x) * G (16 * x)) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => t * G t) 0 (by norm_num : (0 : ℝ) < 16)]
  simp only [mul_zero, smul_eq_mul]
  ring

theorem pfIdx_lt {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 24) : pfIdx i < 20 := by
  unfold pfIdx; split_ifs <;> omega

theorem wts_hw : ∀ n, n < Mom.wts.length → (Mom.wts.getD n 0 : ℝ) * ((n : ℝ) + 2) = 3099044504245996706400 := by
  intro n hn
  rw [wts_len] at hn
  have h := wts_ok n hn
  exact_mod_cast h

theorem pfs_len_ok (a : ℕ) (ha : a < 20) : ∀ x ∈ Mom.pfs.getD a [], x.2.length ≤ 26 := pfs_deg a ha

theorem jfun_mul_eq {i j : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 24) (hj : (j < 4 ∨ 8 ≤ j) ∧ j < 24) :
    ∫ x in Set.Ici (0 : ℝ), x * (jfun i x * jfun j x) =
      (pfScale i : ℝ) * pfScale j * ∫ x in Set.Ici (0 : ℝ), x * (pv (Mom.pfs.getD (pfIdx i) []) (16 * x) *
        pv (Mom.pfs.getD (pfIdx j) []) (16 * x)) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  · rw [jfun_pv hi h0, jfun_pv hj h0]; ring

theorem jfun_eq1 {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 24) :
    ∫ x in Set.Ici (0 : ℝ), x * jfun i x =
      (pfScale i : ℝ) * ∫ x in Set.Ici (0 : ℝ), x * pv (Mom.pfs.getD (pfIdx i) []) (16 * x) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  · rw [jfun_pv hi h0]; ring

end MJ

theorem I1_eq {i j : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 24) (hj : (j < 4 ∨ 8 ≤ j) ∧ j < 24) :
    I1 i j = ((pfScale i * pfScale j * ((Mom.tblI.getD (pfIdx i) []).getD (pfIdx j) 0 : ℤ) / (256 * LCq) : ℚ) : ℝ) := by
  have hs := MJ.oneP_sound Mom.wts 3099044504245996706400 MJ.wts_hw (Mom.pfs.getD (pfIdx i) [])
    (Mom.pfs.getD (pfIdx j) []) (fun x hx y hy => by
      rw [MJ.wts_len]
      have := MJ.pfs_len_ok _ (MJ.pfIdx_lt hi) x hx
      have := MJ.pfs_len_ok _ (MJ.pfIdx_lt hj) y hy
      omega)
  rw [← MJ.tblI_ok _ (MJ.pfIdx_lt hi) _ (MJ.pfIdx_lt hj)] at hs
  unfold I1
  rw [MJ.jfun_mul_eq hi hj, MJ.setIntegral_Ici_mul16 (fun t => MJ.pv (Mom.pfs.getD (pfIdx i) []) t *
    MJ.pv (Mom.pfs.getD (pfIdx j) []) t)]
  have hI : ∫ t in Set.Ici (0 : ℝ), t * (MJ.pv (Mom.pfs.getD (pfIdx i) []) t * MJ.pv (Mom.pfs.getD (pfIdx j) []) t) =
      (((Mom.tblI.getD (pfIdx i) []).getD (pfIdx j) 0 : ℤ) : ℝ) / 3099044504245996706400 := by
    rw [← hs]; field_simp
  rw [hI, LCq]
  push_cast
  ring

theorem M1_eq {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 24) :
    M1 i = ((pfScale i * (Mom.tblJ.getD (pfIdx i) 0 : ℤ) / (256 * LCq) : ℚ) : ℝ) := by
  have hs := MJ.meanP_sound Mom.wts 3099044504245996706400 MJ.wts_hw (Mom.pfs.getD (pfIdx i) [])
    (fun x hx => by
      rw [MJ.wts_len]
      have := MJ.pfs_len_ok _ (MJ.pfIdx_lt hi) x hx
      omega)
  rw [← MJ.tblJ_ok _ (MJ.pfIdx_lt hi)] at hs
  unfold M1
  rw [MJ.jfun_eq1 hi, MJ.setIntegral_Ici_mul16 (fun t => MJ.pv (Mom.pfs.getD (pfIdx i) []) t)]
  have hI : ∫ t in Set.Ici (0 : ℝ), t * MJ.pv (Mom.pfs.getD (pfIdx i) []) t =
      ((Mom.tblJ.getD (pfIdx i) 0 : ℤ) : ℝ) / 3099044504245996706400 := by
    rw [← hs]; field_simp
  rw [hI, LCq]
  push_cast
  ring

end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomWords

section Src_Distinct67_WPF_MomDirichlet

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MA

theorem beta_nat (m k : ℕ) (z : ℝ) :
    ∫ x in (0:ℝ)..z, x ^ m * (z - x) ^ k =
      (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial * z ^ (m + k + 1) := by
  induction k generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, integral_pow, Nat.factorial_zero, Nat.cast_one, add_zero]
    rw [Nat.factorial_succ]
    have : (m.factorial : ℝ) ≠ 0 := by positivity
    push_cast
    field_simp
    ring
  | succ k ih =>
    have hd1 : ∀ x ∈ Set.uIcc (0:ℝ) z, HasDerivAt (fun x => (z - x) ^ (k + 1))
        (-((k + 1 : ℝ) * (z - x) ^ k)) x := by
      intro x _
      have := (hasDerivAt_pow (k + 1) (z - x)).comp x ((hasDerivAt_id x).const_sub z)
      refine this.congr_deriv ?_
      simp
    have hd2 : ∀ x ∈ Set.uIcc (0:ℝ) z, HasDerivAt (fun x : ℝ => x ^ (m + 1) / (m + 1)) (x ^ m) x := by
      intro x _
      have := (hasDerivAt_pow (m + 1) x).div_const ((m : ℝ) + 1)
      refine this.congr_deriv ?_
      have : ((m : ℝ) + 1) ≠ 0 := by positivity
      simp only [add_tsub_cancel_right]
      push_cast
      field_simp
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul hd1 hd2
      (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop)
    simp only [sub_self, zero_pow (Nat.succ_ne_zero k), zero_mul, ne_eq, add_eq_zero, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div, mul_zero, sub_zero, zero_sub] at h
    have e1 : (∫ x in (0:ℝ)..z, x ^ m * (z - x) ^ (k + 1)) = ∫ x in (0:ℝ)..z, (z - x) ^ (k + 1) * x ^ m := by
      congr 1; funext x; ring
    have e2 : (∫ x in (0:ℝ)..z, -((k + 1 : ℝ) * (z - x) ^ k) * (x ^ (m + 1) / (m + 1))) =
        -((k + 1 : ℝ) / (m + 1)) * ∫ x in (0:ℝ)..z, x ^ (m + 1) * (z - x) ^ k := by
      rw [← intervalIntegral.integral_const_mul]
      congr 1; funext x; ring
    rw [e1, h, e2, ih (m + 1)]
    rw [show m + 1 + k + 1 = m + (k + 1) + 1 by ring]
    rw [Nat.factorial_succ m, Nat.factorial_succ k]
    have : ((m : ℝ) + 1) ≠ 0 := by positivity
    push_cast
    field_simp

theorem conv_pow (m k : ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ) (C R : ℝ) (hC : ∀ y, |φ y| ≤ C)
    (hR : ∀ y, R < y → φ y = 0) :
    ∫ x in Set.Ici (0:ℝ), x ^ m * ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) =
      (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial *
        ∫ z in Set.Ici (0:ℝ), z ^ (m + k + 1) * φ z := by
  set G : ℝ → ℝ → ℝ := fun x z => if 0 ≤ x ∧ x ≤ z then x ^ m * ((z - x) ^ k * φ z) else 0 with hG
  have hin : ∀ x, ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) =
      ∫ z, if x ≤ z then (z - x) ^ k * φ z else 0 := by
    intro x
    rw [← integral_indicator measurableSet_Ici, ← integral_sub_right_eq_self _ x]
    congr 1; funext z
    by_cases hz : x ≤ z
    · rw [Set.indicator_of_mem (show z - x ∈ Set.Ici 0 from sub_nonneg.mpr hz), if_pos hz]
      simp
    · rw [Set.indicator_of_notMem (show z - x ∉ Set.Ici 0 from fun h => hz (sub_nonneg.mp h)), if_neg hz]
  have h1 : ∫ x in Set.Ici (0:ℝ), x ^ m * ∫ y in Set.Ici (0:ℝ), y ^ k * φ (x + y) = ∫ x, ∫ z, G x z := by
    rw [← integral_indicator measurableSet_Ici]
    congr 1; funext x
    by_cases hx : 0 ≤ x
    · rw [Set.indicator_of_mem (show x ∈ Set.Ici 0 from hx), hin x, ← integral_const_mul]
      congr 1; funext z
      by_cases hz : x ≤ z
      · simp [G, hx, hz]
      · simp [G, hz]
    · rw [Set.indicator_of_notMem (show x ∉ Set.Ici 0 from hx)]
      simp [G, hx]
  have hR0 : ∀ x z, G x z ≠ 0 → 0 ≤ x ∧ x ≤ max R 0 ∧ 0 ≤ z ∧ z ≤ max R 0 := by
    intro x z h
    simp only [G] at h
    split_ifs at h with hxz
    · have hφz : φ z ≠ 0 := fun h0 => h (by rw [h0]; ring)
      have hz : z ≤ R := by
        by_contra hc
        exact hφz (hR z (not_le.mp hc))
      exact ⟨hxz.1, le_max_of_le_left (hxz.2.trans hz), hxz.1.trans hxz.2, le_max_of_le_left hz⟩
    · exact absurd rfl h
  have hint : Integrable (Function.uncurry G) (volume.prod volume) := by
    set R' := max R 0
    set B : Set (ℝ × ℝ) := Set.Icc (0, 0) (R', R')
    have hgi : Integrable (B.indicator fun _ => R' ^ m * (R' ^ k * C)) (volume.prod volume) :=
      (integrableOn_const (C := R' ^ m * (R' ^ k * C)) (isCompact_Icc.measure_lt_top).ne).integrable_indicator
        measurableSet_Icc
    have hmeas : Measurable (Function.uncurry G) := by
      have hs : MeasurableSet {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ p.2} :=
        (measurableSet_le measurable_const measurable_fst).inter (measurableSet_le measurable_fst measurable_snd)
      refine Measurable.ite hs ?_ measurable_const
      exact (measurable_fst.pow_const m).mul (((measurable_snd.sub measurable_fst).pow_const k).mul
        (hφ.comp measurable_snd))
    refine Integrable.mono' hgi hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    by_cases h0 : Function.uncurry G p = 0
    · rw [h0, norm_zero]
      by_cases hp : p ∈ B
      · rw [Set.indicator_of_mem hp]
        have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
        have hR' : 0 ≤ R' := le_max_right _ _
        positivity
      · rw [Set.indicator_of_notMem hp]
    · obtain ⟨hx0, hxR, hz0, hzR⟩ := hR0 p.1 p.2 h0
      have hp : p ∈ B := ⟨⟨hx0, hz0⟩, ⟨hxR, hzR⟩⟩
      rw [Set.indicator_of_mem hp, Real.norm_eq_abs]
      simp only [Function.uncurry, G] at h0 ⊢
      split_ifs at h0 ⊢ with hxz
      · rw [abs_mul, abs_mul]
        have hxz' : 0 ≤ p.2 - p.1 := sub_nonneg.mpr hxz.2
        have hzx : p.2 - p.1 ≤ R' := by linarith
        refine mul_le_mul ?_ (mul_le_mul ?_ (hC _) (abs_nonneg _) ?_) (by positivity) ?_
        · rw [abs_pow, abs_of_nonneg hx0]; exact pow_le_pow_left₀ hx0 hxR m
        · rw [abs_pow, abs_of_nonneg hxz']; exact pow_le_pow_left₀ hxz' hzx k
        · exact pow_nonneg (le_max_right _ _) k
        · exact pow_nonneg (le_max_right _ _) m
      · exact absurd rfl h0
  have h2 : ∀ z, ∫ x, G x z = if 0 ≤ z then (m.factorial : ℝ) * k.factorial / (m + k + 1).factorial *
      (z ^ (m + k + 1) * φ z) else 0 := by
    intro z
    have e : (fun x => G x z) = (Set.Icc 0 z).indicator (fun x => x ^ m * (z - x) ^ k * φ z) := by
      funext x
      simp only [G, Set.indicator, Set.mem_Icc]
      split_ifs <;> ring
    rw [e, integral_indicator measurableSet_Icc]
    split_ifs with hz
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hz, intervalIntegral.integral_mul_const,
        beta_nat]
      ring
    · rw [Set.Icc_eq_empty (by simpa using hz), Measure.restrict_empty, integral_zero_measure]
  rw [h1, integral_integral_swap hint, ← integral_indicator measurableSet_Ici, ← integral_const_mul]
  congr 1; funext z
  rw [h2 z]
  by_cases hz : 0 ≤ z
  · rw [if_pos hz, Set.indicator_of_mem (show z ∈ Set.Ici 0 from hz)]
  · rw [if_neg hz, Set.indicator_of_notMem (show z ∉ Set.Ici 0 from hz), mul_zero]

end Distinct67.WPF.MA

namespace Distinct67.WPF.Raw

theorem dirichlet_sum (d : ℕ) (n : Fin (d + 1) → ℕ) (φ : ℝ → ℝ) (hφ : Measurable φ) (hb : ∃ C, ∀ y, |φ y| ≤ C)
    (hs : ∃ R, ∀ y, R < y → φ y = 0) :
    ∫ v in Set.Ici (0 : Fin (d + 1) → ℝ), (∏ i, v i ^ n i) * φ (∑ i, v i) =
      (∏ i, ((n i).factorial : ℝ)) / (((∑ i, n i) + d).factorial : ℝ) *
        ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ i, n i) + d) * φ y := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨R, hR⟩ := hs
  induction d generalizing φ C R with
  | zero =>
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Fin.sum_univ_succ, Fin.sum_univ_zero, mul_one, add_zero]
    rw [div_self (by positivity), one_mul]
    have hp := volume_preserving_funUnique (Fin 1) ℝ
    have hpre : Set.Ici (0 : Fin 1 → ℝ) = (MeasurableEquiv.funUnique (Fin 1) ℝ) ⁻¹' Set.Ici 0 := by
      ext v
      simp only [Set.mem_Ici, Set.mem_preimage, MeasurableEquiv.funUnique_apply, Pi.le_def, Pi.zero_apply]
      constructor
      · intro h; exact h _
      · intro h i; rw [Subsingleton.elim i default]; exact h
    rw [hpre]
    exact hp.setIntegral_preimage_emb (MeasurableEquiv.measurableEmbedding _) (fun y => y ^ n 0 * φ y) _
  | succ d ih =>
    set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 2) => ℝ) 0 with he
    have hp : MeasurePreserving e volume (volume.prod volume) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (d + 2) => (volume : Measure ℝ)) 0
    set F : (Fin (d + 2) → ℝ) → ℝ := fun v => (∏ i, v i ^ n i) * φ (∑ i, v i) with hF
    have hFe : ∀ p : ℝ × (Fin (d + 1) → ℝ), F (e.symm p) =
        p.1 ^ n 0 * ((∏ j, p.2 j ^ n j.succ) * φ (p.1 + ∑ j, p.2 j)) := by
      intro p
      simp only [F, he, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero]
      simp [Fin.prod_univ_succ, Fin.sum_univ_succ, mul_assoc]
    have hpre : Set.Ici (0 : Fin (d + 2) → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
      ext v
      simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, he, MeasurableEquiv.piFinSuccAbove_apply,
        Pi.le_def, Pi.zero_apply]
      constructor
      · intro h; exact ⟨h 0, fun j => h _⟩
      · intro h i
        refine Fin.cases ?_ (fun j => ?_) i
        · exact h.1
        · exact h.2 j
    have hint : IntegrableOn F (Set.Ici 0) := by
      set R' := max R 0
      have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
      have hG : IntegrableOn ((Set.Ici (0 : Fin (d + 2) → ℝ)).indicator F) (Set.Ici 0) := by
        refine integrableOn_Ici_of_bdd (C := R' ^ (∑ i, n i) * C) (R := R') ?_ (fun v hv => ?_) (fun v hv => ?_)
        · refine (Measurable.indicator ?_ measurableSet_Ici).aestronglyMeasurable
          exact (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _).mul
            (hφ.comp (Finset.measurable_sum _ fun i _ => measurable_pi_apply i))
        · by_cases hv0 : v ∈ Set.Ici 0
          · rw [Set.indicator_of_mem hv0]
            simp only [F, abs_mul, Finset.abs_prod, abs_pow]
            refine mul_le_mul ?_ (hC _) (abs_nonneg _) (by positivity)
            rw [← Finset.prod_pow_eq_pow_sum]
            exact Finset.prod_le_prod (fun i _ => by positivity) fun i _ =>
              pow_le_pow_left₀ (abs_nonneg _) (by rw [abs_of_nonneg (hv i).1]; exact (hv i).2) _
          · rw [Set.indicator_of_notMem hv0, abs_zero]; positivity
        · have hv0 : v ∈ Set.Ici 0 := by
            by_contra h; exact hv (Set.indicator_of_notMem h _)
          rw [Set.indicator_of_mem hv0] at hv
          have hφv : φ (∑ i, v i) ≠ 0 := fun h0 => hv (by simp only [F, h0, mul_zero])
          have hsum : ∑ i, v i ≤ R := by
            by_contra hc; exact hφv (hR _ (not_le.mp hc))
          intro i
          refine ⟨hv0 i, le_max_of_le_left (le_trans ?_ hsum)⟩
          exact Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
      exact (integrableOn_congr_fun (fun v hv => Set.indicator_of_mem hv F) measurableSet_Ici).mp hG
    have hint' : IntegrableOn (fun p => F (e.symm p)) (Set.Ici 0 ×ˢ Set.Ici 0) (volume.prod volume) := by
      rw [← hp.integrableOn_comp_preimage e.measurableEmbedding, ← hpre]
      convert hint using 1
      funext v; simp
    have step1 : ∫ v in Set.Ici (0 : Fin (d + 2) → ℝ), F v =
        ∫ x in Set.Ici (0:ℝ), ∫ u in Set.Ici (0 : Fin (d + 1) → ℝ), F (e.symm (x, u)) := by
      rw [← setIntegral_prod _ hint', ← hp.setIntegral_preimage_emb e.measurableEmbedding, ← hpre]
      simp
    have step2 : ∀ x, ∫ u in Set.Ici (0 : Fin (d + 1) → ℝ), F (e.symm (x, u)) =
        x ^ n 0 * ((∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) := by
      intro x
      simp only [hFe]
      rw [integral_const_mul]
      congr 1
      exact ih (fun j => n j.succ) (fun y => φ (x + y)) (hφ.comp (measurable_const_add x)) C (fun y => hC _)
        (R - x) (fun y hy => hR _ (by linarith))
    rw [step1]
    simp only [step2]
    have step3 : ∀ x, x ^ n 0 * ((∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) =
        (∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ)) / (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) *
          (x ^ n 0 * ∫ y in Set.Ici (0 : ℝ), y ^ ((∑ j : Fin (d + 1), n j.succ) + d) * φ (x + y)) := fun x => by ring
    simp only [step3]
    rw [integral_const_mul, MA.conv_pow _ _ φ hφ C R hC hR]
    have hP : ∏ i, ((n i).factorial : ℝ) = (n 0).factorial * ∏ j : Fin (d + 1), ((n j.succ).factorial : ℝ) :=
      Fin.prod_univ_succ _
    have hS : ∑ i, n i = n 0 + ∑ j : Fin (d + 1), n j.succ := Fin.sum_univ_succ _
    rw [hP, hS]
    rw [show n 0 + ((∑ j : Fin (d + 1), n j.succ) + d) + 1 = n 0 + ∑ j : Fin (d + 1), n j.succ + (d + 1) by ring]
    have h1 : (((∑ j : Fin (d + 1), n j.succ) + d).factorial : ℝ) ≠ 0 := by positivity
    field_simp

end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomDirichlet

section Src_Distinct67_WPF_MomJSPerm

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MJ

def permL (I : ℕ → ℕ → ℝ) : List ℕ → List ℕ → ℝ
  | [], C => if C = [] then 1 else 0
  | a :: A, C => ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j)

theorem permL_nil (I : ℕ → ℕ → ℝ) (C : List ℕ) : permL I [] C = if C = [] then 1 else 0 := by
  simp [permL]

theorem permL_cons (I : ℕ → ℕ → ℝ) (a : ℕ) (A C : List ℕ) :
    permL I (a :: A) C = ∑ j ∈ Finset.range C.length, I a (C.getD j 0) * permL I A (C.eraseIdx j) := by
  simp [permL]

theorem permL_len_ne (I : ℕ → ℕ → ℝ) : ∀ (A C : List ℕ), A.length ≠ C.length → permL I A C = 0
  | [], C, h => by
    rw [permL_nil, if_neg]
    intro hC
    subst hC
    exact h rfl
  | a :: A, C, h => by
    rw [permL_cons]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [permL_len_ne I A (C.eraseIdx j) (by
      rw [List.length_eraseIdx_of_lt hj']
      simp only [List.length_cons] at h
      omega), mul_zero]

theorem getD_mem {l : List ℕ} {j : ℕ} (hj : j < l.length) : l.getD j 0 ∈ l := by
  rw [List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem hj

theorem prod_map_eraseIdx (s : ℕ → ℝ) : ∀ (l : List ℕ) (j : ℕ), j < l.length →
    (l.map s).prod = s (l.getD j 0) * ((l.eraseIdx j).map s).prod
  | [], j, h => by simp at h
  | a :: l, 0, _ => by simp
  | a :: l, j + 1, h => by
    simp only [List.map_cons, List.prod_cons, List.getD_cons_succ, List.eraseIdx_cons_succ]
    rw [prod_map_eraseIdx s l j (by simp at h; omega)]
    ring

theorem permL_scale (I T : ℕ → ℕ → ℝ) (s : ℕ → ℝ) (D : ℝ) :
    ∀ (A C : List ℕ), (∀ x ∈ A, ∀ y ∈ C, I x y = s x * s y * T x y / D) →
      permL I A C = (A.map s).prod * (C.map s).prod * permL T A C / D ^ A.length
  | [], C, _ => by
    rw [permL_nil, permL_nil]
    split_ifs with hC
    · subst hC; simp
    · simp
  | a :: A, C, h => by
    rw [permL_cons, permL_cons, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [h a List.mem_cons_self _ (getD_mem hj'),
      permL_scale I T s D A (C.eraseIdx j) (fun x hx y hy => h x (List.mem_cons_of_mem a hx) y
        (List.mem_of_mem_eraseIdx hy)), prod_map_eraseIdx s C j hj']
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ]
    ring

theorem getD_map0 (g : ℕ → ℕ) (hg : g 0 = 0) (C : List ℕ) (j : ℕ) : (C.map g).getD j 0 = g (C.getD j 0) := by
  induction C generalizing j with
  | nil => simp [hg]
  | cons c C ih =>
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.getD_cons_succ]
      exact ih j

theorem permL_map (T : ℕ → ℕ → ℝ) (g : ℕ → ℕ) (hg : g 0 = 0) :
    ∀ (A C : List ℕ), permL T (A.map g) (C.map g) = permL (fun x y => T (g x) (g y)) A C
  | [], C => by
    rw [List.map_nil, permL_nil, permL_nil]
    simp
  | a :: A, C => by
    rw [List.map_cons, permL_cons, permL_cons, List.length_map]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [List.eraseIdx_map, permL_map T g hg A (C.eraseIdx j), getD_map0 g hg]

theorem len_eq (l : List ℕ) : Mom.len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem rapp_eq (pre l : List ℕ) : Mom.rapp pre l = pre.reverse ++ l := by
  induction pre generalizing l with
  | nil => rfl
  | cons a pre ih =>
    show Mom.rapp pre (a :: l) = _
    rw [ih]
    simp

def picksGo (F : ℕ → List ℕ → ℤ) (C : List ℕ) : List ℕ → ℤ :=
  List.rec (motive := fun _ => List Nat → Int) (fun _ => 0)
    (fun c C' ih pre => Int.add (F c (Mom.rapp pre C')) (ih (c :: pre))) C

theorem picksGo_eq (F : ℕ → List ℕ → ℤ) (C pre : List ℕ) :
    picksGo F C pre = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (pre.reverse ++ C.eraseIdx j) := by
  induction C generalizing pre with
  | nil => rfl
  | cons c C ih =>
    show F c (Mom.rapp pre C) + picksGo F C (c :: pre) = _
    rw [ih, rapp_eq, List.length_cons, Finset.sum_range_succ', add_comm]
    simp

theorem picks_eq (F : ℕ → List ℕ → ℤ) (C : List ℕ) :
    Mom.picks F C = ∑ j ∈ Finset.range C.length, F (C.getD j 0) (C.eraseIdx j) := by
  show picksGo F C [] = _
  rw [picksGo_eq]
  simp

theorem lgetI_eq (l : List ℤ) (k : ℕ) : Mom.lgetI l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

theorem lgetL_eq (l : List (List ℤ)) (k : ℕ) : Mom.lgetL l k = l.getD k [] := by
  induction l generalizing k with
  | nil => cases k <;> rfl
  | cons a l ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih k

def tget (TI : List (List ℤ)) (p q : ℕ) : ℝ := ((TI.getD p []).getD q 0 : ℤ)

theorem perm_eq (TI : List (List ℤ)) : ∀ (A C : List ℕ), (Mom.perm TI A C : ℝ) = permL (tget TI) A C
  | [], C => by
    rw [permL_nil]
    cases C with
    | nil => show ((1 : ℤ) : ℝ) = _; simp
    | cons c C => show ((0 : ℤ) : ℝ) = _; simp
  | a :: A, C => by
    show ((Mom.picks (fun c C' => Int.mul (Mom.lgetI (Mom.lgetL TI a) c) (Mom.perm TI A C')) C : ℤ) : ℝ) = _
    rw [picks_eq, permL_cons]
    simp only [show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl]
    push_cast
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [perm_eq TI A (C.eraseIdx j), lgetI_eq, lgetL_eq]
    rfl

theorem beq_eq_decide (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Nat.beq_refl]
  · rw [decide_eq_false h]
    cases h' : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true h') h

theorem pairN_eq (TI : List (List ℤ)) (TJ : List ℤ) (A C : List ℕ) :
    Mom.pairN TI TJ A C =
      if A.length = C.length then Mom.perm TI A C
      else if A.length = C.length + 1 then
        -(∑ j ∈ Finset.range A.length, TJ.getD (A.getD j 0) 0 * Mom.perm TI (A.eraseIdx j) C)
      else if C.length = A.length + 1 then
        -(∑ j ∈ Finset.range C.length, TJ.getD (C.getD j 0) 0 * Mom.perm TI A (C.eraseIdx j))
      else 0 := by
  unfold Mom.pairN
  simp only [len_eq, beq_eq_decide, Nat.succ_eq_add_one, Bool.cond_decide, picks_eq, lgetI_eq,
    show ∀ x y : ℤ, Int.mul x y = x * y from fun _ _ => rfl, show ∀ x : ℤ, Int.neg x = -x from fun _ => rfl]

end Distinct67.WPF.MJ
end
end Src_Distinct67_WPF_MomJSPerm

section Src_Distinct67_WPF_MomJSBox

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.Raw

open B16 Distinct67.WPF.MJ

namespace MJ

structure Nice (σ : ℝ → ℝ) : Prop where
  meas : Measurable σ
  bdd : ∃ C, ∀ x, |σ x| ≤ C
  supp : ∀ x, σ x ≠ 0 → 0 ≤ x ∧ x ≤ 1

theorem jfun_nice (i : ℕ) : Nice (jfun i) := by
  have hr := letterOf_regular i
  unfold jfun
  revert hr
  cases letterOf i with
  | J σ len =>
    intro hr
    obtain ⟨-, hle, hreg, hsupp⟩ := hr
    refine ⟨?_, ?_, ?_⟩
    · exact hreg.meas.comp (Measurable.of_eval fun _ => measurable_id)
    · obtain ⟨C, hC⟩ := hreg.bdd
      exact ⟨C, fun x => hC fun _ => x⟩
    · intro x hx
      obtain ⟨h1, h2⟩ := hsupp x hx
      exact ⟨h1, h2.trans hle⟩
  | A d K len =>
    intro _
    exact ⟨measurable_const, ⟨0, fun _ => by simp⟩, fun x hx => absurd rfl hx⟩

structure KGood {n : ℕ} (G : (Fin n → ℝ) → ℝ) : Prop where
  meas : Measurable G
  bdd : ∃ C, ∀ u, |G u| ≤ C
  supp : ∀ u, G u ≠ 0 → ∀ i, 0 ≤ u i ∧ u i ≤ 1

theorem jprod_good (σs : List (ℝ → ℝ)) (hσ : ∀ σ ∈ σs, Nice σ) (n : ℕ) : KGood ((jprod σs).f n) := by
  by_cases hn : n = σs.length
  · subst hn
    have e : (jprod σs).f σs.length = fun u => ∑ π : Equiv.Perm (Fin σs.length), ∏ i, σs.get i (u (π i)) :=
      funext (jprod_f_self σs)
    rw [e]
    have hn' : ∀ i : Fin σs.length, Nice (σs.get i) := fun i => hσ _ (List.get_mem σs i)
    refine ⟨?_, ?_, ?_⟩
    · exact Finset.measurable_sum _ fun π _ =>
        Finset.measurable_prod _ fun i _ => (hn' i).meas.comp (measurable_pi_apply _)
    · choose C hC using fun i => (hn' i).bdd
      refine ⟨∑ _π : Equiv.Perm (Fin σs.length), ∏ i, C i, fun u => ?_⟩
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun π _ => ?_)
      rw [Finset.abs_prod]
      exact Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => hC i _
    · intro u hu k
      obtain ⟨π, -, hπ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
      have h1 := Finset.prod_ne_zero_iff.mp hπ (π.symm k) (Finset.mem_univ _)
      have h2 := (hn' (π.symm k)).supp _ h1
      simpa using h2
  · have e : (jprod σs).f n = fun _ => 0 := funext fun u => jprod_f_ne σs hn u
    rw [e]
    exact ⟨measurable_const, ⟨0, fun _ => by simp⟩, fun u hu => absurd rfl hu⟩

theorem jprod_symm (σs : List (ℝ → ℝ)) {n : ℕ} (π : Equiv.Perm (Fin n)) (u : Fin n → ℝ) :
    (jprod σs).f n (fun i => u (π i)) = (jprod σs).f n u := by
  by_cases hn : n = σs.length
  · subst hn
    rw [jprod_f_self, jprod_f_self]
    exact Equiv.sum_comp (Equiv.mulLeft π) (fun ρ => ∏ i, σs.get i (u (ρ i)))
  · rw [jprod_f_ne σs hn, jprod_f_ne σs hn]

theorem jprod_rowLast (F : ℕ → ℝ → ℝ) (A : List ℕ) (n : ℕ) (u : Fin (n + 1) → ℝ) :
    (jprod (A.map F)).f (n + 1) u =
      ∑ j ∈ Finset.range A.length, F (A.getD j 0) (u (Fin.last n)) *
        (jprod ((A.eraseIdx j).map F)).f n (Fin.init u) := by
  induction A generalizing n with
  | nil => simp [jprod_nil, Kern.one_f]
  | cons a A ih =>
    rw [List.map_cons, jprod_cons, jk_mul_f_succ, Fin.sum_univ_castSucc, List.length_cons,
      Finset.sum_range_succ']
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.eraseIdx_cons_zero, List.eraseIdx_cons_succ,
      List.map_cons, jprod_cons, Fin.succAbove_last]
    congr 1
    cases n with
    | zero =>
      simp only [Finset.univ_eq_empty, Finset.sum_empty]
      symm
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [jk_mul_f_zero, mul_zero]
    | succ m =>
      have h1 : ∀ b : Fin (m + 1), (jprod (A.map F)).f (m + 1) (fun k => u ((Fin.castSucc b).succAbove k)) =
          ∑ j ∈ Finset.range A.length, F (A.getD j 0) (u (Fin.last (m + 1))) *
            (jprod ((A.eraseIdx j).map F)).f m (fun k => Fin.init u (b.succAbove k)) := by
        intro b
        rw [ih]
        have hl : (Fin.castSucc b).succAbove (Fin.last m) = Fin.last (m + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last b)), Fin.succ_last]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hl]
        congr 2
        funext k
        simp [Fin.init, Fin.castSucc_succAbove_castSucc]
      simp_rw [h1, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [jk_mul_f_succ, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [Fin.init]
      ring

theorem kgood_last_init {m : ℕ} {σ : ℝ → ℝ} {G : (Fin m → ℝ) → ℝ} (hσ : Nice σ) (hG : KGood G) :
    KGood (fun u : Fin (m + 1) → ℝ => σ (u (Fin.last m)) * G (Fin.init u)) := by
  obtain ⟨B1, hB1⟩ := hσ.bdd
  obtain ⟨B2, hB2⟩ := hG.bdd
  refine ⟨(hσ.meas.comp (measurable_pi_apply _)).mul (hG.meas.comp (measurable_init m)),
    ⟨B1 * B2, fun u => ?_⟩, fun u hu i => ?_⟩
  · rw [abs_mul]
    exact mul_le_mul (hB1 _) (hB2 _) (abs_nonneg _) ((abs_nonneg _).trans (hB1 (u (Fin.last m))))
  · have h1 : σ (u (Fin.last m)) ≠ 0 := left_ne_zero_of_mul hu
    have h2 : G (Fin.init u) ≠ 0 := right_ne_zero_of_mul hu
    refine Fin.lastCases ?_ (fun k => ?_) i
    · exact hσ.supp _ h1
    · exact hG.supp _ h2 k

theorem integrable_goodR {n : ℕ} {G1 G2 : (Fin n → ℝ) → ℝ} (h1 : Measurable G1) (hb1 : ∃ C, ∀ u, |G1 u| ≤ C)
    (h2 : KGood G2) : IntegrableOn (fun u => (∏ i, u i) * (G1 u * G2 u)) (Set.Ici 0) := by
  obtain ⟨C1, hC1⟩ := hb1
  obtain ⟨C2, hC2⟩ := h2.bdd
  refine integrableOn_prod_mul (h1.mul h2.meas) (C := C1 * C2) (R := 1) (fun u => ?_)
    (fun u hu => h2.supp u (right_ne_zero_of_mul hu))
  rw [abs_mul]
  exact mul_le_mul (hC1 _) (hC2 _) (abs_nonneg _) ((abs_nonneg _).trans (hC1 u))

theorem integrable_goodL {n : ℕ} {G1 G2 : (Fin n → ℝ) → ℝ} (h1 : KGood G1) (h2 : Measurable G2)
    (hb2 : ∃ C, ∀ u, |G2 u| ≤ C) : IntegrableOn (fun u => (∏ i, u i) * (G1 u * G2 u)) (Set.Ici 0) := by
  have := integrable_goodR h2 hb2 h1
  refine this.congr_fun (fun u _ => ?_) measurableSet_Ici
  ring

theorem setIntegral_fin0 (G : (Fin 0 → ℝ) → ℝ) :
    ∫ u in Set.Ici (0 : Fin 0 → ℝ), G u = G (fun i => i.elim0) := by
  have hs : Set.Ici (0 : Fin 0 → ℝ) = Set.univ := by
    ext u
    simp only [Set.mem_Ici, Set.mem_univ, iff_true]
    exact fun i => i.elim0
  rw [hs, Measure.restrict_univ]
  have : (fun u : Fin 0 → ℝ => G u) = fun _ => G (fun i => i.elim0) :=
    funext fun u => congrArg G (Subsingleton.elim _ _)
  rw [this, integral_const]
  have h1 : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
    rw [MeasureTheory.volume_pi, Measure.pi_univ]
    simp
  simp [Measure.real, h1]

def rotTo {m : ℕ} (b : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) := (finRotate (m + 1)).trans b.cycleRange.symm

theorem rotTo_last {m : ℕ} (b : Fin (m + 1)) : rotTo b (Fin.last m) = b := by
  simp [rotTo]

theorem rotTo_castSucc {m : ℕ} (b : Fin (m + 1)) (k : Fin m) : rotTo b k.castSucc = b.succAbove k := by
  simp [rotTo, Fin.coeSucc_eq_succ]

section Box

variable (F : ℕ → ℝ → ℝ)

def I2 (a c : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * (F a x * F c x)

def M2 (a : ℕ) : ℝ := ∫ x in Set.Ici (0 : ℝ), x * F a x

variable (hF : ∀ a, Nice (F a))
include hF

theorem good_map (A : List ℕ) (n : ℕ) : KGood ((jprod (A.map F)).f n) :=
  jprod_good _ (fun σ hσ => by obtain ⟨a, -, rfl⟩ := List.mem_map.mp hσ; exact hF a) n

theorem box_eq (A : List ℕ) : ∀ (C : List ℕ) (n : ℕ),
    (n.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin n → ℝ),
      (∏ i, u i) * ((jprod (A.map F)).f n u * (jprod (C.map F)).f n u) =
      if A.length = n then permL (I2 F) A C else 0 := by
  induction A with
  | nil =>
    intro C n
    cases n with
    | zero =>
      rw [setIntegral_fin0]
      simp only [List.map_nil, jprod_nil, Kern.one_f, if_true, Nat.factorial_zero, Nat.cast_one, inv_one,
        one_mul, Finset.univ_eq_empty, Finset.prod_empty, List.length_nil, permL_nil]
      cases C with
      | nil => simp [jprod_nil, Kern.one_f]
      | cons c C => simp [List.map_cons, jprod_cons, jk_mul_f_zero]
    | succ m =>
      have h0 : ∀ u : Fin (m + 1) → ℝ, (jprod (([] : List ℕ).map F)).f (m + 1) u = 0 := fun u => by
        simp [jprod_nil, Kern.one_f]
      simp only [h0, zero_mul, mul_zero, integral_zero]
      simp
  | cons a A ih =>
    intro C n
    cases n with
    | zero =>
      have h0 : ∀ u : Fin 0 → ℝ, (jprod ((a :: A).map F)).f 0 u = 0 := fun u => by
        rw [List.map_cons, jprod_cons, jk_mul_f_zero]
      simp only [h0, zero_mul, mul_zero, integral_zero]
      simp
    | succ m =>
      have hK : KGood ((jprod (A.map F)).f m) := good_map F hF A m
      have hC : KGood ((jprod (C.map F)).f (m + 1)) := good_map F hF C (m + 1)
      obtain ⟨Ba, hBa⟩ := (hF a).bdd
      obtain ⟨BK, hBK⟩ := hK.bdd

      have e1 : ∀ u : Fin (m + 1) → ℝ,
          (∏ i, u i) * ((jprod ((a :: A).map F)).f (m + 1) u * (jprod (C.map F)).f (m + 1) u) =
            ∑ b : Fin (m + 1), (∏ i, u i) * ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) *
              (jprod (C.map F)).f (m + 1) u) := by
        intro u
        rw [List.map_cons, jprod_cons, jk_mul_f_succ, Finset.sum_mul, Finset.mul_sum]
      have hT : ∀ b : Fin (m + 1), IntegrableOn (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) * (jprod (C.map F)).f (m + 1) u))
          (Set.Ici 0) := fun b =>
        integrable_goodR ((((hF a).meas.comp (measurable_pi_apply b))).mul
          (hK.meas.comp (Measurable.of_eval fun k => measurable_pi_apply _)))
          ⟨Ba * BK, fun u => by
            rw [abs_mul]
            exact mul_le_mul (hBa _) (hBK _) (abs_nonneg _) ((abs_nonneg _).trans (hBa (u b)))⟩ hC

      have e3 : ∀ b : Fin (m + 1), ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
          ((F a (u b) * (jprod (A.map F)).f m (fun k => u (b.succAbove k))) * (jprod (C.map F)).f (m + 1) u) =
          ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
            ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u) := by
        intro b
        rw [← setIntegral_Ici_comp_perm (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u)) (rotTo b)]
        congr 1
        funext u
        have hp : ∏ i, u (rotTo b i) = ∏ i, u i := Equiv.prod_comp (rotTo b) u
        have hi : Fin.init (fun i => u (rotTo b i)) = fun k => u (b.succAbove k) := by
          funext k
          simp [Fin.init, rotTo_castSucc]
        simp only [rotTo_last]
        rw [hp, hi, jprod_symm]

      have e5 : ∀ u : Fin (m + 1) → ℝ, (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) * (jprod (C.map F)).f (m + 1) u) =
          ∑ j ∈ Finset.range C.length, (∏ i, u i) *
            ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
              (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u))) := by
        intro u
        rw [jprod_rowLast, Finset.mul_sum, Finset.mul_sum]
      have hW : ∀ j, IntegrableOn (fun u : Fin (m + 1) → ℝ => (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
            (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u)))) (Set.Ici 0) :=
        fun j => integrable_goodR (((hF a).meas.comp (measurable_pi_apply _)).mul
          (hK.meas.comp (measurable_init m)))
          ⟨Ba * BK, fun u => by
            rw [abs_mul]
            exact mul_le_mul (hBa _) (hBK _) (abs_nonneg _) ((abs_nonneg _).trans (hBa (u (Fin.last m))))⟩
          (kgood_last_init (hF _) (good_map F hF (C.eraseIdx j) m))
      have e6 : ∀ j, ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ), (∏ i, u i) *
          ((F a (u (Fin.last m)) * (jprod (A.map F)).f m (Fin.init u)) *
            (F (C.getD j 0) (u (Fin.last m)) * (jprod ((C.eraseIdx j).map F)).f m (Fin.init u))) =
          (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) * I2 F a (C.getD j 0) := by
        intro j
        rw [I2, ← setIntegral_Ici_init_last]
        congr 1
        funext w
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.init]
        ring
      have hL : ∫ u in Set.Ici (0 : Fin (m + 1) → ℝ),
          (∏ i, u i) * ((jprod ((a :: A).map F)).f (m + 1) u * (jprod (C.map F)).f (m + 1) u) =
          ((m : ℝ) + 1) * ∑ j ∈ Finset.range C.length, (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) * I2 F a (C.getD j 0) := by
        simp_rw [e1]
        rw [integral_finsetSum _ (fun b _ => hT b)]
        simp_rw [e3]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        push_cast
        congr 1
        simp_rw [e5]
        rw [integral_finsetSum _ (fun j _ => hW j)]
        simp_rw [e6]
      rw [hL]
      simp only [List.length_cons, permL_cons]
      by_cases hA : A.length = m
      · rw [if_pos (by omega), Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h := ih (C.eraseIdx j) m
        rw [if_pos hA] at h
        rw [← h, Nat.factorial_succ]
        push_cast
        have hm : (m.factorial : ℝ) ≠ 0 := by positivity
        field_simp
      · rw [if_neg (by omega)]
        have h0 : ∀ j, (∫ v in Set.Ici (0 : Fin m → ℝ), (∏ i, v i) *
            ((jprod (A.map F)).f m v * (jprod ((C.eraseIdx j).map F)).f m v)) = 0 := by
          intro j
          have h := ih (C.eraseIdx j) m
          rw [if_neg hA] at h
          have hf : ((m.factorial : ℝ))⁻¹ ≠ 0 := by positivity
          exact (mul_eq_zero.mp h).resolve_left hf
        simp [h0]

theorem box_succ (A C : List ℕ) (n : ℕ) :
    (n.factorial : ℝ)⁻¹ * ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ),
      (∏ i, w i) * ((jprod (A.map F)).f (n + 1) w * (jprod (C.map F)).f n (Fin.init w)) =
      ∑ j ∈ Finset.range A.length, M2 F (A.getD j 0) *
        (if (A.eraseIdx j).length = n then permL (I2 F) (A.eraseIdx j) C else 0) := by
  have hC := good_map F hF C n
  obtain ⟨BC, hBC⟩ := hC.bdd
  have e1 : ∀ w : Fin (n + 1) → ℝ,
      (∏ i, w i) * ((jprod (A.map F)).f (n + 1) w * (jprod (C.map F)).f n (Fin.init w)) =
      ∑ j ∈ Finset.range A.length, (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
        (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w)) := by
    intro w
    rw [jprod_rowLast, Finset.sum_mul, Finset.mul_sum]
  have hW : ∀ j, IntegrableOn (fun w : Fin (n + 1) → ℝ => (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
      (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w))) (Set.Ici 0) :=
    fun j => integrable_goodL (kgood_last_init (hF _) (good_map F hF (A.eraseIdx j) n))
      (hC.meas.comp (measurable_init n)) ⟨BC, fun w => hBC _⟩
  have e2 : ∀ j, ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ), (∏ i, w i) * ((F (A.getD j 0) (w (Fin.last n)) *
      (jprod ((A.eraseIdx j).map F)).f n (Fin.init w)) * (jprod (C.map F)).f n (Fin.init w)) =
      (∫ v in Set.Ici (0 : Fin n → ℝ), (∏ i, v i) *
        ((jprod ((A.eraseIdx j).map F)).f n v * (jprod (C.map F)).f n v)) * M2 F (A.getD j 0) := by
    intro j
    rw [M2, ← setIntegral_Ici_init_last]
    congr 1
    funext w
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.init]
    ring
  simp_rw [e1]
  rw [integral_finsetSum _ (fun j _ => hW j), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [e2, ← box_eq F hF (A.eraseIdx j) C n]
  ring

theorem permL_I2_comm (A C : List ℕ) : permL (I2 F) A C = permL (I2 F) C A := by
  by_cases h : A.length = C.length
  · have h1 := box_eq F hF A C A.length
    have h2 := box_eq F hF C A A.length
    rw [if_pos rfl] at h1
    rw [if_pos h.symm] at h2
    rw [← h1, ← h2]
    congr 2
    funext u
    ring
  · rw [permL_len_ne _ _ _ h, permL_len_ne _ _ _ (Ne.symm h)]

end Box

theorem conc_map (a : List ℕ) : Conc (jprod (a.map jfun)) a.length := by
  have := conc_jprod (a.map jfun)
  rwa [List.length_map] at this

theorem pairing_J (a b : List ℕ) (ha : isJ a = true) (hb : isJ b = true) :
    pairing (wkern a) (wkern b) =
      if a.length = b.length then permL I1 a b
      else if a.length = b.length + 1 then
        -(∑ j ∈ Finset.range a.length, M1 (a.getD j 0) * permL I1 (a.eraseIdx j) b)
      else if b.length = a.length + 1 then
        -(∑ j ∈ Finset.range b.length, M1 (b.getD j 0) * permL I1 a (b.eraseIdx j))
      else 0 := by
  rw [wkern_J ha, wkern_J hb]
  have hcA := conc_map a
  have hcB := conc_map b
  split_ifs with h1 h2 h3
  · rw [pairing_conc_eq hcA (by rw [h1]; exact hcB)]
    have := box_eq jfun jfun_nice a b a.length
    rw [if_pos rfl] at this
    exact this
  · rw [pairing_conc_succ (a := b.length) (by rw [← h2]; exact hcA) hcB, box_succ jfun jfun_nice]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (by rw [List.length_eraseIdx_of_lt (Finset.mem_range.mp hj)]; omega)]
    rfl
  · rw [pairing_comm, pairing_conc_succ (a := a.length) (by rw [← h3]; exact hcB) hcA,
      box_succ jfun jfun_nice]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos (by rw [List.length_eraseIdx_of_lt (Finset.mem_range.mp hj)]; omega),
      permL_I2_comm jfun jfun_nice]
    rfl
  · exact pairing_conc_far hcA hcB (by omega)

def validL (x : ℕ) : Prop := (x < 4 ∨ 8 ≤ x) ∧ x < 24

def Sc (a : List ℕ) : ℝ := (a.map fun x => (pfScale x : ℝ)).prod

def Dq : ℝ := 256 * 3099044504245996706400

theorem I1_num {x y : ℕ} (hx : validL x) (hy : validL y) :
    I1 x y = (pfScale x : ℝ) * pfScale y * tget Mom.tblI (pfIdx x) (pfIdx y) / Dq := by
  rw [I1_eq hx hy, tget, Dq, LCq]
  push_cast
  ring

theorem M1_num {x : ℕ} (hx : validL x) :
    M1 x = (pfScale x : ℝ) * ((Mom.tblJ.getD (pfIdx x) 0 : ℤ) : ℝ) / Dq := by
  rw [M1_eq hx, Dq, LCq]
  push_cast
  ring

theorem pfIdx_zero : pfIdx 0 = 0 := rfl

theorem permL_I1_num (a b : List ℕ) (ha : ∀ x ∈ a, validL x) (hb : ∀ y ∈ b, validL y) :
    permL I1 a b = Sc a * Sc b * (Mom.perm Mom.tblI (a.map pfIdx) (b.map pfIdx) : ℝ) / Dq ^ a.length := by
  rw [permL_scale I1 (fun x y => tget Mom.tblI (pfIdx x) (pfIdx y)) (fun x => (pfScale x : ℝ)) Dq a b
    (fun x hx y hy => I1_num (ha x hx) (hb y hy)), perm_eq, permL_map _ pfIdx pfIdx_zero]
  rfl

theorem isJ_of_valid {a : List ℕ} (ha : ∀ x ∈ a, validL x) : isJ a = true := by
  unfold isJ
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨h1, h2⟩ := ha x hx
  rw [Nat.mod_eq_of_lt h2]
  exact decide_eq_true h1

theorem Sc_eraseIdx (a : List ℕ) (j : ℕ) (hj : j < a.length) :
    Sc a = (pfScale (a.getD j 0) : ℝ) * Sc (a.eraseIdx j) :=
  prod_map_eraseIdx (fun x => (pfScale x : ℝ)) a j hj

theorem pairing_num (a b : List ℕ) (ha : ∀ x ∈ a, validL x) (hb : ∀ y ∈ b, validL y) :
    pairing (wkern a) (wkern b) =
      Sc a * Sc b * (Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx) : ℝ) / Dq ^ max a.length b.length := by
  rw [pairing_J a b (isJ_of_valid ha) (isJ_of_valid hb), pairN_eq]
  simp only [List.length_map]
  have hD : Dq ≠ 0 := by norm_num [Dq]
  split_ifs with h1 h2 h3
  · rw [permL_I1_num a b ha hb, h1, max_self]
  · rw [h2, max_eq_left (by omega)]
    push_cast
    rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < a.length := by have := Finset.mem_range.mp hj; omega
    have hv := ha _ (Distinct67.WPF.MJ.getD_mem hj')
    rw [M1_num hv, permL_I1_num (a.eraseIdx j) b (fun x hx => ha x (List.mem_of_mem_eraseIdx hx)) hb,
      List.length_eraseIdx_of_lt hj', getD_map0 pfIdx pfIdx_zero, List.eraseIdx_map, Sc_eraseIdx a j hj', h2]
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp
  · rw [h3, max_eq_right (by omega)]
    push_cast
    rw [mul_neg, neg_div, Finset.mul_sum, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' : j < b.length := by have := Finset.mem_range.mp hj; omega
    have hv := hb _ (Distinct67.WPF.MJ.getD_mem hj')
    rw [M1_num hv, permL_I1_num a (b.eraseIdx j) ha (fun x hx => hb x (List.mem_of_mem_eraseIdx hx)),
      getD_map0 pfIdx pfIdx_zero, List.eraseIdx_map, Sc_eraseIdx b j hj']
    simp only [pow_succ]
    field_simp
  · simp

end MJ

end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomJSBox

section Src_Distinct67_WPF_MomJSChk

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.Raw

open B16 Distinct67.WPF.MJ

namespace MJ

def pfDen (x : ℕ) : ℕ :=
  if x = 0 then 1 else if x = 1 then 16 else if x = 2 then 192 else if x = 3 then 4096
  else if x = 23 then 861791958348517478371025328537600000000000 else 1

def validB (x : ℕ) : Bool := (Nat.blt x 4 || Nat.ble 8 x) && Nat.blt x 24

def denW (a : List ℕ) : ℕ := (a.map pfDen).prod

def DnN : ℕ := 256 * 3099044504245996706400

def chkPair (a b : List ℕ) (x : ℤ × ℕ) (D0 : ℕ) : Bool :=
  a.all validB && b.all validB &&
    Mom.ieq (x.1 * ((2 ^ x.2 * denW a * denW b * DnN ^ max a.length b.length : ℕ) : ℤ))
      ((D0 : ℤ) * Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx))

def chkRow (a : List ℕ) (Ws : List (List ℕ)) : List (ℤ × ℕ) → Bool :=
  List.rec (motive := fun _ => List (ℤ × ℕ) → Bool)
    (fun row => List.casesOn (motive := fun _ => Bool) row true (fun _ _ => false))
    (fun b _ ih row => List.casesOn (motive := fun _ => Bool) row false
      (fun x row' => (!(isJ a && isJ b) || chkPair a b x oDen) && ih row')) Ws

def chkO (Ws : List (List ℕ)) : List (List (ℤ × ℕ)) → Bool :=
  List.rec (motive := fun _ => List (List (ℤ × ℕ)) → Bool)
    (fun rows => List.casesOn (motive := fun _ => Bool) rows true (fun _ _ => false))
    (fun a Ws' ih rows => List.casesOn (motive := fun _ => Bool) rows false
      (fun row rows' => chkRow a (a :: Ws') row && ih rows')) Ws

def chkN (l : List (List ℕ × List ℕ × (ℤ × ℕ))) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun x _ ih => chkPair x.1 x.2.1 x.2.2 nDen && ih) l

theorem ieq_eq {a b : ℤ} (h : Mom.ieq a b = true) : a = b := by
  cases a with
  | ofNat m =>
    cases b with
    | ofNat n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]
    | negSucc n => exact absurd h (by simp [Mom.ieq])
  | negSucc m =>
    cases b with
    | ofNat n => exact absurd h (by simp [Mom.ieq])
    | negSucc n =>
      have : Nat.beq m n = true := h
      rw [Nat.beq_eq] at this
      rw [this]

theorem pfDen_pos (x : ℕ) : 0 < pfDen x := by
  unfold pfDen; split_ifs <;> norm_num

theorem pfScale_eq (x : ℕ) : (pfScale x : ℝ) = 1 / (pfDen x : ℝ) := by
  unfold pfScale pfDen
  split_ifs <;> norm_num

theorem Sc_eq (a : List ℕ) : Sc a = 1 / (denW a : ℝ) := by
  induction a with
  | nil => simp [Sc, denW]
  | cons x a ih =>
    simp only [Sc, denW, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, pfScale_eq]
    push_cast
    have h1 : (pfDen x : ℝ) ≠ 0 := by exact_mod_cast (pfDen_pos x).ne'
    have h2 : ((a.map pfDen).prod : ℝ) ≠ 0 := by
      have : 0 < (a.map pfDen).prod := List.prod_pos fun y hy => by
        obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
        exact pfDen_pos z
      exact_mod_cast this.ne'
    field_simp

theorem denW_pos (a : List ℕ) : 0 < denW a :=
  List.prod_pos fun y hy => by
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
    exact pfDen_pos z

theorem validB_valid {x : ℕ} (h : validB x = true) : validL x := by
  unfold validB at h
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
  exact ⟨h.1, h.2⟩

theorem chkPair_sound {a b : List ℕ} {x : ℤ × ℕ} {D0 : ℕ} (hD : 0 < D0) (h : chkPair a b x D0 = true) :
    ev x D0 = pairing (wkern a) (wkern b) := by
  unfold chkPair at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨ha, hb⟩, he⟩ := h
  have hval := ieq_eq he
  rw [pairing_num a b (fun x hx => validB_valid (ha x hx)) (fun y hy => validB_valid (hb y hy)), Sc_eq, Sc_eq]
  have hr : (x.1 : ℝ) * ((2 : ℝ) ^ x.2 * (denW a : ℝ) * (denW b : ℝ) * (DnN : ℝ) ^ max a.length b.length) =
      (D0 : ℝ) * (Mom.pairN Mom.tblI Mom.tblJ (a.map pfIdx) (b.map pfIdx) : ℝ) := by
    have := congrArg (fun z : ℤ => (z : ℝ)) hval
    push_cast at this
    exact this
  have hDq : Dq = (DnN : ℝ) := by simp only [Dq, DnN]; push_cast; ring
  rw [hDq]
  have h1 : (D0 : ℝ) ≠ 0 := by exact_mod_cast hD.ne'
  have h2 : (denW a : ℝ) ≠ 0 := by exact_mod_cast (denW_pos a).ne'
  have h3 : (denW b : ℝ) ≠ 0 := by exact_mod_cast (denW_pos b).ne'
  have h4 : (DnN : ℝ) ≠ 0 := by simp [DnN]
  unfold ev
  rw [div_eq_div_iff h1 (pow_ne_zero _ h4)]
  field_simp
  linear_combination hr

theorem chkRow_sound (a : List ℕ) : ∀ (Ws : List (List ℕ)) (row : List (ℤ × ℕ)), chkRow a Ws row = true →
    ∀ k, k < Ws.length → isJ a = true → isJ (Ws.getD k []) = true →
      ev (row.getD k (0, 0)) oDen = pairing (wkern a) (wkern (Ws.getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro row _ k hk; simp at hk
  | cons b Ws ih =>
    intro row h k hk hJa hJb
    cases row with
    | nil => exact absurd h (by simp [chkRow])
    | cons x row =>
      have h' : ((!(isJ a && isJ b) || chkPair a b x oDen) && chkRow a Ws row) = true := h
      rw [Bool.and_eq_true] at h'
      cases k with
      | zero =>
        simp only [List.getD_cons_zero] at hJb ⊢
        have := h'.1
        rw [hJa, hJb] at this
        exact chkPair_sound (by simp [oDen]) (by simpa using this)
      | succ k =>
        simp only [List.getD_cons_succ] at hJb ⊢
        exact ih row h'.2 k (by simp at hk; omega) hJa hJb

theorem chkO_sound : ∀ (Ws : List (List ℕ)) (rows : List (List (ℤ × ℕ))), chkO Ws rows = true →
    ∀ i, i < Ws.length → ∀ k, k < (Ws.drop i).length → isJ (Ws.getD i []) = true →
      isJ ((Ws.drop i).getD k []) = true →
      ev ((rows.getD i []).getD k (0, 0)) oDen = pairing (wkern (Ws.getD i [])) (wkern ((Ws.drop i).getD k [])) := by
  intro Ws
  induction Ws with
  | nil => intro rows _ i hi; simp at hi
  | cons a Ws ih =>
    intro rows h i hi k hk hJa hJb
    cases rows with
    | nil => exact absurd h (by simp [chkO])
    | cons row rows =>
      have h' : (chkRow a (a :: Ws) row && chkO Ws rows) = true := h
      rw [Bool.and_eq_true] at h'
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.drop_zero] at hJa hJb hk ⊢
        exact chkRow_sound a (a :: Ws) row h'.1 k hk hJa hJb
      | succ i =>
        simp only [List.getD_cons_succ, List.drop_succ_cons] at hJa hJb hk ⊢
        exact ih rows h'.2 i (by simp at hi; omega) k hk hJa hJb

theorem chkN_sound : ∀ (l : List (List ℕ × List ℕ × (ℤ × ℕ))), chkN l = true →
    ∀ x ∈ l, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1) := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons y l ih =>
    intro h x hx
    have h' : (chkPair y.1 y.2.1 y.2.2 nDen && chkN l) = true := h
    rw [Bool.and_eq_true] at h'
    rcases List.mem_cons.mp hx with rfl | hx
    · exact chkPair_sound (by simp [nDen]) h'.1
    · exact ih h'.2 x hx

theorem getD_drop (l : List (List ℕ)) (i k : ℕ) : (l.drop i).getD k [] = l.getD (i + k) [] := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_drop]

end MJ

end Distinct67.WPF.Raw
end
end Src_Distinct67_WPF_MomJSChk

section Src_Distinct67_WPF_MomJSKerN

namespace Distinct67.WPF.Raw.MJ

set_option maxRecDepth 100000 in

theorem chkN_ok : chkN nTab = true := by decide +kernel

end Distinct67.WPF.Raw.MJ
end Src_Distinct67_WPF_MomJSKerN

section Src_Distinct67_WPF_MomJSKerO

namespace Distinct67.WPF.Raw.MJ

set_option maxRecDepth 100000 in

theorem chkO_ok : chkO rawW oTab = true := by decide +kernel

end Distinct67.WPF.Raw.MJ
end Src_Distinct67_WPF_MomJSKerO

section Src_Distinct67_WPF_MomJSound

namespace Distinct67.WPF.Raw

theorem MJ.rawW_len : rawW.length = 89 := by decide +kernel

theorem jj_slice : PairSlice fun a b => isJ a = true ∧ isJ b = true := by
  intro i j hij hj hJ
  obtain ⟨hJa, hJb⟩ := hJ
  have hi : i < rawW.length := by rw [MJ.rawW_len]; omega
  have hk : j - i < (rawW.drop i).length := by rw [List.length_drop, MJ.rawW_len]; omega
  have hgd : (rawW.drop i).getD (j - i) [] = rawW.getD j [] := by
    rw [MJ.getD_drop]
    congr 1
    omega
  have h := MJ.chkO_sound rawW oTab MJ.chkO_ok i hi (j - i) hk hJa (by rw [hgd]; exact hJb)
  rw [hgd] at h
  exact h

theorem norm_ok : NormOK := MJ.chkN_sound nTab MJ.chkN_ok

end Distinct67.WPF.Raw
end Src_Distinct67_WPF_MomJSound

section Src_Distinct67_WPF_MomA

namespace Distinct67.WPF.Mom

noncomputable def padd (a : List Int) : List Int → List Int :=
  List.rec (motive := fun _ => List Int → List Int) (fun b => b)
    (fun x _ ih b => List.casesOn (motive := fun _ => List Int) b (x :: ih []) (fun y b' => Int.add x y :: ih b')) a

noncomputable def scal (c : Int) (b : List Int) : List Int :=
  List.rec (motive := fun _ => List Int) [] (fun y _ ih => Int.mul c y :: ih) b

noncomputable def pmul (a b : List Int) : List Int :=
  List.rec (motive := fun _ => List Int) [] (fun c _ ih => padd (scal c b) (Int.ofNat 0 :: ih)) a

noncomputable def borel (p : List Int) : List Int :=
  (List.rec (motive := fun _ => Nat → Nat → List Int) (fun _ _ => [])
    (fun c _ ih n f => Int.mul c (Int.ofNat f) :: ih (Nat.succ n) (Nat.mul f (Nat.succ n))) p) 0 1

noncomputable def binpow (k n : Nat) : List Int :=
  Nat.rec (motive := fun _ => List Int) [Int.ofNat 1] (fun _ ih => pmul ih [Int.ofNat k, Int.ofNat 1]) n

noncomputable def lgetT (l : List (List (Nat × List Int))) : Nat → List (Nat × List Int) :=
  List.rec (motive := fun _ => Nat → List (Nat × List Int)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (Nat × List Int)) k a (fun k' => ih k')) l

noncomputable def lgetK (l : List (List (List Nat × Int))) : Nat → List (List Nat × Int) :=
  List.rec (motive := fun _ => Nat → List (List Nat × Int)) (fun _ => [])
    (fun a _ ih k => Nat.casesOn (motive := fun _ => List (List Nat × Int)) k a (fun k' => ih k')) l

noncomputable def factor (a : Nat) (g : List (Nat × List Int)) : List (Nat × List Int) :=
  List.rec (motive := fun _ => List (Nat × List Int)) []
    (fun x _ ih => (x.1, borel (pmul x.2 (binpow x.1 (Nat.succ a)))) :: ih) g

noncomputable def evalQ (R : Nat) (Q : List Int) : Nat → List Int → Int :=
  List.rec (motive := fun _ => Nat → List Int → Int) (fun _ _ => 0)
    (fun q _ ih pw fs => List.casesOn (motive := fun _ => Int) fs 0
      (fun w fs' => Int.add (Int.mul q (Int.mul (Int.ofNat pw) w)) (ih (Nat.mul pw R) fs'))) Q

noncomputable def dropN {α : Type} (n : Nat) (l : List α) : List α := Nat.rec (motive := fun _ => List α) l (fun _ ih => tl ih) n

noncomputable def blk (fw : List Int) (d : Nat) (fs : List (List (Nat × List Int))) : Nat → List Int → Int :=
  List.rec (motive := fun _ => Nat → List Int → Int)
    (fun C Q => let R := Nat.sub 8 C; evalQ R Q (Nat.pow R d) (dropN d fw))
    (fun f _ ih C Q => List.rec (motive := fun _ => Int) 0
      (fun t _ ih2 => let C' := Nat.add C t.1
        cond (Nat.blt C' 8) (Int.add (ih C' (pmul Q t.2)) ih2) ih2) f) fs

noncomputable def factors (tps : List (List (Nat × List Int))) (as : List Nat) : List Nat → List (List (Nat × List Int)) :=
  List.rec (motive := fun _ => List Nat → List (List (Nat × List Int))) (fun _ => [])
    (fun a _ ih G => List.casesOn (motive := fun _ => List (List (Nat × List Int))) G []
      (fun g G' => factor a (lgetT tps g) :: ih G')) as

noncomputable def BF (fw : List Int) (tps : List (List (Nat × List Int))) (K : List (List Nat × Int)) (G : List Nat) :
    Int :=
  let d := len G
  List.rec (motive := fun _ => Int) 0
    (fun m _ ih => Int.add (Int.mul m.2 (blk fw d (factors tps m.1 G) 0 [Int.ofNat 1])) ih) K

structure AData where
  fw : List Int
  tps : List (List (Nat × List Int))
  kers : List (List (List Nat × Int))
  TI : List (List Int)
  TJ : List Int

noncomputable def snocOne (C : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat) [20] (fun a _ ih => a :: ih) C

noncomputable def kdeg (K : List (List Nat × Int)) : Nat :=
  List.casesOn (motive := fun _ => Nat) K 0 (fun m _ => len m.1)

noncomputable def pairEq (D : AData) (K : List (List Nat × Int)) (fl C : List Nat) : Int :=
  List.casesOn (motive := fun _ => Int) fl (BF D.fw D.tps K C)
    (fun f _ => let row := lgetL D.TI f
      picks (fun c C' => Int.mul (BF D.fw D.tps K C') (lgetI row c)) C)

noncomputable def pairA (D : AData) (W : Nat × List Nat) (C : List Nat) : Int :=
  let K := lgetK D.kers W.1
  let r := Nat.add (kdeg K) (len W.2)
  let s := len C
  cond (Nat.beq r s) (pairEq D K W.2 C)
    (cond (Nat.beq r (Nat.succ s))
      (List.casesOn (motive := fun _ => Int) W.2 (Int.neg (BF D.fw D.tps K (snocOne C)))
        (fun f _ => let row := lgetL D.TI f
          Int.neg (Int.add (picks (fun c C' => Int.mul (BF D.fw D.tps K (snocOne C')) (lgetI row c)) C)
            (Int.mul (lgetI D.TJ f) (BF D.fw D.tps K C)))))
      (cond (Nat.beq s (Nat.succ r))
        (Int.neg (picks (fun c C' => Int.mul (lgetI D.TJ c) (pairEq D K W.2 C')) C)) 0))

end Distinct67.WPF.Mom
end Src_Distinct67_WPF_MomA

section Src_Distinct67_WPF_MomAData

namespace Distinct67.WPF.Mom

noncomputable def fw : List Int := [(Int.ofNat (nat_lit 263130836933693530167218012160000000)), (Int.ofNat (nat_lit 263130836933693530167218012160000000)), (Int.ofNat (nat_lit 131565418466846765083609006080000000)), (Int.ofNat (nat_lit 43855139488948921694536335360000000)), (Int.ofNat (nat_lit 10963784872237230423634083840000000)), (Int.ofNat (nat_lit 2192756974447446084726816768000000)), (Int.ofNat (nat_lit 365459495741241014121136128000000)), (Int.ofNat (nat_lit 52208499391605859160162304000000)), (Int.ofNat (nat_lit 6526062423950732395020288000000)), (Int.ofNat (nat_lit 725118047105636932780032000000)), (Int.ofNat (nat_lit 72511804710563693278003200000)), (Int.ofNat (nat_lit 6591982246414881207091200000)), (Int.ofNat (nat_lit 549331853867906767257600000)), (Int.ofNat (nat_lit 42256296451377443635200000)), (Int.ofNat (nat_lit 3018306889384103116800000)), (Int.ofNat (nat_lit 201220459292273541120000)), (Int.ofNat (nat_lit 12576278705767096320000)), (Int.ofNat (nat_lit 739781100339240960000)), (Int.ofNat (nat_lit 41098950018846720000)), (Int.ofNat (nat_lit 2163102632570880000)), (Int.ofNat (nat_lit 108155131628544000)), (Int.ofNat (nat_lit 5150244363264000)), (Int.ofNat (nat_lit 234102016512000)), (Int.ofNat (nat_lit 10178348544000)), (Int.ofNat (nat_lit 424097856000)), (Int.ofNat (nat_lit 16963914240)), (Int.ofNat (nat_lit 652458240)), (Int.ofNat (nat_lit 24165120)), (Int.ofNat (nat_lit 863040)), (Int.ofNat (nat_lit 29760)), (Int.ofNat (nat_lit 992)), (Int.ofNat (nat_lit 32)), (Int.ofNat (nat_lit 1))]

noncomputable def tps : List (List (Nat × List Int)) := [[((nat_lit 0), [(Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 192)), (Int.ofNat (nat_lit 8)), (Int.negSucc (nat_lit 0))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 1)), (Int.negSucc (nat_lit 0))]), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 0), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 1), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 2), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 3), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 4), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 5), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))]), ((nat_lit 6), [(Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 1))]), ((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [((nat_lit 7), [(Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 1))])], [], [], [], [], [], [], [], [((nat_lit 0), [(Int.ofNat (nat_lit 868256638229163333156628605069341828841472)), (Int.negSucc (nat_lit 40806580032769181883367942175552868188159)), (Int.ofNat (nat_lit 1110908844169037009435024544489610936320)), (Int.negSucc (nat_lit 4793742869757735601770227821044144537599)), (Int.ofNat (nat_lit 4107719452882631672100002236939527782400)), (Int.negSucc (nat_lit 2044813629979925513528551797986785492991)), (Int.ofNat (nat_lit 632512034599773832807571983477852078080)), (Int.negSucc (nat_lit 127418803316865336729595063999439831039)), (Int.ofNat (nat_lit 17165094641021827746003017882035814400)), (Int.negSucc (nat_lit 1559212908393791108591410934185983999)), (Int.ofNat (nat_lit 94483251847329898958345268960952320)), (Int.negSucc (nat_lit 3685718583702648821620785052385279)), (Int.ofNat (nat_lit 86104872235519613903831040000000)), (Int.negSucc (nat_lit 1051458638216879976656928767999)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 622818009661209367302635520)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 2232266139424165095014399)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 6425012408818139136000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 12626638111039180799)), (Int.ofNat (nat_lit 0)), (Int.ofNat (nat_lit 14908450336416000)), (Int.ofNat (nat_lit 0)), (Int.negSucc (nat_lit 7953554892464))])], [((nat_lit 0), [(Int.ofNat (nat_lit 1))])]]

noncomputable def kers : List (List (List Nat × Int)) := [[([(nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 1)], (Int.ofNat (nat_lit 1))), ([(nat_lit 1), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))], [([(nat_lit 0), (nat_lit 0), (nat_lit 1)], (Int.ofNat (nat_lit 1))), ([(nat_lit 0), (nat_lit 1), (nat_lit 0)], (Int.ofNat (nat_lit 1))), ([(nat_lit 1), (nat_lit 0), (nat_lit 0)], (Int.ofNat (nat_lit 1)))]]

end Distinct67.WPF.Mom
end Src_Distinct67_WPF_MomAData

section Src_Distinct67_WPF_MomAS1

open Polynomial

noncomputable section

namespace Distinct67.WPF.MA

open Distinct67.WPF.Mom

def toPoly : List ℤ → ℝ[X]
  | [] => 0
  | c :: l => C (c : ℝ) + X * toPoly l

@[simp] theorem toPoly_nil : toPoly [] = 0 := rfl
@[simp] theorem toPoly_cons (c : ℤ) (l : List ℤ) : toPoly (c :: l) = C (c : ℝ) + X * toPoly l := rfl

theorem toPoly_coeff (l : List ℤ) (n : ℕ) : (toPoly l).coeff n = (l.getD n 0 : ℝ) := by
  induction l generalizing n with
  | nil => simp
  | cons c l ih =>
    cases n with
    | zero => simp
    | succ n => rw [toPoly_cons, coeff_add, coeff_C, coeff_X_mul, ih]; simp

theorem toPoly_natDegree_lt (l : List ℤ) : (toPoly l).natDegree < l.length + 1 := by
  rw [Nat.lt_succ_iff]
  refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
  rw [toPoly_coeff, List.getD_eq_default _ _ hn.le]
  simp

theorem padd_nil (b : List ℤ) : padd [] b = b := rfl
theorem padd_cons_nil (x : ℤ) (a : List ℤ) : padd (x :: a) [] = x :: padd a [] := rfl
theorem padd_cons_cons (x y : ℤ) (a b : List ℤ) : padd (x :: a) (y :: b) = (x + y) :: padd a b := rfl
theorem scal_nil (c : ℤ) : scal c [] = [] := rfl
theorem scal_cons (c y : ℤ) (b : List ℤ) : scal c (y :: b) = (c * y) :: scal c b := rfl
theorem pmul_nil (b : List ℤ) : pmul [] b = [] := rfl
theorem pmul_cons (c : ℤ) (a b : List ℤ) : pmul (c :: a) b = padd (scal c b) (0 :: pmul a b) := rfl

theorem toPoly_padd (a b : List ℤ) : toPoly (padd a b) = toPoly a + toPoly b := by
  induction a generalizing b with
  | nil => simp [padd_nil]
  | cons x a ih =>
    cases b with
    | nil => rw [padd_cons_nil, toPoly_cons, toPoly_cons, ih]; simp
    | cons y b => rw [padd_cons_cons, toPoly_cons, ih, toPoly_cons, toPoly_cons]; push_cast; rw [C_add]; ring

theorem toPoly_scal (c : ℤ) (b : List ℤ) : toPoly (scal c b) = C (c : ℝ) * toPoly b := by
  induction b with
  | nil => simp [scal_nil]
  | cons y b ih => rw [scal_cons, toPoly_cons, ih, toPoly_cons]; push_cast; simp only [C_mul]; ring

theorem toPoly_pmul (a b : List ℤ) : toPoly (pmul a b) = toPoly a * toPoly b := by
  induction a with
  | nil => simp [pmul_nil]
  | cons c a ih => rw [pmul_cons, toPoly_padd, toPoly_scal, toPoly_cons, ih, toPoly_cons]; simp; ring

theorem toPoly_binpow (k n : ℕ) : toPoly (binpow k n) = (C (k : ℝ) + X) ^ n := by
  induction n with
  | zero => simp [binpow]
  | succ n ih =>
    show toPoly (pmul (binpow k n) [Int.ofNat k, Int.ofNat 1]) = _
    rw [toPoly_pmul, ih, pow_succ]
    simp

theorem padd_length (a b : List ℤ) : (padd a b).length = max a.length b.length := by
  induction a generalizing b with
  | nil => simp [padd_nil]
  | cons x a ih =>
    cases b with
    | nil => rw [padd_cons_nil]; simp [ih]
    | cons y b => rw [padd_cons_cons]; simp [ih, Nat.succ_max_succ]

theorem scal_length (c : ℤ) (b : List ℤ) : (scal c b).length = b.length := by
  induction b with
  | nil => rfl
  | cons y b ih => rw [scal_cons]; simp [ih]

theorem pmul_length_le (a b : List ℤ) : (pmul a b).length ≤ a.length + b.length := by
  induction a with
  | nil => simp [pmul_nil]
  | cons c a ih =>
    rw [pmul_cons, padd_length, scal_length]
    simp only [List.length_cons]
    omega

def borelP (p : ℝ[X]) : ℝ[X] := ∑ n ∈ Finset.range (p.natDegree + 1), C (p.coeff n * n.factorial) * X ^ n

theorem borelP_coeff (p : ℝ[X]) (n : ℕ) : (borelP p).coeff n = p.coeff n * n.factorial := by
  unfold borelP
  rw [finset_sum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_eq_single n]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro hn
    simp only [Finset.mem_range, not_lt] at hn
    rw [if_pos rfl, coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

def borelAux (p : List ℤ) : ℕ → ℕ → List ℤ :=
  List.rec (motive := fun _ => Nat → Nat → List Int) (fun _ _ => [])
    (fun c _ ih n f => Int.mul c (Int.ofNat f) :: ih (Nat.succ n) (Nat.mul f (Nat.succ n))) p

theorem borel_eq (p : List ℤ) : borel p = borelAux p 0 1 := rfl

theorem borelAux_getD (p : List ℤ) (n j : ℕ) :
    (borelAux p n n.factorial).getD j 0 = p.getD j 0 * ((n + j).factorial : ℤ) := by
  induction p generalizing n j with
  | nil => simp [borelAux]
  | cons c p ih =>
    show (Int.mul c (Int.ofNat n.factorial) :: borelAux p (Nat.succ n) (Nat.mul n.factorial (Nat.succ n))).getD j 0 = _
    have hf : Nat.mul n.factorial (Nat.succ n) = (n + 1).factorial := by
      rw [Nat.factorial_succ]; exact Nat.mul_comm _ _
    rw [hf]
    cases j with
    | zero => simp
    | succ j =>
      simp only [List.getD_cons_succ]
      rw [ih, show n.succ + j = n + (j + 1) by omega]

theorem toPoly_borel (p : List ℤ) : toPoly (borel p) = borelP (toPoly p) := by
  ext n
  rw [borelP_coeff, toPoly_coeff, toPoly_coeff, borel_eq, show (1 : ℕ) = Nat.factorial 0 from rfl,
    borelAux_getD]
  simp

def lam (R : ℝ) (d : ℕ) (p : ℝ[X]) : ℝ := p.sum fun n c => c * (R ^ (n + d) / (n + d).factorial)

theorem lam_eq_sum (R : ℝ) (d : ℕ) (p : ℝ[X]) (N : ℕ) (hN : p.natDegree < N) :
    lam R d p = ∑ n ∈ Finset.range N, p.coeff n * (R ^ (n + d) / (n + d).factorial) :=
  sum_over_range' p (f := fun n c => c * (R ^ (n + d) / (n + d).factorial)) (fun n => zero_mul _) N hN

theorem lam_add (R : ℝ) (d : ℕ) (p q : ℝ[X]) : lam R d (p + q) = lam R d p + lam R d q := by
  unfold lam
  exact sum_add_index p q _ (fun n => by simp) (fun n a b => by ring)

theorem lam_sum {ι : Type*} (R : ℝ) (d : ℕ) (s : Finset ι) (p : ι → ℝ[X]) :
    lam R d (∑ i ∈ s, p i) = ∑ i ∈ s, lam R d (p i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [lam]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lam_add, ih]

theorem lam_monomial (R : ℝ) (d n : ℕ) (c : ℝ) :
    lam R d (C c * X ^ n) = c * (R ^ (n + d) / (n + d).factorial) := by
  unfold lam
  rw [C_mul_X_pow_eq_monomial, sum_monomial_index]
  simp

theorem evalQ_nil (R : ℕ) (pw : ℕ) (fs : List ℤ) : evalQ R [] pw fs = 0 := rfl

theorem evalQ_cons (R : ℕ) (q : ℤ) (Q : List ℤ) (pw : ℕ) (w : ℤ) (fs : List ℤ) :
    evalQ R (q :: Q) pw (w :: fs) = q * ((pw : ℤ) * w) + evalQ R Q (pw * R) fs := rfl

theorem evalQ_eq (R : ℕ) (Q : List ℤ) (pw : ℕ) (fs : List ℤ) (h : Q.length ≤ fs.length) :
    (evalQ R Q pw fs : ℝ) =
      ∑ n ∈ Finset.range Q.length, (Q.getD n 0 : ℝ) * (pw * (R : ℝ) ^ n * (fs.getD n 0 : ℝ)) := by
  induction Q generalizing pw fs with
  | nil => simp [evalQ_nil]
  | cons q Q ih =>
    cases fs with
    | nil => simp at h
    | cons w fs =>
      simp only [List.length_cons] at h ⊢
      rw [evalQ_cons, Finset.sum_range_succ']
      push_cast
      rw [ih _ _ (by omega)]
      simp only [List.getD_cons_succ, List.getD_cons_zero, pow_zero, mul_one, pow_succ, Nat.cast_mul]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ => by ring

def FwOK (fw : List ℤ) : Prop := fw.length = 33 ∧ ∀ m, m < 33 → (fw.getD m 0 : ℝ) * m.factorial = (Nat.factorial 32 : ℝ)

theorem dropN_eq {α : Type} (n : ℕ) (l : List α) : dropN n l = l.drop n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show tl (dropN n l) = _
    rw [ih]
    cases h : l.drop n with
    | nil =>
      have : l.drop (n + 1) = [] := by rw [← List.drop_drop, h]; rfl
      rw [this]; rfl
    | cons a t =>
      have : l.drop (n + 1) = t := by rw [← List.drop_drop, h]; rfl
      rw [this]; rfl

theorem evalQ_lam {fw : List ℤ} (hfw : FwOK fw) (R d : ℕ) (Q : List ℤ) (hQ : Q.length + d ≤ 33) :
    (evalQ R Q (R ^ d) (dropN d fw) : ℝ) = (Nat.factorial 32 : ℝ) * lam R d (toPoly Q) := by
  rw [dropN_eq, evalQ_eq _ _ _ _ (by rw [List.length_drop, hfw.1]; omega),
    lam_eq_sum _ _ _ Q.length.succ (toPoly_natDegree_lt Q), Finset.sum_range_succ, mul_add,
    toPoly_coeff Q Q.length, List.getD_eq_default _ _ le_rfl, Finset.mul_sum]
  simp only [Int.cast_zero, zero_mul, add_zero, mul_zero]
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [Finset.mem_range] at hn
  have hdrop : (fw.drop d).getD n 0 = fw.getD (d + n) 0 := by
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [toPoly_coeff, hdrop]
  have h1 := hfw.2 (d + n) (by omega)
  have hf : ((d + n).factorial : ℝ) ≠ 0 := by positivity
  rw [show n + d = d + n by ring]
  push_cast
  rw [pow_add]
  field_simp
  rw [← h1]
  ring

def secs {α : Type*} : List (List α) → List (List α)
  | [] => [[]]
  | l :: L => l.flatMap fun x => (secs L).map (x :: ·)

theorem sum_flatMap' {α β : Type*} [AddCommMonoid β] (l : List α) (f : α → List β) :
    (l.flatMap f).sum = (l.map fun x => (f x).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.sum_append, ih]

def shiftOf (s : List (ℕ × List ℤ)) : ℕ := (s.map Prod.fst).sum

def leafV (fw : List ℤ) (d C : ℕ) (Q : List ℤ) : ℤ := evalQ (8 - C) Q ((8 - C) ^ d) (dropN d fw)

def accQ (Q : List ℤ) (s : List (ℕ × List ℤ)) : List ℤ := s.foldl (fun Q x => pmul Q x.2) Q

theorem blk_nil (fw : List ℤ) (d C : ℕ) (Q : List ℤ) : blk fw d [] C Q = leafV fw d C Q := rfl

theorem blk_cons (fw : List ℤ) (d : ℕ) (f : List (ℕ × List ℤ)) (fs : List (List (ℕ × List ℤ))) (C : ℕ)
    (Q : List ℤ) :
    blk fw d (f :: fs) C Q = (f.map fun t => if C + t.1 < 8 then blk fw d fs (C + t.1) (pmul Q t.2) else 0).sum := by
  show List.rec (motive := fun _ => Int) 0 (fun t _ ih2 => let C' := Nat.add C t.1
    cond (Nat.blt C' 8) (Int.add (blk fw d fs C' (pmul Q t.2)) ih2) ih2) f = _
  induction f with
  | nil => rfl
  | cons t f ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [← ih]
    by_cases h : C + t.1 < 8
    · simp only [if_pos h]
      have : Nat.blt (Nat.add C t.1) 8 = true := Nat.blt_eq.mpr h
      simp only [this, cond_true]
      rfl
    · simp only [if_neg h]
      have : Nat.blt (Nat.add C t.1) 8 = false := by
        rw [Bool.eq_false_iff]; intro h'; exact h (Nat.blt_eq.mp h')
      simp only [this, cond_false, zero_add]

theorem blk_secs (fw : List ℤ) (d : ℕ) (fs : List (List (ℕ × List ℤ))) (C : ℕ) (hC : C < 8) (Q : List ℤ) :
    blk fw d fs C Q =
      ((secs fs).map fun s => if C + shiftOf s < 8 then leafV fw d (C + shiftOf s) (accQ Q s) else 0).sum := by
  induction fs generalizing C Q with
  | nil => simp [secs, blk_nil, shiftOf, accQ, hC]
  | cons f fs ih =>
    rw [blk_cons, secs, List.map_flatMap, sum_flatMap']
    congr 1
    refine List.map_congr_left fun t _ => ?_
    rw [List.map_map]
    by_cases h : C + t.1 < 8
    · rw [if_pos h, ih _ h]
      congr 1
      refine List.map_congr_left fun s _ => ?_
      simp only [Function.comp, shiftOf, accQ, List.map_cons, List.sum_cons, List.foldl_cons, Nat.add_assoc]
    · rw [if_neg h]
      symm
      refine List.sum_eq_zero fun x hx => ?_
      obtain ⟨s, _, rfl⟩ := List.mem_map.mp hx
      simp only [Function.comp, shiftOf, List.map_cons, List.sum_cons]
      rw [if_neg (by omega)]

theorem accQ_length (Q : List ℤ) (s : List (ℕ × List ℤ)) :
    (accQ Q s).length ≤ Q.length + (s.map fun x => x.2.length).sum := by
  induction s generalizing Q with
  | nil => simp [accQ]
  | cons x s ih =>
    simp only [accQ, List.foldl_cons, List.map_cons, List.sum_cons] at ih ⊢
    have h1 := ih (pmul Q x.2)
    have h2 := pmul_length_le Q x.2
    omega

theorem toPoly_accQ (Q : List ℤ) (s : List (ℕ × List ℤ)) :
    toPoly (accQ Q s) = toPoly Q * (s.map fun x => toPoly x.2).prod := by
  induction s generalizing Q with
  | nil => simp [accQ]
  | cons x s ih =>
    simp only [accQ, List.foldl_cons, List.map_cons, List.prod_cons] at ih ⊢
    rw [ih, toPoly_pmul]; ring

end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS1

section Src_Distinct67_WPF_MomAS2

open MeasureTheory Polynomial

noncomputable section

namespace Distinct67.WPF.MA

theorem integrableOn_Ici_simplex {n : ℕ} {G : (Fin n → ℝ) → ℝ} (hG : Measurable G) (R C : ℝ)
    (hb : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → |G v| ≤ C)
    (hs : ∀ v : Fin n → ℝ, (∀ i, 0 ≤ v i) → G v ≠ 0 → ∑ i, v i ≤ R) :
    IntegrableOn G (Set.Ici 0) := by
  have hI : IntegrableOn ((Set.Ici (0 : Fin n → ℝ)).indicator G) (Set.Ici 0) := by
    refine integrableOn_Ici_of_bdd (C := C) (R := R) ((hG.indicator measurableSet_Ici).aestronglyMeasurable)
      (fun v hv => ?_) (fun v hv => ?_)
    · have hv0 : v ∈ Set.Ici 0 := fun i => (hv i).1
      rw [Set.indicator_of_mem hv0]
      exact hb v fun i => (hv i).1
    · have hv0 : v ∈ Set.Ici 0 := by
        by_contra h; exact hv (Set.indicator_of_notMem h _)
      rw [Set.indicator_of_mem hv0] at hv
      have hsum := hs v hv0 hv
      intro i
      refine ⟨hv0 i, le_trans ?_ hsum⟩
      exact Finset.single_le_sum (fun j _ => hv0 j) (Finset.mem_univ i)
  exact (integrableOn_congr_fun (fun v hv => Set.indicator_of_mem hv G) measurableSet_Ici).mp hI

theorem borelP_eq_sum (p : ℝ[X]) (M : ℕ) (hM : p.natDegree < M) :
    borelP p = ∑ j ∈ Finset.range M, C (p.coeff j * j.factorial) * X ^ j := by
  ext n
  rw [borelP_coeff, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases hn : n < M
  · rw [Finset.sum_eq_single n (fun b _ hb => by simp [Ne.symm hb]) (fun h => absurd (Finset.mem_range.mpr hn) h)]
    simp
  · rw [Finset.sum_eq_zero (fun b hb => by
      rw [if_neg]; intro h; subst h; exact hn (Finset.mem_range.mp hb)),
      coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]

theorem integral_pow_Iic (m : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ y in Set.Ici (0 : ℝ), y ^ m * (if y ≤ R then (1 : ℝ) else 0) = R ^ (m + 1) / (m + 1) := by
  have e : (fun y : ℝ => y ^ m * (if y ≤ R then (1 : ℝ) else 0)) = (Set.Iic R).indicator fun y => y ^ m := by
    funext y
    simp only [Set.indicator, Set.mem_Iic]
    split_ifs <;> simp
  rw [e, setIntegral_indicator measurableSet_Iic, Set.Ici_inter_Iic, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hR, integral_pow]
  simp

theorem integral_simplex_monomial (d : ℕ) (p : Fin (d + 1) → ℕ) (R : ℝ) (hR : 0 ≤ R) :
    ∫ v in Set.Ici (0 : Fin (d + 1) → ℝ), (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i =
      (∏ i, ((p i).factorial : ℝ)) * (R ^ (∑ i, p i + (d + 1)) / (∑ i, p i + (d + 1)).factorial) := by
  have h := Raw.dirichlet_sum d p (fun y => if y ≤ R then (1 : ℝ) else 0)
    (measurable_const.ite measurableSet_Iic measurable_const)
    ⟨1, fun y => by split_ifs <;> simp⟩ ⟨R, fun y hy => if_neg (not_le.mpr hy)⟩
  have e : (fun v : Fin (d + 1) → ℝ => (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i) =
      fun v => (∏ i, v i ^ p i) * (fun y => if y ≤ R then (1 : ℝ) else 0) (∑ i, v i) :=
    funext fun v => mul_comm _ _
  rw [e, h, integral_pow_Iic _ _ hR]
  rw [show ∑ i, p i + (d + 1) = (∑ i, p i + d) + 1 by ring, Nat.factorial_succ]
  have h1 : ((∑ i, p i + d).factorial : ℝ) ≠ 0 := by positivity
  push_cast
  field_simp

theorem leaf (d : ℕ) (P : Fin (d + 1) → ℝ[X]) (R : ℝ) (hR : 0 ≤ R) :
    ∫ v in Set.Ici (0 : Fin (d + 1) → ℝ), (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, (P i).eval (v i) =
      lam R (d + 1) (∏ i, borelP (P i)) := by
  classical
  obtain ⟨M, hM⟩ : ∃ M, ∀ i, (P i).natDegree < M := ⟨∑ i, (P i).natDegree + 1, fun i => by
    have := Finset.single_le_sum (f := fun i => (P i).natDegree) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega⟩
  set S := Fintype.piFinset fun _ : Fin (d + 1) => Finset.range M
  have hexp : ∀ v : Fin (d + 1) → ℝ, (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, (P i).eval (v i) =
      ∑ p ∈ S, (∏ i, (P i).coeff (p i)) * ((if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i) := by
    intro v
    rw [show (∏ i, (P i).eval (v i)) = ∏ i, ∑ j ∈ Finset.range M, (P i).coeff j * v i ^ j from
      Finset.prod_congr rfl fun i _ => eval_eq_sum_range' (hM i) _, Finset.prod_univ_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib]; ring
  have hB : ∏ i, borelP (P i) =
      ∑ p ∈ S, C (∏ i, ((P i).coeff (p i) * (p i).factorial)) * X ^ (∑ i, p i) := by
    rw [show (∏ i, borelP (P i)) = ∏ i, ∑ j ∈ Finset.range M, C ((P i).coeff j * j.factorial) * X ^ j from
      Finset.prod_congr rfl fun i _ => borelP_eq_sum (P i) M (hM i), Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum]
  have hint : ∀ p ∈ S, Integrable (fun v : Fin (d + 1) → ℝ =>
      (∏ i, (P i).coeff (p i)) * ((if ∑ i, v i ≤ R then (1 : ℝ) else 0) * ∏ i, v i ^ p i))
      (volume.restrict (Set.Ici 0)) := by
    intro p _
    refine Integrable.const_mul ?_ _
    refine integrableOn_Ici_simplex ((measurable_const.ite (measurableSet_le (Finset.measurable_sum _
      fun i _ => measurable_pi_apply i) measurable_const) measurable_const).mul
      (Finset.measurable_prod _ fun i _ => (measurable_pi_apply i).pow_const _)) R (R ^ (∑ i, p i))
      (fun v hv => ?_) (fun v hv h0 => ?_)
    · split_ifs with h
      · rw [one_mul, Finset.abs_prod, ← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
        rw [abs_pow, abs_of_nonneg (hv i)]
        refine pow_le_pow_left₀ (hv i) (le_trans ?_ h) _
        exact Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)
      · simp only [zero_mul, abs_zero]; positivity
    · by_contra hc
      exact h0 (by rw [if_neg hc, zero_mul])
  rw [integral_congr_ae (Filter.Eventually.of_forall hexp), integral_finset_sum _ hint, hB, lam_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [integral_const_mul, integral_simplex_monomial d p R hR, lam_monomial, Finset.prod_mul_distrib]
  ring

theorem leaf_neg (n : ℕ) (H : (Fin n → ℝ) → ℝ) (R : ℝ) (hR : R < 0) :
    ∫ v in Set.Ici (0 : Fin n → ℝ), (if ∑ i, v i ≤ R then (1 : ℝ) else 0) * H v = 0 := by
  refine setIntegral_eq_zero_of_forall_eq_zero fun v hv => ?_
  have : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
  rw [if_neg (by linarith), zero_mul]

theorem lam_zero (d : ℕ) (p : ℝ[X]) : lam 0 (d + 1) p = 0 := by
  unfold lam
  simp [Polynomial.sum]

theorem shift_integral {n : ℕ} (k : Fin n → ℝ) (hk : ∀ i, 0 ≤ k i) (c : ℝ) (h : Fin n → ℝ → ℝ) :
    ∫ t in Set.Ici (0 : Fin n → ℝ), (if ∑ i, t i ≤ c then (1 : ℝ) else 0) *
        ∏ i, (if k i ≤ t i then h i (t i - k i) else 0) =
      ∫ v in Set.Ici (0 : Fin n → ℝ), (if ∑ i, v i ≤ c - ∑ i, k i then (1 : ℝ) else 0) * ∏ i, h i (v i) := by
  set F : (Fin n → ℝ) → ℝ := fun t => (if ∑ i, t i ≤ c then (1 : ℝ) else 0) *
    ∏ i, (if k i ≤ t i then h i (t i - k i) else 0)
  set G : (Fin n → ℝ) → ℝ := (Set.Ici 0).indicator fun v =>
    (if ∑ i, v i ≤ c - ∑ i, k i then (1 : ℝ) else 0) * ∏ i, h i (v i)
  have hpt : ∀ t, (Set.Ici 0).indicator F t = G (t - k) := by
    intro t
    by_cases hkt : ∀ i, k i ≤ t i
    · have ht0 : t ∈ Set.Ici 0 := fun i => (hk i).trans (hkt i)
      have htk : t - k ∈ Set.Ici 0 := fun i => by simp [sub_nonneg.mpr (hkt i)]
      rw [Set.indicator_of_mem ht0]
      simp only [G]
      rw [Set.indicator_of_mem htk]
      simp only [F, Pi.sub_apply, Finset.sum_sub_distrib]
      congr 1
      · congr 1; exact propext ⟨fun h => by linarith, fun h => by linarith⟩
      · exact Finset.prod_congr rfl fun i _ => if_pos (hkt i)
    · push Not at hkt
      obtain ⟨i, hi⟩ := hkt
      have htk : t - k ∉ Set.Ici 0 := fun h => by
        have := h i; simp only [Pi.zero_apply, Pi.sub_apply] at this; linarith
      simp only [G]
      rw [Set.indicator_of_notMem htk]
      by_cases ht0 : t ∈ Set.Ici 0
      · rw [Set.indicator_of_mem ht0]
        simp only [F]
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (if_neg (not_le.mpr hi)), mul_zero]
      · rw [Set.indicator_of_notMem ht0]
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  show ∫ t, (Set.Ici 0).indicator F t = ∫ v, G v
  rw [show (fun t => (Set.Ici 0).indicator F t) = fun t => G (t - k) from funext hpt]
  exact integral_sub_right_eq_self G k

theorem secs_length {α : Type*} (L : List (List α)) : ∀ s ∈ secs L, s.length = L.length := by
  induction L with
  | nil => intro s hs; simp [secs] at hs; simp [hs]
  | cons l L ih =>
    intro s hs
    simp only [secs, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨x, _, s', hs', rfl⟩ := hs
    simp [ih s' hs']

theorem secs_map {α β : Type*} (g : α → β) (L : List (List α)) :
    secs (L.map (List.map g)) = (secs L).map (List.map g) := by
  induction L with
  | nil => simp [secs]
  | cons l L ih =>
    simp only [List.map_cons, secs, ih, List.map_flatMap, List.flatMap_map, List.map_map]
    rfl

theorem prod_sum_secs {α : Type*} (x0 : α) : ∀ (L : List (List α)) (n : ℕ) (hn : L.length = n)
    (φ : Fin n → α → ℝ),
    ∏ i : Fin n, ((L.getD i []).map (φ i)).sum = ((secs L).map fun s => ∏ i : Fin n, φ i (s.getD i x0)).sum
  | [], n, hn, φ => by
    subst hn; simp [secs]
  | l :: L, n, hn, φ => by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨L.length, by simp at hn; omega⟩
    rw [Fin.prod_univ_succ]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
    rw [prod_sum_secs x0 L n' (by simpa using hn) (fun i => φ i.succ), secs, List.map_flatMap, sum_flatMap',
      ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun x _ => ?_
    rw [List.map_map, ← List.sum_map_mul_left]
    congr 1
    refine List.map_congr_left fun s _ => ?_
    simp [Fin.prod_univ_succ]

theorem integrable_list_sum {α : Type*} {X : Type*} [MeasurableSpace X] (μ : Measure X) (L : List α)
    (F : α → X → ℝ) (hF : ∀ a ∈ L, Integrable (F a) μ) : Integrable (fun x => (L.map fun a => F a x).sum) μ := by
  induction L with
  | nil => simp
  | cons b L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF b List.mem_cons_self).add (ih fun c hc => hF c (List.mem_cons_of_mem _ hc))

theorem integral_list_sum {α : Type*} {X : Type*} [MeasurableSpace X] (μ : Measure X) (L : List α)
    (F : α → X → ℝ) (hF : ∀ a ∈ L, Integrable (F a) μ) :
    ∫ x, (L.map fun a => F a x).sum ∂μ = (L.map fun a => ∫ x, F a x ∂μ).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [integral_add (hF a List.mem_cons_self) (integrable_list_sum μ L F fun c hc => hF c (List.mem_cons_of_mem _ hc)),
      ih fun b hb => hF b (List.mem_cons_of_mem _ hb)]

theorem list_prod_getD {α M : Type*} [CommMonoid M] (x0 : α) (f : α → M) :
    ∀ (s : List α) (n : ℕ), s.length = n → (s.map f).prod = ∏ i : Fin n, f (s.getD i x0)
  | [], n, hs => by subst hs; simp
  | x :: s, n, hs => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨s.length, by simp at hs; omega⟩
    rw [Fin.prod_univ_succ, List.map_cons, List.prod_cons, list_prod_getD x0 f s m (by simpa using hs)]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]

theorem list_sum_getD {α M : Type*} [AddCommMonoid M] (x0 : α) (f : α → M) :
    ∀ (s : List α) (n : ℕ), s.length = n → (s.map f).sum = ∑ i : Fin n, f (s.getD i x0)
  | [], n, hs => by subst hs; simp
  | x :: s, n, hs => by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨s.length, by simp at hs; omega⟩
    rw [Fin.sum_univ_succ, List.map_cons, List.sum_cons, list_sum_getD x0 f s m (by simpa using hs)]
    simp only [Fin.val_zero, List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]

theorem scale_integral {n : ℕ} (H : (Fin n → ℝ) → ℝ) :
    ∫ u in Set.Ici (0 : Fin n → ℝ), H (fun i => 16 * u i) = ((16 : ℝ) ^ n)⁻¹ * ∫ t in Set.Ici (0 : Fin n → ℝ), H t := by
  rw [← integral_indicator measurableSet_Ici, ← integral_indicator measurableSet_Ici]
  have e : (fun u : Fin n → ℝ => (Set.Ici 0).indicator (fun u => H (fun i => 16 * u i)) u) =
      fun u => (Set.Ici 0).indicator H ((16 : ℝ) • u) := by
    funext u
    have hiff : ((16 : ℝ) • u ∈ Set.Ici 0) ↔ u ∈ Set.Ici 0 := by
      simp only [Set.mem_Ici, Pi.le_def, Pi.zero_apply, Pi.smul_apply, smul_eq_mul]
      exact forall_congr' fun i => ⟨fun h => by linarith, fun h => by linarith⟩
    by_cases hu : u ∈ Set.Ici 0
    · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (hiff.mpr hu)]; rfl
    · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (fun h => hu (hiff.mp h))]
  rw [e, Measure.integral_comp_smul, Module.finrank_fin_fun, smul_eq_mul]
  congr 1
  rw [abs_of_pos (by positivity)]

end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS2

section Src_Distinct67_WPF_MomAS3

open MeasureTheory Polynomial

noncomputable section

namespace Distinct67.WPF.MA

open Distinct67.WPF.Mom

def tpEval (T : List (ℕ × List ℤ)) (t : ℝ) : ℝ :=
  (T.map fun x => if (x.1 : ℝ) ≤ t then (toPoly x.2).eval (t - x.1) else 0).sum

def rawFactor (a : ℕ) (T : List (ℕ × List ℤ)) : List (ℕ × List ℤ) :=
  T.map fun x => (x.1, pmul x.2 (binpow x.1 (a + 1)))

theorem tpEval_rawFactor (a : ℕ) (T : List (ℕ × List ℤ)) (t : ℝ) :
    t ^ (a + 1) * tpEval T t = tpEval (rawFactor a T) t := by
  unfold tpEval rawFactor
  rw [← List.sum_map_mul_left, List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp]
  split_ifs
  · rw [toPoly_pmul, toPoly_binpow, eval_mul, eval_pow, eval_add, eval_C, eval_X]
    rw [show (x.1 : ℝ) + (t - x.1) = t by ring]; ring
  · ring

theorem factor_eq (a : ℕ) (T : List (ℕ × List ℤ)) :
    factor a T = (rawFactor a T).map fun y => (y.1, borel y.2) := by
  induction T with
  | nil => rfl
  | cons x T ih => exact congrArg _ ih

theorem lgetT_eq (l : List (List (ℕ × List ℤ))) (k : ℕ) : lgetT l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem lgetK_eq (l : List (List (List ℕ × ℤ))) (k : ℕ) : lgetK l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem len_eq (l : List ℕ) : len l = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg Nat.succ ih

theorem factors_eq (tps : List (List (ℕ × List ℤ))) :
    ∀ (as G : List ℕ), as.length = G.length →
      factors tps as G = List.zipWith (fun a g => factor a (tps.getD g [])) as G
  | [], [], _ => rfl
  | a :: as, g :: G, h => by
    show factor a (lgetT tps g) :: factors tps as G = _
    rw [lgetT_eq, factors_eq tps as G (by simpa using h)]
    rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

def maxLen (f : List (ℕ × List ℤ)) : ℕ := (f.map fun x => x.2.length).foldr max 0

def degBound (fs : List (List (ℕ × List ℤ))) : ℕ := (fs.map maxLen).sum

theorem le_maxLen (f : List (ℕ × List ℤ)) (x : ℕ × List ℤ) (hx : x ∈ f) : x.2.length ≤ maxLen f := by
  induction f with
  | nil => simp at hx
  | cons y f ih =>
    simp only [maxLen, List.map_cons, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.mp hx with rfl | h
    · exact le_max_left _ _
    · exact (ih h).trans (le_max_right _ _)

theorem secs_degBound (fs : List (List (ℕ × List ℤ))) :
    ∀ s ∈ secs fs, (s.map fun x => x.2.length).sum ≤ degBound fs := by
  induction fs with
  | nil => intro s hs; simp [secs] at hs; simp [hs]
  | cons f fs ih =>
    intro s hs
    simp only [secs, List.mem_flatMap, List.mem_map] at hs
    obtain ⟨x, hx, s', hs', rfl⟩ := hs
    have h1 := ih s' hs'
    have h2 := le_maxLen f x hx
    unfold degBound at h1 ⊢
    simp only [List.map_cons, List.sum_cons]
    omega

theorem shiftOf_map (s : List (ℕ × List ℤ)) :
    shiftOf (s.map fun y => (y.1, borel y.2)) = shiftOf s := by
  unfold shiftOf
  rw [List.map_map]
  rfl

theorem blk_factors {fw : List ℤ} (hfw : FwOK fw) (d : ℕ) (RF : List (List (ℕ × List ℤ)))
    (hdeg : 1 + degBound (RF.map (List.map fun y => (y.1, borel y.2))) + (d + 1) ≤ 33) :
    (blk fw (d + 1) (RF.map (List.map fun y => (y.1, borel y.2))) 0 [1] : ℝ) =
      (Nat.factorial 32 : ℝ) * ((secs RF).map fun s => if shiftOf s < 8 then
        lam ((8 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod) else 0).sum := by
  rw [blk_secs _ _ _ 0 (by norm_num), secs_map, List.map_map, Int.cast_list_sum, List.map_map,
    ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  simp only [Function.comp, shiftOf_map, Nat.zero_add]
  split_ifs with h
  · have hlen : (accQ [1] (s.map fun y => (y.1, borel y.2))).length + (d + 1) ≤ 33 := by
      have h1 := accQ_length [1] (s.map fun y => (y.1, borel y.2))
      have h2 := secs_degBound _ (s.map fun y => (y.1, borel y.2))
        (by rw [secs_map]; exact List.mem_map_of_mem hs)
      simp only [List.length_singleton] at h1
      omega
    rw [leafV, evalQ_lam hfw _ _ _ hlen, toPoly_accQ]
    simp only [toPoly_cons, toPoly_nil, mul_zero, add_zero, List.map_map]
    rw [Int.cast_one, map_one, one_mul]
    have hp : (List.map ((fun x => toPoly x.2) ∘ fun y : ℕ × List ℤ => (y.1, borel y.2)) s) =
        List.map (fun x => borelP (toPoly x.2)) s := List.map_congr_left fun x _ => toPoly_borel x.2
    rw [hp]
    congr 2
    push_cast [Nat.cast_sub h.le]
    ring
  · simp

theorem getD_ofFn {α : Type*} {n : ℕ} (f : Fin n → α) (i : Fin n) (x : α) : (List.ofFn f).getD i x = f i := by
  rw [List.getD_eq_getElem _ _ (by simp)]
  simp

def secTerm {n : ℕ} (s : List (ℕ × List ℤ)) (t : Fin n → ℝ) : ℝ :=
  (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) * ∏ i : Fin n, (if ((s.getD i (0, [])).1 : ℝ) ≤ t i then
    (toPoly (s.getD i (0, [])).2).eval (t i - (s.getD i (0, [])).1) else 0)

theorem secTerm_integrable {n : ℕ} (s : List (ℕ × List ℤ)) :
    IntegrableOn (fun t : Fin n → ℝ => secTerm s t) (Set.Ici 0) := by
  have hB : ∀ i : Fin n, ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ Set.Icc (0 : ℝ) 8,
      |(toPoly (s.getD i (0, [])).2).eval x| ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 8)).exists_bound_of_continuousOn
      (toPoly (s.getD i (0, [])).2).continuous.continuousOn
    exact ⟨max B 0, le_max_right _ _, fun x hx => (hB x hx).trans (le_max_left _ _)⟩
  choose B hB0 hB using hB
  refine integrableOn_Ici_simplex (R := 8) (C := ∏ i, B i) ?_ (fun t ht => ?_) (fun t ht h0 => ?_)
  · refine (measurable_const.ite (measurableSet_le (Finset.measurable_sum _ fun i _ => measurable_pi_apply i)
      measurable_const) measurable_const).mul (Finset.measurable_prod _ fun i _ => ?_)
    refine Measurable.ite (measurableSet_le measurable_const (measurable_pi_apply i)) ?_ measurable_const
    exact (toPoly _).continuous.measurable.comp ((measurable_pi_apply i).sub measurable_const)
  · unfold secTerm
    split_ifs with h
    · rw [one_mul, Finset.abs_prod]
      refine Finset.prod_le_prod (fun i _ => abs_nonneg _) fun i _ => ?_
      split_ifs with hk
      · refine hB i _ ⟨by linarith, ?_⟩
        have : t i ≤ ∑ j, t j := Finset.single_le_sum (fun j _ => ht j) (Finset.mem_univ i)
        have : (0 : ℝ) ≤ ((s.getD i (0, [])).1 : ℝ) := Nat.cast_nonneg _
        linarith
      · simpa using hB0 i
    · simp only [zero_mul, abs_zero]
      exact Finset.prod_nonneg fun i _ => hB0 i
  · by_contra hc
    exact h0 (by unfold secTerm; rw [if_neg hc, zero_mul])

theorem secTerm_integral (d : ℕ) (s : List (ℕ × List ℤ)) (hs : s.length = d + 1) :
    ∫ t in Set.Ici (0 : Fin (d + 1) → ℝ), secTerm s t =
      if shiftOf s < 8 then lam ((8 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod)
      else 0 := by
  unfold secTerm
  rw [shift_integral (fun i => ((s.getD i (0, [])).1 : ℝ)) (fun i => Nat.cast_nonneg _) 8
    (fun i x => (toPoly (s.getD i (0, [])).2).eval x)]
  have hsum : ∑ i : Fin (d + 1), ((s.getD i (0, [])).1 : ℝ) = (shiftOf s : ℝ) := by
    unfold shiftOf
    rw [list_sum_getD (0, []) Prod.fst s (d + 1) hs]
    push_cast; rfl
  rw [hsum, list_prod_getD (0, []) (fun x => borelP (toPoly x.2)) s (d + 1) hs]
  split_ifs with h
  · exact leaf d _ _ (by
      have : (shiftOf s : ℝ) < 8 := by exact_mod_cast h
      linarith)
  · rcases (not_lt.mp h).eq_or_lt with h8 | h8
    · have h0 : (8 : ℝ) - (shiftOf s : ℝ) = 0 := by rw [← h8]; norm_num
      simp only [h0]
      rw [leaf d _ 0 le_rfl, lam_zero]
    · exact leaf_neg _ _ _ (by
        have : (8 : ℝ) < shiftOf s := by exact_mod_cast h8
        linarith)

theorem mono_pt (n : ℕ) (a : Fin n → ℕ) (T : Fin n → List (ℕ × List ℤ)) (t : Fin n → ℝ) :
    (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ((secs (List.ofFn fun i => rawFactor (a i) (T i))).map fun s => secTerm s t).sum := by
  have h1 : ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ∏ i : Fin n, (((List.ofFn fun i => rawFactor (a i) (T i)).getD i []).map fun x =>
        if (x.1 : ℝ) ≤ t i then (toPoly x.2).eval (t i - x.1) else 0).sum := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [tpEval_rawFactor, getD_ofFn]; rfl
  rw [h1, prod_sum_secs (0, []) _ n (by simp) (fun (i : Fin n) (x : ℕ × List ℤ) =>
    if (x.1 : ℝ) ≤ t i then (toPoly x.2).eval (t i - x.1) else 0), ← List.sum_map_mul_left]
  rfl

theorem mono_integrable (n : ℕ) (a : Fin n → ℕ) (T : Fin n → List (ℕ × List ℤ)) :
    IntegrableOn (fun t : Fin n → ℝ =>
      (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i))) (Set.Ici 0) := by
  have e := funext (mono_pt n a T)
  rw [e]
  exact integrable_list_sum _ _ _ fun s _ => secTerm_integrable s

theorem mono_integral (d : ℕ) (a : Fin (d + 1) → ℕ) (T : Fin (d + 1) → List (ℕ × List ℤ)) :
    ∫ t in Set.Ici (0 : Fin (d + 1) → ℝ),
        (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) * ∏ i, (t i ^ (a i + 1) * tpEval (T i) (t i)) =
      ((secs (List.ofFn fun i => rawFactor (a i) (T i))).map fun s => if shiftOf s < 8 then
        lam ((8 : ℝ) - shiftOf s) (d + 1) ((s.map fun x => borelP (toPoly x.2)).prod) else 0).sum := by
  rw [integral_congr_ae (Filter.Eventually.of_forall (mono_pt (d + 1) a T)),
    integral_list_sum _ _ _ (fun s _ => secTerm_integrable s)]
  congr 1
  refine List.map_congr_left fun s hs => ?_
  exact secTerm_integral d s (by rw [secs_length _ s hs]; simp)

def kEval (K : List (List ℕ × ℤ)) {n : ℕ} (t : Fin n → ℝ) : ℝ :=
  (K.map fun m => (m.2 : ℝ) * ∏ i, t i ^ (m.1.getD i 0)).sum

def Bt (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) : ℝ :=
  ∫ t in Set.Ici (0 : Fin G.length → ℝ), (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) * kEval K t *
    ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i))

def BFok (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) : Prop :=
  ∀ m ∈ K, m.1.length = G.length ∧ 1 + degBound (factors tps m.1 G) + G.length ≤ 33

theorem BF_eq (fw : List ℤ) (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ)) (G : List ℕ) :
    Mom.BF fw tps K G = (K.map fun m => m.2 * blk fw G.length (factors tps m.1 G) 0 [1]).sum := by
  show List.rec (motive := fun _ => Int) 0
    (fun m _ ih => Int.add (Int.mul m.2 (blk fw (len G) (factors tps m.1 G) 0 [Int.ofNat 1])) ih) K = _
  rw [len_eq]
  induction K with
  | nil => rfl
  | cons m K ih => simp only [List.map_cons, List.sum_cons]; rw [← ih]; rfl

theorem blk_mono {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (as G : List ℕ) (d : ℕ)
    (hG : G.length = d + 1) (hlen : as.length = G.length) (hdeg : 1 + degBound (factors tps as G) + G.length ≤ 33) :
    (blk fw G.length (factors tps as G) 0 [1] : ℝ) = (Nat.factorial 32 : ℝ) *
      ∫ t in Set.Ici (0 : Fin G.length → ℝ), (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (as.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i)) := by
  have hf : factors tps as G = (List.ofFn fun i : Fin G.length =>
      rawFactor (as.getD i 0) (tps.getD (G.getD i 0) [])).map (List.map fun y => (y.1, borel y.2)) := by
    rw [factors_eq tps as G hlen]
    refine List.ext_getElem (by simp [hlen]) fun j h1 h2 => ?_
    have hj : j < G.length := by rw [List.length_zipWith] at h1; omega
    rw [List.getElem_zipWith, List.getElem_map, List.getElem_ofFn, factor_eq]
    simp only [Fin.val_mk]
    rw [List.getD_eq_getElem as 0 (show j < as.length by omega), List.getD_eq_getElem G 0 hj]
  rw [hf] at hdeg ⊢
  revert hdeg
  generalize hn : G.length = n
  intro hdeg
  rw [hG] at hn
  subst hn
  rw [blk_factors hfw _ _ hdeg, mono_integral]

theorem BF_sound {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (K : List (List ℕ × ℤ))
    (d : ℕ) (G : List ℕ) (hG : G.length = d + 1) (hok : BFok tps K G) :
    (Mom.BF fw tps K G : ℝ) = (Nat.factorial 32 : ℝ) * Bt tps K G := by
  have hpt : ∀ t : Fin G.length → ℝ, (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) * kEval K t *
      ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i)) =
      (K.map fun m => (m.2 : ℝ) * ((if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i)))).sum := by
    intro t
    unfold kEval
    rw [mul_comm _ (List.sum _), mul_assoc, ← List.sum_map_mul_right]
    congr 1
    refine List.map_congr_left fun m _ => ?_
    rw [show (∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i))) =
      (∏ i, t i ^ (m.1.getD i 0)) * ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i)) by
      rw [← Finset.prod_mul_distrib]; exact Finset.prod_congr rfl fun i _ => by ring]
    ring
  have hint : ∀ m ∈ K, Integrable (fun t : Fin G.length → ℝ => (m.2 : ℝ) *
      ((if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) *
        ∏ i, (t i ^ (m.1.getD i 0 + 1) * tpEval (tps.getD (G.getD i 0) []) (t i))))
      (volume.restrict (Set.Ici 0)) :=
    fun m _ => (mono_integrable G.length (fun i => m.1.getD i 0) (fun i => tps.getD (G.getD i 0) [])).const_mul _
  rw [BF_eq, Int.cast_list_sum, List.map_map, Bt, integral_congr_ae (Filter.Eventually.of_forall hpt),
    integral_list_sum _ _ _ hint, ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun m hm => ?_
  simp only [Function.comp]
  push_cast
  rw [blk_mono hfw tps m.1 G d hG (hok m hm).1 (hok m hm).2, integral_const_mul]
  ring

end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS3

section Src_Distinct67_WPF_MomAS4

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MA

open Distinct67 Distinct67.WPF.Raw

theorem sym_sum {n : ℕ} {ι : Type*} [Fintype ι] (ρ : ι → Equiv.Perm (Fin n)) (H G : (Fin n → ℝ) → ℝ)
    (hH : ∀ x u, H (fun i => u (ρ x i)) = H u)
    (hint : ∀ x, IntegrableOn (fun u => H u * G (fun i => u (ρ x i))) (Set.Ici 0)) :
    ∫ u in Set.Ici (0 : Fin n → ℝ), H u * ∑ x, G (fun i => u (ρ x i)) =
      (Fintype.card ι : ℝ) * ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G u := by
  simp_rw [Finset.mul_sum]
  rw [integral_finset_sum _ fun x _ => hint x]
  have h1 : ∀ x, ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G (fun i => u (ρ x i)) =
      ∫ u in Set.Ici (0 : Fin n → ℝ), H u * G u := by
    intro x
    rw [← setIntegral_Ici_comp_perm (fun u => H u * G u) (ρ x)]
    congr 1
    funext u
    rw [hH]
  simp only [h1, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem split_var {n : ℕ} (k : Fin (n + 1)) (g : ℝ → ℝ) (H : (Fin n → ℝ) → ℝ) :
    ∫ w in Set.Ici (0 : Fin (n + 1) → ℝ), g (w k) * H (fun j => w (k.succAbove j)) =
      (∫ x in Set.Ici (0 : ℝ), g x) * ∫ v in Set.Ici (0 : Fin n → ℝ), H v := by
  set e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) k with he
  have hp : MeasurePreserving e volume (volume.prod volume) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure ℝ)) k
  have hev : ∀ w, e w = (w k, fun j => w (k.succAbove j)) := fun w => rfl
  have hpre : Set.Ici (0 : Fin (n + 1) → ℝ) = e ⁻¹' (Set.Ici 0 ×ˢ Set.Ici 0) := by
    ext w
    simp only [Set.mem_Ici, Set.mem_preimage, Set.mem_prod, hev, Pi.le_def, Pi.zero_apply]
    constructor
    · intro h; exact ⟨h k, fun j => h _⟩
    · intro h i
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact h.1
      · exact h.2 j
  have e2 : (fun w : Fin (n + 1) → ℝ => g (w k) * H (fun j => w (k.succAbove j))) =
      fun w => (fun p : ℝ × (Fin n → ℝ) => g p.1 * H p.2) (e w) := by
    funext w; rw [hev]
  rw [hpre, e2, hp.setIntegral_preimage_emb e.measurableEmbedding (fun p => g p.1 * H p.2),
    ← Measure.prod_restrict, integral_prod_mul]

def liftLast {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n + 1)) :=
  (finSuccEquivLast.trans (Equiv.optionCongr π)).trans finSuccEquivLast.symm

theorem liftLast_castSucc {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    liftLast π i.castSucc = (π i).castSucc := by
  simp [liftLast]

theorem single_f_self (d : ℕ) (F : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) : (Kern.single d F).f d u = F u := by
  simp [Kern.single]

theorem concSingle (d : ℕ) (F : (Fin d → ℝ) → ℝ) : Conc (Kern.single d F) d := by
  intro r hr u
  simp [Kern.single, hr]

theorem concJprod (σs : List (ℝ → ℝ)) : Conc (jprod σs) σs.length := fun r hr u => jprod_f_ne σs hr u

theorem mul_jk_f (g : ℝ → ℝ) (L : Kern) (n : ℕ) (w : Fin (n + 1) → ℝ) :
    (jk g * L).f (n + 1) w = ∑ k : Fin (n + 1), g (w k) * L.f n (fun j => w (k.succAbove j)) := by
  classical
  rw [Kern.mul_f]
  have hzero : ∀ S : Finset (Fin (n + 1)), S ∉ Finset.univ.image (fun k => ({k} : Finset (Fin (n + 1)))) →
      (jk g).f S.card (Kern.restrict w S) * L.f Sᶜ.card (Kern.restrict w Sᶜ) = 0 := by
    intro S hS
    have hc : S.card ≠ 1 := by
      intro h
      obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp h
      exact hS (Finset.mem_image_of_mem _ (Finset.mem_univ k))
    simp [jk, Kern.single, hc]
  rw [← Finset.sum_subset (Finset.subset_univ _) (fun S _ hS => hzero S hS),
    Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  · rw [Kern.f_restrict_eq (jk g) w {k} (fun _ : Fin 1 => k) (fun a b h => absurd h (by
        rw [Subsingleton.elim a b]; exact lt_irrefl _)) (fun _ => Finset.mem_singleton_self k)
        (Finset.card_singleton k)]
    simp [jk, Kern.single]
  · refine Kern.f_restrict_eq L w {k}ᶜ k.succAbove (Fin.strictMono_succAbove k) (fun j => ?_) ?_
    · simp [Fin.succAbove_ne]
    · rw [Finset.card_compl, Finset.card_singleton, Fintype.card_fin]; rfl

theorem jprod2_f (τ₁ τ₂ : ℝ → ℝ) (u : Fin 2 → ℝ) :
    (jprod [τ₁, τ₂]).f 2 u = ∑ π : Equiv.Perm (Fin 2), τ₁ (u (π 0)) * τ₂ (u (π 1)) := by
  have h := jprod_f_self [τ₁, τ₂] u
  simpa [Fin.prod_univ_two] using h

theorem jprod1_f (τ : ℝ → ℝ) (u : Fin 1 → ℝ) : (jprod [τ]).f 1 u = τ (u 0) := by
  have h := jprod_f_self [τ] u
  simpa using h

def BM (f : ℝ → ℝ) : Prop := Measurable f ∧ ∃ C, ∀ x, |f x| ≤ C

theorem integrableOn_prod_mul' {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : FnRegular F) {G : (Fin n → ℝ) → ℝ}
    (hG : Measurable G) {C : ℝ} (hC : ∀ u, |G u| ≤ C) :
    IntegrableOn (fun u => (∏ i, u i) * (F u * G u)) (Set.Ici 0) := by
  obtain ⟨CF, hCF⟩ := hF.bdd
  obtain ⟨R, hR⟩ := hF.supp
  refine integrableOn_prod_mul (hF.meas.mul hG) (C := CF * C) (R := R) (fun u => ?_) (fun u hu => ?_)
  · rw [abs_mul]
    exact mul_le_mul (hCF u) (hC u) (abs_nonneg _) ((abs_nonneg _).trans (hCF u))
  · exact hR u (left_ne_zero_of_mul hu)

theorem bm2 {n : ℕ} {τ₁ τ₂ : ℝ → ℝ} (h₁ : BM τ₁) (h₂ : BM τ₂) (a b : Fin n) :
    Measurable (fun u : Fin n → ℝ => τ₁ (u a) * τ₂ (u b)) ∧ ∃ C, ∀ u : Fin n → ℝ, |τ₁ (u a) * τ₂ (u b)| ≤ C := by
  obtain ⟨m₁, C₁, hC₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂⟩ := h₂
  refine ⟨(m₁.comp (measurable_pi_apply a)).mul (m₂.comp (measurable_pi_apply b)), C₁ * C₂, fun u => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) ((abs_nonneg _).trans (hC₁ 0))

theorem pairing_22 {A : Kern} (hA : A.Regular) (hc : Conc A 2) (τ₁ τ₂ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) :
    pairing A (jprod [τ₁, τ₂]) =
      ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (A.f 2 u * (τ₁ (u 0) * τ₂ (u 1))) := by
  rw [pairing_conc_eq hc (concJprod [τ₁, τ₂])]
  simp_rw [jprod2_f]
  have hG := bm2 h₁ h₂ (0 : Fin 2) 1
  have key := sym_sum (ι := Equiv.Perm (Fin 2)) (fun π => π) (fun u => (∏ i, u i) * A.f 2 u)
    (fun u => τ₁ (u 0) * τ₂ (u 1))
    (fun π u => by
      simp only
      rw [show (fun i => u (π i)) = u ∘ π from rfl, hA.symm 2 π u]
      congr 1
      exact Equiv.prod_comp π u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 2) (hG.1.comp (Measurable.of_eval
        fun i => measurable_pi_apply (π i))) (fun u => hG.2.choose_spec fun i => u (π i))
      simpa [Fin.prod_univ_two, mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  simp

theorem pairing_21 {A : Kern} (hc : Conc A 2) (τ : ℝ → ℝ) :
    pairing A (jprod [τ]) = -∫ w in Set.Ici (0 : Fin 2 → ℝ), (∏ i, w i) * (A.f 2 w * τ (w 0)) := by
  rw [pairing_conc_succ (a := 1) hc (concJprod [τ])]
  simp only [jprod1_f, Nat.factorial_one, Nat.cast_one, inv_one, one_mul]
  rfl

theorem pairing_32 {A : Kern} (hA : A.Regular) (hc : Conc A 3) (τ₁ τ₂ : ℝ → ℝ) (h₁ : BM τ₁) (h₂ : BM τ₂) :
    pairing A (jprod [τ₁, τ₂]) =
      -∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) * (A.f 3 w * (τ₁ (w 0) * τ₂ (w 1))) := by
  rw [pairing_conc_succ (a := 2) hc (concJprod [τ₁, τ₂])]
  simp_rw [jprod2_f]
  have hG := bm2 h₁ h₂ (0 : Fin 3) 1
  have hinit : ∀ (w : Fin 3 → ℝ) (π : Equiv.Perm (Fin 2)),
      τ₁ (Fin.init w (π 0)) * τ₂ (Fin.init w (π 1)) =
        (fun v : Fin 3 → ℝ => τ₁ (v 0) * τ₂ (v 1)) (fun i => w (liftLast π i)) := by
    intro w π
    simp only [Fin.init]
    rw [show (0 : Fin 3) = (0 : Fin 2).castSucc from rfl, show (1 : Fin 3) = (1 : Fin 2).castSucc from rfl,
      liftLast_castSucc, liftLast_castSucc]
  simp_rw [hinit]
  have key := sym_sum (ι := Equiv.Perm (Fin 2)) liftLast (fun w => (∏ i, w i) * A.f 3 w)
    (fun v : Fin 3 → ℝ => τ₁ (v 0) * τ₂ (v 1))
    (fun π u => by
      simp only
      rw [show (fun i => u (liftLast π i)) = u ∘ liftLast π from rfl, hA.symm 3 (liftLast π) u]
      congr 1
      exact Equiv.prod_comp (liftLast π) u)
    (fun π => by
      have := integrableOn_prod_mul' (hA.reg 3) (hG.1.comp (Measurable.of_eval
        fun i => measurable_pi_apply (liftLast π i))) (fun u => hG.2.choose_spec fun i => u (liftLast π i))
      simpa [Fin.prod_univ_two, mul_assoc] using this)
  simp only [mul_assoc] at key ⊢
  rw [key, Fintype.card_perm, Fintype.card_fin]
  simp

end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS4

section Src_Distinct67_WPF_MomAS5

open MeasureTheory Polynomial

noncomputable section

namespace Distinct67.WPF.MA

open Distinct67 Distinct67.WPF Distinct67.WPF.Raw Distinct67.WPF.B16

def Bu {n : ℕ} (K' : (Fin n → ℝ) → ℝ) (g : Fin n → ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ici (0 : Fin n → ℝ), (∏ i, u i) * (K' u * ∏ i, g i (u i))

theorem Bu_eq {fw : List ℤ} (hfw : FwOK fw) (tps : List (List (ℕ × List ℤ))) (Kl : List (List ℕ × ℤ))
    (G : List ℕ) (d : ℕ) (hG : G.length = d + 1) (hok : BFok tps Kl G) (K' : (Fin G.length → ℝ) → ℝ) (scK : ℝ)
    (hK : ∀ u : Fin G.length → ℝ, (∀ i, 0 ≤ u i) →
      K' u = if ∑ i, u i ≤ 1 / 2 then scK * kEval Kl (fun i => 16 * u i) else 0)
    (g : Fin G.length → ℝ → ℝ) (sc : Fin G.length → ℝ)
    (hg : ∀ i u, 0 < u → u ≤ 1 / 2 → g i u = sc i * tpEval (tps.getD (G.getD i 0) []) (16 * u)) :
    Bu K' g = scK * (∏ i, sc i) * ((256 : ℝ) ^ G.length)⁻¹ * ((Mom.BF fw tps Kl G : ℝ) / (Nat.factorial 32 : ℝ)) := by
  set H : (Fin G.length → ℝ) → ℝ := fun t => (if ∑ i, t i ≤ 8 then (1 : ℝ) else 0) * kEval Kl t *
    ∏ i, (t i * tpEval (tps.getD (G.getD i 0) []) (t i))
  have hpt : ∀ u ∈ Set.Ici (0 : Fin G.length → ℝ), (∏ i, u i) * (K' u * ∏ i, g i (u i)) =
      scK * (∏ i, sc i) * ((16 : ℝ) ^ G.length)⁻¹ * H (fun i => 16 * u i) := by
    intro u hu
    have hu' : ∀ i, 0 ≤ u i := hu
    by_cases hz : ∃ i, u i = 0
    · obtain ⟨i, hi⟩ := hz
      have h1 : (∏ i, u i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      have h2 : (∏ j, (16 * u j * tpEval (tps.getD (G.getD j 0) []) (16 * u j))) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi]; ring)
      simp only [H, h1, h2, zero_mul, mul_zero]
    · push Not at hz
      have hpos : ∀ i, 0 < u i := fun i => lt_of_le_of_ne (hu' i) (hz i).symm
      by_cases hs : ∑ i, u i ≤ 1 / 2
      · have hle : ∀ i, u i ≤ 1 / 2 := fun i =>
          (Finset.single_le_sum (fun j _ => hu' j) (Finset.mem_univ i)).trans hs
        have h16 : ∑ i, 16 * u i ≤ 8 := by rw [← Finset.mul_sum]; linarith
        rw [hK u hu', if_pos hs]
        simp only [H, if_pos h16, one_mul]
        rw [Finset.prod_congr rfl fun i _ => hg i (u i) (hpos i) (hle i)]
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const,
          Finset.card_univ, Fintype.card_fin]
        field_simp
      · have h16 : ¬ ∑ i, 16 * u i ≤ 8 := by rw [← Finset.mul_sum]; intro h; exact hs (by linarith)
        rw [hK u hu', if_neg hs]
        simp only [H, if_neg h16, zero_mul, mul_zero]
  have hBt : ∫ t in Set.Ici (0 : Fin G.length → ℝ), H t = Bt tps Kl G := rfl
  unfold Bu
  rw [setIntegral_congr_fun measurableSet_Ici hpt, integral_const_mul, scale_integral, hBt,
    BF_sound hfw tps Kl d G hG hok]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  rw [show (256 : ℝ) = 16 * 16 by norm_num, mul_pow]
  field_simp

theorem tpEval_nil (t : ℝ) : tpEval [] t = 0 := rfl

theorem tpEval_cons (k : ℕ) (D : List ℤ) (T : List (ℕ × List ℤ)) (t : ℝ) :
    tpEval ((k, D) :: T) t = (if (k : ℝ) ≤ t then (toPoly D).eval (t - k) else 0) + tpEval T t := rfl

theorem hat_tp (m : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    max 0 (1 - |t - m|) = tpEval [(m - 1, [0, 1]), (m, [0, -2]), (m + 1, [0, 1])] t := by
  simp only [tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C, eval_mul, eval_X,
    mul_zero, add_zero, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_add, one_mul]
  have hm' : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by rw [Nat.cast_sub hm]; simp
  rw [hm']
  push_cast
  by_cases h1 : (m : ℝ) - 1 ≤ t
  · by_cases h2 : (m : ℝ) ≤ t
    · by_cases h3 : (m : ℝ) + 1 ≤ t
      · rw [if_pos h1, if_pos h2, if_pos h3, abs_of_nonneg (by linarith), max_eq_left (by linarith)]; ring
      · rw [if_pos h1, if_pos h2, if_neg h3, abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [if_pos h1, if_neg h2, if_neg (by linarith), abs_of_neg (by linarith), max_eq_right (by linarith)]; ring
  · rw [if_neg h1, if_neg (by linarith), if_neg (by linarith), abs_of_neg (by linarith),
      max_eq_left (by linarith)]; ring

def JL (c : ℕ) : Prop := c < 4 ∨ (8 ≤ c ∧ c < 23)

theorem hatJ (c : ℕ) (hc : 8 ≤ c ∧ c < 23) : jfun c = hat 16 (hm (c - 8)) := by
  obtain ⟨h1, h2⟩ := hc
  interval_cases c <;> rfl

#check (inferInstance : DecidableEq (List Int))
#check (inferInstance : DecidableEq (Nat × List Int))
#check (inferInstance : DecidableEq (List (Nat × List Int)))
set_option maxHeartbeats 1000000 in
local instance : DecidableEq Int := Int.decEq

theorem tps_hat (m : ℕ) (hm : 1 ≤ m ∧ m ≤ 6) :
    Mom.tps.getD (m + 4) [] = [(m - 1, [0, 1]), (m, [0, -2]), (m + 1, [0, 1])] := by
  obtain ⟨h1, h2⟩ := hm
  interval_cases m <;> rfl

theorem jfun_tp (c : ℕ) (hc : JL c) (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1 / 2) :
    jfun c u = (pfScale c : ℝ) * tpEval (Mom.tps.getD (pfIdx c) []) (16 * u) := by
  have hon : 0 < u ∧ u ≤ 1 / 2 := ⟨h0, h1⟩
  have h16 : (0 : ℝ) ≤ 16 * u := by linarith
  rcases hc with hc | hc
  · interval_cases c
    · show onHalf (fun _ => 1) u = _
      rw [onHalf, if_pos hon, show pfIdx 0 = 0 from rfl, show Mom.tps.getD 0 [] = [(0, [1])] by rfl]
      simp [pfScale, tpEval_cons, tpEval_nil, h16]
    · show onHalf (fun u => u) u = _
      rw [onHalf, if_pos hon, show pfIdx 1 = 1 from rfl, show Mom.tps.getD 1 [] = [(0, [0, 1])] by rfl]
      simp [pfScale, tpEval_cons, tpEval_nil, h16]
    · show onHalf (fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) u = _
      rw [onHalf, if_pos hon, show pfIdx 2 = 2 from rfl,
        show Mom.tps.getD 2 [] = [(0, [192, 8, -1])] by rfl]
      simp [pfScale, tpEval_cons, tpEval_nil, h16]
      ring
    · show onHalf (fun u => u ^ 3) u = _
      rw [onHalf, if_pos hon, show pfIdx 3 = 3 from rfl,
        show Mom.tps.getD 3 [] = [(0, [0, 0, 0, 1])] by rfl]
      simp [pfScale, tpEval_cons, tpEval_nil, h16]
      ring
  · rw [hatJ c hc]
    have hsc : (pfScale c : ℝ) = 1 := by
      unfold pfScale
      rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      simp
    have hidx : pfIdx c = c - 4 := by unfold pfIdx; rw [if_neg (by omega)]
    rw [hsc, one_mul, hidx]
    obtain ⟨hc1, hc2⟩ := hc
    by_cases hc8 : c = 8
    · subst hc8
      show hat 16 0 u = tpEval (Mom.tps.getD 4 []) (16 * u)
      rw [show Mom.tps.getD 4 [] = [(0, [1, -1]), (1, [0, 1])] by rfl]
      simp only [hat, if_pos rfl, tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C,
        eval_mul, eval_X, mul_zero, add_zero]
      push_cast
      by_cases hu : u ≤ 1 / 16
      · rw [if_pos ⟨h0, by simpa using hu⟩, if_pos h16]
        by_cases hu1 : (1 : ℝ) ≤ 16 * u
        · rw [if_pos hu1]; have : u = 1 / 16 := by linarith
          subst this; norm_num
        · rw [if_neg hu1]; ring
      · rw [if_neg (fun h => hu (by simpa using h.2)), if_pos h16, if_pos (by linarith)]; ring
    have hm1 : 1 ≤ hm (c - 8) := by unfold hm; split_ifs <;> omega
    have hhat : ∀ m, 1 ≤ m → hat 16 m u = max 0 (1 - |16 * u - m|) := by
      intro m hm; unfold hat; rw [if_neg (by omega)]; push_cast; rfl
    rw [hhat _ hm1]
    by_cases hc14 : c ≤ 14
    · have hmv : hm (c - 8) = c - 8 := by unfold hm; rw [if_pos (by omega)]
      rw [hmv, show c - 4 = (c - 8) + 4 by omega, tps_hat (c - 8) ⟨by omega, by omega⟩]
      exact hat_tp _ (by omega) _
    · have hmv : hm (c - 8) = c - 7 := by unfold hm; rw [if_neg (by omega)]; omega
      rw [hmv]
      have h8 : 16 * u ≤ 8 := by linarith
      by_cases hc15 : c = 15
      · subst hc15
        rw [show Mom.tps.getD (15 - 4) [] = [(7, [0, 1])] by rfl]
        simp only [tpEval_cons, tpEval_nil, toPoly_cons, toPoly_nil, eval_add, eval_C, eval_mul, eval_X,
          mul_zero, add_zero]
        push_cast
        by_cases h7 : (7 : ℝ) ≤ 16 * u
        · rw [if_pos h7, abs_of_nonpos (by norm_num; linarith), max_eq_right (by norm_num; linarith)]; ring
        · rw [if_neg h7, max_eq_left (by norm_num; rw [abs_of_neg (by linarith)]; linarith)]
      · have hnil : Mom.tps.getD (c - 4) [] = [] := by
          interval_cases c <;> first | omega | rfl
        rw [hnil, tpEval_nil]
        have hc' : (9 : ℝ) ≤ ((c - 7 : ℕ) : ℝ) := by
          have : 9 ≤ c - 7 := by omega
          exact_mod_cast this
        rw [max_eq_left (by rw [abs_of_neg (by linarith)]; linarith)]

theorem tps_one (t : ℝ) (ht : 0 ≤ t) : tpEval (Mom.tps.getD 20 []) t = 1 := by
  rw [show Mom.tps.getD 20 [] = [(0, [1])] by rfl]
  simp [tpEval_cons, tpEval_nil, ht]

theorem kEval_S (t : Fin 2 → ℝ) : kEval (Mom.kers.getD 0 []) t = 1 := by
  rw [show Mom.kers.getD 0 [] = [([0, 0], 1)] by rfl]
  simp [kEval]

theorem kEval_V (t : Fin 2 → ℝ) : kEval (Mom.kers.getD 1 []) t = t 0 + t 1 := by
  rw [show Mom.kers.getD 1 [] = [([0, 1], 1), ([1, 0], 1)] by rfl]
  simp [kEval, Fin.prod_univ_two]; ring

theorem kEval_T (t : Fin 3 → ℝ) : kEval (Mom.kers.getD 2 []) t = 1 := by
  rw [show Mom.kers.getD 2 [] = [([0, 0, 0], 1)] by rfl]
  simp [kEval, Fin.prod_univ_three]

theorem kEval_A (t : Fin 3 → ℝ) : kEval (Mom.kers.getD 3 []) t = t 0 + t 1 + t 2 := by
  rw [show Mom.kers.getD 3 [] = [([0, 0, 1], 1), ([0, 1, 0], 1), ([1, 0, 0], 1)] by rfl]
  simp [kEval, Fin.prod_univ_three]; ring

def kIdx (a : ℕ) : ℕ := if a = 4 then 0 else if a = 5 then 2 else if a = 6 then 1 else 3

def scK (a : ℕ) : ℚ := if a = 4 ∨ a = 5 then 1 else if a = 6 then 1 / 32 else 1 / 48

theorem onSimplex_eq {d : ℕ} (K : (Fin d → ℝ) → ℝ) (u : Fin d → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex K u = if ∑ i, u i ≤ 1 / 2 then K u else 0 := by
  unfold onSimplex
  by_cases h : ∑ i, u i ≤ 1 / 2
  · rw [if_pos ⟨hu, h⟩, if_pos h]
  · rw [if_neg (fun h' => h h'.2), if_neg h]

theorem kerS (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun _ => (1 : ℝ)) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 4 : ℝ) * kEval (Mom.kers.getD (kIdx 4) []) (fun i => 16 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 4 = 0 from rfl, kEval_S]; simp [scK]

theorem kerT (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun _ => (1 : ℝ)) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 5 : ℝ) * kEval (Mom.kers.getD (kIdx 5) []) (fun i => 16 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 5 = 2 from rfl, kEval_T]; simp [scK]

theorem kerV (u : Fin 2 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 6 : ℝ) * kEval (Mom.kers.getD (kIdx 6) []) (fun i => 16 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 6 = 1 from rfl, kEval_V]
  simp only [scK]; norm_num; split_ifs <;> ring

theorem kerA (u : Fin 3 → ℝ) (hu : ∀ i, 0 ≤ u i) :
    onSimplex (fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) u =
      if ∑ i, u i ≤ 1 / 2 then (scK 7 : ℝ) * kEval (Mom.kers.getD (kIdx 7) []) (fun i => 16 * u i) else 0 := by
  rw [onSimplex_eq _ u hu, show kIdx 7 = 3 from rfl, kEval_A]
  simp only [scK]; norm_num; split_ifs <;> ring

end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS5

section Src_Distinct67_WPF_MomAS6

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MA

open Distinct67 Distinct67.WPF Distinct67.WPF.Raw Distinct67.WPF.B16

def AD : Mom.AData := ⟨Mom.fw, Mom.tps, Mom.kers, Mom.tblI, Mom.tblJ⟩

theorem fw_ok : FwOK Mom.fw := by
  have h1 : Mom.fw.length = 33 := by decide +kernel
  have h2 : ∀ m, m < 33 → Mom.fw.getD m 0 * (m.factorial : ℤ) = (Nat.factorial 32 : ℤ) := by decide +kernel
  refine ⟨h1, fun m hm => ?_⟩
  exact_mod_cast h2 m hm

theorem jfun_BM (c : ℕ) : BM (jfun c) := by
  have hreg := letterOf_regular c
  cases h : letterOf c with
  | J σ len =>
    have hj : jfun c = σ := by simp only [jfun, h]
    rw [h] at hreg
    obtain ⟨-, -, hF, -⟩ := hreg
    rw [hj]
    refine ⟨?_, ?_⟩
    · have e : σ = (fun u : Fin 1 → ℝ => σ (u 0)) ∘ (fun x => fun _ => x) := rfl
      rw [e]
      exact hF.meas.comp (Measurable.of_eval fun _ => measurable_id)
    · obtain ⟨C, hC⟩ := hF.bdd
      exact ⟨C, fun x => hC (fun _ => x)⟩
  | A d K len =>
    have hj : jfun c = fun _ => 0 := by simp only [jfun, h]
    rw [hj]
    exact ⟨measurable_const, 0, fun x => by simp⟩

theorem jfun_supp (c : ℕ) (x : ℝ) (hx : jfun c x ≠ 0) : 0 ≤ x ∧ x ≤ 1 := by
  have hreg := letterOf_regular c
  cases h : letterOf c with
  | J σ len =>
    have hj : jfun c = σ := by simp only [jfun, h]
    rw [h] at hreg
    obtain ⟨-, hl, -, hs⟩ := hreg
    rw [hj] at hx
    exact ⟨(hs x hx).1, (hs x hx).2.trans hl⟩
  | A d K len =>
    have hj : jfun c = fun _ => 0 := by simp only [jfun, h]
    rw [hj] at hx
    exact absurd rfl hx

theorem evalP_toPoly (p : List ℤ) (t : ℝ) : MJ.evalP p t = (toPoly p).eval t := by
  induction p with
  | nil => simp [MJ.evalP_nil]
  | cons a p ih => rw [MJ.evalP_cons, ih, toPoly_cons]; simp

def JLq (c : ℕ) : Prop := JL c ∨ c = 23

theorem jfun_tp' (c : ℕ) (hc : JLq c) (u : ℝ) (h0 : 0 < u) (h1 : u ≤ 1 / 2) :
    jfun c u = (pfScale c : ℝ) * tpEval (Mom.tps.getD (pfIdx c) []) (16 * u) := by
  rcases hc with hc | rfl
  · exact jfun_tp c hc u h0 h1
  · rw [MJ.jfun_pv (i := 23) ⟨Or.inr (by norm_num), by norm_num⟩ h0]
    rw [show pfIdx 23 = 19 from rfl, show Mom.pfs.getD 19 [] = [(16, MJ.kL)] by rfl,
      show Mom.tps.getD 19 [] = [(0, MJ.kL)] by rfl]
    simp only [MJ.pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Set.indicator_apply,
      Set.mem_Iic, tpEval_cons, tpEval_nil]
    rw [if_pos (by push_cast; linarith), if_pos (by push_cast; linarith), evalP_toPoly]
    simp

theorem JLq_J (c : ℕ) (hc : JLq c) : (c < 4 ∨ 8 ≤ c) ∧ c < 24 := by
  rcases hc with (h | ⟨h1, h2⟩) | rfl <;> omega

theorem wkern_single (a : ℕ) : wkern [a] = (letterOf a).kern := by
  rw [wkern_cons, wkern_nil, mul_one]

theorem wkern_pair (f a : ℕ) (hf : f < 4) : wkern [f, a] = jk (jfun f) * (letterOf a).kern := by
  rw [wkern_cons, wkern_single, letterOf_kern_J (by omega)]

theorem wkern_C (C : List ℕ) (hC : ∀ c ∈ C, JLq c) : wkern C = jprod (C.map jfun) := by
  refine wkern_J ?_
  unfold isJ
  rw [List.all_eq_true]
  intro c hc
  have := JLq_J c (hC c hc)
  simp only [decide_eq_true_eq]
  omega

theorem hg2 (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) :
    ∀ (i : Fin 2) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂] : Fin 2 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂] : Fin 2 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂].getD i 0) []) (16 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1

theorem hg2one (c : ℕ) (h : JLq c) :
    ∀ (i : Fin 2) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c, fun _ => 1] : Fin 2 → ℝ → ℝ) i u =
      (![(pfScale c : ℝ), 1] : Fin 2 → ℝ) i * tpEval (Mom.tps.getD ([pfIdx c, 20].getD i 0) []) (16 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c h u h0 h1
  · simp only [Fin.isValue, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul]
    rw [show [pfIdx c, 20].getD 1 0 = 20 from rfl, tps_one _ (by linarith)]

theorem hg3one (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂) :
    ∀ (i : Fin 3) (u : ℝ), 0 < u → u ≤ 1 / 2 → (![jfun c₁, jfun c₂, fun _ => 1] : Fin 3 → ℝ → ℝ) i u =
      (![(pfScale c₁ : ℝ), pfScale c₂, 1] : Fin 3 → ℝ) i *
        tpEval (Mom.tps.getD ([pfIdx c₁, pfIdx c₂, 20].getD i 0) []) (16 * u) := by
  intro i u h0 h1
  fin_cases i
  · exact jfun_tp' c₁ h₁ u h0 h1
  · exact jfun_tp' c₂ h₂ u h0 h1
  · simp only [Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.tail_cons, one_mul]
    rw [show [pfIdx c₁, pfIdx c₂, 20].getD 2 0 = 20 from rfl, tps_one _ (by linarith)]

def KForm {d : ℕ} (K' : (Fin d → ℝ) → ℝ) (s : ℝ) (κ : ℕ) : Prop :=
  ∀ u : Fin d → ℝ, (∀ i, 0 ≤ u i) → K' u = if ∑ i, u i ≤ 1 / 2 then s * kEval (Mom.kers.getD κ []) (fun i => 16 * u i) else 0

theorem Bu2 (K' : (Fin 2 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ : ℕ) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂]) :
    ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1))) =
      s * (pfScale c₁ * pfScale c₂) * ((256 : ℝ) ^ 2)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 2) K' ![jfun c₁, jfun c₂] = s * (∏ i : Fin 2, (![(pfScale c₁ : ℝ), pfScale c₂] : Fin 2 → ℝ) i) *
      ((256 : ℝ) ^ 2)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂] 1 rfl hok K' s hK
      ![jfun c₁, jfun c₂] ![(pfScale c₁ : ℝ), pfScale c₂] (hg2 c₁ c₂ h₁ h₂)
  simp only [Bu, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at h ⊢
  exact h

theorem Bu2one (K' : (Fin 2 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c : ℕ) (h : JLq c)
    (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c, 20]) :
    ∫ u in Set.Ici (0 : Fin 2 → ℝ), (∏ i, u i) * (K' u * jfun c (u 0)) =
      s * pfScale c * ((256 : ℝ) ^ 2)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c, 20] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 2) K' ![jfun c, fun _ => 1] = s * (∏ i : Fin 2, (![(pfScale c : ℝ), 1] : Fin 2 → ℝ) i) *
      ((256 : ℝ) ^ 2)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c, 20] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c, 20] 1 rfl hok K' s hK
      ![jfun c, fun _ => 1] ![(pfScale c : ℝ), 1] (hg2one c h)
  simp only [Bu, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one] at h ⊢
  exact h

theorem Bu3one (K' : (Fin 3 → ℝ) → ℝ) (s : ℝ) (κ : ℕ) (hK : KForm K' s κ) (c₁ c₂ : ℕ) (h₁ : JLq c₁)
    (h₂ : JLq c₂) (hok : BFok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 20]) :
    ∫ u in Set.Ici (0 : Fin 3 → ℝ), (∏ i, u i) * (K' u * (jfun c₁ (u 0) * jfun c₂ (u 1))) =
      s * (pfScale c₁ * pfScale c₂) * ((256 : ℝ) ^ 3)⁻¹ *
        ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 20] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  have h : Bu (n := 3) K' ![jfun c₁, jfun c₂, fun _ => 1] =
      s * (∏ i : Fin 3, (![(pfScale c₁ : ℝ), pfScale c₂, 1] : Fin 3 → ℝ) i) *
      ((256 : ℝ) ^ 3)⁻¹ * ((Mom.BF Mom.fw Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 20] : ℝ) /
        (Nat.factorial 32 : ℝ)) :=
    Bu_eq fw_ok Mom.tps (Mom.kers.getD κ []) [pfIdx c₁, pfIdx c₂, 20] 2 rfl hok K' s hK
      ![jfun c₁, jfun c₂, fun _ => 1] ![(pfScale c₁ : ℝ), pfScale c₂, 1] (hg3one c₁ c₂ h₁ h₂)
  simp only [Bu, Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_one] at h ⊢
  exact h

end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS6

section Src_Distinct67_WPF_MomAS7

open MeasureTheory

noncomputable section

namespace Distinct67.WPF.MA

open Distinct67 Distinct67.WPF Distinct67.WPF.Raw Distinct67.WPF.B16

theorem kern_4 : (letterOf 4).kern = Kern.single 2 (onSimplex fun _ => (1 : ℝ)) := rfl
theorem kern_5 : (letterOf 5).kern = Kern.single 3 (onSimplex fun _ => (1 : ℝ)) := rfl
theorem kern_6 : (letterOf 6).kern = Kern.single 2 (onSimplex fun u : Fin 2 → ℝ => (u 0 + u 1) / 2) := rfl
theorem kern_7 : (letterOf 7).kern = Kern.single 3 (onSimplex fun u : Fin 3 → ℝ => (u 0 + u 1 + u 2) / 3) := rfl

theorem simplex2 (a : ℕ) (ha : a = 4 ∨ a = 6) : ∃ K' : (Fin 2 → ℝ) → ℝ, (letterOf a).kern = Kern.single 2 K' ∧
    KForm K' (scK a) (kIdx a) := by
  rcases ha with rfl | rfl
  · exact ⟨_, kern_4, kerS⟩
  · exact ⟨_, kern_6, kerV⟩

theorem simplex3 (a : ℕ) (ha : a = 5 ∨ a = 7) : ∃ K' : (Fin 3 → ℝ) → ℝ, (letterOf a).kern = Kern.single 3 K' ∧
    KForm K' (scK a) (kIdx a) := by
  rcases ha with rfl | rfl
  · exact ⟨_, kern_5, kerT⟩
  · exact ⟨_, kern_7, kerA⟩

theorem lgetL_eq (l : List (List ℤ)) (k : ℕ) : Mom.lgetL l k = l.getD k [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem lgetI_eq (l : List ℤ) (k : ℕ) : Mom.lgetI l k = l.getD k 0 := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => cases k with
    | zero => rfl
    | succ k => exact ih k

theorem pairA_A0 (a p₁ p₂ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂] = Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂] := by
  rcases ha with rfl | rfl <;> rfl

theorem pairA_B0 (a p : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, []) [p] = -Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p, 20] := by
  rcases ha with rfl | rfl <;> rfl

theorem pairA_B0' (a p₁ p₂ : ℕ) (ha : a = 5 ∨ a = 7) :
    Mom.pairA AD (kIdx a, []) [p₁, p₂] = -Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂, 20] := by
  rcases ha with rfl | rfl <;> rfl

theorem pairA_B1 (a f p₁ p₂ : ℕ) (ha : a = 4 ∨ a = 6) :
    Mom.pairA AD (kIdx a, [f]) [p₁, p₂] =
      -(Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₂, 20] * (Mom.tblI.getD f []).getD p₁ 0 +
        Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, 20] * (Mom.tblI.getD f []).getD p₂ 0 +
        Mom.tblJ.getD f 0 * Mom.BF Mom.fw Mom.tps (Mom.kers.getD (kIdx a) []) [p₁, p₂]) := by
  have h : ∀ κ, (κ = 0 ∨ κ = 1) → Mom.pairA AD (κ, [f]) [p₁, p₂] =
      -((Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₂, 20] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₁ +
        (Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, 20] * Mom.lgetI (Mom.lgetL Mom.tblI f) p₂ + 0)) +
        Mom.lgetI Mom.tblJ f * Mom.BF Mom.fw Mom.tps (Mom.lgetK Mom.kers κ) [p₁, p₂]) := by
    rintro κ (rfl | rfl) <;> rfl
  rw [h (kIdx a) (by rcases ha with rfl | rfl <;> simp [kIdx]), lgetK_eq, lgetL_eq, lgetI_eq, lgetI_eq, lgetI_eq]
  ring

theorem pair_A0 (a c₁ c₂ : ℕ) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [a]) (wkern [c₁, c₂]) = (scK a : ℝ) * (pfScale c₁ * pfScale c₂) * ((256 : ℝ) ^ 2)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hreg : (Kern.single 2 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_22 hreg (concSingle 2 K') _ _ (jfun_BM c₁) (jfun_BM c₂), pairA_A0 a _ _ ha]
  simp only [single_f_self]
  exact Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok

theorem pair_B0 (a c : ℕ) (ha : a = 4 ∨ a = 6) (h : JLq c)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c, 20]) :
    pairing (wkern [a]) (wkern [c]) = (scK a : ℝ) * pfScale c * ((256 : ℝ) ^ 2)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  rw [wkern_single, hk, wkern_C [c] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c' (rfl | h') <;> first | assumption | exact absurd h' id),
    List.map_cons, List.map_nil, pairing_21 (concSingle 2 K'), pairA_B0 a _ ha]
  simp only [single_f_self]
  rw [Bu2one K' _ _ hK c h hok]
  push_cast
  ring

theorem pair_B0' (a c₁ c₂ : ℕ) (ha : a = 5 ∨ a = 7) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂, 20]) :
    pairing (wkern [a]) (wkern [c₁, c₂]) = (scK a : ℝ) * (pfScale c₁ * pfScale c₂) * ((256 : ℝ) ^ 3)⁻¹ *
      ((Mom.pairA AD (kIdx a, []) [pfIdx c₁, pfIdx c₂] : ℝ) / (Nat.factorial 32 : ℝ)) := by
  obtain ⟨K', hk, hK⟩ := simplex3 a ha
  have hreg : (Kern.single 3 K').Regular := by rw [← hk, ← wkern_single]; exact wkern_regular _
  rw [wkern_single, hk, wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_32 hreg (concSingle 3 K') _ _ (jfun_BM c₁) (jfun_BM c₂), pairA_B0' a _ _ ha]
  simp only [single_f_self]
  rw [Bu3one K' _ _ hK c₁ c₂ h₁ h₂ hok]
  push_cast
  ring

theorem B1_terms (K' : (Fin 2 → ℝ) → ℝ) (hK : FnRegular K') (φ τ₁ τ₂ : ℝ → ℝ) (hφ : BM φ) (h₁ : BM τ₁)
    (h₂ : BM τ₂) (hφs : ∀ x, φ x ≠ 0 → 0 ≤ x ∧ x ≤ 1) :
    ∫ w in Set.Ici (0 : Fin 3 → ℝ), (∏ i, w i) *
        ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) * (τ₁ (w 0) * τ₂ (w 1))) =
      (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₁ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * τ₂ (v 0))) +
        (∫ x in Set.Ici (0 : ℝ), x * (φ x * τ₂ x)) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * τ₁ (v 0))) +
        (∫ x in Set.Ici (0 : ℝ), x * φ x) *
          (∫ v in Set.Ici (0 : Fin 2 → ℝ), (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1)))) := by
  obtain ⟨mφ, Cφ, hCφ⟩ := hφ
  obtain ⟨m₁, C₁, hC₁⟩ := h₁
  obtain ⟨m₂, C₂, hC₂⟩ := h₂
  obtain ⟨CK, hCK⟩ := hK.bdd
  obtain ⟨RK, hRK⟩ := hK.supp
  have hint : ∀ k : Fin 3, IntegrableOn (fun w : Fin 3 → ℝ => (∏ i, w i) *
      (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1)))) (Set.Ici 0) := by
    intro k
    refine integrableOn_prod_mul (C := Cφ * CK * (C₁ * C₂)) (R := max 1 RK) ?_ (fun w => ?_) (fun w hw => ?_)
    · exact ((mφ.comp (measurable_pi_apply k)).mul (hK.meas.comp (Measurable.of_eval
        fun j => measurable_pi_apply _))).mul ((m₁.comp (measurable_pi_apply 0)).mul
          (m₂.comp (measurable_pi_apply 1)))
    · rw [abs_mul, abs_mul, abs_mul]
      have h0 : 0 ≤ Cφ := (abs_nonneg _).trans (hCφ 0)
      have h1 : 0 ≤ C₁ := (abs_nonneg _).trans (hC₁ 0)
      have h2 : 0 ≤ C₂ := (abs_nonneg _).trans (hC₂ 0)
      have h3 : 0 ≤ CK := (abs_nonneg _).trans (hCK (fun _ => 0))
      exact mul_le_mul (mul_le_mul (hCφ _) (hCK _) (abs_nonneg _) h0)
        (mul_le_mul (hC₁ _) (hC₂ _) (abs_nonneg _) h1) (by positivity) (mul_nonneg h0 h3)
    · intro i
      have hφ0 : φ (w k) ≠ 0 := fun h => hw (by rw [h]; ring)
      have hK0 : K' (fun j => w (k.succAbove j)) ≠ 0 := fun h => hw (by rw [h]; ring)
      rcases Fin.eq_self_or_eq_succAbove k i with rfl | ⟨j, rfl⟩
      · exact ⟨(hφs _ hφ0).1, (hφs _ hφ0).2.trans (le_max_left _ _)⟩
      · exact ⟨(hRK _ hK0 j).1, (hRK _ hK0 j).2.trans (le_max_right _ _)⟩
  have e : ∀ w : Fin 3 → ℝ, (∏ i, w i) * ((∑ k : Fin 3, φ (w k) * K' (fun j => w (k.succAbove j))) *
      (τ₁ (w 0) * τ₂ (w 1))) = ∑ k : Fin 3, (∏ i, w i) *
        (φ (w k) * K' (fun j => w (k.succAbove j)) * (τ₁ (w 0) * τ₂ (w 1))) := by
    intro w; rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_finset_sum _ fun k _ => hint k,
    Fin.sum_univ_three]
  have e0 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 0) * K' (fun j => w ((0 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 0 * (φ (w 0) * τ₁ (w 0))) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * τ₂ (v 0))) (fun j => w ((0 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  have e1 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 1) * K' (fun j => w ((1 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 1 * (φ (w 1) * τ₂ (w 1))) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * τ₁ (v 0))) (fun j => w ((1 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  have e2 : ∀ w : Fin 3 → ℝ, (∏ i, w i) * (φ (w 2) * K' (fun j => w ((2 : Fin 3).succAbove j)) *
      (τ₁ (w 0) * τ₂ (w 1))) = (w 2 * φ (w 2)) *
        ((fun v : Fin 2 → ℝ => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))
          (fun j => w ((2 : Fin 3).succAbove j))) := by
    intro w
    simp only [Fin.prod_univ_three, Fin.prod_univ_two]
    simp [Fin.succAbove]
    ring
  rw [integral_congr_ae (Filter.Eventually.of_forall e0), integral_congr_ae (Filter.Eventually.of_forall e1),
    integral_congr_ae (Filter.Eventually.of_forall e2)]
  rw [split_var 0 (fun x => x * (φ x * τ₁ x)) (fun v => (∏ i, v i) * (K' v * τ₂ (v 0))),
    split_var 1 (fun x => x * (φ x * τ₂ x)) (fun v => (∏ i, v i) * (K' v * τ₁ (v 0))),
    split_var 2 (fun x => x * φ x) (fun v => (∏ i, v i) * (K' v * (τ₁ (v 0) * τ₂ (v 1))))]

theorem pair_B1 (f a c₁ c₂ : ℕ) (hf : f < 4) (ha : a = 4 ∨ a = 6) (h₁ : JLq c₁) (h₂ : JLq c₂)
    (hok1 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, 20])
    (hok2 : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₂, 20])
    (hok : BFok Mom.tps (Mom.kers.getD (kIdx a) []) [pfIdx c₁, pfIdx c₂]) :
    pairing (wkern [f, a]) (wkern [c₁, c₂]) =
      (scK a : ℝ) * (pfScale f * (pfScale c₁ * pfScale c₂)) * ((256 : ℝ) ^ 3)⁻¹ *
        ((Mom.pairA AD (kIdx a, [f]) [pfIdx c₁, pfIdx c₂] : ℝ) / ((Nat.factorial 32 : ℝ) * LCq)) := by
  obtain ⟨K', hk, hK⟩ := simplex2 a ha
  have hKr : FnRegular K' := by
    have h := (wkern_regular [a]).reg 2
    rw [wkern_single, hk] at h
    have e : (Kern.single 2 K').f 2 = K' := funext (single_f_self 2 K')
    rwa [e] at h
  have hreg := wkern_regular [f, a]
  have hconc : Conc (wkern [f, a]) 3 := by
    have h := wkern_conc [f, a]
    have hd : wdeg [f, a] = 3 := by
      rcases ha with rfl | rfl <;> interval_cases f <;> rfl
    rwa [hd] at h
  have hfJ : (f < 4 ∨ 8 ≤ f) ∧ f < 24 := ⟨Or.inl hf, by omega⟩
  rw [wkern_C [c₁, c₂] (by simp only [List.mem_cons, List.not_mem_nil]; rintro c (rfl | rfl | h) <;> first | assumption | exact absurd h id),
    List.map_cons, List.map_cons, List.map_nil,
    pairing_32 hreg hconc _ _ (jfun_BM c₁) (jfun_BM c₂)]
  rw [wkern_pair f a hf, hk]
  simp only [mul_jk_f, single_f_self]
  rw [B1_terms K' hKr (jfun f) _ _ (jfun_BM f) (jfun_BM c₁) (jfun_BM c₂) (jfun_supp f)]
  have hI1 : ∀ c, JLq c → ∫ x in Set.Ici (0 : ℝ), x * (jfun f x * jfun c x) = I1 f c := fun c _ => rfl
  rw [hI1 c₁ h₁, hI1 c₂ h₂, show (∫ x in Set.Ici (0 : ℝ), x * jfun f x) = M1 f from rfl,
    I1_eq hfJ (JLq_J c₁ h₁), I1_eq hfJ (JLq_J c₂ h₂), M1_eq hfJ, Bu2one K' _ _ hK c₂ h₂ hok2,
    Bu2one K' _ _ hK c₁ h₁ hok1, Bu2 K' _ _ hK c₁ c₂ h₁ h₂ hok, pairA_B1 a f _ _ ha]
  have hpf : pfIdx f = f := by unfold pfIdx; rw [if_pos hf]
  rw [hpf]
  have hF : (Nat.factorial 32 : ℝ) ≠ 0 := by positivity
  have hL : (LCq : ℝ) ≠ 0 := by unfold LCq; norm_num
  push_cast
  field_simp

end Distinct67.WPF.MA
end
end Src_Distinct67_WPF_MomAS7
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
