/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.TabCheck
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomTAlg
open MvPolynomial
noncomputable section
namespace Distinct67.MarkedPF.MT
open Raw B16
theorem lprod_range {M : Type*} [CommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).prod = ∏ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.prod_append, lprod_range f n, Finset.prod_range_succ]; simp
theorem lsum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) :
    ∀ n, ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k
  | 0 => by simp
  | n + 1 => by rw [List.range_succ, List.map_append, List.sum_append, lsum_range f n, Finset.sum_range_succ]; simp
theorem lprod_flatMap {α β M : Type*} [CommMonoid M] (l : List α) (g : α → List β) (f : β → M) :
    ((l.flatMap g).map f).prod = (l.map fun a => ((g a).map f).prod).prod := by
  induction l with
  | nil => simp
  | cons a l ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]
theorem wkern_append (a b : List ℕ) : wkern (a ++ b) = wkern a * wkern b := by
  simp [wkern, List.map_append, List.prod_append]
theorem wkern_perm {a b : List ℕ} (h : a.Perm b) : wkern a = wkern b := (h.map _).prod_eq
theorem wkern_single (i : ℕ) : wkern [i] = (letterOf i).kern := by simp [wkern]
def tsem (l : List (ℤ × List ℕ)) : Kern := (l.map fun t => ((t.1 : ℝ)) • wkern t.2).sum
theorem tsem_nil : tsem [] = 0 := rfl
theorem tsem_cons (t : ℤ × List ℕ) (l : List (ℤ × List ℕ)) : tsem (t :: l) = (t.1 : ℝ) • wkern t.2 + tsem l := by
  simp [tsem]
theorem tsem_append (l1 l2 : List (ℤ × List ℕ)) : tsem (l1 ++ l2) = tsem l1 + tsem l2 := by
  simp [tsem]
theorem tsem_flatMap {α : Type*} (l : List α) (f : α → List (ℤ × List ℕ)) :
    tsem (l.flatMap f) = (l.map fun a => tsem (f a)).sum := by
  induction l with
  | nil => simp [tsem]
  | cons a l ih => simp [List.flatMap_cons, tsem_append, ih]
theorem tsem_regular : ∀ l : List (ℤ × List ℕ), (tsem l).Regular
  | [] => Kern.regular_zero
  | t :: l => by
    rw [tsem_cons]
    exact (Kern.Regular.smul _ (wkern_regular _)).add (tsem_regular l)
theorem tsem_map_mul (a : ℤ × List ℕ) : ∀ l2 : List (ℤ × List ℕ),
    tsem (l2.map fun b => (Int.mul a.1 b.1, a.2 ++ b.2)) = ((a.1 : ℝ) • wkern a.2) * tsem l2
  | [] => by simp [tsem]
  | b :: l2 => by
    rw [List.map_cons, tsem_cons, tsem_cons, tsem_map_mul a l2, mul_add, smul_mul_smul_comm, wkern_append]
    congr 2
    show (((a.1 * b.1 : ℤ)) : ℝ) = _
    push_cast; ring
theorem tsem_mulT (l1 l2 : List (ℤ × List ℕ)) : tsem (mulT l1 l2) = tsem l1 * tsem l2 := by
  induction l1 with
  | nil => simp [mulT, tsem]
  | cons a l1 ih =>
    have : mulT (a :: l1) l2 = (l2.map fun b => (Int.mul a.1 b.1, a.2 ++ b.2)) ++ mulT l1 l2 := by
      simp [mulT, List.flatMap_cons]
    rw [this, tsem_append, tsem_map_mul, ih, tsem_cons, add_mul]
theorem tsem_scT (k : ℤ) : ∀ l : List (ℤ × List ℕ), tsem (scT k l) = (k : ℝ) • tsem l
  | [] => by simp [scT, tsem]
  | t :: l => by
    have : scT k (t :: l) = (Int.mul k t.1, t.2) :: scT k l := rfl
    rw [this, tsem_cons, tsem_cons, tsem_scT k l, smul_add, smul_smul]
    congr 2
    show (((k * t.1 : ℤ)) : ℝ) = _
    push_cast; ring
theorem tsem_srtT : ∀ l : List (ℤ × List ℕ), tsem (srtT l) = tsem l
  | [] => rfl
  | t :: l => by
    have : srtT (t :: l) = (t.1, t.2.insertionSort (· ≤ ·)) :: srtT l := rfl
    rw [this, tsem_cons, tsem_cons, tsem_srtT l, wkern_perm (List.perm_insertionSort _ _)]
theorem tsem_filter : ∀ l : List (ℤ × List ℕ), tsem (l.filter fun t => !isZ t.1) = tsem l
  | [] => rfl
  | t :: l => by
    rw [List.filter_cons]
    cases h : isZ t.1
    · simp only [Bool.not_false, if_true]
      rw [tsem_cons, tsem_cons, tsem_filter l]
    · simp only [Bool.not_true, Bool.false_eq_true, if_false]
      rw [tsem_cons, tsem_filter l, (isZ_iff _).mp h]
      simp
def Psi (p : MvPolynomial (Fin 28) ℚ) : Kern := lpKern L16 (p.map (algebraMap ℚ ℝ))
def PsiH : MvPolynomial (Fin 28) ℚ →+* Kern :=
  ((MvPolynomial.aeval fun i => (L16 i).kern : MvPolynomial (Fin 28) ℝ →ₐ[ℝ] Kern) : _ →+* Kern).comp
    (MvPolynomial.map (algebraMap ℚ ℝ))
theorem Psi_eq (p : MvPolynomial (Fin 28) ℚ) : Psi p = PsiH p := rfl
theorem Psi_C (c : ℚ) : Psi (C c) = ((c : ℝ)) • (1 : Kern) := by
  rw [Psi, MvPolynomial.map_C, lpKern, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
  rfl
theorem Psi_X (i : Fin 28) : Psi (X i) = (L16 i).kern := by
  rw [Psi, MvPolynomial.map_X, lpKern, MvPolynomial.aeval_X]
theorem Psi_add (p q : MvPolynomial (Fin 28) ℚ) : Psi (p + q) = Psi p + Psi q := by
  simp only [Psi_eq, map_add]
theorem Psi_sub (p q : MvPolynomial (Fin 28) ℚ) : Psi (p - q) = Psi p - Psi q := by
  simp only [Psi_eq, map_sub]
theorem Psi_mul (p q : MvPolynomial (Fin 28) ℚ) : Psi (p * q) = Psi p * Psi q := by
  simp only [Psi_eq, map_mul]
theorem Psi_Cmul (c : ℚ) (p : MvPolynomial (Fin 28) ℚ) : Psi (C c * p) = ((c : ℝ)) • Psi p := by
  rw [Psi_mul, Psi_C, smul_one_mul]
theorem lget_mem {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k ∈ l ∨ lget d l k = d
  | [], _ => Or.inr rfl
  | a :: _, 0 => Or.inl (List.mem_cons_self ..)
  | _ :: l, k + 1 => by
    rcases lget_mem d l k with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · exact Or.inr h
theorem Rd_exp : ∀ r ∈ Rd, ∀ x ∈ r, x.2 ≤ EF := by decide +kernel
theorem sd_exp : ∀ x ∈ sd, x.2 ≤ EF := by decide +kernel
theorem scE_cast (x : ℤ × ℕ) (hx : x.2 ≤ EF) : ((scE x : ℤ) : ℝ) = 2 ^ EF * (((dyN x : ℚ)) : ℝ) := by
  have h : scE x = x.1 * 2 ^ (EF - x.2) := by
    show x.1 * ((2 ^ (EF - x.2) : ℕ) : ℤ) = _
    push_cast; rfl
  rw [h, dyN]
  push_cast
  rw [show (2 : ℝ) ^ EF = 2 ^ (EF - x.2) * 2 ^ x.2 by rw [← pow_add, Nat.sub_add_cancel hx]]
  field_simp
theorem numF_cast (g k : ℕ) : ((numF g k : ℤ) : ℝ) = 2 ^ EF * ((fcl g k : ℚ) : ℝ) := by
  unfold numF fcl
  split_ifs with h1 h2 h3 h4
  · refine scE_cast _ ?_
    rcases lget_mem (0, 0) (lget [] Rd (g + 1)) k with h | h
    · rcases lget_mem [] Rd (g + 1) with h' | h'
      · exact Rd_exp _ h' _ h
      · rw [h'] at h; simp at h
    · rw [h]; simp
  · simp
  · refine scE_cast _ ?_
    rcases lget_mem (0, 0) sd (g - 8) with h | h
    · exact sd_exp _ h
    · rw [h]; simp
  · simp
  · simp
def facN (g : ℕ) : MvPolynomial (Fin 28) ℚ := fac0 ⟨g % 28, Nat.mod_lt _ (by norm_num)⟩
theorem letterOf_fin (i : Fin 28) : letterOf (i : ℕ) = L16 i := by
  unfold letterOf
  congr 1
  exact Fin.ext (Nat.mod_eq_of_lt i.2)
theorem Psi_linPoly (f : ℕ → ℚ) :
    Psi (linPoly f) = ((f 0 : ℚ) : ℝ) • (1 : Kern) + ∑ i : Fin 28, ((f (i + 1) : ℚ) : ℝ) • (L16 i).kern := by
  unfold linPoly
  rw [Psi_add, Psi_C, Psi_eq, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Psi_eq, Psi_Cmul, Psi_X]
theorem tsem_facT (g : ℕ) (hg : g < 28) : tsem (facT g) = ((2 : ℝ) ^ EF) • Psi (facN g) := by
  by_cases h27 : g = 27
  · subst h27
    have h1 : facT 27 = [(Int.ofNat (Nat.pow 2 EF), [27])] := rfl
    have h2 : facN 27 = X 27 := rfl
    rw [h1, h2, tsem_cons, tsem_nil, add_zero, Psi_X, wkern_single]
    have h3 : letterOf 27 = L16 27 := rfl
    rw [h3]
    congr 1
    show (((2 ^ EF : ℕ) : ℤ) : ℝ) = _
    push_cast; rfl
  · have h1 : facT g = ((List.range 29).map fun k => (numF g k, slotW k)).filter fun t => !isZ t.1 := by
      simp [facT, h27]
    have h2 : facN g = linPoly (fcl g) := by
      have hm : g % 28 = g := Nat.mod_eq_of_lt hg
      simp only [facN, fac0, hm, h27, if_false]
    have hR : ∑ i : Fin 28, ((fcl g (i + 1) : ℚ) : ℝ) • (L16 i).kern =
        ∑ i ∈ Finset.range 28, ((fcl g (i + 1) : ℚ) : ℝ) • (letterOf i).kern := by
      rw [← Fin.sum_univ_eq_sum_range (fun i => ((fcl g (i + 1) : ℚ) : ℝ) • (letterOf i).kern) 28]
      exact Finset.sum_congr rfl fun i _ => by rw [letterOf_fin]
    rw [h1, tsem_filter, h2, Psi_linPoly, hR]
    unfold tsem
    rw [List.map_map, lsum_range (M := Kern) _ 29, Finset.sum_range_succ', smul_add, Finset.smul_sum,
      add_comm (_ • (_ • (1 : Kern)))]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Function.comp_apply]
      rw [numF_cast, smul_smul]
      simp [slotW, wkern]
    · simp only [Function.comp_apply]
      rw [numF_cast, smul_smul]
      simp [slotW, wkern]
theorem fsOf_lt (code : ℕ) : ∀ g ∈ fsOf code, g < 28 := by
  intro g hg
  simp only [fsOf, List.mem_flatMap, List.mem_range, List.mem_replicate] at hg
  obtain ⟨i, hi, -, rfl⟩ := hg
  exact hi
theorem tsem_expK : ∀ fs : List ℕ, (∀ g ∈ fs, g < 28) →
    tsem (expK fs) = (((2 : ℝ) ^ EF) ^ fs.length) • (fs.map fun g => Psi (facN g)).prod
  | [], _ => by simp [expK, tsem, wkern]
  | g :: fs, h => by
    rw [expK, tsem_mulT, tsem_facT g (h g (List.mem_cons_self ..)),
      tsem_expK fs fun g' hg' => h g' (List.mem_cons_of_mem _ hg'), smul_mul_smul_comm, List.map_cons,
      List.prod_cons, List.length_cons, pow_succ]
    ring_nf
theorem Psi_keyPolyQ (code : ℕ) : Psi (keyPolyQ (kd code)) = ((fsOf code).map fun g => Psi (facN g)).prod := by
  rw [Psi_eq, keyPolyQ, map_finsuppProd, Finsupp.prod_fintype _ _ (fun i => by simp)]
  rw [fsOf, lprod_flatMap, lprod_range _ 28, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [List.map_replicate, List.prod_replicate, map_pow, kd_apply, ← Psi_eq]
  congr 2
  exact congrArg fac0 (Fin.ext (Nat.mod_eq_of_lt i.2)).symm
theorem tsem_expK_code (code : ℕ) :
    tsem (expK (fsOf code)) = (((2 : ℝ) ^ EF) ^ (fsOf code).length) • Psi (keyPolyQ (kd code)) := by
  rw [tsem_expK _ (fsOf_lt code), Psi_keyPolyQ]
end Distinct67.MarkedPF.MT
end
end Src_Distinct67_MarkedPF_MomTAlg
section Src_Distinct67_MarkedPF_MomTSem
open MvPolynomial
noncomputable section
namespace Distinct67.MarkedPF.MT
open Raw B16
abbrev PP : Programme := toProgramme base16 D.cert
theorem keyKern_def (G : K24) : PP.keyKern G = G.prod fun i k => Psi (factor16 D.cert i) ^ k := rfl
theorem keyKern_noq (code : ℕ) (h : dg 257 code 27 = 0) : PP.keyKern (kd code) = Psi (keyPolyQ (kd code)) := by
  rw [keyKern_def, Psi_eq, keyPolyQ, map_finsuppProd]
  refine Finsupp.prod_congr fun i hi => ?_
  have hi27 : (i : ℕ) ≠ 27 := by
    intro h27
    have : i = 27 := Fin.ext h27
    subst this
    exact (Finsupp.mem_support_iff.mp hi) (by rw [kd_apply]; exact h)
  rw [map_pow, ← Psi_eq, factor16, if_neg hi27]
theorem keyKern_q : PP.keyKern (kd QC) = Psi (qtil D.cert) := by
  rw [keyKern_def, QC, kd_bq, Finsupp.prod_single_index (by simp), pow_one, factor16,
    if_pos (show ((27 : Fin 28) : ℕ) = 27 from rfl)]
theorem Psi_qtil (ce : Cert) : Psi (qtil ce) = ((1 / dy ce.sig : ℚ) : ℝ) •
    ((L16 27).kern + ((aQ : ℚ) : ℝ) • (1 : Kern) -
      ((ce.coords.zip ce.cq).map fun x => ((dy x.2 : ℚ) : ℝ) • Psi (keyPolyQ (kd x.1.code))).sum) := by
  unfold qtil
  rw [Psi_Cmul, Psi_sub, Psi_add, Psi_X, Psi_C, Psi_eq, map_list_sum, List.map_map]
  congr 3
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply]
  rw [← Psi_eq, Psi_Cmul]
theorem lsum_neg_smul {α : Type*} (K : ℝ) (f g : α → Kern) :
    ∀ l : List α, (∀ x ∈ l, g x = -(K • f x)) → (l.map g).sum = -(K • (l.map f).sum)
  | [], _ => by simp
  | a :: l, h => by
    rw [List.map_cons, List.sum_cons, h a (List.mem_cons_self ..),
      lsum_neg_smul K f g l (fun x hx => h x (List.mem_cons_of_mem _ hx)), List.map_cons, List.sum_cons, smul_add,
      neg_add]
theorem tsem_lq (cs : List Coord) (qs : List (ℤ × ℕ)) (G : ℕ)
    (hG : ∀ x ∈ cs.zip qs, x.2.2 + EF * (fsOf x.1.code).length ≤ G) :
    tsem (lq cs qs G) = ((aDq : ℝ) * 2 ^ G) • ((L16 27).kern + ((aQ : ℚ) : ℝ) • (1 : Kern) -
      ((cs.zip qs).map fun x => ((dy x.2 : ℚ) : ℝ) • Psi (keyPolyQ (kd x.1.code))).sum) := by
  have hq : ∀ x ∈ cs.zip qs, tsem (scT (qw G x.1.code x.2) (expK (fsOf x.1.code))) =
      -(((aDq : ℝ) * 2 ^ G) • (((dy x.2 : ℚ) : ℝ) • Psi (keyPolyQ (kd x.1.code)))) := by
    intro x hx
    rw [tsem_scT, tsem_expK_code, smul_smul, smul_smul, ← neg_smul]
    congr 1
    have hc := hG x hx
    have hqw : ((qw G x.1.code x.2 : ℤ) : ℝ) =
        -((aDq : ℝ) * (x.2.1 * 2 ^ (G - x.2.2 - EF * (fsOf x.1.code).length))) := by
      show (((-((aDq : ℤ) * (x.2.1 * ((2 ^ (G - x.2.2 - EF * (fsOf x.1.code).length) : ℕ) : ℤ)))) : ℤ) : ℝ) = _
      push_cast; ring
    rw [hqw, dy]
    push_cast
    have h2 : (2 : ℝ) ^ G = 2 ^ (G - x.2.2 - EF * (fsOf x.1.code).length) *
        ((2 : ℝ) ^ EF) ^ (fsOf x.1.code).length * 2 ^ x.2.2 := by
      rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; omega
    rw [h2]
    field_simp
  have e1 : ((Int.ofNat (Nat.mul aDq (Nat.pow 2 G)) : ℤ) : ℝ) = (aDq : ℝ) * 2 ^ G := by
    show (((aDq * 2 ^ G : ℕ) : ℤ) : ℝ) = _
    push_cast; ring
  have e2 : ((Int.ofNat (Nat.mul aNq (Nat.pow 2 G)) : ℤ) : ℝ) = (aDq : ℝ) * 2 ^ G * ((aQ : ℚ) : ℝ) := by
    show (((aNq * 2 ^ G : ℕ) : ℤ) : ℝ) = _
    unfold aQ aNq aDq
    push_cast
    ring
  unfold lq
  rw [tsem_cons, tsem_cons, tsem_flatMap, lsum_neg_smul _ _ _ _ hq]
  simp only []
  rw [e1, e2, wkern_single, wkern_nil, smul_sub, smul_add, smul_smul, sub_eq_add_neg, add_assoc]
  rfl
def Wy (y : ℕ) : Kern := wkern (word y)
theorem Wy_regular (y : ℕ) : (Wy y).Regular := wkern_regular _
def dsem (d : List (ℤ × ℕ)) : Kern := ∑ y ∈ Finset.range 191, ((eI (d.getD y (0, 0)) : ℤ) : ℝ) • Wy y
theorem dsem_regular (d : List (ℤ × ℕ)) : (dsem d).Regular :=
  Kern.Regular.sum _ _ fun y _ => Kern.Regular.smul _ (Wy_regular y)
theorem sum_word_eq (w : List ℕ) (hw : w ∈ rawW) (hnd : rawW.Nodup) (hlen : rawW.length = 191) (c : ℤ) :
    ∑ y ∈ Finset.range 191, (((if w = word y then c else 0 : ℤ)) : ℝ) • Wy y = (c : ℝ) • wkern w := by
  obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
  have hk' : k < 191 := hlen ▸ hk
  rw [Finset.sum_eq_single k]
  · have : word k = w := by rw [word, List.getD_eq_getElem _ _ hk, hkw]
    rw [if_pos this.symm, Wy, this]
  · intro y hy hyk
    have hy' : y < rawW.length := by rw [hlen]; exact Finset.mem_range.mp hy
    have : w ≠ word y := by
      intro h
      rw [word, List.getD_eq_getElem _ _ hy', ← hkw] at h
      exact hyk ((hnd.getElem_inj_iff).mp h).symm
    rw [if_neg this]; simp
  · intro h; exact absurd (Finset.mem_range.mpr hk') h
theorem tsem_eq_wsum (hnd : rawW.Nodup) (hlen : rawW.length = 191) : ∀ l : List (ℤ × List ℕ),
    (∀ t ∈ l, t.2 ∈ rawW) → ∑ y ∈ Finset.range 191, ((wsum (word y) l : ℤ) : ℝ) • Wy y = tsem l
  | [], _ => by simp [wsum, tsem]
  | t :: l, h => by
    have ih := tsem_eq_wsum hnd hlen l (fun s hs => h s (List.mem_cons_of_mem _ hs))
    rw [tsem_cons, ← ih, ← sum_word_eq t.2 (h t (List.mem_cons_self ..)) hnd hlen t.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← add_smul, wsum_eq, wsum_eq, List.map_cons, List.sum_cons]
    push_cast
    rfl
theorem tsem_eq_dsem (l : List (ℤ × List ℕ)) (d : List (ℤ × ℕ)) (hmem : ∀ t ∈ l, t.2 ∈ rawW)
    (hnd : rawW.Nodup) (hlen : rawW.length = 191) (hd : denseOK l rawW d = true) : tsem l = dsem d := by
  obtain ⟨-, h2⟩ := denseOK_sound l rawW d hd
  rw [← tsem_eq_wsum hnd hlen l hmem, dsem]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [h2 y (by rw [hlen]; exact Finset.mem_range.mp hy)]
  rfl
theorem pairing_dsem (d d' : List (ℤ × ℕ)) : pairing (dsem d) (dsem d') =
    ∑ y ∈ Finset.range 191, ∑ z ∈ Finset.range 191,
      ((eI (d.getD y (0, 0)) : ℤ) : ℝ) * ((eI (d'.getD z (0, 0)) : ℤ) : ℝ) * pairing (Wy y) (Wy z) := by
  have h1 := pairing_sum_left (Finset.range 191) (fun y => ((eI (d.getD y (0, 0)) : ℤ) : ℝ) • Wy y)
    (fun y _ => Kern.Regular.smul _ (Wy_regular y)) (dsem_regular d')
  rw [dsem, h1]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [pairing_smul_left, dsem, pairing_sum_right _ _ (Wy_regular y) (fun z _ => Kern.Regular.smul _ (Wy_regular z)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [pairing_smul_right]; ring
theorem DeltaSpec_dsem (t : Fin 15) (d : List (ℤ × ℕ)) :
    MarkedMixed.DeltaSpec (MarkedGram.basis15Spec t) (1 / 2) 1 (dsem d) =
      ∑ y ∈ Finset.range 191, ((eI (d.getD y (0, 0)) : ℤ) : ℝ) *
        MarkedMixed.DeltaSpec (MarkedGram.basis15Spec t) (1 / 2) 1 (Wy y) := by
  rw [dsem, DeltaSpec_sum_kern (MarkedGram.basis15Spec_valid t) (by norm_num) (by norm_num) _ _
    (fun y _ => Kern.Regular.smul _ (Wy_regular y))]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [DeltaSpec_smul_kern]
def Ofull (y z : ℕ) : ℤ := eI ((oLow.getD y [] ++ oTab.getD y []).getD z (0, 0))
theorem ev_eq (x : ℤ × ℕ) (D : ℕ) : ev x D = ((eI x : ℤ) : ℝ) / D := by
  rw [ev, eI_eq]; push_cast; ring
theorem pairing_Wy (h : RawOK)
    (hlow : ∀ k < 191, (oLow.getD k []).length = k ∧
      ∀ j < k, (oLow.getD k []).getD j (0, 0) = (oTab.getD j []).getD (k - j) (0, 0))
    (y z : ℕ) (hy : y < 191) (hz : z < 191) : pairing (Wy y) (Wy z) = ((Ofull y z : ℤ) : ℝ) / oDen := by
  obtain ⟨hl, hj⟩ := hlow y hy
  unfold Ofull
  by_cases hzy : z < y
  · rw [List.getD_append _ _ _ _ (by rw [hl]; exact hzy), hj z hzy, ← ev_eq]
    have := h.pair z y hzy.le hy trivial
    rw [oVal] at this
    rw [this, pairing_comm]
    rfl
  · rw [List.getD_append_right _ _ _ _ (by rw [hl]; omega), hl, ← ev_eq]
    have := h.pair y z (by omega) hz trivial
    rw [oVal] at this
    rw [this]
    rfl
end Distinct67.MarkedPF.MT
end
end Src_Distinct67_MarkedPF_MomTSem
section Src_Distinct67_MarkedPF_MomTMain
open MvPolynomial
noncomputable section
namespace Distinct67.MarkedPF.MT
open Raw B16
theorem chk_lens' : oLow.length = 191 ∧ oTab.length = 191 ∧ rawW.length = 191 ∧ cvD.length = 181 ∧
    rD.length = 181 ∧ lTab.length = 15 ∧ D.cert.LN.length = 15 ∧ nTab.length = nTab.length ∧
    (∀ v ∈ cvD, v.1.length = 191) ∧ (∀ r ∈ lTab, r.length = 191) ∧ (∀ r ∈ rD, r.length = 191) := chk_lens
theorem chk_pos' : 0 < D.cert.QO ∧ 0 < oDen ∧ 0 < D.cert.QL ∧ 0 < lDen ∧ 0 < nDen ∧
    (∀ nm ∈ D.cert.norms, 0 < nm.qn) ∧ 0 < D.cert.sig.1 ∧ D.cert.sig.2 ≤ GQ ∧
    (∀ x ∈ D.cert.coords.zip D.cert.cq, x.2.2 + EF * (fsOf x.1.code).length ≤ GQ) := chk_pos
theorem chk_A' : chkA D.cert.coords D.cert.cq GQ D.cert.sig rawW D.cert.coords cvD = true := chk_A
theorem chk_O0' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 0).take 11) (rD.drop 0) (cvD.drop 0) =
    true := chk_O0
theorem chk_O1' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 11).take 12) (rD.drop 11) (cvD.drop 11) =
    true := chk_O1
theorem chk_O2' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 23).take 13) (rD.drop 23) (cvD.drop 23) =
    true := chk_O2
theorem chk_O3' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 36).take 14) (rD.drop 36) (cvD.drop 36) =
    true := chk_O3
theorem chk_O4' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 50).take 15) (rD.drop 50) (cvD.drop 50) =
    true := chk_O4
theorem chk_O5' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 65).take 17) (rD.drop 65) (cvD.drop 65) =
    true := chk_O5
theorem chk_O6' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 82).take 19) (rD.drop 82) (cvD.drop 82) =
    true := chk_O6
theorem chk_O7' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 101).take 22) (rD.drop 101) (cvD.drop 101) =
    true := chk_O7
theorem chk_O8' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 123).take 26) (rD.drop 123) (cvD.drop 123) =
    true := chk_O8
theorem chk_O9' : allOFast D.cert.QO oDen (((D.cert.coords.map (·.orow)).drop 149).take 32) (rD.drop 149) (cvD.drop 149) =
    true := chk_O9
theorem chk_L' : allL D.cert.QL lDen cvD D.cert.LN lTab = true := chk_L
theorem chk_N' : chkN nTab nTab.length nDen D.cert.norms nHint = true := chk_N
theorem lget_eq_getD {α : Type} (d : α) : ∀ (l : List α) (k : ℕ), lget d l k = l.getD k d
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: l, k + 1 => by simp [lget, lget_eq_getD d l k]
theorem facts_low : ∀ k < 191, (oLow.getD k []).length = k ∧
    ∀ j < k, (oLow.getD k []).getD j (0, 0) = (oTab.getD j []).getD (k - j) (0, 0) := by
  intro k hk
  exact (lowOKFast_sound oTab oLow chk_low).2 k (by rw [chk_lens'.1]; exact hk)
theorem cv_len (a : ℕ) (ha : a < 181) : (cvD.getD a cv0).1.length = 191 := by
  have hl : a < cvD.length := by rw [chk_lens'.2.2.2.1]; exact ha
  rw [List.getD_eq_getElem _ _ hl]
  exact chk_lens'.2.2.2.2.2.2.2.2.1 _ (List.getElem_mem _)
theorem rD_len (a : ℕ) (ha : a < 181) : (rD.getD a []).length = 191 := by
  have hl : a < rD.length := by rw [chk_lens'.2.2.2.2.1]; exact ha
  rw [List.getD_eq_getElem _ _ hl]
  exact chk_lens'.2.2.2.2.2.2.2.2.2.2 _ (List.getElem_mem _)
theorem coords_len : D.cert.coords.length = 181 := by
  have := (chkA_sound _ _ _ _ _ _ _ chk_A').1
  rw [← this, chk_lens'.2.2.2.1]
def cd (a : ℕ) : ℕ := (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code
theorem dd_pos (a : ℕ) (ha : a < 181) : 0 < ddN (cvD.getD a cv0).2 := by
  obtain ⟨-, -, -, hD⟩ := (chkA_sound _ _ _ _ _ _ _ chk_A').2 a (by rw [coords_len]; exact ha)
  rw [← hD, ddN_eq]
  refine Nat.mul_pos ?_ (by positivity)
  unfold coordD
  cases Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC
  · exact Nat.one_pos
  · have h1 := chk_pos'.2.2.2.2.2.2.1
    exact Nat.mul_pos (by omega) (by norm_num [aDq])
theorem keyKern_cd (a : ℕ) (ha : a < 181) :
    PP.keyKern (kd (cd a)) = ((1 : ℝ) / (ddN (cvD.getD a cv0).2 : ℝ)) • dsem (cvD.getD a cv0).1 := by
  obtain ⟨hq, hmem, hdense, hD⟩ := (chkA_sound _ _ _ _ _ _ _ chk_A').2 a (by rw [coords_len]; exact ha)
  have hts := tsem_eq_dsem _ _ hmem (nodupW_sound _ chk_nodup) chk_lens'.2.2.1 hdense
  rw [← hts, ← hD]
  unfold coordT coordD
  unfold cd
  by_cases hc : (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code = QC
  · have hb : Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC = true := (beq_iff _ _).mpr hc
    rw [hb, cond_true, cond_true, tsem_srtT, tsem_lq _ _ _ chk_pos'.2.2.2.2.2.2.2.2, hc, keyKern_q, Psi_qtil,
      smul_smul]
    congr 1
    have hs := chk_pos'.2.2.2.2.2.2.1
    have hse := chk_pos'.2.2.2.2.2.2.2.1
    have hcast : ((D.cert.sig.1.toNat : ℕ) : ℝ) = (D.cert.sig.1 : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hs.le
    rw [ddN_eq]
    simp only [Nat.mul_eq, Nat.sub_eq]
    push_cast
    rw [hcast, dy]
    push_cast
    have h2 : (2 : ℝ) ^ GQ = 2 ^ (GQ - D.cert.sig.2) * 2 ^ D.cert.sig.2 := by
      rw [← pow_add, Nat.sub_add_cancel hse]
    rw [h2]
    have : (D.cert.sig.1 : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hA : (aDq : ℝ) ≠ 0 := by norm_num [aDq]
    field_simp
  · have hb : Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC = false := by
      cases h : Nat.beq (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code QC
      · rfl
      · exact absurd ((beq_iff _ _).mp h) hc
    have h27 : dg 257 (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code 27 = 0 := hq.resolve_left hc
    rw [hb, cond_false, cond_false, tsem_srtT, tsem_expK_code, keyKern_noq _ h27, smul_smul, ddN_eq]
    simp only [Nat.mul_eq]
    have hc1 : (1 : ℝ) / ((1 * 2 ^ (EF * (fsOf (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code).length) : ℕ) : ℝ) *
        ((2 : ℝ) ^ EF) ^ (fsOf (D.cert.coords.getD a ⟨0, 1, 0, []⟩).code).length = 1 := by
      push_cast
      rw [← pow_mul]
      field_simp
    rw [hc1, one_smul]
theorem oval_entry (h : RawOK) (a b : ℕ) (hab : a ≤ b) (hb : b < 181) :
    pairing (PP.keyKern (kd (cd a))) (PP.keyKern (kd (cd b))) =
      ((eI ((D.cert.coords.getD a ⟨0, 1, 0, []⟩).orow.getD (b - a) (0, 0)) : ℤ) : ℝ) / D.cert.QO := by
  have ha : a < 181 := lt_of_le_of_lt hab hb
  have hal : a < (D.cert.coords.map (·.orow)).length := by rw [List.length_map, coords_len]; exact ha
  have hbc : b < cvD.length := by rw [chk_lens'.2.2.2.1]; exact hb
  have hrm : (rD.getD a []).length ≤ 2 ^ 9 := by rw [rD_len a ha]; norm_num
  have hvm : (cvD.getD b cv0).1.length ≤ 2 ^ 9 := by rw [cv_len b hb]; norm_num
  have hent : (∑ z ∈ Finset.range (cvD.getD b cv0).1.length,
        eI ((cvD.getD b cv0).1.getD z (0, 0)) * eI ((rD.getD a []).getD z (0, 0))) * D.cert.QO =
      eI (((D.cert.coords.map (·.orow)).getD a []).getD (b - a) (0, 0)) *
        ((ddN (cvD.getD a cv0).2 * ddN (cvD.getD b cv0).2 * oDen : ℕ) : ℤ) := by
    by_cases h1 : a < 11
    · exact allOFast_slice _ _ 0 11 _ _ _ chk_O0' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h2 : a < 23
    · exact allOFast_slice _ _ 11 12 _ _ _ chk_O1' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h3 : a < 36
    · exact allOFast_slice _ _ 23 13 _ _ _ chk_O2' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h4 : a < 50
    · exact allOFast_slice _ _ 36 14 _ _ _ chk_O3' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h5 : a < 65
    · exact allOFast_slice _ _ 50 15 _ _ _ chk_O4' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h6 : a < 82
    · exact allOFast_slice _ _ 65 17 _ _ _ chk_O5' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h7 : a < 101
    · exact allOFast_slice _ _ 82 19 _ _ _ chk_O6' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h8 : a < 123
    · exact allOFast_slice _ _ 101 22 _ _ _ chk_O7' a b (by omega) (by omega) hal hab hbc hrm hvm
    by_cases h9 : a < 149
    · exact allOFast_slice _ _ 123 26 _ _ _ chk_O8' a b (by omega) (by omega) hal hab hbc hrm hvm
    · exact allOFast_slice _ _ 149 32 _ _ _ chk_O9' a b (by omega) (by omega) hal hab hbc hrm hvm
  have horow : (D.cert.coords.map (·.orow)).getD a [] = (D.cert.coords.getD a ⟨0, 1, 0, []⟩).orow := by
    rw [show ([] : List (ℤ × ℕ)) = (fun c : Coord => c.orow) ⟨0, 1, 0, []⟩ from rfl, List.getD_map]
  rw [horow] at hent
  have hr := vecOK_sound _ _ (allR_sound _ _ _ _ chk_R a (by rw [chk_lens'.2.2.2.1]; exact ha))
  have hS : (∑ z ∈ Finset.range (cvD.getD b cv0).1.length,
        eI ((cvD.getD b cv0).1.getD z (0, 0)) * eI ((rD.getD a []).getD z (0, 0))) =
      ∑ y ∈ Finset.range 191, ∑ z ∈ Finset.range 191,
        eI ((cvD.getD a cv0).1.getD y (0, 0)) * eI ((cvD.getD b cv0).1.getD z (0, 0)) * Ofull y z := by
    rw [cv_len b hb, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [hr z, rvecPN_getD _ _ _ (by rw [cv_len a ha, chk_lens'.1]) (by rw [cv_len a ha, chk_lens'.2.1]) z,
      cv_len a ha, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold Ofull; ring
  rw [hS] at hent
  rw [keyKern_cd a ha, keyKern_cd b hb, pairing_smul_left, pairing_smul_right, pairing_dsem]
  set S : ℤ := ∑ y ∈ Finset.range 191, ∑ z ∈ Finset.range 191,
    eI ((cvD.getD a cv0).1.getD y (0, 0)) * eI ((cvD.getD b cv0).1.getD z (0, 0)) * Ofull y z with hSdef
  have key : (∑ y ∈ Finset.range 191, ∑ z ∈ Finset.range 191,
      ((eI ((cvD.getD a cv0).1.getD y (0, 0)) : ℤ) : ℝ) * ((eI ((cvD.getD b cv0).1.getD z (0, 0)) : ℤ) : ℝ) *
        pairing (Wy y) (Wy z)) = (S : ℝ) / oDen := by
    rw [hSdef, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun z hz => ?_
    rw [pairing_Wy h facts_low y z (Finset.mem_range.mp hy) (Finset.mem_range.mp hz)]
    push_cast; ring
  rw [key]
  have hent' : (S : ℝ) * D.cert.QO = ((eI ((D.cert.coords.getD a ⟨0, 1, 0, []⟩).orow.getD (b - a) (0, 0)) : ℤ) : ℝ) *
      ((ddN (cvD.getD a cv0).2 : ℝ) * (ddN (cvD.getD b cv0).2 : ℝ) * (oDen : ℝ)) := by
    exact_mod_cast hent
  have hQ : (0 : ℝ) < D.cert.QO := by exact_mod_cast chk_pos'.1
  have hO : (0 : ℝ) < oDen := by exact_mod_cast chk_pos'.2.1
  have hda : (0 : ℝ) < ddN (cvD.getD a cv0).2 := by exact_mod_cast dd_pos a ha
  have hdb : (0 : ℝ) < ddN (cvD.getD b cv0).2 := by exact_mod_cast dd_pos b hb
  field_simp
  linear_combination hent'
theorem lmat_entry (h : RawOK) (i : Fin 15) (a : ℕ) (ha : a < 181) :
    MarkedMixed.DeltaSpec (MarkedGram.basis15Spec i) (1 / 2) 1 (PP.keyKern (kd (cd a))) =
      (((D.cert.LN.getD i.val []).getD a 0 : ℤ) : ℝ) / D.cert.QL := by
  have hrow := allL_sound _ _ _ _ _ chk_L' i.val (by rw [chk_lens'.2.2.2.2.2.2.1]; exact i.2)
  have hent := lrowOK_sound _ _ _ _ _ hrow a (by rw [chk_lens'.2.2.2.1]; exact ha)
  rw [dotPN_eq, cv_len a ha] at hent
  rw [keyKern_cd a ha, DeltaSpec_smul_kern, DeltaSpec_dsem]
  set S : ℤ := ∑ y ∈ Finset.range 191,
    eI ((cvD.getD a cv0).1.getD y (0, 0)) * eI ((lTab.getD i.val []).getD y (0, 0)) with hSdef
  have key : ∑ y ∈ Finset.range 191, ((eI ((cvD.getD a cv0).1.getD y (0, 0)) : ℤ) : ℝ) *
      MarkedMixed.DeltaSpec (MarkedGram.basis15Spec i) (1 / 2) 1 (Wy y) = (S : ℝ) / lDen := by
    rw [hSdef, Int.cast_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hd := h.det i.val i.2 y (Finset.mem_range.mp hy) trivial
    rw [Wy, ← hd, lVal, ev_eq]
    push_cast; ring
  rw [key]
  have hent' : (S : ℝ) * D.cert.QL = (((D.cert.LN.getD i.val []).getD a 0 : ℤ) : ℝ) *
      ((ddN (cvD.getD a cv0).2 : ℝ) * (lDen : ℝ)) := by
    exact_mod_cast hent
  have hQ : (0 : ℝ) < D.cert.QL := by exact_mod_cast chk_pos'.2.2.1
  have hL : (0 : ℝ) < lDen := by exact_mod_cast chk_pos'.2.2.2.1
  have hda : (0 : ℝ) < ddN (cvD.getD a cv0).2 := by exact_mod_cast dd_pos a ha
  field_simp
  linear_combination hent'
theorem pairing_tsem_left (l : List (ℤ × List ℕ)) (C : Kern) (hC : C.Regular) :
    pairing (tsem l) C = (l.map fun s => (s.1 : ℝ) * pairing (wkern s.2) C).sum := by
  induction l with
  | nil => simp [tsem_nil, pairing_zero_left]
  | cons s l ih =>
    rw [tsem_cons, pairing_add_left (Kern.Regular.smul _ (wkern_regular _)) (tsem_regular l) hC,
      pairing_smul_left, ih, List.map_cons, List.sum_cons]
theorem pairing_tsem (l l' : List (ℤ × List ℕ)) : pairing (tsem l) (tsem l') =
    (l.map fun s => (l'.map fun t => (s.1 : ℝ) * t.1 * pairing (wkern s.2) (wkern t.2)).sum).sum := by
  rw [pairing_tsem_left _ _ (tsem_regular l')]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [pairing_comm, pairing_tsem_left _ _ (wkern_regular _), ← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  rw [pairing_comm]; ring
theorem lsum2_mul (c : ℝ) (l l' : List (ℤ × List ℕ)) (f : (ℤ × List ℕ) → (ℤ × List ℕ) → ℝ) :
    (l.map fun s => (l'.map fun t => (s.1 : ℝ) * t.1 * (c * f s t)).sum).sum =
      c * (l.map fun s => (l'.map fun t => (s.1 : ℝ) * t.1 * f s t).sum).sum := by
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun s _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  ring
theorem msq_entry (h : RawOK) (nm : NormE) (hnm : nm ∈ D.cert.norms) (hk : nm.kind = 2) :
    PP.msq (kd nm.code) = (nm.pn : ℝ) / nm.qn := by
  obtain ⟨hs, h1⟩ := chkN_sound _ _ _ _ _ chk_N' nm hnm
  unfold chkN1 at h1
  rw [(beq_iff _ _).mpr hk, cond_true] at h1
  simp only [Bool.and_eq_true, beq_iff, ieq_iff] at h1
  obtain ⟨h23, hB, hE⟩ := h1
  have hK : PP.keyKern (kd nm.code) =
      (1 / ((2 : ℝ) ^ EF) ^ (fsOf nm.code).length) • tsem (srtT (expK (fsOf nm.code))) := by
    rw [keyKern_noq _ h23, tsem_srtT, tsem_expK_code, smul_smul, one_div,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hnD : (0 : ℝ) < nDen := by exact_mod_cast chk_pos'.2.2.2.2.1
  have hV : ∀ x ∈ nTab, ((eI x.2.2 : ℤ) : ℝ) = (nDen : ℝ) * pairing (wkern x.1) (wkern x.2.1) := by
    intro x hx
    rw [← h.norm x hx, ev_eq]
    field_simp
  have hS := nOutS_sound nTab nTab.length le_rfl
    (fun A C => (nDen : ℝ) * pairing (wkern A) (wkern C)) hV _ _ hs hB
  rw [lsum2_mul] at hS
  show pairing (PP.keyKern (kd nm.code)) (PP.keyKern (kd nm.code)) = _
  rw [hK, pairing_smul_left, pairing_smul_right, pairing_tsem]
  have hE' : (nOutS nTab (srtT (expK (fsOf nm.code))) (srtT (expK (fsOf nm.code))) hs : ℤ) * (nm.qn : ℤ) =
      nm.pn * ((2 ^ (2 * (EF * (fsOf nm.code).length)) * nDen : ℕ) : ℤ) := hE
  have hE'' := congrArg (fun x : ℤ => (x : ℝ)) hE'
  simp only [Int.cast_mul, Int.cast_natCast] at hE''
  rw [hS] at hE''
  have hq : (0 : ℝ) < nm.qn := by exact_mod_cast chk_pos'.2.2.2.2.2.1 nm hnm
  push_cast at hE''
  rw [show (2 : ℝ) ^ (2 * (EF * (fsOf nm.code).length)) = 2 ^ (EF * (fsOf nm.code).length * 2) by
    ring_nf] at hE''
  set T := (List.map (fun s => (List.map (fun t => (s.1 : ℝ) * t.1 * pairing (wkern s.2) (wkern t.2))
    (srtT (expK (fsOf nm.code)))).sum) (srtT (expK (fsOf nm.code)))).sum with hT
  have hfin : T * nm.qn = nm.pn * 2 ^ (EF * (fsOf nm.code).length * 2) := by
    apply mul_left_cancel₀ hnD.ne'
    linear_combination hE''
  field_simp
  rw [← pow_mul, ← pow_mul]
  linear_combination hfin
theorem chk_DD' :
    (∀ i < 15, ∀ l < 15,
      let g := (MarkedGram.G15_ref_tbl[i]!)[l]!
      specFactorZ i * specFactorZ l * g.num * (D.cert.QDD : ℤ) =
        (lget 0 (lget [] D.cert.DDN i) l : ℤ) * (g.den : ℤ)) ∧ 0 < D.cert.QDD := chk_DD
theorem specFactor_basis15Spec_half (i : Fin 15) :
    MarkedGram.specFactor (MarkedGram.basis15Spec i) (1 / 2) = (specFactorZ i.val : ℝ) := by
  fin_cases i <;> simp [MarkedGram.basis15Spec, MarkedGram.basis15, MarkedGram.markedSpecs9,
    MarkedGram.specFactor, specFactorZ] <;> norm_num
theorem dmat_entry (i l : Fin 15) :
    MarkedGram.Q_spec_real (MarkedGram.basis15Spec i) (MarkedGram.basis15Spec l) (1 / 2) =
      ((lget 0 (lget [] D.cert.DDN i) l : ℤ) : ℝ) / D.cert.QDD := by
  rw [MarkedGram.Q_spec_real_half_eq_G15, MarkedGram.G15_eq_ref,
    specFactor_basis15Spec_half i, specFactor_basis15Spec_half l]
  set g : ℚ := (MarkedGram.G15_ref_tbl[i.val]!)[l.val]!
  have hg : MarkedGram.G15_ref i l = g := rfl
  have hQDD : (0 : ℝ) < D.cert.QDD := by exact_mod_cast chk_DD'.2
  have hgden : (0 : ℝ) < g.den := by exact_mod_cast g.den_pos
  have heq : (specFactorZ i.val : ℝ) * (specFactorZ l.val : ℝ) * (g.num : ℝ) * (D.cert.QDD : ℝ) =
      ((lget 0 (lget [] D.cert.DDN i.val) l.val : ℤ) : ℝ) * (g.den : ℝ) := by
    exact_mod_cast chk_DD'.1 i.val i.2 l.val l.2
  rw [hg, Rat.cast_def]
  field_simp [hQDD.ne', hgden.ne']
  linarith
end Distinct67.MarkedPF.MT
end
end Src_Distinct67_MarkedPF_MomTMain
section Src_Distinct67_MarkedPF_MomTransform
namespace Distinct67.MarkedPF.Raw
theorem get_eq_getD (a : Fin D.cert.coords.length) :
    D.cert.coords.get a = D.cert.coords.getD a ⟨0, 1, 0, []⟩ := by
  rw [List.getD_eq_getElem _ _ a.2]; rfl
theorem momentHyp_of_raw (h : RawOK) : MomentHyp B16.base16 D.cert where
  oval a b hab := by
    have hb : (b : ℕ) < 181 := MT.coords_len ▸ b.2
    show pairing (MT.PP.keyKern (kd (D.cert.coords.get a).code)) (MT.PP.keyKern (kd (D.cert.coords.get b).code)) = _
    rw [get_eq_getD a, get_eq_getD b, MT.lget_eq_getD]
    have := MT.oval_entry h a b hab hb
    rw [MT.eI_eq] at this
    push_cast at this
    exact this
  lmat i a := by
    have ha : (a : ℕ) < 181 := MT.coords_len ▸ a.2
    show MarkedMixed.DeltaSpec (MarkedGram.basis15Spec i) (1 / 2) 1
      (MT.PP.keyKern (kd (D.cert.coords.get a).code)) = _
    rw [get_eq_getD a, MT.lget_eq_getD, MT.lget_eq_getD]
    exact MT.lmat_entry h i a ha
  dmat i l := MT.dmat_entry i l
  msq nm hnm hk := MT.msq_entry h nm hnm hk
end Distinct67.MarkedPF.Raw
end Src_Distinct67_MarkedPF_MomTransform
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
