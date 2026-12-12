/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part67a
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomTAlg
open MvPolynomial
noncomputable section
namespace Distinct67.WPF.MT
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
end Distinct67.WPF.MT
end
end Src_Distinct67_WPF_MomTAlg
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
