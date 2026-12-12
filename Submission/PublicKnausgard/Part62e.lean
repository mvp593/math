/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part62d
attribute [-instance] Classical.propDecidable Classical.decEq
section Src_Distinct67_WPF_MomDSMain
open MeasureTheory Set
noncomputable section
namespace Distinct67.WPF.MD
open Raw
theorem gN_false (j : ℕ) : gN false j = j := rfl
theorem gN_true (j : ℕ) : gN true j = j + 1 := rfl
theorem Ptilde_eq (j : ℕ) {a : ℝ} (ha : 0 ≤ a) : Ptilde (Polynomial.X ^ j) (1 / 2) a = gfun false j a := by
  simp only [Ptilde, gfun, gK, gN_false, hp, cond]
  by_cases h : a ≤ 1 / 2
  · rw [if_pos ⟨ha, h⟩, if_pos h]
    simp only [Polynomial.eval_pow, Polynomial.eval_X]
    rw [← mul_pow]; congr 1; ring
  · rw [if_neg (fun h' => h h'.2), if_neg h, mul_zero]
theorem Iprim_eq (j : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Ioi a, Ptilde (Polynomial.X ^ j) (1 / 2) t = gfun true j a := by
  simp only [gfun, gK, gN_true, cond]
  by_cases h : a ≤ 1 / 2
  · rw [hp, if_pos h]
    rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (s := Ioc a (1 / 2)) measurableSet_Ioi Ioc_subset_Ioi_self
      (fun t ⟨ht1, ht2⟩ => by
        simp only [mem_Ioi, mem_Ioc, not_and, not_le] at ht1 ht2
        simp only [Ptilde]; rw [if_neg (fun h' => by linarith [h'.2, ht2 ht1])])]
    rw [← intervalIntegral.integral_of_le h]
    have hd : ∀ t ∈ uIcc a (1 / 2), HasDerivAt (fun t : ℝ => -((2:ℝ) ^ j / ((j:ℝ) + 1)) * (1 / 2 - t) ^ (j + 1))
        ((1 - t / (1 / 2)) ^ j) t := by
      intro t _
      have h0 : HasDerivAt (fun t : ℝ => 1 / 2 - t) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 / 2 : ℝ)
      have h2 := (h0.pow (j + 1)).const_mul (-((2:ℝ) ^ j / ((j:ℝ) + 1)))
      refine h2.congr_deriv ?_
      have : ((j:ℝ) + 1) ≠ 0 := by positivity
      simp only [Nat.add_sub_cancel]
      push_cast
      rw [show (1 - t / (1 / 2)) = 2 * (1 / 2 - t) by ring, mul_pow]
      field_simp
      try ring
    rw [intervalIntegral.integral_congr (g := fun t => (1 - t / (1 / 2)) ^ j) (fun t ht => by
      rw [uIcc_of_le h] at ht
      simp only [Ptilde, Polynomial.eval_pow, Polynomial.eval_X]
      rw [if_pos (show 0 ≤ t ∧ t ≤ (1:ℝ) / 2 from ⟨ha.trans ht.1, ht.2⟩)]),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ => (1 - x / (1 / 2)) ^ j).intervalIntegrable _ _)]
    simp only [sub_self, ne_eq, Nat.succ_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_sub, neg_mul,
      neg_neg]
  · rw [hp, if_neg h, mul_zero]
    refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
    simp only [Ptilde]; rw [if_neg (fun h' => by linarith [h'.2, (show a < t from ht)])]
theorem natAdd_ne_castAdd {n1 n2 : ℕ} (x : Fin n2) (i : Fin n1) : Fin.natAdd n1 x ≠ Fin.castAdd n2 i := by
  intro h; have := congrArg Fin.val h; simp at this; omega
theorem castAdd_ne_natAdd {n1 n2 : ℕ} (x : Fin n2) (i : Fin n1) : Fin.castAdd n2 i ≠ Fin.natAdd n1 x :=
  fun h => natAdd_ne_castAdd x i h.symm
def splitE (n1 n2 : ℕ) : Finset (Fin (n1 + n2)) ≃ Finset (Fin n1) × Finset (Fin n2) where
  toFun S := (Finset.univ.filter fun i => Fin.castAdd n2 i ∈ S, Finset.univ.filter fun j => Fin.natAdd n1 j ∈ S)
  invFun p := p.1.map (Fin.castAddEmb n2) ∪ p.2.map (Fin.natAddEmb n1)
  left_inv S := by
    ext i
    induction i using Fin.addCases with
    | left i => simp [natAdd_ne_castAdd]
    | right j => simp [castAdd_ne_natAdd]
  right_inv p := by
    ext i <;> simp [natAdd_ne_castAdd, castAdd_ne_natAdd]
theorem sum_split {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) (g : Fin (n1 + n2) → ℝ) :
    ∑ i ∈ S, g i = ∑ i ∈ (splitE n1 n2 S).1, g (Fin.castAdd n2 i) + ∑ j ∈ (splitE n1 n2 S).2, g (Fin.natAdd n1 j) := by
  simp only [splitE, Equiv.coe_fn_mk]
  rw [Finset.sum_filter, Finset.sum_filter, ← Fin.sum_univ_add (f := fun i => if i ∈ S then g i else 0),
    ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
theorem split_compl {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) :
    splitE n1 n2 Sᶜ = ((splitE n1 n2 S).1ᶜ, (splitE n1 n2 S).2ᶜ) := by
  simp only [splitE, Equiv.coe_fn_mk, Prod.mk.injEq]
  constructor <;> ext i <;> simp
theorem card_split {n1 n2 : ℕ} (S : Finset (Fin (n1 + n2))) :
    S.card = (splitE n1 n2 S).1.card + (splitE n1 n2 S).2.card := by
  have := sum_split S (fun _ => (1:ℝ))
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
  exact_mod_cast this
def xu {n1 n2 : ℕ} (u : Fin (n1 + n2) → ℝ) : Fin n1 → ℝ := fun i => u (Fin.castAdd n2 i)
def yu {n1 n2 : ℕ} (u : Fin (n1 + n2) → ℝ) : Fin n2 → ℝ := fun j => u (Fin.natAdd n1 j)
def tm (j : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) (x : Fin n1 → ℝ) (y : Fin n2 → ℝ)
    (w1 w2 : ℕ) (gI : Bool) : ℝ :=
  wS S1 w1 x * (wS S2 w2 y * gfun gI j (∑ i ∈ S1, x i + ∑ i ∈ S2, y i))
def T7 (j : ℕ) {n1 n2 : ℕ} (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2)) (x : Fin n1 → ℝ) (y : Fin n2 → ℝ) : ℝ :=
  tm j S1 S2 x y 1 0 false + tm j S1 S2 x y 0 1 false - 1 / 2 * tm j S1 S2 x y 0 0 false +
    tm j S1 S2 x y 2 2 false + tm j S1 S2 x y 0 0 true - tm j S1 S2 x y 2 0 true - tm j S1 S2 x y 0 2 true
theorem Dd_split (j : ℕ) {n1 n2 : ℕ} {u : Fin (n1 + n2) → ℝ} (hu : u ∈ Ici (0 : Fin (n1 + n2) → ℝ)) :
    Dd (Polynomial.X ^ j) (1 / 2) (n1 + n2) u =
      ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (S1.card + S2.card) * T7 j S1 S2 (xu u) (yu u) := by
  unfold Dd
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (splitE n1 n2) _ _ fun S => ?_
  have hs0 : 0 ≤ ∑ i ∈ S, u i := sum_nonneg_of_Ici hu S
  rw [Ptilde_eq j hs0, Iprim_eq j hs0, card_split S, sum_split S u]
  have hcompl : (@compl (Finset (Fin (n1 + n2))) (@BooleanAlgebra.toCompl (Finset (Fin (n1 + n2))) (@Finset.booleanAlgebra (Fin (n1 + n2)) (Fin.fintype (n1 + n2)) (Classical.decEq (Fin (n1 + n2))))) S) = (@compl (Finset (Fin (n1 + n2))) (@BooleanAlgebra.toCompl (Finset (Fin (n1 + n2))) (@Finset.booleanAlgebra (Fin (n1 + n2)) (Fin.fintype (n1 + n2)) (instDecidableEqFin (n1 + n2)))) S) := by ext x; simp [Finset.mem_compl]
  rw [hcompl, sum_split _ u, sum_split _ (fun i => u i ^ 2), split_compl]
  simp only [T7, tm, wS_zero, wS_one, wS_two, xu, yu]
  ring
theorem gfun_abs_le (gI : Bool) (j : ℕ) {x : ℝ} (hx : 0 ≤ x) : |gfun gI j x| ≤ |gK gI j| := by
  rw [gfun, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (hp_abs_le hx)
theorem gfun_measurable (gI : Bool) (j : ℕ) : Measurable (gfun gI j) :=
  measurable_const.mul (hp_measurable _)
theorem adm_gfun_shift (gI : Bool) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) : Adm fun t => gfun gI j (c + t) := by
  have := (adm_hp (gN gI j) hc).const_mul (gK gI j)
  simpa only [gfun, add_comm c] using this
def inner2 (d2 : BD) (gI : Bool) (j : ℕ) (s : ℝ) : ℝ :=
  match d2 with
  | BD.a α => (α : ℝ) * gfun gI j s
  | BD.r s2 ρ => (s2 : ℝ) * (gK gI j * oneHv (gN gI j) s ρ)
  | BD.r2 _ _ _ => 0
theorem bval_shift (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (gI : Bool) (j : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    bval d2 (fun t => gfun gI j (c + t)) = inner2 d2 gI j c := by
  cases d2 with
  | a α => simp [bval, inner2]
  | r s2 ρ => simp only [bval, inner2]; rw [inner_eq gI j ρ (hd s2 ρ rfl) hc]
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem adm_inner2 (d2 : BD) (hd : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (hno : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (gI : Bool) (j : ℕ) : Adm (inner2 d2 gI j) := by
  cases d2 with
  | a α =>
    have := ((adm_hp (gN gI j) (le_refl (0:ℝ))).const_mul (gK gI j)).const_mul (α : ℝ)
    have e : inner2 (BD.a α) gI j = fun t => (α : ℝ) * (gK gI j * hp (gN gI j) (t + 0)) := by
      funext t; simp only [inner2, gfun, add_zero]
    rw [e]; exact this
  | r s2 ρ =>
    have := ((adm_oneHv (gN gI j) ρ (hd s2 ρ rfl)).const_mul (gK gI j)).const_mul (s2 : ℝ)
    have e : inner2 (BD.r s2 ρ) gI j = fun t => (s2 : ℝ) * (gK gI j * oneHv (gN gI j) t ρ) := rfl
    rw [e]; exact this
  | r2 s2 r1 r2 => exact absurd rfl (hno s2 r1 r2)
theorem gfun_zero (gI : Bool) (j : ℕ) : gfun gI j 0 = ((g0q gI j : ℚ) : ℝ) := by
  cases gI
  · simp only [gfun, gK, gN_false, hp, cond, g0q]; rw [if_pos (by norm_num)]
    rw [← mul_pow]; norm_num
  · simp only [gfun, gK, gN_true, hp, cond, g0q]; rw [if_pos (by norm_num)]
    have : ((j:ℝ) + 1) ≠ 0 := by positivity
    push_cast
    rw [pow_succ, sub_zero]
    field_simp
    rw [← mul_pow]; norm_num
theorem bval_inner2 (d1 d2 : BD) (h1 : ∀ s ρ, d1 = BD.r s ρ → PcsOK ρ)
    (h12 : ∀ s r1 r2, d1 = BD.r2 s r1 r2 → PcsOK r1 ∧ PcsOK r2)
    (h2 : ∀ s ρ, d2 = BD.r s ρ → PcsOK ρ) (h2no : ∀ s r1 r2, d2 ≠ BD.r2 s r1 r2)
    (gI : Bool) (j : ℕ) : bval d1 (inner2 d2 gI j) = ((tens gI j d1 d2 : ℚ) : ℝ) := by
  cases d1 with
  | a α1 =>
    cases d2 with
    | a α2 => simp only [bval, inner2, tens]; rw [gfun_zero]; push_cast; ring
    | r s2 ρ2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [oneG_eq gI j ρ2 (h2 s2 ρ2 rfl)]; ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r s1 ρ1 =>
    cases d2 with
    | a α2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [oneG_int gI j ρ1 (h1 s1 ρ1 rfl)]
      rw [show (fun t => pf ρ1 t * ((α2 : ℝ) * gfun gI j t)) = fun t => (α2 : ℝ) * (pf ρ1 t * gfun gI j t) from
        funext fun t => by ring, integral_const_mul]
      ring
    | r s2 ρ2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [twoG_int gI j ρ1 ρ2 (h1 s1 ρ1 rfl) (h2 s2 ρ2 rfl),
        setIntegral_congr_fun measurableSet_Ici (g := fun s => (s2 : ℝ) * (pf ρ1 s * (gK gI j * oneHv (gN gI j) s ρ2)))
          (fun s hs => by simp only; ring),
        integral_const_mul,
        setIntegral_congr_fun measurableSet_Ici (f := fun s => pf ρ1 s * ∫ t in Ici 0, pf ρ2 t * gfun gI j (s + t))
          (g := fun s => pf ρ1 s * (gK gI j * oneHv (gN gI j) s ρ2))
          (fun s hs => by simp only; rw [inner_eq gI j ρ2 (h2 s2 ρ2 rfl) hs])]
      ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
  | r2 s1 r1a r1b =>
    obtain ⟨ha, hb⟩ := h12 s1 r1a r1b rfl
    cases d2 with
    | a α2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [twoG_int gI j r1a r1b ha hb]
      have hin : ∀ u, (∫ v in Ici 0, pf r1b v * ((α2 : ℝ) * gfun gI j (u + v))) =
          (α2 : ℝ) * (∫ v in Ici 0, pf r1b v * gfun gI j (u + v)) := fun u => by
        rw [← integral_const_mul]; congr 1; funext v; ring
      simp_rw [hin]
      rw [show (fun u => pf r1a u * ((α2 : ℝ) * ∫ v in Ici 0, pf r1b v * gfun gI j (u + v))) =
          fun u => (α2 : ℝ) * (pf r1a u * ∫ v in Ici 0, pf r1b v * gfun gI j (u + v)) from funext fun u => by ring,
        integral_const_mul]
      ring
    | r s2 ρ2 =>
      simp only [bval, inner2, tens]; push_cast
      rw [threeG_int gI j r1a r1b ρ2 ha hb (h2 s2 ρ2 rfl)]
      have hin : ∀ u ∈ Ici (0 : ℝ),
          pf r1a u * (∫ v in Ici 0, pf r1b v * ((s2 : ℝ) * (gK gI j * oneHv (gN gI j) (u + v) ρ2))) =
          (s2 : ℝ) * (pf r1a u * ∫ v in Ici 0, pf r1b v * ∫ t in Ici 0, pf ρ2 t * gfun gI j (u + v + t)) := by
        intro u hu
        rw [setIntegral_congr_fun measurableSet_Ici
          (g := fun v => (s2 : ℝ) * (pf r1b v * ∫ t in Ici 0, pf ρ2 t * gfun gI j (u + v + t)))
          (fun v hv => by simp only; rw [inner_eq gI j ρ2 (h2 s2 ρ2 rfl) (add_nonneg hu hv)]; ring),
          integral_const_mul]
        ring
      rw [setIntegral_congr_fun measurableSet_Ici hin, integral_const_mul]
      ring
    | r2 s2 r2a r2b => exact absurd rfl (h2no s2 r2a r2b)
structure LetterOK (L : LD) {n : ℕ} (F : (Fin n → ℝ) → ℝ) : Prop where
  deg : L.deg = n
  block : BlockOK L F
  meas : Measurable F
  bdd : ∃ C, ∀ x, |F x| ≤ C
  supp : ∀ x, F x ≠ 0 → (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1
theorem LetterOK.bd {L : LD} {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : LetterOK L F) (k w : ℕ) :
    ∀ s ρ, bdata L k w = BD.r s ρ → PcsOK ρ := fun s ρ hd => h.block.2.1 k w s ρ hd
theorem LetterOK.bd2 {L : LD} {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : LetterOK L F) (k w : ℕ) :
    ∀ s r1 r2, bdata L k w = BD.r2 s r1 r2 → PcsOK r1 ∧ PcsOK r2 := fun s r1 r2 hd => h.block.2.2 k w s r1 r2 hd
def LD.noJ2 : LD → Prop
  | LD.J2 _ _ => False
  | _ => True
theorem bdata_noR2 {L : LD} (hL : L.noJ2) (k w : ℕ) : ∀ s r1 r2, bdata L k w ≠ BD.r2 s r1 r2 := by
  cases L with
  | E => intro s r1 r2; simp [bdata]
  | J ps => intro s r1 r2; cases k <;> simp [bdata]
  | A n κ => intro s r1 r2; cases k <;> simp [bdata]
  | J2 _ _ => exact absurd hL id
theorem LetterOK.coord {L : LD} {n : ℕ} {F : (Fin n → ℝ) → ℝ} (h : LetterOK L F) {x : Fin n → ℝ} (hx : F x ≠ 0)
    (i : Fin n) : 0 ≤ x i ∧ x i ≤ 1 := by
  obtain ⟨h0, hs⟩ := h.supp x hx
  exact ⟨h0 i, (Finset.single_le_sum (fun j _ => h0 j) (Finset.mem_univ i)).trans hs⟩
theorem gF_eq {n1 n2 : ℕ} (F1 : (Fin n1 → ℝ) → ℝ) (F2 : (Fin n2 → ℝ) → ℝ) (u : Fin (n1 + n2) → ℝ) :
    gF F1 F2 u = F1 (xu u) * F2 (yu u) := rfl
theorem intOn_term {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (j : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (gI : Bool) :
    IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * tm j S1 S2 (xu u) (yu u) w1 w2 gI) (Ici 0) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hmx : Measurable (xu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  have hmy : Measurable (yu (n1 := n1) (n2 := n2)) := Measurable.of_eval fun i => measurable_pi_apply _
  refine intOn_Ici_box (C := |C1| * |C2| * (4 * (4 * |gK gI j|))) (R := 1)
    (((h1.meas.comp hmx).mul (h2.meas.comp hmy)).mul (((wS_measurable S1 w1).comp hmx).mul
      (((wS_measurable S2 w2).comp hmy).mul ((gfun_measurable gI j).comp (by fun_prop))))) (fun u hu => ?_)
    (fun u hu hne i => ?_)
  · by_cases hF : F1 (xu u) ≠ 0 ∧ F2 (yu u) ≠ 0
    · have hx := h1.supp _ hF.1
      have hy := h2.supp _ hF.2
      have hxI : xu u ∈ Ici (0 : Fin n1 → ℝ) := (mem_Ici_iff _).mpr hx.1
      have hyI : yu u ∈ Ici (0 : Fin n2 → ℝ) := (mem_Ici_iff _).mpr hy.1
      have e1 := (hC1 (xu u)).trans (le_abs_self C1)
      have e2 := (hC2 (yu u)).trans (le_abs_self C2)
      have e3 := wS_abs_le S1 w1 hxI hx.2
      have e4 := wS_abs_le S2 w2 hyI hy.2
      have e5 := gfun_abs_le gI j (add_nonneg (sum_nonneg_of_Ici hxI S1) (sum_nonneg_of_Ici hyI S2))
      rw [gF_eq, tm, abs_mul, abs_mul, abs_mul, abs_mul]
      exact mul_le_mul (mul_le_mul e1 e2 (abs_nonneg _) (abs_nonneg _))
        (mul_le_mul e3 (mul_le_mul e4 e5 (abs_nonneg _) (by norm_num)) (by positivity) (by norm_num))
        (by positivity) (by positivity)
    · have : gF F1 F2 u = 0 := by
        rw [gF_eq]
        by_cases h : F1 (xu u) = 0
        · rw [h, zero_mul]
        · have : F2 (yu u) = 0 := by by_contra h'; exact hF ⟨h, h'⟩
          rw [this, mul_zero]
      rw [this, zero_mul, abs_zero]; positivity
  · have hF1 : F1 (xu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    have hF2 : F2 (yu u) ≠ 0 := fun h => hne (by rw [gF_eq, h]; ring)
    induction i using Fin.addCases with
    | left i => exact (h1.coord hF1 i).2
    | right i => exact (h2.coord hF2 i).2
theorem pair_term {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (h2no : L2.noJ2) (j : ℕ) (S1 : Finset (Fin n1)) (S2 : Finset (Fin n2))
    (w1 w2 : ℕ) (hw1 : w1 < 3) (hw2 : w2 < 3) (gI : Bool) :
    ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * tm j S1 S2 (xu u) (yu u) w1 w2 gI =
      ((tens gI j (bdata L1 S1.card w1) (bdata L2 S2.card w2) : ℚ) : ℝ) := by
  rw [setIntegral_Ici_append _ (intOn_term h1 h2 j S1 S2 w1 w2 gI)]
  have hxy : ∀ (x : Fin n1 → ℝ) (y : Fin n2 → ℝ), xu (Fin.append x y) = x ∧ yu (Fin.append x y) = y :=
    fun x y => ⟨funext fun i => Fin.append_left x y i, funext fun j => Fin.append_right x y j⟩
  have hin : ∀ x ∈ Ici (0 : Fin n1 → ℝ), ∫ y in Ici (0 : Fin n2 → ℝ),
      gF F1 F2 (Fin.append x y) * tm j S1 S2 (xu (Fin.append x y)) (yu (Fin.append x y)) w1 w2 gI =
      F1 x * wS S1 w1 x * inner2 (bdata L2 S2.card w2) gI j (∑ i ∈ S1, x i) := by
    intro x hx
    simp only [gF_eq, (hxy x _).1, (hxy x _).2, tm]
    rw [← bval_shift _ (h2.bd _ _) (bdata_noR2 h2no _ _) gI j (sum_nonneg_of_Ici hx S1),
      ← h2.block.1 S2 w2 hw2 _ (adm_gfun_shift gI j (sum_nonneg_of_Ici hx S1)), Lam, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ici fun y _ => ?_
    ring
  rw [setIntegral_congr_fun measurableSet_Ici hin,
    ← bval_inner2 _ _ (h1.bd _ _) (h1.bd2 _ _) (h2.bd _ _) (bdata_noR2 h2no _ _),
    ← h1.block.1 S1 w1 hw1 _ (adm_inner2 _ (h2.bd _ _) (bdata_noR2 h2no _ _) gI j), Lam]
theorem sumN_eq (N : ℕ) (F : ℕ → ℚ) : ((sumN N F : ℚ) : ℝ) = ∑ k ∈ Finset.range N, ((F k : ℚ) : ℝ) := by
  induction N with
  | zero => simp [sumN]
  | succ N ih =>
    show ((sumN N F + F N : ℚ) : ℝ) = _
    rw [Rat.cast_add, ih, Finset.sum_range_succ]
theorem sum_by_card {n : ℕ} (f : ℕ → ℝ) :
    ∑ S : Finset (Fin n), f S.card = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * f k := by
  rw [← Finset.powerset_univ, Finset.sum_powerset_apply_card, Finset.card_univ, Fintype.card_fin]
  simp only [nsmul_eq_mul]
theorem delta_eq_detQ {L1 L2 : LD} {n1 n2 : ℕ} {F1 : (Fin n1 → ℝ) → ℝ} {F2 : (Fin n2 → ℝ) → ℝ}
    (h1 : LetterOK L1 F1) (h2 : LetterOK L2 F2) (h2no : L2.noJ2) (t : ℕ) :
    Delta (tap t) (1 / 2) 1 (Kern.single n1 F1 * Kern.single n2 F2) = ((detQ L1 L2 (t + 1) : ℚ) : ℝ) := by
  obtain ⟨C1, hC1⟩ := h1.bdd
  obtain ⟨C2, hC2⟩ := h2.bdd
  have hP0 : (tap t).eval 0 = 0 := by simp [tap]
  rw [delta_single_mul hP0 (by norm_num) n1 n2 F1 F2 h1.meas h2.meas hC1 hC2 (R := 1)
    (fun x hx i => h1.coord hx i) (fun x hx i => h2.coord hx i)]
  set j := t + 1 with hj
  have htap : tap t = Polynomial.X ^ j := rfl
  rw [htap, setIntegral_congr_fun measurableSet_Ici (g := fun u => ∑ S1 : Finset (Fin n1), ∑ S2 : Finset (Fin n2),
      (-1 : ℝ) ^ (S1.card + S2.card) * (gF F1 F2 u * T7 j S1 S2 (xu u) (yu u))) (fun u hu => by
        simp only; rw [Dd_split j hu, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S1 _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun S2 _ => ?_
        ring)]
  have hI := intOn_term h1 h2 j
  have hT7 : ∀ S1 S2, IntegrableOn (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * T7 j S1 S2 (xu u) (yu u)) (Ici 0) := by
    intro S1 S2
    have e : (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * T7 j S1 S2 (xu u) (yu u)) = fun u =>
        gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 1 0 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 1 false -
          1 / 2 * (gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 false) +
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 2 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 true -
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 0 true - gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 2 true := by
      funext u; simp only [T7]; ring
    rw [e]
    exact ((((((hI S1 S2 1 0 false).add (hI S1 S2 0 1 false)).sub ((hI S1 S2 0 0 false).const_mul _)).add
      (hI S1 S2 2 2 false)).add (hI S1 S2 0 0 true)).sub (hI S1 S2 2 0 true)).sub (hI S1 S2 0 2 true)
  have hT7v : ∀ S1 S2, ∫ u in Ici (0 : Fin (n1 + n2) → ℝ), gF F1 F2 u * T7 j S1 S2 (xu u) (yu u) =
      ((term7 L1 L2 j S1.card S2.card : ℚ) : ℝ) := by
    intro S1 S2
    have e : (fun u : Fin (n1 + n2) → ℝ => gF F1 F2 u * T7 j S1 S2 (xu u) (yu u)) = fun u =>
        gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 1 0 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 1 false -
          1 / 2 * (gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 false) +
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 2 false + gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 0 true -
          gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 2 0 true - gF F1 F2 u * tm j S1 S2 (xu u) (yu u) 0 2 true := by
      funext u; simp only [T7]; ring
    rw [e, integral_sub, integral_sub, integral_add, integral_add, integral_sub, integral_add, integral_const_mul]
    · simp only [pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (0:ℕ) < 3) (by norm_num : (0:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (1:ℕ) < 3) (by norm_num : (0:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (0:ℕ) < 3) (by norm_num : (1:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (2:ℕ) < 3) (by norm_num : (2:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (2:ℕ) < 3) (by norm_num : (0:ℕ) < 3),
        pair_term h1 h2 h2no j S1 S2 _ _ (by norm_num : (0:ℕ) < 3) (by norm_num : (2:ℕ) < 3)]
      simp only [term7]; push_cast; ring
    all_goals first
      | exact hI S1 S2 _ _ _
      | exact (hI S1 S2 _ _ _).const_mul _
      | exact (hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)
      | exact ((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)
      | exact (((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)).add (hI S1 S2 _ _ _)
      | exact ((((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)).add
          (hI S1 S2 _ _ _)).add (hI S1 S2 _ _ _)
      | exact (((((hI S1 S2 _ _ _).add (hI S1 S2 _ _ _)).sub ((hI S1 S2 _ _ _).const_mul _)).add
          (hI S1 S2 _ _ _)).add (hI S1 S2 _ _ _)).sub (hI S1 S2 _ _ _)
  rw [integral_finsetSum _ fun S1 _ => integrable_finsetSum _ fun S2 _ => (hT7 S1 S2).const_mul _]
  simp_rw [integral_finsetSum _ fun S2 _ => (hT7 _ S2).const_mul _, integral_const_mul, hT7v]
  have hinner : ∀ k1, ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((term7 L1 L2 j k1 S2.card : ℚ) : ℝ) =
      ∑ k2 ∈ Finset.range (n2 + 1), (n2.choose k2 : ℝ) * ((-1 : ℝ) ^ (k1 + k2) * ((term7 L1 L2 j k1 k2 : ℚ) : ℝ)) :=
    fun k1 => sum_by_card (fun k2 => (-1 : ℝ) ^ (k1 + k2) * ((term7 L1 L2 j k1 k2 : ℚ) : ℝ))
  have houter := sum_by_card (n := n1)
    (fun k1 => ∑ S2 : Finset (Fin n2), (-1 : ℝ) ^ (k1 + S2.card) * ((term7 L1 L2 j k1 S2.card : ℚ) : ℝ))
  rw [houter]
  simp_rw [hinner]
  simp only [detQ, Rat.cast_mul, sumN_eq, h1.deg, h2.deg]
  push_cast
  rw [one_div]
  congr 1
  refine Finset.sum_congr rfl fun k1 _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k2 _ => ?_
  ring
end Distinct67.WPF.MD
end
end Src_Distinct67_WPF_MomDSMain
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
