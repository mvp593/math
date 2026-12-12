/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59d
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
set_option maxHeartbeats 800000 in
theorem sum_perm_succ {n : ℕ} (M : Fin (n + 1) → Fin (n + 1) → ℝ) :
    ∑ π : Equiv.Perm (Fin (n + 1)), ∏ i, M (π i) i =
      ∑ a : Fin (n + 1), M a 0 * ∑ π : Equiv.Perm (Fin n), ∏ i, M (a.succAbove (π i)) i.succ := by
  have e1 := Equiv.sum_comp Equiv.Perm.decomposeFin.symm (fun π : Equiv.Perm (Fin (n+1)) => ∏ i, M (π i) i)
  rw [← e1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ]
  refine Fin.cases ?_ (fun a' => ?_) a
  · simp only [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply,
      Fin.succAbove_zero, Finset.mul_sum]
  · rw [← Equiv.sum_comp (Equiv.mulLeft a'.cycleRange)
      (fun π : Equiv.Perm (Fin n) => M a'.succ 0 * ∏ i, M (a'.succ.succAbove (π i)) i.succ)]
    refine Finset.sum_congr rfl fun e _ => ?_
    simp only [Equiv.coe_mulLeft, Equiv.Perm.mul_apply, Fin.succAbove_cycleRange]
end MJ
theorem jprod_f_self (σs : List (ℝ → ℝ)) (u : Fin σs.length → ℝ) :
    (jprod σs).f σs.length u = ∑ π : Equiv.Perm (Fin σs.length), ∏ i, σs.get i (u (π i)) := by
  revert u
  induction σs with
  | nil =>
    intro u
    simp [MJ.jprod_nil, Kern.one_f, Finset.univ_eq_empty]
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
theorem L16_J (k : Fin 28) (h : (k : ℕ) < 4 ∨ 8 ≤ (k : ℕ)) : ∃ σ len, L16 k = Letter.J σ len := by
  fin_cases k <;> simp at h <;> exact ⟨_, _, rfl⟩
theorem letterOf_J {i : ℕ} (h : i % 28 < 4 ∨ 8 ≤ i % 28) : ∃ σ len, letterOf i = Letter.J σ len :=
  L16_J ⟨i % 28, Nat.mod_lt _ (by norm_num)⟩ h
end MJ
theorem letterOf_kern_J {i : ℕ} (h : i % 28 < 4 ∨ 8 ≤ i % 28) : (letterOf i).kern = jk (jfun i) := by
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
  if i = 0 then 1 else if i = 1 then 1 / 20 else if i = 2 then 1 / 300 else if i = 3 then 1 / 8000
  else if i = 27 then 1 / 45622886400000000000000000000000000000000000 else 1
def LCq : ℚ := 3099044504245996706400
namespace MJ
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
def kL : List ℤ := [45965123703272439808000000000000000000000000, -1728225887626248192000000000000000000000000, 37639055696294707200000000000000000000000, -129934660843205836800000000000000000000000, 89071967095526338560000000000000000000000, -35471862079235290275840000000000000000000, 8777867802064657121280000000000000000000, -1414632892125681626112000000000000000000, 152456666322658553856000000000000000000, -11078874055625868128000000000000000000, 537075106008898609152000000000000000, -16760707620517900166400000000000000, 313247700380160000000000000000000, -3060147393893217600000000000000, 0, 1160088944549130960000000000, 0, -2661068605690199250000000, 0, 4901895453505050000000, 0, -6165350640155850000, 0, 4658890730130000, 0, -1590710978493]
theorem kL_eval (x : ℝ) :
    (1 / 45622886400000000000000000000000000000000000 : ℝ) * evalP kL (20 * x) =
      ∑ n ∈ Finset.range 26, kcoef n * x ^ n := by
  simp only [kL, evalP_cons, evalP_nil, Finset.sum_range_succ, Finset.sum_range_zero, kcoef]
  push_cast
  ring
theorem jfun_half_case {i : ℕ} (σ : ℝ → ℝ) (p : List ℤ) (hj : jfun i = onHalf σ)
    (hp : Mom.pfs.getD (pfIdx i) [] = [(10, p)]) (hσ : ∀ x, σ x = (pfScale i : ℝ) * evalP p (20 * x))
    {x : ℝ} (hx : 0 < x) : jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  rw [hj, hp]
  simp only [onHalf, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Set.indicator_apply, Set.mem_Iic]
  by_cases h : x ≤ 1 / 2
  · rw [if_pos ⟨hx, h⟩, if_pos (by push_cast; linarith), hσ]
  · rw [if_neg (fun h' => h h'.2), if_neg (by push_cast; intro h'; exact h (by linarith)), mul_zero]
theorem hat_pos {m : ℕ} (hm : m ≠ 0) (x : ℝ) : hat 20 m x = max 0 (1 - |20 * x - m|) := by
  simp [hat, hm]
theorem jfun_hat_case {i m : ℕ} (hj : jfun i = hat 20 m) (hp : Mom.pfs.getD (pfIdx i) [] = hatPieces m)
    (hs : pfScale i = 1) (hm : 2 ≤ m) (x : ℝ) :
    jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  rw [hj, hp, hs, pv_hatPieces hm, hat_pos (by omega)]
  simp
theorem jfun_q : jfun 27 = fun u => if 0 < u then (phiW W16 1 0 0 u).re else 0 := rfl
theorem jfun_pv {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) {x : ℝ} (hx : 0 < x) :
    jfun i x = (pfScale i : ℝ) * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  obtain ⟨h1, h2⟩ := hi
  have hx' : 0 ≤ 20 * x := by linarith
  interval_cases i
  · exact jfun_half_case (fun _ => 1) [1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => u) [0, 1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => 1 + 2 * u / 3 - 4 * u ^ 2 / 3) [300, 10, -1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  · exact jfun_half_case (fun u => u ^ 3) [0, 0, 0, 1] rfl (by rfl)
      (fun x => by simp only [evalP_cons, evalP_nil, pfScale]; push_cast; ring) hx
  all_goals try omega
  ·
    have hj : jfun 8 = hat 20 0 := rfl
    have hp : Mom.pfs.getD (pfIdx 8) [] = [(1, [1, -1])] := by rfl
    rw [hj, hp]
    simp only [hat, pv, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, evalP_cons, evalP_nil,
      Set.indicator_apply, Set.mem_Iic, if_true]
    norm_num [pfScale]
    by_cases h : x ≤ 1 / 20
    · rw [if_pos ⟨hx, h⟩, if_pos (by linarith)]
      ring
    · rw [if_neg (fun h' => h h'.2), if_neg (by intro h'; exact h (by linarith))]
  ·
    have hj : jfun 9 = hat 20 1 := rfl
    have hp : Mom.pfs.getD (pfIdx 9) [] = [(1, [-2, 2]), (2, [2, -1])] := by rfl
    rw [hj, hp, pv_hat1 hx', hat_pos (by norm_num)]
    norm_num [pfScale]
  all_goals first
    | exact jfun_hat_case rfl (by rfl) (by norm_num [pfScale]) (by decide) x
    | exact jfun_hat_case rfl (by rfl) (by norm_num [pfScale]) (by omega) x
    | skip
  have hp : Mom.pfs.getD (pfIdx 27) [] = [(20, kL)] := by rfl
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
    ∫ x in Set.Ici (0 : ℝ), x * G (20 * x) = (1 / 400) * ∫ t in Set.Ici (0 : ℝ), t * G t := by
  rw [integral_Ici_eq_integral_Ioi, integral_Ici_eq_integral_Ioi]
  have e : ∀ x : ℝ, x * G (20 * x) = (1 / 20) * ((20 * x) * G (20 * x)) := fun x => by ring
  simp_rw [e]
  rw [integral_const_mul, integral_comp_mul_left_Ioi (fun t => t * G t) 0 (by norm_num : (0 : ℝ) < 20)]
  simp only [mul_zero, smul_eq_mul]
  ring
theorem pfIdx_lt {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) : pfIdx i < 24 := by
  unfold pfIdx; split_ifs <;> omega
theorem wts_hw : ∀ n, n < Mom.wts.length → (Mom.wts.getD n 0 : ℝ) * ((n : ℝ) + 2) = 3099044504245996706400 := by
  intro n hn
  rw [wts_len] at hn
  have h := wts_ok n hn
  exact_mod_cast h
theorem pfs_len_ok (a : ℕ) (ha : a < 24) : ∀ x ∈ Mom.pfs.getD a [], x.2.length ≤ 26 := pfs_deg a ha
theorem jfun_mul_eq {i j : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) (hj : (j < 4 ∨ 8 ≤ j) ∧ j < 28) :
    ∫ x in Set.Ici (0 : ℝ), x * (jfun i x * jfun j x) =
      (pfScale i : ℝ) * pfScale j * ∫ x in Set.Ici (0 : ℝ), x * (pv (Mom.pfs.getD (pfIdx i) []) (20 * x) *
        pv (Mom.pfs.getD (pfIdx j) []) (20 * x)) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  · rw [jfun_pv hi h0, jfun_pv hj h0]; ring
theorem jfun_eq1 {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) :
    ∫ x in Set.Ici (0 : ℝ), x * jfun i x =
      (pfScale i : ℝ) * ∫ x in Set.Ici (0 : ℝ), x * pv (Mom.pfs.getD (pfIdx i) []) (20 * x) := by
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ici fun x hx => ?_
  rcases (Set.mem_Ici.mp hx).eq_or_lt with h0 | h0
  · rw [← h0]; ring
  · rw [jfun_pv hi h0]; ring
end MJ
theorem I1_eq {i j : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) (hj : (j < 4 ∨ 8 ≤ j) ∧ j < 28) :
    I1 i j = ((pfScale i * pfScale j * ((Mom.tblI.getD (pfIdx i) []).getD (pfIdx j) 0 : ℤ) / (400 * LCq) : ℚ) : ℝ) := by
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
theorem M1_eq {i : ℕ} (hi : (i < 4 ∨ 8 ≤ i) ∧ i < 28) :
    M1 i = ((pfScale i * (Mom.tblJ.getD (pfIdx i) 0 : ℤ) / (400 * LCq) : ℚ) : ℝ) := by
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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
