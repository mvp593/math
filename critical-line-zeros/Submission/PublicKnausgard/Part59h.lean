/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.PublicKnausgard.Part59g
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
theorem I1_eq_I2 : I1 = I2 jfun := rfl
theorem M1_eq_M2 : M1 = M2 jfun := rfl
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
def validL (x : ℕ) : Prop := (x < 4 ∨ 8 ≤ x) ∧ x < 28
def Sc (a : List ℕ) : ℝ := (a.map fun x => (pfScale x : ℝ)).prod
def Dq : ℝ := 400 * 3099044504245996706400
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
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
