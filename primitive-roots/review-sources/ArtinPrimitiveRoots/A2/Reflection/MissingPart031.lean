import ArtinPrimitiveRoots.A2.Reflection.MissingPart030

/-! A2 statement interfaces derived from the design lane. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open NumberField IsDedekindDomain MeasureTheory Filter Topology Asymptotics
open scoped Classical FourierTransform Pointwise
noncomputable section
namespace ArtinPrimitiveRoots.A2
open ArtinPrimitiveRoots A1 A2
variable {F : Type} [Field F] [NumberField F]
variable {CE : ℕ} {condη : Ideal (𝓞 F)}

section Reflection
variable {D : FieldData F} {S : SData F CE condη} {H : HilbertData F}
  {Bd : BData S H} {A : AddCharData F} {ϑ : HeckeChar F}
  {bc : BalancedChoices D S H Bd} {μ : ∀ v : FinPlace F, Theta.LocHaar v}
  {v0 : InfinitePlace F}
variable (R : ReflectionSetup D S H Bd A ϑ bc μ v0)

attribute [local instance] rfResidueMaximal rfResidueField
def betaIdeal (f a : S.ExtIdeal) : ℝ :=
  ∏ v ∈ R.exterior.support f, betaPrime (qI v.asIdeal) (qI_prime_gt_one v) (idealExp v a.1)
def Eprime (v : FinPlace F) (σ : ℝ) : ℝ :=
  ∑' e : ℕ, betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e * qI v.asIdeal ^ (-σ * (e : ℝ))
def Eideal (f : S.ExtIdeal) (σ : ℝ) : ℝ := ∏ v ∈ R.exterior.support f, Eprime v σ

theorem reflectionAux_rf_local_euler_data :
  ∀ v, v ∉ S.Sf → ∀ σ, 0 ≤ σ →
    Summable (fun e : ℕ => betaPrime (qI v.asIdeal) (qI_prime_gt_one v) e *
      qI v.asIdeal ^ (-σ * (e : ℝ))) ∧
    Eprime v σ = 1 + (qI v.asIdeal ^ (-σ) + qI v.asIdeal ^ (-1 / 2 - 3 * σ)) /
      (1 - qI v.asIdeal ^ (-1 - 3 * σ)) ∧ Eprime v σ ≤ 3 + Real.sqrt 2 := by
  classical
  intro v hv σ hσ
  let q : ℝ := qI v.asIdeal
  let r : ℝ := q ^ (-(1 + 3 * σ))
  let s : ℝ := q ^ (-(σ + 1 / 3))
  let a : ℝ := q ^ (-σ)
  let b : ℝ := q ^ (-(1 / 2 : ℝ) - 3 * σ)
  let g : ℕ → ℝ := fun e =>
    betaPrime q (qI_prime_gt_one v) e * q ^ (-σ * (e : ℝ))
  have hqpos : 0 < q := by dsimp [q]; exact lt_trans zero_lt_one (qI_prime_gt_one v)
  have hqone : 1 < q := by dsimp [q]; exact qI_prime_gt_one v
  have hstepNonneg : 0 ≤ r := by
    dsimp [r]
    exact Real.rpow_nonneg hqpos.le _
  have hstepLt : r < 1 := by
    dsimp [r]
    apply Real.rpow_lt_one_of_one_lt_of_neg hqone
    linarith
  have hgeom : Summable (fun n : ℕ => r ^ n) :=
    summable_geometric_of_lt_one hstepNonneg hstepLt
  have hsNonneg : 0 ≤ s := by
    dsimp [s]
    exact Real.rpow_nonneg hqpos.le _
  have hsLt : s < 1 := by
    dsimp [s]
    apply Real.rpow_lt_one_of_one_lt_of_neg hqone
    linarith
  have hsgeom : Summable (fun n : ℕ => s ^ n) :=
    summable_geometric_of_lt_one hsNonneg hsLt
  have hmajorSum : Summable (fun n : ℕ => q * s ^ n) := hsgeom.mul_left q
  have hbetaNonneg (n : ℕ) : 0 ≤ betaPrime q (qI_prime_gt_one v) n := by
    unfold betaPrime
    split_ifs with hzero hmod1 hmod0
    · norm_num
    · exact Real.rpow_nonneg hqpos.le _
    · exact Real.rpow_nonneg hqpos.le _
    · norm_num
  have hnonneg (n : ℕ) : 0 ≤ g n := by
    dsimp [g]
    exact mul_nonneg (hbetaNonneg n) (Real.rpow_nonneg hqpos.le _)
  have hsPower (n : ℕ) : s ^ n = q ^ ((-(σ + 1 / 3)) * (n : ℝ)) := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hqpos.le]
  have hpowNat (c : ℝ) (n : ℕ) : (q ^ c) ^ n = q ^ (c * (n : ℝ)) := by
    calc
      (q ^ c) ^ n = (q ^ c) ^ (n : ℝ) := by rw [← Real.rpow_natCast]
      _ = q ^ (c * (n : ℝ)) := (Real.rpow_mul hqpos.le c (n : ℝ)).symm
  have hmajorGeom (n : ℕ) : q * s ^ n = q ^ (1 - (σ + 1 / 3) * (n : ℝ)) := by
    calc
      q * s ^ n = q ^ (1 : ℝ) * q ^ ((-(σ + 1 / 3)) * (n : ℝ)) := by
        rw [hsPower, Real.rpow_one]
      _ = q ^ (1 + (-(σ + 1 / 3)) * (n : ℝ)) :=
        (Real.rpow_add hqpos 1 _).symm
      _ = q ^ (1 - (σ + 1 / 3) * (n : ℝ)) := by congr 1 <;> ring
  have hbound (n : ℕ) : g n ≤ q * s ^ n := by
    by_cases hn0 : n = 0
    · subst n
      have hterm : g 0 = 1 := by simp [g, betaPrime]
      rw [hterm]
      simp only [pow_zero, mul_one]
      exact hqone.le
    · by_cases hm1 : n % 3 = 1
      · let k : ℕ := n / 3
        have hdecomp : n = 3 * k + 1 := by dsimp [k]; omega
        have hdecompR : (n : ℝ) = 3 * (k : ℝ) + 1 := by exact_mod_cast hdecomp
        have hExp : -(k : ℝ) - σ * (n : ℝ) ≤
            1 - (σ + 1 / 3) * (n : ℝ) := by
          rw [hdecompR]
          ring_nf
          norm_num
        have hBeta : betaPrime q (qI_prime_gt_one v) n = q ^ (-(k : ℝ)) := by
          rw [betaPrime, if_neg hn0, if_pos hm1]
          change q ^ (-((n / 3 : ℕ) : ℝ)) = q ^ (-((n / 3 : ℕ) : ℝ))
          rfl
        have hterm : g n = q ^ (-(k : ℝ) - σ * (n : ℝ)) := by
          dsimp [g]
          rw [hBeta]
          calc
            q ^ (-(k : ℝ)) * q ^ (-σ * (n : ℝ)) =
                q ^ (-(k : ℝ) + (-σ * (n : ℝ))) :=
                  (Real.rpow_add hqpos (-(k : ℝ)) (-σ * (n : ℝ))).symm
            _ = q ^ (-(k : ℝ) - σ * (n : ℝ)) := by congr 1 <;> ring
        rw [hterm, hmajorGeom n]
        exact Real.rpow_le_rpow_of_exponent_le hqone.le hExp
      · by_cases hm0 : n % 3 = 0
        · let k : ℕ := n / 3
          have hdecomp : n = 3 * k := by dsimp [k]; omega
          have hdecompR : (n : ℝ) = 3 * (k : ℝ) := by exact_mod_cast hdecomp
          have hExp : 1 / 2 - (k : ℝ) - σ * (n : ℝ) ≤
              1 - (σ + 1 / 3) * (n : ℝ) := by
            rw [hdecompR]
            ring_nf
            norm_num
          have hBeta : betaPrime q (qI_prime_gt_one v) n =
              q ^ (1 / 2 - (k : ℝ)) := by
            rw [betaPrime, if_neg hn0, if_neg hm1, if_pos hm0]
            change q ^ (1 / 2 - ((n / 3 : ℕ) : ℝ)) =
              q ^ (1 / 2 - ((n / 3 : ℕ) : ℝ))
            rfl
          have hterm : g n = q ^ (1 / 2 - (k : ℝ) - σ * (n : ℝ)) := by
            dsimp [g]
            rw [hBeta]
            calc
              q ^ (1 / 2 - (k : ℝ)) * q ^ (-σ * (n : ℝ)) =
                  q ^ (1 / 2 - (k : ℝ) + (-σ * (n : ℝ))) :=
                    (Real.rpow_add hqpos (1 / 2 - (k : ℝ)) (-σ * (n : ℝ))).symm
              _ = q ^ (1 / 2 - (k : ℝ) - σ * (n : ℝ)) := by congr 1 <;> ring
          rw [hterm, hmajorGeom n]
          exact Real.rpow_le_rpow_of_exponent_le hqone.le hExp
        · have hm2 : n % 3 = 2 := by omega
          have hBeta : betaPrime q (qI_prime_gt_one v) n = 0 := by
            rw [betaPrime, if_neg hn0, if_neg hm1, if_neg hm0]
          have hterm : g n = 0 := by
            dsimp [g]
            rw [hBeta]
            simp
          rw [hterm]
          exact mul_nonneg hqpos.le (pow_nonneg hsNonneg _)
  have hsum : Summable g := Summable.of_nonneg_of_le hnonneg hbound hmajorSum
  have htermOne (n : ℕ) : g (1 + 3 * n) = a * r ^ n := by
    have hn : 1 + 3 * n ≠ 0 := by omega
    have hm : (1 + 3 * n) % 3 = 1 := by omega
    have hd : (1 + 3 * n) / 3 = n := by omega
    have hBeta : betaPrime q (qI_prime_gt_one v) (1 + 3 * n) =
        q ^ (-(n : ℝ)) := by
      rw [betaPrime, if_neg hn, if_pos hm, hd]
      change q ^ (-(n : ℝ)) = q ^ (-(n : ℝ))
      rfl
    calc
      g (1 + 3 * n) = q ^ (-(n : ℝ)) * q ^ (-σ * ((1 + 3 * n : ℕ) : ℝ)) := by
        dsimp [g]
        rw [hBeta]
      _ = q ^ (-(n : ℝ) - σ * ((1 + 3 * n : ℕ) : ℝ)) := by
        calc
          q ^ (-(n : ℝ)) * q ^ (-σ * ((1 + 3 * n : ℕ) : ℝ)) =
              q ^ (-(n : ℝ) + (-σ * ((1 + 3 * n : ℕ) : ℝ))) :=
                (Real.rpow_add hqpos (-(n : ℝ))
                  (-σ * ((1 + 3 * n : ℕ) : ℝ))).symm
          _ = q ^ (-(n : ℝ) - σ * ((1 + 3 * n : ℕ) : ℝ)) := by congr 1 <;> ring
      _ = q ^ (-σ + (-(1 + 3 * σ)) * (n : ℝ)) := by
        congr 1
        push_cast
        ring
      _ = a * r ^ n := by
        dsimp [a, r]
        calc
          q ^ (-σ + (-(1 + 3 * σ)) * (n : ℝ)) =
              q ^ (-σ) * q ^ ((-(1 + 3 * σ)) * (n : ℝ)) :=
                Real.rpow_add hqpos _ _
          _ = q ^ (-σ) * (q ^ (-(1 + 3 * σ))) ^ n := by
            rw [← hpowNat (-(1 + 3 * σ)) n]
          _ = q ^ (-σ) * (q ^ (-(1 + 3 * σ))) ^ n := rfl
  have htermThree (n : ℕ) : g (3 * (n + 1)) = b * r ^ n := by
    have hn : 3 * (n + 1) ≠ 0 := by omega
    have hm : (3 * (n + 1)) % 3 = 0 := by omega
    have hd : (3 * (n + 1)) / 3 = n + 1 := by omega
    have hBeta : betaPrime q (qI_prime_gt_one v) (3 * (n + 1)) =
        q ^ (1 / 2 - ((n + 1 : ℕ) : ℝ)) := by
      rw [betaPrime, if_neg hn, if_neg (by omega : (3 * (n + 1)) % 3 ≠ 1), if_pos hm, hd]
      change q ^ (1 / 2 - ((n + 1 : ℕ) : ℝ)) =
        q ^ (1 / 2 - ((n + 1 : ℕ) : ℝ))
      rfl
    calc
      g (3 * (n + 1)) =
          q ^ (1 / 2 - ((n + 1 : ℕ) : ℝ)) *
            q ^ (-σ * ((3 * (n + 1) : ℕ) : ℝ)) := by
        dsimp [g]
        rw [hBeta]
      _ = q ^ (1 / 2 - ((n + 1 : ℕ) : ℝ) -
            σ * ((3 * (n + 1) : ℕ) : ℝ)) := by
        let A0 : ℝ := 1 / 2 - ((n + 1 : ℕ) : ℝ)
        let B0 : ℝ := -σ * ((3 * (n + 1) : ℕ) : ℝ)
        calc
          q ^ A0 * q ^ B0 = q ^ (A0 + B0) :=
            (Real.rpow_add hqpos A0 B0).symm
          _ = q ^ (1 / 2 - ((n + 1 : ℕ) : ℝ) -
                σ * ((3 * (n + 1) : ℕ) : ℝ)) := by
            dsimp [A0, B0]
            congr 1
            ring
      _ = q ^ (-(1 / 2 : ℝ) - 3 * σ + (-(1 + 3 * σ)) * (n : ℝ)) := by
        congr 1
        push_cast
        ring
      _ = b * r ^ n := by
        dsimp [b, r]
        calc
          q ^ (-(1 / 2 : ℝ) - 3 * σ + (-(1 + 3 * σ)) * (n : ℝ)) =
              q ^ (-(1 / 2 : ℝ) - 3 * σ) *
                q ^ ((-(1 + 3 * σ)) * (n : ℝ)) :=
                  Real.rpow_add hqpos _ _
          _ = q ^ (-(1 / 2 : ℝ) - 3 * σ) *
                (q ^ (-(1 + 3 * σ))) ^ n := by
            rw [← hpowNat (-(1 + 3 * σ)) n]
          _ = b * r ^ n := rfl
  have hzero : g 0 = 1 := by simp [g, betaPrime]
  have hclassOne : (∑' n : ℕ, g (1 + 3 * n)) = a / (1 - r) := by
    calc
      _ = ∑' n : ℕ, a * r ^ n := tsum_congr htermOne
      _ = a * ∑' n : ℕ, r ^ n := hgeom.tsum_mul_left a
      _ = a / (1 - r) := by
        rw [tsum_geometric_of_lt_one hstepNonneg hstepLt]
        ring
  have hclassTwo : (∑' n : ℕ, g (2 + 3 * n)) = 0 := by
    have hterm (n : ℕ) : g (2 + 3 * n) = 0 := by
      have hn : 2 + 3 * n ≠ 0 := by omega
      have hm2 : (2 + 3 * n) % 3 = 2 := by omega
      have hm1 : (2 + 3 * n) % 3 ≠ 1 := by omega
      have hm0 : (2 + 3 * n) % 3 ≠ 0 := by omega
      dsimp [g]
      simp [betaPrime, hn, hm2, hm1, hm0]
    simp_rw [hterm]
    simp
  have hclassZero : (∑' n : ℕ, g (3 * n)) = 1 + b / (1 - r) := by
    let g0 : ℕ → ℝ := fun n => g (3 * n)
    have hsum0 : Summable g0 := hsum.comp_injective (by
      intro m n h
      omega)
    have htail : (∑' n : ℕ, g0 (n + 1)) = b / (1 - r) := by
      calc
        _ = ∑' n : ℕ, b * r ^ n := tsum_congr (fun n => htermThree n)
        _ = b * ∑' n : ℕ, r ^ n := hgeom.tsum_mul_left b
        _ = b / (1 - r) := by
          rw [tsum_geometric_of_lt_one hstepNonneg hstepLt]
          ring
    have hsplit := (hsum0.sum_add_tsum_nat_add 1).symm
    calc
      (∑' n : ℕ, g (3 * n)) = ∑' n : ℕ, g0 n := rfl
      _ = (∑ n ∈ Finset.range 1, g0 n) + ∑' n : ℕ, g0 (n + 1) := hsplit
      _ = 1 + b / (1 - r) := by simp [g0, hzero, htail]
  have hformula : Eprime v σ = 1 + (a + b) / (1 - r) := by
    change (∑' n : ℕ, g n) = _
    rw [Nat.sumByResidueClasses hsum 3]
    have hclass (i : Fin 3) :
        (∑' m : ℕ, g ((ZMod.finEquiv 3 i).val + 3 * m)) =
          if i.val = 0 then 1 + b / (1 - r)
          else if i.val = 1 then a / (1 - r) else 0 := by
      fin_cases i
      · change (∑' m : ℕ, g (0 + 3 * m)) = 1 + b / (1 - r)
        simpa using hclassZero
      · change (∑' m : ℕ, g (1 + 3 * m)) = a / (1 - r)
        simpa using hclassOne
      · change (∑' m : ℕ, g (2 + 3 * m)) = 0
        exact hclassTwo
    calc
      _ = ∑ i : Fin 3,
          ∑' m : ℕ, g ((ZMod.finEquiv 3 i).val + 3 * m) :=
        (ZMod.finEquiv 3).sum_comp
          (fun z : ZMod 3 => ∑' m : ℕ, g (z.val + 3 * m)) |>.symm
      _ = ∑ i : Fin 3,
          (if i.val = 0 then 1 + b / (1 - r)
            else if i.val = 1 then a / (1 - r) else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        exact hclass i
      _ = 1 + (a + b) / (1 - r) := by
        rw [Fin.sum_univ_three]
        simp
        ring
  have haEq : a = qI v.asIdeal ^ (-σ) := by
    dsimp [a, q, qI]
  have hbEq : b = qI v.asIdeal ^ (-1 / 2 - 3 * σ) := by
    dsimp [b, q, qI]
    congr 1
    ring
  have hrEq : r = qI v.asIdeal ^ (-1 - 3 * σ) := by
    dsimp [r, q, qI]
    congr 1
    ring
  refine ⟨hsum, ?_, ?_⟩
  · rw [hformula, haEq, hbEq, hrEq]
  · have hN : 2 ≤ Ideal.absNorm v.asIdeal := by
      have hN' := NumberField.HeightOneSpectrum.one_lt_absNorm v
      omega
    have hq2 : 2 ≤ q := by
      dsimp [q, qI]
      exact_mod_cast hN
    have haBound : a ≤ 1 := by
      dsimp [a]
      exact Real.rpow_le_one_of_one_le_of_nonpos hqone.le (by linarith [hσ])
    have hbExp : -(1 / 2 : ℝ) - 3 * σ ≤ -(1 / 2 : ℝ) := by linarith
    have hbBound : b ≤ (Real.sqrt 2)⁻¹ := by
      have hbq : b ≤ q ^ (-(1 / 2 : ℝ)) := by
        dsimp [b]
        exact Real.rpow_le_rpow_of_exponent_le hqone.le hbExp
      have hqinv : q ^ (-(1 / 2 : ℝ)) ≤ (2 : ℝ) ^ (-(1 / 2 : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hq2
          (by norm_num : -(1 / 2 : ℝ) ≤ 0)
      have htwo : (2 : ℝ) ^ (-(1 / 2 : ℝ)) = (Real.sqrt 2)⁻¹ := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_eq_rpow]
      exact hbq.trans (hqinv.trans_eq htwo)
    have hrExp : -(1 + 3 * σ : ℝ) ≤ -1 := by linarith
    have hrBound : r ≤ 1 / 2 := by
      have hrq : r ≤ q ^ (-1 : ℝ) := by
        dsimp [r]
        exact Real.rpow_le_rpow_of_exponent_le hqone.le hrExp
      have hqinv : q ^ (-1 : ℝ) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 2) hq2
          (by norm_num : (-1 : ℝ) ≤ 0)
      have hhalf : (2 : ℝ) ^ (-1 : ℝ) = 1 / 2 := by
        rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_one]
        norm_num
      exact hrq.trans (hqinv.trans_eq hhalf)
    have hden : (1 / 2 : ℝ) ≤ 1 - r := by linarith
    have hdenpos : 0 < 1 - r := lt_of_lt_of_le (by norm_num) hden
    let K : ℝ := 1 + (Real.sqrt 2)⁻¹
    have hK : 0 ≤ K := by dsimp [K]; positivity
    have hfrac : (a + b) / (1 - r) ≤ 2 * K := by
      apply (div_le_iff₀ hdenpos).2
      calc
        a + b ≤ K := by simpa [K] using add_le_add haBound hbBound
        _ ≤ 2 * K * (1 - r) := by
          calc
            K = K * 1 := by ring
            _ ≤ K * (2 * (1 - r)) :=
              mul_le_mul_of_nonneg_left (by linarith) hK
            _ = 2 * K * (1 - r) := by ring
    have hsqrtpos : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
    have hsqr : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hconstant : 1 + 2 * K = 3 + Real.sqrt 2 := by
      dsimp [K]
      field_simp [ne_of_gt hsqrtpos]
      nlinarith [hsqr]
    calc
      Eprime v σ = 1 + (a + b) / (1 - r) := hformula
      _ ≤ 1 + 2 * K := by linarith [hfrac]
      _ = 3 + Real.sqrt 2 := hconstant


end Reflection

end ArtinPrimitiveRoots.A2
