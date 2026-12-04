import ArtinPrimitiveRoots.A2.Reflection.MissingPart066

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
variable {R}
variable (R)
lemma reflectionAux_rf_sqf_norm_dyad_bounds (c : S.SqfExtIdeal) :
    let k := Nat.log 2 (Ideal.absNorm c.1)
    ((2 ^ k : ℕ) : ℝ) ≤ qI c.1 ∧
      qI c.1 < ((2 ^ (k + 1) : ℕ) : ℝ) := by
  dsimp only
  have hI : c.1 ≠ ⊥ := by
    simpa [Ideal.zero_eq_bot] using c.2.1.1
  have hnormpos : 0 < Ideal.absNorm c.1 :=
    Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨c.1, mem_nonZeroDivisors_iff_ne_zero.mpr
        (by simpa [Ideal.zero_eq_bot] using hI)⟩
  have hn : Ideal.absNorm c.1 ≠ 0 := by
    exact Nat.ne_of_gt hnormpos
  constructor
  · change ((2 ^ Nat.log 2 (Ideal.absNorm c.1) : ℕ) : ℝ) ≤
      (Ideal.absNorm c.1 : ℝ)
    exact_mod_cast Nat.pow_log_le_self 2 hn
  · change (Ideal.absNorm c.1 : ℝ) <
      ((2 ^ (Nat.log 2 (Ideal.absNorm c.1) + 1) : ℕ) : ℝ)
    exact_mod_cast Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) _

lemma reflectionAux_rf_retained_cutoff_components (qa qc qn R0 : ℝ)
    (hqa : 1 ≤ qa) (hqc : 1 ≤ qc) (hqn : 1 ≤ qn)
    (hQ : qa * qc * qn ^ 3 ≤ R0) : qa ≤ R0 ∧ qc ≤ R0 ∧ qn ≤ R0 := by
  have hqn2 : 1 ≤ qn ^ 2 := one_le_pow₀ hqn
  have hqn3 : qn ≤ qn ^ 3 := by
    calc
      qn = qn * 1 := by ring
      _ ≤ qn * qn ^ 2 := mul_le_mul_of_nonneg_left hqn2 (by linarith)
      _ = qn ^ 3 := by ring
  have hone3 : 1 ≤ qn ^ 3 := by
    calc
      1 = 1 * 1 * 1 := by ring
      _ ≤ qn * qn * qn := by gcongr
      _ = qn ^ 3 := by ring
  have hqaQ : qa ≤ qa * qc * qn ^ 3 := by
    calc
      qa = qa * 1 * 1 := by ring
      _ ≤ qa * qc * qn ^ 3 := by
        gcongr
  have hqcQ : qc ≤ qa * qc * qn ^ 3 := by
    calc
      qc = 1 * qc * 1 := by ring
      _ ≤ qa * qc * qn ^ 3 := by gcongr
  have hqnQ : qn ≤ qa * qc * qn ^ 3 := by
    calc
      qn ≤ qn ^ 3 := hqn3
      _ = 1 * 1 * qn ^ 3 := by ring
      _ ≤ qa * qc * qn ^ 3 := by gcongr
  exact ⟨hqaQ.trans hQ, hqcQ.trans hQ, hqnQ.trans hQ⟩

lemma reflectionAux_rf_retained_qI_ge_one (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    1 ≤ qI I := by
  have hn : 0 < Ideal.absNorm I :=
    Ideal.absNorm_pos_of_nonZeroDivisors
      ⟨I, mem_nonZeroDivisors_iff_ne_zero.mpr (by simpa [Ideal.zero_eq_bot] using hI)⟩
  dsimp [qI]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mpr (Nat.ne_of_gt hn))

lemma reflectionAux_rf_retained_split_zero_of_cutoff_lt_one (υ : UnitSix S)
    (h d : S.ExtIdeal) (Z R0 : ℝ) (hR0 : R0 < 1) :
    splitReflection R true υ h d Z R0 = 0 := by
  classical
  have hnot (p : FrozenIndex R h × Bd.B × Bd.B × S.SqfExtIdeal) :
      ¬ qI p.1.a.1 * qI p.2.2.2.1 * qI p.1.n.1 ^ 3 ≤ R0 := by
    let qa := qI p.1.a.1
    let qc := qI p.2.2.2.1
    let qn := qI p.1.n.1
    have hqa : 1 ≤ qa := reflectionAux_rf_retained_qI_ge_one p.1.a.1 p.1.a.2.1
    have hqc : 1 ≤ qc := reflectionAux_rf_retained_qI_ge_one p.2.2.2.1
      (by simpa using p.2.2.2.2.1.1)
    have hqn : 1 ≤ qn := reflectionAux_rf_retained_qI_ge_one p.1.n.1 p.1.n.2.1
    have hqn3 : 1 ≤ qn ^ 3 := one_le_pow₀ hqn
    have hQ : 1 ≤ qa * qc * qn ^ 3 := by
      calc
        1 = 1 * 1 * 1 := by ring
        _ ≤ qa * qc * qn ^ 3 := by gcongr
    exact not_le_of_gt (lt_of_lt_of_le hR0 hQ)
  by_cases hdc : Squarefree d.1 ∧ IsCoprime d.1 h.1
  · simp [splitReflection, hdc, hnot]
  · simp [splitReflection, hdc]

lemma reflectionAux_rf_retained_natlog_count (X : ℝ) (hX : 1 ≤ X) :
    (((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) ≤
      (1 / Real.log 2) * Real.log (2 * X)) := by
  let n : ℕ := ⌊X⌋₊
  let N : ℕ := Nat.log 2 n
  have hn : 1 ≤ n := by
    dsimp [n]
    exact Nat.le_floor (by exact_mod_cast hX)
  have hpow : 2 ^ (N + 1) ≤ 2 * n := by
    calc
      2 ^ (N + 1) = 2 ^ N * 2 := by rw [pow_succ]
      _ ≤ n * 2 := Nat.mul_le_mul_right 2
        (Nat.pow_log_le_self 2 (by omega : n ≠ 0))
      _ = 2 * n := by omega
  have hlogNat : N + 1 ≤ Nat.log 2 (2 * n) := by
    dsimp [N]
    exact Nat.le_log_of_pow_le (by norm_num : 1 < 2) hpow
  have hlogb : ((N + 1 : ℕ) : ℝ) ≤ Real.logb 2 (2 * (n : ℝ)) := by
    calc
      ((N + 1 : ℕ) : ℝ) ≤ (Nat.log 2 (2 * n) : ℝ) := by exact_mod_cast hlogNat
      _ = (Nat.log2 (2 * n) : ℝ) := by simp [Nat.log2_eq_log_two]
      _ ≤ Real.logb 2 (2 * (n : ℝ)) := by
        convert Real.log2_le_logb (2 * n) using 1 <;> norm_cast
  have hfloor : (n : ℝ) ≤ X := by
    dsimp [n]
    exact Nat.floor_le (le_trans (by norm_num) hX)
  have hlogbX : Real.logb 2 (2 * (n : ℝ)) ≤ Real.logb 2 (2 * X) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity)
      (by nlinarith [hfloor])
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogCount : ((N + 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (2 * X) := by
    apply (le_div_iff₀ hlog2).1
    simpa [Real.logb] using hlogb.trans hlogbX
  have hNdef : N = Nat.log 2 ⌊X⌋₊ := by rfl
  rw [← hNdef]
  have hdivide : ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) ≤
      Real.log (2 * X) / Real.log 2 := (le_div_iff₀ hlog2).2 hlogCount
  calc
    ((Nat.log 2 ⌊X⌋₊ + 1 : ℕ) : ℝ) ≤ Real.log (2 * X) / Real.log 2 := hdivide
    _ = (1 / Real.log 2) * Real.log (2 * X) := by ring


end Reflection

end ArtinPrimitiveRoots.A2
