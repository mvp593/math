import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart004


/-!
Local cutoff facts for the C3 remainder estimates.
-/

set_option autoImplicit false
set_option maxHeartbeats 20000000

open scoped NumberField ComplexConjugate
open NumberField IsDedekindDomain
open ClassFieldTheory

noncomputable section

namespace ArtinPrimitiveRoots.Proofs.qs_c_p

open ArtinPrimitiveRoots.A2

/-- Rewrite the row characters in one original residue dyad into the C2u quadratic form. -/
theorem qs_c3_res_shell_row_rewrite {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (q : Ideal (𝓞 K)) (hqS : qS ≠ ⊥) (hbad : qsBadRad m qS ∣ q)
    (c d eq : Ideal (𝓞 K)) (κ Λ M : ℝ)
    (rows : Finset (Ideal (𝓞 K))) (p₁ p₂ : Ideal (𝓞 K) → Prop)
    [DecidablePred p₁] [DecidablePred p₂]
    (hc : QSAdm m qS c) (hd : QSAdm m qS d) (hcd : IsCoprime c d)
    (hqc : IsCoprime c q) (hqd : IsCoprime d q)
    (hrow : ∀ a ∈ rows, a ∈ qsSqfUpTo κ q) :
    (∑ ec ∈ (qsDivisors c).filter p₁,
      ∑ ed ∈ (qsDivisors d).filter p₂,
        (qsMu (ec * ed) : ℂ) *
          ∑ a ∈ rows, qsC3RowTwist F a * (F.character c).idealValue a *
            (F.character d).idealValue a *
            (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0)) =
    ∑ ec ∈ (qsDivisors c).filter p₁,
      ∑ ed ∈ (qsDivisors d).filter p₂,
        ∑ a ∈ rows,
          (qsPairChar F c d).idealValue a * (qsMu (ec * ed) : ℂ) *
            (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0) := by
  classical
  apply Finset.sum_congr rfl
  intro ec hec
  apply Finset.sum_congr rfl
  intro ed hed
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have haAdm := qs_c3_orig_row_admissible (qS := qS) (q := q)
    hqS hbad κ (hrow a ha)
  rw [← qs_c3_pairValue_row F hrf haAdm.1 hc hd hcd]
  ring

def qsC3ResidueShellPairKernel {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (q eq : Ideal (𝓞 K)) (κ Λ M : ℝ)
    (k l r : ℕ) : Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ := fun c d =>
  ∑ ec ∈ (qsDivisors c).filter (fun ec =>
      (2 ^ l : ℝ) ≤ qsN ec ∧ qsN ec < 2 ^ (l + 1)),
    ∑ ed ∈ (qsDivisors d).filter (fun ed =>
      (2 ^ r : ℝ) ≤ qsN ed ∧ qsN ed < 2 ^ (r + 1)),
      (qsMu (ec * ed) : ℂ) *
        ∑ a ∈ (qsSqfUpTo κ q).filter (fun a =>
          (2 ^ k : ℝ) ≤ qsN a ∧ qsN a < 2 ^ (k + 1)),
          qsC3RowTwist F a * (F.character c).idealValue a *
            (F.character d).idealValue a *
            (if qsN eq * qsN (ec * ed) ≤ Λ * Real.sqrt (M / qsN a) then 1 else 0)

/-- The pair-summed original residue kernel is a finite sum of C2u-compatible dyad kernels. -/
theorem qs_c3_pairSum_sum {K : Type} [Field K] [NumberField K]
    (cols : Finset (Ideal (𝓞 K))) (z : Ideal (𝓞 K) → ℂ)
    {ι : Type*} (s : Finset ι) (f : ι → Ideal (𝓞 K) → Ideal (𝓞 K) → ℂ) :
    qsPairSum cols z (fun c d => ∑ i ∈ s, f i c d) =
      ∑ i ∈ s, qsPairSum cols z (f i) := by
  classical
  simpa using qs_c2b_pairSum_double_sum cols z s (Finset.univ : Finset Unit)
    (fun i (_ : Unit) => f i)

theorem qs_c3_shell_scale_le (x : ℝ) (hx : 1 ≤ x) (k : ℕ)
    (hk : k ∈ Finset.range (Nat.log 2 ⌊x⌋₊ + 1)) :
    (2 ^ k : ℝ) ≤ x := by
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hklog : k ≤ Nat.log 2 ⌊x⌋₊ := by
    have := Finset.mem_range.mp hk
    omega
  have hpow : 2 ^ k ≤ 2 ^ Nat.log 2 ⌊x⌋₊ :=
    Nat.pow_le_pow_right (by norm_num) hklog
  have hpowX : 2 ^ Nat.log 2 ⌊x⌋₊ ≤ ⌊x⌋₊ :=
    Nat.pow_log_le_self 2 (by omega)
  have hnat : 2 ^ k ≤ ⌊x⌋₊ := hpow.trans hpowX
  have hcast : (2 ^ k : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hnat
  exact hcast.trans (Nat.floor_le (le_trans (by norm_num) hx))

theorem qs_c3_shell_count_cube (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
      ((Nat.log 2 ⌊x⌋₊ + 1 : ℕ) : ℝ) ^ 3 ≤ C * x ^ δ := by
  classical
  have hσ : 0 < δ / 3 := by positivity
  have hlittle := isLittleO_log_rpow_rpow_atTop (1 : ℝ) hσ
  have hsmall := hlittle.bound (show 0 < (1 : ℝ) by norm_num)
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.1 hsmall
  let Xbar : ℝ := max 2 X₀
  let c₀ : ℝ := 2 / Real.log 2
  let C : ℝ := c₀ ^ 3 + (Xbar + 1) ^ 3 / (2 ^ δ) + 1
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₀ : 0 < c₀ := by dsimp [c₀]; positivity
  refine ⟨C, ?_, ?_⟩
  · dsimp [C]
    positivity
  · intro x hx
    have hxpos : 0 < x := by linarith
    let N : ℕ := ⌊x⌋₊
    have hN1 : 1 ≤ N := by
      dsimp [N]
      exact Nat.le_floor (by exact_mod_cast (show (1 : ℝ) ≤ x by linarith))
    have hN0 : N ≠ 0 := by omega
    have hpowNat := Nat.pow_log_le_self 2 hN0
    have hpowCast : ((2 ^ Nat.log 2 N : ℕ) : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast hpowNat
    have hpow : (2 : ℝ) ^ Nat.log 2 N ≤ x := by
      calc
        _ = ((2 ^ Nat.log 2 N : ℕ) : ℝ) := by norm_cast
        _ ≤ (N : ℝ) := hpowCast
        _ ≤ x := Nat.floor_le (by linarith)
    have hlogpow := Real.log_le_log (by positivity : 0 < (2 : ℝ) ^ Nat.log 2 N) hpow
    have hlogpow' : (Nat.log 2 N : ℝ) * Real.log 2 ≤ Real.log x := by
      simpa [Real.log_pow] using hlogpow
    have hj : (Nat.log 2 N : ℝ) ≤ Real.log x / Real.log 2 := by
      apply (le_div_iff₀ hlog2).2
      nlinarith [hlogpow']
    have hlog2x : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
    have hL : (Nat.log 2 N + 1 : ℝ) ≤ c₀ * Real.log x := by
      dsimp [c₀]
      have hratio : 1 ≤ Real.log x / Real.log 2 :=
        (le_div_iff₀ hlog2).2 (by simpa only [one_mul] using hlog2x)
      calc
        _ ≤ 2 * (Real.log x / Real.log 2) := by nlinarith [hj, hratio]
        _ = 2 / Real.log 2 * Real.log x := by ring
    have hlogx : 0 ≤ Real.log x := le_trans (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) hlog2x
    have hLcube : (Nat.log 2 N + 1 : ℝ) ^ 3 ≤ c₀ ^ 3 * (Real.log x) ^ 3 := by
      calc
        _ ≤ (c₀ * Real.log x) ^ 3 := by gcongr
        _ = c₀ ^ 3 * (Real.log x) ^ 3 := by ring
    by_cases hlarge : Xbar ≤ x
    · have hx₀ : X₀ ≤ x := le_trans (le_max_right 2 X₀) hlarge
      have hlittleX := hX₀ x hx₀
      have hlogsmall : Real.log x ≤ x ^ (δ / 3) := by
        have hbound : |Real.log x| ≤ |x ^ (δ / 3)| := by simpa using hlittleX
        simpa [abs_of_nonneg hlogx,
          abs_of_nonneg (Real.rpow_nonneg hxpos.le _)] using hbound
      have hlogCube : (Real.log x) ^ 3 ≤ x ^ δ := by
        have hcube : (Real.log x) ^ 3 ≤ (x ^ (δ / 3)) ^ 3 := by gcongr
        have hpowEq : (x ^ (δ / 3)) ^ 3 = x ^ δ := by
          calc
            (x ^ (δ / 3)) ^ 3 = (x ^ (δ / 3)) ^ (3 : ℝ) := by
              exact (Real.rpow_natCast (x ^ (δ / 3)) 3).symm
            _ = x ^ ((δ / 3) * 3) := (Real.rpow_mul hxpos.le _ _).symm
            _ = x ^ δ := by congr 1 <;> ring
        simpa [hpowEq] using hcube
      have hc₀cube : c₀ ^ 3 ≤ C := by
        dsimp [C]
        have hterm : 0 ≤ (Xbar + 1) ^ 3 / 2 ^ δ := by positivity
        linarith
      calc
        _ = (Nat.log 2 N + 1 : ℝ) ^ 3 := by simp [N]
        _ ≤ c₀ ^ 3 * (Real.log x) ^ 3 := hLcube
        _ ≤ c₀ ^ 3 * x ^ δ := mul_le_mul_of_nonneg_left hlogCube (by positivity)
        _ ≤ C * x ^ δ := mul_le_mul_of_nonneg_right hc₀cube (Real.rpow_nonneg hxpos.le _)
    · have hxbar : x ≤ Xbar := le_of_not_ge hlarge
      have hlogNat : Nat.log 2 N ≤ N := Nat.log_le_self 2 N
      have hLsmall : (Nat.log 2 N + 1 : ℝ) ≤ Xbar + 1 := by
        have hcast : (Nat.log 2 N + 1 : ℝ) ≤ (N : ℝ) + 1 := by
          exact_mod_cast Nat.add_le_add_right hlogNat 1
        have hNle : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
        linarith
      have hden : 0 < (2 : ℝ) ^ δ := by positivity
      have hCsmall : (Xbar + 1) ^ 3 ≤ C * (2 : ℝ) ^ δ := by
        have hquot : (Xbar + 1) ^ 3 / (2 : ℝ) ^ δ ≤ C := by
          dsimp [C]
          have hterm : 0 ≤ c₀ ^ 3 := by positivity
          linarith
        calc
          (Xbar + 1) ^ 3 = ((Xbar + 1) ^ 3 / (2 : ℝ) ^ δ) * (2 : ℝ) ^ δ := by
            field_simp [hden.ne']
          _ ≤ C * (2 : ℝ) ^ δ := mul_le_mul_of_nonneg_right hquot hden.le
      have h2pow : (2 : ℝ) ^ δ ≤ x ^ δ := Real.rpow_le_rpow (by norm_num) hx (by linarith)
      calc
        _ = (Nat.log 2 N + 1 : ℝ) ^ 3 := by simp [N]
        _ ≤ (Xbar + 1) ^ 3 := by gcongr
        _ ≤ C * (2 : ℝ) ^ δ := hCsmall
        _ ≤ C * x ^ δ := mul_le_mul_of_nonneg_left h2pow (by positivity)

theorem qs_c3_norm_sum4_bound {α β γ ι : Type*}
    (S : Finset α) (T : Finset β) (U : Finset γ) (V : Finset ι)
    (f : α → β → γ → ι → ℂ) (A : ℝ)
    (hf : ∀ a ∈ S, ∀ b ∈ T, ∀ c ∈ U, ∀ d ∈ V, ‖f a b c d‖ ≤ A) :
    ‖∑ a ∈ S, ∑ b ∈ T, ∑ c ∈ U, ∑ d ∈ V, f a b c d‖ ≤
      (S.card : ℝ) * (T.card : ℝ) * (U.card : ℝ) * (V.card : ℝ) * A := by
  classical
  have hV : ∀ a ∈ S, ∀ b ∈ T, ∀ c ∈ U,
      ‖∑ d ∈ V, f a b c d‖ ≤ (V.card : ℝ) * A := by
    intro a ha b hb c hc
    calc
      _ ≤ ∑ d ∈ V, ‖f a b c d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ V, A := Finset.sum_le_sum fun d hd => hf a ha b hb c hc d hd
      _ = (V.card : ℝ) * A := by simp
  have hU : ∀ a ∈ S, ∀ b ∈ T,
      ‖∑ c ∈ U, ∑ d ∈ V, f a b c d‖ ≤
        (U.card : ℝ) * (V.card : ℝ) * A := by
    intro a ha b hb
    calc
      _ ≤ ∑ c ∈ U, ‖∑ d ∈ V, f a b c d‖ := norm_sum_le _ _
      _ ≤ ∑ c ∈ U, (V.card : ℝ) * A :=
        Finset.sum_le_sum fun c hc => hV a ha b hb c hc
      _ = (U.card : ℝ) * (V.card : ℝ) * A := by simp [mul_assoc]
  have hT : ∀ a ∈ S,
      ‖∑ b ∈ T, ∑ c ∈ U, ∑ d ∈ V, f a b c d‖ ≤
        (T.card : ℝ) * (U.card : ℝ) * (V.card : ℝ) * A := by
    intro a ha
    calc
      _ ≤ ∑ b ∈ T, ‖∑ c ∈ U, ∑ d ∈ V, f a b c d‖ := norm_sum_le _ _
      _ ≤ ∑ b ∈ T, (U.card : ℝ) * (V.card : ℝ) * A :=
        Finset.sum_le_sum fun b hb => hU a ha b hb
      _ = (T.card : ℝ) * (U.card : ℝ) * (V.card : ℝ) * A := by simp [mul_assoc]
  calc
    _ ≤ ∑ a ∈ S, ‖∑ b ∈ T, ∑ c ∈ U, ∑ d ∈ V, f a b c d‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, (T.card : ℝ) * (U.card : ℝ) * (V.card : ℝ) * A :=
      Finset.sum_le_sum fun a ha => hT a ha
    _ = (S.card : ℝ) * (T.card : ℝ) * (U.card : ℝ) * (V.card : ℝ) * A := by
      simp [mul_assoc]



end ArtinPrimitiveRoots.Proofs.qs_c_p
