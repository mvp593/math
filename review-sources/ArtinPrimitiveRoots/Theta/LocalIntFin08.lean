import ArtinPrimitiveRoots.Theta.LocalIntFin07

open MeasureTheory Filter
open Topology

set_option autoImplicit false

open NumberField IsDedekindDomain
open ArtinPrimitiveRoots.Proofs.th_jacquet_p
open scoped Classical Valued

noncomputable section

namespace ArtinPrimitiveRoots.A1.Theta

open ArtinPrimitiveRoots.A1

variable {F : Type} [Field F] [NumberField F]

/-! ## P-LOCAL-INT -/

open MeasureTheory Filter

section LocalInt

variable {D : FieldData F} {H : HilbertData F} {v : FinPlace F}

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]

theorem localIntAux_setIntegral_eq_integral_of_zero_off {X E : Type} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} {s : Set X}
    (hs : MeasurableSet s) (f : X → E) (hzero : ∀ x, x ∉ s → f x = 0) :
    ∫ x in s, f x ∂μ = ∫ x, f x ∂μ := by
  rw [← integral_indicator hs]
  apply integral_congr_ae
  filter_upwards [] with x
  by_cases hx : x ∈ s
  · simp [hx]
  · simp [hx, hzero x hx]

theorem localIntAux_indicator_locallyConstant {X E : Type} [TopologicalSpace X] [Zero E]
    (s : Set X) (hsOpen : IsOpen s) (hsClosed : IsClosed s) (f : X → E)
    (hf : IsLocallyConstant f) : IsLocallyConstant (s.indicator f) := by
  apply (IsLocallyConstant.iff_exists_open (s.indicator f)).mpr
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨t, htOpen, hxt, hconst⟩ := hf.exists_open x
    refine ⟨s ∩ t, hsOpen.inter htOpen, ⟨hx, hxt⟩, ?_⟩
    intro y hy
    rcases hy with ⟨hys, hyt⟩
    rw [Set.indicator_of_mem hys, Set.indicator_of_mem hx, hconst y hyt]
  · refine ⟨sᶜ, hsClosed.isOpen_compl, hx, ?_⟩
    intro y hy
    rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hx]

theorem localIntAux_indicator_hasCompactSupport {X E : Type} [TopologicalSpace X] [R1Space X] [Zero E]
    {s : Set X} (hs : IsCompact s) (f : X → E) : HasCompactSupport (s.indicator f) := by
  apply HasCompactSupport.of_support_subset_isCompact hs
  apply Function.support_subset_iff'.mpr
  intro x hx
  simp [hx]

theorem localIntAux_locallyConstant_finset_sum {ι X E : Type} [TopologicalSpace X] [AddCommMonoid E]
    (s : Finset ι) (f : ι → X → E)
    (hf : ∀ i ∈ s, IsLocallyConstant (f i)) :
    IsLocallyConstant (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact IsLocallyConstant.const (X := X) (0 : E)
  | @insert a s ha ih =>
      have hfa : IsLocallyConstant (f a) := hf a (Finset.mem_insert_self a s)
      have hfs : ∀ i ∈ s, IsLocallyConstant (f i) := by
        intro i hi
        exact hf i (Finset.mem_insert_of_mem hi)
      have hsum : IsLocallyConstant (fun x => f a x + ∑ i ∈ s, f i x) :=
        hfa.comp₂ (ih hfs) (fun x y => x + y)
      simpa [Finset.sum_insert, ha] using hsum

theorem localIntAux_addCharIntegral_ball_orthogonal {V : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [CompleteSpace V] (A : AddCharData F) (μ : LocHaar v) (d k : ℕ)
    (htriv : ∀ z ∈ ball v (-(d : ℤ)), A.ψ v z = 1)
    (hbad : ∃ b, b ∈ ball v (-((d : ℤ) + 1)) ∧ A.ψ v b ≠ 1)
    (z : v.adicCompletion F) (x : V) :
    ∫ t in ball v (-((k + d : ℕ) : ℤ)), A.ψ v (z * t) • x ∂μ.μ =
      if z ∈ ball v (k : ℤ) then
        (((μ.μ (ball v (-((k + d : ℕ) : ℤ)))).toReal : ℝ) : ℂ) • x else 0 := by
  classical
  let K := v.adicCompletion F
  let B := ball v (-((k + d : ℕ) : ℤ))
  let vol : ℝ := (μ.μ B).toReal
  letI : ProperSpace K := localIntAux_adicCompletion_properSpace v
  have hBcompact : IsCompact B := by
    simpa [B] using localIntAux_ball_isCompact v (-((k + d : ℕ) : ℤ))
  have hBopen : IsOpen B := by
    exact v.isOpen_setOf_valued_le (K := F) WithZero.exp_ne_zero
  have hBfinite : μ.μ B < ⊤ := hBcompact.measure_lt_top
  have hBne : 0 < μ.μ B := hBopen.measure_pos μ.μ ⟨0, by simp [B, ball]⟩
  have hvolpos : 0 < vol := by
    dsimp [vol]
    exact ENNReal.toReal_pos hBne.ne' (ne_of_lt hBfinite)
  have hconst (w : V) : ∫ t in B, w ∂μ.μ = (vol : ℂ) • w := by
    rw [setIntegral_const]
    dsimp [vol, Measure.real]
  by_cases hz : z ∈ ball v (k : ℤ)
  · have htrivProd : ∀ t ∈ B, A.ψ v (z * t) = 1 := by
      intro t ht
      have hzval : Valued.v z ≤ WithZero.exp (-(k : ℤ)) := by
        change z ∈ ball v (k : ℤ) at hz
        simp only [ball] at hz
        change Valued.v z ≤ WithZero.exp (-(k : ℤ)) at hz
        exact hz
      have htval : Valued.v t ≤ WithZero.exp ((k + d : ℕ) : ℤ) := by
        change t ∈ ball v (-((k + d : ℕ) : ℤ)) at ht
        simp only [ball, Int.neg_neg] at ht
        change Valued.v t ≤ WithZero.exp ((k + d : ℕ) : ℤ) at ht
        exact ht
      have hprod : Valued.v (z * t) ≤ WithZero.exp (d : ℤ) := by
        calc
          Valued.v (z * t) = Valued.v z * Valued.v t := map_mul _ _ _
          _ ≤ WithZero.exp (-(k : ℤ)) * WithZero.exp ((k + d : ℕ) : ℤ) :=
            mul_le_mul' hzval htval
          _ = WithZero.exp (d : ℤ) := by
            rw [← WithZero.exp_add]
            congr 1
            omega
      apply htriv (z * t)
      change Valued.v (z * t) ≤ WithZero.exp (-(-(d : ℤ)))
      simpa only [Int.neg_neg] using hprod
    calc
      ∫ t in B, A.ψ v (z * t) • x ∂μ.μ = ∫ t in B, x ∂μ.μ := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem hBopen.measurableSet] with t ht
        rw [htrivProd t ht]
        simp
      _ = (vol : ℂ) • x := hconst x
      _ = if z ∈ ball v (k : ℤ) then (vol : ℂ) • x else 0 := by simp [hz]
  · obtain ⟨b₀, hb₀, hψb₀⟩ := hbad
    have hz0 : z ≠ 0 := by
      intro hz0
      apply hz
      simp [hz0, ball]
    have hvz : Valued.v z ≠ 0 := by simpa [hz0]
    lift Valued.v z to ℤ using hvz with n hn
    have hnLower : -(k : ℤ) + 1 ≤ n := by
      have hnot : ¬ WithZero.exp n ≤ WithZero.exp (-(k : ℤ)) := by
        intro hle
        apply hz
        change Valued.v z ≤ WithZero.exp (-(k : ℤ))
        rw [← hn]
        exact hle
      have hlt : -(k : ℤ) < n := by
        have h := hnot
        simp only [WithZero.exp_le_exp] at h
        omega
      omega
    let b := b₀ / z
    have hbval₀ : Valued.v b₀ ≤ WithZero.exp ((d : ℤ) + 1) := by
      change b₀ ∈ ball v (-((d : ℤ) + 1)) at hb₀
      simp only [ball, Int.neg_neg] at hb₀
      change Valued.v b₀ ≤ WithZero.exp ((d : ℤ) + 1)
      exact hb₀
    have hbval : Valued.v b ≤ WithZero.exp ((k + d : ℕ) : ℤ) := by
      have hlow : WithZero.exp (-(k : ℤ) + 1) ≤ Valued.v z := by
        rw [← hn]
        exact WithZero.exp_le_exp.mpr hnLower
      have hdenpos : 0 < Valued.v z := by
        rw [← hn]
        exact WithZero.exp_pos
      have hupper : WithZero.exp ((d : ℤ) + 1) ≤
          WithZero.exp ((k + d : ℕ) : ℤ) * Valued.v z := by
        calc
          WithZero.exp ((d : ℤ) + 1) =
              WithZero.exp ((k + d : ℕ) : ℤ) * WithZero.exp (-(k : ℤ) + 1) := by
                rw [← WithZero.exp_add]
                congr 1
                omega
          _ ≤ WithZero.exp ((k + d : ℕ) : ℤ) * Valued.v z := by gcongr
      dsimp [b]
      rw [map_div₀]
      exact (div_le_iff₀ hdenpos).2 (hbval₀.trans hupper)
    have hbB : b ∈ B := by
      change b ∈ ball v (-((k + d : ℕ) : ℤ))
      simp only [B, ball, Int.neg_neg]
      change Valued.v b ≤ WithZero.exp ((k + d : ℕ) : ℤ)
      exact hbval
    have hzb : z * b = b₀ := by
      dsimp [b]
      field_simp [hz0]
    have hψzb : A.ψ v (z * b) ≠ 1 := by simpa [hzb] using hψb₀
    let I : V := ∫ t in B, A.ψ v (z * t) • x ∂μ.μ
    have htrans := localIntAux_integral_comp_addLeft_ball μ (k + d) b hbB
      (fun t => A.ψ v (z * t) • x)
    have hpoint (t : K) : A.ψ v (z * (b + t)) • x =
        A.ψ v (z * b) • (A.ψ v (z * t) • x) := by
      rw [mul_add, AddChar.map_add_eq_mul]
      simp [smul_smul]
    have hfix : I = A.ψ v (z * b) • I := by
      dsimp [I]
      calc
        ∫ t in B, A.ψ v (z * t) • x ∂μ.μ =
            ∫ t in B, A.ψ v (z * (b + t)) • x ∂μ.μ := htrans.symm
        _ = ∫ t in B, A.ψ v (z * b) • (A.ψ v (z * t) • x) ∂μ.μ := by
          apply integral_congr_ae
          filter_upwards [] with t
          exact hpoint t
        _ = A.ψ v (z * b) • ∫ t in B, A.ψ v (z * t) • x ∂μ.μ := by
          rw [integral_smul]
    have hmul : (1 - A.ψ v (z * b)) • I = 0 := by
      calc
        (1 - A.ψ v (z * b)) • I = I - A.ψ v (z * b) • I := by
          rw [sub_smul, one_smul]
        _ = 0 := by rw [← hfix]; simp
    have hcoef : 1 - A.ψ v (z * b) ≠ 0 := sub_ne_zero.mpr (Ne.symm hψzb)
    have hI : I = 0 := (smul_eq_zero.mp hmul).resolve_left hcoef
    simp only [if_neg hz]
    change I = 0
    exact hI


end LocalInt

end ArtinPrimitiveRoots.A1.Theta
