import ArtinPrimitiveRoots.Proofs.qs_c_p.C3HelpersPart002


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

/-- The C2u pair estimate for a coefficient independent of the product of column norms. -/
theorem qs_c3_pair_bound_C2u {K : Type} [Field K] [NumberField K]
    {m : ClassFieldTheory.RayClassModulus K} {qS : Ideal (𝓞 K)}
    (F : QSFamily m qS) (hrf : ∀ g h, F.rayFactor g h = 1)
    (η : ℝ) (hη : 0 < η)
    (n B D₁ D₂ : ℝ) (p₁ p₂ : Ideal (𝓞 K) → Prop)
    [DecidablePred p₁] [DecidablePred p₂]
    (cols rows : Finset (Ideal (𝓞 K))) (z ρ : Ideal (𝓞 K) → ℂ)
    (w : ℝ → ℝ → ℂ) (R : ℝ)
    (hn : 1 ≤ n) (hB : 1 ≤ B) (hD₁ : 1 ≤ D₁) (hD₂ : 1 ≤ D₂)
    (hp₁ : ∀ e, p₁ e → D₁ ≤ qsN e ∧ qsN e ≤ 2 * D₁)
    (hp₂ : ∀ e, p₂ e → D₂ ≤ qsN e ∧ qsN e ≤ 2 * D₂)
    (hcols : ∀ c ∈ cols, QSAdm m qS c ∧ qsN c ≤ 2 * n)
    (hrows : ∀ a ∈ rows, QSAdm m qS a ∧ qsN a ≤ 2 * B)
    (hρ : ∀ a, ‖ρ a‖ ≤ 1) (_hR : 0 ≤ R)
    (hw : ∀ y u, ‖w y u‖ ≤ R) :
    ∃ C : ℝ, 0 < C ∧
      ‖qsPairSum cols z (fun c d =>
        ∑ e₁ ∈ (qsDivisors c).filter p₁,
          ∑ e₂ ∈ (qsDivisors d).filter p₂,
            (qsMu (e₁ * e₂) : ℂ) *
              ∑ a ∈ rows, ρ a * (F.character c).idealValue a *
                (F.character d).idealValue a * w (qsN a) (qsN (e₁ * e₂)))‖ ≤
        C * (n * B) ^ η * R * Real.sqrt (D₁ * D₂) *
          Real.sqrt (qsNorm F (2 * B) (2 * n / D₁) * qsNorm F (2 * B) (2 * n / D₂)) *
            ∑ c ∈ cols, ‖z c‖ ^ 2 := by
  obtain ⟨C₂, hC₂, hbound⟩ := qs_divisor_pair_cauchy_C2u F hrf η hη
  refine ⟨C₂, hC₂, ?_⟩
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.Measure.dirac (0 : ℝ)
  let φ : ℝ → ℝ → ℝ → ℂ := fun y u _ => w y u
  let Φ : ℝ → ℝ → ℝ → ℂ := fun y u _ => w y u
  let gmaj : ℝ → ℝ := fun _ => R
  letI : MeasureTheory.IsFiniteMeasure μ := by dsimp [μ]; infer_instance
  have hΦ : ∀ y u x : ℝ,
      Φ y u x = ∫ t, ((x : ℂ) ^ ((t : ℂ) * Complex.I)) * φ y u t ∂μ := by
    intro y u x
    simp [Φ, φ, μ]
  have hgm : MeasureTheory.Integrable gmaj μ := by simp [gmaj, μ]
  have hφ : ∀ y u t, ‖φ y u t‖ ≤ gmaj t := by
    intro y u t
    exact hw y u
  have hmass : ∫ t, gmaj t ∂μ ≤ R := by simp [gmaj, μ]
  exact hbound n B D₁ D₂ R p₁ p₂ cols rows z ρ μ φ Φ gmaj hn hB hD₁ hD₂
    hp₁ hp₂ hcols hrows hρ hΦ hgm hφ hmass

/-- Partition a finite set of positive integer sizes into norm dyads `[2^k,2^(k+1))`. -/
theorem qs_c3_shell_sum {α M : Type*} [AddCommMonoid M]
    (S : Finset α) (size : α → ℕ) (X : ℕ)
    (hsize : ∀ a ∈ S, 1 ≤ size a ∧ size a ≤ X) (f : α → M) :
    (∑ a ∈ S, f a) =
      ∑ k ∈ Finset.range (Nat.log 2 X + 1),
        ∑ a ∈ S.filter (fun a =>
          (2 ^ k : ℝ) ≤ (size a : ℝ) ∧ (size a : ℝ) < 2 ^ (k + 1)), f a := by
  classical
  let L : ℕ := Nat.log 2 X + 1
  let T : Finset (ℕ × α) :=
    ((Finset.range L) ×ˢ S).filter (fun p =>
      (2 ^ p.1 : ℝ) ≤ (size p.2 : ℝ) ∧ (size p.2 : ℝ) < 2 ^ (p.1 + 1))
  let i : (a : α) → a ∈ S → ℕ × α := fun a _ => (Nat.log 2 (size a), a)
  let j : (p : ℕ × α) → p ∈ T → α := fun p _ => p.2
  have hi : ∀ a ha, i a ha ∈ T := by
    intro a ha
    have hpos : size a ≠ 0 := by
      have := hsize a ha
      omega
    have hpowLo := Nat.pow_log_le_self 2 hpos
    have hpowHi := Nat.lt_pow_succ_log_self (Nat.one_lt_two) (size a)
    have hlogX : Nat.log 2 (size a) < L := by
      dsimp [L]
      exact Nat.lt_succ_of_le (Nat.log_mono_right (hsize a ha).2)
    simp only [T, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨hlogX, ha⟩, ?_⟩
    constructor
    · exact_mod_cast hpowLo
    · exact_mod_cast hpowHi
  have hj : ∀ p hp, j p hp ∈ S := by
    intro p hp
    have hp' : p ∈ (Finset.range L ×ˢ S).filter (fun p =>
        (2 ^ p.1 : ℝ) ≤ (size p.2 : ℝ) ∧ (size p.2 : ℝ) < 2 ^ (p.1 + 1)) := by
      simpa [T] using hp
    exact (Finset.mem_product.mp (Finset.mem_filter.mp hp').1).2
  have hleft : ∀ a ha, j (i a ha) (hi a ha) = a := by
    intro a ha
    rfl
  have hright : ∀ p hp, i (j p hp) (hj p hp) = p := by
    intro p hp
    have hp' := Finset.mem_filter.mp (show p ∈ (Finset.range L ×ˢ S).filter (fun p =>
      (2 ^ p.1 : ℝ) ≤ (size p.2 : ℝ) ∧ (size p.2 : ℝ) < 2 ^ (p.1 + 1)) by
      simpa [T] using hp)
    rcases Finset.mem_product.mp hp'.1 with ⟨_, hpa⟩
    have hpos : size p.2 ≠ 0 := by
      have := hsize p.2 hpa
      omega
    have hlog : Nat.log 2 (size p.2) = p.1 := by
      apply Nat.log_eq_of_pow_le_of_lt_pow
      · exact_mod_cast hp'.2.1
      · exact_mod_cast hp'.2.2
    apply Prod.ext
    · exact hlog
    · rfl
  have hsum : (∑ a ∈ S, f a) = ∑ p ∈ T, f p.2 := by
    apply Finset.sum_bij' i j hi hj hleft hright
    intro a ha
    rfl
  rw [hsum]
  simp [T, L, Finset.sum_product, Finset.sum_filter]

/-- Simultaneous dyad partition for a finite double sum. -/
theorem qs_c3_shell_sum₂ {α β M : Type*} [AddCommMonoid M]
    (S : Finset α) (sizeS : α → ℕ) (XS : ℕ)
    (hsizeS : ∀ a ∈ S, 1 ≤ sizeS a ∧ sizeS a ≤ XS)
    (T : Finset β) (sizeT : β → ℕ) (XT : ℕ)
    (hsizeT : ∀ b ∈ T, 1 ≤ sizeT b ∧ sizeT b ≤ XT)
    (f : α → β → M) :
    (∑ a ∈ S, ∑ b ∈ T, f a b) =
      ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
        ∑ l ∈ Finset.range (Nat.log 2 XT + 1),
          ∑ a ∈ S.filter (fun a =>
            (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
            ∑ b ∈ T.filter (fun b =>
              (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)), f a b := by
  classical
  calc
    _ = ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
          ∑ a ∈ S.filter (fun a =>
            (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
            ∑ b ∈ T, f a b :=
      qs_c3_shell_sum S sizeS XS hsizeS (fun a => ∑ b ∈ T, f a b)
    _ = ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
          ∑ a ∈ S.filter (fun a =>
            (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
            ∑ l ∈ Finset.range (Nat.log 2 XT + 1),
              ∑ b ∈ T.filter (fun b =>
                (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)), f a b := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro a ha
      exact qs_c3_shell_sum T sizeT XT hsizeT (fun b => f a b)
    _ = ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
          ∑ l ∈ Finset.range (Nat.log 2 XT + 1),
            ∑ a ∈ S.filter (fun a =>
              (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
              ∑ b ∈ T.filter (fun b =>
                (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)), f a b := by
      apply Finset.sum_congr rfl
      intro k hk
      rw [Finset.sum_comm]

/-- Simultaneous dyad partition for a finite triple sum, with the two divisor sums
outside the row sum. -/
theorem qs_c3_shell_sum₃ {α β γ M : Type*} [AddCommMonoid M]
    (S : Finset α) (sizeS : α → ℕ) (XS : ℕ)
    (hsizeS : ∀ a ∈ S, 1 ≤ sizeS a ∧ sizeS a ≤ XS)
    (T : Finset β) (sizeT : β → ℕ) (XT : ℕ)
    (hsizeT : ∀ b ∈ T, 1 ≤ sizeT b ∧ sizeT b ≤ XT)
    (U : Finset γ) (sizeU : γ → ℕ) (XU : ℕ)
    (hsizeU : ∀ c ∈ U, 1 ≤ sizeU c ∧ sizeU c ≤ XU)
    (f : α → β → γ → M) :
    (∑ a ∈ S, ∑ b ∈ T, ∑ c ∈ U, f a b c) =
      ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
        ∑ l ∈ Finset.range (Nat.log 2 XT + 1),
          ∑ r ∈ Finset.range (Nat.log 2 XU + 1),
            ∑ b ∈ T.filter (fun b =>
              (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
              ∑ c ∈ U.filter (fun c =>
                (2 ^ r : ℝ) ≤ (sizeU c : ℝ) ∧ (sizeU c : ℝ) < 2 ^ (r + 1)),
                ∑ a ∈ S.filter (fun a =>
                  (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)), f a b c := by
  classical
  calc
    _ = ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
          ∑ l ∈ Finset.range (Nat.log 2 XT + 1),
            ∑ a ∈ S.filter (fun a =>
              (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
              ∑ b ∈ T.filter (fun b =>
                (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
                ∑ c ∈ U, f a b c :=
      qs_c3_shell_sum₂ S sizeS XS hsizeS T sizeT XT hsizeT
        (fun a b => ∑ c ∈ U, f a b c)
    _ = ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
          ∑ l ∈ Finset.range (Nat.log 2 XT + 1),
            ∑ a ∈ S.filter (fun a =>
              (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
              ∑ b ∈ T.filter (fun b =>
                (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
                ∑ r ∈ Finset.range (Nat.log 2 XU + 1),
                  ∑ c ∈ U.filter (fun c =>
                    (2 ^ r : ℝ) ≤ (sizeU c : ℝ) ∧ (sizeU c : ℝ) < 2 ^ (r + 1)),
                    f a b c := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      exact qs_c3_shell_sum U sizeU XU hsizeU (fun c => f a b c)
    _ = ∑ k ∈ Finset.range (Nat.log 2 XS + 1),
          ∑ l ∈ Finset.range (Nat.log 2 XT + 1),
            ∑ r ∈ Finset.range (Nat.log 2 XU + 1),
              ∑ b ∈ T.filter (fun b =>
                (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
                ∑ c ∈ U.filter (fun c =>
                  (2 ^ r : ℝ) ≤ (sizeU c : ℝ) ∧ (sizeU c : ℝ) < 2 ^ (r + 1)),
                  ∑ a ∈ S.filter (fun a =>
                    (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)), f a b c := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      calc
        _ = ∑ a ∈ S.filter (fun a =>
              (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
                ∑ r ∈ Finset.range (Nat.log 2 XU + 1),
                  ∑ b ∈ T.filter (fun b =>
                    (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
                    ∑ c ∈ U.filter (fun c =>
                      (2 ^ r : ℝ) ≤ (sizeU c : ℝ) ∧ (sizeU c : ℝ) < 2 ^ (r + 1)), f a b c := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
        _ = ∑ r ∈ Finset.range (Nat.log 2 XU + 1),
              ∑ a ∈ S.filter (fun a =>
                (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
                ∑ b ∈ T.filter (fun b =>
                  (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
                  ∑ c ∈ U.filter (fun c =>
                    (2 ^ r : ℝ) ≤ (sizeU c : ℝ) ∧ (sizeU c : ℝ) < 2 ^ (r + 1)), f a b c :=
            Finset.sum_comm
        _ = ∑ r ∈ Finset.range (Nat.log 2 XU + 1),
              ∑ b ∈ T.filter (fun b =>
                (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
                ∑ a ∈ S.filter (fun a =>
                  (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)),
                  ∑ c ∈ U.filter (fun c =>
                    (2 ^ r : ℝ) ≤ (sizeU c : ℝ) ∧ (sizeU c : ℝ) < 2 ^ (r + 1)), f a b c := by
            apply Finset.sum_congr rfl
            intro r hr
            rw [Finset.sum_comm]
        _ = ∑ r ∈ Finset.range (Nat.log 2 XU + 1),
              ∑ b ∈ T.filter (fun b =>
                (2 ^ l : ℝ) ≤ (sizeT b : ℝ) ∧ (sizeT b : ℝ) < 2 ^ (l + 1)),
                ∑ c ∈ U.filter (fun c =>
                  (2 ^ r : ℝ) ≤ (sizeU c : ℝ) ∧ (sizeU c : ℝ) < 2 ^ (r + 1)),
                  ∑ a ∈ S.filter (fun a =>
                    (2 ^ k : ℝ) ≤ (sizeS a : ℝ) ∧ (sizeS a : ℝ) < 2 ^ (k + 1)), f a b c := by
            apply Finset.sum_congr rfl
            intro r hr
            apply Finset.sum_congr rfl
            intro b hb
            rw [Finset.sum_comm]



end ArtinPrimitiveRoots.Proofs.qs_c_p
