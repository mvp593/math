/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib

namespace Quartic

/-- The monic quintic for the five contact squares, in elementary-symmetric
coordinates. -/
def contactP5 (e₁ e₂ e₃ e₄ e₅ r : ℚ) : ℚ :=
  r ^ 5 - e₁ * r ^ 4 + e₂ * r ^ 3 - e₃ * r ^ 2 + e₄ * r - e₅

/-- Exact elementary-symmetric coefficients for the five contact squares
`(1 - θ)^2`, with `θ ∈ {0, -1/2, -1, 1/2399, -32/407}`. -/
def sourceContactE₁ : ℚ := 35893742479489 / 3813373161796
def sourceContactE₂ : ℚ := 61188020656959 / 1906686580898
def sourceContactE₃ : ℚ := 192222345736537 / 3813373161796
def sourceContactE₄ : ℚ := 35455680918634 / 953343290449
def sourceContactE₅ : ℚ := 82429855236 / 7878870169

def sourceContactP5 (r : ℚ) : ℚ :=
  (r - 1) * (r - 9 / 4) * (r - 4) *
    (r - (2398 / 2399) ^ 2) * (r - (439 / 407) ^ 2)

def sourceContactF2 (t : ℚ) : ℚ :=
  t * (t - 2) * (t + 1 / 2) * (t - 5 / 2) *
    (t + 1) * (t - 3) * (t - 1 / 2399) * (t - 4797 / 2399) *
    (t + 32 / 407) * (t - 846 / 407)

theorem sourceContactP5_factorization (r : ℚ) :
    contactP5 sourceContactE₁ sourceContactE₂ sourceContactE₃
      sourceContactE₄ sourceContactE₅ r = sourceContactP5 r := by
  norm_num [contactP5, sourceContactP5, sourceContactE₁, sourceContactE₂,
    sourceContactE₃, sourceContactE₄, sourceContactE₅]; ring

theorem sourceContactP5_pullback (t : ℚ) :
    sourceContactP5 ((t - 1) ^ 2) = sourceContactF2 t := by
  norm_num [sourceContactP5, sourceContactF2]; ring

theorem sourceContactF2_one :
    sourceContactF2 1 = -(82429855236 / 7878870169 : ℚ) := by
  norm_num [sourceContactF2]

theorem sourceContactF2_one_ne_zero : sourceContactF2 1 ≠ 0 := by
  rw [sourceContactF2_one]
  norm_num

theorem sourceContactE₅_ne_zero : sourceContactE₅ ≠ 0 := by
  norm_num [sourceContactE₅]

/-- The detector coordinate `q`, as opposed to the normalized weight `1/(1+q)`. -/
def sourceContactQuotientAt (t : ℚ) : ℚ :=
  (t - 1) ^ 10 / sourceContactF2 t - 1

theorem sourceContactWeight_one : sourceContactQuotientAt 1 = -1 := by
  norm_num [sourceContactQuotientAt, sourceContactF2]

theorem sourceContactWeight_clearing (t : ℚ)
    (hF : sourceContactF2 t ≠ 0) :
    (1 + sourceContactQuotientAt t) * sourceContactP5 ((t - 1) ^ 2) =
      ((t - 1) ^ 2) ^ 5 := by
  rw [sourceContactP5_pullback]
  unfold sourceContactQuotientAt
  field_simp [hF]; ring

theorem sourceContactP5_eq_zero_iff (r : ℚ) :
    sourceContactP5 r = 0 ↔
      r = 1 ∨ r = 9 / 4 ∨ r = 4 ∨
        r = (2398 / 2399) ^ 2 ∨ r = (439 / 407) ^ 2 := by
  simp [sourceContactP5, sub_eq_zero]; tauto

/-- The four scalar contact-circuit equations, together with the inverse-weight
relation and the square-coordinate relation. -/
def ContactCircuit (e₁ e₂ e₃ e₄ e₅ δ q s₁ r r₂ v : ℚ) : Prop :=
  r = δ ^ 2 ∧
  q * s₁ = 1 ∧
  r₂ = r ^ 2 ∧
  v = r * r₂ - e₁ * (1 + s₁) * r₂ + e₂ * (1 + s₁) * r ∧
  r₂ * v = (1 + s₁) * (e₃ * r₂ - e₄ * r + e₅)

theorem contactCircuit_algebraIdentity
    (e₁ e₂ e₃ e₄ e₅ s₁ r r₂ v : ℚ)
    (hr₂ : r₂ = r ^ 2)
    (hv : v = r * r₂ - e₁ * (1 + s₁) * r₂ + e₂ * (1 + s₁) * r) :
    r ^ 5 - (1 + s₁) * (r ^ 5 - contactP5 e₁ e₂ e₃ e₄ e₅ r) =
      r₂ * v - (1 + s₁) * (e₃ * r₂ - e₄ * r + e₅) := by
  rw [hr₂, hv, hr₂]
  dsimp [contactP5]
  ring

theorem contactCircuit_baseIdentity
    (e₁ e₂ e₃ e₄ e₅ s₁ r r₂ v : ℚ)
    (hr₂ : r₂ = r ^ 2)
    (hv : v = r * r₂ - e₁ * (1 + s₁) * r₂ + e₂ * (1 + s₁) * r)
    (hlast : r₂ * v = (1 + s₁) * (e₃ * r₂ - e₄ * r + e₅)) :
    r ^ 5 - (1 + s₁) * (r ^ 5 - contactP5 e₁ e₂ e₃ e₄ e₅ r) = 0 := by
  calc
    _ = r₂ * v - (1 + s₁) * (e₃ * r₂ - e₄ * r + e₅) :=
      contactCircuit_algebraIdentity e₁ e₂ e₃ e₄ e₅ s₁ r r₂ v hr₂ hv
    _ = 0 := by rw [hlast]; ring

theorem contactCircuit_clearing
    (e₁ e₂ e₃ e₄ e₅ q s₁ r r₂ v : ℚ)
    (hqs : q * s₁ = 1)
    (hr₂ : r₂ = r ^ 2)
    (hv : v = r * r₂ - e₁ * (1 + s₁) * r₂ + e₂ * (1 + s₁) * r)
    (hlast : r₂ * v = (1 + s₁) * (e₃ * r₂ - e₄ * r + e₅)) :
    (1 + q) * contactP5 e₁ e₂ e₃ e₄ e₅ r = r ^ 5 := by
  have hbase := contactCircuit_baseIdentity e₁ e₂ e₃ e₄ e₅ s₁ r r₂ v hr₂ hv hlast
  linear_combination q * hbase +
    (r ^ 5 - contactP5 e₁ e₂ e₃ e₄ e₅ r) * hqs

theorem contactCircuit_polynomial_ne_zero
    (e₁ e₂ e₃ e₄ e₅ q s₁ r r₂ v : ℚ) (he₅ : e₅ ≠ 0)
    (hqs : q * s₁ = 1)
    (hr₂ : r₂ = r ^ 2)
    (hv : v = r * r₂ - e₁ * (1 + s₁) * r₂ + e₂ * (1 + s₁) * r)
    (hlast : r₂ * v = (1 + s₁) * (e₃ * r₂ - e₄ * r + e₅)) :
    contactP5 e₁ e₂ e₃ e₄ e₅ r ≠ 0 := by
  intro hP
  have hclear := contactCircuit_clearing e₁ e₂ e₃ e₄ e₅ q s₁ r r₂ v hqs hr₂ hv hlast
  have hr5 : r ^ 5 = 0 := by simpa [hP] using hclear.symm
  have hr : r = 0 := (pow_eq_zero_iff (by norm_num : (5 : ℕ) ≠ 0)).mp hr5
  subst r
  simp [contactP5] at hP
  exact he₅ hP

theorem sourceContactCircuit_avoids_contacts
    (q s₁ r r₂ v : ℚ)
    (hqs : q * s₁ = 1)
    (hr₂ : r₂ = r ^ 2)
    (hv : v = r * r₂ - sourceContactE₁ * (1 + s₁) * r₂ +
      sourceContactE₂ * (1 + s₁) * r)
    (hlast : r₂ * v = (1 + s₁) *
      (sourceContactE₃ * r₂ - sourceContactE₄ * r + sourceContactE₅)) :
    r ≠ 1 ∧ r ≠ 9 / 4 ∧ r ≠ 4 ∧
      r ≠ (2398 / 2399) ^ 2 ∧ r ≠ (439 / 407) ^ 2 := by
  have hP : sourceContactP5 r ≠ 0 := by
    rw [← sourceContactP5_factorization]
    exact contactCircuit_polynomial_ne_zero sourceContactE₁ sourceContactE₂
      sourceContactE₃ sourceContactE₄ sourceContactE₅ q s₁ r r₂ v
      sourceContactE₅_ne_zero hqs hr₂ hv hlast
  have hroots : ¬ (r = 1 ∨ r = 9 / 4 ∨ r = 4 ∨
      r = (2398 / 2399) ^ 2 ∨ r = (439 / 407) ^ 2) := by
    intro h
    exact hP ((sourceContactP5_eq_zero_iff r).2 h)
  exact ⟨by intro h; exact hroots (Or.inl h),
    by intro h; exact hroots (Or.inr (Or.inl h)),
    by intro h; exact hroots (Or.inr (Or.inr (Or.inl h))),
    by intro h; exact hroots (Or.inr (Or.inr (Or.inr (Or.inl h)))),
    by intro h; exact hroots (Or.inr (Or.inr (Or.inr (Or.inr h))))⟩

theorem contactCircuit_extension_unique
    (e₁ e₂ e₃ e₄ e₅ δ q s₁ r : ℚ)
    (hδ : r = δ ^ 2) (hqs : q * s₁ = 1)
    (hclear : (1 + q) * contactP5 e₁ e₂ e₃ e₄ e₅ r = r ^ 5) :
    ∃ r₂ v, ContactCircuit e₁ e₂ e₃ e₄ e₅ δ q s₁ r r₂ v ∧
      ∀ r₂' v', ContactCircuit e₁ e₂ e₃ e₄ e₅ δ q s₁ r r₂' v' →
        r₂' = r₂ ∧ v' = v := by
  let v := r * r ^ 2 - e₁ * (1 + s₁) * r ^ 2 + e₂ * (1 + s₁) * r
  have hbase : r ^ 5 - (1 + s₁) * (r ^ 5 - contactP5 e₁ e₂ e₃ e₄ e₅ r) = 0 := by
    linear_combination -s₁ * hclear.symm -
      contactP5 e₁ e₂ e₃ e₄ e₅ r * hqs
  have hlast : (r ^ 2) * v =
      (1 + s₁) * (e₃ * r ^ 2 - e₄ * r + e₅) := by
    have hid := contactCircuit_algebraIdentity e₁ e₂ e₃ e₄ e₅ s₁ r (r ^ 2) v
      rfl rfl
    linear_combination hbase - hid
  refine ⟨r ^ 2, v, ?_, ?_⟩
  · exact ⟨hδ, hqs, rfl, rfl, hlast⟩
  · intro r₂' v' h'
    rcases h' with ⟨_, _, hr₂', hv', _⟩
    refine ⟨hr₂', ?_⟩
    simpa [v, hr₂'] using hv'

theorem contactCircuit_zero_stratum
    (e₁ e₂ e₃ e₄ e₅ q s₁ r r₂ v : ℚ) (he₅ : e₅ ≠ 0)
    (hr : r = 0)
    (hqs : q * s₁ = 1)
    (hr₂ : r₂ = r ^ 2)
    (hv : v = r * r₂ - e₁ * (1 + s₁) * r₂ + e₂ * (1 + s₁) * r)
    (hlast : r₂ * v = (1 + s₁) * (e₃ * r₂ - e₄ * r + e₅)) :
    q = -1 ∧ s₁ = -1 ∧ r₂ = 0 ∧ v = 0 := by
  have hbase := contactCircuit_baseIdentity e₁ e₂ e₃ e₄ e₅ s₁ r r₂ v hr₂ hv hlast
  rw [hr] at hbase
  have hprod : (1 + s₁) * e₅ = 0 := by
    dsimp [contactP5] at hbase
    nlinarith
  have hfactor : 1 + s₁ = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exact h
    · exact (he₅ h).elim
  have hs₁ : s₁ = -1 := by linarith
  have hq : q = -1 := by rw [hs₁] at hqs; nlinarith
  have hr₂zero : r₂ = 0 := by rw [hr] at hr₂; simpa using hr₂
  have hvzero : v = 0 := by
    rw [hr, hr₂zero] at hv
    simpa using hv
  exact ⟨hq, hs₁, hr₂zero, hvzero⟩

theorem contactCircuit_zero_iff
    (e₁ e₂ e₃ e₄ e₅ δ q s₁ r r₂ v : ℚ) (he₅ : e₅ ≠ 0) :
    (ContactCircuit e₁ e₂ e₃ e₄ e₅ δ q s₁ r r₂ v ∧ r = 0) ↔
      q = -1 ∧ s₁ = -1 ∧ r = 0 ∧ r₂ = 0 ∧ v = 0 ∧ δ = 0 := by
  constructor
  · rintro ⟨hc, hr⟩
    rcases hc with ⟨hδ, hqs, hr₂, hv, hlast⟩
    rcases contactCircuit_zero_stratum e₁ e₂ e₃ e₄ e₅ q s₁ r r₂ v
      he₅ hr hqs hr₂ hv hlast with ⟨hq, hs₁, hr₂zero, hvzero⟩
    have hδsq : δ ^ 2 = 0 := by rw [← hδ, hr]
    have hδzero : δ = 0 := (sq_eq_zero_iff).mp hδsq
    exact ⟨hq, hs₁, hr, hr₂zero, hvzero, hδzero⟩
  · rintro ⟨hq, hs₁, hr, hr₂, hv, hδ⟩
    refine ⟨?_, hr⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hδ, hr]
      norm_num
    · rw [hq, hs₁]
      norm_num
    · rw [hr]
      simpa using hr₂
    · rw [hr, hr₂, hs₁]
      simpa using hv
    · rw [hr₂, hv, hs₁]
      norm_num

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
