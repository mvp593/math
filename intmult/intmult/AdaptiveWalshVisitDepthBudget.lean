/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitDescent
import AdaptiveWalshVisitSize

/-! # Depth budget for physical Walsh visits

Eventually in the address width `k`, every rose-path depth `h` with
`2 ^ h ≤ 4 * k + 4` (in particular `2 ^ h ≤ 2 * k + 2`) satisfies

  `W k ^ h ≤ 2 ^ (k / 2)`,

where `W k = walshBatchWidth k`.  The proof combines:

* the polynomial batch-width bound `W_le_poly`
  (`AdaptiveWalshVisitSize`): `W k ≤ 4 ^ 112 * (k + 1) ^ 112`;
* the dyadic/log-squared estimate `log² = o(k)` in the concrete form
  `896 * (Nat.clog 2 (k + 1) + 1) ^ 2 ≤ k` eventually: with
  `c = Nat.clog 2 (k + 1)` one has `2 ^ (c - 1) ≤ k`, and
  `896 * (c + 1) ^ 2 ≤ 2 ^ (c - 1)` for `c ≥ 21` by induction (doubling
  beats the quadratic factor once `c ≥ 3`).

Indeed `2 ^ h ≤ 4 * (k + 1) ≤ 2 ^ (c + 2)`, so `h ≤ c + 2`, and
`W k ≤ 2 ^ (224 + 112 * c)`, so `W k ^ h ≤ 2 ^ (h * (224 + 112 * c))`
with `2 * h * (224 + 112 * c) ≤ 896 * (c + 1) ^ 2 ≤ k`.

The budget is then connected to `VisitDescent.descends_count_ge`: for a
real root shape with `grow (A k) root.level ≤ 2 * k + 2` (resp.
`≤ 4 * k + 4`) and a rose descendant at depth `h ≤ root.level`, one has
`2 ^ h ≤ 2 ^ root.level ≤ grow (A k) root.level ≤ 2 * k + 2`, hence
eventually `W k ^ h ≤ 2 ^ (k / 2)` and `2 ^ (k / 2) ≤ count (A k) child`
whenever `2 ^ k ≤ count (A k) root`. -/

namespace AdaptiveTape.SharedExecution.VisitDepthBudget

open Filter
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical

noncomputable section

variable {k : ℕ}

/-- Exponential-dominates-quadratic at the explicit threshold `21`:
`896 * (c + 1) ^ 2 ≤ 2 ^ (c - 1)`.  The induction step uses
`(c + 2) ^ 2 ≤ 2 * (c + 1) ^ 2` for `c ≥ 21`. -/
theorem quad_le_two_pow_pred (c : ℕ) (hc : 21 ≤ c) :
    896 * (c + 1) ^ 2 ≤ 2 ^ (c - 1) := by
  induction c, hc using Nat.le_induction with
  | base => norm_num
  | succ c hc ih =>
    have hstep : (c + 2) ^ 2 ≤ 2 * (c + 1) ^ 2 := by nlinarith [hc]
    have hsucc : (c + 1 - 1) = c := by omega
    have hcc : (c - 1) + 1 = c := by omega
    calc 896 * ((c + 1) + 1) ^ 2 ≤ 896 * (2 * (c + 1) ^ 2) :=
          Nat.mul_le_mul_left 896 hstep
      _ = 2 * (896 * (c + 1) ^ 2) := by ring
      _ ≤ 2 * 2 ^ (c - 1) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ ((c + 1) - 1) := by
          have he : (c + 1) - 1 = (c - 1) + 1 := by omega
          rw [he, pow_succ]; ring

/-- **Log-squared is `o(k)`, concrete form:** eventually
`896 * (clog₂(k + 1) + 1) ^ 2 ≤ k`. -/
theorem clog_sq_eventually_le :
    ∀ᶠ k : ℕ in atTop, 896 * (Nat.clog 2 (k + 1) + 1) ^ 2 ≤ k := by
  filter_upwards [eventually_ge_atTop (2 ^ 20)] with k hk
  have hc21 : 21 ≤ Nat.clog 2 (k + 1) := by
    have h20 : 20 < Nat.clog 2 (k + 1) :=
      (Nat.lt_clog_iff_pow_lt (by norm_num)).2 (by omega)
    omega
  have hle2 : 2 ^ (Nat.clog 2 (k + 1) - 1) ≤ k := by
    have h := Nat.pow_pred_clog_lt_self (b := 2) (x := k + 1) (by norm_num) (by omega)
    rw [Nat.pred_eq_sub_one] at h
    omega
  exact (quad_le_two_pow_pred _ hc21).trans hle2

/-- Corollary in the bare `log² ≤ k` form. -/
theorem clog_sq_le_eventually :
    ∀ᶠ k : ℕ in atTop, (Nat.clog 2 (k + 1)) ^ 2 ≤ k := by
  filter_upwards [clog_sq_eventually_le] with k hk
  have hmono : (Nat.clog 2 (k + 1)) ^ 2 ≤ 896 * (Nat.clog 2 (k + 1) + 1) ^ 2 := by
    calc (Nat.clog 2 (k + 1)) ^ 2 ≤ (Nat.clog 2 (k + 1) + 1) ^ 2 :=
          Nat.pow_le_pow_left (by omega) 2
      _ ≤ 896 * (Nat.clog 2 (k + 1) + 1) ^ 2 := by
          nth_rewrite 1 [← one_mul ((Nat.clog 2 (k + 1) + 1) ^ 2)]
          exact Nat.mul_le_mul_right _ (by norm_num)
  exact hmono.trans hk

/-- Polynomial batch-width bound in dyadic form:
`W k ≤ 2 ^ (224 + 112 * Nat.clog 2 (k + 1))`, from `W_le_poly` and
`k + 1 ≤ 2 ^ clog₂(k + 1)`. -/
theorem W_le_two_pow_clog (k : ℕ) :
    W k ≤ 2 ^ (224 + 112 * Nat.clog 2 (k + 1)) := by
  have hk1 : k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) := Nat.le_pow_clog (by norm_num) _
  calc W k ≤ 4 ^ 112 * (k + 1) ^ 112 := VisitSplice.W_le_poly k
    _ ≤ (2 ^ 2) ^ 112 * (2 ^ Nat.clog 2 (k + 1)) ^ 112 :=
        Nat.mul_le_mul (by norm_num) (Nat.pow_le_pow_left hk1 112)
    _ = 2 ^ (224 + 112 * Nat.clog 2 (k + 1)) := by
        rw [← pow_mul, ← pow_mul, ← pow_add]
        congr 1
        ring

/-- **Main depth budget (`4k + 4` form):** eventually, every depth `h`
with `2 ^ h ≤ 4 * k + 4` satisfies `W k ^ h ≤ 2 ^ (k / 2)`. -/
theorem W_pow_le_of_two_pow_le_four :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 2 ^ h ≤ 4 * k + 4 → W k ^ h ≤ 2 ^ (k / 2) := by
  filter_upwards [clog_sq_eventually_le] with k hk h hh
  set c := Nat.clog 2 (k + 1) with hc
  have hk1 : k + 1 ≤ 2 ^ c := Nat.le_pow_clog (by norm_num) _
  have hh2 : 2 ^ h ≤ 2 ^ (c + 2) := by
    calc 2 ^ h ≤ 4 * k + 4 := hh
      _ = 4 * (k + 1) := by ring
      _ ≤ 4 * 2 ^ c := Nat.mul_le_mul_left 4 hk1
      _ = 2 ^ (c + 2) := by rw [pow_add]; ring
  have hle : h ≤ c + 2 := (Nat.pow_le_pow_iff_right (by norm_num)).1 hh2
  have hexp : h * (224 + 112 * c) ≤ k / 2 := by
    have hprod : h * (224 + 112 * c) ≤ (2 * (c + 1)) * (224 * (c + 1)) :=
      Nat.mul_le_mul (by omega) (by omega)
    have h2prod : 2 * (h * (224 + 112 * c)) ≤ k := by
      calc 2 * (h * (224 + 112 * c)) ≤ 2 * ((2 * (c + 1)) * (224 * (c + 1))) :=
            Nat.mul_le_mul_left 2 hprod
        _ = 896 * (c + 1) ^ 2 := by ring
        _ ≤ k := hk
    omega
  calc W k ^ h ≤ (2 ^ (224 + 112 * c)) ^ h :=
        Nat.pow_le_pow_left (W_le_two_pow_clog k) h
    _ = 2 ^ ((224 + 112 * c) * h) := by rw [← pow_mul]
    _ ≤ 2 ^ (k / 2) :=
        Nat.pow_le_pow_right (by norm_num)
          (by rwa [Nat.mul_comm (224 + 112 * c) h])

/-- **Main depth budget (`2k + 2` form):** eventually, every depth `h`
with `2 ^ h ≤ 2 * k + 2` satisfies `W k ^ h ≤ 2 ^ (k / 2)`. -/
theorem W_pow_le_of_two_pow_le :
    ∀ᶠ k : ℕ in atTop, ∀ h : ℕ, 2 ^ h ≤ 2 * k + 2 → W k ^ h ≤ 2 ^ (k / 2) := by
  filter_upwards [W_pow_le_of_two_pow_le_four] with k hk h hh
  exact hk h (hh.trans (by omega))

/-- Pointwise bridge: depth `h ≤ root.level` and
`grow (A k) root.level ≤ 2 * k + 2` give `2 ^ h ≤ 2 * k + 2`, since
`2 ^ root.level ≤ (A k) ^ root.level ≤ grow (A k) root.level`. -/
theorem two_pow_le_of_grow_le {root : Shape} {h : ℕ} (hh : h ≤ root.level)
    (hgrow : grow (A k) root.level ≤ 2 * k + 2) : 2 ^ h ≤ 2 * k + 2 := by
  have hA : 2 ≤ A k := VisitSplice.A_ge_two k
  have h1 : 2 ^ h ≤ 2 ^ root.level :=
    Nat.pow_le_pow_right (by norm_num) hh
  have h2 : 2 ^ root.level ≤ grow (A k) root.level := by
    unfold grow
    exact (Nat.pow_le_pow_left hA root.level).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact h1.trans (h2.trans hgrow)

/-- Pointwise bridge, `4k + 4` form. -/
theorem two_pow_le_of_grow_le_four {root : Shape} {h : ℕ} (hh : h ≤ root.level)
    (hgrow : grow (A k) root.level ≤ 4 * k + 4) : 2 ^ h ≤ 4 * k + 4 := by
  have hA : 2 ≤ A k := VisitSplice.A_ge_two k
  have h1 : 2 ^ h ≤ 2 ^ root.level :=
    Nat.pow_le_pow_right (by norm_num) hh
  have h2 : 2 ^ root.level ≤ grow (A k) root.level := by
    unfold grow
    exact (Nat.pow_le_pow_left hA root.level).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  exact h1.trans (h2.trans hgrow)

/-- The connected statement, quantified over `k` inside the eventual:
for all large `k`, all root/child shapes and depths with
`grow (A k) root.level ≤ 2 * k + 2`, the descendant count is at least
`2 ^ (k / 2)`. -/
theorem descends_count_ge_of_grow_le_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (root child : Shape) (h : ℕ),
      W k ^ root.level ∣ root.pref →
      VisitDescent.Descends k root h child →
      2 ^ k ≤ count (A k) root →
      grow (A k) root.level ≤ 2 * k + 2 →
      2 ^ (k / 2) ≤ count (A k) child := by
  filter_upwards [W_pow_le_of_two_pow_le] with k hk root child h hdroot hc hroot hgrow
  have hlev : h ≤ root.level := by
    have h' := (VisitDescent.descends_invariant hdroot hc).2.2.2
    omega
  exact VisitDescent.descends_count_ge hdroot hc hroot
    (hk h (two_pow_le_of_grow_le hlev hgrow))

/-- The connected statement, `4k + 4` form. -/
theorem descends_count_ge_of_grow_le_four_eventually :
    ∀ᶠ k : ℕ in atTop, ∀ (root child : Shape) (h : ℕ),
      W k ^ root.level ∣ root.pref →
      VisitDescent.Descends k root h child →
      2 ^ k ≤ count (A k) root →
      grow (A k) root.level ≤ 4 * k + 4 →
      2 ^ (k / 2) ≤ count (A k) child := by
  filter_upwards [W_pow_le_of_two_pow_le_four] with k hk root child h hdroot hc hroot hgrow
  have hlev : h ≤ root.level := by
    have h' := (VisitDescent.descends_invariant hdroot hc).2.2.2
    omega
  exact VisitDescent.descends_count_ge hdroot hc hroot
    (hk h (two_pow_le_of_grow_le_four hlev hgrow))

#print axioms quad_le_two_pow_pred
#print axioms clog_sq_eventually_le
#print axioms W_le_two_pow_clog
#print axioms W_pow_le_of_two_pow_le_four
#print axioms W_pow_le_of_two_pow_le
#print axioms two_pow_le_of_grow_le
#print axioms descends_count_ge_of_grow_le_eventually
#print axioms descends_count_ge_of_grow_le_four_eventually

end

end AdaptiveTape.SharedExecution.VisitDepthBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
