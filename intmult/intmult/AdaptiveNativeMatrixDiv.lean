/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeCycleCoord

/-!
Bounded explicit leading-term subtraction for polynomials over `ZMod p`.

Algorithm: at each round subtract
`C (leadingCoeff r) * X ^ (natDegree r - natDegree g) * g` from the current
remainder `r` (when `natDegree g ≤ natDegree r`, otherwise do nothing).
No built-in polynomial division (`/ₘ`, `%ₘ`, `/`) occurs in `leadingTermStep`
or in `iterateLeadingTerm`; `%ₘ` appears only in correctness statements.

After `n + 1` rounds, an input of `natDegree ≤ n` is reduced to `f %ₘ g`,
for a monic divisor `g` of positive degree.  This is the bounded exhaustive
division idea of §3 of `intmult-handoff/completion-proof/03-native-predictor-repair.md`:
each round cancels the current leading term.
-/

namespace AdaptiveTape.NativeMatrix

open Polynomial

variable {p : ℕ} [Fact p.Prime]

/-- One explicit leading-term subtraction round (no built-in division). -/
noncomputable def leadingTermStep (g r : (ZMod p)[X]) : (ZMod p)[X] :=
  if g.natDegree ≤ r.natDegree then
    r - C r.leadingCoeff * X ^ (r.natDegree - g.natDegree) * g
  else
    r

/-- Iterate `leadingTermStep` exactly `k` times. -/
noncomputable def iterateLeadingTerm (g : (ZMod p)[X]) : ℕ → (ZMod p)[X] → (ZMod p)[X]
  | 0, r => r
  | k + 1, r => iterateLeadingTerm g k (leadingTermStep g r)

/-- Coefficients of the monomial multiple subtracted in one round. -/
theorem coeff_leadingTermMul (a : ZMod p) (k N : ℕ) (g : (ZMod p)[X]) :
    (C a * X ^ k * g).coeff N = if k ≤ N then a * g.coeff (N - k) else 0 := by
  have heq : C a * X ^ k * g = X ^ k * (C a * g) := by ring
  rw [heq, coeff_X_pow_mul', coeff_C_mul]

/-- One round changes the polynomial by a multiple of `g`. -/
theorem dvd_leadingTermStep_sub {g r : (ZMod p)[X]} :
    g ∣ leadingTermStep (p := p) g r - r := by
  unfold leadingTermStep
  split_ifs with _h
  · exact ⟨-(C r.leadingCoeff * X ^ (r.natDegree - g.natDegree)), by ring⟩
  · simp

/-- One firing round never raises the degree. -/
theorem natDegree_leadingTermStep_le {g r : (ZMod p)[X]} :
    (leadingTermStep (p := p) g r).natDegree ≤ r.natDegree := by
  unfold leadingTermStep
  split_ifs with h
  · refine (natDegree_sub_le _ _).trans (max_le (le_refl _) ?_)
    have h1 := natDegree_C_mul_X_pow_le (R := ZMod p) r.leadingCoeff
      (r.natDegree - g.natDegree)
    have h2 : (C r.leadingCoeff * X ^ (r.natDegree - g.natDegree) * g).natDegree ≤
        (r.natDegree - g.natDegree) + g.natDegree :=
      natDegree_mul_le.trans (add_le_add h1 (le_refl _))
    omega
  · exact le_refl _

/-- A firing round (with `0 < natDegree g`) strictly lowers the degree:
the leading coefficient cancels because `g` is monic. -/
theorem natDegree_leadingTermStep_lt {g r : (ZMod p)[X]} (hg : g.Monic)
    (hd : 0 < g.natDegree) (h : g.natDegree ≤ r.natDegree) :
    (leadingTermStep (p := p) g r).natDegree < r.natDegree := by
  have hrpos : 0 < r.natDegree := lt_of_lt_of_le hd h
  have hle : (leadingTermStep (p := p) g r).natDegree ≤ r.natDegree - 1 := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    unfold leadingTermStep
    rw [if_pos h, coeff_sub, coeff_leadingTermMul]
    by_cases hNm : N = r.natDegree
    · subst hNm
      have hidx : r.natDegree - (r.natDegree - g.natDegree) = g.natDegree := by omega
      rw [if_pos (by omega : r.natDegree - g.natDegree ≤ r.natDegree), hidx,
        coeff_natDegree, hg.coeff_natDegree, mul_one, sub_self]
    · have hgt : r.natDegree < N := by omega
      rw [coeff_eq_zero_of_natDegree_lt hgt]
      split_ifs with hkN
      · have hlt : g.natDegree < N - (r.natDegree - g.natDegree) := by omega
        rw [coeff_eq_zero_of_natDegree_lt hlt, mul_zero, sub_zero]
      · simp
  omega

/-- `natDegree` below the (monic) divisor degree gives `degree` below. -/
theorem degree_lt_of_natDegree_lt {g f : (ZMod p)[X]} (hg : g.Monic)
    (h : f.natDegree < g.natDegree) : f.degree < g.degree := by
  rw [degree_eq_natDegree hg.ne_zero]
  by_cases hf0 : f = 0
  · rw [hf0, degree_zero]
    exact WithBot.bot_lt_coe _
  · exact (natDegree_lt_iff_degree_lt hf0).mp h

/-- Below the divisor degree a round is the identity. -/
theorem leadingTermStep_eq_self_of_natDegree_lt {g r : (ZMod p)[X]}
    (h : r.natDegree < g.natDegree) :
    leadingTermStep (p := p) g r = r := by
  unfold leadingTermStep
  rw [if_neg (not_le.mpr h)]

/-- Iterating never raises the degree. -/
theorem natDegree_iterateLeadingTerm_le (g : (ZMod p)[X]) (k : ℕ) (r : (ZMod p)[X]) :
    (iterateLeadingTerm (p := p) g k r).natDegree ≤ r.natDegree := by
  induction k generalizing r with
  | zero => exact le_refl _
  | succ k ih =>
      simp only [iterateLeadingTerm]
      exact (ih _).trans natDegree_leadingTermStep_le

/-- Iteration changes the polynomial by a multiple of `g`. -/
theorem dvd_iterateLeadingTerm_sub (g : (ZMod p)[X]) (k : ℕ) (r : (ZMod p)[X]) :
    g ∣ iterateLeadingTerm (p := p) g k r - r := by
  induction k generalizing r with
  | zero => simp [iterateLeadingTerm]
  | succ k ih =>
      simp only [iterateLeadingTerm]
      have h1 := ih (leadingTermStep (p := p) g r)
      have h2 := dvd_leadingTermStep_sub (p := p) (g := g) (r := r)
      have h3 := dvd_add h1 h2
      have heq : (iterateLeadingTerm (p := p) g k (leadingTermStep g r) -
            leadingTermStep (p := p) g r) +
          (leadingTermStep (p := p) g r - r) =
          iterateLeadingTerm (p := p) g k (leadingTermStep g r) - r := by abel
      rwa [heq] at h3

/-- Invariant: after `k` rounds every input of `natDegree < natDegree g + k`
is fully reduced. -/
theorem iterateLeadingTerm_eq_modByMonic_of_natDegree_lt {g f : (ZMod p)[X]}
    (hg : g.Monic) (hd : 0 < g.natDegree) {k : ℕ}
    (hf : f.natDegree < g.natDegree + k) :
    iterateLeadingTerm (p := p) g k f = f %ₘ g := by
  induction k generalizing f with
  | zero =>
      have hdeg : f.degree < g.degree :=
        degree_lt_of_natDegree_lt (p := p) hg (by simpa using hf)
      simp only [iterateLeadingTerm]
      exact ((modByMonic_eq_self_iff hg).mpr hdeg).symm
  | succ k ih =>
      by_cases hlt : f.natDegree < g.natDegree
      · have hdeg : f.degree < g.degree :=
          degree_lt_of_natDegree_lt (p := p) hg hlt
        simp only [iterateLeadingTerm]
        rw [leadingTermStep_eq_self_of_natDegree_lt hlt,
          ih (by omega : f.natDegree < g.natDegree + k),
          (modByMonic_eq_self_iff hg).mpr hdeg]
      · have hle : g.natDegree ≤ f.natDegree := not_lt.mp hlt
        have hstep := natDegree_leadingTermStep_lt (p := p) hg hd hle
        have hbound : (leadingTermStep (p := p) g f).natDegree < g.natDegree + k := by
          omega
        simp only [iterateLeadingTerm]
        rw [ih hbound]
        exact modByMonic_eq_of_dvd_sub hg dvd_leadingTermStep_sub

/-- Main theorem: `n + 1` explicit leading-term subtraction rounds reduce
any `f` with `natDegree f ≤ n` modulo a monic `g` of positive degree. -/
theorem iterateLeadingTerm_eq_modByMonic {g f : (ZMod p)[X]} (hg : g.Monic)
    (hd : 0 < g.natDegree) {n : ℕ} (hf : f.natDegree ≤ n) :
    iterateLeadingTerm (p := p) g (n + 1) f = f %ₘ g :=
  iterateLeadingTerm_eq_modByMonic_of_natDegree_lt (p := p) hg hd (by omega)

end AdaptiveTape.NativeMatrix

#print axioms AdaptiveTape.NativeMatrix.iterateLeadingTerm_eq_modByMonic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
