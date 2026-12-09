/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Combinatorics.GotsmanLinial.EdgeRecovery
import OAI.Combinatorics.GotsmanLinial.Commutator
import OAI.Combinatorics.GotsmanLinial.CubeOperators
import Mathlib.InformationTheory.Hamming
import Mathlib.Tactic

/-!
# Edge comparison with constant 3/2 (Giraudin Lemma 3)

Formalisation of the edge-comparison improvement in D. N. Giraudin,
"An edge comparison with constant 3/2 and the coefficient 6/sqrt(2 pi) for the
average sensitivity of polynomial threshold functions", Hexagon
preprint 2611.00439v1 (2026), Lemma 3, adapted to the in-tree
weighted-grading notation.

For a grading matrix `M = centeredGrading P` from an orthogonal projection
family `P` which is block-tridiagonal for every coordinate sign matrix `Z_i`,
and any sign function `h`, the number of ordered equal-sign edges of `h` is at
most `3/2` times the Hilbert-Schmidt square of the anticommutator `M*H + H*M`,
improving OpenAI's factor `2` (`edge_recovery`).

Proof skeleton (following Giraudin):
* With `A_i` the grade-diagonal part of `Z_i` and `B_i` its grade-(+1) part,
  `Z_i = A_i + B_i + B_i^*`, `B_i^2 = 0`, `A_i^2 + B_i B_i^* + B_i^* B_i = 1`,
  and `G_i := Z_i M Z_i - M` satisfies `G_i^2 = 1 - A_i^2`.
* Entrywise on the diagonal: `∑_{y} (x_i y_i - 1)^2 ‖M x y‖^2 = 1 - ‖A_i δx‖^2`,
  i.e. (dividing by 4) each coordinate deficit equals `a_i(x)/4` plus the mass
  at distance at least 2 in differing coordinates.
* Summing over all `x, i` gives the identity
  `A₀ = (1/4)∑_i ‖A_i‖^2_HS + ∑_{ρ≥2} (ρ-1) ‖Mxy‖^2` where `A₀` is the diagonal
  mass of `M` and `ρ = hammingDist`.
* Summing over equal slots `(x,i)` (with `h(flip i x) = h x`) and comparing with
  `(1/4)‖MH+HM‖^2 = A₀ + A_h + F_h`, the excess is a sum over unordered pairs
  `{x,y}`, `ρ ≥ 2`, of `‖Mxy‖^2 (2 - c(x,y) - 2·1{h x = h y})` where
  `c(x,y) = ν(x,y) + ν(y,x)` counts, over coordinates where `x,y` differ, the
  unequal edges incident to `x` resp. `y`. Equal-sign pairs contribute `≤ 0` when
  `h x ≠ h y` and `ρ = 2` the square argument gives `c(x,y) ≥ 2`, so only
  `ρ ≥ 3`, `h x ≠ h y` pairs contribute, each at most `2‖Mxy‖^2`.
* Hence `|E_h| ≤ ‖MH+HM‖^2 + 4·∑_{ρ≥3, ordered} ‖Mxy‖^2 ≤ ‖MH+HM‖^2 + 2A₀`
  and `A₀ ≤ (1/4)‖MH+HM‖^2`, giving `|E_h| ≤ (3/2)‖MH+HM‖^2`.
-/

open scoped BigOperators Matrix

namespace AverageSensitivity

open OAI.LeanBlast.GotsmanLinial

variable {n : ℕ} {P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ}

/-! ## Diagonal and off-diagonal parts of a coordinate sign matrix -/

/-- The grade-diagonal part of an operator: `A = ∑ k, P k * Z * P k`. -/
noncomputable def gradeDiag (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (Z : Matrix (Cube n) (Cube n) ℂ) : Matrix (Cube n) (Cube n) ℂ :=
  ∑ k, P k * Z * P k

/-- The grade-(+1) part of an operator (blocks `P s * Z * P r` with `s = r+1`). -/
noncomputable def gradeUp (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (Z : Matrix (Cube n) (Cube n) ℂ) : Matrix (Cube n) (Cube n) ℂ :=
  ∑ s : Fin (n + 1), ∑ r : Fin (n + 1),
    (if s.val = r.val + 1 then P s * Z * P r else 0)

/-- The grade-(-1) part of an operator (blocks `P s * Z * P r` with `r = s+1`). -/
noncomputable def gradeDown (P : Fin (n + 1) → Matrix (Cube n) (Cube n) ℂ)
    (Z : Matrix (Cube n) (Cube n) ℂ) : Matrix (Cube n) (Cube n) ℂ :=
  ∑ s : Fin (n + 1), ∑ r : Fin (n + 1),
    (if r.val = s.val + 1 then P s * Z * P r else 0)

theorem gradeDiag_conjTranspose (hP : OrthogonalProjectionFamily P) (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) :
    (gradeDiag P Z).conjTranspose = gradeDiag P Z := by
  simp only [gradeDiag, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  apply Finset.sum_congr rfl
  intro k _
  simp only [hP.conjTranspose_eq, hZ, Matrix.mul_assoc]

theorem gradeUp_conjTranspose (hP : OrthogonalProjectionFamily P) (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) :
    (gradeUp P Z).conjTranspose = gradeDown P Z := by
  classical
  simp only [gradeUp, gradeDown, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  apply Finset.sum_congr rfl
  intro r _
  split_ifs with hsr
  · simp only [Matrix.conjTranspose_mul, hP.conjTranspose_eq, hZ, Matrix.mul_assoc]
  · simp [hsr]


/-- Blocks of the grade-diagonal part: only diagonal blocks survive. -/
theorem gradeDiag_block (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * gradeDiag P Z * P r = if s = r then P s * Z * P r else 0 := by
  classical
  have h1 : P s * gradeDiag P Z * P r =
      ∑ k : Fin (n + 1), P s * (P k * Z * P k) * P r := by
    simp only [gradeDiag, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [h1]
  by_cases hsr : s = r
  · subst r
    rw [if_pos rfl]
    rw [Finset.sum_eq_single s]
    · have hss : P s * (P s * Z * P s) * P s = (P s * P s) * Z * (P s * P s) := by
        simp only [Matrix.mul_assoc]
      rw [hss, hP.idempotent s]
    · intro t _ hts
      have hst : s ≠ t := fun h => hts h.symm
      simp only [← Matrix.mul_assoc, hP.orthogonal s t hst, Matrix.zero_mul]
    · simp
  · rw [if_neg hsr]
    apply Finset.sum_eq_zero
    intro t _
    by_cases h1t : s = t
    · subst t
      simp only [Matrix.mul_assoc, hP.orthogonal s r hsr, Matrix.zero_mul, Matrix.mul_zero]
    · simp only [← Matrix.mul_assoc, hP.orthogonal s t h1t, Matrix.zero_mul]

/-- Blocks of the grade-(+1) part: only blocks with `s = r+1` survive. -/
theorem gradeUp_block (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * gradeUp P Z * P r =
      if s.val = r.val + 1 then P s * Z * P r else 0 := by
  classical
  have hsum : P s * gradeUp P Z * P r =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        P s * ((if a.val = b.val + 1 then P a * Z * P b else 0) * P r) := by
    simp only [gradeUp, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [hsum]
  have hterm : ∀ a b : Fin (n + 1),
      P s * ((if a.val = b.val + 1 then P a * Z * P b else 0) * P r) =
        if (a.val = b.val + 1 ∧ a = s ∧ b = r) then P s * Z * P r else 0 := by
    intro a b
    by_cases hcond : a.val = b.val + 1 ∧ a = s ∧ b = r
    · obtain ⟨h1, rfl, rfl⟩ := hcond
      rw [if_pos h1, if_pos (And.intro h1 (And.intro rfl rfl))]
      have hss : P a * (P a * Z * P b * P b) = P a * Z * P b := by
        calc P a * (P a * Z * P b * P b) = (P a * P a) * Z * (P b * P b) := by
              simp only [Matrix.mul_assoc]
          _ = P a * Z * P b := by rw [hP.idempotent a, hP.idempotent b]
      exact hss
    · rw [if_neg hcond]
      by_cases h1 : a.val = b.val + 1
      · rw [if_pos h1]
        by_cases ha : a = s
        · subst a
          have hb : b ≠ r := fun hb => hcond ⟨h1, rfl, hb⟩
          simp only [Matrix.mul_assoc, hP.orthogonal b r hb, Matrix.mul_zero, Matrix.zero_mul]
        · simp only [← Matrix.mul_assoc, hP.orthogonal s a (fun h => ha h.symm), Matrix.zero_mul, Matrix.mul_zero]
      · rw [if_neg h1, Matrix.zero_mul, Matrix.mul_zero]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))]
  by_cases hsr : s.val = r.val + 1
  · rw [if_pos hsr]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [if_pos (And.intro hsr (And.intro rfl rfl))]
      · intro b _ hbr
        rw [if_neg]
        rintro ⟨-, -, hb⟩
        exact hbr hb
      · simp
    · intro a _ has
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨-, ha, -⟩
      exact has ha
    · simp
  · rw [if_neg hsr]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro ⟨h1, rfl, rfl⟩
    exact hsr h1

/-- Blocks of the grade-(-1) part: only blocks with `r = s+1` survive. -/
theorem gradeDown_block (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * gradeDown P Z * P r =
      if r.val = s.val + 1 then P s * Z * P r else 0 := by
  classical
  have hsum : P s * gradeDown P Z * P r =
      ∑ a : Fin (n + 1), ∑ b : Fin (n + 1),
        P s * ((if b.val = a.val + 1 then P a * Z * P b else 0) * P r) := by
    simp only [gradeDown, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
  rw [hsum]
  have hterm : ∀ a b : Fin (n + 1),
      P s * ((if b.val = a.val + 1 then P a * Z * P b else 0) * P r) =
        if (b.val = a.val + 1 ∧ a = s ∧ b = r) then P s * Z * P r else 0 := by
    intro a b
    by_cases hcond : b.val = a.val + 1 ∧ a = s ∧ b = r
    · obtain ⟨h1, rfl, rfl⟩ := hcond
      rw [if_pos h1, if_pos (And.intro h1 (And.intro rfl rfl))]
      have hss : P a * (P a * Z * P b * P b) = P a * Z * P b := by
        calc P a * (P a * Z * P b * P b) = (P a * P a) * Z * (P b * P b) := by
              simp only [Matrix.mul_assoc]
          _ = P a * Z * P b := by rw [hP.idempotent a, hP.idempotent b]
      exact hss
    · rw [if_neg hcond]
      by_cases h1 : b.val = a.val + 1
      · rw [if_pos h1]
        by_cases ha : a = s
        · subst a
          have hb : b ≠ r := fun hb => hcond ⟨h1, rfl, hb⟩
          simp only [Matrix.mul_assoc, hP.orthogonal b r hb, Matrix.mul_zero, Matrix.zero_mul]
        · simp only [← Matrix.mul_assoc, hP.orthogonal s a (fun h => ha h.symm), Matrix.zero_mul, Matrix.mul_zero]
      · rw [if_neg h1, Matrix.zero_mul, Matrix.mul_zero]
  rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => hterm a b))]
  by_cases hsr : r.val = s.val + 1
  · rw [if_pos hsr]
    rw [Finset.sum_eq_single s]
    · rw [Finset.sum_eq_single r]
      · rw [if_pos (And.intro hsr (And.intro rfl rfl))]
      · intro b _ hbr
        rw [if_neg]
        rintro ⟨-, -, hb⟩
        exact hbr hb
      · simp
    · intro a _ has
      apply Finset.sum_eq_zero
      intro b _
      rw [if_neg]
      rintro ⟨-, ha, -⟩
      exact has ha
    · simp
  · rw [if_neg hsr]
    apply Finset.sum_eq_zero
    intro a _
    apply Finset.sum_eq_zero
    intro b _
    rw [if_neg]
    rintro ⟨h1, rfl, rfl⟩
    exact hsr h1


/-- `Z` decomposes as grade-diagonal + grade-up + grade-down when block-tridiagonal. -/
theorem eq_gradeDiag_add_gradeUp_add_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (htri : BlockTridiagonal P Z) :
    Z = gradeDiag P Z + gradeUp P Z + gradeDown P Z := by
  classical
  apply projection_block_ext hP
  intro s r
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
    gradeDiag_block hP, gradeUp_block hP, gradeDown_block hP]
  by_cases hdiag : r = s
  · subst s
    simp only [show ¬ (r.val = r.val + 1) by omega, if_false, add_zero, if_true]
  · by_cases hup : r.val = s.val + 1
    · rw [if_neg hdiag, if_pos hup, if_neg (by omega : ¬ s.val = r.val + 1), add_zero, zero_add]
    · by_cases hdown : s.val = r.val + 1
      · rw [if_neg hdiag, if_neg hup, if_pos hdown, add_zero]
        simp
      · rw [if_neg hdiag, if_neg hup, if_neg hdown, add_zero, add_zero]
        have hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val := by omega
        exact htri s r hfar.symm


/-- Block of a product: `P s * (X * Y) * P r = ∑ t, (P s * X * P t) * (P t * Y * P r)`. -/
theorem block_mul (hP : OrthogonalProjectionFamily P)
    (X Y : Matrix (Cube n) (Cube n) ℂ) (s r : Fin (n + 1)) :
    P s * (X * Y) * P r = ∑ t : Fin (n + 1), (P s * X * P t) * (P t * Y * P r) := by
  have h1 : P s * (X * Y) * P r = P s * X * (∑ t : Fin (n + 1), P t) * Y * P r := by
    rw [hP.sum_eq_one]
    simp only [Matrix.mul_assoc, Matrix.mul_one]
  rw [h1, Matrix.mul_sum, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro t _
  have hid : P t * (P t * (Y * P r)) = P t * (Y * P r) := by
    rw [← Matrix.mul_assoc, hP.idempotent t]
  simp only [Matrix.mul_assoc, hid]

/-- The grade-(+1) part squares to zero: shift-by-2 blocks of `Z*Z` vanish by tridiagonality
applied to the *product* formula — in fact `B*B` has only shift-2 blocks, and each such block
is a sum of products of `Z`-blocks each of which... (proved via: `B*B` blocks at shift 2 equal
`(Z*Z)` shift-2 blocks which vanish since `Z*Z = 1` has no shift-2 part). -/
theorem gradeUp_mul_self (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ2 : Z * Z = 1) (htri : BlockTridiagonal P Z) :
    gradeUp P Z * gradeUp P Z = 0 := by
  classical
  apply projection_block_ext hP
  intro r s
  rw [block_mul hP]
  simp_rw [gradeUp_block hP]
  simp only [Matrix.mul_zero, Matrix.zero_mul]
  apply Finset.sum_eq_zero
  intro t _
  by_cases hst : s.val = t.val + 1
  · by_cases htr : t.val = r.val + 1
    · -- shift-2 block: vanishes because Z*Z = 1 has no shift-2 block
      have hblock : P s * (Z * Z) * P r = 0 := by
        rw [hZ2]
        have hab : s ≠ r := by
          intro h
          subst h
          omega
        simp [hP.orthogonal s r hab]
      have hprod : P s * (Z * Z) * P r =
          ∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r) :=
        block_mul hP Z Z s r
      rw [hprod] at hblock
      have hsingle : (∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r)) =
          (P s * Z * P t) * (P t * Z * P r) := by
        rw [Finset.sum_eq_single t]
        · intro u _ hut
          by_cases h1 : u.val + 1 < s.val ∨ s.val + 1 < u.val
          · rw [htri u s h1, Matrix.zero_mul]
          · by_cases h2 : r.val + 1 < u.val ∨ u.val + 1 < r.val
            · rw [htri r u h2, Matrix.mul_zero]
            · exfalso
              apply hut
              apply Fin.ext
              omega
        · simp
      rw [hsingle] at hblock
      rw [if_pos hst, if_pos htr]
      exact hblock
    · rw [if_neg htr, Matrix.mul_zero]
  · rw [if_neg hst, Matrix.zero_mul]


/-- The grade-(-1) part is the conjugate transpose of the grade-(+1) part (for self-adjoint `Z`). -/
theorem gradeDown_eq_conjTranspose_gradeUp (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) :
    gradeDown P Z = (gradeUp P Z).conjTranspose := by
  rw [gradeUp_conjTranspose hP Z hZ]



/-- `D * D = 0` for the grade-down part `D = B^*`. -/
theorem gradeDown_mul_self (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    gradeDown P Z * gradeDown P Z = 0 := by
  have h := congrArg Matrix.conjTranspose (gradeUp_mul_self hP Z hZ2 htri)
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_zero] at h
  rw [show (gradeUp P Z).conjTranspose = gradeDown P Z from
    (gradeDown_eq_conjTranspose_gradeUp hP Z hZ).symm] at h
  exact h



/-- The diagonal blocks of a product of a grade-(+1) part with a grade-diagonal part vanish. -/
theorem diag_block_gradeUp_gradeDiag (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeUp P Z * gradeDiag P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeUp_block hP, gradeDiag_block hP]
  by_cases h1 : s.val = t.val + 1
  · rw [if_pos h1]
    by_cases h2 : t = s
    · subst t; omega
    · rw [if_neg h2, Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem diag_block_gradeDiag_gradeUp (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeDiag P Z * gradeUp P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDiag_block hP, gradeUp_block hP]
  by_cases h1 : s = t
  · subst t
    rw [if_pos rfl, if_neg (by omega : ¬ s.val = s.val + 1), Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem diag_block_gradeDown_gradeDiag (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeDown P Z * gradeDiag P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDown_block hP, gradeDiag_block hP]
  by_cases h1 : t.val = s.val + 1
  · rw [if_pos h1]
    by_cases h2 : t = s
    · subst t; omega
    · rw [if_neg h2, Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem diag_block_gradeDiag_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (s : Fin (n + 1)) :
    P s * (gradeDiag P Z * gradeDown P Z) * P s = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDiag_block hP, gradeDown_block hP]
  by_cases h1 : s = t
  · subst t
    rw [if_pos rfl, if_neg (by omega : ¬ s.val = s.val + 1), Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

/-- Off-diagonal blocks of shift-0 products vanish: `A*A`, `B*D`, `D*B` have only
diagonal blocks. -/
theorem offdiag_block_gradeDiag_gradeDiag (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) {s r : Fin (n + 1)} (h : s ≠ r) :
    P s * (gradeDiag P Z * gradeDiag P Z) * P r = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDiag_block hP, gradeDiag_block hP]
  by_cases h1 : s = t
  · subst t
    rw [if_pos rfl, if_neg h, Matrix.mul_zero]
  · rw [if_neg h1, Matrix.zero_mul]

theorem offdiag_block_gradeUp_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) {s r : Fin (n + 1)} (h : s ≠ r) :
    P s * (gradeUp P Z * gradeDown P Z) * P r = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeUp_block hP, gradeDown_block hP]
  split_ifs with h1 h2
  · exact absurd (Fin.ext (by omega : s.val = r.val)) h
  · simp
  · simp
  · simp
theorem offdiag_block_gradeDown_gradeUp (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) {s r : Fin (n + 1)} (h : s ≠ r) :
    P s * (gradeDown P Z * gradeUp P Z) * P r = 0 := by
  rw [block_mul hP]
  apply Finset.sum_eq_zero
  intro t _
  rw [gradeDown_block hP, gradeUp_block hP]
  split_ifs with h1 h2
  · exact absurd (Fin.ext (by omega : s.val = r.val)) h
  · simp
  · simp
  · simp

/-- Shift-zero identity: `A^2 + B * D + D * B = 1` where `D = B^*` is grade-down. -/
theorem gradeDiag_sq_add_down (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    gradeDiag P Z * gradeDiag P Z + gradeUp P Z * gradeDown P Z +
      gradeDown P Z * gradeUp P Z = 1 := by
  classical
  have hdec : Z = gradeDiag P Z + gradeUp P Z + gradeDown P Z :=
    eq_gradeDiag_add_gradeUp_add_gradeDown hP Z htri
  have hB2 : gradeUp P Z * gradeUp P Z = 0 := gradeUp_mul_self hP Z hZ2 htri
  -- gradeDown^2 = 0 by the symmetric shift argument (same proof with roles reversed):
  have hD2 : gradeDown P Z * gradeDown P Z = 0 := by
    apply projection_block_ext hP
    intro r s
    rw [block_mul hP]
    simp_rw [gradeDown_block hP]
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    apply Finset.sum_eq_zero
    intro t _
    split_ifs with h1 h2
    · -- shift -2 block of Z*Z
      have hblock : P s * (Z * Z) * P r = 0 := by
        rw [hZ2]
        have hab : s ≠ r := by
          intro h
          subst h
          omega
        simp [hP.orthogonal s r hab]
      have hprod : P s * (Z * Z) * P r =
          ∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r) :=
        block_mul hP Z Z s r
      rw [hprod] at hblock
      have hsingle : (∑ u : Fin (n + 1), (P s * Z * P u) * (P u * Z * P r)) =
          (P s * Z * P t) * (P t * Z * P r) := by
        rw [Finset.sum_eq_single t]
        · intro u _ hut
          by_cases hc1 : u.val + 1 < s.val ∨ s.val + 1 < u.val
          · rw [htri u s hc1, Matrix.zero_mul]
          · by_cases hc2 : r.val + 1 < u.val ∨ u.val + 1 < r.val
            · rw [htri r u hc2, Matrix.mul_zero]
            · exfalso
              apply hut
              apply Fin.ext
              omega
        · simp
      rw [hsingle] at hblock
      exact hblock
    · simp
    · simp
    · simp
  have hZZ : (gradeDiag P Z + gradeUp P Z + gradeDown P Z) *
      (gradeDiag P Z + gradeUp P Z + gradeDown P Z) = 1 := by
    rw [← hdec]; exact hZ2
  have hexp : (gradeDiag P Z + gradeUp P Z + gradeDown P Z) *
        (gradeDiag P Z + gradeUp P Z + gradeDown P Z) =
      (gradeDiag P Z * gradeDiag P Z + gradeUp P Z * gradeDown P Z + gradeDown P Z * gradeUp P Z)
        + (gradeDiag P Z * gradeUp P Z + gradeUp P Z * gradeDiag P Z
          + gradeDiag P Z * gradeDown P Z + gradeDown P Z * gradeDiag P Z)
        + (gradeUp P Z * gradeUp P Z + gradeDown P Z * gradeDown P Z) := by
    simp only [Matrix.add_mul, Matrix.mul_add]
    abel
  rw [hexp, hB2, hD2, add_zero] at hZZ
  apply projection_block_ext hP
  intro r s
  have hz := congrArg (fun X => P s * X * P r) hZZ
  simp only [Matrix.mul_add, Matrix.add_mul] at hz
  rw [Matrix.mul_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul]
  by_cases hsr : s = r
  · subst r
    -- hz : P s * (shift0 + shift1) * P s = P s * 1 * P s; diagonal blocks of shift1 terms vanish
    rw [Matrix.mul_one] at hz
    have e1 : P s * (gradeDiag P Z * gradeUp P Z) * P s = 0 := diag_block_gradeDiag_gradeUp hP Z s
    have e2 : P s * (gradeUp P Z * gradeDiag P Z) * P s = 0 := diag_block_gradeUp_gradeDiag hP Z s
    have e3 : P s * (gradeDiag P Z * gradeDown P Z) * P s = 0 := diag_block_gradeDiag_gradeDown hP Z s
    have e4 : P s * (gradeDown P Z * gradeDiag P Z) * P s = 0 := diag_block_gradeDown_gradeDiag hP Z s
    rw [e1, e2, e3, e4] at hz
    simp only [add_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul] at hz
    rw [Matrix.mul_one]
    exact hz
  · have hab : s ≠ r := hsr
    have e1 : P s * (gradeDiag P Z * gradeDiag P Z) * P r = 0 :=
      offdiag_block_gradeDiag_gradeDiag hP Z hab
    have e2 : P s * (gradeUp P Z * gradeDown P Z) * P r = 0 :=
      offdiag_block_gradeUp_gradeDown hP Z hab
    have e3 : P s * (gradeDown P Z * gradeUp P Z) * P r = 0 :=
      offdiag_block_gradeDown_gradeUp hP Z hab
    rw [e1, e2, e3]
    simp only [add_zero, zero_add]
    have hone : P s * (1 : Matrix (Cube n) (Cube n) ℂ) * P r = 0 := by
      rw [Matrix.mul_one]; exact hP.orthogonal s r hab
    rw [hone]

/-- `A^2 + B * B^* + B^* * B = 1` for self-adjoint `Z`. -/
theorem gradeDiag_sq_add (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    gradeDiag P Z * gradeDiag P Z + gradeUp P Z * (gradeUp P Z).conjTranspose +
      (gradeUp P Z).conjTranspose * gradeUp P Z = 1 := by
  rw [← gradeDown_eq_conjTranspose_gradeUp hP Z hZ]
  exact gradeDiag_sq_add_down hP Z hZ2 htri


/-- The centered grading is self-adjoint (real weights, self-adjoint projections). -/
theorem centeredGrading_conjTranspose (hP : OrthogonalProjectionFamily P) :
    (centeredGrading P).conjTranspose = centeredGrading P := by
  simp only [centeredGrading, matrixGrading, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_smul, hP.conjTranspose_eq]
  apply Finset.sum_congr rfl
  intro k _
  simp

/-- The commutator `[M, Z]` for the centered grading equals `B - D` where
`B` is the grade-(+1) part and `D` the grade-(-1) part. -/
theorem commutator_eq_gradeUp_sub_gradeDown (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (htri : BlockTridiagonal P Z) :
    centeredGrading P * Z - Z * centeredGrading P =
      gradeUp P Z - gradeDown P Z := by
  classical
  have hdeg : degreeGrading P * Z - Z * degreeGrading P =
      gradeUp P Z - gradeDown P Z := by
    apply projection_block_ext hP
    intro r s
    have hblock : P s * (degreeGrading P * Z - Z * degreeGrading P) * P r =
        (((s.val : ℝ) - (r.val : ℝ) : ℝ) : ℂ) • (P s * Z * P r) :=
      projection_commutator hP (fun k => (k.val : ℝ)) Z r s
    rw [hblock, Matrix.mul_sub, Matrix.sub_mul, gradeUp_block hP, gradeDown_block hP]
    by_cases h1 : s.val = r.val + 1
    · have hw : (s.val : ℝ) - (r.val : ℝ) = (1 : ℝ) := by
        have hcast : (s.val : ℝ) = (r.val : ℝ) + 1 := by exact_mod_cast h1
        linarith
      rw [if_pos h1, if_neg (by omega : ¬ r.val = s.val + 1), hw]
      simp
    · by_cases h2 : r.val = s.val + 1
      · have hw : (s.val : ℝ) - (r.val : ℝ) = (-1 : ℝ) := by
          have hcast : (r.val : ℝ) = (s.val : ℝ) + 1 := by exact_mod_cast h2
          linarith
        rw [if_neg h1, if_pos h2, hw]
        simp
      · rw [if_neg h1, if_neg h2, sub_zero]
        by_cases hsr : s = r
        · subst r
          have hw : (s.val : ℝ) - (s.val : ℝ) = (0 : ℝ) := by ring
          rw [hw]
          simp
        · have hfar : r.val + 1 < s.val ∨ s.val + 1 < r.val := by
            by_cases hlt : r.val < s.val
            · left; omega
            · right; omega
          rw [htri r s hfar]
          simp
  have hcen := centeredGrading_eq hP
  rw [hcen]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one]
  -- scalar part cancels: (c • 1) * Z - Z * (c • 1) = 0
  have hgoal : degreeGrading P * Z - ((((n : ℝ) / 2 : ℝ) : ℂ)) • Z -
      (Z * degreeGrading P - ((((n : ℝ) / 2 : ℝ) : ℂ)) • Z) =
      degreeGrading P * Z - Z * degreeGrading P := by abel
  rw [hgoal]
  exact hdeg

/-- Giraudin's identity: `(Z * M * Z - M)^2 = 1 - A^2`. -/
theorem grade_conjugate_sq_eq (hP : OrthogonalProjectionFamily P)
    (Z : Matrix (Cube n) (Cube n) ℂ) (hZ : Z.conjTranspose = Z) (hZ2 : Z * Z = 1)
    (htri : BlockTridiagonal P Z) :
    (Z * centeredGrading P * Z - centeredGrading P) *
        (Z * centeredGrading P * Z - centeredGrading P) =
      1 - gradeDiag P Z * gradeDiag P Z := by
  classical
  set M := centeredGrading P with hMdef
  set A := gradeDiag P Z with hAdef
  set B := gradeUp P Z with hBdef
  set D := gradeDown P Z with hDdef
  have hMs : M.conjTranspose = M := centeredGrading_conjTranspose hP
  have hB2 : B * B = 0 := gradeUp_mul_self hP Z hZ2 htri
  have hD2 : D * D = 0 := gradeDown_mul_self hP Z hZ hZ2 htri
  have hshift0 : A * A + B * D + D * B = 1 := gradeDiag_sq_add_down hP Z hZ2 htri
  have hcomm : M * Z - Z * M = B - D := commutator_eq_gradeUp_sub_gradeDown hP Z htri
  have hGself : (Z * M * Z - M).conjTranspose = Z * M * Z - M := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hZ, hMs, Matrix.mul_assoc]
  have hGfac : Z * M * Z - M = Z * (M * Z - Z * M) := by
    rw [Matrix.mul_sub]
    have htmp : Z * (Z * M) = M := by
      rw [← Matrix.mul_assoc, hZ2, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    rw [show Z * (M * Z) = Z * M * Z from (Matrix.mul_assoc Z M Z).symm, htmp]
  have hG2 : (Z * M * Z - M) * (Z * M * Z - M) = (B - D).conjTranspose * (B - D) := by
    calc (Z * M * Z - M) * (Z * M * Z - M)
        = (Z * M * Z - M).conjTranspose * (Z * M * Z - M) := by rw [hGself]
      _ = (Z * (M * Z - Z * M)).conjTranspose * (Z * (M * Z - Z * M)) := by rw [hGfac]
      _ = (M * Z - Z * M).conjTranspose * (M * Z - Z * M) := by
          rw [Matrix.conjTranspose_mul, hZ]
          have hassoc : (M * Z - Z * M).conjTranspose * Z * (Z * (M * Z - Z * M)) =
              (M * Z - Z * M).conjTranspose * ((Z * Z) * (M * Z - Z * M)) := by
            simp only [Matrix.mul_assoc]
          rw [hassoc, hZ2, Matrix.one_mul]
      _ = (B - D).conjTranspose * (B - D) := by rw [hcomm]
  have hCstar : (B - D).conjTranspose = D - B := by
    have e1 : B.conjTranspose = D := (gradeDown_eq_conjTranspose_gradeUp hP Z hZ).symm
    have e2 : D.conjTranspose = B := by
      have h := congrArg Matrix.conjTranspose (gradeUp_conjTranspose hP Z hZ)
      simp only [Matrix.conjTranspose_conjTranspose] at h
      exact h.symm
    rw [Matrix.conjTranspose_sub, e1, e2]
  rw [hG2, hCstar]
  have hexp : (D - B) * (B - D) = B * D + D * B := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]
    rw [hB2, hD2]
    simp only [sub_zero, zero_sub, add_zero]
    abel
  rw [hexp]
  have : B * D + D * B = 1 - A * A := by
    have h := hshift0
    -- A*A + B*D + D*B = 1  ⇒  B*D + D*B = 1 - A*A
    rw [← h]
    abel
  exact this


/-- Entries of `Z * M * Z - M` for the coordinate sign matrix `Z_i`. -/
theorem grade_conjugate_sub_apply (M : Matrix (Cube n) (Cube n) ℂ) (i : Fin n)
    (x y : Cube n) :
    (coordinateSignMatrix i * M * coordinateSignMatrix i - M) x y =
      (((cubeCoord x i * cubeCoord y i : ℝ) : ℂ) - 1) * M x y := by
  classical
  simp only [coordinateSignMatrix, signMatrix, Matrix.sub_apply, Matrix.mul_diagonal,
    Matrix.diagonal_mul]
  push_cast
  ring

/-- Squared norm of `z * conj z` form: `z * (starRingEnd ℂ) z = (‖z‖^2 : ℂ)`. -/
theorem mul_conj_eq_normSq_cast (z : ℂ) :
    z * (starRingEnd ℂ) z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  exact mul_comm _ _

/-- Diagonal identity (Giraudin eq. 2): summing `‖G_i x y‖^2` over `y` gives
`1 - ∑ y, ‖A_i x y‖^2`, and `‖G_i x y‖^2 = 4‖M x y‖^2` when `x_i ≠ y_i`, else `0`. -/
theorem diag_identity (hP : OrthogonalProjectionFamily P)
    (i : Fin n) (htri : BlockTridiagonal P (coordinateSignMatrix i)) (x : Cube n) :
    (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
        4 * ‖centeredGrading P x y‖ ^ 2)) =
      1 - ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2 := by
  classical
  set Z := coordinateSignMatrix i with hZdef
  set M := centeredGrading P with hMdef
  set A := gradeDiag P Z with hAdef
  have hZ : Z.conjTranspose = Z := coordinateSignMatrix_conjTranspose i
  have hZ2 : Z * Z = 1 := coordinateSignMatrix_mul_self i
  have hMs : M.conjTranspose = M := centeredGrading_conjTranspose hP
  have hAs : A.conjTranspose = A := gradeDiag_conjTranspose hP Z hZ
  have hG2 := grade_conjugate_sq_eq hP Z hZ hZ2 htri
  have hGself : (Z * M * Z - M).conjTranspose = Z * M * Z - M := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hZ, hMs, Matrix.mul_assoc]
  have htermG : ∀ y : Cube n, (Z * M * Z - M) x y * (Z * M * Z - M) y x =
      ((‖(Z * M * Z - M) x y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have h := congrArg (fun X : Matrix (Cube n) (Cube n) ℂ => X y x) hGself
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h]
    exact mul_conj_eq_normSq_cast _
  have htermA : ∀ y : Cube n, A x y * A y x = ((‖A x y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    have h := congrArg (fun X : Matrix (Cube n) (Cube n) ℂ => X y x) hAs
    simp only [Matrix.conjTranspose_apply] at h
    rw [← h]
    exact mul_conj_eq_normSq_cast _
  have hdiag := congrArg (fun X : Matrix (Cube n) (Cube n) ℂ => X x x) hG2
  rw [Matrix.mul_apply, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.mul_apply] at hdiag
  rw [Finset.sum_congr rfl (fun y _ => htermG y),
    Finset.sum_congr rfl (fun y _ => htermA y)] at hdiag
  have hdiagR : (∑ y : Cube n, ‖(Z * M * Z - M) x y‖ ^ 2 : ℝ) =
      1 - ∑ y : Cube n, ‖A x y‖ ^ 2 := by
    have hcast : ((∑ y : Cube n, ‖(Z * M * Z - M) x y‖ ^ 2 : ℝ) : ℂ) =
        ((1 - ∑ y : Cube n, ‖A x y‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast hdiag
    exact_mod_cast hcast
  rw [← hdiagR]
  apply Finset.sum_congr rfl
  intro y _
  have hentry := grade_conjugate_sub_apply M i x y
  rcases cubeCoord_cases x i with hx | hx <;> rcases cubeCoord_cases y i with hy | hy
  · rw [if_pos (by rw [hx, hy]), hentry]
    simp [hx, hy]
  · rw [if_neg (by rw [hx, hy]; norm_num), hentry]
    have e1 : (((cubeCoord x i * cubeCoord y i : ℝ) : ℂ) - 1) = (-2 : ℂ) := by
      rw [hx, hy]; norm_num
    rw [e1]
    simp [norm_mul]
    ring
  · rw [if_neg (by rw [hx, hy]; norm_num), hentry]
    have e1 : (((cubeCoord x i * cubeCoord y i : ℝ) : ℂ) - 1) = (-2 : ℂ) := by
      rw [hx, hy]; norm_num
    rw [e1]
    simp [norm_mul]
    ring
  · rw [if_pos (by rw [hx, hy]), hentry]
    simp [hx, hy]


/-- Cube coordinates: `cubeCoord x i = cubeCoord y i ↔ x i = y i`. -/
theorem cubeCoord_eq_iff {n : ℕ} (x y : Cube n) (i : Fin n) :
    cubeCoord x i = cubeCoord y i ↔ x i = y i := by
  cases hx : x i <;> cases hy : y i <;> norm_num [cubeCoord, hx, hy]

/-- Identity (3): diagonal mass of `M` equals quarter of total grade-diagonal
coordinate mass plus excess distance mass. -/
theorem diagonal_mass_identity (hP : OrthogonalProjectionFamily P)
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (htotal : hsNormSq (centeredGrading P) = (n : ℝ) * (2 : ℝ) ^ n / 4) :
    (∑ x : Cube n, ‖centeredGrading P x x‖ ^ 2) =
      (1 / 4) * (∑ i : Fin n, hsNormSq (gradeDiag P (coordinateSignMatrix i))) +
      ∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ((hammingDist x y : ℝ) - 1) * ‖centeredGrading P x y‖ ^ 2 else 0) := by
  classical
  set M := centeredGrading P with hMdef
  have hsum : (∑ i : Fin n, ∑ x : Cube n,
      (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
        4 * ‖M x y‖ ^ 2))) =
      (∑ i : Fin n, ∑ x : Cube n,
        (1 - ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2)) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro x _
    exact diag_identity hP i (htri i) x
  -- RHS computation
  have hRHS : (∑ i : Fin n, ∑ x : Cube n,
      (1 - ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2)) =
      (n : ℝ) * (2 : ℝ) ^ n -
        (∑ i : Fin n, hsNormSq (gradeDiag P (coordinateSignMatrix i))) := by
    simp_rw [Finset.sum_sub_distrib]
    congr 1
    simp
  -- LHS computation via coordinate commutator identity (reused)
  have hLHS : (∑ i : Fin n, ∑ x : Cube n,
      (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
        4 * ‖M x y‖ ^ 2))) =
      4 * (∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) := by
    have hswap : (∑ i : Fin n, ∑ x : Cube n,
        (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
          4 * ‖M x y‖ ^ 2))) =
        ∑ x : Cube n, ∑ y : Cube n, ∑ i : Fin n,
          (if x i ≠ y i then (4 : ℝ) * ‖M x y‖ ^ 2 else 0) := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun i x => ∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
          4 * ‖M x y‖ ^ 2))]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro i _
      by_cases hxy : x i = y i
      · have hc : cubeCoord x i = cubeCoord y i := (cubeCoord_eq_iff x y i).mpr hxy
        rw [if_pos hc, if_neg (by exact fun h => h hxy)]
      · have hc : cubeCoord x i ≠ cubeCoord y i := fun h => hxy ((cubeCoord_eq_iff x y i).mp h)
        rw [if_neg hc, if_pos hxy]
    rw [hswap]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    have hcc := sum_coordinate_commutator_sq_norm M x y
    simp_rw [coordinate_commutator_sq_norm] at hcc
    calc (∑ i : Fin n, (if x i ≠ y i then (4 : ℝ) * ‖M x y‖ ^ 2 else 0))
        = ∑ i : Fin n, (if x i ≠ y i then (4 : ℝ) else 0) * ‖M x y‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hxy : x i ≠ y i
          · rw [if_pos hxy, if_pos hxy]
          · rw [if_neg hxy, if_neg hxy]
            simp
      _ = 4 * (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 := hcc
      _ = 4 * ((hammingDist x y : ℝ) * ‖M x y‖ ^ 2) := by ring
  rw [hLHS, hRHS] at hsum
  -- hsum : 4 * ∑ rho*w = n*2^n - S.  htotal: ∑ w = n*2^n/4.
  have htot : (∑ x : Cube n, ∑ y : Cube n, ‖M x y‖ ^ 2) = (n : ℝ) * (2 : ℝ) ^ n / 4 := htotal
  -- Split distance sum by rho = 0, 1, ≥2.
  have hsplit : (∑ x : Cube n, ∑ y : Cube n, (hammingDist x y : ℝ) * ‖M x y‖ ^ 2) =
      (∑ x : Cube n, ∑ y : Cube n,
        (if hammingDist x y = 1 then ‖M x y‖ ^ 2 else 0)) +
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h1 : hammingDist x y = 1
    · rw [if_pos h1, if_neg (by omega : ¬ 2 ≤ hammingDist x y), h1]
      simp
    · by_cases h0 : hammingDist x y = 0
      · rw [if_neg h1, if_neg (by omega : ¬ 2 ≤ hammingDist x y), h0]
        simp
      · have h2 : 2 ≤ hammingDist x y := by omega
        rw [if_neg h1, if_pos h2]
        simp
  have hsplit0 : (∑ x : Cube n, ∑ y : Cube n, ‖M x y‖ ^ 2) =
      (∑ x : Cube n, ‖M x x‖ ^ 2) +
      (∑ x : Cube n, ∑ y : Cube n,
        (if hammingDist x y = 1 then ‖M x y‖ ^ 2 else 0)) +
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0)) := by
    have hpt : ∀ x y : Cube n, ‖M x y‖ ^ 2 =
        (if x = y then ‖M x y‖ ^ 2 else 0) +
        (if hammingDist x y = 1 then ‖M x y‖ ^ 2 else 0) +
        (if 2 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0) := by
      intro x y
      by_cases hxy : x = y
      · subst y
        rw [if_pos rfl, if_neg (by simp : ¬ hammingDist x x = 1),
          if_neg (by simp : ¬ 2 ≤ hammingDist x x)]
        simp [hammingDist]
      · rw [if_neg hxy]
        by_cases h1 : hammingDist x y = 1
        · rw [if_pos h1, if_neg (by omega : ¬ 2 ≤ hammingDist x y)]
          simp
        · have h2 : 2 ≤ hammingDist x y := by
            have hpos : 0 < hammingDist x y := by
              by_contra hc
              push_neg at hc
              apply hxy
              exact hammingDist_eq_zero.mp (Nat.eq_zero_of_le_zero hc)
            omega
          rw [if_neg h1, if_pos h2]
          simp
    rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpt x y))]
    simp_rw [Finset.sum_add_distrib]
    have hdiag : (∑ x : Cube n, ∑ y : Cube n, (if x = y then ‖M x y‖ ^ 2 else 0)) =
        ∑ x : Cube n, ‖M x x‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · rw [if_pos rfl]
      · intro b _ hb
        rw [if_neg (fun h => hb h.symm)]
      · simp
    rw [hdiag, add_assoc]
  -- Combine: from hsum and htot, solve for diagonal mass.
  have hSnn : (0:ℝ) ≤ ∑ i : Fin n, hsNormSq (gradeDiag P (coordinateSignMatrix i)) :=
    Finset.sum_nonneg fun i _ => hsNormSq_nonneg _
  -- abbreviations
  set S1 := (∑ x : Cube n, ∑ y : Cube n,
    (if hammingDist x y = 1 then ‖M x y‖ ^ 2 else 0)) with hS1def
  set S2 := (∑ x : Cube n, ∑ y : Cube n,
    (if 2 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0)) with hS2def
  set S2w := (∑ x : Cube n, ∑ y : Cube n,
    (if 2 ≤ hammingDist x y then (hammingDist x y : ℝ) * ‖M x y‖ ^ 2 else 0)) with hS2wdef
  set A0 := (∑ x : Cube n, ‖M x x‖ ^ 2) with hA0def
  have hexcess : (∑ x : Cube n, ∑ y : Cube n,
      (if 2 ≤ hammingDist x y then ((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2 else 0)) =
      S2w - S2 := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases h2 : 2 ≤ hammingDist x y
    · rw [if_pos h2, if_pos h2, if_pos h2]
      ring
    · rw [if_neg h2, if_neg h2, if_neg h2]
      simp
  rw [hsplit] at hsum
  rw [hexcess]
  try simp only [← hS1def, ← hS2def, ← hS2wdef, ← hA0def] at hsum hsplit0 htot ⊢
  linarith [hsum, htot, hsplit0]


/-- The square argument (Giraudin Step 3): if `x, y` differ exactly at `i, j`
and `h x ≠ h y`, then `ν(x,y) + ν(y,x) ≥ 2`. -/
theorem square_argument {h : Cube n → ℝ} {x y : Cube n} {i j : Fin n} (hij : i ≠ j)
    (hxi : x i ≠ y i) (hxj : x j ≠ y j)
    (hxy : ∀ k, x k ≠ y k → k = i ∨ k = j) (hne : h x ≠ h y) :
    (2 : ℝ) ≤ (∑ k : Fin n, (if x k ≠ y k ∧ h (flip k x) ≠ h x then (1 : ℝ) else 0)) +
      (∑ k : Fin n, (if x k ≠ y k ∧ h (flip k y) ≠ h y then (1 : ℝ) else 0)) := by
  classical
  have hsum_eq : ∀ z : Cube n, (∑ k : Fin n,
      (if x k ≠ y k ∧ h (flip k z) ≠ h z then (1 : ℝ) else 0)) =
      (if h (flip i z) ≠ h z then (1 : ℝ) else 0) +
      (if h (flip j z) ≠ h z then (1 : ℝ) else 0) := by
    intro z
    have hsubset : (∑ k ∈ ({i, j} : Finset (Fin n)),
        (if x k ≠ y k ∧ h (flip k z) ≠ h z then (1 : ℝ) else 0)) =
        ∑ k : Fin n, (if x k ≠ y k ∧ h (flip k z) ≠ h z then (1 : ℝ) else 0) := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      obtain ⟨hki, hkj⟩ := hk
      have hnot : ¬ (x k ≠ y k ∧ h (flip k z) ≠ h z) := by
        intro hc
        rcases hxy k hc.1 with h | h
        · exact hki h
        · exact hkj h
      rw [if_neg hnot]
    rw [← hsubset, Finset.sum_pair hij]
    have ei : (if x i ≠ y i ∧ h (flip i z) ≠ h z then (1 : ℝ) else 0) =
        (if h (flip i z) ≠ h z then (1 : ℝ) else 0) := by
      by_cases hc : h (flip i z) ≠ h z
      · rw [if_pos hc, if_pos ⟨hxi, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    have ej : (if x j ≠ y j ∧ h (flip j z) ≠ h z then (1 : ℝ) else 0) =
        (if h (flip j z) ≠ h z then (1 : ℝ) else 0) := by
      by_cases hc : h (flip j z) ≠ h z
      · rw [if_pos hc, if_pos ⟨hxj, hc⟩]
      · rw [if_neg hc, if_neg (fun h => hc h.2)]
    rw [ei, ej]
  have hflipi : flip i y = flip j x := by
    funext k
    by_cases hki : k = i
    · subst k
      rw [flip_apply_same, flip_apply_ne j x i hij]
      cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
    · by_cases hkj : k = j
      · subst k
        rw [flip_apply_ne i y j hij.symm, flip_apply_same]
        cases hxj' : x j <;> cases hyj' : y j <;> simp [hxj', hyj'] at hxj ⊢
      · have hxyk : x k = y k := by
          by_contra hc
          rcases hxy k hc with h | h
          · exact hki h
          · exact hkj h
        rw [flip_apply_ne i y k hki, flip_apply_ne j x k hkj, hxyk]
  have hflipj : flip j y = flip i x := by
    funext k
    by_cases hkj : k = j
    · subst k
      rw [flip_apply_same, flip_apply_ne i x j hij.symm]
      cases hxj' : x j <;> cases hyj' : y j <;> simp [hxj', hyj'] at hxj ⊢
    · by_cases hki : k = i
      · subst k
        rw [flip_apply_ne j y i hij, flip_apply_same]
        cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
      · have hxyk : x k = y k := by
          by_contra hc
          rcases hxy k hc with h | h
          · exact hki h
          · exact hkj h
        rw [flip_apply_ne j y k hkj, flip_apply_ne i x k hki, hxyk]
  rw [hsum_eq x, hsum_eq y, hflipi, hflipj]
  have key : ∀ hx hy a b : ℝ, hx ≠ hy →
      (2 : ℝ) ≤ (if a ≠ hx then (1 : ℝ) else 0) + (if b ≠ hx then (1 : ℝ) else 0) +
        ((if b ≠ hy then (1 : ℝ) else 0) + (if a ≠ hy then (1 : ℝ) else 0)) := by
    intro hx hy a b hne'
    by_cases h1 : a = hx <;> by_cases h2 : b = hx <;> by_cases h3 : b = hy <;>
      by_cases h4 : a = hy <;> simp_all <;> linarith
  exact key (h x) (h y) (h (flip i x)) (h (flip j x)) hne


/-- `hammingDist` as a sum of indicators. -/
theorem hammingDist_eq_sum_ind (x y : Cube n) :
    (hammingDist x y : ℝ) = ∑ i : Fin n, (if x i ≠ y i then (1 : ℝ) else 0) := by
  classical
  simp only [hammingDist, Finset.card_eq_sum_ones, Finset.sum_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : x i ≠ y i <;> simp [h]

/-- `ν(x,y) + ν'(x,y) = ρ(x,y)` where `ν` counts unequal slots among differing
coordinates and `ν'` counts equal slots. -/
theorem nu_add_nuprime (h : Cube n → ℝ) (x y : Cube n) :
    (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
    (∑ i : Fin n, (if x i ≠ y i ∧ h x = h (flip i x) then (1 : ℝ) else 0)) =
      (hammingDist x y : ℝ) := by
  rw [← Finset.sum_add_distrib, hammingDist_eq_sum_ind]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hdiff : x i ≠ y i <;> by_cases heq : h x = h (flip i x) <;> simp_all [eq_comm]


/-- Neighbor reindexing: summing over `y` at distance 1 from `x` equals summing
over coordinates of the flipped values. -/
theorem sum_dist_one_eq_sum_flip
    (x : Cube n) (f : Cube n → ℝ) :
    (∑ y : Cube n, (if hammingDist x y = 1 then f y else 0)) =
      ∑ i : Fin n, f (flip i x) := by
  classical
  have hbij : ∀ y : Cube n, hammingDist x y = 1 ↔ ∃ i : Fin n, flip i x = y := by
    intro y
    constructor
    · intro hy
      have hne : (Finset.univ.filter fun i => x i ≠ y i).card = 1 := hy
      rw [Finset.card_eq_one] at hne
      obtain ⟨i, hi⟩ := hne
      refine ⟨i, ?_⟩
      funext k
      by_cases hk : k = i
      · subst k
        rw [flip_apply_same]
        have hxi : x i ≠ y i := by
          have : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by rw [hi]; simp
          exact (Finset.mem_filter.mp this).2
        cases h1 : x i <;> cases h2 : y i <;> simp [h1, h2] at hxi ⊢
      · rw [flip_apply_ne i x k hk]
        have hnot : k ∉ Finset.univ.filter (fun i => x i ≠ y i) := by
          rw [hi]
          simp [hk]
        have : ¬ (x k ≠ y k) := by
          by_contra hc
          exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hc⟩)
        exact not_not.mp this
    · rintro ⟨i, rfl⟩
      exact hammingDist_flip i x
  rw [← Finset.sum_filter (p := fun y => hammingDist x y = 1)]
  symm
  apply Finset.sum_bij (fun i _ => flip i x)
  · intro i _
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (hbij (flip i x)).mpr ⟨i, rfl⟩⟩
  · intro i _ j _ hij
    exact flip_injective_direction x hij
  · intro y hy
    rw [Finset.mem_filter] at hy
    obtain ⟨i, hi⟩ := (hbij y).mp hy.2
    exact ⟨i, Finset.mem_univ i, hi⟩
  · intro i _
    rfl


/-- Giraudin's edge comparison with constant 3/2 (Lemma 3). -/
theorem edge_recovery_three_half (hP : OrthogonalProjectionFamily P)
    (htri : ∀ i : Fin n, BlockTridiagonal P (coordinateSignMatrix i))
    (htotal : hsNormSq (centeredGrading P) = (n : ℝ) * (2 : ℝ) ^ n / 4)
    (h : Cube n → ℝ) (hh : ∀ x, h x = 1 ∨ h x = -1) :
    ((orderedConstantEdges h).card : ℝ) ≤
      (3 / 2) * hsNormSq (centeredGrading P * signMatrix h + signMatrix h * centeredGrading P) := by
  classical
  set M := centeredGrading P with hMdef
  -- Shorthands as plain local definitions via `let` are avoided; we write sums explicitly.
  have hMs : M.conjTranspose = M := centeredGrading_conjTranspose hP
  have hwsym : ∀ x y : Cube n, ‖M y x‖ ^ 2 = ‖M x y‖ ^ 2 := by
    intro x y
    have hxy := congrArg (fun X : Matrix (Cube n) (Cube n) ℂ => X y x) hMs
    simp only [Matrix.conjTranspose_apply] at hxy
    rw [← hxy]
    simp [Complex.norm_conj]
  -- Step E4: T = 4*(A0+Ah+Fh), proved below as hT4.
  have hT4 : hsNormSq (M * signMatrix h + signMatrix h * M) =
      4 * ((∑ x : Cube n, ‖M x x‖ ^ 2) +
        (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ‖M x (flip i x)‖ ^ 2) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0))) := by
    have hentry : ∀ x y : Cube n,
        ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 =
          (h x + h y) ^ 2 * ‖M x y‖ ^ 2 := by
      intro x y
      simp only [signMatrix, Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
        Matrix.diagonal_apply]
      have heq : M x y * (h y : ℂ) + (h x : ℂ) * M x y = (((h x + h y : ℝ) : ℂ)) * M x y := by
        push_cast
        ring
      rw [heq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hsignsq : ∀ x y : Cube n, (h x + h y) ^ 2 =
        (if h x = h y then (4 : ℝ) else 0) := by
      intro x y
      rcases hh x with hx | hx <;> rcases hh y with hy | hy <;> norm_num [hx, hy]
    have hsplit : hsNormSq (M * signMatrix h + signMatrix h * M) =
        (∑ x : Cube n, ∑ y : Cube n,
          (if hammingDist x y = 0 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if hammingDist x y = 1 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) := by
      simp only [hsNormSq]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h0 : hammingDist x y = 0
      · rw [if_pos h0, if_neg (by omega : ¬ hammingDist x y = 1),
          if_neg (by omega : ¬ 2 ≤ hammingDist x y)]
        simp
      · by_cases h1 : hammingDist x y = 1
        · rw [if_neg h0, if_pos h1, if_neg (by omega : ¬ 2 ≤ hammingDist x y)]
          simp
        · have h2 : 2 ≤ hammingDist x y := by omega
          rw [if_neg h0, if_neg h1, if_pos h2]
          simp
    rw [hsplit]
    have hpart0 : (∑ x : Cube n, ∑ y : Cube n,
        (if hammingDist x y = 0 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
        4 * (∑ x : Cube n, ‖M x x‖ ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single x]
      · rw [hammingDist_self, if_pos rfl, hentry, hsignsq]
        simp
      · intro b _ hb
        rw [if_neg]
        intro hdist
        exact hb (hammingDist_eq_zero.mp hdist).symm
      · simp
    have hpart1 : (∑ x : Cube n, ∑ y : Cube n,
        (if hammingDist x y = 1 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
        4 * (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ‖M x (flip i x)‖ ^ 2) := by
      rw [Finset.mul_sum]
      have hswap1 : (∑ x : Cube n, ∑ y : Cube n,
          (if hammingDist x y = 1 then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
          ∑ x : Cube n, ∑ i : Fin n, ‖(M * signMatrix h + signMatrix h * M) x (flip i x)‖ ^ 2 := by
        apply Finset.sum_congr rfl
        intro x _
        exact sum_dist_one_eq_sum_flip x _
      rw [hswap1, Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      rw [hentry, hsignsq]
      by_cases heq : h x = h (flip i x)
      · rw [if_pos heq, if_pos heq]
      · rw [if_neg heq, if_neg heq]
        simp
    have hpart2 : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ‖(M * signMatrix h + signMatrix h * M) x y‖ ^ 2 else 0)) =
        4 * (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h2 : 2 ≤ hammingDist x y
      · by_cases heq : h x = h y
        · rw [if_pos h2, if_pos ⟨h2, heq⟩, hentry, hsignsq, if_pos heq]
        · rw [if_pos h2, if_neg (fun hc => heq hc.2), hentry, hsignsq, if_neg heq]
          simp
      · rw [if_neg h2, if_neg (fun hc => h2 hc.1)]
        simp
    rw [hpart0, hpart1, hpart2]
    ring
  -- Step E1: the ordered-constant-edge count as a sum of ones over equal slots.
  have hE1 : ((orderedConstantEdges h).card : ℝ) =
      ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)), (1 : ℝ) := by
    rw [card_orderedConstantEdges]
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.card_eq_sum_ones]
    simp only [Nat.cast_sum, Nat.cast_one]
  -- Identity (3) with the grading folded to `M`.
  have hdiag := diagonal_mass_identity hP htri htotal
  rw [← hMdef] at hdiag
  -- Step E2: sum the diagonal identity over equal slots.
  have hslots : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
        (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
          4 * ‖M x y‖ ^ 2))) =
      ((orderedConstantEdges h).card : ℝ) -
        ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2 := by
    have step1 : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
            4 * ‖M x y‖ ^ 2))) =
        ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          (1 - ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro x _
      have hd := diag_identity hP i (htri i) x
      rw [← hMdef] at hd
      exact hd
    rw [step1, hE1]
    simp_rw [Finset.sum_sub_distrib]
  -- The slot-restricted grade-diagonal mass is at most the total grade-diagonal mass.
  have hslotA_le : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
        ∑ y : Cube n, ‖gradeDiag P (coordinateSignMatrix i) x y‖ ^ 2) ≤
      ∑ i : Fin n, hsNormSq (gradeDiag P (coordinateSignMatrix i)) := by
    apply Finset.sum_le_sum
    intro i _
    simp only [hsNormSq]
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro x _ _
    exact Finset.sum_nonneg fun y _ => by positivity
  have hSnn : 0 ≤ ∑ i : Fin n, hsNormSq (gradeDiag P (coordinateSignMatrix i)) :=
    Finset.sum_nonneg fun i _ => hsNormSq_nonneg _
  have hAh : 0 ≤ ∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
      ‖M x (flip i x)‖ ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun x _ => by positivity
  have hFh : 0 ≤ ∑ x : Cube n, ∑ y : Cube n,
      (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0) :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => by split_ifs <;> positivity
  -- Step E3: the slot sum decomposes into the distance-1 term plus the ν' mass.
  have hpair2 : ∀ x y : Cube n,
      (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ))) =
        (if hammingDist x y = 1 then (if h x = h y then ‖M x y‖ ^ 2 else 0) else 0) +
        (if 2 ≤ hammingDist x y then
          (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2
         else 0) := by
    intro x y
    by_cases h1 : hammingDist x y = 1
    · rw [if_pos h1, if_neg (by omega : ¬ 2 ≤ hammingDist x y), add_zero]
      have hcard : (Finset.univ.filter fun i => x i ≠ y i).card = 1 := h1
      rw [Finset.card_eq_one] at hcard
      obtain ⟨i, hi⟩ := hcard
      have hxi : x i ≠ y i := by
        have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by rw [hi]; simp
        exact (Finset.mem_filter.mp hmem).2
      have honly : ∀ k : Fin n, x k ≠ y k → k = i := by
        intro k hk
        by_contra hki
        have hmem : k ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
        rw [hi] at hmem
        exact hki (Finset.mem_singleton.mp hmem)
      have hflipy : flip i x = y := by
        funext k
        by_cases hk : k = i
        · subst k
          rw [flip_apply_same]
          cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
        · rw [flip_apply_ne i x k hk]
          have hc : ¬ (x k ≠ y k) := fun hc => hk (honly k hc)
          exact not_not.mp hc
      calc (∑ k : Fin n, (if h x = h (flip k x) ∧ x k ≠ y k then ‖M x y‖ ^ 2 else (0 : ℝ)))
          = ∑ k ∈ ({i} : Finset (Fin n)),
              (if h x = h (flip k x) ∧ x k ≠ y k then ‖M x y‖ ^ 2 else (0 : ℝ)) := by
            symm
            apply Finset.sum_subset (Finset.subset_univ _)
            intro k _ hk
            rw [Finset.mem_singleton] at hk
            rw [if_neg]
            rintro ⟨-, hkd⟩
            exact hk (honly k hkd)
        _ = (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ)) := by
            rw [Finset.sum_singleton]
        _ = (if h x = h y then ‖M x y‖ ^ 2 else 0) := by
            rw [hflipy]
            by_cases heq : h x = h y
            · rw [if_pos heq, if_pos ⟨heq, hxi⟩]
            · rw [if_neg heq, if_neg (fun hc => heq hc.1)]
    · rw [if_neg h1]
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2]
        have hfactor : (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ))) =
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2 := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro i _
          by_cases hc : h x = h (flip i x) ∧ x i ≠ y i
          · rw [if_pos hc, if_pos hc]; ring
          · rw [if_neg hc, if_neg hc]; ring
        rw [hfactor]
        ring
      · have h0 : hammingDist x y = 0 := by omega
        have hxy : x = y := hammingDist_eq_zero.mp h0
        subst y
        rw [if_neg h2, add_zero]
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨-, hdi⟩
        exact hdi (by simp)
  -- Helper: at distance 1, a differing coordinate determines the flip.
  have hdiff1 : ∀ (x y : Cube n) (i : Fin n), hammingDist x y = 1 → x i ≠ y i →
      flip i x = y := by
    intro x y i h1 hxi
    funext k
    by_cases hk : k = i
    · subst k
      rw [flip_apply_same]
      cases hxi' : x i <;> cases hyi' : y i <;> simp [hxi', hyi'] at hxi ⊢
    · rw [flip_apply_ne i x k hk]
      have hcard : (Finset.univ.filter fun i => x i ≠ y i).card = 1 := h1
      rw [Finset.card_eq_one] at hcard
      obtain ⟨j, hj⟩ := hcard
      have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      rw [hj] at hmem
      have hij : i = j := Finset.mem_singleton.mp hmem
      have hnot : k ∉ Finset.univ.filter (fun i => x i ≠ y i) := by
        rw [hj]
        simp only [Finset.mem_singleton]
        exact fun hkj => hk (by rw [hkj, hij])
      have hc : ¬ (x k ≠ y k) :=
        fun hc => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hc⟩)
      exact not_not.mp hc
  -- Inner coordinate sum with the flip excluded (used in E3b).
  have hinner : ∀ x y : Cube n,
      (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else (0 : ℝ))) =
        (if 2 ≤ hammingDist x y then
          (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2
         else 0) := by
    intro x y
    by_cases h2 : 2 ≤ hammingDist x y
    · rw [if_pos h2]
      have hne1 : hammingDist x y ≠ 1 := by omega
      have hpoint : ∀ i : Fin n,
          (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else (0 : ℝ)) =
          (if h x = h (flip i x) ∧ x i ≠ y i then ‖M x y‖ ^ 2 else (0 : ℝ)) := by
        intro i
        have hne : y ≠ flip i x := by
          intro heq
          have hd : hammingDist x y = 1 := by
            rw [heq]
            exact hammingDist_flip i x
          omega
        by_cases hc : h x = h (flip i x) ∧ x i ≠ y i
        · rw [if_pos ⟨hc.1, hc.2, hne⟩, if_pos hc]
        · rw [if_neg (fun hc' => hc ⟨hc'.1, hc'.2.1⟩), if_neg hc]
      rw [Finset.sum_congr rfl (fun i _ => hpoint i)]
      have hp := hpair2 x y
      rw [if_neg hne1, if_pos h2, zero_add] at hp
      exact hp
    · rw [if_neg h2]
      by_cases h1 : hammingDist x y = 1
      · apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨-, hdi, hne⟩
        exact hne (hdiff1 x y i h1 hdi).symm
      · have h0 : hammingDist x y = 0 := by omega
        have hxy : x = y := hammingDist_eq_zero.mp h0
        subst y
        apply Finset.sum_eq_zero
        intro i _
        rw [if_neg]
        rintro ⟨-, hdi, -⟩
        exact hdi (by simp)
  -- Step E3b: the slot sum equals 4·(A_h + ν'-mass at distance ≥ 2).
  have hE3b : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
        (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else
          4 * ‖M x y‖ ^ 2))) =
      4 * ((∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ‖M x (flip i x)‖ ^ 2) +
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) *
              ‖M x y‖ ^ 2 else 0))) := by
    have hpoint : ∀ (i : Fin n) (x : Cube n) (hy : h x = h (flip i x)) (y : Cube n),
        (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2) =
          (if y = flip i x ∧ h x = h (flip i x) then (4 : ℝ) * ‖M x (flip i x)‖ ^ 2 else 0) +
          (4 * (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) := by
      intro i x hy y
      by_cases hdy : y = flip i x
      · subst y
        have hcc : cubeCoord x i ≠ cubeCoord (flip i x) i := by
          have h1 : cubeCoord (flip i x) i = -cubeCoord x i := cubeCoord_flip_same x i
          rcases cubeCoord_cases x i with hc | hc <;> rw [h1, hc] <;> norm_num
        rw [if_neg hcc, if_pos ⟨rfl, hy⟩, if_neg (fun hc => hc.2.2 rfl)]
        ring
      · have hcciff : cubeCoord x i = cubeCoord y i ↔ x i = y i := cubeCoord_eq_iff x y i
        have hnotind : ¬ (y = flip i x ∧ h x = h (flip i x)) := fun hc => hdy hc.1
        rw [if_neg hnotind]
        by_cases hxy : x i = y i
        · have hnottri : ¬ (h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x) :=
            fun hc => hc.2.1 hxy
          rw [if_pos (hcciff.mpr hxy), if_neg hnottri]
          ring
        · have hnotccc : ¬ cubeCoord x i = cubeCoord y i := fun hc => hxy (hcciff.mp hc)
          rw [if_neg hnotccc, if_pos ⟨hy, hxy, hdy⟩]
          ring
    have hsumY : ∀ (i : Fin n) (x : Cube n) (hx : x ∈ Finset.univ.filter (fun x => h x = h (flip i x))),
        (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2)) =
          4 * ‖M x (flip i x)‖ ^ 2 +
          4 * (∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) := by
      intro i x hx
      have hy : h x = h (flip i x) := (Finset.mem_filter.mp hx).2
      rw [Finset.sum_congr rfl (fun y _ => hpoint i x hy y), Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_eq_single (flip i x)]
        · rw [if_pos ⟨rfl, hy⟩]
        · intro b _ hb
          rw [if_neg (fun hc => hb hc.1)]
        · simp
      · rw [Finset.mul_sum]
    -- Assemble over slots.
    have stepA : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2))) =
        4 * ((∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            ‖M x (flip i x)‖ ^ 2) +
          (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            ∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0))) := by
      have h1 : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            (4 * ‖M x (flip i x)‖ ^ 2 +
              4 * (∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)))) =
          (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            (∑ y : Cube n, (if cubeCoord x i = cubeCoord y i then (0 : ℝ) else 4 * ‖M x y‖ ^ 2))) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro x hx
        exact (hsumY i x hx).symm
      rw [← h1]
      simp_rw [Finset.sum_add_distrib]
      rw [mul_add]
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.mul_sum]
    -- Swap the triple sum into (x, y, i) order and apply `hinner`.
    have stepB : (∑ i : Fin n, ∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
          ∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) =
        ∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) *
              ‖M x y‖ ^ 2 else 0) := by
      have hfil : ∀ i : Fin n, (∑ x ∈ Finset.univ.filter (fun x => h x = h (flip i x)),
            ∑ y : Cube n, (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0)) =
          ∑ x : Cube n, ∑ y : Cube n,
            (if h x = h (flip i x) ∧ x i ≠ y i ∧ y ≠ flip i x then ‖M x y‖ ^ 2 else 0) := by
        intro i
        symm
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        by_cases hslot : h x = h (flip i x)
        · rw [if_pos hslot]
        · rw [if_neg hslot]
          apply Finset.sum_eq_zero
          intro y _
          exact if_neg (fun hc => hslot hc.1)
      rw [Finset.sum_congr rfl (fun i _ => hfil i)]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      exact hinner x y
    rw [stepA, stepB]
  -- Step E6a: pointwise bound for the symmetrized excess coefficient.
  have hpointbound : ∀ x y : Cube n,
      (if 2 ≤ hammingDist x y then
        ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
          (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
          (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else (0 : ℝ)) ≤
      (if 3 ≤ hammingDist x y then (2 : ℝ) * ‖M x y‖ ^ 2 else 0) := by
    intro x y
    by_cases h3 : 3 ≤ hammingDist x y
    · rw [if_pos h3, if_pos (by omega : 2 ≤ hammingDist x y)]
      have hnn1 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      have hnn2 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0) :=
        Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
      have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
      have hcoef : ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
            (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
            (if h x = h y then (2 : ℝ) else 0)) ≤ 2 := by
        by_cases heq : h x = h y
        · rw [if_pos heq]; linarith
        · rw [if_neg heq]; linarith
      have := mul_le_mul_of_nonneg_right hcoef hw
      linarith
    · rw [if_neg h3]
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2]
        have hd2 : hammingDist x y = 2 := by omega
        by_cases heq : h x = h y
        · rw [if_pos heq]
          have hnn1 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          have hnn2 : 0 ≤ ∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0) :=
            Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
          have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
          have : ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) - 2) *
              ‖M x y‖ ^ 2 ≤ 0 := by
            apply mul_nonpos_of_nonpos_of_nonneg _ hw
            linarith
          linarith
        · rw [if_neg heq]
          have hcard : (Finset.univ.filter fun i => x i ≠ y i).card = 2 := hd2
          rw [Finset.card_eq_two] at hcard
          obtain ⟨i, j, hij, hset⟩ := hcard
          have hxi : x i ≠ y i := by
            have hmem : i ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
              rw [hset]; simp
            exact (Finset.mem_filter.mp hmem).2
          have hxj : x j ≠ y j := by
            have hmem : j ∈ Finset.univ.filter (fun i => x i ≠ y i) := by
              rw [hset]; simp
            exact (Finset.mem_filter.mp hmem).2
          have hxy : ∀ k : Fin n, x k ≠ y k → k = i ∨ k = j := by
            intro k hk
            have hmem : k ∈ Finset.univ.filter (fun i => x i ≠ y i) :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
            rw [hset] at hmem
            simpa using hmem
          have hsq := square_argument hij hxi hxj hxy heq
          have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
          have hcoef : ((2 : ℝ) - ((∑ k : Fin n, (if x k ≠ y k ∧ h (flip k x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ k : Fin n, (if x k ≠ y k ∧ h (flip k y) ≠ h y then (1 : ℝ) else 0))) - 0) ≤ 0 := by
            linarith
          have := mul_nonpos_of_nonpos_of_nonneg hcoef hw
          linarith
      · rw [if_neg h2]
  -- Step E6b: symmetrization identity for the excess `R`.
  have hRdef : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) -
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) =
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
            (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
            (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) / 2 := by
    have hswap : (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) =
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro x _
      rw [hammingDist_comm y x, hwsym]
      congr 3
      apply Finset.sum_congr rfl
      intro i _
      by_cases hc : x i ≠ y i ∧ h (flip i x) ≠ h x
      · rw [if_pos hc, if_pos ⟨fun hne => hc.1 (by exact hne.symm), hc.2⟩]
      · rw [if_neg hc, if_neg (fun hc' => hc ⟨fun hne => hc'.1 (by exact hne.symm), hc'.2⟩)]
    have hpoint2 : ∀ x y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0) +
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)
        = (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
            (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
            (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0) +
          2 * (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0) := by
      intro x y
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2, if_pos h2, if_pos h2]
        by_cases heq : h x = h y
        · rw [if_pos heq, if_pos ⟨h2, heq⟩]
          ring
        · rw [if_neg heq, if_neg (fun hc => heq hc.2)]
          ring
      · have hnotconj : ¬ (2 ≤ hammingDist x y ∧ h x = h y) := fun hc => h2 hc.1
        rw [if_neg h2, if_neg h2, if_neg h2, if_neg hnotconj]
        ring
    have hsum2 : (∑ x : Cube n, ∑ y : Cube n,
          ((if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0) +
           (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0))) =
        (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
              (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) +
        2 * (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => hpoint2 x y))]
      simp_rw [Finset.sum_add_distrib]
      congr 1
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
    -- The ν-side sum plus its swap equals twice itself; split the merged sum.
    have hsplit2 : (∑ x : Cube n, ∑ y : Cube n,
          ((if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0) +
           (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0))) =
        2 * (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) := by
      simp_rw [Finset.sum_add_distrib]
      rw [hswap]
      ring
    linarith [hsum2, hsplit2]
  -- Step E6c: pointwise bound summed — the excess R is at most the ρ≥3 mass.
  have hRbound : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) -
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y ∧ h x = h y then ‖M x y‖ ^ 2 else 0)) ≤
      ∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0) := by
    rw [hRdef]
    have hle : (∑ x : Cube n, ∑ y : Cube n,
          (if 2 ≤ hammingDist x y then ((2 : ℝ) - ((∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) +
              (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i y) ≠ h y then (1 : ℝ) else 0))) -
              (if h x = h y then (2 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) ≤
        ∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then (2 : ℝ) * ‖M x y‖ ^ 2 else 0) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      exact hpointbound x y
    have hscale : (∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then (2 : ℝ) * ‖M x y‖ ^ 2 else 0)) =
        2 * (∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      by_cases h3 : 3 ≤ hammingDist x y
      · rw [if_pos h3, if_pos h3]
      · rw [if_neg h3, if_neg h3]
        ring
    linarith
  -- Step E6d: the ρ≥3 mass is at most half the (ρ−1) excess, hence at most A₀/2.
  have hrho3 : (∑ x : Cube n, ∑ y : Cube n, (if 3 ≤ hammingDist x y then ‖M x y‖ ^ 2 else 0)) ≤
      (1 / 2) * (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2 else 0)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro y _
    by_cases h3 : 3 ≤ hammingDist x y
    · have h2 : 2 ≤ hammingDist x y := by omega
      rw [if_pos h3, if_pos h2]
      have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
      have hρ : (3 : ℝ) ≤ (hammingDist x y : ℝ) := by exact_mod_cast h3
      have hcoef : (1 : ℝ) ≤ (1 / 2) * ((hammingDist x y : ℝ) - 1) := by linarith
      calc ‖M x y‖ ^ 2 = 1 * ‖M x y‖ ^ 2 := by ring
        _ ≤ ((1 / 2) * ((hammingDist x y : ℝ) - 1)) * ‖M x y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoef hw
        _ = (1 / 2) * (((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2) := by ring
    · rw [if_neg h3]
      by_cases h2 : 2 ≤ hammingDist x y
      · rw [if_pos h2]
        have hw : 0 ≤ ‖M x y‖ ^ 2 := by positivity
        have hρ : (2 : ℝ) ≤ (hammingDist x y : ℝ) := by exact_mod_cast h2
        have hcoef : (0 : ℝ) ≤ (1 / 2) * (((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2) := by
          apply mul_nonneg (by norm_num)
          exact mul_nonneg (by linarith) hw
        linarith
      · rw [if_neg h2]
        norm_num
  -- Step E6e: ν' mass at distance ≥2 splits as excess plus (1−ν) mass.
  have hNp : (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then
          (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) * ‖M x y‖ ^ 2 else 0)) =
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then ((hammingDist x y : ℝ) - 1) * ‖M x y‖ ^ 2 else 0)) +
      (∑ x : Cube n, ∑ y : Cube n,
        (if 2 ≤ hammingDist x y then (1 - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0))) * ‖M x y‖ ^ 2 else 0)) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases h2 : 2 ≤ hammingDist x y
    · rw [if_pos h2, if_pos h2, if_pos h2]
      have hν := nu_add_nuprime h x y
      have hν'eq : (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) =
          (hammingDist x y : ℝ) - (∑ i : Fin n, (if x i ≠ y i ∧ h (flip i x) ≠ h x then (1 : ℝ) else 0)) := by
        have hνtrim : (∑ i : Fin n, (if x i ≠ y i ∧ h x = h (flip i x) then (1 : ℝ) else 0)) =
            (∑ i : Fin n, (if h x = h (flip i x) ∧ x i ≠ y i then (1 : ℝ) else 0)) := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hc : x i ≠ y i ∧ h x = h (flip i x)
          · rw [if_pos hc, if_pos ⟨hc.2, hc.1⟩]
          · rw [if_neg hc, if_neg (fun hc' => hc ⟨hc'.2, hc'.1⟩)]
        rw [← hνtrim]
        linarith
      rw [hν'eq]
      ring
    · rw [if_neg h2, if_neg h2, if_neg h2]
      ring
  -- Nonnegativity of the diagonal mass (for the final linarith).
  have hA0nn : 0 ≤ ∑ x : Cube n, ‖M x x‖ ^ 2 :=
    Finset.sum_nonneg fun x _ => by positivity
  -- Final assembly.
  have hgoal : ((orderedConstantEdges h).card : ℝ) ≤
      (3 / 2) * hsNormSq (M * signMatrix h + signMatrix h * M) := by
    linarith [hslots, hE3b, hdiag, hNp, hRbound, hrho3, hslotA_le, hT4, hAh, hFh, hSnn, hA0nn]
  exact hgoal

end AverageSensitivity
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
