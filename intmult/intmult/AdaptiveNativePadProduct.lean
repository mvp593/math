/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLargeFormula
import AdaptiveNativeLargeRadix

/-!
# Pad-product divisibility (completion-proof chapters 03–04)

For a valid formula `f` with `f.grade ≤ G` and a phase-radix function
`ph` satisfying `PhaseRadixSpec ph` (so `0 < ph b ≤ b` at every positive
radix `b`), the large-radix product `largeRadixProd ph f` divides
`(G.factorial) ^ (3 * f.treeSize)`.

Proof by structural induction on `f`, keeping the same `G` throughout:
a leaf contributes `1`; a product node adds the exponents of its two
subtrees (with one spare node in `treeSize`); a sum node contributes the
extra factor `b * b * ph b`, where `b ≤ f.grade ≤ G` and `ph b ≤ b ≤ G`
by validity and the spec, so `b` and `ph b` each divide `G.factorial`
and the extra factor divides `(G.factorial)^3`, matching the three
powers of the exponent `3 * treeSize` contributed by the sum node.
-/

namespace AdaptiveTape.NativeLarge

open AdaptiveTape.NativePairLoop.Path

/-- The large-radix product of a valid formula divides the cube-per-node
power of `G.factorial`, for any bound `G` on the grade. -/
theorem largeRadixProd_dvd_factorial_pow {ph : ℕ → ℕ} (hspec : PhaseRadixSpec ph)
    (f : Formula) (hf : f.valid) {G : ℕ} (hG : f.grade ≤ G) :
    largeRadixProd ph f ∣ (G.factorial) ^ (3 * f.treeSize) := by
  induction f generalizing G with
  | leaf _ =>
    simp only [largeRadixProd]
    exact one_dvd _
  | prod u v ihu ihv =>
    obtain ⟨hu, hv⟩ := hf
    have hgu : u.grade ≤ G := by
      have h : u.grade + v.grade ≤ G := hG
      omega
    have hgv : v.grade ≤ G := by
      have h : u.grade + v.grade ≤ G := hG
      omega
    have hcombined :
        largeRadixProd ph u * largeRadixProd ph v ∣
          (G.factorial) ^ (3 * u.treeSize + 3 * v.treeSize) := by
      rw [pow_add]
      exact mul_dvd_mul (ihu hu hgu) (ihv hv hgv)
    refine dvd_trans hcombined (pow_dvd_pow _ ?_)
    simp only [Formula.treeSize]
    omega
  | sum id b u v ihu ihv =>
    obtain ⟨hu, hv, hb⟩ := hf
    have hgu : u.grade ≤ G := by
      have hle : u.grade ≤ (Formula.sum id b u v).grade := by
        simp only [Formula.grade]; exact le_max_left _ _
      exact le_trans hle hG
    have hgv : v.grade ≤ G := by
      have hle : v.grade ≤ (Formula.sum id b u v).grade := by
        simp only [Formula.grade]; exact le_max_right _ _
      exact le_trans hle hG
    obtain ⟨hbpos, hbgrade⟩ := sum_radix_pos_le_grade (id := id) hu hv hb
    obtain ⟨hhpos, hhle⟩ := hspec b hbpos
    have hbG : b ≤ G := le_trans hbgrade hG
    have hphG : ph b ≤ G := le_trans hhle hbG
    have hfac : b * b * ph b ∣ (G.factorial) ^ 3 := by
      have hb : b ∣ G.factorial := Nat.dvd_factorial hbpos hbG
      have hh : ph b ∣ G.factorial := Nat.dvd_factorial hhpos hphG
      calc b * b * ph b
          ∣ (G.factorial) * (G.factorial) * (G.factorial) :=
            mul_dvd_mul (mul_dvd_mul hb hb) hh
        _ = (G.factorial) ^ 3 := by ring
    have hcombined :
        (b * b * ph b) * largeRadixProd ph u * largeRadixProd ph v ∣
          (G.factorial) ^ (3 + 3 * u.treeSize + 3 * v.treeSize) := by
      rw [pow_add, pow_add]
      exact mul_dvd_mul (mul_dvd_mul hfac (ihu hu hgu)) (ihv hv hgv)
    refine dvd_trans hcombined (pow_dvd_pow _ ?_)
    simp only [Formula.treeSize]
    omega

#print axioms largeRadixProd_dvd_factorial_pow

end AdaptiveTape.NativeLarge
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
