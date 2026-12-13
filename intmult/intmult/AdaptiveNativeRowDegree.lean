/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyABI
import AdaptiveNativeMatrixCyclo

/-!
# Row degree bounds for the constructed proper-divisor product

For `h > 1`, the product of the already-built cyclotomic entries at the
proper divisors of `h` is monic (each factor is monic) and has positive
natural degree (`h - φ h > 0`, since `φ h < h` for `h > 1`).
For `h = 1` the built cyclotomic is `X - 1`.

Finally, if a list of polynomials has monic product of natural degree `< n`,
then every prefix product (degree) is also `< n`: prefix products are
additive on natural degree once factors are monic, and the suffix product
contributes natural degree `≥ 0`.
-/

namespace AdaptiveTape.NativePoly

open Polynomial AdaptiveTape.NativeMatrix

variable {p : ℕ} [Fact p.Prime]

/-- The table entry used below agrees with `cyclotomic` at every proper
divisor of `h`. -/
theorem properDivisorProduct_row_eq {h : ℕ} :
    properDivisorProduct (cycloTable (p := p) (h - 1)) h =
      ∏ d ∈ Nat.properDivisors h, cyclotomic d (ZMod p) :=
  properDivisorProduct_eq_of_table fun d hd =>
    cycloTable_getD (h - 1) d (by
      have hd' := (Nat.mem_properDivisors.mp hd).2
      omega)

/-- The proper-divisor product is monic: it is a product of cyclotomic
polynomials, each of which is monic. -/
theorem properDivisorProduct_row_monic (h : ℕ) :
    (properDivisorProduct (cycloTable (p := p) (h - 1)) h).Monic := by
  rw [properDivisorProduct_row_eq]
  exact monic_prod_of_monic _ _ fun d _ => cyclotomic.monic d (ZMod p)

/-- Its natural degree is `h - φ h`, and for `h > 1` this is positive
because `φ h < h`. -/
theorem properDivisorProduct_row_natDegree (h : ℕ) (hh : 0 < h) :
    (properDivisorProduct (cycloTable (p := p) (h - 1)) h).natDegree =
      h - h.totient :=
  (natDegree_properDivisorProduct_built_le (p := p) hh).1

/-- Positivity of the natural degree for `h > 1`. -/
theorem properDivisorProduct_row_natDegree_pos {h : ℕ} (hh : 1 < h) :
    0 < (properDivisorProduct (cycloTable (p := p) (h - 1)) h).natDegree := by
  rw [properDivisorProduct_row_natDegree h (by omega)]
  have hlt : h.totient < h := Nat.totient_lt h hh
  omega

/-- The built cyclotomic at `1` is `X - 1`. -/
theorem cyclotomicBuilt_one :
    cyclotomicBuilt (p := p) 1 = X - 1 := by
  rw [cyclotomicBuilt_eq, cyclotomic_one]

/-- A list product of monic polynomials is monic. -/
theorem monic_list_prod {m : List (ZMod p)[X]} (hm : ∀ f ∈ m, f.Monic) :
    m.prod.Monic := by
  induction m with
  | nil => simp
  | cons f m ih =>
      rw [List.prod_cons]
      exact (hm f List.mem_cons_self).mul
        (ih fun g hg => hm g (List.mem_cons_of_mem f hg))

/-- Prefix lemma, monic-factor version: if a list of monic polynomials has
product of natural degree `< n`, then every prefix product has natural
degree `< n`.

**Proof.**
A prefix `pre` and the remaining suffix `suf` satisfy
`l = pre ++ suf`, hence `l.prod = pre.prod * suf.prod`.
Both factors are monic (products of monic lists), so natural degree adds:
`natDegree l.prod = natDegree pre.prod + natDegree suf.prod ≥ natDegree pre.prod`.
Thus `natDegree pre.prod < n`.
-/
theorem prefix_prod_natDegree_lt_of_monic {n : ℕ} {l : List (ZMod p)[X]}
    (hl : ∀ f ∈ l, f.Monic) (hdeg : l.prod.natDegree < n) :
    ∀ pre, pre <+: l → pre.prod.natDegree < n := by
  intro pre hpre
  obtain ⟨suf, hl'⟩ := hpre
  have hpre_monic : ∀ f ∈ pre, f.Monic := fun f hf =>
    hl f (by rw [← hl']; exact List.mem_append_left suf hf)
  have hsuf_monic : ∀ f ∈ suf, f.Monic := fun f hf =>
    hl f (by rw [← hl']; exact List.mem_append_right pre hf)
  have hsplit : l.prod = pre.prod * suf.prod := by
    rw [← hl', List.prod_append]
  -- natural degree adds for a product of two monic polynomials
  have hdeg_eq : l.prod.natDegree =
      pre.prod.natDegree + suf.prod.natDegree := by
    rw [hsplit]
    exact (monic_list_prod hpre_monic).natDegree_mul (monic_list_prod hsuf_monic)
  omega

/-- The same prefix bound when only the *total* product is assumed monic:
neither the prefix nor the suffix product is zero (their product is
monic), and `ZMod p` is a domain, so natural degree is additive over
the split `l = pre ++ suf` (`natDegree_mul` for nonzero factors). -/
theorem prefix_prod_natDegree_lt_of_monic_prod {n : ℕ} {l : List (ZMod p)[X]}
    (hl : l.prod.Monic) (hdeg : l.prod.natDegree < n) :
    ∀ pre, pre <+: l → pre.prod.natDegree < n := by
  intro pre hpre
  obtain ⟨suf, hl'⟩ := hpre
  have hsplit : l.prod = pre.prod * suf.prod := by
    rw [← hl', List.prod_append]
  -- Neither factor is zero: their product is monic, hence nonzero.
  have hpre_ne : pre.prod ≠ 0 := by
    intro h0
    rw [hsplit, h0, zero_mul] at hl
    exact hl.ne_zero rfl
  have hsuf_ne : suf.prod ≠ 0 := by
    intro h0
    rw [hsplit, h0, mul_zero] at hl
    exact hl.ne_zero rfl
  have hdeg_eq : l.prod.natDegree =
      pre.prod.natDegree + suf.prod.natDegree := by
    rw [hsplit]
    exact natDegree_mul hpre_ne hsuf_ne
  omega

#print axioms properDivisorProduct_row_monic
#print axioms properDivisorProduct_row_natDegree_pos
#print axioms cyclotomicBuilt_one
#print axioms prefix_prod_natDegree_lt_of_monic
#print axioms prefix_prod_natDegree_lt_of_monic_prod

end AdaptiveTape.NativePoly
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
