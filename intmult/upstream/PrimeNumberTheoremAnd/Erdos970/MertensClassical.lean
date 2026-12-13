import PrimeNumberTheoremAnd.IEANTN.Mertens

/-!
Compatibility surface for the checked classical Mertens bridge. The available
PrimeNumberTheoremAnd archive gives the same prime-log sum estimate in its
IEANTN development; expose it under the historical import path used by this
workspace's cofactor bridge.
-/
namespace Erdos970.Mertens

noncomputable abbrev M : ℝ := _root_.Mertens.M
noncomputable abbrev E₂p : ℝ → ℝ := _root_.Mertens.E₂p
noncomputable abbrev E₃ : ℝ → ℝ := _root_.Mertens.E₃

theorem E₂p.bound' : E₂p =o[Filter.atTop] (fun _ : ℝ => (1 : ℝ)) :=
  _root_.Mertens.E₂p.bound'

theorem E₃.bound' : E₃ =o[Filter.atTop] (fun _ : ℝ => (1 : ℝ)) :=
  _root_.Mertens.E₃.bound'

theorem sum_prime_div_eq (x : ℝ) :
    ∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p =
      Real.log (Real.log x) + M + E₂p x :=
  _root_.Mertens.sum_prime_div_eq x

theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (Real.log p) / p - Real.log x| ≤
      Real.log 4 + 4 := by
  exact _root_.Mertens.sum_log_prime_div_eq_log hx

theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Finset.Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      Real.exp (-Real.eulerMascheroniConstant) * Real.exp (E₃ x) / Real.log x :=
  _root_.Mertens.prod_one_minus_div_prime_eq hx

end Erdos970.Mertens
