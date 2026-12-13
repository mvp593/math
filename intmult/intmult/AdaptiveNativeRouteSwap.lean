/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeHalfMint
import AdaptiveNativeLiveFieldStep
import AdaptiveNativeChartControlEncode
import SpectralSwap

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace AdaptiveTape.NativeFourier.Route

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativePairLoop.Path

noncomputable section

/-- Canonical trim is the born word of the value (proof copied from the
private `cut_eq_born` in `AdaptiveNativeChartControlEncode`). -/
private theorem cut_eq_born (s : Word) : cut s = born (value s) := by
  induction s with
  | nil => simp [cut]
  | cons b s ih =>
    rw [cuts, ih]
    cases e : value s with
    | zero =>
      have one : born 1 = [true] := by rw [birth (by decide : 0 < 1)]; simp [parity]
      rw [value_cons, e]; cases b <;> simp [digit, tack, one]
    | succ n =>
      have pos : 0 < value (b :: s) := by rw [value_cons, e]; omega
      rw [birth pos]
      have nz : (born (n+1)).isEmpty = false := by simp [birth (Nat.succ_pos n)]
      have bite : parity (digit b + 2*(n+1)) = b := by cases b <;> simp [digit, parity]
      have half : (digit b + 2*(n+1))/2 = n+1 := by have := digit_le b; omega
      simp only [tack, nz, Bool.false_and, Bool.cond_false, value_cons, e, bite, half]

/-- If `value w < P` and `w` casts to `y`, then `cut w = born y.val`. -/
theorem cut_eq_born_val {P : ℕ} [NeZero P] {w : Word} {y : ZMod P}
    (hlt : value w < P) (hcast : (value w : ZMod P) = y) :
    cut w = born y.val := by
  rw [cut_eq_born]
  congr 1
  rw [← hcast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

private theorem cast_sub_mod {P : ℕ} (hP : 0 < P) (x : ℕ) :
    ((P - x % P : ℕ) : ZMod P) = -(x : ZMod P) := by
  rw [Nat.cast_sub (Nat.mod_lt x hP).le, ZMod.natCast_mod, ZMod.natCast_self]
  simp

/-- Input: `(modulus, inverse, i < swap i, swap i < i, x_i, x_{swap i})`. -/
abbrev SwapInput := Word × Word × Bool × Bool × Word × Word

/-- Cut-wrapping a `Poly` word function. -/
private theorem poly_cut_comp {f : SwapInput → Word} (hf : Poly f) :
    Poly (fun q : SwapInput => cut (f q)) := hf.compose polyCut

/-- Forward scalar swap (pinned `SpectralSwap.swapSpectrum` convention):
sum when `i < swap i`, `x_{swap i} - x_i` when `swap i < i`, else identity;
each branch canonicalized by `cut`. -/
def swapT (q : SwapInput) : Word :=
  bif q.2.2.1 then cut (fpAdd (q.1, q.2.2.2.2.1, q.2.2.2.2.2))
  else bif q.2.2.2.1 then cut (fpSub (q.1, q.2.2.2.2.2, q.2.2.2.2.1))
  else cut q.2.2.2.2.1

theorem swapT_poly : Poly swapT := by
  have hadd : Poly (fun q : SwapInput => cut (fpAdd (q.1, q.2.2.2.2.1, q.2.2.2.2.2))) :=
    poly_cut_comp (by
      have h1 : Poly (fun q : SwapInput => (q.1, q.2.2.2.2.1, q.2.2.2.2.2)) := by fun_prop
      exact h1.compose fpAdd_poly)
  have hsub : Poly (fun q : SwapInput => cut (fpSub (q.1, q.2.2.2.2.2, q.2.2.2.2.1))) :=
    poly_cut_comp (by
      have h1 : Poly (fun q : SwapInput => (q.1, q.2.2.2.2.2, q.2.2.2.2.1)) := by fun_prop
      exact h1.compose fpSub_poly)
  have hcut : Poly (fun q : SwapInput => cut q.2.2.2.2.1) :=
    poly_cut_comp (by fun_prop)
  have hinner : Poly (fun q : SwapInput =>
      bif q.2.2.2.1 then cut (fpSub (q.1, q.2.2.2.2.2, q.2.2.2.2.1))
      else cut q.2.2.2.2.1) :=
    Poly.choose (by fun_prop : Poly (fun q : SwapInput => q.2.2.2.1)) hsub hcut
  exact Poly.choose (by fun_prop : Poly (fun q : SwapInput => q.2.2.1)) hadd hinner

/-- Inverse scalar swap using the supplied inverse-of-two word, via `fpMul`. -/
def swapTInv (q : SwapInput) : Word :=
  bif q.2.2.1 then cut (fpMul (q.1, q.2.1, fpAdd (q.1, q.2.2.2.2.1, q.2.2.2.2.2)))
  else bif q.2.2.2.1 then cut (fpMul (q.1, q.2.1, fpSub (q.1, q.2.2.2.2.2, q.2.2.2.2.1)))
  else cut q.2.2.2.2.1

theorem swapTInv_poly : Poly swapTInv := by
  have hbase : ∀ g : SwapInput → Word, Poly g →
      Poly (fun q : SwapInput => cut (fpMul (q.1, q.2.1, g q))) := by
    intro g hg
    apply poly_cut_comp
    have h1 : Poly (fun q : SwapInput => (q.1, q.2.1, g q)) :=
      (by fun_prop : Poly (fun q : SwapInput => q.1)).pair
        ((by fun_prop : Poly (fun q : SwapInput => q.2.1)).pair hg)
    exact h1.compose fpMul_poly
  have hadd := hbase _ (by
    have h1 : Poly (fun q : SwapInput => (q.1, q.2.2.2.2.1, q.2.2.2.2.2)) := by fun_prop
    exact h1.compose fpAdd_poly)
  have hsub := hbase _ (by
    have h1 : Poly (fun q : SwapInput => (q.1, q.2.2.2.2.2, q.2.2.2.2.1)) := by fun_prop
    exact h1.compose fpSub_poly)
  have hcut : Poly (fun q : SwapInput => cut q.2.2.2.2.1) :=
    poly_cut_comp (by fun_prop)
  have hinner : Poly (fun q : SwapInput =>
      bif q.2.2.2.1 then cut (fpMul (q.1, q.2.1, fpSub (q.1, q.2.2.2.2.2, q.2.2.2.2.1)))
      else cut q.2.2.2.2.1) :=
    Poly.choose (by fun_prop : Poly (fun q : SwapInput => q.2.2.2.1)) hsub hcut
  exact Poly.choose (by fun_prop : Poly (fun q : SwapInput => q.2.2.1)) hadd hinner

/-- Inverse scalar swap minting `2⁻¹` directly via `halfMint` of the modulus. -/
def swapTInvHalf (q : SwapInput) : Word :=
  bif q.2.2.1 then cut (fpMul (q.1, halfMint q.1, fpAdd (q.1, q.2.2.2.2.1, q.2.2.2.2.2)))
  else bif q.2.2.2.1 then cut (fpMul (q.1, halfMint q.1, fpSub (q.1, q.2.2.2.2.2, q.2.2.2.2.1)))
  else cut q.2.2.2.2.1

theorem swapTInvHalf_poly : Poly swapTInvHalf := by
  have hhalf : Poly (fun q : SwapInput => halfMint q.1) := by
    have h1 : Poly (fun q : SwapInput => q.1) := by fun_prop
    exact h1.compose halfMint_poly
  have hbase : ∀ g : SwapInput → Word, Poly g →
      Poly (fun q : SwapInput => cut (fpMul (q.1, halfMint q.1, g q))) := by
    intro g hg
    apply poly_cut_comp
    have h1 : Poly (fun q : SwapInput => (q.1, halfMint q.1, g q)) :=
      (by fun_prop : Poly (fun q : SwapInput => q.1)).pair (hhalf.pair hg)
    exact h1.compose fpMul_poly
  have hadd := hbase _ (by
    have h1 : Poly (fun q : SwapInput => (q.1, q.2.2.2.2.1, q.2.2.2.2.2)) := by fun_prop
    exact h1.compose fpAdd_poly)
  have hsub := hbase _ (by
    have h1 : Poly (fun q : SwapInput => (q.1, q.2.2.2.2.2, q.2.2.2.2.1)) := by fun_prop
    exact h1.compose fpSub_poly)
  have hcut : Poly (fun q : SwapInput => cut q.2.2.2.2.1) :=
    poly_cut_comp (by fun_prop)
  have hinner : Poly (fun q : SwapInput =>
      bif q.2.2.2.1 then cut (fpMul (q.1, halfMint q.1, fpSub (q.1, q.2.2.2.2.2, q.2.2.2.2.1)))
      else cut q.2.2.2.2.1) :=
    Poly.choose (by fun_prop : Poly (fun q : SwapInput => q.2.2.2.1)) hsub hcut
  exact Poly.choose (by fun_prop : Poly (fun q : SwapInput => q.2.2.1)) hadd hinner

/-! ## Cast computations -/

theorem zmod_fpAdd {P : ℕ} (hP : 0 < P) {p a b : Word} (hp : value p = P) :
    (value (fpAdd (p, a, b)) : ZMod P) = (value a : ZMod P) + (value b : ZMod P) := by
  rw [fpAdd_value p a b (by rw [hp]; exact hP), hp]
  simp [ZMod.natCast_mod]

theorem zmod_fpSub {P : ℕ} (hP : 0 < P) {p a b : Word} (hp : value p = P) :
    (value (fpSub (p, a, b)) : ZMod P) = (value a : ZMod P) - (value b : ZMod P) := by
  rw [fpSub_value p a b (by rw [hp]; exact hP), hp]
  simp only [Nat.cast_add, ZMod.natCast_mod]
  rw [cast_sub_mod hP]
  simp [sub_eq_add_neg]

theorem zmod_fpMul {P : ℕ} (hP : 0 < P) {p a b : Word} (hp : value p = P) :
    (value (fpMul (p, a, b)) : ZMod P) = (value a : ZMod P) * (value b : ZMod P) := by
  rw [fpMul_value p a b (by rw [hp]; exact hP), hp]
  simp [ZMod.natCast_mod]

theorem fpAdd_value_lt {P : ℕ} (hP : 0 < P) {p a b : Word} (hp : value p = P) :
    value (fpAdd (p, a, b)) < P := by
  rw [fpAdd_value p a b (by rw [hp]; exact hP), hp]; exact Nat.mod_lt _ hP

theorem fpSub_value_lt {P : ℕ} (hP : 0 < P) {p a b : Word} (hp : value p = P) :
    value (fpSub (p, a, b)) < P := by
  rw [fpSub_value p a b (by rw [hp]; exact hP), hp]; exact Nat.mod_lt _ hP

theorem fpMul_value_lt {P : ℕ} (hP : 0 < P) {p a b : Word} (hp : value p = P) :
    value (fpMul (p, a, b)) < P := by
  rw [fpMul_value p a b (by rw [hp]; exact hP), hp]; exact Nat.mod_lt _ hP

theorem cut_fpAdd {P : ℕ} [NeZero P] (hP : 0 < P) {p a b : Word} (hp : value p = P)
    {u v : ZMod P} (ha : (value a : ZMod P) = u) (hb : (value b : ZMod P) = v) :
    cut (fpAdd (p, a, b)) = born (u + v).val := by
  apply cut_eq_born_val (fpAdd_value_lt hP hp)
  rw [zmod_fpAdd hP hp, ha, hb]

theorem cut_fpSub {P : ℕ} [NeZero P] (hP : 0 < P) {p a b : Word} (hp : value p = P)
    {u v : ZMod P} (ha : (value a : ZMod P) = u) (hb : (value b : ZMod P) = v) :
    cut (fpSub (p, a, b)) = born (u - v).val := by
  apply cut_eq_born_val (fpSub_value_lt hP hp)
  rw [zmod_fpSub hP hp, ha, hb]

theorem cut_fpMul_half {P : ℕ} [Fact P.Prime] [NeZero P] (hP : 0 < P) {p c r : Word} (hp : value p = P)
    (hc : (value c : ZMod P) = (2 : ZMod P)⁻¹) {s : ZMod P} (hr : (value r : ZMod P) = s) :
    cut (fpMul (p, c, r)) = born ((s / 2 : ZMod P) ).val := by
  apply cut_eq_born_val (fpMul_value_lt hP hp)
  rw [zmod_fpMul hP hp, hc, hr, div_eq_mul_inv, mul_comm]

theorem halfMint_cast_inv {P : ℕ} [Fact P.Prime] (hodd : P % 2 = 1) {p : Word} (hp : value p = P) :
    (value (halfMint p) : ZMod P) = (2 : ZMod P)⁻¹ := by
  have h := halfMint_inv p (by rw [hp]; exact hodd)
  rw [hp] at h
  rw [mul_comm] at h
  exact eq_inv_of_mul_eq_one_left h

theorem cut_xi {P : ℕ} [NeZero P] {xi : Word} {u : ZMod P} (hx : xi = born u.val) :
    cut xi = born u.val := by rw [hx, cut_eq_born, birthValue]

/-! ## Correctness against `SpectralSwap` on canonical residue words -/

theorem swapT_correct {n P : ℕ} [Fact P.Prime]
    (swap : Fin n → Fin n) (x : Fin n → ZMod P) (i : Fin n)
    {p invw xi xj : Word} (hp : value p = P)
    (hxi : xi = born (x i).val) (hxj : xj = born (x (swap i)).val) :
    swapT (p, invw, decide (i < swap i), decide (swap i < i), xi, xj)
      = born (AdaptiveTape.swapSpectrum swap x i).val := by
  have hprime := Fact.out (p := P.Prime)
  have hP : 0 < P := hprime.pos
  haveI : NeZero P := ⟨hP.ne'⟩
  have hcasti : (value xi : ZMod P) = x i := by
    rw [hxi, birthValue]; exact ZMod.natCast_zmod_val _
  have hcastj : (value xj : ZMod P) = x (swap i) := by
    rw [hxj, birthValue]; exact ZMod.natCast_zmod_val _
  rcases lt_trichotomy i (swap i) with hlt | heq | hgt
  · have hspec : AdaptiveTape.swapSpectrum swap x i = x i + x (swap i) := by
      simp [AdaptiveTape.swapSpectrum, hlt]
    have hngt : ¬ (swap i < i) := fun h => (lt_asymm hlt h).elim
    rw [hspec]
    simp only [swapT, hlt, decide_true, Bool.cond_true]
    exact cut_fpAdd hP hp hcasti hcastj
  · have hspec : AdaptiveTape.swapSpectrum swap x i = x i := by
      have h1 : ¬ (i < swap i) := by intro h; rw [<- heq] at h; exact lt_irrefl _ h
      have h2 : ¬ (swap i < i) := by intro h; rw [<- heq] at h; exact lt_irrefl _ h
      simp [AdaptiveTape.swapSpectrum, h1, h2]
    rw [hspec]
    simp only [swapT, show ¬ (i < swap i) from by intro h; rw [<- heq] at h; exact lt_irrefl _ h,
      show ¬ (swap i < i) from by intro h; rw [<- heq] at h; exact lt_irrefl _ h, decide_false, Bool.cond_false]
    exact cut_xi hxi
  · have hspec : AdaptiveTape.swapSpectrum swap x i = x (swap i) - x i := by
      have h1 : ¬ (i < swap i) := fun h => (lt_asymm hgt h).elim
      simp [AdaptiveTape.swapSpectrum, h1, hgt]
    rw [hspec]
    simp only [swapT, show ¬ (i < swap i) from fun h => (lt_asymm hgt h).elim,
      decide_false, hgt, decide_true, Bool.cond_false, Bool.cond_true]
    exact cut_fpSub hP hp hcastj hcasti

theorem swapTInv_correct {n P : ℕ} [Fact P.Prime] (hodd : P % 2 = 1)
    (swap : Fin n → Fin n) (x : Fin n → ZMod P) (i : Fin n)
    {p invw xi xj : Word} (hp : value p = P)
    (hinv : (value invw : ZMod P) = (2 : ZMod P)⁻¹)
    (hxi : xi = born (x i).val) (hxj : xj = born (x (swap i)).val) :
    swapTInv (p, invw, decide (i < swap i), decide (swap i < i), xi, xj)
      = born (AdaptiveTape.swapSpectrumInverse swap x i).val := by
  have hprime := Fact.out (p := P.Prime)
  have hP : 0 < P := hprime.pos
  haveI : NeZero P := ⟨hP.ne'⟩
  have hcasti : (value xi : ZMod P) = x i := by
    rw [hxi, birthValue]; exact ZMod.natCast_zmod_val _
  have hcastj : (value xj : ZMod P) = x (swap i) := by
    rw [hxj, birthValue]; exact ZMod.natCast_zmod_val _
  rcases lt_trichotomy i (swap i) with hlt | heq | hgt
  · have hspec : AdaptiveTape.swapSpectrumInverse swap x i = (x i + x (swap i)) / 2 := by
      simp [AdaptiveTape.swapSpectrumInverse, hlt]
    have hr : (value (fpAdd (p, xi, xj)) : ZMod P) = x i + x (swap i) := by
      rw [zmod_fpAdd hP hp, hcasti, hcastj]
    rw [hspec]
    simp only [swapTInv, hlt, decide_true, Bool.cond_true]
    -- `swapSpectrumInverse` at the low branch is `(g i + g (swap i)) / 2`,
    -- written here with the sum of the two canonical values.
    rw [show (x i + x (swap i)) / 2 = (x i + x (swap i)) / 2 from rfl]
    exact cut_fpMul_half hP hp hinv hr
  · have hspec : AdaptiveTape.swapSpectrumInverse swap x i = x i := by
      have h1 : ¬ (i < swap i) := by intro h; rw [<- heq] at h; exact lt_irrefl _ h
      have h2 : ¬ (swap i < i) := by intro h; rw [<- heq] at h; exact lt_irrefl _ h
      simp [AdaptiveTape.swapSpectrumInverse, h1, h2]
    rw [hspec]
    simp only [swapTInv, show ¬ (i < swap i) from by intro h; rw [<- heq] at h; exact lt_irrefl _ h,
      show ¬ (swap i < i) from by intro h; rw [<- heq] at h; exact lt_irrefl _ h, decide_false, Bool.cond_false]
    exact cut_xi hxi
  · have hspec : AdaptiveTape.swapSpectrumInverse swap x i = (x (swap i) - x i) / 2 := by
      have h1 : ¬ (i < swap i) := fun h => (lt_asymm hgt h).elim
      simp [AdaptiveTape.swapSpectrumInverse, h1, hgt]
    have hr : (value (fpSub (p, xj, xi)) : ZMod P) = x (swap i) - x i := by
      rw [zmod_fpSub hP hp, hcastj, hcasti]
    rw [hspec]
    simp only [swapTInv, show ¬ (i < swap i) from fun h => (lt_asymm hgt h).elim,
      decide_false, hgt, decide_true, Bool.cond_false, Bool.cond_true]
    exact cut_fpMul_half hP hp hinv hr

theorem swapTInvHalf_correct {n P : ℕ} [Fact P.Prime] (hodd : P % 2 = 1)
    (swap : Fin n → Fin n) (x : Fin n → ZMod P) (i : Fin n)
    {p invw xi xj : Word} (hp : value p = P)
    (hxi : xi = born (x i).val) (hxj : xj = born (x (swap i)).val) :
    swapTInvHalf (p, invw, decide (i < swap i), decide (swap i < i), xi, xj)
      = born (AdaptiveTape.swapSpectrumInverse swap x i).val := by
  have hprime := Fact.out (p := P.Prime)
  have hP : 0 < P := hprime.pos
  haveI : NeZero P := ⟨hP.ne'⟩
  have hinv : (value (halfMint p) : ZMod P) = (2 : ZMod P)⁻¹ :=
    halfMint_cast_inv hodd hp
  have hcasti : (value xi : ZMod P) = x i := by
    rw [hxi, birthValue]; exact ZMod.natCast_zmod_val _
  have hcastj : (value xj : ZMod P) = x (swap i) := by
    rw [hxj, birthValue]; exact ZMod.natCast_zmod_val _
  rcases lt_trichotomy i (swap i) with hlt | heq | hgt
  · have hspec : AdaptiveTape.swapSpectrumInverse swap x i = (x i + x (swap i)) / 2 := by
      simp [AdaptiveTape.swapSpectrumInverse, hlt]
    have hr : (value (fpAdd (p, xi, xj)) : ZMod P) = x i + x (swap i) := by
      rw [zmod_fpAdd hP hp, hcasti, hcastj]
    rw [hspec]
    simp only [swapTInvHalf, hlt, decide_true, Bool.cond_true]
    exact cut_fpMul_half hP hp hinv hr
  · have hspec : AdaptiveTape.swapSpectrumInverse swap x i = x i := by
      have h1 : ¬ (i < swap i) := by intro h; rw [<- heq] at h; exact lt_irrefl _ h
      have h2 : ¬ (swap i < i) := by intro h; rw [<- heq] at h; exact lt_irrefl _ h
      simp [AdaptiveTape.swapSpectrumInverse, h1, h2]
    rw [hspec]
    simp only [swapTInvHalf, show ¬ (i < swap i) from by intro h; rw [<- heq] at h; exact lt_irrefl _ h,
      show ¬ (swap i < i) from by intro h; rw [<- heq] at h; exact lt_irrefl _ h, decide_false, Bool.cond_false]
    exact cut_xi hxi
  · have hspec : AdaptiveTape.swapSpectrumInverse swap x i = (x (swap i) - x i) / 2 := by
      have h1 : ¬ (i < swap i) := fun h => (lt_asymm hgt h).elim
      simp [AdaptiveTape.swapSpectrumInverse, h1, hgt]
    have hr : (value (fpSub (p, xj, xi)) : ZMod P) = x (swap i) - x i := by
      rw [zmod_fpSub hP hp, hcastj, hcasti]
    rw [hspec]
    simp only [swapTInvHalf, show ¬ (i < swap i) from fun h => (lt_asymm hgt h).elim,
      decide_false, hgt, decide_true, Bool.cond_false, Bool.cond_true]
    exact cut_fpMul_half hP hp hinv hr

#print axioms swapT_poly
#print axioms swapTInv_poly
#print axioms swapTInvHalf_poly
#print axioms swapT_correct
#print axioms swapTInv_correct
#print axioms swapTInvHalf_correct

end
end AdaptiveTape.NativeFourier.Route
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
