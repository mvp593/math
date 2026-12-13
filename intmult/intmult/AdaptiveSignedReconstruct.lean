/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterpolationBank
import LongShortMul
import CarrySplit

/-! Signed common-denominator reconstruction and its exact-division invariant.

The ordered interpolation-bank sweep produces samples in node order.  The
polynomial accumulated from those samples is integral, and its rational image
is `d!` times the ordinary Lagrange interpolant.  This file records the
coefficient-wise exact division interface used by a streaming reconstruction
pass. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

/-- Euclidean signed quotient for a positive common denominator. -/
def signedExactQuotient (denominator : ℕ) (coefficients : List ℤ) : List ℤ :=
  coefficients.map (fun c => c / (denominator : ℤ))

/-- The remainder left by signed Euclidean division is nonnegative and smaller
than the positive divisor, including for negative signed coefficients. -/
theorem signedRemainder_bounded {d : ℕ} (hd : 0 < d) (c : ℤ) :
    0 ≤ c % (d : ℤ) ∧ c % (d : ℤ) < (d : ℤ) := by
  have hne : (d : ℤ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  have hpos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hnonneg := Int.emod_nonneg c hne
  have hlt := Int.emod_lt_abs c hne
  rw [abs_of_pos hpos] at hlt
  exact ⟨hnonneg, hlt⟩

/-- Pointwise exact divisibility passes through the low-to-high coefficient
stream unchanged after signed division. -/
theorem signedExactQuotient_spec {d : ℕ} (hd : 0 < d)
    (coefficients : List ℤ)
    (hexact : ∀ c ∈ coefficients, c % (d : ℤ) = 0) :
    coefficients = (signedExactQuotient d coefficients).map
      (fun q => q * (d : ℤ)) := by
  induction coefficients with
  | nil => rfl
  | cons c cs ih =>
      have hc : c % (d : ℤ) = 0 := hexact c (by simp)
      have hcs : ∀ x ∈ cs, x % (d : ℤ) = 0 := by
        intro x hx
        exact hexact x (by simp [hx])
      have hdvd : (d : ℤ) ∣ c := Int.dvd_iff_emod_eq_zero.mpr hc
      have hdiv : c / (d : ℤ) * (d : ℤ) = c := Int.ediv_mul_cancel hdvd
      simp only [signedExactQuotient, List.map_cons]
      change c :: cs = (c / (d : ℤ) * (d : ℤ)) ::
        List.map (fun q => q * (d : ℤ)) (List.map (fun x => x / (d : ℤ)) cs)
      rw [hdiv]
      congr 1
      exact ih hcs

/-- Exact division preserves the length and hence the ordered coefficient
positions in a streamed polynomial reconstruction. -/
theorem signedExactQuotient_length (d : ℕ) (coefficients : List ℤ) :
    (signedExactQuotient d coefficients).length = coefficients.length := by
  simp [signedExactQuotient]

/-- The denominator is short compared with the coefficient stream in the
interpolation regime: there are `d+1` coefficient slots, and every quotient
slot is emitted exactly once. This shape lemma is used when charging the
streaming pass against the ordered coefficient bank. -/
theorem signedCoefficientStream_length (d : ℕ) :
    (List.range (d + 1)).length = d + 1 := by
  simp

/-- The accumulator update performed for one ordered interpolation sample.
This is the coefficient-level transition whose bounded tape implementation is
the input expected by `sharedRuntimeSampleFold_of_raw_update`. -/
noncomputable def signedLagrangeAccumulationStep {d : ℕ} (acc : Polynomial ℤ)
    (j : Fin (d + 1)) (sample : ℤ) : Polynomial ℤ :=
  acc + Polynomial.C sample * lagrangeFactorialBasis j

theorem signedLagrangeAccumulationStep_coeff {d : ℕ}
    (acc : Polynomial ℤ) (j : Fin (d + 1)) (sample : ℤ) (n : ℕ) :
    (signedLagrangeAccumulationStep acc j sample).coeff n =
      acc.coeff n + sample * (lagrangeFactorialBasis j).coeff n := by
  simp [signedLagrangeAccumulationStep, Polynomial.coeff_add,
    Polynomial.coeff_C_mul]

private theorem foldl_add_map {α M : Type*} [AddMonoid M]
    (xs : List α) (f : α → M) (acc : M) :
    xs.foldl (fun acc x => acc + f x) acc = acc + (xs.map f).sum := by
  induction xs generalizing acc with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih]
      simp [add_assoc]

/-- Repeated one-sample transitions over the ordered node list. The accumulator
is updated as each sample arrives, so no list of sample products is retained. -/
noncomputable def signedLagrangeAccumulationFold {d : ℕ}
    (samples : Fin (d + 1) → ℤ) : Polynomial ℤ :=
  (List.ofFn (fun i : Fin (d + 1) => i)).foldl
    (fun acc j => signedLagrangeAccumulationStep acc j (samples j)) 0

theorem signedLagrangeAccumulationFold_eq {d : ℕ}
    (samples : Fin (d + 1) → ℤ) :
    signedLagrangeAccumulationFold samples = signedLagrangeAccumulation samples := by
  classical
  unfold signedLagrangeAccumulationFold signedLagrangeAccumulation
  change (List.ofFn (fun i : Fin (d + 1) => i)).foldl
      (fun acc j => acc + Polynomial.C (samples j) * lagrangeFactorialBasis j) 0 = _
  rw [foldl_add_map _ _ 0, zero_add]
  rw [List.map_ofFn]
  exact List.sum_ofFn

/-- Scalar signed update for one output coefficient. This is the accumulator
state needed by the bounded per-coefficient tape pass. -/
noncomputable def signedLagrangeCoefficientStep {d : ℕ} (acc sample : ℤ)
    (j : Fin (d + 1)) (n : ℕ) : ℤ :=
  acc + sample * (lagrangeFactorialBasis j).coeff n

/-- Stream one scalar coefficient across nodes in the same order as the
sample bank. -/
noncomputable def signedLagrangeCoefficientFold {d : ℕ}
    (samples : Fin (d + 1) → ℤ) (n : ℕ) : ℤ :=
  (List.ofFn (fun i : Fin (d + 1) => i)).foldl
    (fun acc j => signedLagrangeCoefficientStep acc (samples j) j n) 0

private theorem foldl_polynomial_coeff {α : Type*} (xs : List α)
    (f : α → Polynomial ℤ) (n : ℕ) (acc : Polynomial ℤ) :
    (xs.foldl (fun acc a => acc + f a) acc).coeff n =
      xs.foldl (fun acc a => acc + (f a).coeff n) (acc.coeff n) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons a xs ih =>
      simp only [List.foldl_cons]
      rw [ih]
      simp [Polynomial.coeff_add]

theorem signedLagrangeCoefficientFold_eq {d : ℕ}
    (samples : Fin (d + 1) → ℤ) (n : ℕ) :
    signedLagrangeCoefficientFold samples n =
      (signedLagrangeAccumulation samples).coeff n := by
  have hcoeff := foldl_polynomial_coeff
    (List.ofFn (fun i : Fin (d + 1) => i))
    (fun j => Polynomial.C (samples j) * lagrangeFactorialBasis j) n 0
  calc
    signedLagrangeCoefficientFold samples n =
        (signedLagrangeAccumulationFold samples).coeff n := by
      unfold signedLagrangeCoefficientFold signedLagrangeCoefficientStep
      unfold signedLagrangeAccumulationFold signedLagrangeAccumulationStep
      simpa [Polynomial.coeff_C_mul] using hcoeff.symm
    _ = (signedLagrangeAccumulation samples).coeff n := by
      rw [signedLagrangeAccumulationFold_eq]

/-- Exact coefficientwise division recovers the coefficient stream of the
interpolant whenever the accumulated integer polynomial is the common
denominator multiple of an integral polynomial. -/
theorem signedLagrangeCoefficient_division {d : ℕ}
    (samples : Fin (d + 1) → ℤ) (p : Polynomial ℤ)
    (hacc : signedLagrangeAccumulation samples = Polynomial.C (d.factorial : ℤ) * p) :
    signedExactQuotient (d.factorial)
      ((List.range (d + 1)).map fun n => (signedLagrangeAccumulation samples).coeff n) =
      (List.range (d + 1)).map fun n => p.coeff n := by
  have hcoeff : ∀ n, (signedLagrangeAccumulation samples).coeff n =
      (d.factorial : ℤ) * p.coeff n := by
    intro n
    rw [hacc, Polynomial.coeff_C_mul]
  unfold signedExactQuotient
  rw [List.map_map]
  apply List.map_congr_left
  intro n hn
  change (signedLagrangeAccumulation samples).coeff n / (d.factorial : ℤ) = p.coeff n
  rw [hcoeff]
  exact Int.mul_ediv_cancel_left _ (by exact_mod_cast (Nat.factorial_ne_zero d))

/-- For the ordered product sample bank, signed factorial division emits the
low-to-high coefficients of the actual integer digit product polynomial. This
is the arithmetic handoff from interpolation to the carry/repack scan. -/
theorem signedProductCoefficientStream_reconstruct (u r : ℕ) (hr : 0 < r)
    (xs ys : List ℕ) (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ a ∈ xs, a < 2 ^ u) (hy : ∀ a ∈ ys, a < 2 ^ u) :
    signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ))) =
      (List.range (2 * r - 2 + 1)).map
        fun n => (digitPolynomial xs * digitPolynomial ys).coeff n := by
  let samples : Fin (2 * r - 2 + 1) → ℤ := fun j =>
    (value (interpolationSample u r j.val xs ys) : ℤ)
  have hacc : signedLagrangeAccumulation samples =
      Polynomial.C ((2 * r - 2).factorial : ℤ) *
        (digitPolynomial xs * digitPolynomial ys) := by
    ext n
    simpa [samples, Polynomial.coeff_C_mul] using
      signedProductCoefficient_exact u r hr xs ys lx ly hx hy n
  simpa [signedLagrangeCoefficientStream, samples] using
    signedLagrangeCoefficient_division samples
      (digitPolynomial xs * digitPolynomial ys) hacc

/-- The exact coefficient stream reconstructed above consumes the actual
completed shared sample bank in its emitted order. This connects the signed
factorial division theorem to the serial bank output, rather than only to the
mathematical sample function. -/
theorem sharedSampleBank_indexedSamples
    (u r : ℕ) (hr : 0 < r) (digits : SharedInterpolationDigits u r) :
    let bankSamples := (List.range (2 * r - 1)).map (fun j =>
      (value (interpolationSample u r j
        (digits.1.1.map value) (digits.1.2.map value)) : ℤ))
    let samples : Fin (2 * r - 2 + 1) → ℤ := fun j =>
      (bankSamples[j.val]?).getD 0
    samples = fun j => (value (interpolationSample u r j.val
        (digits.1.1.map value) (digits.1.2.map value)) : ℤ) := by
  let bankSamples := (List.range (2 * r - 1)).map (fun j =>
    (value (interpolationSample u r j
      (digits.1.1.map value) (digits.1.2.map value)) : ℤ))
  let samples : Fin (2 * r - 2 + 1) → ℤ := fun j =>
    (bankSamples[j.val]?).getD 0
  funext j
  have hindex : j.val < 2 * r - 1 := by omega
  have hget : (List.range (2 * r - 1))[j.val]? = some j.val := by
    simp [hindex]
  simp [samples, bankSamples, hget]

theorem signedProductCoefficientStream_reconstruct_sharedBank
    (u r : ℕ) (hr : 0 < r) (digits : SharedInterpolationDigits u r) :
    let bankSamples := (List.range (2 * r - 1)).map (fun j =>
      (value (interpolationSample u r j
        (digits.1.1.map value) (digits.1.2.map value)) : ℤ))
    let samples : Fin (2 * r - 2 + 1) → ℤ := fun j =>
      (bankSamples[j.val]?).getD 0
    signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream samples) =
      (List.range (2 * r - 2 + 1)).map
        fun n => (digitPolynomial (digits.1.1.map value) *
          digitPolynomial (digits.1.2.map value)).coeff n := by
  let bankSamples := (List.range (2 * r - 1)).map (fun j =>
    (value (interpolationSample u r j
      (digits.1.1.map value) (digits.1.2.map value)) : ℤ))
  let samples : Fin (2 * r - 2 + 1) → ℤ := fun j =>
    (bankSamples[j.val]?).getD 0
  have hxlen : (digits.1.1.map value).length ≤ r := by
    simpa using digits.2.1
  have hylen : (digits.1.2.map value).length ≤ r := by
    simpa using digits.2.2.1
  have hx : ∀ a ∈ digits.1.1.map value, a < 2 ^ u := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    have hwlen := digits.2.2.2.1 w hw
    calc
      value w < 2 ^ w.length := value_lt w
      _ ≤ 2 ^ u := by gcongr
  have hy : ∀ a ∈ digits.1.2.map value, a < 2 ^ u := by
    intro a ha
    rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
    have hwlen := digits.2.2.2.2 w hw
    calc
      value w < 2 ^ w.length := value_lt w
      _ ≤ 2 ^ u := by gcongr
  have hsample : samples = fun j =>
      (value (interpolationSample u r j.val
        (digits.1.1.map value) (digits.1.2.map value)) : ℤ) := by
    simpa [samples, bankSamples] using sharedSampleBank_indexedSamples u r hr digits
  have hmain := signedProductCoefficientStream_reconstruct u r hr
    (digits.1.1.map value) (digits.1.2.map value) hxlen hylen hx hy
  change signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream samples) = _
  rw [hsample]
  exact hmain

/-- Converting the exact signed quotients to naturals gives the canonical
convolution coefficient stream consumed by the binary carry scan. -/
theorem signedProductCoefficientStream_eq_digitProductCoeffStream
    (u r : ℕ) (hr : 0 < r) (xs ys : List ℕ)
    (lx : xs.length ≤ r) (ly : ys.length ≤ r)
    (hx : ∀ a ∈ xs, a < 2 ^ u) (hy : ∀ a ∈ ys, a < 2 ^ u) :
    (signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat =
      digitProductCoeffStream xs ys (2 * r - 2 + 1) := by
  rw [signedProductCoefficientStream_reconstruct u r hr xs ys lx ly hx hy]
  simp only [digitProductCoeffStream, List.map_map]
  rfl

/-- When both operands occupy their declared `r` limbs, interpolation supplies
the coefficients through degree `2r-2`; the one additional zero slot needed
by the binary product carry scan is appended here explicitly. -/
theorem signedProductCoefficientStream_padded
    (xs ys : List ℕ) (u r : ℕ) (hr : 0 < r)
    (hxlen : xs.length = r) (hylen : ys.length = r)
    (hx : ∀ d ∈ xs, d < 2 ^ u) (hy : ∀ d ∈ ys, d < 2 ^ u) :
    (signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat ++ [0] =
      digitProductCoeffStream xs ys (xs.length + ys.length) := by
  have hrecon := signedProductCoefficientStream_eq_digitProductCoeffStream
    u r hr xs ys (by omega) (by omega) hx hy
  have hdegA : (digitPolynomial xs).natDegree < r :=
    digitPolynomial_natDegree_lt xs hr (by omega)
  have hdegB : (digitPolynomial ys).natDegree < r :=
    digitPolynomial_natDegree_lt ys hr (by omega)
  have hmul := Polynomial.natDegree_mul_le
    (p := digitPolynomial xs) (q := digitPolynomial ys)
  have hdeg : (digitPolynomial xs * digitPolynomial ys).natDegree < 2 * r - 1 := by
    omega
  have hzero : (digitPolynomial xs * digitPolynomial ys).coeff (2 * r - 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt hdeg
  have hlen : xs.length + ys.length = (2 * r - 1) + 1 := by omega
  rw [hrecon, hlen]
  simp only [digitProductCoeffStream]
  rw [show 2 * r - 2 + 1 = 2 * r - 1 by omega]
  have hrange1 : List.range (2 * r - 1 + 1) = List.range (2 * r - 1) ++ [2 * r - 1] := by
    rw [show 2 * r - 1 + 1 = Nat.succ (2 * r - 1) by omega, List.range_succ]
  have hrange2 : List.range (2 * r - 1) = List.range (2 * r - 2) ++ [2 * r - 2] := by
    rw [show 2 * r - 1 = Nat.succ (2 * r - 2) by omega, List.range_succ]
  rw [hrange1, List.map_append, hrange2, List.map_append]
  simp [hzero]

/-- The exact signed-division stream can be handed directly to the existing
fixed-width carry scan. This gives a bounded-width radix representation of the
product with zero final carry; the fixed-width scan itself remains a separate
machine-cost obligation. -/
theorem signedProductCarryScan_correct_atSafeWidth
    (xs ys : List ℕ) (u r : ℕ) (hr : 0 < r)
    (hxlen : xs.length = r) (hylen : ys.length = r)
    (hx : ∀ d ∈ xs, d < 2 ^ u) (hy : ∀ d ∈ ys, d < 2 ^ u) :
    let coefficients := (signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat ++ [0]
    let width := tally (2 * u + Nat.clog 2 r + 1)
    let words := coefficients.map (short width.length)
    let output := binaryCarryScanFixed width words []
    output.1.length = 2 * r ∧
      (∀ d ∈ output.1, d.length = width.length) ∧
      (∀ d ∈ output.1, value d < 2 ^ width.length) ∧
      value output.2 = 0 ∧
      littleEndianValue (2 ^ width.length) (output.1.map value) =
        littleEndianValue (2 ^ width.length) xs * littleEndianValue (2 ^ width.length) ys := by
  let coeff := (signedExactQuotient (2 * r - 2).factorial
    (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
      (value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat ++ [0]
  let width : Tally := tally (2 * u + Nat.clog 2 r + 1)
  have hcoeff := signedProductCoefficientStream_padded
    xs ys u r hr hxlen hylen hx hy
  have hlenScan : ∀ cs carry,
      (binaryCarryScanFixed width cs carry).1.length = cs.length := by
    intro cs
    induction cs with
    | nil => intro carry; rfl
    | cons a rest ih =>
        intro carry
        simp only [binaryCarryScanFixed, List.length_cons]
        exact congrArg Nat.succ (ih _)
  have hcoeffLen : coeff.length = 2 * r := by
    simp [coeff, signedExactQuotient, signedLagrangeCoefficientStream]
    omega
  have houtputLen :
      (binaryCarryScanFixed width (coeff.map (short width.length)) []).1.length = 2 * r := by
    calc
      _ = (coeff.map (short width.length)).length := hlenScan _ _
      _ = coeff.length := by simp
      _ = 2 * r := hcoeffLen
  refine ⟨?_, ?_⟩
  · simpa [width, coeff] using houtputLen
  · simpa [coeff, hcoeff, hxlen, hylen] using
      (binaryCarryScanFixed_digitProduct_correct_atSafeWidth xs ys u r hr
        (by omega) hx hy)

/-- One binary long-division digit. If the incoming remainder is below the
positive divisor, doubling it and adding one bit can require at most one
subtraction of that divisor. -/
def shortDivisionNatStep (d remainder : ℕ) (bit : Bool) : Bool × ℕ :=
  let next := 2 * remainder + digit bit
  if d ≤ next then (true, next - d) else (false, next)

theorem shortDivisionNatStep_correct {d remainder : ℕ} (hd : 0 < d)
    (hrem : remainder < d) (bit : Bool) :
    let step := shortDivisionNatStep d remainder bit
    2 * remainder + digit bit = d * digit step.1 + step.2 ∧ step.2 < d := by
  dsimp only [shortDivisionNatStep]
  split_ifs with h
  · have hn : 2 * remainder + digit bit < 2 * d := by
      have := digit_le bit
      omega
    constructor
    · simp only [d1, mul_one]
      omega
    · omega
  · have hn : 2 * remainder + digit bit < 2 * d := by
      have := digit_le bit
      omega
    constructor
    · simp only [d0, mul_zero, zero_add]
    · omega

/-- Streaming state for a binary divisor pass: the remainder stays short, and
the emitted quotient bits are stored in little-endian order by prepending each
new low-order quotient bit. The input bit list is read most-significant first. -/
def shortDivisionTrans (d : ℕ) (state : ℕ × Word) (bit : Bool) : ℕ × Word :=
  let step := shortDivisionNatStep d state.1 bit
  (step.2, step.1 :: state.2)

def shortDivisionMachine (d : ℕ) (bits : Word) : ℕ × Word :=
  bits.foldl (shortDivisionTrans d) (0, [])

private theorem backvalue_cons (bit : Bool) (bits : Word) :
    backvalue (bit :: bits) = backvalue bits + 2 ^ bits.length * digit bit := by
  simp [backvalue, value_append, Nat.add_comm]

/-- Exact long-division invariant for any starting quotient prefix and
remainder. After each input bit the remainder is still below the divisor. -/
theorem shortDivisionMachine_spec {d : ℕ} (hd : 0 < d) :
    ∀ bits (remainder : ℕ) (quotient : Word),
      remainder < d →
      2 ^ bits.length * (d * value quotient + remainder) + backvalue bits =
        d * value (bits.foldl (shortDivisionTrans d) (remainder, quotient)).2 +
          (bits.foldl (shortDivisionTrans d) (remainder, quotient)).1 := by
  intro bits
  induction bits with
  | nil => intro remainder quotient hrem; simp [backvalue]
  | cons bit bits ih =>
      intro remainder quotient hrem
      let step := shortDivisionNatStep d remainder bit
      have hstep := shortDivisionNatStep_correct hd hrem bit
      have htail := ih step.2 (step.1 :: quotient)
        (shortDivisionNatStep_correct hd hrem bit).2
      have hq : value (step.1 :: quotient) = digit step.1 + 2 * value quotient := by
        simp [value, Nat.mul_comm]
      simp only [List.length_cons, pow_succ, List.foldl_cons, shortDivisionTrans]
      rw [backvalue_cons]
      dsimp only [step] at htail hq ⊢
      rcases hstep with ⟨hdiv, hrem⟩
      rw [hq] at htail
      have hlocal :
          2 * (d * value quotient + remainder) + digit bit =
            d * (digit step.1 + 2 * value quotient) + step.2 := by
        nlinarith [hdiv]
      calc
        _ = 2 ^ bits.length *
              (2 * (d * value quotient + remainder) + digit bit) + backvalue bits := by ring
        _ = 2 ^ bits.length *
              (d * (digit step.1 + 2 * value quotient) + step.2) + backvalue bits := by
                rw [hlocal]
        _ = _ := htail

theorem shortDivisionMachine_remainder_lt {d : ℕ} (hd : 0 < d) :
    ∀ (bits : Word) (remainder : ℕ) (quotient : Word), remainder < d →
      (bits.foldl (shortDivisionTrans d) (remainder, quotient)).1 < d := by
  intro bits
  induction bits with
  | nil => intro remainder quotient h; exact h
  | cons bit bits ih =>
      intro remainder quotient hrem
      have hstep := (shortDivisionNatStep_correct hd hrem bit).2
      exact ih _ _ hstep

/-- With zero initial remainder and quotient, the pass returns the Euclidean
quotient and remainder of the input word's MSB-first interpretation. -/
theorem shortDivisionMachine_value {d : ℕ} (hd : 0 < d) (bits : Word) :
    backvalue bits = d * value (shortDivisionMachine d bits).2 +
      (shortDivisionMachine d bits).1 ∧
    (shortDivisionMachine d bits).1 < d := by
  have h := shortDivisionMachine_spec hd bits 0 [] hd
  have hr := shortDivisionMachine_remainder_lt hd bits 0 [] hd
  simpa [shortDivisionMachine, backvalue] using And.intro h hr

/-- The machine-level division digit keeps the divisor and remainder in
little-endian binary words. The incoming input digit is the next most
significant bit, so `bit :: remainder` represents `2 * remainder + bit`.
The returned Boolean is the emitted quotient digit. -/
def shortDivisionWordStep (bit : Bool) (state : Word × Word) : Bool × (Word × Word) :=
  let divisor := state.1
  let next := bit :: state.2
  let divisorWide := divisor ++ [false]
  if more (divisorWide, next) then
    (false, (divisor, sized divisor.length next))
  else
    (true, (divisor, sized divisor.length (sub (next, divisorWide)).1))

/-- A binary-word division digit computes the same bounded-remainder
transition as the abstract Nat recurrence. The divisor register is preserved
at its short width, and the remainder register stays at that width. -/
theorem shortDivisionWordStep_correct (divisor remainder : Word) (bit : Bool)
    (hwidth : remainder.length = divisor.length)
    (hrem : value remainder < value divisor) :
    let step := shortDivisionWordStep bit (divisor, remainder)
    2 * value remainder + digit bit =
      value divisor * digit step.1 + value step.2.2 ∧
    value step.2.2 < value divisor ∧
    step.2.2.length = divisor.length := by
  have hdivPos : 0 < value divisor := by omega
  have hnext : value (bit :: remainder) = 2 * value remainder + digit bit := by
    simp [value_cons, Nat.add_comm]
  have hwide : value (divisor ++ [false]) = value divisor := by
    simp [value_append]
  have hnextBound : value (bit :: remainder) < 2 * value divisor := by
    have hb := digit_le bit
    omega
  let next := bit :: remainder
  let divisorWide := divisor ++ [false]
  by_cases hlt : value next < value divisor
  · have hmore : more (divisorWide, next) = true := by
      apply (more_lt _ _).2
      simpa [divisorWide, hwide] using hlt
    have hstep : shortDivisionWordStep bit (divisor, remainder) =
        (false, (divisor, sized divisor.length next)) := by
      simp [shortDivisionWordStep, next, divisorWide, hmore]
    have hsmall : value next < 2 ^ divisor.length := by
      exact lt_of_lt_of_le hlt (Nat.le_of_lt (value_lt divisor))
    rw [hstep]
    simp only [d0, Nat.mul_zero, Nat.add_zero]
    rw [sized_low, Nat.mod_eq_of_lt hsmall, hnext]
    constructor
    · omega
    constructor
    · rw [← hnext]
      exact hlt
    · simp
  · have hge : value divisor ≤ value next := Nat.le_of_not_gt hlt
    have hmore : more (divisorWide, next) = false := by
      cases hm : more (divisorWide, next) with
      | false => rfl
      | true =>
          have hlt' : value next < value divisor := by
            simpa [divisorWide, hwide] using (more_lt _ _).1 hm
          exact (False.elim ((not_lt_of_ge hge) hlt'))
    have hgeWide : value divisorWide ≤ value next := by
      simpa [divisorWide, hwide] using hge
    have hsub := sub_val_le next divisorWide hgeWide
    have hrem' : value (sub (next, divisorWide)).1 = value next - value divisor := by
      simpa [divisorWide, hwide] using hsub
    have hnextLt : value next < 2 * value divisor := by
      simpa [next] using hnextBound
    have hresultlt : value next - value divisor < value divisor := by
      omega
    have hresultlt' : value (sub (next, divisorWide)).1 < value divisor := by
      rw [hrem']
      exact hresultlt
    have hsmall : value (sub (next, divisorWide)).1 < 2 ^ divisor.length :=
      lt_of_lt_of_le hresultlt' (Nat.le_of_lt (value_lt divisor))
    have hstep : shortDivisionWordStep bit (divisor, remainder) =
        (true, (divisor, sized divisor.length (sub (next, divisorWide)).1)) := by
      simp [shortDivisionWordStep, next, divisorWide, hmore]
    rw [hstep]
    simp only [d1, Nat.mul_one]
    rw [sized_low, Nat.mod_eq_of_lt hsmall]
    refine ⟨?_, hresultlt', by simp⟩
    rw [hrem']
    calc
      2 * value remainder + digit bit = value next := hnext.symm
      _ = value divisor + (value next - value divisor) := (Nat.add_sub_of_le hge).symm

@[fun_prop] private theorem easy_sizedDivisor :
    Easy (fun p : Word × Word => sized p.1.length p.2) := by
  have hr : Easy (fun p : Word × Word => (ruler p.1, p.2)) :=
    (Easy.ruler Easy.fst).pair Easy.snd
  have hw : Easy (fun p : Word × Word => (tally p.1.length, p.2)) := by
    simpa [ruler, tally] using hr
  exact easy_resize hw

@[fun_prop] private theorem shortDivisionWordStep_easy :
    Easy (fun p : Bool × (Word × Word) => shortDivisionWordStep p.1 p.2) := by
  let test := fun p : Bool × (Word × Word) => more (p.2.1 ++ [false], p.1 :: p.2.2)
  let low := fun p : Bool × (Word × Word) =>
    (false, (p.2.1, sized p.2.1.length (p.1 :: p.2.2)))
  let high := fun p : Bool × (Word × Word) =>
    (true, (p.2.1, sized p.2.1.length
      (sub (p.1 :: p.2.2, p.2.1 ++ [false])).1))
  have htest : Easy test := by fun_prop
  have hdiv : Easy (fun p : Bool × (Word × Word) => p.2.1) := by fun_prop
  have hlowArg : Easy (fun p : Bool × (Word × Word) => (p.2.1, p.1 :: p.2.2)) := by
    fun_prop
  have hlowRem := hlowArg.compose easy_sizedDivisor
  have hlowState := Easy.pair hdiv hlowRem
  have hlow := (Easy.const false).pair hlowState
  have hsubArg : Easy (fun p : Bool × (Word × Word) =>
      (p.1 :: p.2.2, p.2.1 ++ [false])) := by fun_prop
  have hsub := hsubArg.compose (easy_sub Easy.identity)
  have hhighArg := Easy.pair hdiv hsub.fstCompose
  have hhighRem := hhighArg.compose easy_sizedDivisor
  have hhighState := Easy.pair hdiv hhighRem
  have hhigh := (Easy.const true).pair hhighState
  have hargs : Easy (fun p : Bool × (Word × Word) => (test p, p)) :=
    Easy.pair htest Easy.identity
  have hselect := hargs.compose (Easy.ifst hhigh hlow)
  simpa [shortDivisionWordStep, test, low, high] using hselect

/-- One binary division digit is a real bounded tape task. Its workspace is
linear in the two word registers, so when the remainder has the divisor's
width this transition uses only short-word space. -/
theorem shortDivisionWordStep_bounded :
    BoundedTask
      (fun p : {p : Bool × (Word × Word) // p.2.2.length = p.2.1.length} => size p.val)
      (fun p => (send p.val).count + size p.val)
      (fun p => send p.val)
      (fun p => send (shortDivisionWordStep p.val.1 p.val.2)) := by
  let call : Task
      (fun p : {p : Bool × (Word × Word) // p.2.2.length = p.2.1.length} => size p.val)
      (fun p => send p.val)
      (fun p => send (shortDivisionWordStep p.val.1 p.val.2)) :=
    shortDivisionWordStep_easy.on Subtype.val
  exact BoundedTask.of_time call

/-- Fixed-width quotient/remainder scan state. Quotient digits are prepended
while numerator bits are read most-significant first, yielding the quotient in
the little-endian word convention. The quotient register is kept at a caller
chosen short width throughout the scan. -/
def shortDivisionQuotientStateStep (quotientWidth : ℕ) (bit : Bool)
    (state : Word × (Word × Word)) : Word × (Word × Word) :=
  let division := shortDivisionWordStep bit (state.2.1, state.2.2)
  (sized quotientWidth (division.1 :: state.1), division.2)

def shortDivisionQuotientStateOK (quotientWidth : ℕ) (_bit : Bool)
    (state : Word × (Word × Word)) : Prop :=
  state.1.length = quotientWidth ∧
    state.2.2.length = state.2.1.length ∧
    value state.2.2 < value state.2.1

@[fun_prop] private theorem easy_sizedFixed (width : ℕ) :
    Easy (fun word : Word => sized width word) := by
  have pair : Easy (fun word : Word => (tally width, word)) :=
    (Easy.const (tally width)).pair Easy.identity
  have result := easy_resize pair
  simpa [sized] using result

@[fun_prop] private theorem shortDivisionQuotientStateStep_easy (width : ℕ) :
    Easy (fun p : Bool × (Word × (Word × Word)) =>
      shortDivisionQuotientStateStep width p.1 p.2) := by
  unfold shortDivisionQuotientStateStep
  fun_prop

private theorem shortDivisionQuotientStateStep_invariants
    (width : ℕ) (bit : Bool) (state : Word × (Word × Word))
    (hok : shortDivisionQuotientStateOK width bit state) :
    shortDivisionQuotientStateOK width bit
        (shortDivisionQuotientStateStep width bit state) ∧
      (shortDivisionQuotientStateStep width bit state).2.1.length = state.2.1.length := by
  have hdiv := shortDivisionWordStep_correct state.2.1 state.2.2 bit hok.2.1 hok.2.2
  have hdivisor :
      (shortDivisionQuotientStateStep width bit state).2.1 = state.2.1 := by
    dsimp [shortDivisionQuotientStateStep, shortDivisionWordStep]
    split_ifs <;> rfl
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · simp [shortDivisionQuotientStateStep, sized_length]
    · rw [hdivisor]
      exact hdiv.2.2
    · rw [hdivisor]
      exact hdiv.2.1
  · rw [hdivisor]

set_option maxHeartbeats 1000000
/-- The fixed-width division scan returns the quotient word and bounded
remainder together. Its trace bound is parameterized by per-stage budgets;
`shortDivisionQuotientScan_stageBudgets` supplies these from the three register
widths. -/
theorem shortDivisionQuotientScan_bounded_separate (width : ℕ) :
    let I := {p : Unit × ℕ × ℕ × List Bool × (Word × (Word × Word)) //
      ValidStages (fun bit state => shortDivisionQuotientStateOK width bit state)
        (shortDivisionQuotientStateStep width) p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun bit state => (send (bit, state)).count + size (bit, state))
        p.2.2.1 (shortDivisionQuotientStateStep width) p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun bit state => size (bit, state)) p.2.1
        (shortDivisionQuotientStateStep width) p.2.2.2.1 p.2.2.2.2}
    BoundedTask
      (fun p : I => (p.val.2.1 + 1) * p.val.2.2.2.1.length +
        size p.val.2.2.2.1)
      (fun p => p.val.2.2.1 + size p.val.2.2.2.1)
      (fun p => send p.val.2.2.2)
      (fun p => send (runStages (shortDivisionQuotientStateStep width)
        p.val.2.2.2.1 p.val.2.2.2.2)) := by
  have one : BoundedTask
      (fun p : {p : Unit × Bool × (Word × (Word × Word)) //
        shortDivisionQuotientStateOK width p.2.1 p.2.2} => size p.val.2)
      (fun p => (send p.val.2).count + size p.val.2)
      (fun p => send p.val.2)
      (fun p => send (shortDivisionQuotientStateStep width p.val.2.1 p.val.2.2)) := by
    have base := BoundedTask.of_time (shortDivisionQuotientStateStep_easy width)
    exact base.on (fun p : {p : Unit × Bool × (Word × (Word × Word)) //
      shortDivisionQuotientStateOK width p.2.1 p.2.2} => p.val.2)
  simpa only [] using runStages_bounded_separate
    (fun _ bit state => shortDivisionQuotientStateOK width bit state)
    (shortDivisionQuotientStateStep width)
    (fun _ bit state => size (bit, state))
    (fun _ bit state => (send (bit, state)).count + size (bit, state))
    one

private theorem shortDivisionQuotientState_size
    (width : ℕ) (state : Word × (Word × Word))
    (hq : state.1.length = width) (hd : state.2.1.length = state.2.2.length) :
    size state = 2 * width + 4 * state.2.1.length + 5 := by
  rw [size_prod, size_prod, size_word, size_word, size_word, hq, hd]
  omega

private theorem shortDivisionQuotientInput_size
    (width : ℕ) (bit : Bool) (state : Word × (Word × Word))
    (hq : state.1.length = width) (hd : state.2.1.length = state.2.2.length) :
    size (bit, state) = 2 * width + 4 * state.2.1.length + 7 := by
  calc
    size (bit, state) = size bit + size state + 1 := by rw [size_prod]
    _ = 1 + (2 * width + 4 * state.2.1.length + 5) + 1 := by
      rw [size_bit, shortDivisionQuotientState_size width state hq hd]
    _ = _ := by omega

/-- Exact encoded bounds for each fixed-width quotient/remainder transition.
For quotient width `q` and divisor width `d`, stage time is `2q+4d+7` and
stage space is `4q+8d+14`. -/
theorem shortDivisionQuotientScan_stageBudgets
    (quotientWidth divisorWidth : ℕ) (bits : List Bool)
    (state : Word × (Word × Word))
    (hvalid : ValidStages
      (fun bit state => shortDivisionQuotientStateOK quotientWidth bit state)
      (shortDivisionQuotientStateStep quotientWidth) bits state)
    (hinitial : shortDivisionQuotientStateOK quotientWidth (default : Bool) state)
    (hdivisor : state.2.1.length = divisorWidth) :
    StageBudget (fun bit state => size (bit, state))
      (2 * quotientWidth + 4 * divisorWidth + 7)
      (shortDivisionQuotientStateStep quotientWidth) bits state ∧
    StageBudget (fun bit state => (send (bit, state)).count + size (bit, state))
      (4 * quotientWidth + 8 * divisorWidth + 14)
      (shortDivisionQuotientStateStep quotientWidth) bits state := by
  induction bits generalizing state with
  | nil =>
      have hsize := shortDivisionQuotientState_size quotientWidth state hinitial.1
        hinitial.2.1.symm
      rw [hdivisor] at hsize
      constructor <;> simp [StageBudget, hsize] <;> omega
  | cons bit bits ih =>
      rcases hvalid with ⟨hok, htail⟩
      have hstep := shortDivisionQuotientStateStep_invariants quotientWidth bit state hok
      have hsize := shortDivisionQuotientState_size quotientWidth state hok.1 hok.2.1.symm
      rw [hdivisor] at hsize
      have hdivisorNext :
          (shortDivisionQuotientStateStep quotientWidth bit state).2.1.length = divisorWidth := by
        rw [hstep.2, hdivisor]
      have htailBudget := ih _ htail hstep.1 hdivisorNext
      have hin : size (bit, state) =
          2 * quotientWidth + 4 * divisorWidth + 7 := by
        rw [shortDivisionQuotientInput_size quotientWidth bit state hok.1 hok.2.1.symm,
          hdivisor]
      constructor
      · refine ⟨?_, ?_, htailBudget.1⟩
        · rw [hsize]
          omega
        · change size (bit, state) ≤
            2 * quotientWidth + 4 * divisorWidth + 7 + size bit + 1
          rw [hin]
          omega
      · refine ⟨?_, ?_, htailBudget.2⟩
        · rw [hsize]
          omega
        · change (send (bit, state)).count + size (bit, state) ≤
            4 * quotientWidth + 8 * divisorWidth + 14 + size bit + 1
          rw [show (send (bit, state)).count = size (bit, state) from rfl,
            hin]
          omega

/-- Actual bounded task for the fixed-width quotient and remainder scan.
With numerator length `L`, quotient width `q`, and divisor width `d`, its time
is at most `(2q+4d+8)L + |bits|`, and its space is at most
`4q+8d+14 + |bits|`. -/
theorem shortDivisionQuotientScan_bounded (quotientWidth divisorWidth : ℕ)
    (bits : List Bool) (state : Word × (Word × Word))
    (hvalid : ValidStages
      (fun bit state => shortDivisionQuotientStateOK quotientWidth bit state)
      (shortDivisionQuotientStateStep quotientWidth) bits state)
    (hinitial : shortDivisionQuotientStateOK quotientWidth (default : Bool) state)
    (hdivisor : state.2.1.length = divisorWidth) :
    BoundedTask
      (fun _ : Unit => (2 * quotientWidth + 4 * divisorWidth + 8) *
        bits.length + size bits)
      (fun _ => 4 * quotientWidth + 8 * divisorWidth + 14 + size bits)
      (fun _ => send (bits, state))
      (fun _ => send (runStages (shortDivisionQuotientStateStep quotientWidth)
        bits state)) := by
  let I := {p : Unit × ℕ × ℕ × List Bool × (Word × (Word × Word)) //
    ValidStages (fun bit state => shortDivisionQuotientStateOK quotientWidth bit state)
      (shortDivisionQuotientStateStep quotientWidth) p.2.2.2.1 p.2.2.2.2 ∧
    StageBudget (fun bit state => (send (bit, state)).count + size (bit, state))
      p.2.2.1 (shortDivisionQuotientStateStep quotientWidth)
      p.2.2.2.1 p.2.2.2.2 ∧
    StageBudget (fun bit state => size (bit, state)) p.2.1
      (shortDivisionQuotientStateStep quotientWidth) p.2.2.2.1 p.2.2.2.2}
  have hbud := shortDivisionQuotientScan_stageBudgets quotientWidth divisorWidth
    bits state hvalid hinitial hdivisor
  let packed : I := ⟨((), 2 * quotientWidth + 4 * divisorWidth + 7,
      4 * quotientWidth + 8 * divisorWidth + 14, bits, state),
    ⟨hvalid, hbud.2, hbud.1⟩⟩
  have generic := (shortDivisionQuotientScan_bounded_separate quotientWidth).on
    (fun _ : Unit => packed)
  exact generic.conform (fun _ => by simp [packed, I])
    (fun _ => by simp [packed, I])
    (fun _ => by simp [packed, I]) (fun _ => by simp [packed, I])

/-- Certificate that the untruncated quotient prefix fits the chosen fixed
quotient register at every scanned bit. This is needed only for the quotient
register; the remainder bound is maintained by the transition itself. -/
def shortDivisionQuotientNoOverflow (width : ℕ) : List Bool →
    Word × (Word × Word) → Prop
  | [], _ => True
  | bit :: bits, state =>
      value ((shortDivisionWordStep bit (state.2.1, state.2.2)).1 :: state.1) < 2 ^ width ∧
        shortDivisionQuotientNoOverflow width bits
          (shortDivisionQuotientStateStep width bit state)

/-- A global numerator bound supplies the no-overflow certificate needed by
the fixed-width quotient scan. The prefix identity is the usual radix
decomposition into the processed quotient/remainder state and unprocessed
input suffix. -/
theorem shortDivisionQuotientNoOverflow_of_bound (width : ℕ) :
    ∀ (bits : List Bool) (state : Word × (Word × Word)) (total : ℕ),
      ValidStages (fun bit state => shortDivisionQuotientStateOK width bit state)
        (shortDivisionQuotientStateStep width) bits state →
      shortDivisionQuotientStateOK width (default : Bool) state →
      0 < value state.2.1 →
      total = 2 ^ bits.length * (value state.2.1 * value state.1 + value state.2.2) +
        backvalue bits →
      total < value state.2.1 * 2 ^ width →
      shortDivisionQuotientNoOverflow width bits state := by
  intro bits
  induction bits with
  | nil => intro state total _ _ _ _ _; trivial
  | cons bit bits ih =>
      intro state total hvalid hstate hd htotal hbound
      rcases hvalid with ⟨hok, htail⟩
      have hdivision := shortDivisionWordStep_correct state.2.1 state.2.2 bit
        hok.2.1 hok.2.2
      let rawWord := (shortDivisionWordStep bit (state.2.1, state.2.2)).1 :: state.1
      let rawQuotient := value rawWord
      let nextState := shortDivisionQuotientStateStep width bit state
      have hlocal :
          2 * (value state.2.1 * value state.1 + value state.2.2) + digit bit =
            value state.2.1 * rawQuotient + value nextState.2.2 := by
        have hq : rawQuotient =
            digit (shortDivisionWordStep bit (state.2.1, state.2.2)).1 +
              2 * value state.1 := by
          simp [rawQuotient, rawWord, value_cons, Nat.add_comm]
        have hnewRem : nextState.2.2 =
            (shortDivisionWordStep bit (state.2.1, state.2.2)).2.2 := rfl
        rw [hnewRem, hq]
        nlinarith [hdivision.1]
      have hprefixTail :
          total = 2 ^ bits.length *
              (value state.2.1 * rawQuotient + value nextState.2.2) +
            backvalue bits := by
        have hprefix : total =
            2 ^ (bits.length + 1) *
                (value state.2.1 * value state.1 + value state.2.2) +
              backvalue (bit :: bits) := by
          simpa [List.length_cons] using htotal
        calc
          total = 2 ^ bits.length *
              (2 * (value state.2.1 * value state.1 + value state.2.2) + digit bit) +
              backvalue bits := by
                rw [hprefix, pow_succ, backvalue_cons]
                ring
          _ = 2 ^ bits.length *
              (value state.2.1 * rawQuotient + value nextState.2.2) +
              backvalue bits := by rw [hlocal]
      have hrawBound : rawQuotient < 2 ^ width := by
        have hscale : 1 ≤ 2 ^ bits.length := Nat.one_le_two_pow
        have hprod : value state.2.1 * rawQuotient ≤
            2 ^ bits.length *
              (value state.2.1 * rawQuotient + value nextState.2.2) + backvalue bits := by
          calc
            _ = 1 * (value state.2.1 * rawQuotient) := by omega
            _ ≤ 2 ^ bits.length * (value state.2.1 * rawQuotient) :=
              Nat.mul_le_mul_right _ hscale
            _ ≤ 2 ^ bits.length *
                (value state.2.1 * rawQuotient + value nextState.2.2) :=
              Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
            _ ≤ _ := Nat.le_add_right _ _
        have hprodTotal : value state.2.1 * rawQuotient ≤ total := by
          rw [← hprefixTail] at hprod
          exact hprod
        by_contra hnot
        have hge : 2 ^ width ≤ rawQuotient := Nat.le_of_not_gt hnot
        have hmul := Nat.mul_le_mul_left (value state.2.1) hge
        omega
      have hnextFit : value nextState.1 = rawQuotient := by
        dsimp [nextState, shortDivisionQuotientStateStep]
        rw [sized_low, Nat.mod_eq_of_lt hrawBound]
      have hnextOK := shortDivisionQuotientStateStep_invariants width bit state hok
      have hdivKeep : nextState.2.1 = state.2.1 := by
        dsimp [nextState, shortDivisionQuotientStateStep, shortDivisionWordStep]
        split_ifs <;> rfl
      have htailPrefix :
          total = 2 ^ bits.length *
            (value nextState.2.1 * value nextState.1 + value nextState.2.2) +
              backvalue bits := by
        rw [hdivKeep, hnextFit]
        exact hprefixTail
      have htailNo := ih nextState total htail hnextOK.1
        (by rw [hdivKeep]; exact hd) htailPrefix
        (by rw [hdivKeep]; exact hbound)
      exact ⟨by simpa [rawQuotient, rawWord] using hrawBound, htailNo⟩

/-- Exact streamed quotient/remainder identity. The quotient output is a
fixed-width little-endian register, with `shortDivisionQuotientNoOverflow`
certifying that no significant quotient bit was discarded. -/
theorem shortDivisionQuotientScan_spec (width : ℕ) :
    ∀ (bits : List Bool) (state : Word × (Word × Word)),
      ValidStages (fun bit state => shortDivisionQuotientStateOK width bit state)
        (shortDivisionQuotientStateStep width) bits state →
      shortDivisionQuotientNoOverflow width bits state →
      2 ^ bits.length * (value state.2.1 * value state.1 + value state.2.2) +
          backvalue bits =
        value state.2.1 *
            value (runStages (shortDivisionQuotientStateStep width) bits state).1 +
          value (runStages (shortDivisionQuotientStateStep width) bits state).2.2 := by
  intro bits
  induction bits with
  | nil =>
      intro state _ _
      simp [runStages, backvalue]
  | cons bit bits ih =>
      intro state hvalid hno
      rcases hvalid with ⟨hok, htail⟩
      rcases hno with ⟨hnofit, hnotail⟩
      have hdivision := shortDivisionWordStep_correct state.2.1 state.2.2 bit
        hok.2.1 hok.2.2
      have hqValue :
          value (shortDivisionQuotientStateStep width bit state).1 =
            digit (shortDivisionWordStep bit (state.2.1, state.2.2)).1 +
              2 * value state.1 := by
        dsimp [shortDivisionQuotientStateStep]
        rw [sized_low, Nat.mod_eq_of_lt hnofit]
        simp [value_cons, Nat.add_comm]
      have hlocal :
          2 * (value state.2.1 * value state.1 + value state.2.2) + digit bit =
            value state.2.1 *
              (digit (shortDivisionWordStep bit (state.2.1, state.2.2)).1 +
                2 * value state.1) +
              value (shortDivisionQuotientStateStep width bit state).2.2 := by
        have hrem := hdivision.1
        have hnewRem :
            (shortDivisionQuotientStateStep width bit state).2.2 =
              (shortDivisionWordStep bit (state.2.1, state.2.2)).2.2 := rfl
        rw [hnewRem]
        nlinarith
      have htailSpec := ih (shortDivisionQuotientStateStep width bit state)
        htail hnotail
      have hdivKeep :
          (shortDivisionQuotientStateStep width bit state).2.1 = state.2.1 := by
        dsimp [shortDivisionQuotientStateStep, shortDivisionWordStep]
        split_ifs <;> rfl
      simp only [List.length_cons, pow_succ, runStages, backvalue_cons]
      rw [hqValue, hdivKeep] at htailSpec
      calc
        _ = 2 ^ bits.length *
              (2 * (value state.2.1 * value state.1 + value state.2.2) + digit bit) +
              backvalue bits := by ring
        _ = 2 ^ bits.length *
              (value state.2.1 *
                (digit (shortDivisionWordStep bit (state.2.1, state.2.2)).1 +
                  2 * value state.1) +
                value (shortDivisionQuotientStateStep width bit state).2.2) +
              backvalue bits := by rw [hlocal]
        _ = _ := htailSpec

/-- A zero-quotient, zero-remainder scan state at caller-chosen register
widths. -/
def shortDivisionQuotientInitial (quotientWidth : ℕ) (divisor : Word) :
    Word × (Word × Word) :=
  (short quotientWidth 0, (divisor, short divisor.length 0))

private theorem shortDivisionQuotientInitial_ok (width : ℕ) (divisor : Word)
    (hd : 0 < value divisor) :
    shortDivisionQuotientStateOK width false
      (shortDivisionQuotientInitial width divisor) := by
  constructor
  · simp [shortDivisionQuotientInitial, short_length]
  · constructor
    · simp [shortDivisionQuotientInitial, short_length]
    · simp [shortDivisionQuotientInitial, value_short]
      exact hd

private theorem shortDivisionQuotientValidStages (width : ℕ) :
    ∀ (bits : List Bool) (state : Word × (Word × Word)),
      shortDivisionQuotientStateOK width (default : Bool) state →
      ValidStages (fun bit state => shortDivisionQuotientStateOK width bit state)
        (shortDivisionQuotientStateStep width) bits state := by
  intro bits
  induction bits with
  | nil => intro state hstate; simp [ValidStages]
  | cons bit bits ih =>
      intro state hstate
      have hstep := shortDivisionQuotientStateStep_invariants width bit state hstate
      exact ⟨hstate, ih _ hstep.1⟩

private theorem shortDivisionQuotientScan_finalOK (width : ℕ) :
    ∀ (bits : List Bool) (state : Word × (Word × Word)),
      ValidStages (fun bit state => shortDivisionQuotientStateOK width bit state)
        (shortDivisionQuotientStateStep width) bits state →
      shortDivisionQuotientStateOK width (default : Bool) state →
      shortDivisionQuotientStateOK width (default : Bool)
        (runStages (shortDivisionQuotientStateStep width) bits state) := by
  intro bits
  induction bits with
  | nil => intro state _ hinit; exact hinit
  | cons bit bits ih =>
      intro state hvalid hinit
      rcases hvalid with ⟨hok, htail⟩
      have hnext := shortDivisionQuotientStateStep_invariants width bit state hok
      exact ih _ htail hnext.1

private theorem shortDivisionQuotientScan_divisor_preserved (width : ℕ) :
    ∀ (bits : List Bool) (state : Word × (Word × Word)),
      (runStages (shortDivisionQuotientStateStep width) bits state).2.1 = state.2.1 := by
  intro bits
  induction bits with
  | nil => intro state; rfl
  | cons bit bits ih =>
      intro state
      simp only [runStages]
      have hstep :
          (shortDivisionQuotientStateStep width bit state).2.1 = state.2.1 := by
        dsimp [shortDivisionQuotientStateStep, shortDivisionWordStep]
        split_ifs <;> rfl
      rw [ih, hstep]

/-- For a positive divisor and a valid no-overflow certificate, the staged
fixed-width scan returns the Euclidean quotient and a remainder below the
divisor. -/
theorem shortDivisionQuotientScan_correct (width : ℕ) (bits divisor : Word)
    (hd : 0 < value divisor)
    (hvalid : ValidStages (fun bit state => shortDivisionQuotientStateOK width bit state)
      (shortDivisionQuotientStateStep width) bits
      (shortDivisionQuotientInitial width divisor))
    (hno : shortDivisionQuotientNoOverflow width bits
      (shortDivisionQuotientInitial width divisor)) :
    backvalue bits = value divisor *
        value (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).1 +
        value (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).2.2 ∧
      value (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).2.2 < value divisor := by
  have hinit := shortDivisionQuotientInitial_ok width divisor hd
  have hspec := shortDivisionQuotientScan_spec width bits
    (shortDivisionQuotientInitial width divisor) hvalid hno
  have hfinal := shortDivisionQuotientScan_finalOK width bits
    (shortDivisionQuotientInitial width divisor) hvalid hinit
  have hqzero : value (shortDivisionQuotientInitial width divisor).1 = 0 := by
    simp [shortDivisionQuotientInitial, value_short]
  have hrzero : value (shortDivisionQuotientInitial width divisor).2.2 = 0 := by
    simp [shortDivisionQuotientInitial, value_short]
  constructor
  · simpa [shortDivisionQuotientInitial, hqzero, hrzero] using hspec
  · have hdiv := shortDivisionQuotientScan_divisor_preserved width bits
      (shortDivisionQuotientInitial width divisor)
    change (runStages (shortDivisionQuotientStateStep width) bits
        (shortDivisionQuotientInitial width divisor)).1.length = width ∧
      (runStages (shortDivisionQuotientStateStep width) bits
        (shortDivisionQuotientInitial width divisor)).2.2.length =
        (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).2.1.length ∧
      value (runStages (shortDivisionQuotientStateStep width) bits
        (shortDivisionQuotientInitial width divisor)).2.2 <
        value (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).2.1 at hfinal
    rw [hdiv] at hfinal
    exact hfinal.2.2

/-- A positive divisor and a strict numerator bound establish both the
validity and no-overflow certificates for the fixed-width quotient scan. -/
theorem shortDivisionQuotientScan_of_bound (width : ℕ) (bits divisor : Word)
    (hd : 0 < value divisor)
    (hbound : backvalue bits < value divisor * 2 ^ width) :
    backvalue bits = value divisor *
        value (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).1 +
        value (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).2.2 ∧
      value (runStages (shortDivisionQuotientStateStep width) bits
          (shortDivisionQuotientInitial width divisor)).2.2 < value divisor := by
  have hinit := shortDivisionQuotientInitial_ok width divisor hd
  have hvalid := shortDivisionQuotientValidStages width bits
    (shortDivisionQuotientInitial width divisor) hinit
  have htotal : backvalue bits =
      2 ^ bits.length * (value divisor *
        value (shortDivisionQuotientInitial width divisor).1 +
        value (shortDivisionQuotientInitial width divisor).2.2) + backvalue bits := by
    simp [shortDivisionQuotientInitial, value_short]
  have hno := shortDivisionQuotientNoOverflow_of_bound width bits
    (shortDivisionQuotientInitial width divisor) (backvalue bits)
    hvalid hinit hd htotal hbound
  exact shortDivisionQuotientScan_correct width bits divisor hd hvalid hno

/-- The streaming state retains the short divisor and remainder together with
the most recently emitted quotient bit. Keeping one quotient bit is enough to
preserve the local transition state; this remainder pass does not materialize
the long quotient word. -/
def shortDivisionRemainderStateStep (bit : Bool)
    (state : Bool × (Word × Word)) : Bool × (Word × Word) :=
  shortDivisionWordStep bit state.2

def shortDivisionRemainderStateOK (_bit : Bool)
    (state : Bool × (Word × Word)) : Prop :=
  state.2.2.length = state.2.1.length ∧
    value state.2.2 < value state.2.1

private theorem shortDivisionRemainderStateStep_easy :
    Easy (fun p : Bool × (Bool × (Word × Word)) =>
      shortDivisionRemainderStateStep p.1 p.2) := by
  have prepare : Easy (fun p : Bool × (Bool × (Word × Word)) => (p.1, p.2.2)) := by
    fun_prop
  exact prepare.compose shortDivisionWordStep_easy

set_option maxHeartbeats 1000000
/-- A whole most-significant-first remainder scan is an actual bounded tape
task. Its cost is the number of input bits times the supplied per-stage
short-register time bound; workspace is the supplied short-register stage
bound plus the input bit list. The stage budgets can be instantiated from the
fixed-width divisor/remainder invariant. -/
theorem shortDivisionRemainderScan_bounded_separate :
    let I := {p : Unit × ℕ × ℕ × List Bool × (Bool × (Word × Word)) //
      ValidStages shortDivisionRemainderStateOK
        shortDivisionRemainderStateStep p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun bit state => (send (bit, state)).count + size (bit, state)) p.2.2.1
        shortDivisionRemainderStateStep p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun bit state => size (bit, state)) p.2.1
        shortDivisionRemainderStateStep p.2.2.2.1 p.2.2.2.2}
    BoundedTask
      (fun p : I => (p.val.2.1 + 1) * p.val.2.2.2.1.length +
        size p.val.2.2.2.1)
      (fun p => p.val.2.2.1 + size p.val.2.2.2.1)
      (fun p => send p.val.2.2.2)
      (fun p => send (runStages shortDivisionRemainderStateStep
        p.val.2.2.2.1 p.val.2.2.2.2)) := by
  have one : BoundedTask
      (fun p : {p : Unit × Bool × (Bool × (Word × Word)) //
        shortDivisionRemainderStateOK p.2.1 p.2.2} => size p.val.2)
      (fun p => (send p.val.2).count + size p.val.2)
      (fun p => send p.val.2)
      (fun p => send (shortDivisionRemainderStateStep p.val.2.1 p.val.2.2)) := by
    have base := BoundedTask.of_time shortDivisionRemainderStateStep_easy
    exact base.on (fun p : {p : Unit × Bool × (Bool × (Word × Word)) //
      shortDivisionRemainderStateOK p.2.1 p.2.2} => p.val.2)
  simpa only [] using runStages_bounded_separate
    (fun _ => shortDivisionRemainderStateOK)
    shortDivisionRemainderStateStep
    (fun _ bit state => size (bit, state))
    (fun _ bit state => (send (bit, state)).count + size (bit, state))
    one

theorem shortDivisionRemainderScan_remainder_lt
    (bits : List Bool) (state : Bool × (Word × Word))
    (hvalid : ValidStages shortDivisionRemainderStateOK
      shortDivisionRemainderStateStep bits state)
    (hinitial : shortDivisionRemainderStateOK (default : Bool) state) :
    value (runStages shortDivisionRemainderStateStep bits state).2.2 <
      value (runStages shortDivisionRemainderStateStep bits state).2.1 := by
  induction bits generalizing state with
  | nil => simpa [runStages] using hinitial.2
  | cons bit bits ih =>
      rcases hvalid with ⟨hok, htail⟩
      have hnext := shortDivisionWordStep_correct state.2.1 state.2.2 bit
        hok.1 hok.2
      have hnextOK : shortDivisionRemainderStateOK bit
          (shortDivisionRemainderStateStep bit state) := by
        have hdivisor :
            (shortDivisionRemainderStateStep bit state).2.1 = state.2.1 := by
          dsimp [shortDivisionRemainderStateStep, shortDivisionWordStep]
          split_ifs <;> rfl
        constructor
        · rw [hdivisor]
          exact hnext.2.2
        · rw [hdivisor]
          exact hnext.2.1
      exact ih (shortDivisionRemainderStateStep bit state) htail hnextOK

private theorem shortDivisionRemainderState_size
    (state : Bool × (Word × Word)) :
    size state = 2 * state.2.1.length + 2 * state.2.2.length + 5 := by
  rw [size_prod, size_prod, size_bit, size_word, size_word]
  omega

private theorem shortDivisionRemainderInput_size
    (bit : Bool) (state : Bool × (Word × Word)) :
    size (bit, state) = 2 * state.2.1.length + 2 * state.2.2.length + 7 := by
  calc
    size (bit, state) = size bit + size state + 1 := by rw [size_prod]
    _ = 1 + (2 * state.2.1.length + 2 * state.2.2.length + 5) + 1 := by
      rw [size_bit, shortDivisionRemainderState_size]
    _ = _ := by omega

private theorem shortDivisionRemainderStep_invariants
    (bit : Bool) (state : Bool × (Word × Word))
    (hok : shortDivisionRemainderStateOK bit state) :
    shortDivisionRemainderStateOK bit (shortDivisionRemainderStateStep bit state) ∧
      (shortDivisionRemainderStateStep bit state).2.1.length = state.2.1.length := by
  have hnext := shortDivisionWordStep_correct state.2.1 state.2.2 bit hok.1 hok.2
  have hdivisor : (shortDivisionRemainderStateStep bit state).2.1 = state.2.1 := by
    dsimp [shortDivisionRemainderStateStep, shortDivisionWordStep]
    split_ifs <;> rfl
  constructor
  · constructor
    · rw [hdivisor]
      exact hnext.2.2
    · rw [hdivisor]
      exact hnext.2.1
  · rw [hdivisor]

/-- With a `w`-bit divisor, both live arithmetic registers remain exactly
`w` bits. Each scanned input bit therefore incurs time at most `4w+7` and
workspace at most `8w+14`; the complete scan has linear time in the numerator
width and linear live space in the divisor width plus unread input. -/
theorem shortDivisionRemainderScan_stageBudgets
    (w : ℕ) (bits : List Bool) (state : Bool × (Word × Word))
    (hvalid : ValidStages shortDivisionRemainderStateOK
      shortDivisionRemainderStateStep bits state)
    (hinitial : shortDivisionRemainderStateOK (default : Bool) state)
    (hdivisor : state.2.1.length = w) :
    StageBudget (fun bit state => size (bit, state)) (4 * w + 7)
      shortDivisionRemainderStateStep bits state ∧
    StageBudget (fun bit state => (send (bit, state)).count + size (bit, state))
      (8 * w + 14) shortDivisionRemainderStateStep bits state := by
  induction bits generalizing state with
  | nil =>
      have hsize : size state = 4 * w + 5 := by
        have hrem := hinitial.1
        rw [hdivisor] at hrem
        have := shortDivisionRemainderState_size state
        omega
      constructor <;> simp [StageBudget, hsize] <;> omega
  | cons bit bits ih =>
      rcases hvalid with ⟨hok, htail⟩
      have hstep := shortDivisionRemainderStep_invariants bit state hok
      have hsize : size state = 4 * w + 5 := by
        have hrem := hok.1
        rw [hdivisor] at hrem
        have := shortDivisionRemainderState_size state
        omega
      have houtsize : size (shortDivisionRemainderStateStep bit state) = 4 * w + 5 := by
        have := shortDivisionRemainderState_size
          (shortDivisionRemainderStateStep bit state)
        have hdiv' := hstep.2
        have hrem' := hstep.1.1
        rw [hdivisor] at hdiv'
        rw [hdiv'] at hrem'
        omega
      have hdivisorNext :
          (shortDivisionRemainderStateStep bit state).2.1.length = w := by
        rw [hstep.2, hdivisor]
      have htailBudgets := ih (shortDivisionRemainderStateStep bit state) htail
        hstep.1 hdivisorNext
      constructor
      · refine ⟨?_, ?_, htailBudgets.1⟩
        · rw [hsize]
          omega
        · change size (bit, state) ≤ 4 * w + 7 + size bit + 1
          rw [shortDivisionRemainderInput_size, hdivisor, hok.1]
          omega
      · refine ⟨?_, ?_, htailBudgets.2⟩
        · rw [hsize]
          omega
        · change (send (bit, state)).count + size (bit, state) ≤
              8 * w + 14 + size bit + 1
          rw [show (send (bit, state)).count = size (bit, state) from rfl,
            shortDivisionRemainderInput_size, hdivisor, hok.1]
          omega

/-- Specialized actual trace for division's remainder pass. With a fixed
`w`-bit divisor/remainder register, scanning `L` numerator bits costs at most
`(4w+8)L + |bits|` time and `8w+14 + |bits|` space. -/
theorem shortDivisionRemainderScan_bounded
    (w : ℕ) (bits : List Bool) (state : Bool × (Word × Word))
    (hvalid : ValidStages shortDivisionRemainderStateOK
      shortDivisionRemainderStateStep bits state)
    (hinitial : shortDivisionRemainderStateOK (default : Bool) state)
    (hdivisor : state.2.1.length = w) :
    BoundedTask
      (fun _ : Unit => (4 * w + 8) * bits.length + size bits)
      (fun _ => 8 * w + 14 + size bits)
      (fun _ => send (bits, state))
      (fun _ => send (runStages shortDivisionRemainderStateStep bits state)) := by
  let I := {p : Unit × ℕ × ℕ × List Bool × (Bool × (Word × Word)) //
    ValidStages shortDivisionRemainderStateOK
      shortDivisionRemainderStateStep p.2.2.2.1 p.2.2.2.2 ∧
    StageBudget (fun bit state => (send (bit, state)).count + size (bit, state))
      p.2.2.1 shortDivisionRemainderStateStep p.2.2.2.1 p.2.2.2.2 ∧
    StageBudget (fun bit state => size (bit, state)) p.2.1
      shortDivisionRemainderStateStep p.2.2.2.1 p.2.2.2.2}
  have hbud := shortDivisionRemainderScan_stageBudgets w bits state
    hvalid hinitial hdivisor
  let packed : I := ⟨((), 4 * w + 7, 8 * w + 14, bits, state),
    ⟨hvalid, hbud.2, hbud.1⟩⟩
  have generic := (shortDivisionRemainderScan_bounded_separate).on
    (fun _ : Unit => packed)
  exact generic.conform (fun _ => by simp [generic, packed, I])
    (fun _ => by simp [generic, packed, I])
    (fun _ => by simp [packed, I]) (fun _ => by simp [packed, I])

/-- Flattening fixed-width little-endian words is the ordinary little-endian
radix interpretation of their values. -/
private theorem value_flattenWords (width : ℕ) (words : List Word)
    (hwidth : ∀ w ∈ words, w.length = width) :
    value words.flatten = littleEndianValue (2 ^ width) (words.map value) := by
  induction words with
  | nil => simp [littleEndianValue]
  | cons w ws ih =>
      have hw := hwidth w (by simp)
      have hrest : ∀ a ∈ ws, a.length = width := by
        intro a ha
        exact hwidth a (by simp [ha])
      simp only [List.flatten_cons, List.map_cons, value_append, hw,
        littleEndianValue]
      rw [ih hrest]

/-- The radix carry output repacks to exactly `2*u*r` bits, which is the
standard padded `2n`-bit product when the input has `n=u*r` bits. -/
theorem signedProductCarryScan_padded2n
    (xs ys : List ℕ) (u r : ℕ) (hr : 0 < r) (hu : 0 < u)
    (hxlen : xs.length = r) (hylen : ys.length = r)
    (hx : ∀ d ∈ xs, d < 2 ^ u) (hy : ∀ d ∈ ys, d < 2 ^ u) :
    let coeff := (signedExactQuotient (2 * r - 2).factorial
      (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
        (value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat ++ [0]
    let coefficientWidth := tally (2 * u + Nat.clog 2 r + 1)
    let radixWidth := tally u
    let coeffWords := coeff.map (short coefficientWidth.length)
    let words := (binaryCarryScan radixWidth coeffWords []).1
    words.flatten.length = 2 * (u * r) ∧
      (short (2 * (u * r)) (value words.flatten)).length = 2 * (u * r) ∧
      value (short (2 * (u * r)) (value words.flatten)) =
        littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys := by
  let coeff := (signedExactQuotient (2 * r - 2).factorial
    (signedLagrangeCoefficientStream (fun j : Fin (2 * r - 2 + 1) =>
      (value (interpolationSample u r j.val xs ys) : ℤ)))).map Int.toNat ++ [0]
  let coefficientWidth : Tally := tally (2 * u + Nat.clog 2 r + 1)
  let radixWidth : Tally := tally u
  let coeffWords := coeff.map (short coefficientWidth.length)
  let words := (binaryCarryScan radixWidth coeffWords []).1
  have hcoeffEq : coeff = digitProductCoeffStream xs ys (xs.length + ys.length) := by
    simpa [coeff] using signedProductCoefficientStream_padded
      xs ys u r hr hxlen hylen hx hy
  have hcoeffBound : ∀ c ∈ digitProductCoeffStream xs ys (xs.length + ys.length),
      c < 2 ^ coefficientWidth.length := by
    intro c hc
    have hbound := digitProductCoeffStream_bounded xs ys u r hr (by omega) hx hy c hc
    have henvelope := convolutionEnvelope_fits_safeWidth u r
    have hwidth : coefficientWidth.length = 2 * u + Nat.clog 2 r + 1 := by
      simp [coefficientWidth, tally_length]
    rw [hwidth]
    exact hbound.trans_lt henvelope
  have hcoeffFit : ∀ c ∈ coeff, c < 2 ^ coefficientWidth.length := by
    intro c hc
    rw [hcoeffEq] at hc
    exact hcoeffBound c hc
  have hcoeffWords : coeffWords.map value =
      digitProductCoeffStream xs ys (xs.length + ys.length) := by
    have hv := shortCoefficientWords_values coefficientWidth coeff hcoeffFit
    simpa [coeffWords, hcoeffEq] using hv
  have hradix : radixWidth.length = u := by simp [radixWidth, tally_length]
  have hbase : 1 < 2 ^ radixWidth.length := by
    rw [hradix]
    exact one_lt_pow₀ (by decide : 1 < 2) (Nat.ne_of_gt hu)
  have hxradix : ∀ d ∈ xs, d < 2 ^ radixWidth.length := by simpa [hradix] using hx
  have hyradix : ∀ d ∈ ys, d < 2 ^ radixWidth.length := by simpa [hradix] using hy
  have hscan := binaryCarryScan_digitProduct_correct
    radixWidth xs ys coeffWords hbase hxradix hyradix hcoeffWords
  have hwords : ∀ d ∈ words, d.length = u := by
    simpa [radixWidth, words, tally_length] using hscan.1
  have hvalue : littleEndianValue (2 ^ u) (words.map value) =
      littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys := by
    simpa [hradix, words] using hscan.2.2.2
  have hflat := value_flattenWords u words hwords
  have hscanLength : ∀ cs carry,
      (binaryCarryScan radixWidth cs carry).1.length = cs.length := by
    intro cs
    induction cs with
    | nil => intro carry; rfl
    | cons a rest ih =>
        intro carry
        simp only [binaryCarryScan, List.length_cons]
        exact congrArg Nat.succ (ih _)
  have hcoeffWordsLength : coeffWords.length = 2 * r := by
    rw [List.length_map, hcoeffEq]
    simp [digitProductCoeffStream, hxlen, hylen]
    omega
  have hwordsLength : words.length = 2 * r := by
    calc
      words.length = (binaryCarryScan radixWidth coeffWords []).1.length := rfl
      _ = coeffWords.length := hscanLength coeffWords []
      _ = 2 * r := hcoeffWordsLength
  have hsum : ∀ ws : List Word, (∀ w ∈ ws, w.length = u) →
      (ws.map List.length).sum = ws.length * u := by
    intro ws
    induction ws with
    | nil => simp
    | cons w ws ih =>
        intro hws
        have hw := hws w (by simp)
        have hrest : ∀ a ∈ ws, a.length = u := by
          intro a ha
          exact hws a (by simp [ha])
        calc
          List.sum (List.map List.length (w :: ws)) = w.length + (ws.map List.length).sum := by simp
          _ = u + ws.length * u := by rw [hw, ih hrest]
          _ = (w :: ws).length * u := by
            simp only [List.length_cons]
            ring
  have hflattenLength : words.flatten.length = words.length * u := by
    simpa using hsum words hwords
  have hflattenExact : words.flatten.length = 2 * (u * r) := by
    rw [hflattenLength, hwordsLength]
    ring
  have hbase : 1 < 2 ^ u := one_lt_pow₀ (by decide : 1 < 2) (Nat.ne_of_gt hu)
  have hxval := littleEndianValue_lt_pow (2 ^ u) hbase xs hx
  have hyval := littleEndianValue_lt_pow (2 ^ u) hbase ys hy
  have hxpow : (2 ^ u) ^ r = 2 ^ (u * r) := by rw [← pow_mul]
  have hxbound : littleEndianValue (2 ^ u) xs < 2 ^ (u * r) := by
    simpa [hxlen, hxpow] using hxval
  have hypow : (2 ^ u) ^ r = 2 ^ (u * r) := by rw [← pow_mul]
  have hybound : littleEndianValue (2 ^ u) ys < 2 ^ (u * r) := by
    simpa [hylen, hypow] using hyval
  have hproductBound :
      littleEndianValue (2 ^ u) xs * littleEndianValue (2 ^ u) ys <
        2 ^ (2 * (u * r)) := by
    calc
      _ < 2 ^ (u * r) * 2 ^ (u * r) := by gcongr
      _ = 2 ^ (2 * (u * r)) := by rw [← pow_add]; congr 1; omega
  refine ⟨hflattenExact, ?_⟩
  constructor
  · rw [short_length]
  · rw [value_short, hflat, hvalue, Nat.mod_eq_of_lt hproductBound]

#print axioms signedRemainder_bounded
#print axioms signedLagrangeAccumulationStep_coeff
#print axioms signedLagrangeAccumulationFold_eq
#print axioms signedLagrangeCoefficientFold_eq
#print axioms signedExactQuotient_spec
#print axioms signedLagrangeCoefficient_division
#print axioms signedProductCoefficientStream_reconstruct
#print axioms signedProductCoefficientStream_reconstruct_sharedBank
#print axioms sharedSampleBank_indexedSamples
#print axioms sharedSampleBank_sample_at
#print axioms sharedSampleBank_output_integer_values
#print axioms sharedSampleBankFromNodes_output
#print axioms signedProductCoefficientStream_eq_digitProductCoeffStream
#print axioms signedProductCoefficientStream_padded
#print axioms signedProductCarryScan_correct_atSafeWidth
#print axioms shortDivisionNatStep_correct
#print axioms shortDivisionMachine_spec
#print axioms shortDivisionMachine_remainder_lt
#print axioms shortDivisionMachine_value
#print axioms shortDivisionWordStep_correct
#print axioms shortDivisionWordStep_bounded
#print axioms shortDivisionRemainderScan_stageBudgets
#print axioms shortDivisionRemainderScan_bounded
#print axioms signedProductCarryScan_padded2n
#print axioms shortDivisionQuotientNoOverflow_of_bound
#print axioms shortDivisionQuotientScan_stageBudgets
#print axioms shortDivisionQuotientScan_correct
#print axioms shortDivisionQuotientScan_of_bound

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
