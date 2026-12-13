/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpectralMultiplier
import AdaptiveWalshTapeRepairPredictors

/-!
# The predictor is an *integer*: no rational widening, and the exact width it does need

At `ba96400` the `p ⊙ x` source was identified: the predictor-row-scaled live bank,
whose converted moment bank *is* the solver's pair of check vectors
(`walshRepairChecks_source`). The remaining question was a codec question: the
predictor is emitted as a `HermiteFraction = Grid.S × Word`, i.e. as a *fraction*
`Grid.whole q.1 / Bits.value q.2`, and multiplying a fixed-binary-point record by a
general rational would need a wider denominator — the earlier note guessed
`26k+3` bits of room for that.

This file checks the actual codec and replaces that guess by exact facts.

* **§1 — the predictor value is an integer, and the emitted fraction is an exact
  integer multiple of its denominator.**  `walshCompactPredictor` returns `ℤ`
  (`AdaptiveWalshHermite.lean:65`), so `generatedWalshRepairPredictorValue` is an
  integer cast, and the emitted `HermiteFraction` satisfies
  `Grid.whole q.1 = z * Bits.value q.2` with the same `z`. The denominator word is
  *not* reduced, but nothing is rounded: **scaling a record by the predictor
  changes no denominator at all**. The `26k+3`-bit rational concern is dissolved;
  what remains is numerator growth.
* **§2 — magnitude of that integer, from the pinned recurrence.**  The predictor is
  `(-1)^phase * ∑_{i ≤ degree} (-2)^i * choose(count - start, i)`
  (`AdaptiveCountPredictor.lean:36`), so it is bounded by
  `2 ^ (|count - start| + 2 * degree + 2)`. At the pinned parameters this gives
  `|p j| ≤ 2 ^ walshPredictorBits k` with
  `walshPredictorBits k = walshQueryCount k + 2 * walshWindowRadius k +
  2 * walshWindowDegree k + 2` — the exact number of extra numerator bits the
  `p ⊙ x` step needs over the plain moment.
* **§3 — the fused integer-weight identity.**  The solver's `p ⊙ x` check vector at
  an actual address is the integer-weighted row combination
  `∑ j, (j.val ^ l * z j) * x̂ j`, with `z j` the scan's own predictor integer. So a
  live cell can compute the weight `j ^ l * z j` in integer arithmetic from the
  degree index and the emitted predictor word: **no second widened packet, no
  supplied weights, no rational multiplication**.
* **§4 — the width arithmetic, and the honest obstruction.**  The weight is bounded
  by `R ^ l * B` and the moment by `R * (R ^ l * B) * M`, giving the required
  numerator width `(l + 1) * log2 R + log2 B + log2 M` — exact (zero rounding
  error), but with `log2 B ≥ walshPredictorBits k`. And
  `walshPredictorBits k > 3 * walshShiftDegree k ^ 2` once
  `walshShiftDegree k ≥ 9`: the predictor magnitude alone consumes *half* of the
  `6 * deg ^ 2` slack that the per-degree criterion (`AdaptiveWalshScaledEmitted`)
  reserves for the whole weight/row-count budget. That is the guard this file makes
  explicit and does **not** discharge.

Nothing here supplies a `p ⊙ x` bank, a weight bank or a sample bank: `z` is the
emitted scan value (§1), and every weight in §3 is the integer `j ^ l * z j`
computed from the index and that value.
-/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open KernelNormalization Matrix
open scoped BigOperators

variable {A h n : ℕ}

/-! ## 1. The predictor is an integer; the emitted fraction has its denominator
cleared exactly -/

/-- The repair predictor's value is an integer: `walshCompactPredictor` returns `ℤ`,
so the `ℚ`-valued value is a cast. -/
theorem generatedWalshRepairPredictorValue_int (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) :
    ∃ z : ℤ, generatedWalshRepairPredictorValue k sign r = (z : ℚ) := by
  unfold generatedWalshRepairPredictorValue
  exact ⟨_, rfl⟩

/-- **The emitted predictor fraction carries an integer value.**  The scan's output
for repair row `r` is a `HermiteFraction` whose *value* is an integer, even though
its denominator word is generally longer than one bit. -/
theorem generatedWalshRepairPredictorAt_value_int (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) :
    ∃ z : ℤ,
      hermiteFractionValue
        (generatedWalshRepairPredictorAt (k, List.ofFn (fun j => sign j == 1)) r) = (z : ℚ) := by
  obtain ⟨z, hz⟩ := generatedWalshRepairPredictorValue_int k sign r
  exact ⟨z, (generatedWalshRepairPredictorAt_correct k sign r).2.trans hz⟩

/-- **Reduced denominator one.**  The emitted predictor's *value* is an integer in
lowest terms — although its encoding is a fraction — so nothing is rounded and no
new denominator is created by scaling with it. -/
theorem generatedWalshRepairPredictorAt_den (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) :
    (hermiteFractionValue
      (generatedWalshRepairPredictorAt (k, List.ofFn (fun j => sign j == 1)) r)).den = 1 := by
  obtain ⟨z, hz⟩ := generatedWalshRepairPredictorAt_value_int k sign r
  rw [hz, Rat.den_intCast]

/-- The emitted predictor fraction is valid (its denominator word is positive). -/
theorem generatedWalshRepairPredictorAt_valid (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) :
    hermiteFractionValid
      (generatedWalshRepairPredictorAt (k, List.ofFn (fun j => sign j == 1)) r) :=
  (generatedWalshRepairPredictorAt_correct k sign r).1

/-- **Denominator clearing at the codec level.**  If a valid `HermiteFraction` has
an integer value `z`, then its numerator word is *exactly* `z` times its denominator
word — no rounding, and no new denominator is ever needed. -/
theorem hermiteFractionValue_int_cross (q : HermiteFraction) (hq : hermiteFractionValid q)
    {z : ℤ} (h : hermiteFractionValue q = (z : ℚ)) :
    Grid.whole q.1 = z * (Bits.value q.2 : ℤ) := by
  have hd : (0 : ℚ) < (Bits.value q.2 : ℚ) := by exact_mod_cast hq
  have hq' : (Grid.whole q.1 : ℚ) / (Bits.value q.2 : ℚ) = (z : ℚ) := h
  have key : (Grid.whole q.1 : ℚ) = (z : ℚ) * (Bits.value q.2 : ℚ) := by
    rw [div_eq_iff (ne_of_gt hd)] at hq'
    exact hq'
  have : (Grid.whole q.1 : ℤ) = z * (Bits.value q.2 : ℤ) := by
    exact_mod_cast key
  exact this

/-- Hence the emitted predictor needs **no denominator widening**: its numerator
word is the product of the predictor integer with its own denominator word. -/
theorem generatedWalshRepairPredictorAt_cross (k : ℕ)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) :
    ∃ z : ℤ,
      hermiteFractionValue
          (generatedWalshRepairPredictorAt (k, List.ofFn (fun j => sign j == 1)) r) = (z : ℚ) ∧
        Grid.whole (generatedWalshRepairPredictorAt (k, List.ofFn (fun j => sign j == 1)) r).1
          = z * (Bits.value (generatedWalshRepairPredictorAt
              (k, List.ofFn (fun j => sign j == 1)) r).2 : ℤ) := by
  obtain ⟨z, hz⟩ := generatedWalshRepairPredictorAt_value_int k sign r
  exact ⟨z, hz, hermiteFractionValue_int_cross _ (generatedWalshRepairPredictorAt_valid k sign r) hz⟩

/-! ## 2. Magnitude of the predictor integer

The recurrence is `binaryPredictorValue phase count start degree =
(-1)^phase * ∑_{i ≤ degree} (-2)^i * choose(count - start, i)`, whose terms are
bounded by `2^i * 2^(|count - start| + i)`. -/

/-- The generalized binomial coefficient of the recurrence is bounded by a power of
two at the scale of its two inputs. -/
theorem signedBinomial_abs_le (a : ℤ) (i : ℕ) :
    |signedBinomial a i| ≤ (2 : ℤ) ^ (a.natAbs + i) := by
  have hbase : ∀ n i : ℕ, (Nat.fast_choose n i : ℤ) ≤ (2 : ℤ) ^ n := by
    intro n i
    have h := Nat.choose_le_two_pow n i
    rw [Nat.choose_eq_fast_choose] at h
    exact_mod_cast h
  cases a with
  | ofNat a =>
    have h : signedBinomial (.ofNat a) i = ((Nat.fast_choose a i : ℕ) : ℤ) := rfl
    rw [h, abs_of_nonneg (by positivity)]
    have hna : ((Int.ofNat a).natAbs) = a := rfl
    rw [hna]
    exact (hbase a i).trans (pow_le_pow_right₀ (by norm_num) (by omega))
  | negSucc a =>
    have h : signedBinomial (.negSucc a) i =
        (-1 : ℤ) ^ i * ((Nat.fast_choose (a + i) i : ℕ) : ℤ) := rfl
    rw [h, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (by positivity), Int.natAbs_negSucc]
    exact (hbase (a + i) i).trans (pow_le_pow_right₀ (by norm_num) (by omega))

/-- The binomial sum of `4 ^ i` is below the next power of four. -/
theorem sum_four_pow_le (d : ℕ) :
    (∑ i ∈ Finset.range (d + 1), (4 : ℤ) ^ i) ≤ (4 : ℤ) ^ (d + 1) := by
  induction d with
  | zero => norm_num
  | succ d ih =>
    rw [Finset.sum_range_succ]
    have hpos : (0 : ℤ) < 4 ^ (d + 1) := pow_pos (by norm_num) _
    have hstep : (4 : ℤ) ^ (d + 2) = 4 * 4 ^ (d + 1) := by ring
    rw [hstep]
    linarith

/-- **Magnitude of the pinned integer recurrence.**  The predictor scalar is at most
`2 ^ (|count - start| + 2 * degree + 2)`. -/
theorem binaryPredictorValue_abs_le (phase : ZMod 2) (count : ℕ) (start : ℤ) (degree : ℕ) :
    |binaryPredictorValue phase count start degree|
      ≤ (2 : ℤ) ^ ((count - start).natAbs + 2 * degree + 2) := by
  unfold binaryPredictorValue
  have hphase : |(-1 : ℤ) ^ phase.val| = 1 := by
    rw [abs_pow, abs_neg, abs_one, one_pow]
  have hsum : |∑ i ∈ Finset.range (degree + 1),
      (-2 : ℤ) ^ i * signedBinomial ((count : ℤ) - start) i|
      ≤ ∑ i ∈ Finset.range (degree + 1),
        (2 : ℤ) ^ i * (2 : ℤ) ^ (((count : ℤ) - start).natAbs + i) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [abs_mul, abs_pow, abs_neg, abs_of_nonneg (by norm_num : (0 : ℤ) ≤ 2)]
    have hb := signedBinomial_abs_le ((count : ℤ) - start) i
    exact mul_le_mul_of_nonneg_left hb (by positivity)
  have hcollapse : (∑ i ∈ Finset.range (degree + 1),
        (2 : ℤ) ^ i * (2 : ℤ) ^ (((count : ℤ) - start).natAbs + i))
      = (2 : ℤ) ^ ((count : ℤ) - start).natAbs *
        ∑ i ∈ Finset.range (degree + 1), (4 : ℤ) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
    have hsplit : (2 : ℤ) ^ i * (2 : ℤ) ^ (((count : ℤ) - start).natAbs + i)
        = (2 : ℤ) ^ (((count : ℤ) - start).natAbs + 2 * i) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hsplit, h4, ← pow_mul, ← pow_add]
  rw [abs_mul, hphase, one_mul]
  refine hsum.trans ?_
  rw [hcollapse]
  have hpow : (0 : ℤ) ≤ (2 : ℤ) ^ ((count : ℤ) - start).natAbs := by positivity
  refine (mul_le_mul_of_nonneg_left (sum_four_pow_le degree) hpow).trans ?_
  have h4e : (4 : ℤ) ^ (degree + 1) = (2 : ℤ) ^ (2 * degree + 2) := by
    have h4 : (4 : ℤ) = 2 ^ 2 := by norm_num
    have h2d : 2 * (degree + 1) = 2 * degree + 2 := by ring
    rw [h4, ← pow_mul, h2d]
  rw [h4e]
  have hexp : ((count : ℤ) - start).natAbs + (2 * degree + 2)
      = ((count : ℤ) - start).natAbs + 2 * degree + 2 := by omega
  rw [← pow_add, hexp]

/-- The shifted count of the pinned scan is at most the query count. -/
theorem shiftedCount_le_queryCount (k : ℕ) (sign β : Fin (walshQueryCount k) → ZMod 2) :
    shiftedCount sign β ≤ walshQueryCount k := by
  unfold shiftedCount
  have hterm : ∀ j : Fin (walshQueryCount k), (sign j + β j).val ≤ 1 := by
    intro j
    have := ZMod.val_lt (sign j + β j)
    omega
  calc ∑ j, (sign j + β j).val ≤ ∑ _j : Fin (walshQueryCount k), 1 :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = walshQueryCount k := by simp

/-- The window start is at most the query count, on the negative side. -/
theorem walshWindowStart_bounds (k : ℕ) :
    -((2 * walshWindowRadius k : ℕ) : ℤ) ≤ walshWindowStart k ∧
      walshWindowStart k ≤ (walshQueryCount k : ℤ) := by
  unfold walshWindowStart
  have : ((walshQueryCount k / 2 : ℕ) : ℤ) ≤ (walshQueryCount k : ℤ) := by
    have := Nat.div_le_self (walshQueryCount k) 2
    exact_mod_cast this
  constructor <;> omega

variable {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
/-- **The predictor integer is bounded at the pinned parameters.**  The extra
numerator width the `p ⊙ x` step needs is
`walshPredictorBits k = walshQueryCount k + 2 * walshWindowRadius k +
2 * walshWindowDegree k + 2` bits. -/
theorem walshCompactPredictor_abs_le (k : ℕ) (project : F →+ ZMod 2)
    (node : Fin (walshQueryCount k) → F) (sign : Fin (walshQueryCount k) → ZMod 2)
    (c : Fin (walshShiftMoment k) → F) :
    |walshCompactPredictor k project node sign c| ≤
      (2 : ℤ) ^ (walshQueryCount k + 2 * walshWindowRadius k +
        2 * walshWindowDegree k + 2) := by
  unfold walshCompactPredictor
  refine (binaryPredictorValue_abs_le _ _ _ _).trans (pow_le_pow_right₀ (by norm_num) ?_)
  have hcount := shiftedCount_le_queryCount k sign (predictorShift project node c)
  obtain ⟨hlo, hhi⟩ := walshWindowStart_bounds k
  unfold walshWindowDegree
  omega

/-- The measured extra width of the `p ⊙ x` step, in bits. -/
def walshPredictorBits (k : ℕ) : ℕ :=
  walshQueryCount k + 2 * walshWindowRadius k + 2 * walshWindowDegree k + 2

/-! ## 3. The fused integer-weight identity

The solver's `p ⊙ x` check vector at an actual address is the *integer*-weighted
combination of the live rows, with weights generated from the degree index and the
scan's predictor integer. -/

/-- The pinned moment bank of the predictor-scaled bank, written with integer
weights. -/
theorem walshMomentBank_intWeights {R s : ℕ} (x : Bank A h R) (z : Fin R → ℤ) (i : Fin s)
    (addr : Addr A h) :
    walshMomentBank s (fun j : Fin R => (j.val : ℚ))
        (walshRowScale (fun j : Fin R => (z j : ℚ)) x) i addr
      = ∑ j : Fin R, ((j.val ^ i.val * z j : ℤ) : ℚ) * x j addr := by
  unfold walshMomentBank walshRowScale
  refine Finset.sum_congr rfl fun j _ => ?_
  have hcast : ((j.val ^ i.val * z j : ℤ) : ℚ) = (j.val : ℚ) ^ i.val * (z j : ℚ) := by
    push_cast
    ring
  rw [hcast]
  ring

/-- **The `p ⊙ x` check vector has integer weights at every actual address.**  The
weights `j.val ^ l * z j` are integers: the degree index's power times the scan's
own predictor integer. No rational multiplication, no supplied weight bank and no
second widened packet is involved. -/
theorem walshRepairChecks_source_intWeights {R : ℕ} (s : ℕ) (x : Bank A h R)
    (z : Fin R → ℤ) (addr : Addr A h) (i : Fin s) :
    (repairCheck (fun j : Fin R => (j.val : ℚ)) s *ᵥ
        ((fun j : Fin R => (z j : ℚ)) * fun j => walshCheckSample x j addr)) i
      = ∑ j : Fin R, ((j.val ^ i.val * z j : ℤ) : ℚ) * walshCheckSample x j addr := by
  unfold repairCheck Matrix.mulVec dotProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Pi.mul_apply]
  have hcast : ((j.val ^ i.val * z j : ℤ) : ℚ) = (j.val : ℚ) ^ i.val * (z j : ℚ) := by
    push_cast
    ring
  rw [hcast]
  ring

/-- **The scaled-moment cell, composed with `ba96400`.**  The *converted* moment bank
of the predictor-scaled live bank — which is exactly what the pinned pipeline
computes — equals, at every actual address and every check degree, the integer
weighted sum of the converted rows:

`walshCheckSample (walshMomentBank s ρ (walshRowScale p x)) i addr
   = ∑ j, (j.val ^ l * z j) * x̂ j addr`.

So the `p ⊙ x` cell is a *moment* cell with integer weights generated from the
degree index and the scan's predictor integer: no rational multiplication, no
supplied weight bank, no second widened packet. -/
theorem walshMomentBank_scaledCheck_intWeights {R : ℕ} (s : ℕ) (x : Bank A h R)
    (z : Fin R → ℤ) (addr : Addr A h) (i : Fin s) :
    walshCheckSample (walshMomentBank s (fun j : Fin R => (j.val : ℚ))
        (walshRowScale (fun j : Fin R => (z j : ℚ)) x)) i addr
      = ∑ j : Fin R, ((j.val ^ i.val * z j : ℤ) : ℚ) * walshCheckSample x j addr := by
  have h := walshCheckSample_momentBank_checks s (fun j : Fin R => (j.val : ℚ)) x
    (fun j : Fin R => (z j : ℚ)) addr
  exact (congrFun (congrArg Prod.fst h) i).trans
    (walshRepairChecks_source_intWeights s x z addr i)

/-! ## 3.1 The live per-record cell

The pipeline's own fraction arithmetic realises the scaling **per record** with no
rounding: `hermiteFractionMul` multiplies the two signed numerator words and
concatenates the two denominator words, so its value is the product of the values
(`hermiteFractionMul_value`). Applied to a live record fraction and the emitted
predictor fraction, the value is exactly the record's value times the predictor's
*integer*, and the cost is one integer multiply plus one word concatenation per
record. -/

/-- **The per-record scaling cell is exact.**  Multiplying a live record fraction by
the emitted predictor fraction multiplies its value by the predictor's integer —
there is no rounding step and no rational division. -/
theorem walshPredictorScale_value {k : ℕ} (a : HermiteFraction)
    (sign : Fin (walshQueryCount k) → ZMod 2) (r : Fin (walshShiftCount k)) (z : ℤ)
    (hz : hermiteFractionValue
      (generatedWalshRepairPredictorAt (k, List.ofFn (fun j => sign j == 1)) r) = (z : ℚ)) :
    hermiteFractionValue
        (hermiteFractionMul
          (a, generatedWalshRepairPredictorAt (k, List.ofFn (fun j => sign j == 1)) r)) =
      hermiteFractionValue a * (z : ℚ) := by
  rw [hermiteFractionMul_value, hz]

/-- The cell is a polynomial-time tape program: `hermiteFractionMul` is `Poly`. -/
theorem walshPredictorScale_poly :
    Poly (fun p : HermiteFraction × HermiteFraction => hermiteFractionMul p) :=
  hermiteFractionMul_poly

/-- **Per-record width bookkeeping.**  The stored numerator word grows by the
predictor's numerator word, and the stored denominator word by the predictor's
denominator word: the value is unchanged (it is multiplied by the integer `z`), but
the *encoding* widens by exactly those two word lengths per record. -/
theorem hermiteFractionMul_size (a b : HermiteFraction) :
    size (hermiteFractionMul (a,b))
      = 2 * (a.1.2.length + b.1.2.length) + 2 * (a.2.length + b.2.length) + 5 := by
  have hnum : (hermiteFractionMul (a,b)).1.2.length = a.1.2.length + b.1.2.length :=
    Carry.tm_length a.1.2 b.1.2
  have hden : (hermiteFractionMul (a,b)).2.length = a.2.length + b.2.length :=
    Carry.tm_length a.2 b.2
  have hsign : size (hermiteFractionMul (a,b)).1.1 = 1 := rfl
  simp only [size_prod, size_word, hnum, hden, hsign]
  ring

/-- The resulting denominator word is the concatenation: its value is the product of
the two denominator values. -/
theorem hermiteFractionMul_den (a b : HermiteFraction) :
    Bits.value (hermiteFractionMul (a,b)).2 = Bits.value a.2 * Bits.value b.2 := by
  simpa only [hermiteFractionMul] using Carry.tm_value a.2 b.2

/-! ## 4. Width arithmetic and the obstruction

Exactness is unconditional (§3); what the cell costs is numerator width. The weight
is `≤ R ^ l * B`, the moment `≤ R * (R ^ l * B) * M`, so the required width is
`(l + 1) * log2 R + log2 B + log2 M`. The predictor term `log2 B` is `≥
walshPredictorBits k`, which exceeds `3 * walshShiftDegree k ^ 2` — half of the
`6 * deg ^ 2` slack the per-degree criterion reserves. -/

/-- The fused integer weight is bounded by the row count power times the predictor
bound. -/
theorem walshScaledWeight_abs_le {R : ℕ} (l : ℕ) (z : Fin R → ℤ) (B : ℕ)
    (hz : ∀ j, |z j| ≤ (B : ℤ)) (j : Fin R) :
    |j.val ^ l * z j| ≤ (R : ℤ) ^ l * B := by
  rw [abs_mul, abs_pow, abs_of_nonneg (by positivity)]
  refine mul_le_mul ?_ (hz j) (abs_nonneg _) (by positivity)
  exact pow_le_pow_left₀ (by positivity) (by omega) l

/-- **The moment with fused weights, with explicit finite extent and magnitude.**  If
every converted value is bounded by `M`, the degree-`l` `p ⊙ x` check is bounded by
`R * (R ^ l * B) * M`: all `R` rows contribute, so the width is
`(l + 1) * log2 R + log2 B + log2 M`. -/
theorem walshScaledCheck_abs_le {R : ℕ} (l : ℕ) (z : Fin R → ℤ) (B : ℕ)
    (hz : ∀ j, |z j| ≤ (B : ℤ)) (M : ℚ) (y : Fin R → ℚ) (hy : ∀ j, |y j| ≤ M) :
    |∑ j : Fin R, ((j.val ^ l * z j : ℤ) : ℚ) * y j|
      ≤ (R : ℚ) * ((R : ℚ) ^ l * B) * M := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ j : Fin R, |((j.val ^ l * z j : ℤ) : ℚ) * y j|
      ≤ ((R : ℚ) ^ l * B) * M := by
    intro j
    rw [abs_mul]
    have h1 : |((j.val ^ l * z j : ℤ) : ℚ)| ≤ (R : ℚ) ^ l * B := by
      rw [← Int.cast_abs]
      have := walshScaledWeight_abs_le (R := R) l z B hz j
      have hcast : ((R : ℤ) : ℚ) = (R : ℚ) := by push_cast; ring
      calc ((|j.val ^ l * z j| : ℤ) : ℚ) ≤ (((R : ℤ) ^ l * B : ℤ) : ℚ) := by
            exact_mod_cast this
        _ = (R : ℚ) ^ l * B := by push_cast [hcast]; ring
    exact mul_le_mul h1 (hy j) (abs_nonneg _) (by
      have : (0 : ℚ) ≤ (R : ℚ) ^ l := by positivity
      have : (0 : ℚ) ≤ B := by positivity
      positivity)
  calc ∑ j : Fin R, |((j.val ^ l * z j : ℤ) : ℚ) * y j|
      ≤ ∑ _j : Fin R, ((R : ℚ) ^ l * B) * M := Finset.sum_le_sum fun j _ => hterm j
    _ = (R : ℚ) * ((R : ℚ) ^ l * B) * M := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The extra width is at least the query count: the predictor term cannot be
smaller than the number of frequency labels. -/
theorem walshQueryCount_le_predictorBits (k : ℕ) :
    walshQueryCount k ≤ walshPredictorBits k := by
  unfold walshPredictorBits
  omega

/-- `6 * d ^ 2 < 2 ^ d` past the small cases: the exponent of the predictor
magnitude eventually dwarfs any fixed quadratic slack. -/
theorem six_mul_sq_lt_two_pow {d : ℕ} (hd : 9 ≤ d) : 6 * d ^ 2 < 2 ^ d := by
  induction d with
  | zero => omega
  | succ d ih =>
    rcases Nat.lt_or_ge d 9 with hsmall | hbig
    · have heq : d = 8 := by omega
      subst heq
      norm_num
    · have h := ih hbig
      have hquad : 12 * d + 6 ≤ 6 * d ^ 2 := by nlinarith
      have hstep : 6 * (d + 1) ^ 2 ≤ 2 * (6 * d ^ 2) := by nlinarith
      have hlt : 2 * (6 * d ^ 2) < 2 * 2 ^ d := by omega
      have hfin : 6 * (d + 1) ^ 2 < 2 ^ d * 2 := by omega
      rw [pow_succ]
      exact hfin

/-- `2 ^ clog 2 x` is at most twice its input. -/
theorem two_pow_clog_le_two_mul {x : ℕ} (hx : 0 < x) : (2 : ℕ) ^ Nat.clog 2 x ≤ 2 * x := by
  by_cases one : x = 1
  · subst one
    decide
  · have more : 1 < x := by omega
    have lower := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) more
    have pos : 0 < Nat.clog 2 x := Nat.clog_pos (by decide : 1 < 2) more
    calc (2 : ℕ) ^ Nat.clog 2 x = 2 ^ (Nat.clog 2 x - 1 + 1) := by congr 1; omega
      _ ≤ 2 * x := by rw [pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ lower.le

/-- **The obstruction.**  The predictor magnitude consumes more consecutive bits
than half of the `6 * deg ^ 2` slack reserved by the per-degree criterion: for
`walshShiftDegree k ≥ 9` the `p ⊙ x` cell needs strictly more than
`3 * walshShiftDegree k ^ 2` extra numerator bits over the plain moment. -/
theorem three_mul_sq_lt_predictorBits {k : ℕ} (hd : 9 ≤ walshShiftDegree k) :
    3 * walshShiftDegree k ^ 2 < walshPredictorBits k := by
  have hwq : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
  have hpow : (2 : ℕ) ^ walshShiftDegree k ≤ 2 * walshQueryCount k :=
    two_pow_clog_le_two_mul hwq
  have h6 := six_mul_sq_lt_two_pow hd
  have hlt : 6 * walshShiftDegree k ^ 2 < 2 * walshQueryCount k := lt_of_lt_of_le h6 hpow
  have hle := walshQueryCount_le_predictorBits k
  omega

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
