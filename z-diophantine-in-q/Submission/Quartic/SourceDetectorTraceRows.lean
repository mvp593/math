/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceRows
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! Reading the three normalized detector trace systems from the balanced
v38 rows. In particular the stored pole input is not the normalized one. -/
namespace Quartic

structure DetectorTraceRows (q b w₀ w₁ τ : ℚ) : Prop where
  q_ne_zero : q ≠ 0
  trace : w₀ ^ 2 - 2 * w₀ * τ - 2 * w₁ ^ 2 = 0
  poleInput : (1 + q) * b = (408 / 409 : ℚ) ^ 2 * τ ^ 2

namespace Detector

def q (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 141 / x 155, x 154, x 223 / x 156] i
def b (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 143 * x 147, x 156 * x 160, x 156 * x 230] i
def w₀ (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 144, x 157, x 227] i
def w₁ (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 145, x 158, x 228] i
def τ (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 146, x 159, x 229] i

def inverseWeight (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 142, x 155, x 224] i

def inverseWeightSq (x : Fin 258 → ℚ) (i : Fin 3) : ℚ := ![x 143, x 156, x 225] i

private theorem normalizedPole (q s t b τ : ℚ) (h : s + t = (1 + q) * s)
    (hr : 167281 * t * b + 167281 * s * b - 166464 * τ * τ = 0) :
    (1 + q) * (s * b) = (408 / 409 : ℚ) ^ 2 * τ ^ 2 := by
  rw [← mul_assoc, ← h, add_mul]
  linear_combination hr / 167281

private theorem mul_sq_of_mul_eq_one {q s S : ℚ} (hinv : q * s = 1) (hs : s*s-S=0) :
    S + s = (1 + q) * S := by
  linear_combination (1 + q - 1) * hs - s * hinv

local macro "read_detector_row " h:ident n:num " as " r:term " into " hnew:ident : tactic =>
  `(tactic|
    (have tmp := (oldRows_iff_indexed _ _).mp $h $n
     change tableEval _ _ $r = 0 at tmp
     norm_num [tableEval, keyEval, Sparse.eval] at tmp
     have $hnew := tmp))

/-- All inverse weights are normalized against the actual detector inputs. -/
theorem inverseWeights_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    q x i * inverseWeight x i = 1 ∧ inverseWeight x i ^ 2 = inverseWeightSq x i := by
  read_detector_row h 91 as [(([],0),1), (([154,155],0),-1)] into h1
  read_detector_row h 92 as [(([155,155],0),1), (([156],0),-1)] into h1sq
  have hguard : x 154 * x 155 = 1 := by linarith only [h1]
  have hw : x 155 ≠ 0 := by intro he; rw [he, mul_zero] at hguard; norm_num at hguard
  have hw2 : x 156 = x 155 ^ 2 := by linear_combination -h1sq
  have hs : x 156 ≠ 0 := by rw [hw2]; exact pow_ne_zero _ hw
  fin_cases i
  · read_detector_row h 78 as [(([141,142],0),1), (([155],0),-1)] into hi
    read_detector_row h 79 as [(([142,142],0),1), (([143],0),-1)] into hsq
    constructor
    · change (x 141 / x 155) * x 142 = 1
      rw [div_mul_eq_mul_div, div_eq_iff hw]
      linear_combination hi
    · change x 142 ^ 2 = x 143
      linear_combination hsq
  · exact ⟨hguard, hw2.symm⟩
  · read_detector_row h 194 as [(([156],0),1), (([223,224],0),-1)] into hi
    read_detector_row h 195 as [(([224,224],0),1), (([225],0),-1)] into hsq
    constructor
    · change (x 223 / x 156) * x 224 = 1
      rw [div_mul_eq_mul_div, div_eq_iff hs]
      linear_combination -hi
    · change x 224 ^ 2 = x 225
      linear_combination hsq

/-- Exact trace and pole-input normalization for all three detectors. The
third detector uses the shared square of the second inverse weight. -/
theorem trace_of_oldRows {c : ℚ} {x : Fin 258 → ℚ} (h : OldRows c x) (i : Fin 3) :
    DetectorTraceRows (q x i) (b x i) (w₀ x i) (w₁ x i) (τ x i) := by
  obtain ⟨hi, hsq⟩ := inverseWeights_of_oldRows h i
  refine ⟨fun he => by rw [he, zero_mul] at hi; norm_num at hi, ?_, ?_⟩
  · fin_cases i
    · read_detector_row h 80 as [(([144,144],0),1), (([144,146],0),-2), (([145,145],0),-2)] into ht
      change x 144 ^ 2 - 2 * x 144 * x 146 - 2 * x 145 ^ 2 = 0
      linear_combination ht
    · read_detector_row h 93 as [(([157,157],0),1), (([157,159],0),-2), (([158,158],0),-2)] into ht
      change x 157 ^ 2 - 2 * x 157 * x 159 - 2 * x 158 ^ 2 = 0
      linear_combination ht
    · read_detector_row h 196 as [(([227,227],0),1), (([227,229],0),-2), (([228,228],0),-2)] into ht
      change x 227 ^ 2 - 2 * x 227 * x 229 - 2 * x 228 ^ 2 = 0
      linear_combination ht
  · fin_cases i
    · read_detector_row h 81 as [(([142,147],0),167281), (([143,147],0),167281), (([146,146],0),-166464)] into hb
      change x 142 ^ 2 = x 143 at hsq
      change (x 141 / x 155) * x 142 = 1 at hi
      apply normalizedPole _ _ _ _ _ (mul_sq_of_mul_eq_one hi (by linear_combination hsq))
      change 167281 * x 142 * x 147 + 167281 * x 143 * x 147 - 166464 * x 146 * x 146 = 0
      linear_combination hb
    · read_detector_row h 94 as [(([155,160],0),167281), (([156,160],0),167281), (([159,159],0),-166464)] into hb
      change x 155 ^ 2 = x 156 at hsq
      change x 154 * x 155 = 1 at hi
      apply normalizedPole _ _ _ _ _ (mul_sq_of_mul_eq_one hi (by linear_combination hsq))
      change 167281 * x 155 * x 160 + 167281 * x 156 * x 160 - 166464 * x 159 * x 159 = 0
      linear_combination hb
    · read_detector_row h 197 as [(([156,230],0),167281), (([223,230],0),167281), (([229,229],0),-166464)] into hb
      have hs : x 156 ≠ 0 := by
        intro he
        change (x 223 / x 156) * x 224 = 1 at hi
        rw [he, div_zero, zero_mul] at hi
        norm_num at hi
      apply normalizedPole (t := x 223)
      · change x 156 + x 223 = (1 + x 223 / x 156) * x 156
        rw [add_mul, one_mul, div_mul_cancel₀ _ hs]
      · change 167281 * x 223 * x 230 + 167281 * x 156 * x 230 - 166464 * x 229 * x 229 = 0
        linear_combination hb

end Detector
end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
