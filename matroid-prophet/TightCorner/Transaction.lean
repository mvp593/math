/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Binary transcript potential for Chen Lemma 2 (quadratic transaction bound).
A matroid application must still show that the actual reveal tree has `Valid` reset annotations. -/

namespace TightCorner

inductive Transcript where
  | stop (failed : Bool) (reset : ℝ)
  | query (rate reset : ℝ) (onZero onOne : Transcript)

namespace Transcript

noncomputable section

def mix (r x y : ℝ) : ℝ := (1 - r) * x + r * y

def reset : Transcript → ℝ
  | .stop _ q | .query _ q _ _ => q

def failure : Transcript → ℝ
  | .stop failed _ => if failed then 1 else 0
  | .query r _ a b => mix r a.failure b.failure

def successResetSquare : Transcript → ℝ
  | .stop failed q => if failed then 0 else q ^ 2
  | .query r _ a b => mix r a.successResetSquare b.successResetSquare

/-- The next reset is predictable and nondecreasing, and bounds the actual failure
probability at each node. At a failing leaf, resetting still fails. -/
def Valid : Transcript → Prop
  | .stop failed q => (if failed then q = 1 else 0 ≤ q)
  | .query r q a b =>
      0 ≤ r ∧ r ≤ 1 ∧ (.query r q a b : Transcript).failure ≤ q ∧
      q ≤ a.reset ∧ a.reset = b.reset ∧ a.Valid ∧ b.Valid

def potential (q m : ℝ) : ℝ := q ^ 2 - 2 * q * m

theorem potential_le_next {r q q' m0 m1 : ℝ}
    (hm : mix r m0 m1 ≤ q) (hq : q ≤ q') :
    potential q (mix r m0 m1) ≤ mix r (potential q' m0) (potential q' m1) := by
  have he : mix r (potential q' m0) (potential q' m1) - potential q (mix r m0 m1) =
      (q' - q) * (q' + q - 2 * mix r m0 m1) := by unfold mix potential; ring
  have hp := mul_nonneg (sub_nonneg.mpr hq)
    (show 0 ≤ q' + q - 2 * mix r m0 m1 by linarith)
  linarith

theorem potential_le_terminal (T : Transcript) (hT : T.Valid) :
    potential T.reset T.failure ≤ T.successResetSquare - T.failure := by
  induction T with
  | stop failed q =>
      cases failed <;> simp [Valid, reset, failure, successResetSquare, potential] at *
      norm_num [hT]
  | query r q a b ihA ihB =>
      obtain ⟨hr0, hr1, hm, hq, he, ha, hb⟩ := hT
      have hh := potential_le_next hm hq
      change potential q (mix r a.failure b.failure) ≤
        mix r a.successResetSquare b.successResetSquare - mix r a.failure b.failure
      apply le_trans hh
      rw [show mix r a.successResetSquare b.successResetSquare - mix r a.failure b.failure =
          mix r (a.successResetSquare - a.failure) (b.successResetSquare - b.failure) by
            unfold mix; ring]
      unfold mix
      exact add_le_add (mul_le_mul_of_nonneg_left (ihA ha) (sub_nonneg.mpr hr1))
        (mul_le_mul_of_nonneg_left (he ▸ ihB hb) hr0)

theorem quadratic_transaction (T : Transcript) (hT : T.Valid) (hroot : T.reset = T.failure) :
    T.failure * (1 - T.failure) ≤ T.successResetSquare := by
  have h := potential_le_terminal T hT
  rw [hroot, potential] at h
  nlinarith

end
end Transcript
end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
