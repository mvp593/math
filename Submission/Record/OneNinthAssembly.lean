import Submission.Record.OneNinthPrimeScale
import Submission.Record.Transfer

namespace OAI.QuantitativeVanDerWaerden

open Filter

/-- Interface for the finite-probability construction. The coloring must
exclude *every* nonzero step in the selected cyclic group, not just the
source-dilation affine progressions. -/
theorem cyclicLowerBound_oneNinth_of_finite_blocks
    (hblocks : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ C : ZMod (s.q ^ s.D) → Bool, ∀ a d, d ≠ 0 →
        ¬ ∀ j : Fin k, C (a + (j.val : ZMod (s.q ^ s.D)) * d) = C a) :
    CyclicLowerBound (1 / 9 : ℝ) := by
  obtain ⟨K, hK⟩ := eventually_atTop.mp hblocks
  refine ⟨max K 3, ?_⟩
  intro k hk
  have hk3 : 3 ≤ k := (le_max_right _ _).trans hk
  obtain ⟨s⟩ := exists_oneNinthPrimeScale hk3
  obtain ⟨C, hC⟩ := hK k ((le_max_left _ _).trans hk) s
  have hD : 0 < s.D := by
    rw [s.hD]
    apply Nat.ceil_pos.mpr
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < k by omega)) _
  refine ⟨s.q ^ s.D, s.two_le.trans (Nat.le_self_pow hD.ne' s.q), ?_, C, ?_⟩
  · rw [show (1 / 9 : ℝ) * k = k / 9 by ring]
    exact s.groupSize_lower
  · intro a d hd hmono
    exact hC a d hd (fun j => hmono j.val j.isLt)

/-- The checked transfer from finite avoiding blocks to the local one-ninth
statement uses a single eventual threshold before quantifying over `r`. -/
theorem uniformTarget_oneNinth_of_finite_blocks
    (hblocks : ∀ᶠ k : ℕ in atTop, ∀ s : OneNinthPrimeScale k,
      ∃ C : ZMod (s.q ^ s.D) → Bool, ∀ a d, d ≠ 0 →
        ¬ ∀ j : Fin k, C (a + (j.val : ZMod (s.q ^ s.D)) * d) = C a) :
    UniformTarget (1 / 9 : ℝ) :=
  uniformTarget_of_cyclic (cyclicLowerBound_oneNinth_of_finite_blocks hblocks)

end OAI.QuantitativeVanDerWaerden
