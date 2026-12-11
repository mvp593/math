/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Record.KeyWordEntropy
import Submission.Record.GlobalKeySpace
import Submission.Record.OneNinthPrimeScale

namespace OAI.QuantitativeVanDerWaerden

open Filter

/-- For the 4194303967198445607/100663296000000000000 prime scale, the actual affine key-word
family satisfies the logarithmic budget required by the run-code union bound.
The only remaining inputs here are the source mesh-label bound, the geometric
`D ≤ k` range, and nonemptiness of the actual affine family. -/
theorem eventually_oneNinth_actual_keyWord_entropy :
    ∀ᶠ k : ℕ in atTop, ∀ (s : OneNinthPrimeScale k)
      (mesh : AdaptiveMesh) (dilation : ℕ),
      s.D ≤ k → Fintype.card mesh.Label ≤ k ^ 4 →
      0 < ((CyclicColoring.affineProgressions s.q s.D dilation k).image
        (fun ad (j : Fin k) => perturbationKey mesh s.q s.D dilation
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card →
      Real.log (((CyclicColoring.affineProgressions s.q s.D dilation k).image
        (fun ad (j : Fin k) => perturbationKey mesh s.q s.D dilation
          (ad.1 + (j.val : CyclicGroup s.q s.D) * ad.2))).card : ℝ) ≤
        (4194303967198445607 / 4194304000000000000 + 8 * (1 / 3355443200 : ℝ)) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
          120 * s.D * Real.log k := by
  have hq := OneNinthPrimeScale.eventually_log_upper
    (η := (1 / 3355443200 : ℝ)) (by norm_num)
  filter_upwards [hq] with k hq
  intro s mesh dilation hDk hlabel hNpos
  have hDpos : 0 < s.D := by
    rw [s.hD]
    exact_mod_cast (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos
      (by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 3) s.k_lower)) _))
  have hqpos : 0 < s.q := by have h := s.two_le; omega
  have hqLog := hq s
  exact log_affineProgressionPerturbationKeyWords_le mesh hqpos s.k_lower (by omega)
    hDk hlabel hNpos hqLog

/-- The actual affine key-word count is unchanged when all progression words
are encoded into the common finite key space of the cyclic ambient group. -/
theorem affineProgression_globalKeyWord_card_eq (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} [NeZero (q ^ D)] :
    ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card =
    ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad => globalKeyWord (fun x : CyclicGroup q D =>
        perturbationKey mesh q D dilation x)
        (fun j : Fin k => ad.1 + (j.val : CyclicGroup q D) * ad.2))).card := by
  classical
  exact globalKeyWord_image_card_eq
    (CyclicColoring.affineProgressions q D dilation k)
    (fun ad (j : Fin k) => ad.1 + (j.val : CyclicGroup q D) * ad.2)
    (fun x : CyclicGroup q D => perturbationKey mesh q D dilation x)

/-- Transfer the proved affine key-word entropy estimate to the shared finite
key space, with no increase in the number of words. -/
theorem log_affineProgression_globalKeyWords_le (mesh : AdaptiveMesh)
    {q D dilation k : ℕ} (hq : 0 < q) [NeZero (q ^ D)] (hk : 3 ≤ k)
    (hDpos : 1 ≤ D) (hDk : D ≤ k)
    (hlabel : Fintype.card mesh.Label ≤ k ^ 4)
    (hNpos : 0 < ((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad (j : Fin k) => perturbationKey mesh q D dilation
        (ad.1 + (j.val : CyclicGroup q D) * ad.2))).card)
    {η : ℝ}
    (hqLog : Real.log q ≤ (4194303967198445607 / 33554432000000000000 + η) * (k : ℝ) ^
      (1677721601 / 3355443200 : ℝ) * Real.log k) :
    Real.log (((CyclicColoring.affineProgressions q D dilation k).image
      (fun ad => globalKeyWord (fun x : CyclicGroup q D =>
        perturbationKey mesh q D dilation x)
        (fun j : Fin k => ad.1 + (j.val : CyclicGroup q D) * ad.2))).card : ℝ) ≤
      (4194303967198445607 / 4194304000000000000 + 8 * η) * (k : ℝ) ^ (1677721601 / 3355443200 : ℝ) * Real.log k +
        120 * D * Real.log k := by
  have hcard := affineProgression_globalKeyWord_card_eq (mesh := mesh)
    (q := q) (D := D) (dilation := dilation) (k := k)
  rw [← hcard]
  exact log_affineProgressionPerturbationKeyWords_le mesh hq hk hDpos hDk
    hlabel hNpos hqLog

end OAI.QuantitativeVanDerWaerden
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
