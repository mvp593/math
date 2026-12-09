/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.ChenFocalLaw
import Submission.TightCorner.ChenPolicy
import Submission.OAI.Probability.MatroidProphet.GroupConditioning

namespace TightCorner.ChenPolicy
open OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm Finset

/-- The observed H, parity, and T masks are fixed on a D/C slice. -/
theorem chen_focal_masks_fixed {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (b b' : Fin U.card → ChenDCSeed) :
    let d := masks (chenFocalSeed s U o b)
    let d' := masks (chenFocalSeed s U o b')
    d.H = d'.H ∧ d.T = d'.T ∧ d.odd = d'.odd := by
  dsimp only [masks]
  exact ⟨rfl, rfl, rfl⟩

theorem chen_focal_trueGroup_fixed {n : ℕ} (M : Matroid (Fin n))
    (w : Fin n → Option ℤ) (i : ℤ) (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (b b' : Fin U.card → ChenDCSeed) :
    trueGroup M (masks (chenFocalSeed s U o b)) w i =
      trueGroup M (masks (chenFocalSeed s U o b')) w i := by
  ext e
  simp only [mem_trueGroup, candidate, (chen_focal_masks_fixed s U o b b').1]

/-- Express an actual resampled slice in the upstream focal-replacement form. -/
theorem chen_focal_masks_replace {n : ℕ} (s : ChenDCTop n) (U : Finset (Fin n))
    (o : {i // i ∉ U} → ChenDCSeed) (b b' : Fin U.card → ChenDCSeed) :
    let d := masks (chenFocalSeed s U o b)
    let d' := masks (chenFocalSeed s U o b')
    d = focalMasks d' U (d.D ∩ U) (d.C ∩ U) (d.T ∩ U) := by
  classical
  intro d d'
  have hD : d.D \ U = d'.D \ U := by
    ext e
    by_cases he : e ∈ U
    · simp [he]
    · have ho := (chenFocalSeed_outside s U o b e he).trans (chenFocalSeed_outside s U o b' e he).symm
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      change (e ∈ recordDMask (chenFocalSeed s U o b) ∧ _) ↔
        (e ∈ recordDMask (chenFocalSeed s U o b') ∧ _)
      unfold recordDMask
      rw [Finset.mem_filter, Finset.mem_filter]
      have hbits : recordDBits (chenFocalSeed s U o b) e = recordDBits (chenFocalSeed s U o b') e :=
        congrArg (fun l => l.2.2.1) ho
      rw [hbits]
  have hC : d.C \ U = d'.C \ U := by
    ext e
    by_cases he : e ∈ U
    · simp [he]
    · have ho := (chenFocalSeed_outside s U o b e he).trans (chenFocalSeed_outside s U o b' e he).symm
      rw [Finset.mem_sdiff, Finset.mem_sdiff]
      change (e ∈ recordCMask (chenFocalSeed s U o b) ∧ _) ↔
        (e ∈ recordCMask (chenFocalSeed s U o b') ∧ _)
      unfold recordCMask
      rw [Finset.mem_filter, Finset.mem_filter]
      have hbits : recordCBits (chenFocalSeed s U o b) e = recordCBits (chenFocalSeed s U o b') e :=
        congrArg (fun l => l.2.2.2.1) ho
      rw [hbits]
  obtain ⟨hH, hT, hodd⟩ := chen_focal_masks_fixed s U o b b'
  have hsplit (S : Finset (Fin n)) : (S \ U) ∪ (S ∩ U) = S := by
    ext e
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  change d = ⟨d'.H, (d'.D \ U) ∪ (d.D ∩ U), (d'.C \ U) ∪ (d.C ∩ U),
    (d'.T \ U) ∪ (d.T ∩ U), d'.odd⟩
  rw [← hH, ← hD, ← hC, ← hT, ← hodd, hsplit, hsplit, hsplit]

end TightCorner.ChenPolicy
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
