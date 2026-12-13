/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshRectangleCoefficientWords
import AdaptiveWalshRectangleRouting
import AdaptiveWalshFreeRectangles
import AdaptiveWalshParameters

namespace AdaptiveTape
open OAI.LinearAlgebra.FiniteFourier
open scoped Classical

abbrev WalshRectangleAt (k : ℕ) :=
  ChargedRectangle (2 * walshHalfLabels k) (walshAlphabetExponent k) (walshHalfLabels k) ⊕
    FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)

def walshRectangleAtCoefficientWord (k : ℕ) (r : WalshRectangleAt k) : HermiteFraction :=
  match r with
  | .inl c => walshChargedCoefficientWord (walshHalfLabels k) c.1
  | .inr f => walshFreeCoefficientWord (walshHalfLabels k) (bitCutDistance f.val.1)

def walshRectangleAtWeight (k : ℕ) (r : WalshRectangleAt k) : ℚ :=
  match r with
  | .inl c => walshRectangleWeight (walshHalfLabels k) c.1
  | .inr f => walshFreeRectangleWeight (walshHalfLabels k) (bitCutDistance f.val.1)

theorem walshRectangleAtCoefficientWord_spec (k : ℕ) (r : WalshRectangleAt k) :
    hermiteFractionValue (walshRectangleAtCoefficientWord k r) = walshRectangleAtWeight k r ∧
      hermiteFractionValid (walshRectangleAtCoefficientWord k r) := by
  cases r with
  | inl c => exact walshChargedCoefficientWord_spec _ c.1
  | inr f =>
    apply walshFreeCoefficientWord_spec
    unfold bitCutDistance
    calc
      _ ≤ ∑ _ : Fin (2 * walshHalfLabels k), 1 := Finset.sum_le_sum fun i _ => by
        split <;> decide
      _ = _ := by simp

theorem walshRectangleAtCoefficientWord_width (k : ℕ) (r : WalshRectangleAt k) :
    (walshRectangleAtCoefficientWord k r).1.2.length +
      (walshRectangleAtCoefficientWord k r).2.length + 1 =
      2 * walshRectangleWordWidth (walshHalfLabels k) + 1 := by
  cases r with
  | inl c => exact walshChargedCoefficientWord_width _ c.1
  | inr f => exact walshFreeCoefficientWord_width _ _

/-- Emit each generated charged rectangle once, then each generated free
rectangle once. -/
def walshRectangleSchedule (k : ℕ) : List (WalshRectangleAt k) :=
  ((walshChargedRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)
      (walshHalfLabels k)).map Sum.inl) ++
    ((walshFreeRectangles (2 * walshHalfLabels k) (walshAlphabetExponent k)).map Sum.inr)

/-- Position-aligned rectangle and exact rational-coefficient film. -/
def walshRectangleDescriptorFilm (k : ℕ) : List (WalshRectangleAt k × HermiteFraction) :=
  (walshRectangleSchedule k).map fun r => (r, walshRectangleAtCoefficientWord k r)

theorem walshRectangleSchedule_nodup (k : ℕ) :
    (walshRectangleSchedule k).Nodup := by
  apply List.nodup_append.mpr
  refine ⟨?_, ?_, ?_⟩
  · exact (walshChargedRectangles_nodup _ _ _).map (fun _ _ h => Sum.inl.inj h)
  · exact (walshFreeRectangles_nodup _ _).map (fun _ _ h => Sum.inr.inj h)
  · intro x hx y hy hxy
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨f, _, rfl⟩ := List.mem_map.mp hy
    cases hxy

theorem walshRectangleDescriptorFilm_length (k : ℕ) :
    (walshRectangleDescriptorFilm k).length = (walshRectangleSchedule k).length := by
  simp [walshRectangleDescriptorFilm]

theorem walshRectangleDescriptorFilm_correct (k : ℕ) :
    ∀ d ∈ walshRectangleDescriptorFilm k,
      hermiteFractionValid d.2 ∧
        hermiteFractionValue d.2 = walshRectangleAtWeight k d.1 := by
  intro d hd
  simp only [walshRectangleDescriptorFilm, List.mem_map] at hd
  obtain ⟨r, hr, he⟩ := hd
  cases he
  exact ⟨(walshRectangleAtCoefficientWord_spec k r).2,
    (walshRectangleAtCoefficientWord_spec k r).1⟩

theorem walshRectangleDescriptorFilm_weightAligned (k : ℕ) :
    ((walshRectangleDescriptorFilm k).map Prod.snd).map hermiteFractionValue =
      (walshRectangleSchedule k).map (walshRectangleAtWeight k) := by
  simp only [walshRectangleDescriptorFilm, List.map_map, Function.comp_def]
  apply List.map_congr_left
  intro r hr
  exact (walshRectangleAtCoefficientWord_spec k r).1

theorem walshRectangleDescriptorFilm_coefficientWidth (k : ℕ)
    (d : WalshRectangleAt k × HermiteFraction) (hd : d ∈ walshRectangleDescriptorFilm k) :
    d.2.1.2.length + d.2.2.length + 1 =
      2 * walshRectangleWordWidth (walshHalfLabels k) + 1 := by
  simp only [walshRectangleDescriptorFilm, List.mem_map] at hd
  obtain ⟨r, _, heq⟩ := hd
  cases heq
  exact walshRectangleAtCoefficientWord_width k r

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
