/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Base
import Submission.Marked.RawData
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_MomRaw
open MeasureTheory
noncomputable section
namespace Distinct67.MarkedPF.Raw
open B16
def letterOf (i : ℕ) : Letter := L16 ⟨i % 28, Nat.mod_lt _ (by norm_num)⟩
def wkern (w : List ℕ) : Kern := (w.map fun i => (letterOf i).kern).prod
def tap (t : ℕ) : Polynomial ℝ := Polynomial.X ^ (t + 1)
def ev (x : ℤ × ℕ) (D : ℕ) : ℝ := (x.1 : ℝ) * 2 ^ x.2 / D
def word (i : ℕ) : List ℕ := rawW.getD i []
def oVal (i j : ℕ) : ℝ := ev ((oTab.getD i []).getD (j - i) (0, 0)) oDen
def lVal (t i : ℕ) : ℝ := ev ((lTab.getD t []).getD i (0, 0)) lDen
def isJ (w : List ℕ) : Bool := w.all fun i => decide (i % 28 < 4 ∨ 8 ≤ i % 28)
def PairSlice (P : List ℕ → List ℕ → Prop) : Prop :=
  ∀ i j, i ≤ j → j < 191 → P (word i) (word j) → oVal i j = pairing (wkern (word i)) (wkern (word j))
def DetSliceStd (P : List ℕ → Prop) : Prop :=
  ∀ t, t < 6 → ∀ i, i < 191 → P (word i) → lVal t i = Delta (tap t) (1 / 2) 1 (wkern (word i))
def DetSliceMk : Prop :=
  ∀ k (hk : k < 9), ∀ i, i < 191 →
    lVal (6 + k) i = MarkedMixed.DeltaSpec (MarkedGram.basis15Spec ⟨6 + k, by omega⟩) (1 / 2) 1 (wkern (word i))
def DetSlice (P : List ℕ → Prop) : Prop :=
  ∀ t (ht : t < 15), ∀ i, i < 191 → P (word i) →
    lVal t i = MarkedMixed.DeltaSpec (MarkedGram.basis15Spec ⟨t, ht⟩) (1 / 2) 1 (wkern (word i))
def NormOK : Prop := ∀ x ∈ nTab, ev x.2.2 nDen = pairing (wkern x.1) (wkern x.2.1)
structure RawOK : Prop where
  pair : PairSlice fun _ _ => True
  det : DetSlice fun _ => True
  norm : NormOK
theorem basis15Spec_std_eq (t : ℕ) (ht : t < 6) :
    MarkedGram.basis15Spec ⟨t, by omega⟩ = .std (t + 1) := by
  interval_cases t <;> rfl
theorem RawOK.of_slices (hJJ : PairSlice fun a b => isJ a = true ∧ isJ b = true)
    (hAJ : PairSlice fun a b => isJ a ≠ isJ b) (hAA : PairSlice fun a b => isJ a = false ∧ isJ b = false)
    (hdJ : DetSliceStd fun a => isJ a = true) (hdA : DetSliceStd fun a => isJ a = false)
    (hdM : DetSliceMk) (hn : NormOK) : RawOK where
  pair i j hij hj _ := by
    cases ha : isJ (word i) <;> cases hb : isJ (word j)
    · exact hAA i j hij hj ⟨ha, hb⟩
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hAJ i j hij hj (by simp [ha, hb])
    · exact hJJ i j hij hj ⟨ha, hb⟩
  det t ht i hi _ := by
    by_cases h6 : t < 6
    · have hsp : MarkedGram.basis15Spec ⟨t, ht⟩ = .std (t + 1) := basis15Spec_std_eq t h6
      rw [hsp]
      cases ha : isJ (word i)
      · exact hdA t h6 i hi ha
      · exact hdJ t h6 i hi ha
    · have hk : t - 6 < 9 := by omega
      have he : 6 + (t - 6) = t := by omega
      have hm := hdM (t - 6) hk i hi
      simpa only [he] using hm
  norm := hn
theorem letterOf_regular (i : ℕ) : (letterOf i).Regular := L16_regular _
theorem wkern_regular (w : List ℕ) : (wkern w).Regular := by
  induction w with
  | nil => exact Kern.regular_one
  | cons i w ih =>
    simp only [wkern, List.map_cons, List.prod_cons] at ih ⊢
    exact (Letter.kern_regular (letterOf_regular i)).mul ih
theorem wkern_nil : wkern [] = 1 := rfl
theorem wkern_cons (i : ℕ) (w : List ℕ) : wkern (i :: w) = (letterOf i).kern * wkern w := rfl
end Distinct67.MarkedPF.Raw
end
end Src_Distinct67_MarkedPF_MomRaw
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
