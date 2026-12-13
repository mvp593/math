/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldScan

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! Aligned stream sizes for the paired digit scan. -/
namespace AdaptiveTape.NativeFieldCommon

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeFieldScan
open AdaptiveTape.NativeFieldRowRate
open AdaptiveTape.NativeFieldUniformRow
open AdaptiveTape.NativeLiveFieldStep

noncomputable section

/-! ## §1. Short inputs and the common repricing measure -/

/-- Short field-stream inputs at record length `≤ k` and word length
`≤ w`: `(p, a, accs, srcs, [])` with both streams of length `n`, every
record of length `≤ k`, every word length `≤ w`, and modulus/scalar
lengths `≤ w`. -/
abbrev CommonFieldInput (k w : ℕ) :=
  { q : LiveFieldStreamInput × ℕ //
    q.1.2.2.2.2 = [] ∧
    q.2 = q.1.2.2.1.length ∧
    q.2 = q.1.2.2.2.1.length ∧
    (∀ s ∈ q.1.2.2.1, s.length ≤ k) ∧
    (∀ s ∈ q.1.2.2.2.1, s.length ≤ k) ∧
    (∀ s ∈ q.1.2.2.1, ∀ x ∈ s, x.length ≤ w) ∧
    (∀ s ∈ q.1.2.2.2.1, ∀ x ∈ s, x.length ≤ w) ∧
    q.1.1.length ≤ w ∧ q.1.2.1.length ≤ w }

/-- Component projections of a short-input proof, named for use below. -/
theorem CommonFieldInput.components {k w : ℕ} (i : CommonFieldInput k w) :
    i.1.1.2.2.2.2 = [] ∧ i.1.2 = i.1.1.2.2.1.length ∧ i.1.2 = i.1.1.2.2.2.1.length ∧
    (∀ s ∈ i.1.1.2.2.1, s.length ≤ k) ∧ (∀ s ∈ i.1.1.2.2.2.1, s.length ≤ k) ∧
    (∀ s ∈ i.1.1.2.2.1, ∀ x ∈ s, x.length ≤ w) ∧
    (∀ s ∈ i.1.1.2.2.2.1, ∀ x ∈ s, x.length ≤ w) ∧
    i.1.1.1.length ≤ w ∧ i.1.1.2.1.length ≤ w := i.2

/-- The common repricing measure `K * (n + 1) * (k + w + 2) ^ d`. -/
def commonMeasure (K d k w n : ℕ) : ℕ := K * (n + 1) * (k + w + 2) ^ d

/-! ## §2. Width maxima and encoded sizes under the short hypotheses -/

theorem maxWordLen_le_of_forall {s : List Word} {u : ℕ}
    (h : ∀ x ∈ s, x.length ≤ u) : maxWordLen s ≤ u := by
  induction s with
  | nil => simp [maxWordLen]
  | cons x s ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [maxWordLen, List.map_cons, List.foldr_cons] at hs ⊢
    exact max_le_iff.mpr ⟨hx, hs⟩

theorem maxStreamLen_le_of_forall {ss : List (List Word)} {u : ℕ}
    (h : ∀ s ∈ ss, s.length ≤ u) : maxStreamLen ss ≤ u := by
  induction ss with
  | nil => simp [maxStreamLen]
  | cons s ss ih =>
    have hs := h s (by simp)
    have hss := ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    simp only [maxStreamLen, List.map_cons, List.foldr_cons] at hss ⊢
    exact max_le_iff.mpr ⟨hs, hss⟩

theorem maxWordLenList_le_of_forall {ss : List (List Word)} {u : ℕ}
    (h : ∀ s ∈ ss, ∀ x ∈ s, x.length ≤ u) : maxWordLenList ss ≤ u := by
  induction ss with
  | nil => simp [maxWordLenList]
  | cons s ss ih =>
    have hs := maxWordLen_le_of_forall (fun x hx => h s (by simp) x hx)
    have hss := ih (fun s' hs' => h s' (List.mem_cons_of_mem _ hs'))
    simp only [maxWordLenList, List.map_cons, List.foldr_cons] at hss ⊢
    exact max_le_iff.mpr ⟨hs, hss⟩

/-- Encoded size of a list whose elements all have size `≤ M`:
`size l ≤ l.length * (M + 1) + 1` (one fork per cons cell accounted in
the `+1` per element, not in a polynomial in the length). -/
theorem listSize_le {X : Type} [Codec X] {l : List X} {M : ℕ}
    (h : ∀ x ∈ l, size x ≤ M) : size l ≤ l.length * (M + 1) + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have hx := h x (by simp)
    have hl := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [size_cons, List.length_cons]
    calc size x + size l + 1 ≤ M + (l.length * (M + 1) + 1) + 1 := by omega
      _ = (l.length + 1) * (M + 1) + 1 := by ring

/-- Encoded size of one short stream of records:
`size ss ≤ ss.length * (2 * (k * w + k) + 2) + 1`. -/
theorem streamListSize_le {ss : List (List Word)} {k w : ℕ}
    (hlen : ∀ s ∈ ss, s.length ≤ k)
    (hword : ∀ s ∈ ss, ∀ x ∈ s, x.length ≤ w) :
    size ss ≤ ss.length * (2 * (k * w + k) + 2) + 1 := by
  have hrec : ∀ s ∈ ss, size s ≤ 2 * (k * w + k) + 1 := by
    intro s hs
    rw [streamSize_eq]
    have h1 : streamWidth s ≤ s.length * w :=
      streamWidth_le (hword s hs)
    have h2 := hlen s hs
    nlinarith [Nat.mul_le_mul h2 (le_refl w)]
  have h := listSize_le hrec
  have heq : 2 * (k * w + k) + 1 + 1 = 2 * (k * w + k) + 2 := by ring
  rwa [heq] at h

/-! ## §3. Explicit `zippedBank` accounting of `scanTimeCommon` -/

/-- **Explicit bank accounting.**  `scanTimeCommon` is the input scan
plus the broadcast/scan terms of `zippedBank q` plus
`accs.length * commonBudget` at the actual widths `(shortK q, shortW q)`
— no polynomial in `n` is substituted for `size (alignedRecords q)`. -/
theorem scanTimeCommon_accounted (C e : ℕ) (q : LiveFieldStreamInput) :
    scanTimeCommon C e q
      = size q + 2 * (size (alignedRecords q)
          + (q.2.2.1.length + 1) * size (q.1, q.2.1)
          + q.2.2.1.length
              * commonBudget C e (q.1, q.2.1) (shortK q) (shortW q))
        + q.2.2.1.length := by
  show size q + bankTimeCommon C e (shortK q) (shortW q) (zippedBank q) = _
  have hlen : (zippedBank q).2.length = q.2.2.1.length := alignedRecords_length q
  simp only [bankTimeCommon, zippedBank] at hlen ⊢
  rw [hlen]
  ring

/-- The padded width is monotone in both parameters. -/
theorem paddedWidth_mono {K W k w : ℕ} (hK : K ≤ k) (hW : W ≤ w) :
    paddedWidth K W ≤ paddedWidth k w := by
  unfold paddedWidth
  have h1 : K * W ≤ k * w := Nat.mul_le_mul hK hW
  nlinarith

/-- The common budget is monotone in the padded width. -/
theorem commonBudget_mono {C e : ℕ} {tpl : FieldTemplate} {K W k w : ℕ}
    (hK : K ≤ k) (hW : W ≤ w) :
    commonBudget C e tpl K W ≤ commonBudget C e tpl k w := by
  unfold commonBudget
  exact Nat.mul_le_mul_left C
    (Nat.pow_le_pow_left (by have h := paddedWidth_mono hK hW; omega) e)

/-! ## §4. Row and size bounds on a short input -/

theorem shortK_le {k w : ℕ} (i : CommonFieldInput k w) :
    shortK i.1.1 ≤ k := by
  obtain ⟨hrectE, haccN, hsrcN, haccL, hsrcL, haccW, hsrcW, hpL, haL⟩ := i.2
  have h1 : maxStreamLen i.1.1.2.2.1 ≤ k :=
    maxStreamLen_le_of_forall haccL
  have h2 : maxStreamLen i.1.1.2.2.2.1 ≤ k :=
    maxStreamLen_le_of_forall hsrcL
  have h3 : maxStreamLen i.1.1.2.2.2.2 ≤ k := by
    rw [hrectE]; simp [maxStreamLen]
  unfold shortK
  omega

theorem shortW_le {k w : ℕ} (i : CommonFieldInput k w) :
    shortW i.1.1 ≤ w := by
  obtain ⟨hrectE, haccN, hsrcN, haccL, hsrcL, haccW, hsrcW, hpL, haL⟩ := i.2
  have h1 : maxWordLenList i.1.1.2.2.1 ≤ w :=
    maxWordLenList_le_of_forall haccW
  have h2 : maxWordLenList i.1.1.2.2.2.1 ≤ w :=
    maxWordLenList_le_of_forall hsrcW
  have h3 : maxWordLenList i.1.1.2.2.2.2 ≤ w := by
    rw [hrectE]; simp [maxWordLenList, maxWordLen]
  unfold shortW
  omega

/-- Every aligned record of a short input is at the common padded width
`(k, w)` — interior rows are the actual records, rows past a stream are
the whole-chunk pad `[]` from `alignedRecords_get`. -/
theorem alignedRecords_rowAtPad_common {k w : ℕ} (i : CommonFieldInput k w) :
    ∀ r ∈ alignedRecords i.1.1, RowAtPad r k w := by
  obtain ⟨hrectE, haccN, hsrcN, haccL, hsrcL, haccW, hsrcW, hpL, haL⟩ := i.2
  intro r hr
  obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [alignedRecords_get i.1.1 z hz, hrectE]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact haccL _ (List.getElem_mem _)
  · exact length_getD_le.trans
      (maxStreamLen_le_of_forall hsrcL)
  · simp
  · intro x hx
    exact haccW _ (List.getElem_mem _) x hx
  · exact fun x hx => (word_le_of_getD hx).trans
      (maxWordLenList_le_of_forall hsrcW)
  · intro x hx
    simp at hx

/-- Encoded size of the aligned bank of a short input, record by record:
`size (alignedRecords q) ≤ n * (paddedWidth k w + 1) + 1`. -/
theorem alignedSize_le {k w : ℕ} (i : CommonFieldInput k w) :
    size (alignedRecords i.1.1)
      ≤ i.1.2 * (paddedWidth k w + 1) + 1 := by
  obtain ⟨hrectE, haccN, hsrcN, haccL, hsrcL, haccW, hsrcW, hpL, haL⟩ := i.2
  have h := listSize_le (l := alignedRecords i.1.1)
    (M := paddedWidth k w) (fun r hr =>
      recordWidth_le_of_rowAtPad (alignedRecords_rowAtPad_common i r hr))
  have hlen : (alignedRecords i.1.1).length = i.1.2 := by
    rw [alignedRecords_length]; exact haccN.symm
  rwa [hlen] at h

#print axioms shortK_le
#print axioms shortW_le
#print axioms alignedSize_le
end
end AdaptiveTape.NativeFieldCommon
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
