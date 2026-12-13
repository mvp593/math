/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeLabelWire
import AdaptiveNativePairRun
import AdaptiveNativeFieldZmod

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Actual field subtraction (sign flip) on three aligned short banks

Via `liveFieldStream (p, a, accs, srcs, rects)` on three aligned banks
whose records all have length one word (`Word`), words `≤ w`,
`|p|, |a| ≤ w`: over `ZMod P`, `P = value p`, the unique output word is
`acc + a*src - rect` (`threeBank_sub_zmod`, from `liveFieldStream_zmod_pad`),
and with scalar `-1` it is the actual field subtraction `acc - src - rect`
(`threeBank_flip_zmod`) — no binary `NEGATE` bit trick.

Budget: the `PairRun.budget` accounting (scan + `rows * commonBudget` at the
common padded width, via `scanTimeCommon_accounted`), specialised from the
empty-rectangle `CommonFieldInput` of `AdaptiveNativePairWidths` to three
length-one banks: `shortK ≤ 1`, `shortW ≤ w`, so time/space are
`K * (n + 1) * (1 + w + 2) ^ d`, `n` = number of records.  Uniform over
`Σ w, ThreeFieldInput w` (`threeBank_uniform_bounded`).
-/

namespace AdaptiveTape.NativeLabelWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeFieldCommon
open AdaptiveTape.NativeFieldRowRate
open AdaptiveTape.NativeFieldScan
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeFieldZmod

noncomputable section

/-! ## §1. Three aligned length-one banks -/

/-- Three-bank short inputs: all three streams have the same number `n` of
records, every record is a single word, every word has length `≤ w`, and
`|p|, |a| ≤ w`. -/
abbrev ThreeFieldInput (w : ℕ) :=
  { q : LiveFieldStreamInput //
    q.2.2.2.1.length = q.2.2.1.length ∧
    q.2.2.2.2.length = q.2.2.1.length ∧
    (∀ s ∈ q.2.2.1, s.length = 1) ∧
    (∀ s ∈ q.2.2.2.1, s.length = 1) ∧
    (∀ s ∈ q.2.2.2.2, s.length = 1) ∧
    (∀ s ∈ q.2.2.1, ∀ x ∈ s, x.length ≤ w) ∧
    (∀ s ∈ q.2.2.2.1, ∀ x ∈ s, x.length ≤ w) ∧
    (∀ s ∈ q.2.2.2.2, ∀ x ∈ s, x.length ≤ w) ∧
    q.1.length ≤ w ∧ q.2.1.length ≤ w }

/-- The linear meter `K`-free form `(n + 1) * (1 + w + 2) ^ d`. -/
def flipMeter (d : ℕ) (i : Σ w : ℕ, ThreeFieldInput w) : ℕ :=
  (i.2.1.2.2.1.length + 1) * (1 + i.1 + 2) ^ d

/-! ## §2. Exact `ZMod P` readback: `acc + a*src - rect`, and the flip -/

/-- The `z`-th output record is one `liveFieldCombine` (general rects). -/
theorem stream_get_combine_three (p a : Word) (accs srcs rects : List (List Word))
    (z : ℕ) (hzacc : z < accs.length)
    (hz : z < (liveFieldStream (p, a, accs, srcs, rects)).length) :
    (liveFieldStream (p, a, accs, srcs, rects))[z]'hz
      = liveFieldCombine (p, a, accs[z]'hzacc, srcs[z]?.getD [], rects[z]?.getD []) := by
  have hlenI : (zipFair ([] : List Word) ([] : List Word) (accs, srcs)).length
      = accs.length := zipFair_length_scan _ _ _
  have hzI : z < (zipFair ([] : List Word) ([] : List Word) (accs, srcs)).length := by
    rw [hlenI]; exact hzacc
  have hlen2 : (liveFieldStream (p, a, accs, srcs, rects)).length
      = (zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
          (zipFair ([] : List Word) ([] : List Word) (accs, srcs), rects)).length := by
    simp [liveFieldStream]
  have h1 : (liveFieldStream (p, a, accs, srcs, rects))[z]'hz
      = (fun t => liveFieldCombine (p, a, t.1.1, t.1.2, t.2))
          ((zipFair ((([] : List Word), ([] : List Word)) : List Word × List Word) ([] : List Word)
            (zipFair ([] : List Word) ([] : List Word) (accs, srcs), rects))[z]'(hlen2 ▸ hz)) := by
    simp [liveFieldStream]
  rw [h1, zipFair_get_scan ((([] : List Word), ([] : List Word)) : List Word × List Word)
      ([] : List Word) _ rects z hzI,
    zipFair_get_scan ([] : List Word) ([] : List Word) accs srcs z hzacc]

/-- **Exact paired three-bank subtraction over `ZMod P`.**  For length-one
records, the output word at record `z`, coordinate `0`, is
`acc + a*src - rect` in `ZMod P` (`P = value p`), via `liveFieldStream_zmod`. -/
theorem threeBank_sub_zmod {P : ℕ} (hP : 0 < P) {p : Word} (hpP : value p = P)
    (a : Word) (accs srcs rects : List (List Word))
    (hacc : ∀ s ∈ accs, s.length = 1)
    (z : ℕ) (hzacc : z < accs.length)
    (hz : z < (liveFieldStream (p, a, accs, srcs, rects)).length) :
    ∃ hi : 0 < ((liveFieldStream (p, a, accs, srcs, rects))[z]'hz).length,
      wordValZ P (((liveFieldStream (p, a, accs, srcs, rects))[z]'hz)[0]'hi)
        = wordValZ P ((accs[z]?.getD [])[0]?.getD [])
          + wordValZ P a * wordValZ P ((srcs[z]?.getD [])[0]?.getD [])
          - wordValZ P ((rects[z]?.getD [])[0]?.getD []) := by
  have hget := stream_get_combine_three p a accs srcs rects z hzacc hz
  have hcl := liveFieldCombine_length
    (p, a, accs[z]'hzacc, srcs[z]?.getD [], rects[z]?.getD [])
  have hi : 0 < ((liveFieldStream (p, a, accs, srcs, rects))[z]'hz).length := by
    rw [hget, hcl.1, hacc _ (List.getElem_mem _)]
    exact Nat.one_pos
  exact ⟨hi, liveFieldStream_zmod_pad hP hpP a accs srcs rects z 0 hz hi⟩

/-- **Actual field subtraction / sign flip.**  With scalar `a` of value `-1`
in `ZMod P`, the three-bank stream computes `acc - src - rect` (the genuine
field subtraction; no binary negation of bits). -/
theorem threeBank_flip_zmod {P : ℕ} (hP : 0 < P) {p a : Word}
    (hpP : value p = P) (ha : wordValZ P a = -1)
    (accs srcs rects : List (List Word))
    (hacc : ∀ s ∈ accs, s.length = 1)
    (z : ℕ) (hzacc : z < accs.length)
    (hz : z < (liveFieldStream (p, a, accs, srcs, rects)).length) :
    ∃ hi : 0 < ((liveFieldStream (p, a, accs, srcs, rects))[z]'hz).length,
      wordValZ P (((liveFieldStream (p, a, accs, srcs, rects))[z]'hz)[0]'hi)
        = wordValZ P ((accs[z]?.getD [])[0]?.getD [])
          - wordValZ P ((srcs[z]?.getD [])[0]?.getD [])
          - wordValZ P ((rects[z]?.getD [])[0]?.getD []) := by
  obtain ⟨hi, h⟩ := threeBank_sub_zmod hP hpP a accs srcs rects hacc z hzacc hz
  refine ⟨hi, ?_⟩
  rw [h, ha]
  ring

/-! ## §3. Row/size bounds at padded width `(1, w)` -/

theorem shortK_le_three {w : ℕ} (i : ThreeFieldInput w) :
    shortK i.1 ≤ 1 := by
  obtain ⟨hsN, hrN, haccL, hsrcL, hrectL, _, _, _, _, _⟩ := i.2
  have h1 : maxStreamLen i.1.2.2.1 ≤ 1 :=
    maxStreamLen_le_of_forall (fun s hs => (haccL s hs).le)
  have h2 : maxStreamLen i.1.2.2.2.1 ≤ 1 :=
    maxStreamLen_le_of_forall (fun s hs => (hsrcL s hs).le)
  have h3 : maxStreamLen i.1.2.2.2.2 ≤ 1 :=
    maxStreamLen_le_of_forall (fun s hs => (hrectL s hs).le)
  unfold shortK
  omega

theorem shortW_le_three {w : ℕ} (i : ThreeFieldInput w) :
    shortW i.1 ≤ w := by
  obtain ⟨hsN, hrN, haccL, hsrcL, hrectL, haccW, hsrcW, hrectW, hpL, haL⟩ := i.2
  have h1 : maxWordLenList i.1.2.2.1 ≤ w := maxWordLenList_le_of_forall haccW
  have h2 : maxWordLenList i.1.2.2.2.1 ≤ w := maxWordLenList_le_of_forall hsrcW
  have h3 : maxWordLenList i.1.2.2.2.2 ≤ w := maxWordLenList_le_of_forall hrectW
  unfold shortW
  omega

/-- Every aligned record of a three-bank input is at padded width `(1, w)`. -/
theorem alignedRecords_rowAtPad_three {w : ℕ} (i : ThreeFieldInput w) :
    ∀ r ∈ alignedRecords i.1, RowAtPad r 1 w := by
  obtain ⟨hsN, hrN, haccL, hsrcL, hrectL, haccW, hsrcW, hrectW, hpL, haL⟩ := i.2
  intro r hr
  obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
  rw [alignedRecords_get i.1 z hz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (haccL _ (List.getElem_mem _)).le
  · exact length_getD_le.trans
      (maxStreamLen_le_of_forall (fun s hs => (hsrcL s hs).le))
  · exact length_getD_le.trans
      (maxStreamLen_le_of_forall (fun s hs => (hrectL s hs).le))
  · intro x hx
    exact haccW _ (List.getElem_mem _) x hx
  · exact fun x hx => (word_le_of_getD hx).trans
      (maxWordLenList_le_of_forall hsrcW)
  · exact fun x hx => (word_le_of_getD hx).trans
      (maxWordLenList_le_of_forall hrectW)

/-- Encoded size of the aligned bank: `≤ n * (paddedWidth 1 w + 1) + 1`. -/
theorem alignedSize_le_three {w : ℕ} (i : ThreeFieldInput w) :
    size (alignedRecords i.1)
      ≤ i.1.2.2.1.length * (paddedWidth 1 w + 1) + 1 := by
  have h := listSize_le (l := alignedRecords i.1)
    (M := paddedWidth 1 w) (fun r hr =>
      recordWidth_le_of_rowAtPad (alignedRecords_rowAtPad_three i r hr))
  rwa [alignedRecords_length] at h

/-! ## §4. The `PairRun.budget` repricing, three banks, `k = 1` -/

/-- **Budget.**  `size q + scanTimeCommon C e q ≤ (200 + 2*(C*25^e)) * (n+1) * (1+w+2)^(2e+2)`
on a three-bank length-one input — the `PairRun.budget` computation
(`scanTimeCommon_accounted`, `commonBudget_mono` at `(1,w)`, aligned-bank
size record-by-record) with all three streams accounted. -/
theorem threeBank_budget {w C e : ℕ} (i : ThreeFieldInput w) :
    size i.1 + scanTimeCommon C e i.1
      ≤ (200 + 2 * (C * 25 ^ e)) * (i.1.2.2.1.length + 1) * (1 + w + 2) ^ (2 * e + 2) := by
  obtain ⟨hsN, hrN, haccL, hsrcL, hrectL, haccW, hsrcW, hrectW, hpL, haL⟩ := i.2
  set n := i.1.2.2.1.length with hn
  set base := 1 + w + 2 with hbasedef
  set M := base ^ (2 * e + 2) with hMdef
  set meterD := (n + 1) * M with hmeterD
  have hbase : 1 ≤ base := by omega
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ hbase
  have hB2M : base ^ 2 ≤ M := Nat.pow_le_pow_right hbase (by omega)
  have hwB : w ≤ base ^ 2 := by
    have hge : base ≤ base ^ 2 := by
      calc base = base * 1 := by ring
        _ ≤ base * base := Nat.mul_le_mul_left _ hbase
        _ = base ^ 2 := by ring
    omega
  have hwM : w ≤ M := hwB.trans hB2M
  have h4M : 4 ≤ M := by
    have h2 : (2 : ℕ) ^ 2 ≤ base ^ 2 := Nat.pow_le_pow_left (by omega) 2
    calc 4 = (2 : ℕ) ^ 2 := by norm_num
      _ ≤ base ^ 2 := h2
      _ ≤ M := hB2M
  have htpl : size (i.1.1, i.1.2.1) ≤ 7 * M := by
    rw [templateSize_eq]
    show 2 * (i.1.1.length + i.1.2.1.length) + 3 ≤ 7 * M
    omega
  have hpad : paddedWidth 1 w ≤ 17 * M := by
    unfold paddedWidth
    omega
  have hB2ge : 9 ≤ base ^ 2 := by
    have h3 : 3 ≤ base := by omega
    nlinarith [Nat.mul_le_mul h3 h3]
  have hpow : commonBudget C e (i.1.1, i.1.2.1) (shortK i.1) (shortW i.1)
      ≤ C * 25 ^ e * M := by
    refine (commonBudget_mono (shortK_le_three i) (shortW_le_three i)).trans ?_
    unfold commonBudget
    have hle : size (i.1.1, i.1.2.1) + paddedWidth 1 w + 1 ≤ 25 * base ^ 2 := by
      rw [templateSize_eq]
      show 2 * (i.1.1.length + i.1.2.1.length) + 3 + paddedWidth 1 w + 1 ≤ 25 * base ^ 2
      have hpad2 : paddedWidth 1 w ≤ 17 * base ^ 2 := by
        unfold paddedWidth
        omega
      omega
    have h := Nat.pow_le_pow_left hle e
    rw [mul_pow, ← pow_mul] at h
    have hle2 : base ^ (2 * e) ≤ M :=
      Nat.pow_le_pow_right hbase (by omega)
    have h3 : C * (25 ^ e * base ^ (2 * e)) ≤ C * 25 ^ e * M := by
      have h4 : 25 ^ e * base ^ (2 * e) ≤ 25 ^ e * M :=
        Nat.mul_le_mul_left _ hle2
      calc C * (25 ^ e * base ^ (2 * e)) ≤ C * (25 ^ e * M) := Nat.mul_le_mul_left C h4
        _ = C * 25 ^ e * M := by ring
    exact (Nat.mul_le_mul_left C h).trans h3
  have hmeter1 : 1 ≤ meterD := by
    rw [hmeterD]
    exact Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have hwmeter : w ≤ meterD := by
    calc w ≤ M := hwM
      _ = 1 * M := by ring
      _ ≤ (n + 1) * M := Nat.mul_le_mul_right M (by omega)
      _ = meterD := hmeterD.symm
  -- input size: three streams, each `≤ n * (2*(w+1)+2) + 1 ≤ 10 * meterD`
  have hT : 2 * (1 * w + 1) + 2 ≤ 9 * M := by omega
  have hstream : ∀ ss : List (List Word),
      ss.length = n →
      (∀ s ∈ ss, s.length = 1) →
      (∀ s ∈ ss, ∀ x ∈ s, x.length ≤ w) →
      size ss ≤ 10 * meterD := by
    intro ss hlen hL hW
    have h1 := streamListSize_le (ss := ss) (k := 1) (w := w)
      (fun s hs => (hL s hs).le) hW
    rw [hlen] at h1
    have h2 : n * (2 * (1 * w + 1) + 2) ≤ n * (9 * M) := Nat.mul_le_mul_left n hT
    have h3 : n * (9 * M) ≤ 9 * meterD := by
      rw [hmeterD]
      calc n * (9 * M) = 9 * (n * M) := by ring
        _ ≤ 9 * ((n + 1) * M) := Nat.mul_le_mul_left 9 (Nat.mul_le_mul_right M (by omega))
    calc size ss ≤ n * (2 * (1 * w + 1) + 2) + 1 := h1
      _ ≤ n * (9 * M) + 1 := Nat.add_le_add_right h2 1
      _ ≤ 9 * meterD + 1 := Nat.add_le_add_right h3 1
      _ ≤ 10 * meterD := by omega
  have haccS := hstream i.1.2.2.1 rfl haccL haccW
  have hsrcS := hstream i.1.2.2.2.1 hsN hsrcL hsrcW
  have hrectS := hstream i.1.2.2.2.2 hrN hrectL hrectW
  have hpS : size i.1.1 ≤ 10 * meterD := by
    rw [wordSize_eq]; omega
  have haS : size i.1.2.1 ≤ 10 * meterD := by
    rw [wordSize_eq]; omega
  have hsize : size i.1 ≤ 60 * meterD := by
    have hsz : size i.1 = size i.1.1 + size i.1.2.1 + size i.1.2.2.1
        + size i.1.2.2.2.1 + size i.1.2.2.2.2 + 4 := by
      simp only [size_prod]; ring
    rw [hsz]
    omega
  have hA : size (alignedRecords i.1) ≤ 19 * meterD := by
    have h : size (alignedRecords i.1) ≤ n * (paddedWidth 1 w + 1) + 1 :=
      alignedSize_le_three i
    have hpad1 : paddedWidth 1 w + 1 ≤ 18 * M := by omega
    have h1 : n * (paddedWidth 1 w + 1) ≤ n * (18 * M) := Nat.mul_le_mul_left n hpad1
    have h2 : n * (18 * M) ≤ 18 * meterD := by
      rw [hmeterD]
      calc n * (18 * M) = 18 * (n * M) := by ring
        _ ≤ 18 * ((n + 1) * M) := Nat.mul_le_mul_left 18 (Nat.mul_le_mul_right M (by omega))
    omega
  have hB : (n + 1) * size (i.1.1, i.1.2.1) ≤ 7 * meterD := by
    rw [hmeterD]
    calc (n + 1) * size (i.1.1, i.1.2.1) ≤ (n + 1) * (7 * M) :=
          Nat.mul_le_mul_left _ htpl
      _ = 7 * ((n + 1) * M) := by ring
  have hD : n * commonBudget C e (i.1.1, i.1.2.1) (shortK i.1) (shortW i.1)
      ≤ C * 25 ^ e * meterD := by
    calc n * commonBudget C e (i.1.1, i.1.2.1) (shortK i.1) (shortW i.1)
        ≤ n * (C * 25 ^ e * M) := Nat.mul_le_mul_left n hpow
      _ ≤ C * 25 ^ e * meterD := by
          rw [hmeterD]
          have h1 : n * (C * 25 ^ e * M) = (C * 25 ^ e) * (n * M) := by ring
          have h2 : (C * 25 ^ e) * ((n + 1) * M) = C * 25 ^ e * ((n + 1) * M) := by ring
          rw [h1, h2]
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right M (by omega))
  have hnM : n ≤ meterD := by
    rw [hmeterD]
    calc n ≤ n + 1 := by omega
      _ = (n + 1) * 1 := by ring
      _ ≤ (n + 1) * M := Nat.mul_le_mul_left _ hM1
  rw [scanTimeCommon_accounted C e i.1, ← hn]
  have hKexp : (200 + 2 * (C * 25 ^ e)) * (n + 1) * (1 + w + 2) ^ (2 * e + 2)
      = 200 * meterD + 2 * (C * 25 ^ e * meterD) := by
    rw [hmeterD, hMdef, hbasedef]; ring
  rw [hKexp]
  omega

/-! ## §5. Uniform `BoundedTask` -/

/-- **Uniform three-bank `BoundedTask`.**  One command/constants for all
`Σ w, ThreeFieldInput w`: time and space `(n+1) * (1+w+2)^d` (times the
task constant), `d = 2e+2 ≥ 2` from the scan theorem. -/
theorem threeBank_uniform_bounded :
    ∃ K d : ℕ, 2 ≤ d ∧
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (fun i : Σ w : ℕ, ThreeFieldInput w => flipMeter d i)
        (fun i : Σ w : ℕ, ThreeFieldInput w => flipMeter d i)
        (fun i : Σ w : ℕ, ThreeFieldInput w => send i.2.1)
        (fun i : Σ w : ℕ, ThreeFieldInput w =>
          send (liveFieldStream i.2.1)) := by
  obtain ⟨a, C, e, _, _, _, htask, _⟩ := liveFieldStream_scan_bounded
  set K0 := 200 + 2 * (C * 25 ^ e) with hK0def
  have hbase := htask.on (fun i : Σ w : ℕ, ThreeFieldInput w => i.2.1)
  refine ⟨K0 + 1, 2 * e + 2, by omega, ?_⟩
  refine hbase.bound (K0 + 1) (K0 + 1) ?_ ?_
  · rintro ⟨w, i⟩
    dsimp only [flipMeter]
    have hle := threeBank_budget (C := C) (e := e) i
    have hpos : 0 < (i.1.2.2.1.length + 1) * (1 + w + 2) ^ (2 * e + 2) := by
      apply Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hK0 : K0 = 200 + 2 * (C * 25 ^ e) := hK0def
    have hexp : (K0 + 1) * (((i.1.2.2.1.length + 1) * (1 + w + 2) ^ (2 * e + 2)) + 1)
        = (K0 + 1) * ((i.1.2.2.1.length + 1) * (1 + w + 2) ^ (2 * e + 2)) + (K0 + 1) := by ring
    rw [hexp]
    nlinarith [hle, hpos]
  · rintro ⟨w, i⟩
    dsimp only [flipMeter]
    have hle := threeBank_budget (C := C) (e := e) i
    have hpos : 0 < (i.1.2.2.1.length + 1) * (1 + w + 2) ^ (2 * e + 2) := by
      apply Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have hK0 : K0 = 200 + 2 * (C * 25 ^ e) := hK0def
    have hexp : (K0 + 1) * (((i.1.2.2.1.length + 1) * (1 + w + 2) ^ (2 * e + 2)) + 1)
        = (K0 + 1) * ((i.1.2.2.1.length + 1) * (1 + w + 2) ^ (2 * e + 2)) + (K0 + 1) := by ring
    rw [hexp]
    nlinarith [hle, hpos]

#print axioms threeBank_sub_zmod
#print axioms threeBank_flip_zmod
#print axioms threeBank_budget
#print axioms threeBank_uniform_bounded

end

end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
