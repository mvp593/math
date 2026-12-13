/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativePairWidths
import AdaptiveNativePairRun

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-! Uniform pointwise accumulation `x + y` over the native path ABI:
one `liveFieldStream (l.p, [true], x, y, [])` step, priced by
`Path.price d l` with a uniform `d ≥ 2`, preserving `Full l`.  The price
is obtained by the direct common estimate (`scanTimeCommon_accounted`
plus `alignedSize_le` at the common padded width), the same budget used
by `AdaptiveNativePairRun` for a radix-`b` tile job, specialised here to
the radix-one accumulation (scalar `[true]`, empty rectangle stream). -/
namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open AdaptiveTape.NativeFieldScan
open AdaptiveTape.NativeFieldCommon
open AdaptiveTape.NativeFieldRowRate
open AdaptiveTape.NativeFieldZmod
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeTileSizes
open AdaptiveNativePairedValue

noncomputable section

/-- The common base of the price meter for `l`. -/
def base (l : Limits) : ℕ := l.b + l.k + l.w + 2

/-- The meter `(n+1) * base^d`, absorbed by `price d l`. -/
def meter (d : ℕ) (l : Limits) : ℕ := (l.n + 1) * (base l) ^ d

theorem price_eq (d : ℕ) (l : Limits) :
    price d l = (l.steps + 1) ^ 2 * meter d l := rfl

theorem meter_le_price (d : ℕ) (l : Limits) : meter d l ≤ price d l := by
  rw [price_eq]
  calc meter d l = 1 * meter d l := (one_mul _).symm
    _ ≤ (l.steps + 1) ^ 2 * meter d l :=
        Nat.mul_le_mul_right _ (Nat.one_le_pow 2 _ (by omega))

/-- The addition input: limits and the two full term banks. -/
abbrev AddInput :=
  {q : Limits × Buffer × Buffer // Full q.1 q.2.1 ∧ Full q.1 q.2.2 ∧ 1 ≤ q.1.w}

/-- The stream input accumulating `y` (source, scalar `1`) into `x`. -/
def addStream (l : Limits) (x y : Buffer) : LiveFieldStreamInput :=
  (l.p, [true], x, y, [])

/-- **Budget of one accumulation.**  At the common padded width
`(l.k, l.w)` (via the `CommonFieldInput` of the two full banks), the
serialized stream plus its common-scan clock is at most
`(200 + 2 * (C * 25^e)) * meter (2e+2) l`, uniformly in `l`, `x`, `y`. -/
theorem budget {l : Limits} {x y : Buffer} (hx : Full l x) (hy : Full l y)
    (hw : 1 ≤ l.w) (C e : ℕ) :
    size (addStream l x y) + scanTimeCommon C e (addStream l x y)
      ≤ (200 + 2 * (C * 25^e)) * meter (2 * e + 2) l := by
  -- The short common input at `(l.k, l.w)`.
  let ci : CommonFieldInput l.k l.w :=
    ⟨((l.p, [true], x, y, []), l.n), rfl, hx.len.symm, hy.len.symm,
      fun s hs => (hx.full s hs).le, fun s hs => (hy.full s hs).le,
      fun s hs => (hx.bound s hs).2, fun s hs => (hy.bound s hs).2,
      l.hp, by simpa using hw⟩
  have hB1 : 1 ≤ base l := by unfold base; omega
  have hBsq : base l ≤ (base l) ^ 2 := by
    rw [pow_two]; exact Nat.le_mul_of_pos_right _ (by omega)
  have hB2M : (base l) ^ 2 ≤ (base l) ^ (2 * e + 2) :=
    Nat.pow_le_pow_right hB1 (by omega)
  have hBM : base l ≤ (base l) ^ (2 * e + 2) := hBsq.trans hB2M
  have hM1 : 1 ≤ (base l) ^ (2 * e + 2) := Nat.one_le_pow _ _ hB1
  have hkM : l.k ≤ (base l) ^ (2 * e + 2) :=
    (by unfold base; omega : l.k ≤ base l).trans hBM
  have hkw2 : l.k * l.w ≤ (base l) ^ 2 := by
    calc l.k * l.w ≤ base l * base l :=
          Nat.mul_le_mul (by unfold base; omega) (by unfold base; omega)
      _ = (base l) ^ 2 := by ring
  have hk2 : l.k ≤ (base l) ^ 2 :=
    (by unfold base; omega : l.k ≤ base l).trans hBsq
  have h12 : 1 ≤ (base l) ^ 2 := Nat.one_le_pow _ _ hB1
  have h6 : 6 * l.k * l.w = 6 * (l.k * l.w) := by ring
  have hnM : l.n ≤ meter (2 * e + 2) l := by
    have e3 : l.n + 1 ≤ meter (2 * e + 2) l :=
      Nat.le_mul_of_pos_right _ hM1
    omega
  have hMpos : 1 ≤ meter (2 * e + 2) l :=
    Nat.mul_pos (by omega) (Nat.pow_pos hB1)
  have hpad1 : paddedWidth l.k l.w ≤ 17 * (base l) ^ 2 := by
    unfold paddedWidth; omega
  have hpad18 : paddedWidth l.k l.w + 1 ≤ 18 * (base l) ^ (2 * e + 2) := by
    have hkwM : l.k * l.w ≤ (base l) ^ (2 * e + 2) := hkw2.trans hB2M
    unfold paddedWidth; omega
  have htpl : size (l.p, [true]) ≤ 7 * (base l) ^ 2 := by
    have hp := l.hp
    have hw2 : l.w ≤ (base l) ^ 2 :=
      (by unfold base; omega : l.w ≤ base l).trans hBsq
    have h12 : 1 ≤ (base l) ^ 2 := Nat.one_le_pow _ _ hB1
    simp only [size_prod, wordSize_eq]
    simp; omega
  -- Serialized size of the stream input.
  have hrec : ∀ r ∈ x, size r ≤ 3 * (base l) ^ 2 := fun r hr =>
    (record_size_le (hx.bound r hr)).trans
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by unfold base; omega) 2))
  have hrecy : ∀ r ∈ y, size r ≤ 3 * (base l) ^ 2 := fun r hr =>
    (record_size_le (hy.bound r hr)).trans
      (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left (by unfold base; omega) 2))
  have hsx : size x ≤ l.n + 1 + l.n * (3 * (base l) ^ 2) := by
    have h := size_list_le_length_add x hrec
    rwa [hx.len] at h
  have hsy : size y ≤ l.n + 1 + l.n * (3 * (base l) ^ 2) := by
    have h := size_list_le_length_add y hrecy
    rwa [hy.len] at h
  have hsp : size l.p ≤ 3 * (base l) ^ 2 := by
    have hw2 : l.w ≤ (base l) ^ 2 :=
      (by unfold base; omega : l.w ≤ base l).trans hBsq
    have h12 : 1 ≤ (base l) ^ 2 := Nat.one_le_pow _ _ hB1
    rw [wordSize_eq]; have := l.hp; omega
  have hst : size ([true] : Word) ≤ 3 * (base l) ^ 2 := by
    have h12 : 1 ≤ (base l) ^ 2 := Nat.one_le_pow _ _ hB1
    rw [wordSize_eq]; simp; omega
  have hsize : size (addStream l x y) ≤ 40 * meter (2 * e + 2) l := by
    have heq : size (addStream l x y)
        = size l.p + size ([true] : Word) + size x + size y + 5 := by
      simp only [addStream, size_prod, size_nil]; omega
    have e1 : (l.n + 1) * (base l) ^ 2 ≤ meter (2 * e + 2) l :=
      Nat.mul_le_mul_left _ hB2M
    have e2 : l.n * (3 * (base l) ^ 2) ≤ 3 * meter (2 * e + 2) l := by
      calc l.n * (3 * (base l) ^ 2) = 3 * (l.n * (base l) ^ 2) := by ring
        _ ≤ 3 * meter (2 * e + 2) l :=
            Nat.mul_le_mul_left 3 (Nat.mul_le_mul (Nat.le_succ _) hB2M)
    have e3 : l.n + 1 ≤ meter (2 * e + 2) l :=
      Nat.le_mul_of_pos_right _ hM1
    have e4 : (base l) ^ 2 ≤ meter (2 * e + 2) l :=
      hB2M.trans (Nat.le_mul_of_pos_left _ (by omega))
    rw [heq]; omega
  -- Aligned bank size at the common padded width.
  have hA : size (alignedRecords (addStream l x y)) ≤ 19 * meter (2 * e + 2) l := by
    have h := alignedSize_le ci
    have hci : ci.1.1 = addStream l x y := rfl
    rw [hci] at h
    have h' := Nat.mul_le_mul (Nat.le_succ l.n) hpad18
    rw [Nat.mul_left_comm (l.n + 1) 18] at h'
    change _ ≤ l.n * (paddedWidth l.k l.w + 1) + 1 at h
    have h18 : l.n * (paddedWidth l.k l.w + 1) ≤ 18 * meter (2 * e + 2) l := by
      calc l.n * (paddedWidth l.k l.w + 1) ≤ (l.n + 1) * (paddedWidth l.k l.w + 1) := by
            exact Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ ≤ (l.n + 1) * (18 * (base l) ^ (2 * e + 2)) :=
            Nat.mul_le_mul_left _ hpad18
        _ = 18 * meter (2 * e + 2) l := by unfold meter; ring
    omega
  -- Common per-record budget at `(l.k, l.w)`, repriced from the short widths.
  have hpow : commonBudget C e (l.p, [true])
        (shortK (addStream l x y)) (shortW (addStream l x y))
      ≤ C * 25 ^ e * (base l) ^ (2 * e + 2) := by
    refine (commonBudget_mono (shortK_le ci) (shortW_le ci)).trans ?_
    unfold commonBudget
    have h12 : 1 ≤ (base l) ^ 2 := Nat.one_le_pow _ _ hB1
    have h25 : size (l.p, [true]) + paddedWidth l.k l.w + 1 ≤ 25 * (base l) ^ 2 := by
      omega
    have h := Nat.pow_le_pow_left h25 e
    rw [mul_pow, ← pow_mul] at h
    rw [Nat.mul_assoc C]
    exact Nat.mul_le_mul_left C
      (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hB1 (by omega))))
  have hBnd : (l.n + 1) * size (l.p, [true]) ≤ 7 * meter (2 * e + 2) l := by
    have ht7 : size (l.p, [true]) ≤ 7 * (base l) ^ (2 * e + 2) :=
      htpl.trans (Nat.mul_le_mul_left 7 hB2M)
    show (l.n + 1) * size (l.p, [true]) ≤ 7 * ((l.n + 1) * (base l) ^ (2 * e + 2))
    rw [Nat.mul_left_comm 7]
    exact Nat.mul_le_mul_left _ ht7
  have hD : l.n * commonBudget C e (l.p, [true])
        (shortK (addStream l x y)) (shortW (addStream l x y))
      ≤ C * 25 ^ e * meter (2 * e + 2) l := by
    have h' := Nat.mul_le_mul (Nat.le_succ l.n) hpow
    rw [Nat.mul_left_comm (l.n + 1) (C * 25 ^ e)] at h'
    exact h'
  rw [scanTimeCommon_accounted]
  change size (addStream l x y) + (size (addStream l x y)
      + 2 * (size (alignedRecords (addStream l x y))
        + (x.length + 1) * size (l.p, [true])
        + x.length * commonBudget C e (l.p, [true])
            (shortK (addStream l x y)) (shortW (addStream l x y)))
      + x.length) ≤ (200 + 2 * (C * 25 ^e)) * meter (2 * e + 2) l
  rw [hx.len, Nat.add_mul 200, Nat.mul_assoc 2 (C * 25 ^ e)]
  omega

/-- **Preservation of `Full l` under one accumulation.** -/
theorem preserve_add (l : Limits) (x y : Buffer) (hx : Full l x) (hy : Full l y) :
    Full l (liveFieldStream (l.p, [true], x, y, [])) := by
  have hl := liveFieldStream_paired_lengths l.p [true] x y
  refine ⟨?_, ?_, ?_⟩
  · rw [hl.1]; exact hx.len
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
    have hlen := (hl.2 z hz).1
    have hfull : ((liveFieldStream (l.p, [true], x, y, []))[z]'hz).length = l.k := by
      rw [hlen]
      exact hx.full _ (List.getElem_mem _)
    refine ⟨hfull.le, fun wd hwd => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hwd
    have hword := (hl.2 z hz).2 i hi
    rw [hword]; exact l.hp
  · intro r hr
    obtain ⟨z, hz, rfl⟩ := List.mem_iff_getElem.mp hr
    rw [(hl.2 z hz).1]
    exact hx.full _ (List.getElem_mem _)

/-- **Coordinate readback in `ZMod P`** for one accumulation: the output
word at record `z`, coordinate `i` is the sum of the `x` and `y` words
there (scalar `[true]` is `1`, the rectangle stream is empty). -/
theorem add_readback (l : Limits) (x y : Buffer) {P : ℕ} (hP : 0 < P)
    (hpP : value l.p = P) (z i : ℕ)
    (hz : z < (liveFieldStream (l.p, [true], x, y, [])).length)
    (hi : i < ((liveFieldStream (l.p, [true], x, y, []))[z]'hz).length) :
    wordValZ P (((liveFieldStream (l.p, [true], x, y, []))[z]'hz)[i]'hi)
      = wordValZ P ((x[z]?.getD [])[i]?.getD [])
        + wordValZ P ((y[z]?.getD [])[i]?.getD []) := by
  have h := liveFieldStream_zmod_pad hP hpP [true] x y [] z i hz hi
  have htrue : wordValZ P ([true] : Word) = 1 := by
    have hv : value ([true] : Word) = 1 := rfl
    simp [wordValZ, hv]
  have hrect : (([] : List (List Word))[z]?.getD [])[i]?.getD [] = [] := by simp
  rw [h, htrue, hrect]
  simp [wordValZ_nil]

/-- **Uniform bounded accumulation of two full term banks.**
There is a uniform degree `d ≥ 2` such that, for every `l` with
`1 ≤ l.w` and every `Full l x`, `Full l y`, the map
`(l, x, y) ↦ liveFieldStream (l.p, [true], x, y, [])` is a
`BoundedTask` priced by `price d l` (time and space), its output is
again `Full l`, and its coordinates read back in `ZMod P` as `x + y`. -/
theorem add_bounded :
    ∃ d : ℕ, 2 ≤ d ∧
      BoundedTask (fun i : AddInput => price d i.1.1) (fun i : AddInput => price d i.1.1)
        (fun i => send (addStream i.1.1 i.1.2.1 i.1.2.2))
        (fun i => send (liveFieldStream (addStream i.1.1 i.1.2.1 i.1.2.2))) ∧
      (∀ (l : Limits) (x y : Buffer), Full l x → Full l y →
        Full l (liveFieldStream (addStream l x y))) ∧
      (∀ (l : Limits) (x y : Buffer) {P : ℕ}, 0 < P → value l.p = P →
        ∀ (z i : ℕ) (hz : z < (liveFieldStream (addStream l x y)).length)
          (hi : i < ((liveFieldStream (addStream l x y))[z]'hz).length),
        wordValZ P (((liveFieldStream (addStream l x y))[z]'hz)[i]'hi)
          = wordValZ P ((x[z]?.getD [])[i]?.getD [])
            + wordValZ P ((y[z]?.getD [])[i]?.getD [])) := by
  obtain ⟨_, C, e, _, _, _, task, _⟩ := liveFieldStream_scan_bounded
  let K := 200 + 2 * (C * 25 ^ e)
  refine ⟨2 * e + 2, by omega, ?_, ?_, ?_⟩
  · refine ((task.on (fun i : AddInput => addStream i.1.1 i.1.2.1 i.1.2.2)).bound
      (K + 1) (K + 1) ?_ ?_) <;> intro i <;>
      have hb : size (addStream i.1.1 i.1.2.1 i.1.2.2)
          + scanTimeCommon C e (addStream i.1.1 i.1.2.1 i.1.2.2)
          ≤ K * price (2 * e + 2) i.1.1 :=
        (budget i.2.1 i.2.2.1 i.2.2.2 C e).trans
          (Nat.mul_le_mul_left K (meter_le_price _ _))
    · change scanTimeCommon C e (addStream i.1.1 i.1.2.1 i.1.2.2) + 1
        ≤ (K + 1) * (price (2 * e + 2) i.1.1 + 1)
      rw [Nat.succ_mul K, Nat.mul_succ K]; omega
    · change size (addStream i.1.1 i.1.2.1 i.1.2.2)
          + scanTimeCommon C e (addStream i.1.1 i.1.2.1 i.1.2.2) + 1
        ≤ (K + 1) * (price (2 * e + 2) i.1.1 + 1)
      rw [Nat.succ_mul K, Nat.mul_succ K]; omega
  · intro l x y hx hy; exact preserve_add l x y hx hy
  · intro l x y P hP hpP z i hz hi
    exact add_readback l x y hP hpP z i hz hi

#print axioms add_bounded
#print axioms preserve_add
#print axioms add_readback
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
