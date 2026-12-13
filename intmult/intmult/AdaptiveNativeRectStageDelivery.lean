/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeRectSpectralPatches
import AdaptiveInterchangeRepairBudget
import OAI.Computability.NearSquareRoot.BoundedProduct
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-!
# Full rectangular stage: one bounded command to the wide repair delivery

Composition, at the `RectStageInput` level (no `WideStageData`
extraction is needed: the stage input already carries packet,
fragment, reserve, params, coefficients, and every production proof
field):

1. **`RectStageInput.run_packet`** (`rectStageSource_run_packet_shape`):
   the production packet stream (`packetFlat` plus controls) runs the
   weighted rectangular cycle to
   `send (rectFlatSourceReadback (rectStageSource inputs i))`
   (`= weightedRectReadback (inputs i)`).
2. **Plain cycle**: from the weighted tape parked in the controls,
   an `Easy` reframe replaces the coefficients by `signedOne`
   (geometry, widths, strips unchanged — `plainRectStageSource` is
   the weighted source with unit coefficients, and the strips are
   definitionally identical), then `rectFlatSource_bounded` runs
   the same tape cycle to `plainRectReadback i`.  The weighted
   readback is the spectator parked by `BoundedTask.left`.
3. **Wide patches**: `rectPatchesWide i` from the two readbacks by a
   tape scan.  The entry is computed with the library's word
   subtraction (`Bits.sub`/`Bits.more`, both `Easy` by `fun_prop`)
   and `resize` to `width.length + 1` bits, which is exactly
   `encodeSigned (width.length + 1) (rectPatchValue i idx)` since
   the magnitude is `< 2 ^ (width.length + 1)`
   (`rectPatchValue_natAbs_lt_succ`, via `Bits.sized_low` and
   `Bits.word_inject` at equal length).  The mask is cell inequality
   (cells of equal word length: value inequality iff word
   inequality).  The base bank is widened by `widenOne` (append one
   `false` bit; `Easy` by `fun_prop` via `Easy.mapping`).
4. **Spectral repair**: `generatedSpectrumRepair_bounded` (via
   `repair_task`) on the wide repair input
   `rectPlainSpectralRepairInputWide (inputs i) (hfrag i)`.
   `repair_task`'s input tree is
   `send ((plainRectReadbackWide i, rectPatchesWide i), repairDim dims)`.

The delivered theorem `rectStage_bounded_delivery` is ONE
`BoundedTask` from the `run_packet` input tuple to the repaired
bank, and its correctness statement is exactly
`rectRepair_decode_nonzero_wide_produced` (needs only
`(2 : K) ≠ 0`, `0 < fragment`, and the caller-chosen `repairedDen`).
The weighted readback cells are identified in `ZMod P` by
`rectStageSource_readback_exact_production` under its `root` /
`primitive` order premises on the free coefficient `q` (and prime
`P`, plus liveness of the read coordinate) — the production
coefficient obligations, carried explicitly in the corollary
`rectStage_weighted_cells_production`.  No `hfit`, `hspec`, `hdvd`,
`cycle`, or price hypothesis remains; no sharp price is claimed
(time/room are those of the composed sub-commands).

**Widest honest delivery.**  Output:
`send (rectRepairedBank (inputs i) (hfrag i))`.  Routing further to
`AdaptivePacketNative.payload (mainRestored …)` requires the
pinned destination/pivot stages (`WideStageData.pivotStage`,
`.destChartRestore`), whose closure is PNT-blocked (no
`PrimeNumberTheoremAnd.Erdos970.MertensClassical` in the gate).
`mainRestored` is a pure definition needing no FrameExec closure,
but no pinned definition identifies the repaired bank with the
restored packet's payload rows: that is the destination/pivot
obligation named in the handoff.
-/

namespace AdaptiveTape.PackedSignedClock.Stream.Slot.Rect

open OAI.Computability.IntegerMultiplication Code Bits Strip Strip.Dims Loom Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.PackedSignedClock.Stream
open AdaptiveTape

noncomputable section

/-! ## §1. Tape entry for the wide patch bank -/

/-- Tape-level entry function: from `(widthTally, (weighted, plain))`
produce `(mask, wideDiff)`.  The magnitude word is the cell's own
word (no value computation); the difference uses `Bits.sub` (borrow
discarded) with sign from `Bits.more` plus sign xor; finally
`resize` to the requested width. -/
def patchEntryTape (p : Tally × (Signed × Signed)) : Bool × Grid.S :=
  let a := p.2.1
  let b := p.2.2
  let d := if a.1 = b.1 then
    (if more (b.2, a.2) then sub (b.2, a.2) else sub (a.2, b.2))
    else (add (a.2, b.2), false)
  let sgn := if a.1 then (if b.1 then more (a.2, b.2)
    else (more (a.2, []) || more (b.2, [])))
    else (if b.1 then false else more (b.2, a.2))
  ((if a.1 = b.1 then (more (a.2, b.2) || more (b.2, a.2))
    else (more (a.2, []) || more (b.2, []))), (sgn, resize (p.1, d.1)))

theorem patchEntryTape_easy : Easy patchEntryTape := by
  have hcond : Easy (fun p : Tally × (Signed × Signed) => decide (p.2.1.1 = p.2.2.1)) := by
    have e1 : Easy (fun p : Tally × (Signed × Signed) => (p.2.1.1, p.2.2.1)) := by
      fun_prop
    exact e1.compose (Easy.finite (fun q : Bool × Bool => decide (q.1 = q.2)))
  have hsub : Easy (fun p : Tally × (Signed × Signed) =>
      (if p.2.1.1 = p.2.2.1 then
        (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2))
       else (add (p.2.1.2, p.2.2.2), false)).1) := by
    have hsub_ab : Easy (fun p : Tally × (Signed × Signed) => (sub (p.2.1.2, p.2.2.2)).1) := by
      fun_prop
    have hsub_ba : Easy (fun p : Tally × (Signed × Signed) => (sub (p.2.2.2, p.2.1.2)).1) := by
      fun_prop
    have hmore_ba : Easy (fun p : Tally × (Signed × Signed) => more (p.2.2.2, p.2.1.2)) := by
      fun_prop
    have hinner : Easy (fun p : Tally × (Signed × Signed) =>
        (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2)).1) := by
      have hif : (fun p : Tally × (Signed × Signed) =>
          (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2)).1) =
          (fun p : Tally × (Signed × Signed) =>
            bif more (p.2.2.2, p.2.1.2) then (sub (p.2.2.2, p.2.1.2)).1 else (sub (p.2.1.2, p.2.2.2)).1) := by
        funext p
        cases more (p.2.2.2, p.2.1.2) <;> simp
      rw [hif]
      exact (hmore_ba.pair Easy.identity).compose
        (Easy.ifst (f := fun p : Tally × (Signed × Signed) => (sub (p.2.1.2, p.2.2.2)).1)
          (g := fun p : Tally × (Signed × Signed) => (sub (p.2.2.2, p.2.1.2)).1) hsub_ab hsub_ba)
    have hadd : Easy (fun p : Tally × (Signed × Signed) => add (p.2.1.2, p.2.2.2)) := by
      fun_prop
    have hif : (fun p : Tally × (Signed × Signed) =>
        (if p.2.1.1 = p.2.2.1 then
          (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2))
         else (add (p.2.1.2, p.2.2.2), false)).1) =
        (fun p : Tally × (Signed × Signed) =>
          bif decide (p.2.1.1 = p.2.2.1) then
            (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2)).1
          else add (p.2.1.2, p.2.2.2)) := by
      funext p
      by_cases hp : p.2.1.1 = p.2.2.1 <;> simp [hp]
    rw [hif]
    exact (hcond.pair Easy.identity).compose
      (Easy.ifst (f := fun p : Tally × (Signed × Signed) => add (p.2.1.2, p.2.2.2))
        (g := fun p : Tally × (Signed × Signed) =>
          (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2)).1) hadd hinner)
  have hmore : Easy (fun p : Tally × (Signed × Signed) => more (p.2.2.2, p.2.1.2)) := by
    fun_prop
  have hx : Easy (fun p : Tally × (Signed × Signed) => Bool.xor p.2.1.1 p.2.2.1) := by
    have e1 : Easy (fun p : Tally × (Signed × Signed) => (p.2.1.1, p.2.2.1)) := by
      fun_prop
    exact e1.compose (Easy.finite (fun q : Bool × Bool => Bool.xor q.1 q.2))
  have hnot : Easy (fun p : Tally × (Signed × Signed) => !(Bool.xor p.2.1.1 p.2.2.1)) :=
    hx.compose (Easy.finite (fun b : Bool => !b))
  have hsign : Easy (fun p : Tally × (Signed × Signed) =>
      if p.2.1.1 then (if p.2.2.1 then more (p.2.1.2, p.2.2.2)
        else (more (p.2.1.2, []) || more (p.2.2.2, [])))
      else (if p.2.2.1 then false else more (p.2.2.2, p.2.1.2))) := by
    have hm_ab : Easy (fun p : Tally × (Signed × Signed) => more (p.2.1.2, p.2.2.2)) := by
      fun_prop
    have hm_ba : Easy (fun p : Tally × (Signed × Signed) => more (p.2.2.2, p.2.1.2)) := by
      fun_prop
    have hm_a0 : Easy (fun p : Tally × (Signed × Signed) => more (p.2.1.2, ([] : Word))) := by
      fun_prop
    have hm_b0 : Easy (fun p : Tally × (Signed × Signed) => more (p.2.2.2, ([] : Word))) := by
      fun_prop
    have hpos : Easy (fun p : Tally × (Signed × Signed) =>
        (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word)))) :=
      (hm_a0.pair hm_b0).compose (Easy.finite (fun q : Bool × Bool => (q.1 || q.2)))
    have hsa : Easy (fun p : Tally × (Signed × Signed) => p.2.1.1) := by fun_prop
    have hsb : Easy (fun p : Tally × (Signed × Signed) => p.2.2.1) := by fun_prop
    have hinnerT : Easy (fun p : Tally × (Signed × Signed) =>
        if p.2.2.1 then more (p.2.1.2, p.2.2.2)
        else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word)))) := by
      have hif : (fun p : Tally × (Signed × Signed) =>
          if p.2.2.1 then more (p.2.1.2, p.2.2.2)
          else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word)))) =
          (fun p : Tally × (Signed × Signed) =>
            bif p.2.2.1 then more (p.2.1.2, p.2.2.2)
            else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word)))) := by
        funext p
        cases p.2.2.1 <;> simp
      rw [hif]
      exact (hsb.pair Easy.identity).compose
        (Easy.ifst (f := fun p : Tally × (Signed × Signed) =>
          (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word))))
          (g := fun p : Tally × (Signed × Signed) => more (p.2.1.2, p.2.2.2)) hpos hm_ab)
    have hinnerF : Easy (fun p : Tally × (Signed × Signed) =>
        if p.2.2.1 then false else more (p.2.2.2, p.2.1.2)) := by
      have hif : (fun p : Tally × (Signed × Signed) =>
          if p.2.2.1 then false else more (p.2.2.2, p.2.1.2)) =
          (fun p : Tally × (Signed × Signed) =>
            bif p.2.2.1 then false else more (p.2.2.2, p.2.1.2)) := by
        funext p
        cases p.2.2.1 <;> simp
      rw [hif]
      exact (hsb.pair Easy.identity).compose
        (Easy.ifst (f := fun p : Tally × (Signed × Signed) => more (p.2.2.2, p.2.1.2))
          (g := fun _ : Tally × (Signed × Signed) => false) hm_ba (Easy.const false))
    have hif : (fun p : Tally × (Signed × Signed) =>
        if p.2.1.1 then (if p.2.2.1 then more (p.2.1.2, p.2.2.2)
          else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word))))
        else (if p.2.2.1 then false else more (p.2.2.2, p.2.1.2))) =
        (fun p : Tally × (Signed × Signed) =>
          bif p.2.1.1 then (if p.2.2.1 then more (p.2.1.2, p.2.2.2)
            else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word))))
          else (if p.2.2.1 then false else more (p.2.2.2, p.2.1.2))) := by
      funext p
      cases p.2.1.1 <;> simp
    rw [hif]
    exact (hsa.pair Easy.identity).compose
      (Easy.ifst (f := fun p : Tally × (Signed × Signed) =>
        if p.2.2.1 then false else more (p.2.2.2, p.2.1.2))
        (g := fun p : Tally × (Signed × Signed) =>
          if p.2.2.1 then more (p.2.1.2, p.2.2.2)
          else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word)))) hinnerF hinnerT)
  have hmask : Easy (fun p : Tally × (Signed × Signed) =>
      (if p.2.1.1 = p.2.2.1 then (more (p.2.1.2, p.2.2.2) || more (p.2.2.2, p.2.1.2))
       else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word))))) := by
    have hm_ab : Easy (fun p : Tally × (Signed × Signed) => more (p.2.1.2, p.2.2.2)) := by
      fun_prop
    have hm_ba : Easy (fun p : Tally × (Signed × Signed) => more (p.2.2.2, p.2.1.2)) := by
      fun_prop
    have hm_a0 : Easy (fun p : Tally × (Signed × Signed) => more (p.2.1.2, ([] : Word))) := by
      fun_prop
    have hm_b0 : Easy (fun p : Tally × (Signed × Signed) => more (p.2.2.2, ([] : Word))) := by
      fun_prop
    have hsame : Easy (fun p : Tally × (Signed × Signed) =>
        (more (p.2.1.2, p.2.2.2) || more (p.2.2.2, p.2.1.2))) :=
      (hm_ab.pair hm_ba).compose (Easy.finite (fun q : Bool × Bool => (q.1 || q.2)))
    have hdiff : Easy (fun p : Tally × (Signed × Signed) =>
        (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word)))) :=
      (hm_a0.pair hm_b0).compose (Easy.finite (fun q : Bool × Bool => (q.1 || q.2)))
    have hif : (fun p : Tally × (Signed × Signed) =>
        (if p.2.1.1 = p.2.2.1 then (more (p.2.1.2, p.2.2.2) || more (p.2.2.2, p.2.1.2))
         else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word))))) =
        (fun p : Tally × (Signed × Signed) =>
          bif decide (p.2.1.1 = p.2.2.1) then (more (p.2.1.2, p.2.2.2) || more (p.2.2.2, p.2.1.2))
          else (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word)))) := by
      funext p
      by_cases hp : p.2.1.1 = p.2.2.1 <;> simp [hp]
    rw [hif]
    exact (hcond.pair Easy.identity).compose
      (Easy.ifst (f := fun p : Tally × (Signed × Signed) =>
        (more (p.2.1.2, ([] : Word)) || more (p.2.2.2, ([] : Word))))
        (g := fun p : Tally × (Signed × Signed) =>
          (more (p.2.1.2, p.2.2.2) || more (p.2.2.2, p.2.1.2))) hdiff hsame)
  have hres : Easy (fun p : Tally × (Signed × Signed) =>
      resize (p.1, (if p.2.1.1 = p.2.2.1 then
        (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2))
        else (add (p.2.1.2, p.2.2.2), false)).1)) := by
    have e1 : Easy (fun p : Tally × (Signed × Signed) =>
        (p.1, (if p.2.1.1 = p.2.2.1 then
          (if more (p.2.2.2, p.2.1.2) then sub (p.2.2.2, p.2.1.2) else sub (p.2.1.2, p.2.2.2))
          else (add (p.2.1.2, p.2.2.2), false)).1)) :=
      Easy.fst.pair hsub
    exact e1.compose (easy_resize Easy.identity)
  unfold patchEntryTape
  exact hmask.pair (hsign.pair hres)


/-- natAbs of a difference of two cast nats: it is the truncated
subtraction in the direction of the order. -/
private theorem natAbs_sub_nat (x y : ℕ) :
    ((x : ℤ) - (y : ℤ)).natAbs = x - y ∨ ((x : ℤ) - (y : ℤ)).natAbs = y - x := by
  by_cases h : y ≤ x
  · left
    have hnn : ((x - y : ℕ) : ℤ) = (x : ℤ) - y := by push_cast; omega
    have h2 : (((x : ℤ) - (y : ℤ)).natAbs : ℤ) = (x : ℤ) - y :=
      Int.natAbs_of_nonneg (by omega)
    rw [← hnn] at h2
    exact_mod_cast h2
  · right
    have hlt : x < y := by omega
    have hnn : ((y - x : ℕ) : ℤ) = (y : ℤ) - x := by push_cast; omega
    have h2 : (((x : ℤ) - (y : ℤ)).natAbs : ℤ) = (y : ℤ) - x := by
      have hneg : ((x : ℤ) - (y : ℤ)) = -((y : ℤ) - x) := by ring
      rw [hneg, Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (by omega)
    rw [← hnn] at h2
    exact_mod_cast h2

/-- The wide value of the tape entry is the signed difference,
encoded at width `W + 1`: sign and magnitude agree with
`encodeSigned (W + 1) (signedMagnitudeValue a - signedMagnitudeValue b)`.
Both cells have word length `W`; the difference magnitude is
`< 2 ^ (W + 1)`, so `resize` to `W + 1` bits is faithful
(`Bits.sized_low`: value mod `2 ^ (W + 1)` equals the magnitude)
and `Bits.word_inject` at length `W + 1` identifies the word with
`Bits.phrase`. -/
theorem patchEntryTape_eq_encodeSigned (W : ℕ) (a b : Signed)
    (ha : a.2.length = W) (hb : b.2.length = W) :
    (patchEntryTape (tally (W + 1), (a, b))).2 =
      encodeSigned (W + 1)
        (signedMagnitudeValue a - signedMagnitudeValue b) := by
  obtain ⟨sa, wa⟩ := a
  obtain ⟨sb, wb⟩ := b
  have hlt : (signedMagnitudeValue (sa, wa) -
      signedMagnitudeValue (sb, wb)).natAbs < 2 ^ (W + 1) := by
    have h1 : (signedMagnitudeValue (sa, wa)).natAbs < 2 ^ W := by
      have h := Bits.value_lt wa
      rw [ha] at h
      cases sa <;> simp [signedMagnitudeValue, h]
    have h2 : (signedMagnitudeValue (sb, wb)).natAbs < 2 ^ W := by
      have h := Bits.value_lt wb
      rw [hb] at h
      cases sb <;> simp [signedMagnitudeValue, h]
    have h3 := Int.natAbs_sub_le
      (signedMagnitudeValue (sa, wa)) (signedMagnitudeValue (sb, wb))
    have h4 : (signedMagnitudeValue (sa, wa)).natAbs +
        (signedMagnitudeValue (sb, wb)).natAbs < 2 ^ (W + 1) := by
      rw [pow_succ]; omega
    exact lt_of_le_of_lt h3 h4
  have hval : Bits.value (resize (tally (W + 1),
        (if sa = sb then
          (if more (wb, wa) then sub (wb, wa) else sub (wa, wb))
         else (add (wa, wb), false)).1)) =
      (signedMagnitudeValue (sa, wa) - signedMagnitudeValue (sb, wb)).natAbs := by
    have hsize : resize (tally (W + 1),
        (if sa = sb then
          (if more (wb, wa) then sub (wb, wa) else sub (wa, wb))
         else (add (wa, wb), false)).1) =
        sized (W + 1) (if sa = sb then
          (if more (wb, wa) then sub (wb, wa) else sub (wa, wb))
         else (add (wa, wb), false)).1 := rfl
    rw [hsize, Bits.sized_low]
    have hwa_lt : Bits.value wa < 2 ^ W := by
      have h := Bits.value_lt wa; rw [ha] at h; exact h
    have hwb_lt : Bits.value wb < 2 ^ W := by
      have h := Bits.value_lt wb; rw [hb] at h; exact h
    have hm_ba : more (wb, wa) = decide (Bits.value wa < Bits.value wb) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
    by_cases hsgn : sa = sb
    · subst hsgn
      by_cases hlt : Bits.value wa < Bits.value wb
      · have hmore1 : more (wb, wa) = true := by rw [hm_ba]; simp [hlt]
        simp [hmore1]
        have hsub := Bits.sub_val_le wb wa hlt.le
        have hmod : (signedMagnitudeValue (sa, wa) -
            signedMagnitudeValue (sa, wb)).natAbs =
            Bits.value wb - Bits.value wa := by
          have hswap : ∀ x y : ℤ, (x - y).natAbs = (y - x).natAbs := by
            intro x y; rw [show x - y = -(y - x) by ring, Int.natAbs_neg]
          cases sa <;>
            simp only [signedMagnitudeValue, Bool.false_eq_true, ite_false, ite_true]
          · rw [hswap]
            rcases natAbs_sub_nat (Bits.value wb) (Bits.value wa) with h1 | h1
            · exact h1
            · omega
          · have heq : ((-(Bits.value wa : ℤ)) - (-(Bits.value wb : ℤ))).natAbs =
                ((Bits.value wb : ℤ) - (Bits.value wa : ℤ)).natAbs := by
              congr 1
              ring
            rw [heq]
            rcases natAbs_sub_nat (Bits.value wb) (Bits.value wa) with h1 | h1
            · exact h1
            · omega
        rw [hmod, hsub]
        apply Nat.mod_eq_of_lt
        rw [pow_succ] at *
        omega
      · have hle : Bits.value wb ≤ Bits.value wa := by omega
        have hmore0 : more (wb, wa) = false := by rw [hm_ba]; simp [hlt]
        simp [hmore0]
        have hsub := Bits.sub_val_le wa wb hle
        have hmod : (signedMagnitudeValue (sa, wa) -
            signedMagnitudeValue (sa, wb)).natAbs =
            Bits.value wa - Bits.value wb := by
          cases sa <;>
            simp only [signedMagnitudeValue, Bool.false_eq_true, ite_false, ite_true]
          · rcases natAbs_sub_nat (Bits.value wa) (Bits.value wb) with h1 | h1
            · exact h1
            · omega
          · rw [show (-(Bits.value wa : ℤ) - -(Bits.value wb : ℤ)) =
                -((Bits.value wa : ℤ) - Bits.value wb) by ring, Int.natAbs_neg]
            rcases natAbs_sub_nat (Bits.value wa) (Bits.value wb) with h1 | h1
            · exact h1
            · omega
        rw [hmod, hsub]
        apply Nat.mod_eq_of_lt
        rw [pow_succ] at *
        omega
    · rw [if_neg hsgn]
      have hadd := Bits.add_val wa wb
      have hmod : (signedMagnitudeValue (sa, wa) -
          signedMagnitudeValue (sb, wb)).natAbs =
          Bits.value wa + Bits.value wb := by
        have hsum : ∀ x y : ℕ, ((x : ℤ) + (y : ℤ)).natAbs = x + y := by
          intro x y
          have h2 : (((x : ℤ) + (y : ℤ)).natAbs : ℤ) = (x : ℤ) + y :=
            Int.natAbs_of_nonneg (by omega)
          have hnn : ((x + y : ℕ) : ℤ) = (x : ℤ) + y := by push_cast; ring
          rw [← hnn] at h2
          exact_mod_cast h2
        cases sa <;> cases sb <;>
          simp only [signedMagnitudeValue, Bool.false_eq_true, ite_false, ite_true]
        · exact absurd rfl hsgn
        · rw [show ((Bits.value wa : ℤ) - -(Bits.value wb : ℤ)) =
              (Bits.value wa : ℤ) + Bits.value wb by ring]; exact hsum _ _
        · rw [show (-(Bits.value wa : ℤ) - (Bits.value wb : ℤ)) =
              -((Bits.value wa : ℤ) + Bits.value wb) by ring, Int.natAbs_neg]; exact hsum _ _
        · exact absurd rfl hsgn
      rw [hmod, hadd]
      apply Nat.mod_eq_of_lt
      rw [pow_succ] at *
      omega
  have hword : (patchEntryTape (tally (W + 1), ((sa, wa), (sb, wb)))).2.2 =
      Bits.phrase (W + 1)
        (signedMagnitudeValue (sa, wa) - signedMagnitudeValue (sb, wb)).natAbs := by
    have hlen1 : (patchEntryTape (tally (W + 1), ((sa, wa), (sb, wb)))).2.2.length =
        W + 1 := by
      simp only [patchEntryTape]
      have hsize : resize (tally (W + 1),
          (if sa = sb then
            (if more (wb, wa) then sub (wb, wa) else sub (wa, wb))
           else (add (wa, wb), false)).1) =
          sized (W + 1) (if sa = sb then
            (if more (wb, wa) then sub (wb, wa) else sub (wa, wb))
           else (add (wa, wb), false)).1 := rfl
      rw [hsize]
      exact Bits.sized_length (W + 1) _
    have hlen2 : (Bits.phrase (W + 1)
        (signedMagnitudeValue (sa, wa) -
          signedMagnitudeValue (sb, wb)).natAbs).length = W + 1 :=
      Bits.phrase_length _ _
    apply Bits.word_inject _ _ (hlen1.trans hlen2.symm)
    simp only [patchEntryTape]
    rw [hval, Bits.value_phrase hlt]
  have hsign : (patchEntryTape (tally (W + 1), ((sa, wa), (sb, wb)))).2.1 =
      decide (signedMagnitudeValue (sa, wa) -
        signedMagnitudeValue (sb, wb) < 0) := by
    have hm_ab : more (wa, wb) = decide (Bits.value wb < Bits.value wa) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
    have hm_ba : more (wb, wa) = decide (Bits.value wa < Bits.value wb) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
    have hm_a0 : more (wa, ([] : Word)) = decide (0 < Bits.value wa) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
      simp
    have hm_b0 : more (wb, ([] : Word)) = decide (0 < Bits.value wb) := by
      rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
      simp
    have hiff1 : ((Bits.value wa : ℤ) - (Bits.value wb : ℤ) < 0) ↔ Bits.value wa < Bits.value wb := by
      constructor <;> intro h <;> omega
    have hiff4 : (-(Bits.value wa : ℤ) - -(Bits.value wb : ℤ) < 0) ↔ Bits.value wb < Bits.value wa := by
      constructor <;> intro h <;> omega
    have hiffTF : (-(Bits.value wa : ℤ) - (Bits.value wb : ℤ) < 0) ↔
        (0 < Bits.value wa ∨ 0 < Bits.value wb) := by
      constructor <;> intro h <;> omega
    cases sa <;> cases sb <;>
      simp only [patchEntryTape, hm_ab, hm_ba, hm_a0, hm_b0, signedMagnitudeValue,
        Bool.false_eq_true, ite_false, ite_true, hiff1, hiff4, hiffTF] <;>
      (first
        | rfl
        | (by_cases hwa : 0 < Bits.value wa <;> by_cases hwb : 0 < Bits.value wb <;>
            simp [hwa, hwb] <;> omega)
        | simp_all)
  unfold encodeSigned
  exact Prod.ext hsign hword

/-- The mask is value-difference: for cells of equal word length,
the `more`-comparison mask is `true` iff the signed values differ.
(Value equality at equal length forces word equality by
`Bits.word_inject` and sign equality; conversely word+sign equality
gives value equality.  `more (x,y) = true ↔ value y < value x`.) -/
theorem patchEntryTape_mask (a b : Signed)
    (hlen : a.2.length = b.2.length) :
    (patchEntryTape (tally (b.2.length + 1), (a, b))).1 =
      decide (signedMagnitudeValue a ≠ signedMagnitudeValue b) := by
  obtain ⟨sa, wa⟩ := a
  obtain ⟨sb, wb⟩ := b
  have hm1 : more (wa, wb) = decide (Bits.value wb < Bits.value wa) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
  have hm2 : more (wb, wa) = decide (Bits.value wa < Bits.value wb) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
  have hm_a0 : more (wa, ([] : Word)) = decide (0 < Bits.value wa) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
    simp
  have hm_b0 : more (wb, ([] : Word)) = decide (0 < Bits.value wb) := by
    rw [Bool.eq_iff_iff, decide_eq_true_eq, Bits.more_lt]
    simp
  by_cases hsign : sa = sb
  · subst hsign
    by_cases hval : Bits.value wa = Bits.value wb
    · have hword : wa = wb := Bits.word_inject wa wb hlen hval
      subst hword
      simp [patchEntryTape, hm1, hm2, signedMagnitudeValue]
    · have hne : Bits.value wa ≠ Bits.value wb := hval
      have hlt : Bits.value wb < Bits.value wa ∨ Bits.value wa < Bits.value wb := by omega
      have hneZ : (Bits.value wa : ℤ) ≠ (Bits.value wb : ℤ) := by exact_mod_cast hne
      cases sa <;> simp only [patchEntryTape, hm1, hm2, signedMagnitudeValue,
        Bool.false_eq_true, ite_false, ite_true, hneZ, decide_true]
      · rcases hlt with h | h <;> simp [h, hne]
      · rcases hlt with h | h <;> simp [h, hne]
  · have hne : sa ≠ sb := hsign
    cases sa <;> cases sb <;>
      simp only [patchEntryTape, hm_a0, hm_b0, signedMagnitudeValue,
        Bool.false_eq_true, ite_false, ite_true] <;>
      (first
        | exact absurd rfl hne
        | (by_cases h0 : Bits.value wa = 0 ∧ Bits.value wb = 0 <;> simp_all <;> omega))

/-! ## §2. `zipFair` at equal lengths (local copy of the pad lemma) -/

private theorem take_zip_pad_delivery {A B : Type*} (xA : A) (xB : B) :
    ∀ {t : List A} {s : List B}, t.length ≤ s.length →
      (((t ++ List.replicate s.length xA).zip
        (s ++ List.replicate t.length xB)).take t.length) = t.zip s
  | [], _, _ => by simp
  | _ :: t, [], h => by simp at h
  | _ :: t, _ :: s, h => by
    have h' : t.length ≤ s.length := by simpa using h
    simp only [List.length_cons, List.cons_append, List.replicate_succ, List.zip_cons_cons,
      List.take_succ_cons]
    congr 1
    have htake : ((t ++ xA :: List.replicate s.length xA).zip
          (s ++ xB :: List.replicate t.length xB)).take t.length =
        ((t ++ List.replicate s.length xA).zip
          (s ++ List.replicate t.length xB)).take t.length := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_zip, List.length_append, List.length_replicate,
          List.length_cons]
        omega
      · intro j hj1 hj2
        have hj : j < t.length := by
          have hj1' := hj1
          simp only [List.length_take, List.length_zip, List.length_append,
            List.length_replicate, List.length_cons] at hj1'
          omega
        have hj' : j < s.length := lt_of_lt_of_le hj h'
        simp only [List.getElem_take, List.getElem_zip, List.getElem_append_left hj,
          List.getElem_append_left hj']
    rw [htake, take_zip_pad_delivery xA xB h']

theorem zipFair_eq_zip_delivery {X : Type} [Inhabited X] {t s : List X}
    (h : t.length = s.length) :
    zipFair default default (t, s) = t.zip s := by
  have hle : t.length ≤ s.length := h.le
  have unfold_fair : zipFair (default : X) default (t, s)
      = ((t ++ List.replicate s.length default).zip
          (s ++ List.replicate t.length default)).take t.length := by
    simp [zipFair, zipSafe, cutLists]
  rw [unfold_fair, take_zip_pad_delivery default default hle]

/-! ## §3. The wide patch scan and widening, as tasks on the rect pair -/

/-- The scan function: `zipFair` (Easy) then entrywise
`patchEntryTape` (`Easy.mapping`). -/
def patchScan (W : ℕ) (p : List Signed × List Signed) :
    List (Bool × Grid.S) :=
  (zipFair (false, []) (false, []) p).map fun q =>
    patchEntryTape (tally (W + 1), (q.1, q.2))

theorem patchScan_easy (W : ℕ) : Easy (patchScan W) := by
  have hzip : Easy (zipFair (false, ([] : Word)) (false, ([] : Word))) :=
    easy_zip _ _
  have hentry : Easy (fun q : Signed × Signed =>
      patchEntryTape (tally (W + 1), (q.1, q.2))) :=
    ((Easy.const (tally (W + 1))).pair Easy.identity).compose patchEntryTape_easy
  unfold patchScan
  exact hzip.compose hentry.mapping

/-- At the rect pair the scan output is exactly `rectPatchesWide i`:
equal lengths make `zipFair` the plain zip; each entry is
`rectPatchesWide`'s by `patchEntryTape_eq_encodeSigned` /
`patchEntryTape_mask` at the uniform width. -/
theorem patchScan_rect {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    patchScan (rectStageSource i).width.length
        (weightedRectReadback i, plainRectReadback i) =
      rectPatchesWide i := by
  have hlen : (weightedRectReadback i).length = (plainRectReadback i).length :=
    (plainRectReadback_length i).symm
  have hzip : zipFair (false, ([] : Word)) (false, ([] : Word))
        (weightedRectReadback i, plainRectReadback i) =
      (weightedRectReadback i).zip (plainRectReadback i) :=
    zipFair_eq_zip_delivery hlen
  unfold patchScan
  rw [hzip]
  unfold rectPatchesWide
  apply List.ext_getElem
  · simp only [List.length_map, List.length_zip, List.length_zipIdx, hlen, min_self]
  · intro idx hidx1 hidx2
    have hplain : idx < (plainRectReadback i).length := by
      have h2 := hidx2
      simp only [List.length_map, List.length_zipIdx] at h2
      exact h2
    have hzip_len : idx < ((weightedRectReadback i).zip (plainRectReadback i)).length := by
      rw [List.length_zip, hlen, min_self]
      exact hplain
    have hwa : (((weightedRectReadback i).zip (plainRectReadback i))[idx]'hzip_len).1 =
        (weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hplain) := by
      simp [List.getElem_zip]
    have hpa : (((weightedRectReadback i).zip (plainRectReadback i))[idx]'hzip_len).2 =
        (plainRectReadback i)[idx]'hplain := by
      simp [List.getElem_zip]
    have hwlen : ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hplain)).2.length =
        (rectStageSource i).width.length :=
      rectReadback_width_gen (rectStageSource i) _ (List.getElem_mem _)
    have hplen : ((plainRectReadback i)[idx]'hplain).2.length =
        (rectStageSource i).width.length :=
      plainRectReadback_width i _ (List.getElem_mem _)
    simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, zero_add]
    apply Prod.ext
    · have hmask := patchEntryTape_mask
        ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hplain))
        ((plainRectReadback i)[idx]'hplain) (by rw [hwlen, hplen])
      rw [hplen] at hmask
      rw [hmask]
      simp only [zero_add, List.getElem?_eq_getElem (show idx < (weightedRectReadback i).length from by
        rw [← plainRectReadback_length]; exact hplain), Option.map_some, Option.getD_some]
    · have hval := patchEntryTape_eq_encodeSigned (rectStageSource i).width.length
        ((weightedRectReadback i)[idx]'(by
          rw [← plainRectReadback_length]; exact hplain))
        ((plainRectReadback i)[idx]'hplain) hwlen hplen
      rw [hval]
      congr 1
      unfold rectPatchValue
      rw [List.getElem?_eq_getElem hplain,
        List.getElem?_eq_getElem (show idx < (weightedRectReadback i).length from by
          rw [← plainRectReadback_length]; exact hplain)]
      simp


/-! ## §3b. Width tally extraction and the step-D regroup map -/

/-- The entry header of the rect clock controls carries the source
width tally as its fourth field; prefixing one unit gives
`tally (width.length + 1)`.  For the production template the width
is definitionally `(rectStageSource i).width`. -/
theorem widthTallyOf_template {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    () :: (rectClockControls (RectStageInput.rectTemplate i)).1.2.2.2.1 =
      tally ((rectStageSource i).width.length + 1) := by
  have h1 : (rectClockControls (RectStageInput.rectTemplate i)).1.2.2.2.1 =
      (RectStageInput.rectTemplate i).width := rfl
  have h2 : (RectStageInput.rectTemplate i).width =
      (rectStageSource i).width := rfl
  rw [h1, h2]
  apply List.ext_getElem <;> simp [tally]

/-- The step-D regroup map: from
`(plain, (weighted, (P, dims)))` (with `P` the packet tuple, whose
last component is the production controls) to
`((plainWide, patches), dims)`.  At the rect instance the scan's
width field `(P.ctl).1.2.2.2.1` is
`tally ((rectStageSource i).width.length + 1)`-prefixed by
`widthTallyOf_template`, so the patches are `rectPatchesWide i` by
`patchScan_rect`.  `Easy`: projections, the widening append, and
`Poly.push` for the variable-width scan. -/
theorem stepD_hPoly :
    Poly (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => ((q.1.map (fun x => (x.1, x.2 ++ [false])), (zipFair (false, ([] : Word)) (false, ([] : Word)) (q.2.1, q.1)).map (fun z => patchEntryTape ((() :: q.2.2.1.2.2.2.2.2.2.1.2.2.2.1), (z.1, z.2)))), q.2.2.2)) := by
  have hw : Easy (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => q.1.map (fun x => (x.1, x.2 ++ [false]))) := by
    have e : Easy (fun x : Signed => (x.1, x.2 ++ [false])) := by fun_prop
    exact (show Easy (fun q : List Signed × (List Signed × (((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally))))) => q.1) from Easy.fst).compose e.mapping
  have hd : Easy (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => q.2.2.2) := by fun_prop
  have hp : Poly (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => (zipFair (false, ([] : Word)) (false, ([] : Word)) (q.2.1, q.1)).map (fun z => patchEntryTape ((() :: q.2.2.1.2.2.2.2.2.2.1.2.2.2.1), (z.1, z.2)))) := by
    have hentry : Poly (fun p : Tally × (Signed × Signed) => patchEntryTape ((() :: p.1), (p.2.1, p.2.2))) := by
      have e1 : Easy (fun p : Tally × (Signed × Signed) => ((() :: p.1), (p.2.1, p.2.2))) := by fun_prop
      exact (e1.compose patchEntryTape_easy).poly
    have hpush : Poly (polyPush (fun p : Tally × (Signed × Signed) => patchEntryTape ((() :: p.1), (p.2.1, p.2.2)))) :=
      Poly.push (a := ([] : Tally)) (b := ((false, ([] : Word)), (false, ([] : Word)))) (f := fun p : Tally × (Signed × Signed) => patchEntryTape ((() :: p.1), (p.2.1, p.2.2))) hentry
    have hpre : Easy (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => (q.2.2.1.2.2.2.2.2.2.1.2.2.2.1, zipFair (false, ([] : Word)) (false, ([] : Word)) (q.2.1, q.1))) := by
      have hz : Easy (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => zipFair (false, ([] : Word)) (false, ([] : Word)) (q.2.1, q.1)) := by
        have e1 : Easy (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => (q.2.1, q.1)) := by fun_prop
        exact e1.compose (easy_zip _ _)
      have hw2 : Easy (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => q.2.2.1.2.2.2.2.2.2.1.2.2.2.1) := by fun_prop
      exact hw2.pair hz
    have h := hpre.poly.compose hpush
    have heq : (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => (zipFair (false, ([] : Word)) (false, ([] : Word)) (q.2.1, q.1)).map (fun z => patchEntryTape ((() :: q.2.2.1.2.2.2.2.2.2.1.2.2.2.1), (z.1, z.2)))) = (fun q : List Signed × (List Signed × ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))) => polyPush (fun p : Tally × (Signed × Signed) => patchEntryTape ((() :: p.1), (p.2.1, p.2.2))) (q.2.2.1.2.2.2.2.2.2.1.2.2.2.1, zipFair (false, ([] : Word)) (false, ([] : Word)) (q.2.1, q.1))) := by
      funext q
      rfl
    rw [heq]
    exact h
  exact ((hw.poly.pair hp).pair hd.poly)

/-- Widening the plain bank by one zero bit is `Easy` (`widenOne`
append an atom), hence a bounded task. -/
theorem widenOne_easy : Easy widenOne := by
  unfold widenOne
  fun_prop

theorem plainWide_task {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    ∃ time room : Unit → ℕ, BoundedTask time room
      (fun _ => send (plainRectReadback i))
      (fun _ => send (plainRectReadbackWide i)) := by
  have hmap : Easy (fun p : List Signed => p.map widenOne) :=
    widenOne_easy.mapping
  have ht := BoundedTask.of_time (hmap.on (fun _ : Unit => plainRectReadback i))
  refine ⟨_, _, ht.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_⟩
  intro _
  rfl

/-! ## §4. The plain tape reframe -/

/-- The plain tape obtained from the weighted controls by replacing
the coefficient fields with unit ones.  The weighted controls are
`rectClockControls (rectStageSource i)`: entry header (same for
plain, since geometry/width agree) plus compact controls.  The
plain compact controls are `rectCompactEncode` at the plain source:
widths equal, coefficients `signedOne`, tables
`List.ofFn (fun _ => signedOne) = fill signedOne (tally shifts)`. -/
def plainTapeOf (w : RectClockControls) : RectClockControls :=
  (w.1, (((w.2.1.1.1, w.2.1.1.2.1, signedOne, signedOne, signedOne),
    w.2.1.2.1, w.2.1.2.2.1,
    fill signedOne w.1.2.2.2.2.1,
    fill signedOne w.1.2.2.2.2.2.1), w.2.2.1, w.2.2.2))

theorem plainTapeOf_easy : Easy plainTapeOf := by
  unfold plainTapeOf
  fun_prop

/-- The reframed weighted controls are exactly the plain controls:
`rectClockControls (plainRectStageSource i)`.  Entry header agrees
(`g` and `width` agree by `plainRectStageSource`); compact controls
agree by `rectCompactEncode` at the plain source (unit coefficients;
tables `List.ofFn (fun _ => signedOne) = replicate = fill`). -/
theorem plainTapeOf_rect {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) :
    plainTapeOf (rectClockControls (rectStageSource i)) =
      rectClockControls (plainRectStageSource i) := by
  have htabL : (List.ofFn (fun j : Fin (rectStageSource i).g.shifts =>
        signedOne)) =
      fill signedOne (tally (rectStageSource i).g.shifts) := by
    rw [fill_eq, tally_length]
    simp [List.ofFn_const]
  have htabR : (List.ofFn (fun j : Fin (rectStageSource i).g.clocks =>
        signedOne)) =
      fill signedOne (tally (rectStageSource i).g.clocks) := by
    rw [fill_eq, tally_length]
    simp [List.ofFn_const]
  unfold plainTapeOf rectClockControls rectFlatSourceTape rectCompactCycleControls
    rectSourceCycle rectCompactEncode
  have htrim : rectTrimHeader (rectStageSource i).g =
      rectTrimHeader (plainRectStageSource i).g := rfl
  have hg : (plainRectStageSource i).g = (rectStageSource i).g := rfl
  have hw : (plainRectStageSource i).width = (rectStageSource i).width := rfl
  have hcw : (plainRectStageSource i).coeffWidth = (rectStageSource i).coeffWidth := rfl
  simp only [hg, hw, hcw, htrim]
  have hL : (plainRectStageSource i).L = (fun _ => signedOne) := rfl
  have hV : (plainRectStageSource i).V = (fun _ => signedOne) := rfl
  have ha : (plainRectStageSource i).a = signedOne := rfl
  have hc : (plainRectStageSource i).c = signedOne := rfl
  have hq : (plainRectStageSource i).q = signedOne := rfl
  simp only [ha, hc, hq, hL, hV, htabL, htabR, tally_length]
  rfl

/-! ## §5. The composed stage -/

/-- The wide repaired bank: the inverse signed spectrum stages over
the reversed rect schedule applied to the assembled wide bank. -/
def rectRepairedBank {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) :
    List Grid.S :=
  runStages (signedSpectrumStage true) (rectSlotSchedule i).reverse
    (assembleSpectrumRepair (plainRectReadbackWide i, rectPatchesWide i))

/-- The repair input tree at the rect instance:
`repairInput (rectPlainSpectralRepairInputWide i hfrag)`. -/
def rectRepairTree {cutoff parameter : ℕ}
    (i : RectStageInput cutoff parameter) (hfrag : 0 < i.fragment) : Tree :=
  AdaptiveTape.InterchangeStreamingPredictor.repairInput
    (rectPlainSpectralRepairInputWide i hfrag)

set_option synthInstance.maxSize 4096 in
/-- **The full rectangular stage as ONE `BoundedTask`.**

Command: `run_packet` (production `packetFlat` → weighted readback,
controls parked by `BoundedTask.left`), plain-cycle reframe + run
(`rectFlatSource_bounded.on plainRectStageSource`), wide patch scan
+ widening, then `repair_task` (`generatedSpectrumRepair_bounded`).

Correctness is the second component: exactly
`rectRepair_decode_nonzero_wide_produced` under the explicit
hypotheses `hfrag`, `two`, `repairedDen` (the theorem's hypotheses
are instantiated pointwise, so the statement below is that
theorem's conclusion restated). -/
theorem rectStage_bounded_delivery {cutoff parameter : ℕ}
    {I : Type*} (inputs : I → RectStageInput cutoff parameter)
    (hfrag : ∀ i, 0 < (inputs i).fragment)
    {K : Type*} [Field K] (two : (2 : K) ≠ 0) (repairedDen : K) :
    (∃ time room : I → ℕ, BoundedTask time room
      (fun i => send (((tally (RectStageInput.prodPrefixes (inputs i)),
        tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
        tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
        RectStageInput.packetFlat (inputs i),
        rectClockControls (RectStageInput.rectTemplate (inputs i)))),
        AdaptiveTape.InterchangeStreamingPredictor.repairDim
          (rectSpectralDims (inputs i))))
      (fun i => send (rectRepairedBank (inputs i) (hfrag i)))) ∧
    (∀ i,
      decodeSignedSpectrum
          (rectRepairedBank (inputs i) (hfrag i))
          (2 ^ (rectSpectralDims (inputs i)).count * repairedDen)
        = applySwapList ((rectSlotSchedule (inputs i)).reverse.map
            (fun z => directSlotRoute z (rectSpectrumSeed (inputs i)).length))
            (decodeSignedSpectrum (rectSpectrumSeed (inputs i))
              (2 ^ (rectSpectralDims (inputs i)).count * repairedDen))
      ∧ decodeSignedSpectrum
          (assembleSpectrumRepair (plainRectReadbackWide (inputs i),
            rectPatchesWide (inputs i))) repairedDen
        = decodeSignedSpectrum (weightedRectReadback (inputs i)) repairedDen) := by
  -- Correctness component: pointwise `rectRepair_decode_nonzero_wide_produced`.
  have hcorr : ∀ i,
      decodeSignedSpectrum
          (rectRepairedBank (inputs i) (hfrag i))
          (2 ^ (rectSpectralDims (inputs i)).count * repairedDen)
        = applySwapList ((rectSlotSchedule (inputs i)).reverse.map
            (fun z => directSlotRoute z (rectSpectrumSeed (inputs i)).length))
            (decodeSignedSpectrum (rectSpectrumSeed (inputs i))
              (2 ^ (rectSpectralDims (inputs i)).count * repairedDen))
      ∧ decodeSignedSpectrum
          (assembleSpectrumRepair (plainRectReadbackWide (inputs i),
            rectPatchesWide (inputs i))) repairedDen
        = decodeSignedSpectrum (weightedRectReadback (inputs i)) repairedDen := by
    intro i
    have h := rectRepair_decode_nonzero_wide_produced two (inputs i) (hfrag i)
      repairedDen
    have hds : rectSlotSchedule (inputs i) =
        slotBlockSchedule (rectSpectralDims (inputs i)).pre
          (rectSpectralDims (inputs i)).width
          (rectSpectralDims (inputs i)).gap
          (rectSpectralDims (inputs i)).suffix
          (rectSpectralDims (inputs i)).count := rfl
    have hbank : rectRepairedBank (inputs i) (hfrag i) =
        runStages (signedSpectrumStage true)
          (slotBlockSchedule (rectSpectralDims (inputs i)).pre
            (rectSpectralDims (inputs i)).width
            (rectSpectralDims (inputs i)).gap
            (rectSpectralDims (inputs i)).suffix
            (rectSpectralDims (inputs i)).count).reverse
          (assembleSpectrumRepair
            (plainRectReadbackWide (inputs i), rectPatchesWide (inputs i))) := rfl
    rw [hbank, ← hds]
    obtain ⟨h1, h2⟩ := h
    exact ⟨h1, h2⟩
  refine ⟨?_, hcorr⟩
  -- BoundedTask component: stepwise composition.
  -- Tree-flow (all trees at index `i`, `P = PktTuple i`):
  --   send P
  --   --EasyDup--> fork (send ctlT) (fork (send P) (send P))
  --   --runP-----> fork (send ctlW) (fork (send weighted) (send P))   [ctlW = ctlT]
  --   --B'-------> fork (send P') (fork (send weighted) (send P))
  --   --C--------> fork (send plain) (fork (send weighted) (send P))
  --   --D--------> repairInput (plainWide i)   [BLOCKED below]
  --   --E--------> send (rectRepairedBank i)
  obtain ⟨tP, sP, hP⟩ := rectStageSource_run_packet_shape inputs
  have hctlEq : ∀ i, rectClockControls (rectStageSource (inputs i)) =
      rectClockControls (RectStageInput.rectTemplate (inputs i)) := fun i => rfl
  have hplainEasy : ∀ i, plainTapeOf (rectClockControls (rectStageSource (inputs i))) =
      rectClockControls (plainRectStageSource (inputs i)) := fun i => plainTapeOf_rect (inputs i)
  -- abbreviation for the packet tuple at `i` (only inside tactic proofs below)
  -- Step Pre0: Easy duplicate: `((P, dims)) ↦ (ctl, ((P, dims), (P, dims)))`
  -- where `ctl = P.2.2.2.2.2.2`
  have hEasyPre : Easy (fun q : ((Tally × Tally × Tally × Tally × Tally ×
        List Tally × RectClockControls) ×
        ((Tally × Tally) × (Tally × Tally × Tally))) =>
      (q.1.2.2.2.2.2.2, (q.1, q))) := by
    have h0 : Easy (fun q : ((Tally × Tally × Tally × Tally × Tally ×
        List Tally × RectClockControls) ×
        ((Tally × Tally) × (Tally × Tally × Tally))) => q.1.2.2.2.2.2.2) := by
      fun_prop
    exact h0.pair (Easy.fst.pair Easy.identity)
  have stepPre0 := BoundedTask.of_time (hEasyPre.on
    (fun i => ((tally (RectStageInput.prodPrefixes (inputs i)),
      tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
      tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
      tally ((inputs i).geometry.width * (inputs i).packet.1.w),
      tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
      RectStageInput.packetFlat (inputs i),
      rectClockControls (RectStageInput.rectTemplate (inputs i))),
      AdaptiveTape.InterchangeStreamingPredictor.repairDim
        (rectSpectralDims (inputs i)))))
  -- Step A: run_packet on the first P copy, ctlW parked left, second P parked right:
  --   ((hP.left (send P)).right (send ctlW))
  have stepA0 := hP.left (fun i =>
    send ((tally (RectStageInput.prodPrefixes (inputs i)),
      tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
      tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
      tally ((inputs i).geometry.width * (inputs i).packet.1.w),
      tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
      RectStageInput.packetFlat (inputs i),
      rectClockControls (RectStageInput.rectTemplate (inputs i))),
      AdaptiveTape.InterchangeStreamingPredictor.repairDim
        (rectSpectralDims (inputs i))))
  have stepA := stepA0.right (fun i =>
    send (rectClockControls (rectStageSource (inputs i))))
  have stepPreA := stepPre0.compose stepA

  -- Step B': Easy on value `(ctlW, (weighted, P)) ↦ (P', (weighted, P))`
  -- where `P'` is `P` with last component `plainTapeOf ctlW`.
  have hEasyB' : Easy (fun q : RectClockControls ×
        (List Signed ×
        ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) ×
        ((Tally × Tally) × (Tally × Tally × Tally)))) =>
      (((q.2.2.1.1, q.2.2.1.2.1, q.2.2.1.2.2.1, q.2.2.1.2.2.2.1, q.2.2.1.2.2.2.2.1,
        q.2.2.1.2.2.2.2.2.1, plainTapeOf q.1)), q.2)) := by
    have h1 : Easy (fun q : RectClockControls ×
        (List Signed ×
        ((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) ×
        ((Tally × Tally) × (Tally × Tally × Tally)))) =>
        plainTapeOf q.1) := Easy.fst.compose plainTapeOf_easy
    fun_prop
  have stepB'0 := BoundedTask.of_time (hEasyB'.on
    (fun i => (rectClockControls (rectStageSource (inputs i)),
      (weightedRectReadback (inputs i),
      ((tally (RectStageInput.prodPrefixes (inputs i)),
        tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
        tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
        RectStageInput.packetFlat (inputs i),
        rectClockControls (RectStageInput.rectTemplate (inputs i))),
        AdaptiveTape.InterchangeStreamingPredictor.repairDim
          (rectSpectralDims (inputs i)))))))
  have stepB' := stepB'0.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      show send (rectClockControls (rectStageSource (inputs i)),
          (weightedRectReadback (inputs i),
          ((
            tally (RectStageInput.prodPrefixes (inputs i)),
            tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
            tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
            tally ((inputs i).geometry.width * (inputs i).packet.1.w),
            tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
            RectStageInput.packetFlat (inputs i),
            rectClockControls (RectStageInput.rectTemplate (inputs i))),
            AdaptiveTape.InterchangeStreamingPredictor.repairDim
              (rectSpectralDims (inputs i))))) =
        (send (rectClockControls (rectStageSource (inputs i)))).fork
          ((send (weightedRectReadback (inputs i))).fork
          (send ((
            tally (RectStageInput.prodPrefixes (inputs i)),
            tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
            tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
            tally ((inputs i).geometry.width * (inputs i).packet.1.w),
            tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
            RectStageInput.packetFlat (inputs i),
            rectClockControls (RectStageInput.rectTemplate (inputs i))),
            AdaptiveTape.InterchangeStreamingPredictor.repairDim
              (rectSpectralDims (inputs i)))))
      exact (send_prod _).symm)
    (fun i => by
      have h1 := hplainEasy i
      show send (((
          tally (RectStageInput.prodPrefixes (inputs i)),
          tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
          tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
          tally ((inputs i).geometry.width * (inputs i).packet.1.w),
          tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
          RectStageInput.packetFlat (inputs i),
          plainTapeOf (rectClockControls (rectStageSource (inputs i)))),
        (weightedRectReadback (inputs i),
        ((
          tally (RectStageInput.prodPrefixes (inputs i)),
          tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
          tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
          tally ((inputs i).geometry.width * (inputs i).packet.1.w),
          tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
          RectStageInput.packetFlat (inputs i),
          rectClockControls (RectStageInput.rectTemplate (inputs i))),
          AdaptiveTape.InterchangeStreamingPredictor.repairDim
            (rectSpectralDims (inputs i)))))) =
        (send ((
          tally (RectStageInput.prodPrefixes (inputs i)),
          tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
          tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
          tally ((inputs i).geometry.width * (inputs i).packet.1.w),
          tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
          RectStageInput.packetFlat (inputs i),
          rectClockControls (plainRectStageSource (inputs i))))).fork
          ((send (weightedRectReadback (inputs i))).fork
          (send ((
            tally (RectStageInput.prodPrefixes (inputs i)),
            tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
            tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
            tally ((inputs i).geometry.width * (inputs i).packet.1.w),
            tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
            RectStageInput.packetFlat (inputs i),
            rectClockControls (RectStageInput.rectTemplate (inputs i))),
            AdaptiveTape.InterchangeStreamingPredictor.repairDim
              (rectSpectralDims (inputs i)))))
      rw [h1]
      exact send_prod _)

  -- Step C: plain cycle (`frontP`/`gatherP` copied from `run_packet`).
  have hgather_shape : ∀ i, 0 < (inputs i).geometry.stride * (inputs i).packet.1.w ∧
      0 < (RectStageInput.bankStrips (inputs i)).length ∧
      (inputs i).geometry.stride * (inputs i).packet.1.w ≤
        (inputs i).geometry.width * (inputs i).packet.1.w ∧
      (inputs i).geometry.width * (inputs i).packet.1.w ≤
        ((inputs i).geometry.batches * (inputs i).geometry.labels) *
          ((inputs i).geometry.stride * (inputs i).packet.1.w) ∧
      ((inputs i).geometry.batches * (inputs i).geometry.labels) *
          ((inputs i).geometry.stride * (inputs i).packet.1.w) ≤
        2 * ((inputs i).geometry.width * (inputs i).packet.1.w) ∧
      ∀ row ∈ RectStageInput.bankStrips (inputs i),
        row.length = (inputs i).geometry.width * (inputs i).packet.1.w := by
    intro i
    obtain ⟨hlab, hval⟩ := (inputs i).geometry_valid
    have hle : (inputs i).geometry.stride * (inputs i).packet.1.w ≤
        (inputs i).geometry.width * (inputs i).packet.1.w := by
      calc (inputs i).geometry.stride * (inputs i).packet.1.w ≤
            (inputs i).geometry.labels *
              ((inputs i).geometry.stride * (inputs i).packet.1.w) :=
            Nat.le_mul_of_pos_left _ hlab
        _ ≤ (inputs i).geometry.width * (inputs i).packet.1.w := hval.2.1
    have hw : (inputs i).geometry.width = 2 ^ (inputs i).fragment := rfl
    have hpos : 0 < (RectStageInput.bankStrips (inputs i)).length := by
      rw [RectStageInput.bankStrips_length]
      have h := RectStageInput.prodPrefixes_gt_one (inputs i); omega
    refine ⟨hval.1, hpos, hle, hval.2.2.1, hval.2.2.2,
      fun row hr => by rw [RectStageInput.bankStrips_row_length (inputs i) row hr, hw]⟩
  obtain ⟨_, _, frontP⟩ := rectSegmentRect_bounded
    (fun i => RectStageInput.prodPrefixes (inputs i))
    (fun i => 2 ^ (inputs i).fragment * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.batches * (inputs i).geometry.labels)
    (fun i => (inputs i).geometry.width * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.stride * (inputs i).packet.1.w)
    (fun i => RectStageInput.packetFlat (inputs i))
    (fun i => rectClockControls (plainRectStageSource (inputs i)))
    (fun i => by
      have h := RectStageInput.packetFlat_length_front (inputs i)
      rw [show (inputs i).geometry.width = 2 ^ (inputs i).fragment from rfl] at h
      rw [h]; ring)
  obtain ⟨_, _, gatherP⟩ := AdaptiveTape.PackedSignedClock.Stream.rectGatherClock_bounded
    (fun i => (inputs i).geometry.width * (inputs i).packet.1.w)
    (fun i => (inputs i).geometry.batches * (inputs i).geometry.labels)
    (fun i => (inputs i).geometry.stride * (inputs i).packet.1.w)
    (fun i => RectStageInput.bankStrips (inputs i))
    (fun i => RectStageInput.bankStrips (inputs i))
    (fun i => plainRectStageSource (inputs i))
    hgather_shape (fun _ => rfl)
    (fun i => RectStageInput.bankStrips_length (inputs i))
    (fun i r hr => RectStageInput.bankStrips_row_length (inputs i) r hr)
  have stepC0 := (frontP.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have hcc := rectClockControls_withNativeRows (plainRectStageSource (inputs i))
        (RectStageInput.bankStrips (inputs i))
        (RectStageInput.bankStrips_length (inputs i))
        (fun r hr => RectStageInput.bankStrips_row_length (inputs i) r hr)
      show send ((tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
          (((tally (RectStageInput.bankStrips (inputs i)).length,
              tally ((inputs i).geometry.width * (inputs i).packet.1.w)),
            (RectStageInput.bankStrips (inputs i)).flatten),
            (tally ((inputs i).geometry.stride * (inputs i).packet.1.w), ([] : Tally)),
            ([] : List (List Tally)))), rectClockControls (plainRectStageSource (inputs i))) = _
      rw [← hcc])).compose gatherP
  have stepC0L := stepC0.left (fun i =>
    (send (weightedRectReadback (inputs i))).fork
      (send ((tally (RectStageInput.prodPrefixes (inputs i)),
        tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
        tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
        tally ((inputs i).geometry.width * (inputs i).packet.1.w),
        tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
        RectStageInput.packetFlat (inputs i),
        rectClockControls (RectStageInput.rectTemplate (inputs i))),
        AdaptiveTape.InterchangeStreamingPredictor.repairDim
          (rectSpectralDims (inputs i)))))
  have stepC := stepC0L.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      have hsrc : rectWithNativeRows (plainRectStageSource (inputs i))
          (RectStageInput.bankStrips (inputs i))
          (RectStageInput.bankStrips_length (inputs i))
          (fun r hr => RectStageInput.bankStrips_row_length (inputs i) r hr) =
        plainRectStageSource (inputs i) := rfl
      show (send (rectFlatSourceReadback
          (rectWithNativeRows (plainRectStageSource (inputs i))
            (RectStageInput.bankStrips (inputs i))
            (RectStageInput.bankStrips_length (inputs i))
            (fun r hr => RectStageInput.bankStrips_row_length (inputs i) r hr)))).fork
        ((send (weightedRectReadback (inputs i))).fork
          (send ((tally (RectStageInput.prodPrefixes (inputs i)),
            tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
            tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
            tally ((inputs i).geometry.width * (inputs i).packet.1.w),
            tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
            RectStageInput.packetFlat (inputs i),
            rectClockControls (RectStageInput.rectTemplate (inputs i))),
            AdaptiveTape.InterchangeStreamingPredictor.repairDim
              (rectSpectralDims (inputs i))))) =
        (send (plainRectReadback (inputs i))).fork
          ((send (weightedRectReadback (inputs i))).fork
            (send ((tally (RectStageInput.prodPrefixes (inputs i)),
              tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
              tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
              tally ((inputs i).geometry.width * (inputs i).packet.1.w),
              tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
              RectStageInput.packetFlat (inputs i),
              rectClockControls (RectStageInput.rectTemplate (inputs i))),
              AdaptiveTape.InterchangeStreamingPredictor.repairDim
                (rectSpectralDims (inputs i)))))
      rw [hsrc]
      rfl)
  -- Step D: build the wide repair input tree from
  -- `(plain, (weighted, (P, dims)))` where `P` is the parked packet
  -- tuple.  The spectral dims tallies were carried in the input tuple
  -- all along; the scan width field is extracted from `P`'s controls
  -- (`widthTallyOf_template`).  The regroup
  -- `(plain, (weighted, (P, dims))) ↦ ((plainWide, patches), dims)`
  -- is `Poly` (`stepD_hPoly`), and its output is exactly
  -- `repairInput (rectPlainSpectralRepairInputWide i (hfrag i))`,
  -- ready to feed `repair_task` in step E.
  have hD1 : ∀ i, patchScan (rectStageSource (inputs i)).width.length
        (weightedRectReadback (inputs i), plainRectReadback (inputs i)) =
      rectPatchesWide (inputs i) := fun i => patchScan_rect (inputs i)
  have hDtask : ∃ tD sD : (List Signed × (List Signed × (((Tally × Tally × Tally × Tally × Tally × List Tally × RectClockControls) × ((Tally × Tally) × (Tally × Tally × Tally)))))) → ℕ, BoundedTask tD sD
      (fun q => send q)
      (fun q => send (((q.1.map (fun x => (x.1, x.2 ++ [false]))), (zipFair (false, ([] : Word)) (false, ([] : Word)) (q.2.1, q.1)).map (fun z => patchEntryTape ((() :: q.2.2.1.2.2.2.2.2.2.1.2.2.2.1), (z.1, z.2)))), q.2.2.2)) := by
    obtain ⟨_, ⟨eD, CD, boundD⟩, taskD⟩ := stepD_hPoly
    exact ⟨fun q => CD * (size q + 1) ^ eD, fun q => size q + CD * (size q + 1) ^ eD,
      BoundedTask.of_time (taskD.mono boundD)⟩
  obtain ⟨tD, sD, hDtask⟩ := hDtask
  have stepD0 := hDtask.on
    (fun i => (plainRectReadback (inputs i),
      (weightedRectReadback (inputs i),
        ((tally (RectStageInput.prodPrefixes (inputs i)),
          tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
          tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
          tally ((inputs i).geometry.width * (inputs i).packet.1.w),
          tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
          RectStageInput.packetFlat (inputs i),
          rectClockControls (RectStageInput.rectTemplate (inputs i))),
          AdaptiveTape.InterchangeStreamingPredictor.repairDim
            (rectSpectralDims (inputs i))))))
  have stepD := stepD0.conform (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      show send (plainRectReadback (inputs i),
          (weightedRectReadback (inputs i),
            ((tally (RectStageInput.prodPrefixes (inputs i)),
              tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
              tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
              tally ((inputs i).geometry.width * (inputs i).packet.1.w),
              tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
              RectStageInput.packetFlat (inputs i),
              rectClockControls (RectStageInput.rectTemplate (inputs i))),
              AdaptiveTape.InterchangeStreamingPredictor.repairDim
                (rectSpectralDims (inputs i))))) =
        (send (plainRectReadback (inputs i))).fork
          ((send (weightedRectReadback (inputs i))).fork
            (send ((tally (RectStageInput.prodPrefixes (inputs i)),
              tally (2 ^ (inputs i).fragment * (inputs i).packet.1.w),
              tally ((inputs i).geometry.batches * (inputs i).geometry.labels),
              tally ((inputs i).geometry.width * (inputs i).packet.1.w),
              tally ((inputs i).geometry.stride * (inputs i).packet.1.w),
              RectStageInput.packetFlat (inputs i),
              rectClockControls (RectStageInput.rectTemplate (inputs i))),
              AdaptiveTape.InterchangeStreamingPredictor.repairDim
                (rectSpectralDims (inputs i)))))
      exact (send_prod _).symm)
    (fun i => by
      show send (((plainRectReadback (inputs i)).map
            (fun x => (x.1, x.2 ++ [false])),
          (zipFair (false, ([] : Word)) (false, ([] : Word))
            (weightedRectReadback (inputs i), plainRectReadback (inputs i))).map
            (fun z => patchEntryTape ((() ::
              (rectClockControls (RectStageInput.rectTemplate (inputs i))).1.2.2.2.1),
              (z.1, z.2)))),
          AdaptiveTape.InterchangeStreamingPredictor.repairDim
            (rectSpectralDims (inputs i))) =
        AdaptiveTape.InterchangeStreamingPredictor.repairInput
          (rectPlainSpectralRepairInputWide (inputs i) (hfrag i))
      have hwid := widthTallyOf_template (inputs i)
      have hscan : (zipFair (false, ([] : Word)) (false, ([] : Word))
            (weightedRectReadback (inputs i), plainRectReadback (inputs i))).map
            (fun z => patchEntryTape ((() ::
              (rectClockControls (RectStageInput.rectTemplate (inputs i))).1.2.2.2.1),
              (z.1, z.2))) =
          rectPatchesWide (inputs i) := by
        rw [hwid]
        have h1 := hD1 i
        unfold patchScan at h1
        exact h1
      have hwide : (plainRectReadback (inputs i)).map
            (fun x => (x.1, x.2 ++ [false])) =
          plainRectReadbackWide (inputs i) := rfl
      unfold AdaptiveTape.InterchangeStreamingPredictor.repairInput
        rectPlainSpectralRepairInputWide
      rw [hscan, hwide])
  -- Step E: spectral repair on the wide repair input.
  have stepE0 := AdaptiveTape.InterchangeStreamingPredictor.repair_task.on
    (fun i => rectPlainSpectralRepairInputWide (inputs i) (hfrag i))
  have stepE := stepE0.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => by
      show AdaptiveTape.InterchangeStreamingPredictor.repairOutput
          (rectPlainSpectralRepairInputWide (inputs i) (hfrag i)) =
        send (rectRepairedBank (inputs i) (hfrag i))
      unfold AdaptiveTape.InterchangeStreamingPredictor.repairOutput
        AdaptiveTape.InterchangeStreamingPredictor.repairForward
        AdaptiveTape.InterchangeStreamingPredictor.repairBank
        rectPlainSpectralRepairInputWide rectRepairedBank rectSlotSchedule
      rfl)
  exact ⟨_, _, ((((stepPreA.compose stepB').compose stepC).compose stepD).compose stepE)⟩

end
end AdaptiveTape.PackedSignedClock.Stream.Slot.Rect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
