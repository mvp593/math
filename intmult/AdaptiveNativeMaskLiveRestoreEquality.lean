/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMaskLiveRestoreChain
import AdaptiveInterchangeSlotPrep

/-!
# The main-restore read is a `SwappedOn` at the frame's own mask, and the transport that closes it

`AdaptiveNativeMaskLiveRestoreChain` proved that the band followed by the slot-sized residual chain
has the main-restore mask (`bandResidual_mask`) and realises it on the packets
(`swapped_band_residual`), at the frame's own `fragment`/`reserve`/slot-width geometry.  The open
step was the *other* side: `mainRestored` is a read of the slot-view child at the pinned main-slot
permutation, and the in-tree transport `Slice.restore_swapped` (inside
`interchangeSlotView_restore` / `interchangeSlotView_main`) already turns that child-level read into a
parent-level `SwappedOn` with **the very same mask**.

This module supplies the remaining address-level ingredients and pins the untouched regions:

## 1. `AddressSwap` determines the partner address

`AddressSwap_partner_unique`: for a fixed target address `y` and fixed source `p`, an `AddressSwap`
has at most one partner `x` — the digit relations determine both blocks of `x` from `y` and the mask
(`prefixKey`/`gapKey`/`suffixKey` are `HEq`s).  This is the rigidity used below; nothing here claims
that two masks with different values force different outputs.

## 2. Rigidity of `SwappedOn`

`address_unique_of_digits`: the four digit families alone determine the partner address (the
surrounding `Packet` structures never enter — only their `P`,`G`,`B`,`n`), and
`AddressSwap_partner_unique` is the packaged form.  `bits_of_swappedOn`: two targets of the
**same** source at the **same** mask and the same descriptor (`P`,`G`,`B`,`n`) have the same
`bits`, i.e. `HEq` — a genuine `Eq` is not available because the two targets' descriptors are only
propositionally equal, so the comparison is transported along them.

## 3. `mainRestored` *is* the main-restore mask swap

`mainRestored_swapped`: the frame's `mainRestored parameter p fragment reserve fits` satisfies
`SwappedOn (restoreMask fragment reserve width main) p` at the frame's own `main`/`width`
(`main = interchangeArity parameter p.n`, `width = slotWidth p.n fragment reserve main`) — the *same*
mask as `swapped_band_residual`.  This is the parent-level transport taken from the in-tree
`interchangeSlotView_main` (via `Slice.restore_swapped`).

`bandResidual_bits_eq`: consequently the composed band+residual schedule returns **exactly** the
`mainRestored` records, word for word, at the frame's own geometry (`HEq` of the `bits` fields, i.e.
payload equality up to the descriptor transport).  The two masks agreeing was `bandResidual_mask`;
this is the record-level statement it was missing.

## 4. What the composed schedule touches: front, both reserves, edge

`restoreMask_front` (`j < fragment + reserve*width`, i.e. the fragment prefix and the first reserve
block), `restoreMask_tail` (`fragment + (reserve+main)*width ≤ j`, i.e. the second reserve block, the
edge schedule region and everything after), and their composed-schedule forms
`composed_untouched_front`/`composed_untouched_tail`.  So the front, both reserve strips and the
edge/tail are untouched by the band+residual restore exactly as by `mainRestored`.

## 5. Contraction of the slot bank

`slot_count_contraction`: `main * slotWidth ≤ n - fragment` — the `main` active slots fit the bank,
which is the contraction the recursive path needs (no `swapBounded`-style fixed cutoff).
-/

namespace AdaptiveTape.InterchangeNativeMaskLiveRestoreEquality

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.Interchange
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeNativeMaskLiveRestorePerm
open AdaptiveTape.InterchangeNativeMaskLiveRestoreContract

/-! ## 1. The partner address is determined by the mask -/

/-- **The digit relations alone determine the partner.**  The digit families express the partner's
two blocks through the fixed target's, so they force the partner; the surrounding `Packet` structures
never enter, which is what lets the lemma be used across structures whose `bits`/proof fields differ.
The three spectator keys are `HEq`-transported separately. -/
theorem address_unique_of_digits {p q : Packet} {μ : ℕ → Bool}
    {y : PacketAddress p} {x₁ x₂ : PacketAddress q}
    (d₁L : ∀ j, (Adic.most x₁.2.1)[j]? =
      if μ j = true then (Adic.most y.2.2.2.1)[j]? else (Adic.most y.2.1)[j]?)
    (d₁R : ∀ j, (Adic.most x₁.2.2.2.1)[j]? =
      if μ j = true then (Adic.most y.2.1)[j]? else (Adic.most y.2.2.2.1)[j]?)
    (d₂L : ∀ j, (Adic.most x₂.2.1)[j]? =
      if μ j = true then (Adic.most y.2.2.2.1)[j]? else (Adic.most y.2.1)[j]?)
    (d₂R : ∀ j, (Adic.most x₂.2.2.2.1)[j]? =
      if μ j = true then (Adic.most y.2.1)[j]? else (Adic.most y.2.2.2.1)[j]?)
    (hp : HEq x₁.1 x₂.1) (hg : HEq x₁.2.2.1 x₂.2.2.1) (hs : HEq x₁.2.2.2.2 x₂.2.2.2.2) :
    x₁ = x₂ := by
  have hL : x₁.2.1 = x₂.2.1 := by
    apply Adic.distinct 2 q.n
    apply List.ext_getElem?
    intro j
    by_cases hj : j < q.n
    · exact (d₁L j).trans (d₂L j).symm
    · rw [List.getElem?_eq_none (by simpa only [Adic.length] using Nat.le_of_not_gt hj),
        List.getElem?_eq_none (by simpa only [Adic.length] using Nat.le_of_not_gt hj)]
  have hR : x₁.2.2.2.1 = x₂.2.2.2.1 := by
    apply Adic.distinct 2 q.n
    apply List.ext_getElem?
    intro j
    by_cases hj : j < q.n
    · exact (d₁R j).trans (d₂R j).symm
    · rw [List.getElem?_eq_none (by simpa only [Adic.length] using Nat.le_of_not_gt hj),
        List.getElem?_eq_none (by simpa only [Adic.length] using Nat.le_of_not_gt hj)]
  have hpre : x₁.1 = x₂.1 := eq_of_heq hp
  have hgap : x₁.2.2.1 = x₂.2.2.1 := eq_of_heq hg
  have hsuf : x₁.2.2.2.2 = x₂.2.2.2.2 := eq_of_heq hs
  exact Prod.ext hpre (Prod.ext hL (Prod.ext hgap (Prod.ext hR hsuf)))

/-- **`AddressSwap` determines its partner.**  For a fixed target `y` and source `p`, the digit
relations determine both blocks of `x`, and the three keys are `HEq`-determined. -/
theorem AddressSwap_partner_unique {p q : Packet} {μ : ℕ → Bool}
    {y : PacketAddress p} {x₁ x₂ : PacketAddress q}
    (h₁ : AddressSwap (p := p) (q := q) μ y x₁) (h₂ : AddressSwap (p := p) (q := q) μ y x₂) :
    x₁ = x₂ :=
  address_unique_of_digits (fun j => h₁.leftDigit j) (fun j => h₁.rightDigit j)
    (fun j => h₂.leftDigit j) (fun j => h₂.rightDigit j)
    (h₁.prefixKey.trans h₂.prefixKey.symm) (h₁.gapKey.trans h₂.gapKey.symm)
    (h₁.suffixKey.trans h₂.suffixKey.symm)

/-- **`mainRestored` realises the main-restore mask at the frame's own geometry.**  The mask
`restoreMask fragment reserve width main` is the same predicate as the band+residual composition's
mask (`bandResidual_mask`), so the two reads of the bank carry the same swap. -/
theorem mainRestored_swapped (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    let main := AdaptiveTape.interchangeArity parameter p.n
    let width := AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve main
    SwappedOn (restoreMask fragment reserve width main) p
      (AdaptiveTape.InterchangeFrameExec.mainRestored parameter p fragment reserve fits) := by
  intro main width
  have h := (AdaptiveTape.InterchangeSlotPrep.interchangeSlotView_main parameter p fragment reserve
    fits).2.2
  exact h

/-! ## 3. Front, both reserves, and the edge are untouched -/

/-- The fragment prefix and the first reserve block are outside the main-restore mask. -/
theorem restoreMask_front (fragment reserve width main j : ℕ)
    (hj : j < fragment + reserve * width) :
    restoreMask fragment reserve width main j = false := by
  rw [restoreMask, decide_eq_false_iff_not]
  omega

/-- The second reserve block, the edge region and the tail are outside the main-restore mask. -/
theorem restoreMask_tail (fragment reserve width main j : ℕ)
    (hj : fragment + (reserve + main) * width ≤ j) :
    restoreMask fragment reserve width main j = false := by
  rw [restoreMask, decide_eq_false_iff_not]
  omega

/-- The composed band+residual schedule leaves the fragment prefix and the first reserve block
untouched as well. -/
theorem composed_untouched_front {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main)
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) {j : ℕ}
    (hj : j < fragment + reserve * width) :
    Cut.digitMask
      (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8 ++
        residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
          (main := main) fit h8) j = false := by
  exact (bandResidual_mask fit h8 hfit8 j).trans (restoreMask_front fragment reserve width main j hj)

/-- The composed schedule leaves the second reserve block and everything past the bank untouched. -/
theorem composed_untouched_tail {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main)
    (hfit8 : fragment + (reserve + 8 + reserve) * width ≤ n) {j : ℕ}
    (hj : fragment + (reserve + main) * width ≤ j) :
    Cut.digitMask
      (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8 width hfit8 ++
        residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
          (main := main) fit h8) j = false := by
  exact (bandResidual_mask fit h8 hfit8 j).trans (restoreMask_tail fragment reserve width main j hj)

/-! ## 4. Contraction of the slot bank -/

/-- **The `main` active slots fit the bank**: `main * slotWidth ≤ n - fragment`.  This is the
contraction the recursive path uses (no fixed-cutoff leaf). -/
theorem slot_count_contraction {n fragment reserve main : ℕ} :
    main * AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main ≤ n - fragment := by
  have hdiv : AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main
      * (reserve + main + reserve) ≤ n - fragment :=
    Nat.div_mul_le_self (n - fragment) (reserve + main + reserve)
  have hmono : main * AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main
      ≤ AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main
        * (reserve + main + reserve) := by
    calc main * AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main
        = AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main * main :=
          Nat.mul_comm _ _
      _ ≤ AdaptiveTape.InterchangeFrameExec.slotWidth n fragment reserve main
            * (reserve + main + reserve) := Nat.mul_le_mul_left _ (by omega)
  exact hmono.trans hdiv


/-! ## 2. Rigidity: the mask and the descriptor determine the restored bits -/

/-- **`SwappedOn` is rigid in the target.**  Two targets of the same source at the same mask and
with the same descriptor read the same records: at every address the partner on the source is
uniquely determined (`AddressSwap_partner_unique`). -/
theorem bits_of_swappedOn {p q r : Packet} {μ : ℕ → Bool}
    (hP : q.P = r.P) (hG : q.G = r.G) (hB : q.B = r.B) (hN : q.n = r.n)
    (hq : SwappedOn μ p q) (hr : SwappedOn μ p r) : HEq q.bits r.bits := by
  obtain ⟨qP, qG, qB, qn, qw, qadm, qbits, qew⟩ := q
  obtain ⟨rP, rG, rB, rn, rw, radm, rbits, rew⟩ := r
  simp only at hP hG hB hN
  subst hP
  subst hG
  subst hB
  subst hN
  refine heq_of_eq (funext fun y => ?_)
  obtain ⟨x₁, h₁, s₁⟩ := hq y
  obtain ⟨x₂, h₂, s₂⟩ := hr y
  have key : x₁ = x₂ := address_unique_of_digits (fun j => s₁.leftDigit j)
    (fun j => s₁.rightDigit j) (fun j => s₂.leftDigit j) (fun j => s₂.rightDigit j)
    (s₁.prefixKey.trans s₂.prefixKey.symm) (s₁.gapKey.trans s₂.gapKey.symm)
    (s₁.suffixKey.trans s₂.suffixKey.symm)
  rw [h₁, h₂, key]

/-! ## 5. Payload equality with the frame's `mainRestored` -/

/-- **The composed band+residual schedule returns exactly the `mainRestored` records, word for
word.**  Same parent bank, same mask (`bandResidual_mask` + `mainRestored_swapped`), same descriptor
(`schedule_result_geometry`, `mainRestored_geometry`); rigidity gives the bits. -/
theorem bandResidual_bits_eq (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n)
    (h8 : 8 ≤ AdaptiveTape.interchangeArity parameter p.n)
    (fit : fragment + (reserve + AdaptiveTape.interchangeArity parameter p.n + reserve) *
        AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve
          (AdaptiveTape.interchangeArity parameter p.n) ≤ p.n)
    (hfit8 : fragment + (reserve + 8 + reserve) *
        AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve
          (AdaptiveTape.interchangeArity parameter p.n) ≤ p.n) :
    (Cut.schedule p
      (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8
          (AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve
            (AdaptiveTape.interchangeArity parameter p.n)) hfit8 ++
        residualRun (n := p.n) (fragment := fragment) (reserve := reserve)
          (width := AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve
            (AdaptiveTape.interchangeArity parameter p.n))
          (main := AdaptiveTape.interchangeArity parameter p.n) fit h8)).2.bits
      ≍ (AdaptiveTape.InterchangeFrameExec.mainRestored parameter p fragment reserve fits).bits := by
  have hband := swapped_band_residual (p := p) (fragment := fragment) (reserve := reserve)
    (width := AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve
      (AdaptiveTape.interchangeArity parameter p.n))
    (main := AdaptiveTape.interchangeArity parameter p.n) fit h8 hfit8
  have hmain := mainRestored_swapped parameter p fragment reserve fits
  have hgeom := Cut.schedule_result_geometry p
    (AdaptiveTape.InterchangeNativeMaskLiveStarFrame.bandCuts fragment reserve 8
        (AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve
          (AdaptiveTape.interchangeArity parameter p.n)) hfit8 ++
      residualRun (n := p.n) (fragment := fragment) (reserve := reserve)
        (width := AdaptiveTape.InterchangeFrameExec.slotWidth p.n fragment reserve
          (AdaptiveTape.interchangeArity parameter p.n))
        (main := AdaptiveTape.interchangeArity parameter p.n) fit h8)
  have hmg := AdaptiveTape.InterchangeFrameExec.mainRestored_geometry parameter p fragment reserve fits
  exact bits_of_swappedOn (hP := hgeom.2.1.trans hmg.2.1.symm)
    (hG := hgeom.2.2.1.trans hmg.2.2.1.symm) (hB := hgeom.2.2.2.trans hmg.2.2.2.symm)
    (hN := hgeom.1.trans hmg.1.symm) hband hmain

/-! ## 6. The contracted price of the residual chain -/

/-- **Every residual cut is a slot cut of the frame's own width.** -/
theorem residualRun_cut_width {n fragment reserve width main : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) {c : Cut n}
    (hc : c ∈ residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
      (main := main) fit h8) :
    c.width = width := by
  have hmem : c ∈ slotRun fragment (reserve + 8) width (main - 8) _ := hc
  rw [slotRun, List.mem_map] at hmem
  obtain ⟨k, -, hkc⟩ := hmem
  subst hkc
  rfl

/-- **The residual chain is priced at one slot, not at the whole residue.**  Every child of the
`main - 8`-slot residual chain has child arity exactly the frame's `width`, so a single fixed cutoff
`K ≥ width` covers the entire chain.  The strictly stronger `(main - 8) * width ≤ K` that the one
big residual cut would need (`residual_cutoff_needs_two_mul`) is *not* the price of the chain. -/
theorem residualRun_slot_cutoff {n fragment reserve width main K : ℕ}
    (fit : fragment + (reserve + main + reserve) * width ≤ n) (h8 : 8 ≤ main) (hK : width ≤ K)
    {c : Cut n}
    (hc : c ∈ residualRun (n := n) (fragment := fragment) (reserve := reserve) (width := width)
      (main := main) fit h8) (p : Packet) (h : p.n = n) :
    (c.request p h).width ≤ K := by
  rw [cut_request_width, residualRun_cut_width fit h8 hc]
  exact hK

end AdaptiveTape.InterchangeNativeMaskLiveRestoreEquality
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
