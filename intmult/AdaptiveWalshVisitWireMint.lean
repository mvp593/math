/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitRoleInput
import AdaptiveWalshVisitHeaderFactors
import AdaptiveWalshVisitFunding

set_option maxHeartbeats 8000000

/-! # Wire-to-factors and wire-to-serial-instructions minting

From the actual parent header wire `Header.wire (A p.k) p.s` alone
(no predecoded factors supplied), mint `p.factors` and then the serial
check instructions, at clocks polynomial in `compactBound p.k`.

* `wireMint_factors`: `parentHeaderFactors_bounded` produces
  `(tally (A k), tally (W k), wire, tally k)`; three nested
  `BoundedTask.right` applications (spectators the wire, `tally (W k)`,
  `tally (A k)`) of `roleInput_tally_bounded` replace `tally k` by
  `roleInput k`, giving exactly `send p.factors`.  Clocks are
  renormalised into `C * (compactBound p.k + 1)^d` using
  `wire_size_le` (wire `≤ compactBound k`) and `factors_size_le`
  (`size p.factors ≤ 2 * compactBound k`, funding in
  `AdaptiveWalshVisitFunding`'s `compactBound`).

* `wireMint_serialInstructions`: composing with `Parent.serialHeaders`
  (factors → `(p.serialChecks src).map p.ins`) and renormalising the
  `size p.factors` clock by `factors_size_le`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape
open AdaptiveTape.WalshWireBatchInput
open WalshGeneratedPhysical

/-- Canonical parent index: component width and the record-count bound
that makes `factors_size_le` (hence the `compactBound` funding) available. -/
abbrev MintIdx := {p : Parent //
  p.s.w = FixedPoint.componentBits p.k ∧
  PhysicalWalshNode.count (A p.k) p.s ≤ 2 ^ (2 * p.k)}

private theorem mintIdx_hw (i : MintIdx) :
    i.1.s.w = FixedPoint.componentBits i.1.k := i.2.1

private theorem mintIdx_hcnt (i : MintIdx) :
    PhysicalWalshNode.count (A i.1.k) i.1.s ≤ 2 ^ (2 * i.1.k) := i.2.2

/-- `size (Header.wire (A p.k) p.s) ≤ compactBound p.k`, via the
`Header.scale_le_of_count` computation of `wire_size_le` at a site over
`i.1` (any visit, e.g. `physicalCore i.1.k` head is unnecessary: use the
scale bound directly). -/
private theorem mint_wire_size_compact (i : MintIdx) :
    size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) ≤ compactBound i.1.k := by
  have h := PhysicalWalshNode.Header.scale_le_of_count (A_ge_two i.1.k) i.1.s
    (mintIdx_hcnt i)
  have hcb : FixedPoint.componentBits i.1.k = 96 * i.1.k + 4 := rfl
  simp only [PhysicalWalshNode.Header.scale] at h
  unfold compactBound
  have hpos : 0 < (i.1.k + 1) ^ 112 := by positivity
  omega

/-- `size p.factors ≤ 2 * compactBound p.k`: `factors_size_le`. -/
private theorem mint_factors_size_compact (i : MintIdx) :
    size i.1.factors ≤ 2 * compactBound i.1.k :=
  factors_size_le i.1 (mintIdx_hw i) (mintIdx_hcnt i)

/-- Each spectator count parked by the nested `.right`s is at most
`size p.factors` (a component of the tuple), hence `≤ 2 * compactBound k`. -/
private theorem mint_spectator_le (i : MintIdx) :
    (send (tally (A i.1.k))).count ≤ 2 * compactBound i.1.k ∧
    (send (tally (W i.1.k))).count ≤ 2 * compactBound i.1.k ∧
    (send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s)).count ≤
      2 * compactBound i.1.k := by
  have hf := mint_factors_size_compact i
  have hA : size (tally (A i.1.k)) ≤ size i.1.factors := by
    show size (tally (A i.1.k)) ≤
      size (tally (A i.1.k), tally (W i.1.k),
        PhysicalWalshNode.Header.wire (A i.1.k) i.1.s, roleInput i.1.k)
    simp only [size_prod]
    omega
  have hW : size (tally (W i.1.k)) ≤ size i.1.factors := by
    show size (tally (W i.1.k)) ≤
      size (tally (A i.1.k), tally (W i.1.k),
        PhysicalWalshNode.Header.wire (A i.1.k) i.1.s, roleInput i.1.k)
    simp only [size_prod]
    omega
  have hw : size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) ≤
      size i.1.factors := by
    show size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) ≤
      size (tally (A i.1.k), tally (W i.1.k),
        PhysicalWalshNode.Header.wire (A i.1.k) i.1.s, roleInput i.1.k)
    simp only [size_prod]
    omega
  exact ⟨hA.trans hf, hW.trans hf, hw.trans hf⟩

/-- **Wire → factors at `C * (compactBound p.k + 1)^d`.** From
`send (Header.wire (A p.k) p.s)` alone to `send p.factors`. -/
theorem wireMint_factors :
    ∃ d C : ℕ,
      Space.BoundedTask
        (fun i : MintIdx => C * (compactBound i.1.k + 1) ^ d)
        (fun i : MintIdx => C * (compactBound i.1.k + 1) ^ d)
        (fun i => send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s))
        (fun i => send i.1.factors) := by
  obtain ⟨d₁, C₁, hF⟩ := parentHeaderFactors_bounded
  obtain ⟨d₂, C₂, hR⟩ := roleInput_tally_bounded
  -- Header factors reindexed to `MintIdx`.
  have hF1 := hF.on (fun i : MintIdx =>
    (⟨i.1, mintIdx_hw i⟩ : {p : Parent // p.s.w = FixedPoint.componentBits p.k}))
  -- Role-input task reindexed to `MintIdx` at width `k`.
  have hR1 := hR.on (fun i : MintIdx => i.1.k)
  -- Three nested `.right`s transform only the last field `tally k`.
  have hRc := hR1.right
    (fun i : MintIdx => send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s))
  have hRb := hRc.right (fun i : MintIdx => send (tally (W i.1.k)))
  have hRa := hRb.right (fun i : MintIdx => send (tally (A i.1.k)))
  -- Conform the header-factors output to the fork form consumed by `hRa`.
  -- NOTE: `wire` here is `Header.Wire`, a nested tuple type, so `send wire`
  -- is definitionaly the fork of its components; the goal reduces by `rfl`.
  have hF2 : Space.BoundedTask
      (fun i : MintIdx => C₁ * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁)
      (fun i : MintIdx => C₁ * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁)
      (fun i => send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s))
      (fun i => (send (tally (A i.1.k))).fork ((send (tally (W i.1.k))).fork
        ((send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s)).fork (send (tally i.1.k))))) :=
    hF1.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  have hComp := hF2.compose hRa
  -- Conform the composed output to `send p.factors`.
  have hComp' : Space.BoundedTask
      (fun i : MintIdx => C₁ * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁ +
        ((send (tally (A i.1.k))).count + ((send (tally (W i.1.k))).count +
          ((send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s)).count + C₂ * (i.1.k + 1) ^ d₂))))
      (fun i : MintIdx => max
        (C₁ * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁)
        (C₂ * (i.1.k + 1) ^ d₂ + (send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s)).count +
          (send (tally (W i.1.k))).count + (send (tally (A i.1.k))).count))
      (fun i => send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s))
      (fun i => send i.1.factors) :=
    hComp.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl)
  -- Renormalise clocks to `C * (compactBound k + 1)^d`.
  refine ⟨max d₁ d₂ + 1, C₁ + C₂ + 8, hComp'.mono (fun i => ?_) (fun i => ?_)⟩
  · -- time bound
    have hwire := mint_wire_size_compact i
    have hk1 : i.1.k + 1 ≤ compactBound i.1.k + 1 := by
      unfold compactBound; omega
    obtain ⟨hA, hW, hw⟩ := mint_spectator_le i
    have hbase : 1 ≤ compactBound i.1.k + 1 := Nat.le_add_left 1 _
    have hpow1 : (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁ ≤
        (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      (Nat.pow_le_pow_left (by omega) d₁).trans
        (Nat.pow_le_pow_right hbase (by omega))
    have hpow2 : (i.1.k + 1) ^ d₂ ≤ (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      (Nat.pow_le_pow_left hk1 d₂).trans
        (Nat.pow_le_pow_right hbase (by omega))
    have hpow3 : compactBound i.1.k + 1 ≤
        (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) := by
      conv_lhs => rw [← pow_one (compactBound i.1.k + 1)]
      exact Nat.pow_le_pow_right hbase (by omega)
    have e1 : C₁ * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁ ≤
        C₁ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      Nat.mul_le_mul_left C₁ hpow1
    have e2 : C₂ * (i.1.k + 1) ^ d₂ ≤
        C₂ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      Nat.mul_le_mul_left C₂ hpow2
    have e3 : (2 * compactBound i.1.k) ≤
        2 * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) := by
      have : 2 * compactBound i.1.k ≤ 2 * (compactBound i.1.k + 1) := by omega
      exact this.trans (Nat.mul_le_mul_left 2 hpow3)
    have e4 : (C₁ + C₂ + 8) * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) =
        C₁ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) +
          C₂ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) +
          8 * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) := by ring
    rw [e4]
    omega
  · -- space bound
    have hwire := mint_wire_size_compact i
    have hk1 : i.1.k + 1 ≤ compactBound i.1.k + 1 := by
      unfold compactBound; omega
    obtain ⟨hA, hW, hw⟩ := mint_spectator_le i
    have hbase : 1 ≤ compactBound i.1.k + 1 := Nat.le_add_left 1 _
    have hpow1 : (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁ ≤
        (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      (Nat.pow_le_pow_left (by omega) d₁).trans
        (Nat.pow_le_pow_right hbase (by omega))
    have hpow2 : (i.1.k + 1) ^ d₂ ≤ (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      (Nat.pow_le_pow_left hk1 d₂).trans
        (Nat.pow_le_pow_right hbase (by omega))
    have hpow3 : compactBound i.1.k + 1 ≤
        (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) := by
      conv_lhs => rw [← pow_one (compactBound i.1.k + 1)]
      exact Nat.pow_le_pow_right hbase (by omega)
    have e1 : C₁ * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁ ≤
        C₁ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      Nat.mul_le_mul_left C₁ hpow1
    have e2 : C₂ * (i.1.k + 1) ^ d₂ ≤
        C₂ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) :=
      Nat.mul_le_mul_left C₂ hpow2
    have e3 : (2 * compactBound i.1.k) ≤
        2 * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) := by
      have : 2 * compactBound i.1.k ≤ 2 * (compactBound i.1.k + 1) := by omega
      exact this.trans (Nat.mul_le_mul_left 2 hpow3)
    have e4 : (C₁ + C₂ + 8) * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) =
        C₁ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) +
          C₂ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) +
          8 * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) := by ring
    have hmax : max (C₁ * (size (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s) + 1) ^ d₁)
        (C₂ * (i.1.k + 1) ^ d₂ + (send (PhysicalWalshNode.Header.wire (A i.1.k) i.1.s)).count +
          (send (tally (W i.1.k))).count + (send (tally (A i.1.k))).count) ≤
        C₁ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) +
          C₂ * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) +
          6 * (compactBound i.1.k + 1) ^ (max d₁ d₂ + 1) := by
      apply max_le
      · omega
      · omega
    rw [e4]
    omega

/-- **Wire → serial check instructions at `C * (compactBound p.k + 1)^d`.**
From `send (Header.wire (A p.k) p.s)` alone to
`send ((p.serialChecks src).map p.ins)`, composing `wireMint_factors`
with `Parent.serialHeaders` and renormalising by `factors_size_le`. -/
theorem wireMint_serialInstructions :
    ∃ d C : ℕ,
      Space.BoundedTask
        (fun i : MintIdx × CoreSource => C * (compactBound i.1.1.k + 1) ^ d)
        (fun i : MintIdx × CoreSource => C * (compactBound i.1.1.k + 1) ^ d)
        (fun i => send (PhysicalWalshNode.Header.wire (A i.1.1.k) i.1.1.s))
        (fun i => send ((i.1.1.serialChecks i.2).map i.1.1.ins)) := by
  obtain ⟨d₀, C₀, hMint⟩ := wireMint_factors
  obtain ⟨d₁, C₁, hSer⟩ := Parent.serialHeaders
  -- Mint task reindexed along `Prod.fst`.
  have hMint' := hMint.on (fun i : MintIdx × CoreSource => i.1)
  -- Serial-headers task reindexed to `MintIdx × CoreSource`.
  have hSer' := hSer.on (fun i : MintIdx × CoreSource => (i.1.1, i.2))
  have hSer'' := hSer'.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  have hComp := hMint'.compose hSer''
  refine ⟨max d₀ d₁ + 1, C₀ + C₁ * 3 ^ d₁ + 2, hComp.mono (fun i => ?_) (fun i => ?_)⟩
  · have hf := mint_factors_size_compact i.1
    have hbase : 1 ≤ compactBound i.1.1.k + 1 := Nat.le_add_left 1 _
    have hpow1 : (compactBound i.1.1.k + 1) ^ d₀ ≤
        (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) :=
      Nat.pow_le_pow_right hbase (by omega)
    have hle3 : size i.1.1.factors + 1 ≤ 3 * (compactBound i.1.1.k + 1) := by omega
    have hpow2 : C₁ * (size i.1.1.factors + 1) ^ d₁ ≤
        (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) := by
      calc C₁ * (size i.1.1.factors + 1) ^ d₁
          ≤ C₁ * (3 * (compactBound i.1.1.k + 1)) ^ d₁ :=
            Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hle3 d₁)
        _ = (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ d₁ := by
            rw [mul_pow]; ring
        _ ≤ (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase (by omega))
    have e1 : C₀ * (compactBound i.1.1.k + 1) ^ d₀ ≤
        C₀ * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) :=
      Nat.mul_le_mul_left C₀ hpow1
    have e4 : (C₀ + C₁ * 3 ^ d₁ + 2) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) =
        C₀ * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) +
          (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) +
          2 * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) := by ring
    dsimp only
    rw [e4]
    omega
  · have hf := mint_factors_size_compact i.1
    have hbase : 1 ≤ compactBound i.1.1.k + 1 := Nat.le_add_left 1 _
    have hpow1 : (compactBound i.1.1.k + 1) ^ d₀ ≤
        (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) :=
      Nat.pow_le_pow_right hbase (by omega)
    have hle3 : size i.1.1.factors + 1 ≤ 3 * (compactBound i.1.1.k + 1) := by omega
    have hpow2 : C₁ * (size i.1.1.factors + 1) ^ d₁ ≤
        (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) := by
      calc C₁ * (size i.1.1.factors + 1) ^ d₁
          ≤ C₁ * (3 * (compactBound i.1.1.k + 1)) ^ d₁ :=
            Nat.mul_le_mul_left C₁ (Nat.pow_le_pow_left hle3 d₁)
        _ = (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ d₁ := by
            rw [mul_pow]; ring
        _ ≤ (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hbase (by omega))
    have e1 : C₀ * (compactBound i.1.1.k + 1) ^ d₀ ≤
        C₀ * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) :=
      Nat.mul_le_mul_left C₀ hpow1
    have e4 : (C₀ + C₁ * 3 ^ d₁ + 2) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) =
        C₀ * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) +
          (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) +
          2 * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) := by ring
    have hmax : max (C₀ * (compactBound i.1.1.k + 1) ^ d₀)
        (C₁ * (size i.1.1.factors + 1) ^ d₁) ≤
        C₀ * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) +
          (C₁ * 3 ^ d₁) * (compactBound i.1.1.k + 1) ^ (max d₀ d₁ + 1) := by
      apply max_le <;> omega
    dsimp only
    rw [e4]
    omega

#print axioms wireMint_factors
#print axioms wireMint_serialInstructions

end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
