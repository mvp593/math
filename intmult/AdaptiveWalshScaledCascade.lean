/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshScaledChild
import AdaptiveWalshMomentTerminal

/-! # The axis cascade comes from the shape's own volume

`AdaptiveWalshScaledChild.scaledReadyAt_of_endpointNorm` proved that the actual
scaled packet rows are `Ready` for the check-width conversion, with one isolated
arithmetic hypothesis: the axis cascade
`(a+1) * 2 ^ (-68k) ≤ 2 ^ (17k-2)`, i.e. essentially `a + 1 ≤ 2 ^ (85k-2)`.

That hypothesis is not a real assumption.  The pinned endpoint already bounds the
shape's volume, `count (a+1) s ≤ 2 ^ (2k)`, and the active field of an `A`-slot
node at *any* positive level already contains `2 ^ (2A)` records:

`count A s = s.pref * (2 ^ (grow A s.level) * s.suff)`, `grow A j = 2 * A ^ j`,
and for `s.level ≥ 1` we have `A ^ s.level ≥ A ^ 1 = A`, hence
`2 ^ (2A) ≤ 2 ^ (grow A s.level) ≤ count A s`.

So `2 ^ (2(a+1)) ≤ 2 ^ (2k)`, i.e. `a + 1 ≤ k` at every positive level
(`axes_le_of_count_pos`), generalising `Reached.axes_le_of_count`
(`AdaptiveWalshMomentTerminal`), which only handles the terminal level `1`.  From
`a + 1 ≤ k` the cascade follows (`cascade_of_count`): `k ≤ 2 ^ (68k)` gives
`(a+1) / 2 ^ (68k) ≤ 1`, which is far below `2 ^ (17k-2)`.

Consequences:

* `scaledReadyAt_of_volume` — the readiness theorem of the scaled rows with
  **no** cascade hypothesis: the shape volume `count (a+1) s ≤ 2 ^ (2k)` that the
  pinned contract already assumes is used instead.  This is the
  assumption-eliminating checkpoint.
* `scaledChildEnvelope_of_volume` — the same for the child envelope.
* `scaledChain_transfer` — the converted lane's magnitude after the whole axis
  chain (the gain-one cascade of `Reached.chain_transfer_pos`), on the actual
  scaled rows, together with the reached child chain.
* `scaledConversionChildValues_le` — the converted lane is inside the `2 ^ (17k)`
  envelope, so the fold's amplified charge and the whole axis cascade are
  already accounted for by the guard bound; nothing of the pinned accuracy
  target is spent here (see the handoff for the exact remaining margin).

No per-degree schedule, no ABI or endpoint change, no supplied bank or payload.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private asRecord from AdaptiveWalshMomentPacket

variable {a W : ℕ}

/-- `n ≤ 2 ^ n`: the elementary growth of the dyadic chain. -/
theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hpos : 1 ≤ 2 ^ n := one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2)
      have hstep : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
      omega

namespace Reached

/-- **The active field of a positive-level shape already holds `2 ^ (2A)`
records.**  `count A s = s.pref * 2 ^ (grow A s.level) * s.suff` with both
spectator factors positive, and `grow A s.level = 2 * A ^ s.level ≥ 2A` because
`A ^ s.level ≥ A` for `s.level ≥ 1`. -/
theorem two_pow_grow_le_count {A : ℕ} {s : Shape} (hA : 1 ≤ A) (hl : 0 < s.level) :
    (2 : ℕ) ^ (2 * A) ≤ count A s := by
  have hpow : A ^ 1 ≤ A ^ s.level := Nat.pow_le_pow_right hA hl
  have hgrow : 2 * A ≤ grow A s.level := by
    unfold PhysicalWalshNode.grow
    calc 2 * A = 2 * A ^ 1 := by rw [pow_one]
      _ ≤ 2 * A ^ s.level := Nat.mul_le_mul_left _ hpow
  have h2 : (2 : ℕ) ^ (2 * A) ≤ 2 ^ (grow A s.level) :=
    pow_le_pow_right₀ (by norm_num) hgrow
  have h3 : (2 : ℕ) ^ (grow A s.level) ≤ count A s := by
    have hp : 1 ≤ s.pref := s.pref_pos
    have hs : 1 ≤ s.suff := s.suff_pos
    rw [PhysicalWalshNode.count, PhysicalWalshNode.inner]
    calc (2 : ℕ) ^ (grow A s.level) = 1 * 2 ^ (grow A s.level) * 1 := (by ring)
      _ ≤ s.pref * 2 ^ (grow A s.level) * s.suff := by gcongr
      _ = s.pref * (2 ^ (grow A s.level) * s.suff) := by ring
  exact h2.trans h3

/-- **The volume bound forces the number of Walsh axes at every positive
level.**  This generalises `Reached.axes_le_of_count` (terminal level `1`) by
monotonicity of `grow`: a level-`j` shape with `j ≥ 1` already spans
`2 ^ (2A)` records, so `count (A) s ≤ 2 ^ (2k)` gives `A ≤ k`. -/
theorem axes_le_of_count_pos {s : Shape} (hl : 0 < s.level) {k : ℕ}
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) : a + 1 ≤ k := by
  have h4 : (2 : ℕ) ^ (2 * (a+1)) ≤ 2 ^ (2 * k) :=
    (two_pow_grow_le_count (A := a+1) (by omega) hl).trans hvol
  have h5 := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp h4
  omega

end Reached

/-- **The axis cascade, from the shape's own volume.**  `a + 1 ≤ k` gives
`(a+1) / 2 ^ (68k) ≤ 1`, which is far below the `2 ^ (17k-2)` the guard allows. -/
theorem cascade_of_count {k : ℕ} (hk : 1 ≤ k) {s : Shape} (hl : 0 < s.level)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) :
    ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k - 2) := by
  have hle : a + 1 ≤ k := Reached.axes_le_of_count_pos hl hvol
  have h1 : ((a+1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  have hfac : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (68 * k) := by positivity
  refine (mul_le_mul_of_nonneg_right h1 hfac).trans ?_
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ (68 * k) := by
    have hnat : (k : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast nat_le_two_pow k
    exact hnat.trans (pow_le_pow_right₀ (by norm_num) (by omega))
  have hone : (k : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right hk2 hfac).trans_eq ?_
    rw [mul_one_div, div_self (by positivity : ((2 : ℝ) ^ (68 * k)) ≠ 0)]
  exact hone.trans (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

/-- **The scaled child envelope, with the cascade taken from the volume.** -/
theorem scaledChildEnvelope_of_volume {k : ℕ} (hw : 0 < W) {s : Shape}
    (hl : 0 < s.level) (hd : W ^ s.level ∣ s.pref)
    (hvol : laneCount a W s ≤ 2 ^ (2 * k)) (hk : 1 ≤ k)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (hsmall : 6 * walshShiftDegree k ^ 2 * (l.val + 1) + 1 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (hvolc : count (a+1) s ≤ 2 ^ (2 * k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ (2 : ℝ) ^ (17 * k) :=
  scaledChildEnvelope_of_endpointNorm hw hl hd hvol hk width x l hsmall hsrc
    (cascade_of_count hk hl hvolc)

/-- **The assumption-eliminating readiness theorem.**  The actual scaled packet
rows are `Ready` for the check-width conversion with the axis cascade *derived*
from the shape volume `count (a+1) s ≤ 2 ^ (2k)` that the pinned recursive
contract already assumes.  The remaining inputs are the live shape data, the
parent's own contract (`hacc`, `hsrc`) and the eventual width criterion. -/
theorem scaledReadyAt_of_volume {k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k)) (hk : 1 ≤ k)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k)) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
      (walshConversionPlan (a+1) (walshRepairChecks k)) s
      (walshForwardScaledPacketData (a := a) (W := W) s width x) :=
  scaledReadyAt_of_endpointNorm hw parent hacc hpos hd hdepth hvol hk width x hcrit hsrc
    (cascade_of_count hk (by omega) hvol)

/-! ## The converted lane's magnitude after the whole axis chain -/

/-- **Converted lane plus reached chain, on the actual scaled row.**  The
gain-one cascade of `Reached.chain_transfer_pos` applied at the scaled row: the
row arrives at the end of the axis chain with its active norm increased by one
`1 / 2 ^ (68k)` per axis, and every child of the chain is reachable from that
same row. -/
theorem scaledChain_transfer {k : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (hacc : RunAccurateAt hw parent k) {s : Shape} (hpos : 2 ≤ s.level)
    (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (l : Fin (walshRepairChecks k))
    (henv : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (Reached.applyAxes hw parent s (List.finRange (a+1))
          (walshForwardScaledPacketData (a := a) (W := W) s width x l)) ≤
      Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
          (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
        ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) ∧
      Reached.leafChain (coords a W) Shape.w (Header.wire (a+1)) (xor a)
        (fun axis v => run hw parent (descend (a+1) W axis v))
        (fun axis v => Good hw parent (descend (a+1) W axis v))
        (List.finRange (a+1)) s
        (fun _ => walshForwardScaledPacketData (a := a) (W := W) s width x l) := by
  have hR : (0:ℝ) < (2:ℝ)^(17*k)+1 := by positivity
  have hδ : (0:ℝ) ≤ 1/(2:ℝ)^(68*k) := by positivity
  have htrans := Reached.chain_transfer_pos (k := k) hw parent hpos
    (List.finRange (a+1)) (walshForwardScaledPacketData (a := a) (W := W) s width x l)
    (R := (2:ℝ)^(17*k)+1) (T := ((2:ℝ)^(17*k)+1)*((2:ℝ)^(17*k)+1))
    (δ := 1/(2:ℝ)^(68*k))
    (M := Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
      (walshForwardScaledPacketData (a := a) (W := W) s width x l))
    hR hδ
    (fun α => nodeAccurate_of_runAccurateAt hw parent hacc hpos width hd hdepth hvol α)
    le_rfl (by
      intro t ht
      rw [List.length_finRange] at ht
      have ht' : (t : ℝ) ≤ ((a+1 : ℕ) : ℝ) := by exact_mod_cast ht
      have hscaled : (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ ((a+1 : ℕ) : ℝ) * (1/(2:ℝ)^(68*k)) :=
        mul_le_mul_of_nonneg_right ht' hδ
      have h1 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) ≤ (2:ℝ)^(17*k) := by
        have := henv
        linarith
      have h2 : Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
            (walshForwardScaledPacketData (a := a) (W := W) s width x l) +
          (t : ℝ) * (1/(2:ℝ)^(68*k)) + 1 ≤ (2:ℝ)^(17*k)+1 := by linarith
      exact mul_le_mul_of_nonneg_left h2 (le_of_lt hR))
  simpa only [List.length_finRange] using htrans

/-- **The converted lane stays inside the child envelope.**  With the cascade
taken from the volume, the row that has passed through *every* axis of the
check-width conversion — the amplified fold charge and one node charge per axis
included — is still inside `2 ^ (17k)`.  So the conversion's magnitude cost is
paid out of the guard bound itself, not out of the pinned accuracy target. -/
theorem scaledConversionChildValues_le {k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k) {s : Shape}
    (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref) (hdepth : 2^s.level ≤ k)
    (hvol : count (a+1) s ≤ 2^(2*k)) (hk : 1 ≤ k)
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s)
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k)
    (hsrc : ∀ j : Fin (walshShiftCount k),
      ‖nodeValues (a+1) (FixedPoint.fractionBits k) s (x j)‖ ≤ (2 : ℝ) ^ (17 * k))
    (l : Fin (walshRepairChecks k)) :
    Reached.childValues (a := a) (W := W) (FixedPoint.fractionBits k) s
        (Reached.applyAxes hw parent s (List.finRange (a+1))
          (walshForwardScaledPacketData (a := a) (W := W) s width x l)) ≤
      (2 : ℝ) ^ (17 * k) := by
  have hl : 0 < s.level := by omega
  have hlc : laneCount a W s ≤ 2 ^ (2 * k) := (laneCount_le_count hw hl hd).trans hvol
  have hle : l.val + 1 ≤ walshRepairChecks k := l.isLt
  have hmul : 6 * walshShiftDegree k ^ 2 * (l.val + 1) ≤
      6 * walshShiftDegree k ^ 2 * walshRepairChecks k :=
    Nat.mul_le_mul_left _ hle
  have henv := scaledChildEnvelope_of_volume hw hl hd hlc hk width x l (by omega) hsrc hvol
  exact (scaledChain_transfer hw parent hacc hpos hd hdepth hvol width x l henv).1.trans henv

/-! ## The amplified charges against the pinned accuracy target -/

/-- `k` per-node charges fit the pinned target: `k ≤ 2 ^ k` is exactly what
`k / 2 ^ (68k) ≤ 1 / 2 ^ (67k)` needs. -/
theorem axisCharges_le_pinnedTarget {k : ℕ} (_hk : 1 ≤ k) :
    (k : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ walshPinnedTarget k := by
  have hk2 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast nat_le_two_pow k
  refine (mul_le_mul_of_nonneg_right hk2 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (68 * k))).trans ?_
  have hr : (2 : ℝ) ^ (68 * k) = (2 : ℝ) ^ k * (2 : ℝ) ^ (67 * k) := by
    rw [← pow_add]; congr 1; ring
  rw [walshPinnedTarget, mul_one_div, hr, div_mul_eq_div_div, div_self (by positivity), one_div]

/-- **The whole axis cascade fits the pinned per-node accuracy target.**  With
`a + 1 ≤ k` from the shape volume, the gain-one cascade of the conversion chain
costs at most `k` per-node charges, which is inside `walshPinnedTarget k`. -/
theorem cascade_le_pinnedTarget {k : ℕ} (hk : 1 ≤ k) {s : Shape} (hl : 0 < s.level)
    (hvol : count (a+1) s ≤ 2 ^ (2 * k)) :
    ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ walshPinnedTarget k := by
  have hle : a + 1 ≤ k := Reached.axes_le_of_count_pos hl hvol
  have h1 : ((a+1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle
  exact (mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (68 * k))).trans
    (axisCharges_le_pinnedTarget hk)

/-- **Both amplified charges of the uniform scaled node fit the pinned target.**
The dyadic scale `d = k` multiplies the fold's absolute charge by `2 ^ k`
(`target_of_accuracy_cap` at `d = k`, allowed by the width criterion), and the
whole axis cascade costs at most `k` per-node charges; both stay inside
`walshPinnedTarget k = 1 / 2 ^ (67k)`.  Nothing of the pinned accuracy target is
consumed by the forward node: its remaining margin is the reserved three
quarters of `scaledUniform_margin`, which belongs to the downstream conversion
and repair chain. -/
theorem scaledAmplifiedCharges_le_target {k : ℕ} (hk : 1 ≤ k) {s : Shape}
    (hl : 0 < s.level) (hvol : count (a+1) s ≤ 2 ^ (2 * k))
    (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 +
      6 * walshShiftDegree k ^ 2 ≤ k) :
    (2 : ℝ) ^ k * ((walshShiftCount k : ℝ) * (1 / (2 : ℝ) ^ (70 * k))) ≤
        walshPinnedTarget k ∧
      ((a+1 : ℕ) : ℝ) * (1 / (2 : ℝ) ^ (68 * k)) ≤ walshPinnedTarget k := by
  have hdeg : 6 * walshShiftDegree k ^ 2 ≤ k - 1 := by omega
  refine ⟨target_of_accuracy_cap (d := k) (by omega), cascade_le_pinnedTarget hk hl hvol⟩

end AdaptiveTape

/-! ## Audited declarations -/

#print axioms AdaptiveTape.nat_le_two_pow
#print axioms AdaptiveTape.Reached.two_pow_grow_le_count
#print axioms AdaptiveTape.Reached.axes_le_of_count_pos
#print axioms AdaptiveTape.cascade_of_count
#print axioms AdaptiveTape.scaledChildEnvelope_of_volume
#print axioms AdaptiveTape.scaledReadyAt_of_volume
#print axioms AdaptiveTape.scaledChain_transfer
#print axioms AdaptiveTape.scaledConversionChildValues_le
#print axioms AdaptiveTape.axisCharges_le_pinnedTarget
#print axioms AdaptiveTape.cascade_le_pinnedTarget
#print axioms AdaptiveTape.scaledAmplifiedCharges_le_target
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
