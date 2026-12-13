/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshConcrete
import OAI.Computability.NearSquareRoot.PhysicalWalshCompileSelected
import OAI.Computability.NearSquareRoot.PrecisionEffectiveTemplate

set_option maxHeartbeats 1000000

/-! Direct adapter from the pinned physical/numerical selected-template
certificate into the adaptive Walsh layer exit interface. The selected record
contains the exact decoded plan, its correctness and call saving; the source
program's decode equality remains available to the caller for the emitted
body. -/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax

/-- Repackage the very plan in an upstream `Selected` value. -/
noncomputable def selectedWalshWitness {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r) :
    WalshPlanWitness
      ((((PhysicalWalshCompile.Dispatch.dimensions r).1 + 1 : ℕ) : ℝ) ^
        ((num : ℝ) / den)) :=
  WalshPlanWitness.ofSelectedFields s.wide s.plan s.correct s.saving

/-- The generated, width-dependent plan selected by the pinned search has an
eventual Walsh layer exit with its own rate and physical `OpenRun` contract. -/
theorem selectedWalshLayerExit {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r) :
    ∀ᶠ k : ℕ in Filter.atTop,
      WalshLayerExit (selectedWalshWitness s) k := by
  exact (selectedWalshWitness s).eventually_layerExit

/-- Exact numerical endpoint carried by the emitted selector record.  This is
the stronger grouped theorem over the original `2^k`-record box, including the
`2^(13k)` input norm fence, the rounded stage feasibility proof, and the
`2^(-50k)` normalized Walsh error bound. -/
theorem selectedGroupedAccuracy {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r)
    (k : ℕ) (hk : rawPrecisionCutoff r ≤ k) :
    PhysicalWalsh.Pieces.GroupedAccurateAt
      (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
      (by have := s.large; omega) (by have := s.wide; omega) s.plan k := by
  exact s.precision k hk

/-- The selected grouped certificate also certifies the exact sequentially
rounded root's piece-feasibility guard. The input norm fence is explicit, so
the finite stream adapter can consume this directly for each root. -/
theorem selectedRootFeasible {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r)
    (k stage : ℕ) (hk : rawPrecisionCutoff r ≤ k) (hstage : stage ≤ k)
    (x : ℕ → FixedPoint.Record k)
    (hnorm : ‖FixedPoint.recordArray (fun j : Fin (2^k) => x j.val)‖ ≤ (2:ℝ)^(13*k)) :
    (PhysicalWalsh.Pieces.root k stage x).Feasible
      (by have := s.wide; omega) s.plan (by have := s.large; omega) := by
  exact (s.precision k hk stage hstage x hnorm).1

/-- The same effective precision cutoff bounds the actual padded root's
record count by its address-width capacity. This reuses the selected raw
syntax's recursion-factor bound, so no extra fanout hypothesis is needed. -/
theorem selectedRootCapacity {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r)
    (k stage : ℕ) (hk : rawPrecisionCutoff r ≤ k) (hstage : stage ≤ k)
    (x : ℕ → FixedPoint.Record k) :
    (PhysicalWalsh.Pieces.root k stage x).size
      (a:=(PhysicalWalshCompile.Dispatch.dimensions r).1)
      (W:=(PhysicalWalshCompile.Dispatch.dimensions r).2) ≤
    2^((PhysicalWalsh.Pieces.root k stage x).w+1) := by
  let a := (PhysicalWalshCompile.Dispatch.dimensions r).1
  let W := (PhysicalWalshCompile.Dispatch.dimensions r).2
  have hA : 2 ≤ a+1 := by have := s.large; dsimp [a]; omega
  have hW : 0 < W := by have := s.wide; dsimp [W]; omega
  have hk1 : 1 ≤ k := (PhysicalWalshNode.precisionCutoff_pos (PhysicalWalshNode.rawFactor r)).trans_le hk
  have hf : PhysicalWalshNode.recursionFactor s.plan ≤ PhysicalWalshNode.rawFactor r := by
    exact PhysicalWalshNode.recursionFactor_le_rawFactor r.2 s.plan s.decode
  have hwidth : W ≤ PhysicalWalshNode.rawFactor r := by
    dsimp [W]
    exact (PhysicalWalshNode.width_le_recursionFactor s.plan).trans hf
  have budget := PhysicalWalshNode.half_budget_of_cutoff hk
  have hbudget : (Nat.log 2 k+1)*W ≤ k/2 :=
    (Nat.mul_le_mul_left (Nat.log 2 k+1) hwidth).trans budget
  have hext := PhysicalWalsh.Pieces.extent_le_of_half_budget hA hW hk1 hstage hbudget
  have hexp : 2*k ≤ FixedPoint.componentBits k+1 := by
    dsimp [FixedPoint.componentBits]
    omega
  have hpow : 2^(2*k) ≤ 2^(FixedPoint.componentBits k+1) :=
    Nat.pow_le_pow_right (by decide : 1 ≤ 2) hexp
  change PhysicalWalsh.Pieces.extent (a+1) W k stage ≤
    2^(FixedPoint.componentBits k+1)
  exact hext.trans hpow

/-- Selected precision bounds the appended-row count whenever the schedule
leaves enough input bits beyond its stage for the fanout padding. This is the
stronger occurrence bound required by `PhysicalWalsh.Pieces.groupedPass`; it
does not follow from total root capacity alone. -/
theorem selectedRootExtraCapacityOfRoom {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r)
    (k stage : ℕ) (hk : rawPrecisionCutoff r ≤ k) (hstage : stage ≤ k)
    (room : Nat.log 2 k * (PhysicalWalshCompile.Dispatch.dimensions r).2 ≤ k-stage) :
    PhysicalWalsh.PaddingHeader.extra
      ((PhysicalWalshCompile.Dispatch.dimensions r).1+1)
      (PhysicalWalshCompile.Dispatch.dimensions r).2 k stage ≤ 2^k := by
  have hA : 2 ≤ (PhysicalWalshCompile.Dispatch.dimensions r).1+1 := by
    have := s.large
    omega
  have hW : 0 < (PhysicalWalshCompile.Dispatch.dimensions r).2 := by
    have := s.wide
    omega
  have hk1 : 1 ≤ k :=
    (PhysicalWalshNode.precisionCutoff_pos (PhysicalWalshNode.rawFactor r)).trans_le hk
  exact PhysicalWalsh.Pieces.extra_le_of_budget hA hW hk1 hstage room

/-- A convenient sufficient condition for the padding occurrence bound: if
the selected Walsh stage is at most half the address width, the selected
precision cutoff's fanout budget leaves enough room automatically. -/
theorem selectedRootExtraCapacityOfHalfStage {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r)
    (k stage : ℕ) (hk : rawPrecisionCutoff r ≤ k) (hstage : stage ≤ k/2) :
    PhysicalWalsh.PaddingHeader.extra
      ((PhysicalWalshCompile.Dispatch.dimensions r).1+1)
      (PhysicalWalshCompile.Dispatch.dimensions r).2 k stage ≤ 2^k := by
  have hW : (PhysicalWalshCompile.Dispatch.dimensions r).2 ≤ PhysicalWalshNode.rawFactor r := by
    exact (PhysicalWalshNode.width_le_recursionFactor s.plan).trans
      (PhysicalWalshNode.recursionFactor_le_rawFactor r.2 s.plan s.decode)
  have budget := PhysicalWalshNode.half_budget_of_cutoff hk
  have room : Nat.log 2 k * (PhysicalWalshCompile.Dispatch.dimensions r).2 ≤ k-stage := by
    calc
      Nat.log 2 k * (PhysicalWalshCompile.Dispatch.dimensions r).2 ≤
          (Nat.log 2 k+1) * (PhysicalWalshCompile.Dispatch.dimensions r).2 := by
        exact Nat.mul_le_mul_right _ (Nat.le_succ (Nat.log 2 k))
      _ ≤ (Nat.log 2 k+1) * PhysicalWalshNode.rawFactor r :=
        Nat.mul_le_mul_left _ hW
      _ ≤ k/2 := budget
      _ ≤ k-stage := by omega
  exact selectedRootExtraCapacityOfRoom s k stage hk (by omega) room

/-- The rate statement from the selector is attached to the same plan as the
grouped precision and physical executor contracts. -/
theorem selectedWalshCallRate {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r) :
    (KernelPass.Plan.calls s.plan : ℝ) / (PhysicalWalshCompile.Dispatch.dimensions r).2 <
      ((((PhysicalWalshCompile.Dispatch.dimensions r).1 + 1 : ℕ) : ℝ) ^
        ((num : ℝ) / den)) :=
  s.saving

/-- A same-plan bundle for downstream composition: the effective selector's
decoded plan owns the strict rate, its finite-box grouped accuracy above the
computed cutoff, and its eventual physical Walsh layer exit. -/
theorem selectedWalshCertificate {num den : ℕ} {r : KernelPass.ComputableSyntax.Raw}
    (s : PhysicalWalshCompile.Dispatch.Selected num den r) :
    (∀ᶠ k : ℕ in Filter.atTop, WalshLayerExit (selectedWalshWitness s) k) ∧
    (∀ k ≥ rawPrecisionCutoff r,
      PhysicalWalsh.Pieces.GroupedAccurateAt
        (a := (PhysicalWalshCompile.Dispatch.dimensions r).1)
        (by have := s.large; omega) (by have := s.wide; omega) s.plan k) ∧
    (KernelPass.Plan.calls s.plan : ℝ) / (PhysicalWalshCompile.Dispatch.dimensions r).2 <
      ((((PhysicalWalshCompile.Dispatch.dimensions r).1 + 1 : ℕ) : ℝ) ^
        ((num : ℝ) / den)) := by
  exact ⟨selectedWalshLayerExit s, selectedGroupedAccuracy s, selectedWalshCallRate s⟩

end AdaptiveTape

#print axioms AdaptiveTape.selectedWalshLayerExit
#print axioms AdaptiveTape.selectedWalshCertificate
#print axioms AdaptiveTape.selectedGroupedAccuracy
#print axioms AdaptiveTape.selectedRootFeasible
#print axioms AdaptiveTape.selectedRootCapacity
#print axioms AdaptiveTape.selectedRootExtraCapacityOfRoom
#print axioms AdaptiveTape.selectedRootExtraCapacityOfHalfStage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
