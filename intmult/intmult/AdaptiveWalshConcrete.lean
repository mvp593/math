/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.KernelPassAxes
import OAI.Computability.NearSquareRoot.PrecisionRecursiveWalsh
import OAI.Computability.NearSquareRoot.PhysicalWalshNodeMachine

/-! A concrete recursive Walsh plan and its checked precision endpoint.

This is the one-row full-axis plan. It is a genuine instance of the pinned
`PhysicalWalshNode` execution and precision development; unlike the proposed
adaptive `NestedInterval` bridge, its plan correctness and recursive error
budget are already discharged by the pinned sources. It is a base/sanity
instance, not the high-arity, low-call plan required for the sharp rate. -/

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot

/-- Execute one normalized binary Walsh factor on each axis, in the pinned
row-plan language. -/
def concreteFullAxisWalsh (A : ℕ) : KernelPass.Plan A 1 1 :=
  KernelPass.fullConversion (List.finRange A)

/-- The concrete plan computes the normalized full Walsh transform for every
address width, including width zero. -/
theorem concreteFullAxisWalsh_correct (A : ℕ) :
    KernelPass.Correct (concreteFullAxisWalsh A) := by
  simpa [concreteFullAxisWalsh] using KernelPass.fullConversion_correct A

/-- The plan's recursive precision theorem, specialized to its actual
generated instructions. The only schedule-dependent input left is the
standard depth allowance for its computed `recursionFactor`. -/
theorem concreteFullAxisWalsh_run_good_of_allowance {a k : ℕ} (hk : 1 ≤ k)
    (allowance : ∀ j, 2^j ≤ k →
      (PhysicalWalshNode.recursionFactor (concreteFullAxisWalsh (a+1)) : ℝ)^(j+1) ≤ 2^k) :
    PhysicalWalshNode.RunAccurateAt (by norm_num : 0 < 1)
      (concreteFullAxisWalsh (a+1)) k := by
  exact PhysicalWalshNode.run_good_of_allowance (by norm_num) _
    (concreteFullAxisWalsh_correct (a+1)) hk allowance

/-- Every fixed concrete full-axis plan eventually meets the pinned recursive
precision guarantee. -/
theorem eventually_concreteFullAxisWalsh_run_good (a : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      PhysicalWalshNode.RunAccurateAt (by norm_num : 0 < 1)
        (concreteFullAxisWalsh (a+1)) k := by
  exact PhysicalWalshNode.eventually_run_good (by norm_num) _
    (concreteFullAxisWalsh_correct (a+1))

/-- The numerical part of the pinned selected-template record. Its fields are
the exact plan, correctness, and strict calls-per-row saving consumed by the
Walsh emitter; keeping them in one value prevents a precision proof for one
plan from being silently paired with the rate of another. -/
structure WalshPlanWitness (ρ : ℝ) where
  a : ℕ
  W : ℕ
  width_pos : 0 < W
  plan : KernelPass.Plan (a+1) W W
  correct : KernelPass.Correct plan
  callSaving : (KernelPass.Plan.calls plan : ℝ) / W < ρ

/-- Minimal adapter from the semantic fields of the pinned `Selected`
certificate. In particular `large` and the encoded-plan equality are used by
the upstream emitter, while the Walsh node itself needs only positive width,
the decoded plan, correctness, and the saving for that same plan. -/
def WalshPlanWitness.ofSelectedFields {ρ : ℝ} {a W : ℕ}
    (wide : 2 ≤ W) (plan : KernelPass.Plan (a+1) W W)
    (correct : KernelPass.Correct plan)
    (saving : (KernelPass.Plan.calls plan : ℝ) / W < ρ) : WalshPlanWitness ρ :=
  ⟨a, W, by omega, plan, correct, saving⟩

/-- Convert the selected calls-per-row saving into the absolute child-call
bound used by the physical node's `OpenRun` meter. -/
theorem WalshPlanWitness.calls_lt_width_mul_rate {ρ : ℝ}
    (w : WalshPlanWitness ρ) :
    (KernelPass.Plan.calls w.plan : ℝ) < (w.W : ℝ) * ρ := by
  have hW : (0 : ℝ) < w.W := by exact_mod_cast w.width_pos
  have h := (div_lt_iff₀ hW).mp w.callSaving
  nlinarith [h]

/-- Reuse the pinned recursive accuracy theorem for the very plan carrying
the selected call-rate certificate. `allowance` is computed from that plan's
own recursion factor, as in the upstream `rawPrecisionCutoff`. -/
theorem WalshPlanWitness.run_good_of_allowance {ρ : ℝ}
    (w : WalshPlanWitness ρ) {k : ℕ} (hk : 1 ≤ k)
    (allowance : ∀ j, 2^j ≤ k →
      (PhysicalWalshNode.recursionFactor w.plan : ℝ)^(j+1) ≤ 2^k) :
    PhysicalWalshNode.RunAccurateAt w.width_pos w.plan k := by
  exact PhysicalWalshNode.run_good_of_allowance w.width_pos w.plan w.correct hk allowance

/-- Width-dependent generated plans can be checked independently at each
template index, with the same precision theorem and the same plan that owns
the rate certificate. -/
theorem walshPlanFamily_run_good_of_allowance {ρ : ℝ}
    (family : ℕ → WalshPlanWitness ρ) (i k : ℕ) (hk : 1 ≤ k)
    (allowance : ∀ j, 2^j ≤ k →
      (PhysicalWalshNode.recursionFactor (family i).plan : ℝ)^(j+1) ≤ 2^k) :
    PhysicalWalshNode.RunAccurateAt (family i).width_pos (family i).plan k :=
  (family i).run_good_of_allowance hk allowance

/-- The physical exit payload of the pinned fixed-template executor. It
returns the terminal task and recursive `OpenRun` after the arena/route bounds
and external `XorRuns` contract are supplied. -/
def WalshPlanPhysicalContract {ρ : ℝ} (w : WalshPlanWitness ρ) : Prop :=
  ∃ D : ℕ, 1 ≤ D ∧
    ∀ (scan arena : PhysicalWalshNode.Shape → ℕ)
      (cost : ∀ s, arena s ≤ scan s),
      (∀ s, PhysicalWalshNode.allowance (w.a+1) D s ≤ arena s) →
      (∀ s, PhysicalWalshContext.routeArena (PhysicalWalshNode.coords w.a w.W)
        PhysicalWalshNode.Shape.w (PhysicalWalshNode.Header.wire (w.a+1)) s ≤ arena s) →
      PhysicalWalshNode.XorRuns w.a w.W scan arena →
      let vm := PhysicalWalshNode.spec w.width_pos w.plan scan arena cost
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (fun t : vm.Base => scan t.val.shape) (fun t => arena t.val.shape)
        (fun t => vm.payload t.val) (fun t => vm.reply t.val) ∧
      PhysicalWalsh.OpenRun vm.meter w.plan.calls (fun t : vm.Step => t.val.shape)
        (fun t => vm.payload t.val) (fun t => vm.reply t.val)

/-- The same plan witness is accepted by the pinned fixed-template physical
executor. Its returned `OpenRun` is conditional on the explicit external
`XorRuns` interchange contract and on arena/route capacity. -/
theorem WalshPlanWitness.physicalPrograms {ρ : ℝ} (w : WalshPlanWitness ρ) :
    WalshPlanPhysicalContract w := by
  exact PhysicalWalshNode.localPrograms w.width_pos w.plan

/-- Bundled Walsh-layer exit data for one template: precision of the rounded
recursive transform and the physical `OpenRun` interface for the same plan.
The strict call-rate bound is already a field of `w`. -/
structure WalshLayerExit {ρ : ℝ} (w : WalshPlanWitness ρ) (k : ℕ) : Prop where
  precision : PhysicalWalshNode.RunAccurateAt w.width_pos w.plan k
  physical : WalshPlanPhysicalContract w

/-- Combine the pinned recursive precision proof and physical node executor
for the very same plan selected to satisfy the child-call rate. -/
theorem WalshPlanWitness.layerExit_certificate {ρ : ℝ} (w : WalshPlanWitness ρ)
    {k : ℕ} (hk : 1 ≤ k)
    (allowance : ∀ j, 2^j ≤ k →
      (PhysicalWalshNode.recursionFactor w.plan : ℝ)^(j+1) ≤ 2^k)
    (physical : WalshPlanPhysicalContract w) :
    WalshLayerExit w k :=
  ⟨w.run_good_of_allowance hk allowance, physical⟩

/-- A certified plan's existing pinned local-program theorem supplies the
physical field automatically; the theorem's interior premises still expose
the exact XOR, route-arena, and local-arena contracts at each invocation. -/
theorem WalshPlanWitness.layerExit_of_allowance {ρ : ℝ}
    (w : WalshPlanWitness ρ) {k : ℕ} (hk : 1 ≤ k)
    (allowance : ∀ j, 2^j ≤ k →
      (PhysicalWalshNode.recursionFactor w.plan : ℝ)^(j+1) ≤ 2^k) :
    WalshLayerExit w k :=
  w.layerExit_certificate hk allowance w.physicalPrograms

/-- Eventual layer exit for every fixed certified template. The depth cutoff
may depend on this template; the pinned selected-template development makes
that dependence effective from the selected opcode list. -/
theorem WalshPlanWitness.eventually_layerExit {ρ : ℝ}
    (w : WalshPlanWitness ρ) : ∀ᶠ k : ℕ in Filter.atTop, WalshLayerExit w k := by
  have h := PhysicalWalshNode.eventually_run_good w.width_pos w.plan w.correct
  filter_upwards [h] with k hk
  exact ⟨hk, w.physicalPrograms⟩

/-- Direct field-level adapter theorem for an upstream selected Walsh plan.
Callers pass exactly `Selected.wide`, `Selected.plan`, `Selected.correct`, and
`Selected.saving`; the encoded-plan equality is retained by the caller for
the emitted program, while this theorem gives eventual accuracy and the
same-plan physical executor interface. -/
theorem eventually_selectedWalshLayerExit {ρ : ℝ} {a W : ℕ}
    (wide : 2 ≤ W) (plan : KernelPass.Plan (a+1) W W)
    (correct : KernelPass.Correct plan)
    (saving : (KernelPass.Plan.calls plan : ℝ) / W < ρ) :
    ∀ᶠ k : ℕ in Filter.atTop,
      WalshLayerExit (WalshPlanWitness.ofSelectedFields wide plan correct saving) k :=
  (WalshPlanWitness.ofSelectedFields wide plan correct saving).eventually_layerExit

end AdaptiveTape

#print axioms AdaptiveTape.concreteFullAxisWalsh_correct
#print axioms AdaptiveTape.concreteFullAxisWalsh_run_good_of_allowance
#print axioms AdaptiveTape.eventually_concreteFullAxisWalsh_run_good
#print axioms AdaptiveTape.WalshPlanWitness.run_good_of_allowance
#print axioms AdaptiveTape.WalshPlanWitness.calls_lt_width_mul_rate
#print axioms AdaptiveTape.walshPlanFamily_run_good_of_allowance
#print axioms AdaptiveTape.WalshPlanWitness.physicalPrograms
#print axioms AdaptiveTape.WalshPlanPhysicalContract
#print axioms AdaptiveTape.WalshPlanWitness.layerExit_certificate
#print axioms AdaptiveTape.WalshPlanWitness.layerExit_of_allowance
#print axioms AdaptiveTape.WalshPlanWitness.eventually_layerExit
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
