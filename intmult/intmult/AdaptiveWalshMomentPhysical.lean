/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpectralCompile
import AdaptiveWalshMomentConversion
import AdaptiveWalshMomentPacket

/-! The check-width conversion can execute in the enclosing recursive VM
without making its check width the width of that VM's child calls. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.GeneratorSyntax
open OAI.Computability.NearSquareRoot.CommonRegisters
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch

/-- One effective subsidiary emitter serves both directions of the normalized
moment transform. Its input bank is at check width; its recursive calls
retain the physical layout and width of the parent. -/
theorem walshMomentConversion_physical :
    ∃ (emit : Raw × ℕ → Cmd) (R d : ℕ), Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧
      (∀ raw, Within R (emit raw)) ∧
      ∀ (a W k : ℕ) (hw : 0 < W) (parent : Plan (a+1) W W)
        (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
        (∀ s, allowance (a+1) d s ≤ arena s) →
        (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w
          (Header.wire (a+1)) s ≤ arena s) →
        WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
          scan arena cost (emit ((a+1,walshConversionOps (a+1) (walshRepairChecks k)),W)) := by
  obtain ⟨emit,R,d,he,hR,hd,hreg,run⟩ := walshSubsidiaryAtWidth_physical_noRouter
  refine ⟨emit,R,d,he,hR,hd,hreg,?_⟩
  intro a W k hw parent scan arena cost cap fit
  exact run a W _ _ hw parent _ _ (walshConversionOps_decode _ _)
    walshConversionOps_noXor scan arena cost cap fit

/-- The operations used to interpret a subsidiary transform, including the
actual result of each descended parent call. -/
def walshMomentNodeOps {a W : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W) :=
  routeOps (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1))
    (PhysicalWalshNode.xor a) (fun axis s => run hw parent (descend (a+1) W axis s))

def walshMomentNodeGuards {a W : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W) :
    Guards (a+1) (work a W) :=
  routeGuards (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1))
    (fun _ _ _ => True) (fun axis s => Good hw parent (descend (a+1) W axis s))

/-- Run the physical conversion directly after an ordinary tape stage that
emits its moment packet. Readiness is tested on that stage's output, not
on an independently supplied source for conversion. The ordinary stage adds
no recursive calls and the conversion returns its actual fixed-point result. -/
theorem walshMomentConversion_afterTask {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
      scan arena cost cmd) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    let q := walshConversionPlan (a+1) (walshRepairChecks k)
    let ops := walshMomentNodeOps hw parent
    let L := routeLayout (coords a W) PhysicalWalshNode.Shape.w (Header.wire (a+1))
    ∀ (src : vm.Step → Tree) (moments : ∀ t, Fin (walshRepairChecks k) → Data (shape t))
      (T S : vm.Step → ℕ) (C : ℕ),
      BoundedTask T S src (fun t => send (packet L (shape t) (moments t))) →
      (∀ t, T t ≤ C * (scan (shape t)+1)) →
      (∀ t, S t ≤ C * (arena (shape t)+1)) →
      (∀ t, Ready ops (walshMomentNodeGuards hw parent) q (shape t) (moments t)) →
      ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a+1)) shape src
        (fun t => send (packet L (shape t) (ops.applyPlan q (shape t) (moments t)))) := by
  intro vm shape q ops L src moments T S C stage time space ready
  have closed : BoundedTask (scan ∘ shape) (arena ∘ shape) src
      (fun t => send (packet L (shape t) (moments t))) := by
    apply stage.bound (C+1) (C+1)
    · intro t; simpa only [Function.comp_apply,Nat.add_mul,Nat.one_mul] using
        (show T t+1 ≤ C*(scan (shape t)+1)+(scan (shape t)+1) from by have := time t; omega)
    · intro t; simpa only [Function.comp_apply,Nat.add_mul,Nat.one_mul] using
        (show S t+1 ≤ C*(arena (shape t)+1)+(arena (shape t)+1) from by have := space t; omega)
  obtain ⟨prep,prepRun⟩ := closed
  have first : Runs prep vm.meter 0 shape src (fun t => send (packet L (shape t) (moments t))) :=
    Runs.closed prepRun
  have next : Runs cmd vm.meter q.calls shape
      (fun t => send (packet L (shape t) (moments t)))
      (fun t => send (packet L (shape t) (ops.applyPlan q (shape t) (moments t)))) :=
    compile moments ready
  exact ⟨prep, by simpa only [Nat.zero_add,q,walshConversionPlan_calls] using first.seq next⟩

/-- Compose the generated forward sweep with the check-width transform on
its reached records. The budget hypotheses are for the explicit sweep ledger;
no task, schedule, or input moment bank is supplied. -/
theorem walshForwardMomentConversion_runs {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
      scan arena cost cmd) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    let q := walshConversionPlan (a+1) (walshRepairChecks k)
    let ops := walshMomentNodeOps hw parent
    let L := WalshMomentPacket a W
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) := walshForwardMomentPacketData (a := a) (W := W) (shape t) (width t) (x t)
      (∀ C d D e : ℕ, ∃ K : ℕ, ∀ t,
        let B := walshForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t) C d D e
        B.1 ≤ K * (scan (shape t)+1) ∧ B.2 ≤ K * (arena (shape t)+1)) →
      (∀ t, Ready ops (walshMomentNodeGuards hw parent) q (shape t) (y t)) →
      ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a+1)) shape
        (fun t => send (tally k,packet L (shape t) (x t)))
        (fun t => send (packet L (shape t) (ops.applyPlan q (shape t) (y t)))) := by
  intro vm shape q ops L width x y bounds ready
  obtain ⟨C,d,D,e,sweep⟩ := walshForwardMomentPacket_bounded (a := a) (W := W)
    (fun _ => k) shape (fun t => t.property) width x
  obtain ⟨K,cap⟩ := bounds C d D e
  exact walshMomentConversion_afterTask hw parent scan arena cost compile _ y _ _ K sweep
    (fun t => (cap t).1) (fun t => (cap t).2) ready

/-- The linked meter is chargeable from one ledger inequality in the node arena
instead of a per-step polynomial budget: the polynomial lane charge of the
forward packet plus its parked conversion header must fit the arena of each
reached shape. The coefficient is polynomial in the check-width scale, so the
per-record cost is not a width-independent constant, and the width hypothesis
stays per step: no common width is assumed for the reached shapes. -/
theorem walshForwardMomentConversion_runs_of_arena {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
      scan arena cost cmd) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    let q := walshConversionPlan (a+1) (walshRepairChecks k)
    let ops := walshMomentNodeOps hw parent
    let L := WalshMomentPacket a W
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) := walshForwardMomentPacketData (a := a) (W := W) (shape t) (width t) (x t)
      ∃ K f : ℕ,
        (∀ t, K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ≤ arena (shape t)+1) →
        (∀ t, Ready ops (walshMomentNodeGuards hw parent) q (shape t) (y t)) →
        ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a+1)) shape
          (fun t => send (tally k,packet L (shape t) (x t)))
          (fun t => send (packet L (shape t) (ops.applyPlan q (shape t) (y t)))) := by
  intro vm shape q ops L width x y
  obtain ⟨C,d,D,e,sweep⟩ := walshForwardMomentPacket_bounded (a := a) (W := W)
    (fun _ => k) shape (fun t => t.property) width x
  obtain ⟨K,f,poly⟩ := walshForwardMomentPacketBudget_poly (C := C) (d := d) (D := D) (e := e)
  refine ⟨K,f,?_⟩
  intro charge ready
  have capAt (t : vm.Step) :
      (walshForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t) C d D e).1 ≤
          K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ∧
        (walshForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t) C d D e).2 ≤
          K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) :=
    poly a W k (shape t) t.property (width t) (x t)
  have time : ∀ t : vm.Step,
      (walshForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t) C d D e).1 ≤
        (K+2)*(scan (shape t)+1) := by
    intro t
    refine ((capAt t).1.trans (charge t)).trans ?_
    refine (Nat.le_mul_of_pos_left (_+1) (show 0 < K+2 by omega)).trans ?_
    exact Nat.mul_le_mul_left _ (by have := cost (shape t); omega)
  have space : ∀ t : vm.Step,
      (walshForwardMomentPacketBudget (a := a) (W := W) (shape t) (width t) (x t) C d D e).2 ≤
        (K+2)*(arena (shape t)+1) := by
    intro t
    exact ((capAt t).2.trans (charge t)).trans
      (Nat.le_mul_of_pos_left (_+1) (show 0 < K+2 by omega))
  exact walshMomentConversion_afterTask hw parent scan arena cost compile _ y _ _ (K+2) sweep
    time space ready

end AdaptiveTape

#print axioms AdaptiveTape.walshMomentConversion_physical
#print axioms AdaptiveTape.walshMomentConversion_afterTask
#print axioms AdaptiveTape.walshForwardMomentConversion_runs_of_arena
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
