/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeFramePinned
import OAI.Computability.NearSquareRoot.InterchangeROMBinarySelected
import OAI.Computability.NearSquareRoot.InterchangeConfiguredBatch

/-! # The pinned adaptive task as a native binary Walsh rectangle

The adaptive frame task already has the exact packed `Request.job` ABI used
by `Selected.Native`.  This file makes that identification explicit and
closes the ticket codec to the binary `RectPhysical` interface consumed by
the pinned Walsh upper-slot compiler.
-/

namespace OAI
namespace Computability
namespace NearSquareRoot
namespace AdaptiveTape

open IntegerMultiplication.Code IntegerMultiplication.Loom
open NearSquareRoot.Interchange
open NearSquareRoot.Interchange.StageKernel
open NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeAddress.Request
open NearSquareRoot.InterchangeROMBinary
open CommonRegisters GeneratorSyntax
open Space

/-- The pinned adaptive frame task is a native certificate for the exact
thick `Request.job` ABI required by the binary packet codec. -/
theorem stageKernel_selectedNative {p k m b : ℕ} [Fact p.Prime] [NeZero b]
    (K : StageKernel p k m)
    (atlas : RectangleAtlas (nodeRectangles p k) (hammingReserve p k))
    (frame : RectangleAtlas.Frame atlas m b)
    (hm : 2 ≤ m) (above : bankWidth p k m < b)
    (α : ℝ) (hα : 0 ≤ α)
    (thetaBound : (↑(K.calls atlas * BatchRows.groups b (bankWidth p k m)) : ℝ) / b +
      2 * hammingReserve p k < (m : ℝ) ^ α) :
    ∃ degree cmd, Selected.Native b p degree α cmd := by
  have digitInjective :
      Function.Injective (fun z : ZMod p => InterchangeROMTable.numeral z.val) := by
    intro x y h
    have hv := InterchangeROMTable.numeral_injective h
    exact (ZMod.val_injective (n:=p)) hv
  obtain ⟨degree, task⟩ :=
    boundedTask_of_stageKernel K atlas frame
      (fun z : ZMod p => InterchangeROMTable.numeral z.val)
      digitInjective hm above α hα thetaBound
  obtain ⟨cmd, C, run⟩ := task
  refine ⟨degree, cmd, ?_⟩
  change InterchangeROMRecursion.Certified cmd _ _ _ _
  exact ⟨C, run⟩

/-- Close the exact adaptive native certificate through the pinned ticket
parts, radix padding and bit codec. The returned command is directly usable
by `PhysicalWalshCompileSwapUpper.compileSquare`.
-/
theorem stageKernel_rectPhysical {p k m b : ℕ} [Fact p.Prime] [NeZero b]
    (K : StageKernel p k m)
    (atlas : RectangleAtlas (nodeRectangles p k) (hammingReserve p k))
    (frame : RectangleAtlas.Frame atlas m b)
    (hm : 2 ≤ m) (above : bankWidth p k m < b)
    (radix : IntegerMultiplication.Net.Shuttle.base ≤ b)
    (α : ℝ) (hα : 0 ≤ α)
    (thetaBound : (↑(K.calls atlas * BatchRows.groups b (bankWidth p k m)) : ℝ) / b +
      2 * hammingReserve p k < (m : ℝ) ^ α) :
    ∃ degree D nativeCmd physicalCmd,
      Selected.Native b p degree α nativeCmd ∧ RectPhysical physicalCmd α D := by
  obtain ⟨degree, cmd, native⟩ :=
    stageKernel_selectedNative K atlas frame hm above α hα thetaBound
  obtain ⟨R, reg⟩ := (RegisterSelect.within_eventually cmd).exists
  let bfun : Unit → ℕ := fun _ => b
  let pfun : Unit → ℕ := fun _ => p
  let rate : Unit → ℝ := fun _ => α
  let command : Unit → Cmd := fun _ => cmd
  have hbfun : Computable bfun := Computable.const b
  have primeSize : ∀ u : Unit, 2 ≤ pfun u := fun _ => (Fact.out : p.Prime).two_le
  have rates : ∀ u : Unit, 0 ≤ rate u := fun _ => hα
  have eff : Effective ltr command := effective_const ltr cmd
  have within : ∀ u : Unit, Within R (command u) := fun _ => reg
  have nativeFamily : ∀ u : Unit, Selected.Native b p degree α cmd := fun _ => native
  obtain ⟨D, H, emitted, effective, bounded⟩ :=
    Selected.ofFamily bfun pfun hbfun (fun _ => radix) primeSize rate rates
      command eff R within degree nativeFamily
  refine ⟨degree, D, cmd, emitted (), native, ?_⟩
  exact (bounded ()).2

/-- Keep the width-dependent radix and padding coefficient visible when
comparing the adaptive native and codec passes with physical Walsh mass. -/
theorem ticket_coefficients {D k t : ℕ} (hk : k ≤ D) (ht : t ≤ D)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (x : Ticket) :
    Selected.adapterMass t x ≤ Ticket.coefficient x.b D * x.toPacket.mass D ∧
    x.total * (Ticket.pad k x + x.w + 1) ≤
      Ticket.coefficient x.b D * x.toPacket.mass D ∧
    ⌈((x.total * (Ticket.pad k x + x.w + 1) : ℕ) : ℝ) * (x.e : ℝ)^ρ⌉₊ ≤
      Ticket.coefficient x.b D * time ρ (x.toPacket.mass D) x.n := by
  exact ⟨Ticket.adapter_budget t D ht x,
    Ticket.native_budget k D hk x,
    Ticket.native_time k D hk ρ hρ x⟩

end AdaptiveTape
end NearSquareRoot
end Computability
end OAI

#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.stageKernel_selectedNative
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.stageKernel_rectPhysical
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.ticket_coefficients
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
