/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFitWeightedReady
import AdaptiveWalshGeneratedHeaderRun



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

open OAI.Computability.NearSquareRoot.FixedPoint

/-- Execute the initialized, generated weighted check bank and immediately
convert those same rows. The scan and arena obligations are for that bank's
runtime ledger; the parent-call implementation stays explicit. -/
theorem walshPairedWeightedBank_runs {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent (walshConversionPlan (a+1) (walshRepairChecks k))
      scan arena cost cmd) (sign : Fin (walshQueryCount k) → ZMod 2) :
    let vm := spec hw parent scan arena cost
    let shape (u : vm.Step) := u.val.shape
    ∀ (width : ∀ u, (shape u).w = componentBits k)
      (x : ∀ u, Fin (walshShiftCount k) → Data (shape u))
      (hpos : ∀ u, 2 ≤ (shape u).level)
      (hd : ∀ u, W^(shape u).level ∣ (shape u).pref)
      (hdepth : ∀ u, 2^(shape u).level ≤ k)
      (hvol : ∀ u, count (a+1) (shape u) ≤ 2^(2*k))
      (hk : 1 ≤ k) (hcrit : 6 * walshShiftDegree k ^ 2 * walshRepairChecks k + 1 ≤ k)
      (hlog : 256 ≤ Nat.clog 2 (2+k))
      (hsrc : ∀ u j, ‖nodeValues (a+1) (fractionBits k) (shape u) (x u j)‖ ≤ (2 : ℝ) ^ (16*k)),
      let state (u : vm.Step) := walshHeaderPayloadAt (a := a) (W := W)
        (shape u) (by have := hpos u; omega) (width u) (x u)
      let src (u : vm.Step) := send ((state u).1, (state u).2.1.val, (state u).2.2)
      let rows (u : vm.Step) (i : Fin (walshRepairChecks k)) :=
        walshPairedRowField a W (shape u) (width u) (x u) sign (walshScaledScale k i.val) i.val
      ∃ (t : Tally × Tally → ℕ) (C e : ℕ), Dom size t ∧
        let T := (fun p : WalshHeaderPayload =>
          (send p.1).count + (walshGeneratedScheduleTime t p.2 + (walshPayloadTransposeWork p.2.1 +
            walshPayloadBankRunWork k C e sign (p.2.1, walshRuntimeSchedule p.2.2))))
        let S := (fun p : WalshHeaderPayload => max (walshGeneratedScheduleSpace t p.2)
          (max (((send p.2.1.val).count + walshPayloadTransposeWork p.2.1) +
              (send (walshRuntimeSchedule p.2.2)).count)
            (size (walshPayloadBankSetup (p.2.1, walshRuntimeSchedule p.2.2)) +
              walshPayloadBankRunWork k C e sign (p.2.1, walshRuntimeSchedule p.2.2))) +
          (send p.1).count)
        ∀ K : ℕ,
          (∀ u, T (state u) ≤ K * (scan (shape u)+1)) →
          (∀ u, S (state u) ≤ K * (arena (shape u)+1)) →
          ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a+1)) shape src
            (fun u => send (packet (WalshMomentPacket a W) (shape u)
              ((walshMomentNodeOps hw parent).applyPlan
                (walshConversionPlan (a+1) (walshRepairChecks k)) (shape u) (rows u)))) := by
  intro vm shape width x hpos hd hdepth hvol hk hcrit hlog hsrc state src rows
  obtain ⟨t, C, e, ht, bank⟩ := walshGeneratedHeaderPayloadBank_bounded k sign
  refine ⟨t, C, e, ht, ?_⟩
  intro T S K hT hS
  have pos (u : vm.Step) : 0 < (shape u).level := by have := hpos u; omega
  have output (u : vm.Step) : walshHeaderPayloadResult sign (state u) =
      packet (WalshMomentPacket a W) (shape u) (rows u) := by
    have hsrc' j := (hsrc u j).trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
      (show 16*k ≤ 17*k by omega))
    have g := walshPairCheckGuards_of_reachedNorm (a := a) hw (pos u) (hd u)
      (width u) (x u) sign hlog hsrc'
    exact walshGeneratedHeaderPayloadBank_at (shape u) (pos u) (width u) (x u) sign
      (fun i c => (g i c).1) (fun i c => (g i c).2.1)
      (fun i c => (g i c).2.2.1) (fun i c => (g i c).2.2.2)
  have task := (bank.on state).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun u => congrArg send (output u))
  exact walshMomentConversion_afterTask hw parent scan arena cost compile src rows _ _ K
    task hT hS (fun u => walshPairedWeightedBank_ready hw parent hacc (hpos u) (hd u)
      (hdepth u) (hvol u) hk (width u) (x u) sign hcrit hlog (hsrc u))

#print axioms walshPairedWeightedBank_runs
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
