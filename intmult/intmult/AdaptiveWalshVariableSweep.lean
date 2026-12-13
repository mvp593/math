/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSetup
import OAI.Computability.NearSquareRoot.PhysicalWalshPieceExecution

namespace OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces

open IntegerMultiplication Code Space PhysicalWalshNode KernelPass

/-- Run the joint agenda on the actual rounded trajectory. The admissible
node family can use a different plan for every root. Its command is shared. -/
theorem uniformRoundedSweep :
    ∃ (header : Cmd) (d C J : ℕ),
      ∀ {I : Type} (a W : I → ℕ) (ha : ∀ i, 1 < a i + 1) (hw : ∀ i, 0 < W i)
        (p : (i : I) → Plan (a i + 1) (W i) (W i)) (step : Cmd) (b : I → Root)
        (_capacity : ∀ i, (b i).size (a := a i) (W := W i) ≤ 2 ^ ((b i).w + 1))
        (_fits : ∀ i, (b i).Feasible (hw i) (p i) (ha i))
        (clockAt : I → ℕ → ℕ) (arena : I → ℕ),
        let L i := (b i).pieces (a := a i) (hw i)
        let X := (i : I) × Admissible (hw i) (p i)
        ∀ (T S : I → Shape → ℕ),
          EffectiveBoundedTask.Runs step (fun z : X => T z.1 z.2.val.shape)
            (fun z => S z.1 z.2.val.shape)
            (fun z => buffer (a z.1 + 1) z.2.val.shape z.2.val.row)
            (fun z => buffer (a z.1 + 1) z.2.val.shape (run (hw z.1) (p z.1) z.2.val.shape z.2.val.row)) →
          (∀ i (j : Fin (L i).length), T i ((L i).get j) ≤ clockAt i ((L i).get j).level) →
          (∀ i (j : Fin (L i).length), S i ((L i).get j) ≤ arena i) →
          (∀ i, (b i).size (a := a i) (W := W i) * (4 * ((b i).w + 1) + 4) + 1 ≤ arena i) →
          let price i := C * (a i + 1 + W i + (b i).k + (b i).s + (b i).w + 1) ^ d
          let G i := max (price i) (J * (price i + 1)) + arena i
          let time i := 2 * (G i + 1) + ∑ j : Fin (walshPieceDigits (a i + 1) (b i).s).length,
            (walshPieceDigits (a i + 1) (b i).s).get j * (clockAt i j + G i + 1)
          EffectiveBoundedTask.Runs (agendaCmd (List Dusk.Pair) header step) time G
            (fun i => .fork (.fork (ParamLiterals.literal (a i + 1) (W i))
              (send ((tally (b i).k, tally (b i).s), tally ((b i).w + 1))))
              (send (words ((b i).size (a := a i) (W := W i)) (b i).row)))
            (fun i => send ((b i).stream (hw i) (p i) (L i).length)) := by
  obtain ⟨header, d, C, J, sweep⟩ := uniformAgendaSweep
  refine ⟨header, d, C, J, ?_⟩
  intro I a W ha hw p step b capacity fits clockAt arena L X T S raw times spaces vol price G time
  let Y := (i : I) × Fin (L i).length
  have packets (z : Y) := reachedPackets (hw z.1) (p z.1) (ha z.1) (b z.1) (capacity z.1) (fits z.1) z.2
  let inv (z : Y) : X := ⟨z.1, (packets z).choose⟩
  have localRun := (raw.on inv).mono
    (fun z => ((congrArg (T z.1) (packets z).choose_spec.1).trans_le (times z.1 z.2)))
    (fun z => ((congrArg (S z.1) (packets z).choose_spec.1).trans_le (spaces z.1 z.2)))
  apply sweep (fun i => a i + 1) W (fun i => (b i).k) (fun i => (b i).s) (fun i => (b i).w) ha hw
    (fun i => (b i).stream (hw i) (p i)) clockAt arena
  · intro i j _
    exact ((b i).stream_size (hw i) (p i) j).le.trans (vol i)
  · exact AgendaOps.conform localRun (fun _ => rfl) (fun _ => rfl)
      (fun z => (packets z).choose_spec.2.1) (fun z => (packets z).choose_spec.2.2)

end OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces

#print axioms OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces.uniformRoundedSweep
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
