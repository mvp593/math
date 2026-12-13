/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.BoundedProduct

/-! A spectral prepass must consume the live packet, and preserve its record
stream for the subsequent repair. These lemmas separate that requirement from
the generation of headers and coefficients. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space

-- The determinism argument is from upstream InterchangeROMRepairPhysicalRealize.
private theorem program_result_unique {A : Type} {Γ : Scope A} {c : Prog A}
    {r : Reg A} {n : ℕ} {v : Reg A} (h : Prog.Run Γ c r n v) :
    ∀ {k w}, Prog.Run Γ c r k w → v = w := by
  induction h with
  | pass | push | pop => intro k w g; cases g; rfl
  | look h ih => intro k w g; cases g with | look g => exact ih g
  | join h₁ h₂ ih₁ ih₂ =>
    intro k w g
    cases g with | join g₁ g₂ => obtain rfl := ih₁ g₁; exact ih₂ g₂
  | tie h ih => intro k w g; cases g with | tie g => exact ih g
  | again he h ih =>
    intro k w g
    cases g with
    | again hg run =>
      obtain rfl := Option.some.inj (he.symm.trans hg)
      exact ih run

private theorem spell_injective : Function.Injective Tree.spell := by
  have split (x : Tree) : ∀ (y : Tree) (u v : List Ltr),
      x.spell ++ u = y.spell ++ v → x = y ∧ u = v := by
    induction x with
    | atom a =>
      intro y u v h
      cases y with
      | atom b => simpa [Tree.spell] using h
      | fork l r => simp [Tree.spell] at h
    | fork a b ih jh =>
      rintro (c | ⟨c, d⟩) u v h
      · simp [Tree.spell] at h
      · simp only [Tree.spell, List.cons_append, List.cons.injEq, true_and,
          List.append_assoc] at h
        obtain ⟨rfl, hh⟩ := ih c _ _ h
        obtain ⟨rfl, rfl⟩ := jh d _ _ hh
        exact ⟨rfl, rfl⟩
  intro x y h
  exact (split x y [] [] (by simpa using h)).1

/-- A single bounded tape command cannot recover data-dependent checks from a
shape header alone whenever two inputs with that header require different
encoded checks. This is determinism of the actual stack execution. -/
theorem boundedTask_output_eq_of_input_eq {I : Type*} {time room : I → ℕ}
    {input output : I → Tree} (task : BoundedTask time room input output)
    {i j : I} (same : input i = input j) : output i = output j := by
  obtain ⟨cmd, C, run⟩ := task
  let deck : Deck := fun _ => []
  have cap : ∀ a, (letters deck a).length ≤ 0 := by intro a; simp [deck, letters]
  have r₁ := (run i [] deck 0 cap).fits
  have r₂ := (run j [] deck 0 cap).fits
  rw [same] at r₁
  obtain ⟨_, _, first⟩ := r₁
  obtain ⟨_, _, second⟩ := r₂
  have result := congrFun (program_result_unique first second) 0
  rw [letters_here, letters_here] at result
  exact spell_injective (by simpa [deck, letters] using result)

/-- Compose a live read that returns the original record stream with a seed
processor that does not read or reconstruct that stream. The retained stream
is charged in the second stage's space, not in its work. -/
theorem livePacket_compose {I : Type*} {scanTime scanRoom emitTime emitRoom : I → ℕ}
    {header seed records result : I → Tree}
    (scan : BoundedTask scanTime scanRoom
      (fun i => .fork (header i) (records i)) (fun i => .fork (seed i) (records i)))
    (emit : BoundedTask emitTime emitRoom seed result) :
    BoundedTask (fun i => scanTime i + emitTime i)
      (fun i => max (scanRoom i) (emitRoom i + (records i).count))
      (fun i => .fork (header i) (records i)) (fun i => .fork (result i) (records i)) :=
  scan.compose (emit.left records)

#print axioms boundedTask_output_eq_of_input_eq
#print axioms livePacket_compose

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
