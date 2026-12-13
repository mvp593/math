/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilReal

namespace AdaptiveTape.NativePrice

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeLiveFrame
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.InterchangeFrameExec

noncomputable section

/-- Uniform header task from packet description to the arity tally, at a
`Ready` setup parameter.

Via the known `descRegime` realization `stageArity_realizes cutoff parameter`
(definitionally `Realizes (descRegime cutoff) (fun i => interchangeArity
parameter i.val.n)`): `Figure.of_spoken` + `Mint.tally` materializes
`tally (interchangeArity parameter i.val.n)` from the regime header
`i.val.description`, and `Mint.bounded` packages a uniform `BoundedTask`
with explicit cost `C * (description.count + 1)^d + size (tally ...)`.

That cost is dominated by `(C * V + 1) * Entry.allowance parameter i`
uniformly in `i : WidePacket cutoff`:
`packet_description_pow_le_volume` bounds the polynomial by `V * volume`,
`volume + 1 ≤ Entry.allowance` (`Entry.vol_le_allowance`), and
`size (tally m) = m + 1 ≤ (2 + m)^100000 ≤ Entry.scale parameter i 100000
≤ Entry.allowance parameter i` (`Entry.scale_le_allowance`).
`Ready.large`/`Ready.gate`/`Ready.room` are not needed for this domination
(it is uniform over all wide packets); the hypothesis records the intended
downstream instantiation. Ready to compose in front of `table_task`. -/
theorem header_task (cutoff parameter : ℕ) (_H : Ready cutoff parameter) :
    ∃ d C V : ℕ,
      let cost (i : WidePacket cutoff) :=
        C * (i.val.description.count + 1) ^ d +
          size (tally (interchangeArity parameter i.val.n))
      BoundedTask cost cost
          (fun i => i.val.description)
          (fun i => send (tally (interchangeArity parameter i.val.n))) ∧
        ∀ i : WidePacket cutoff, cost i ≤ (C * V + 1) * Entry.allowance parameter i ∧
          (i.val.description.count + 1) ^ d ≤ V * AdaptivePacketDirect.volume i.val := by
  obtain ⟨d, C, htask⟩ :=
    PhysicalWalsh.Mint.bounded
      (PhysicalWalsh.Mint.tally
        (Figure.of_spoken (stageArity_realizes cutoff parameter)))
  obtain ⟨V, hV⟩ := packet_description_pow_le_volume d
  refine ⟨d, C, V, htask, fun i => ⟨?_, hV i.val⟩⟩
  have hpoly : C * (i.val.description.count + 1) ^ d ≤
      (C * V) * Entry.allowance parameter i := by
    have h1 := Nat.mul_le_mul_left C (hV i.val)
    have h2 : AdaptivePacketDirect.volume i.val ≤ Entry.allowance parameter i :=
      Nat.le_trans (Nat.le_succ _) (Entry.vol_le_allowance parameter i)
    calc C * (i.val.description.count + 1) ^ d
        ≤ C * (V * AdaptivePacketDirect.volume i.val) := h1
      _ = (C * V) * AdaptivePacketDirect.volume i.val := by ring
      _ ≤ (C * V) * Entry.allowance parameter i := Nat.mul_le_mul_left _ h2
  have htally : size (tally (interchangeArity parameter i.val.n)) ≤
      Entry.allowance parameter i := by
    have hm : 1 ≤ (2 + interchangeArity parameter i.val.n) ^ 100000 :=
      Nat.one_le_pow _ _ (by omega)
    have hpow := Nat.le_self_pow (show 100000 ≠ 0 by omega)
      (2 + interchangeArity parameter i.val.n)
    have hscale : (2 + interchangeArity parameter i.val.n) ^ 100000 ≤
        Entry.scale parameter i 100000 :=
      Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    have hle : size (tally (interchangeArity parameter i.val.n)) ≤
        (2 + interchangeArity parameter i.val.n) ^ 100000 := by
      rw [size_tally, tally_length]
      have h2 : 2 * interchangeArity parameter i.val.n + 1 ≤
          2 * (2 + interchangeArity parameter i.val.n) := by omega
      have h3 : 2 * (2 + interchangeArity parameter i.val.n) ≤
          (2 + interchangeArity parameter i.val.n) ^ 100000 := by
        calc 2 * (2 + interchangeArity parameter i.val.n)
            ≤ (2 + interchangeArity parameter i.val.n) * (2 + interchangeArity parameter i.val.n) := by
              apply Nat.mul_le_mul_right
              omega
          _ = (2 + interchangeArity parameter i.val.n) ^ 2 := by ring
          _ ≤ (2 + interchangeArity parameter i.val.n) ^ 100000 :=
              Nat.pow_le_pow_right (by omega) (by omega)
      exact h2.trans h3
    exact hle.trans (hscale.trans (Entry.scale_le_allowance parameter i))
  calc C * (i.val.description.count + 1) ^ d +
        size (tally (interchangeArity parameter i.val.n))
      ≤ (C * V) * Entry.allowance parameter i + Entry.allowance parameter i :=
      Nat.add_le_add hpoly htally
    _ = (C * V + 1) * Entry.allowance parameter i := by ring

#print axioms header_task

end
end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
