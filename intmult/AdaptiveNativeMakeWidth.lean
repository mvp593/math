/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStageResidue
import AdaptiveNativeStageMint

namespace AdaptiveTape.NativeLiveFrame.Radices

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open NativeLabelWire

/-- Every word in the residue buffer `residueBuffer x` has length
`≤ Nat.clog 2 (m + 2) + 2`, provided `p ≤ m + 2`.  Each such word is
`born (x i).val` for some `i`, and `(x i).val < p ≤ m + 2`, so
`AdaptiveNativeStagePrime.born_length_le_clog_add_one` gives
`(born (x i).val).length ≤ Nat.clog 2 (m + 2) + 1 ≤ Nat.clog 2 (m + 2) + 2`. -/
theorem residueBuffer_word_length_le {n m p : ℕ} [NeZero p] (x : Fin n → ZMod p)
    (hp : p ≤ m + 2) {r : List Word} (hr : r ∈ residueBuffer x)
    {z : Word} (hz : z ∈ r) :
    List.length z ≤ Nat.clog 2 (m + 2) + 2 := by
  simp only [residueBuffer, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  simp only [List.mem_singleton] at hz
  rw [hz]
  have hval : (x i).val ≤ m + 2 := by
    have hlt : (x i).val < p := ZMod.val_lt (x i)
    omega
  have h1 := AdaptiveNativeStagePrime.born_length_le_clog_add_one (x i).val
  have h2 : Nat.clog 2 (x i).val ≤ Nat.clog 2 (m + 2) :=
    Nat.clog_mono_right 2 hval
  omega

#print axioms residueBuffer_word_length_le

end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
