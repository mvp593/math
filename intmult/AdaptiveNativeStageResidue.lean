/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSceneInputs
import AdaptiveNativeTileSizes
import OAI.Computability.IntegerMultiplication.Carry.Shrink
import Mathlib.Data.ZMod.Basic

namespace AdaptiveTape.NativeLiveFrame.Radices

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeMergeDims NativeStrideGather InterchangeFrameExec InterchangePivotHeader
open AdaptiveTape.NativeFieldZmod

noncomputable section
set_option maxHeartbeats 1500000

variable {n p : ℕ} [NeZero p] (x : Fin n → ZMod p)

/-- Canonical singleton bit-word buffer: record `i` is `[born (x i).val]`,
the minimal little-endian bit word of the least residue of `x i`. -/
def residueBuffer : Buffer :=
  List.ofFn (fun i => [(born (x i).val : Word)])

/-- The buffer has exactly `n` records. -/
theorem residueBuffer_length : (residueBuffer x).length = n := by
  simp [residueBuffer]

/-- Every record is a singleton (the `Data.one` shape used by Repair). -/
theorem residueBuffer_record_length {r : List Word} (hr : r ∈ residueBuffer x) :
    r.length = 1 := by
  simp only [residueBuffer, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  simp

/-- Every record satisfies `RecordBound 1 p`: one word, of length
`≤ (x i).val ≤ p` by `birthLen` and `ZMod.val_lt` (needs `[NeZero p]`). -/
theorem residueBuffer_recordBound {r : List Word} (hr : r ∈ residueBuffer x) :
    AdaptiveTape.NativeTileSizes.RecordBound 1 p r := by
  simp only [residueBuffer, List.mem_ofFn] at hr
  obtain ⟨i, rfl⟩ := hr
  refine ⟨by simp, ?_⟩
  intro wd hwd
  simp only [List.mem_singleton] at hwd
  rw [hwd]
  exact le_of_lt ((birthLen (x i).val).trans_lt (ZMod.val_lt (x i)))

/-- The canonical word of a residue reads back exactly in `ZMod p`:
`wordValZ p (born z.val) = z`, via `birthValue` and `ZMod.natCast_zmod_val`. -/
theorem wordValZ_born_val (z : ZMod p) : wordValZ p (born z.val) = z := by
  show ((value (born z.val) : ℕ) : ZMod p) = z
  rw [birthValue]
  exact ZMod.natCast_zmod_val z

/-- The exact padded read used by `Repair.Data.atZ` (and hence the
`lifted` read in `AdaptiveNativeRepairSpectrum`):
`wordValZ p (((residueBuffer x)[i]?.getD [])[0]?.getD []) = x i`. -/
theorem residueBuffer_read (i : Fin n) :
    wordValZ p (((residueBuffer x)[i.val]?.getD [])[0]?.getD []) = x i := by
  have hi : i.val < (residueBuffer x).length := by
    rw [residueBuffer_length]; exact i.isLt
  have hget : (residueBuffer x)[i.val]?.getD [] = [(born (x i).val : Word)] := by
    rw [List.getElem?_eq_getElem hi]
    simp [residueBuffer, List.getElem_ofFn]
  rw [hget]
  simp only [List.getElem?_cons_zero, Option.getD_some]
  exact wordValZ_born_val (x i)

/-- Corollary in the exact form consumed by Repair: for every repair
`Data` over modulus word `a.p` with `value a.p = p`, the `atZ` read of the
residue buffer at `i.val` is exactly the argument `x i`. -/
theorem residueBuffer_atZ (a : AdaptiveTape.NativeLabelWire.Repair.Data)
    (ha : value a.p = p) (i : Fin n) :
    a.atZ (residueBuffer x) i.val =
      (Eq.ndrec (motive := fun q : ℕ => ZMod q) (x i) ha.symm) := by
  unfold AdaptiveTape.NativeLabelWire.Repair.Data.atZ
  subst ha
  exact residueBuffer_read x i

#print axioms residueBuffer_length
#print axioms residueBuffer_recordBound
#print axioms residueBuffer_read
#print axioms residueBuffer_atZ

end
end AdaptiveTape.NativeLiveFrame.Radices
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
