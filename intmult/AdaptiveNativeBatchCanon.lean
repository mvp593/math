/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierModel
import AdaptiveNativeStageResidue
import AdaptiveNativeLabelWire

namespace AdaptiveTape.NativeFourier.Batch

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot Space
open NativeLabelWire NativeLabelWire.Repair
open AdaptiveTape.NativeTileInject
open AdaptiveTape.NativeLiveFrame.Radices
open AdaptiveTape.NativeFieldZmod

noncomputable section
set_option maxHeartbeats 800000

variable {p : ℕ} [Fact p.Prime]

/-- The residue-buffer entry for one bit: `[born (digit b : ZMod p).val]`.
Crucially `false ↦ [[]]` because `born 0 = []`, whereas the injected
record is `[[false]]`; `true ↦ [[true]]` since `p ≥ 2`. -/
def canonBit (b : Bool) : List Word := [born ((digit b : ZMod p).val)]

/-- Canonicalise one record by the low bit of its first word
(`[] ↦ false`, via `lowBit`), then `canonBit`.  Total on all records;
the conversion identity below is stated on injected buffers. -/
def canonRecord (r : List Word) : List Word :=
  canonBit (p := p) (lowBit (r.headD []))

/-- The buffer canonicalisation `Buffer → Buffer`. -/
def canonBuffer (p : ℕ) [Fact p.Prime] (buf : Buffer) : Buffer :=
  buf.map (canonRecord (p := p))

theorem canonBit_false : canonBit (p := p) false = [[]] := by
  show [born (((digit false : ℕ) : ZMod p).val)] = [[]]
  simp

theorem canonBit_true : canonBit (p := p) true = [[true]] := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have h1 : (((digit true : ℕ) : ZMod p).val) = 1 := by
    show (((1 : ℕ) : ZMod p).val) = 1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hp]
  show [born (((digit true : ℕ) : ZMod p).val)] = [[true]]
  rw [h1]
  have hborn1 : born 1 = [true] := by
    rw [birth (by decide : 0 < 1)]; simp [parity]
  rw [hborn1]

theorem canonRecord_bitWord (b : Bool) :
    canonRecord (p := p) [bitWord b] = canonBit (p := p) b := by
  cases b <;> simp [canonRecord, bitWord, lowBit]

theorem canonRecord_inject_false : canonRecord (p := p) [bitWord false] = [[]] := by
  rw [canonRecord_bitWord]; exact canonBit_false

theorem canonRecord_inject_true : canonRecord (p := p) [bitWord true] = [[true]] := by
  rw [canonRecord_bitWord]; exact canonBit_true

/-- Main identity: canonicalising `inject bs` gives exactly
`residueBuffer (digits p bs)`. -/
theorem canonBuffer_inject (bs : List Bool) :
    canonBuffer p (inject bs) = residueBuffer (digits p bs) := by
  rw [canonBuffer, inject, residueBuffer]
  rw [← List.ofFn_getElem_eq_map bs (fun b => [bitWord b])]
  rw [List.map_ofFn]
  apply List.ext_getElem
  · simp
  · intro i hi₁ hi₂
    have hi : i < bs.length := by simpa using hi₁
    simp only [List.getElem_ofFn, Function.comp_apply]
    show canonRecord (p := p) [bitWord bs[i]] = [born ((digits p bs ⟨i, hi⟩).val)]
    rw [canonRecord_bitWord]
    rfl

/-- Readback through the canonical buffer recovers the digit residues
(even though the bit `false` is stored as the empty born word). -/
theorem canonBuffer_read (bs : List Bool) (i : Fin bs.length) :
    wordValZ p (((canonBuffer p (inject bs))[i.val]?.getD [])[0]?.getD [])
      = digits p bs i := by
  rw [canonBuffer_inject]
  exact residueBuffer_read (digits p bs) i

/-- The per-record canonicalisation is Easy: two `Iter.leader` heads
plus the finite Bool table `canonBit`. -/
theorem canonRecord_easy : Easy (canonRecord (p := p)) := by
  have hhead : Easy (fun r : List Word => r.headD ([] : Word)) :=
    Iter.leader ([] : Word)
  have hlow : Easy (fun w : Word => lowBit w) := by
    have heq : (fun w : Word => lowBit w) = (fun w => w.headD false) := by
      funext w
      cases w with
      | nil => rfl
      | cons b ws => rfl
    rw [heq]
    exact Iter.leader false
  have hbit : Easy (fun r : List Word => lowBit (r.headD ([] : Word))) :=
    hhead.compose hlow
  have htable : Easy (canonBit (p := p)) := Easy.finite _
  exact hbit.compose htable

theorem canonBuffer_easy : Easy (canonBuffer p) :=
  canonRecord_easy.mapping

/-- Length preservation. -/
theorem canonBuffer_length (buf : Buffer) :
    (canonBuffer p buf).length = buf.length := by simp [canonBuffer]

/-- On an empty record the canonicalisation defaults through `false`:
`canonRecord [] = [[]]`, the same born-0 record as for zero. -/
theorem canonRecord_nil : canonRecord (p := p) [] = [[]] := by
  show canonBit (p := p) (lowBit (([] : List Word).headD [])) = [[]]
  rw [show lowBit (([] : List Word).headD []) = false from rfl]
  exact canonBit_false

#print axioms canonBuffer_inject
#print axioms canonBuffer_read
#print axioms canonBuffer_easy
#print axioms canonRecord_easy

end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
