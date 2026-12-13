/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPhysicalSign
import OAI.Computability.IntegerMultiplication.Code.Dup
import OAI.Computability.NearSquareRoot.KernelScaleLayout

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open Matrix
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open private signSlots signSlots_eq signSlots_rect pairedLists wordBankSize from AdaptiveWalshPhysicalSign
open private wordBank_size from AdaptiveWalshSlotTranspose

private def flatSignAddress {a h : ℕ} (x : Addr (a + 1) h) : Word :=
  KernelSelectorAlign.flatBits a (KernelScaleStream.singleColumns (List.ofFn x))

private theorem flatSignAddress_size {a h : ℕ} (x : Addr (a + 1) h) :
    size (flatSignAddress x) = 2 * ((a + 1) * (2 * h)) + 1 := by
  unfold flatSignAddress KernelScaleStream.singleColumns
  rw [size_word, KernelSelectorAlign.flat_length, pairedLists x (KernelScaleStream.split a),
    List.length_ofFn]
  exact congrArg (fun n => 2 * ((a + 1) * n) + 1) (Nat.mul_comm h 2)

private theorem flatSignAddress_cut {a h : ℕ} (x : Addr (a + 1) h) :
    Piecework.segment (List.replicate (a + 1) (tally (2 * h))) (flatSignAddress x) =
      (signSlots x, []) := by
  have dims : (signSlots x).map (tally ∘ List.length) = List.replicate (a + 1) (tally (2 * h)) := by
    rw [signSlots_eq, List.map_ofFn]
    simp only [Function.comp_def, List.length_ofFn, List.ofFn_const, Nat.mul_comm h 2]
  have cut := Piecework.prescribed (signSlots x)
  rw [dims] at cut
  exact cut

private theorem rulerBank_size (A f : ℕ) :
    size (List.replicate A (tally f)) = wordBankSize A f := by
  induction A with
  | zero => simp [wordBankSize, size_nil]
  | succ A ih =>
    rw [List.replicate_succ, size_cons, size_tally, tally_length, ih]
    simp only [wordBankSize, Nat.succ_mul]
    omega

private def flatInputSize (A f : ℕ) : ℕ :=
  (2 * A + 1 + (2 * f + 1) + 1) + (2 * (A * f) + 1) + 1

def walshFlatAddressParseClock (A f : ℕ) : ℕ :=
  let flat := 2 * (A * f) + 1
  let ruler := 2 * f + 1
  let bank := wordBankSize A f
  flatInputSize A f + (A + 1) * ruler +
    (bank + (ruler + flat + 1) + 1) + (ruler + (bank + flat + 1)) +
    (ruler + (bank + 1 + 1) + 1)

/-- Split the actual pinned flat address using runtime arity and slot-width
rulers, retaining the slot width for the zip scan. -/
theorem walshFlatAddressSlots_task :
    let I := (a h : ℕ) × Addr (a + 1) h
    Task (fun i : I => walshFlatAddressParseClock (i.1 + 1) (2 * i.2.1))
        (fun i => send ((tally (i.1 + 1), tally (2 * i.2.1)), flatSignAddress i.2.2))
        (fun i => send (tally (2 * i.2.1), signSlots i.2.2)) := by
  intro I
  let header (i : I) := (tally (i.1 + 1), tally (2 * i.2.1))
  let addr (i : I) := flatSignAddress i.2.2
  let lengthRulers (i : I) := List.replicate (i.1 + 1) (header i).2
  let setup : (Tally × Tally) × Word → (Tally × Tally) × (Tally × Word) :=
    fun p => (p.1,p.1.2,p.2)
  have setupEasy : Easy setup := by unfold setup; fun_prop
  have gen := ((generate (X := Tally)).on header).left (fun i => send ((header i).2, addr i))
  let order : List Tally × (Tally × Word) → Tally × (List Tally × Word) :=
    fun p => (p.2.1,p.1,p.2.2)
  have orderEasy : Easy order := by unfold order; fun_prop
  have cut := (Piecework.easy (X := Bool)).on (fun i => (lengthRulers i, addr i))
  have split := cut.right (fun i => send (header i).2)
  have finish : Easy (fun p : Tally × (List Word × Word) => (p.1,p.2.1)) := by fun_prop
  have prep := (setupEasy.on (fun i => (header i, addr i))).compose
    (gen.conform (fun _ => rfl) (fun _ => rfl)
      (fun i => show Tree.fork
          (send (List.replicate (List.length (header i).1) (header i).2))
          (send ((header i).2, addr i)) =
        send (lengthRulers i, (header i).2, addr i) from by
          simp [lengthRulers, header, tally_length, send_prod]))
  have place := orderEasy.on (fun i => (lengthRulers i,(header i).2,addr i))
  have chunk := (prep.compose place).compose
    (split.conform (fun _ => rfl)
      (fun _ => rfl)
      (fun i => by
        change Tree.fork (send (header i).2)
          (send (Piecework.segment (List.replicate (i.1 + 1) (tally (2 * i.2.1))) (flatSignAddress i.2.2))) =
            send ((header i).2, (signSlots i.2.2, ([] : Word)))
        rw [flatSignAddress_cut]
        rfl))
  have run := chunk.compose (finish.on (fun i => ((header i).2, (signSlots i.2.2, ([] : Word)))))
  apply run.conform _ (fun _ => rfl) (fun _ => rfl)
  intro i
  have slots : size (signSlots i.2.2) = wordBankSize (i.1 + 1) (2 * i.2.1) := by
    have rect (row : Word) (hr : row ∈ signSlots i.2.2) : row.length = 2 * i.2.1 :=
      (signSlots_rect i.2.2 row hr).trans (tally_length _)
    rw [wordBank_size _ _ rect, signSlots_eq, List.length_ofFn]
    rfl
  change size (header i, addr i) + ((header i).1.length + 1) * size (header i).2 +
    size (lengthRulers i, (header i).2, addr i) +
    (size (header i).2 + size (lengthRulers i, addr i)) +
    size ((header i).2, (signSlots i.2.2, ([] : Word))) = _
  simp only [size_prod, slots, header, addr, lengthRulers, tally_length, size_tally,
    flatSignAddress_size, rulerBank_size, size_nil, flatInputSize, walshFlatAddressParseClock]

def walshFlatSignClock (C d A f : ℕ) : ℕ :=
  walshFlatAddressParseClock A f + walshPhysicalSignClock C d A f

def walshFlatSignRoom (C d A f : ℕ) : ℕ :=
  max (flatInputSize A f + walshFlatAddressParseClock A f + wordBankSize A A)
    (walshPhysicalSignRoom C d A f)

/-- Run the flat-address scan and the compact quadratic phase evaluator on
one encoded active address, preserving the coefficient array over parsing. -/
theorem walshFlatAddressQuadraticSign_bounded :
    let I := (a h : ℕ) × Addr (a + 1) h × Matrix (Fin (a + 1)) (Fin (a + 1)) (ZMod 2)
    ∃ C d : ℕ, BoundedTask (fun i : I => walshFlatSignClock C d (i.1 + 1) (2 * i.2.1))
      (fun i => walshFlatSignRoom C d (i.1 + 1) (2 * i.2.1))
      (fun i => send (((tally (i.1 + 1), tally (2 * i.2.1)), flatSignAddress i.2.2.1),
        walshQuadraticRows i.2.2.2))
      (fun i => send (walshTapeQuadraticScalar
        (walshSignColumns (List.ofFn i.2.2.1), walshQuadraticRows i.2.2.2))) := by
  intro I
  have decode := walshFlatAddressSlots_task
  let packet (i : I) : (a h : ℕ) × Addr (a + 1) h := ⟨i.1,i.2.1,i.2.2.1⟩
  let rows (i : I) := walshQuadraticRows i.2.2.2
  have parse := boundedTask_left (BoundedTask.of_time (decode.on packet)) (fun i => send (rows i))
  obtain ⟨C,d,scan⟩ := walshPhysicalQuadraticSign_budget
  have prep := parse.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  refine ⟨C,d,(prep.compose scan).conform (fun _ => rfl) ?_ (fun _ => rfl) (fun _ => rfl)⟩
  intro i
  have coeff : size (rows i) = wordBankSize (i.1 + 1) (i.1 + 1) := by
    obtain ⟨n, hs⟩ := walshQuadraticRows_count i.2.2.2
    change size (walshQuadraticRows i.2.2.2) = _
    rw [wordBank_size _ _ hs, n]
    rfl
  change max (size ((tally (i.1 + 1), tally (2 * i.2.1)), flatSignAddress i.2.2.1) +
    walshFlatAddressParseClock (i.1 + 1) (2 * i.2.1) + size (rows i))
      (walshPhysicalSignRoom C d (i.1 + 1) (2 * i.2.1)) = _
  simp only [size_prod, size_tally, tally_length, flatSignAddress_size, coeff, walshFlatSignRoom,
    flatInputSize]

private theorem flatSignAddress_ordinal (a h : ℕ) (j : Fin (2 ^ ((a + 1) * (2 * h)))) :
    flatSignAddress (KernelScaleLayout.address a h j.val) =
      (phrase ((a + 1) * (2 * h)) j.val).reverse := by
  let bits := (phrase ((a + 1) * (2 * h)) j.val).reverse
  have hw : bits.length = (a + 1) * (2 * h) := by simp [bits, phrase_length]
  have len := KernelSelectorAlign.decode_length a (2 * h) bits hw
  change KernelSelectorAlign.flatBits a
    (KernelScaleStream.singleColumns (List.ofFn (KernelScaleLayout.joinColumns h
      (KernelSelectorAlign.decode a (2 * h) bits)))) = bits
  rw [KernelScaleLayout.singleColumns_join _ len, KernelSelectorAlign.flatBits_decode _ _ _ hw]

/-- The generated scalar is the plan entry at the active ordinal used by
the pinned scale layout. Arity, paired width, and quadratic rows are input. -/
theorem walshFlatOrdinalSign_bounded :
    let I := (a h : ℕ) × Fin (2 ^ ((a + 1) * (2 * h))) ×
      Matrix (Fin (a + 1)) (Fin (a + 1)) (ZMod 2)
    let ordinalAddress (i : I) := KernelScaleLayout.address i.1 i.2.1 i.2.2.1.val
    let scalar (i : I) := walshTapeQuadraticScalar
      (walshSignColumns (List.ofFn (ordinalAddress i)), walshQuadraticRows i.2.2.2)
    (∃ C d : ℕ, BoundedTask (fun i : I => walshFlatSignClock C d (i.1 + 1) (2 * i.2.1))
      (fun i => walshFlatSignRoom C d (i.1 + 1) (2 * i.2.1))
      (fun i => send (((tally (i.1 + 1), tally (2 * i.2.1)),
        (phrase ((i.1 + 1) * (2 * i.2.1)) i.2.2.1.val).reverse), walshQuadraticRows i.2.2.2))
      (fun i => send (scalar i))) ∧
      ∀ i : I, KernelScaleStream.wordValue (scalar i) =
        (signPass (fun y => y ⬝ᵥ (i.2.2.2 *ᵥ y))).eval i.2.1 (0,ordinalAddress i) (0,ordinalAddress i) := by
  intro I ordinalAddress scalar
  constructor
  · obtain ⟨C,d,scan⟩ := walshFlatAddressQuadraticSign_bounded
    let packet (i : I) : (a h : ℕ) × Addr (a + 1) h × Matrix (Fin (a + 1)) (Fin (a + 1)) (ZMod 2) :=
      ⟨i.1,i.2.1,ordinalAddress i,i.2.2.2⟩
    exact ⟨C,d,(scan.on packet).conform (fun _ => rfl) (fun _ => rfl)
      (fun i => by
        change send (((tally (i.1 + 1), tally (2 * i.2.1)),
          flatSignAddress (KernelScaleLayout.address i.1 i.2.1 i.2.2.1.val)), _) = _
        rw [flatSignAddress_ordinal])
      (fun _ => rfl)⟩
  · intro i
    exact walshTapeQuadraticScalar_correct i.2.2.2 (ordinalAddress i)

#print axioms walshFlatAddressQuadraticSign_bounded
#print axioms walshFlatOrdinalSign_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
