/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedAddressSign
import AdaptiveWalshTapeQuadraticBudget
import AdaptiveWalshSlotTranspose
import BoundedStages

namespace AdaptiveTape

open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open private axes from AdaptiveWalshChargedPlans
open private fieldWord from AdaptiveWalshTapeQuadraticPhase
open private largestColumn from AdaptiveWalshTapeQuadraticBudget
open private wordBank_size from AdaptiveWalshSlotTranspose

private theorem bitStreams_ofFn {f : ℕ} (a : ℕ) (u : Fin f → Fin (a + 1) → Bool) :
    KernelSelectorAlign.bitStreams a (List.ofFn fun k => KernelSelectorAlign.ofFn a (u k)) =
      List.ofFn (fun j => List.ofFn (fun k => u k j)) := by
  induction a with
  | zero =>
    rw [List.ofFn_succ]
    rfl
  | succ a ih =>
    rw [List.ofFn_succ]
    simp only [KernelSelectorAlign.bitStreams, KernelSelectorAlign.ofFn, List.map_ofFn, Function.comp_def]
    rw [ih (fun k j => u k j.succ)]

private theorem pairedLists {X Y : Type} {h : ℕ} (x : Fin h → X) (f : X → Fin 2 → Y) :
    (List.ofFn x).flatMap (fun z => [f z 0, f z 1]) =
      List.ofFn (fun k : Fin (h * 2) => f (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2) := by
  let g (k : Fin (h * 2)) := f (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2
  have flat : List.ofFn g = (List.ofFn fun i : Fin h => List.ofFn fun j : Fin 2 =>
      g (finProdFinEquiv (i, j))).flatten := by
    simpa only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_comm, Nat.mul_comm] using List.ofFn_mul g
  change _ = List.ofFn g
  rw [flat]
  simp only [List.flatMap_def, List.map_ofFn, Function.comp_def, g, Equiv.symm_apply_apply]
  congr 1

private def signSlots {a h : ℕ} (x : Addr (a + 1) h) : List Word :=
  KernelSelectorAlign.bitStreams a (KernelScaleStream.singleColumns (List.ofFn x))

private def signBits {a h : ℕ} (x : Addr (a + 1) h) (k : Fin (h * 2)) (j : Fin (a + 1)) :=
  letterAt (x (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2 j == 1

private theorem signSlots_eq {a h : ℕ} (x : Addr (a + 1) h) :
    signSlots x = List.ofFn (fun j => List.ofFn (fun k => signBits x k j)) := by
  unfold signSlots KernelScaleStream.singleColumns
  rw [pairedLists x (KernelScaleStream.split a)]
  exact bitStreams_ofFn a (signBits x)

private theorem signSlots_transpose {a h : ℕ} (x : Addr (a + 1) h) :
    walshSlotTranspose (tally (2 * h), signSlots x) = walshSignColumns (List.ofFn x) := by
  have single : walshSignColumns (List.ofFn x) = List.ofFn (fun k => List.ofFn (signBits x k)) :=
    pairedLists x (fun c j => fieldWord (letterAt c j))
  rw [show 2 * h = h * 2 by omega, signSlots_eq, walshSlotTranspose_ofFn, single]

private theorem signSlots_rect {a h : ℕ} (x : Addr (a + 1) h) :
    ∀ row ∈ signSlots x, row.length = (tally (2 * h)).length := by
  intro row hr
  rw [signSlots_eq] at hr
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
  rw [List.length_ofFn, tally_length, Nat.mul_comm]

private def wordBankSize (count width : ℕ) : ℕ := count * (2 * width + 2) + 1

private theorem largestColumn_ofFn_le {f A : ℕ} (u : Fin f → Fin A → Bool) :
    largestColumn (List.ofFn fun i => List.ofFn (u i)) ≤ 2 * A + 1 := by
  induction f with
  | zero => simp [largestColumn]
  | succ f ih =>
    rw [List.ofFn_succ]
    apply max_le
    · rw [size_word, List.length_ofFn]
    · exact ih (fun i => u i.succ)

private theorem signColumns_shape {a h : ℕ} (x : Addr (a + 1) h) :
    let columns := walshSignColumns (List.ofFn x)
    columns.length = 2 * h ∧ size columns = wordBankSize (2 * h) (a + 1) ∧
      largestColumn columns ≤ 2 * (a + 1) + 1 := by
  dsimp only
  rw [show walshSignColumns (List.ofFn x) = List.ofFn (fun k => List.ofFn (signBits x k)) from
    pairedLists x (fun c j => fieldWord (letterAt c j))]
  have rect (row : Word) (hr : row ∈ List.ofFn (fun k => List.ofFn (signBits x k))) :
      row.length = a + 1 := by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hr
    exact List.length_ofFn
  rw [wordBank_size _ _ rect, List.length_ofFn]
  exact ⟨Nat.mul_comm h 2, congrArg (fun f => wordBankSize f (a + 1)) (Nat.mul_comm h 2),
    largestColumn_ofFn_le _⟩

private def signColumnBudget (C d A : ℕ) : ℕ :=
  let base := 2 * A + 1 + wordBankSize A A + 4
  base + C * (base + 1) ^ d + 2

private def signTransposeInput (A f : ℕ) : ℕ := 2 * f + 1 + wordBankSize A f + 1

private def signTransposeClock (A f : ℕ) : ℕ := 4 * (A + 1) * (signTransposeInput A f + 1)

private def signEvaluationInput (A f : ℕ) : ℕ := wordBankSize f A + wordBankSize A A + 1

def walshPhysicalSignClock (C d A f : ℕ) : ℕ :=
  signTransposeClock A f + (3 * signEvaluationInput A f + (f + 1) * signColumnBudget C d A) + 1

def walshPhysicalSignRoom (C d A f : ℕ) : ℕ :=
  max (max (signTransposeInput A f + signTransposeClock A f + wordBankSize A A)
    (4 * signEvaluationInput A f + signColumnBudget C d A)) 2

/-- A single command evaluates a quadratic phase on the slot-major
physical layout, with the live coefficient array saved across the transpose. -/
theorem walshPhysicalQuadraticSign_budget :
    ∃ C d : ℕ,
      let I := (a h : ℕ) × Addr (a + 1) h × Matrix (Fin (a + 1)) (Fin (a + 1)) (ZMod 2)
      BoundedTask (fun i : I => walshPhysicalSignClock C d (i.1 + 1) (2 * i.2.1))
        (fun i => walshPhysicalSignRoom C d (i.1 + 1) (2 * i.2.1))
        (fun i => send ((tally (2 * i.2.1), signSlots i.2.2.1), walshQuadraticRows i.2.2.2))
        (fun i => send (walshTapeQuadraticScalar
          (walshSignColumns (List.ofFn i.2.2.1), walshQuadraticRows i.2.2.2))) := by
  let I := (a h : ℕ) × Addr (a + 1) h × Matrix (Fin (a + 1)) (Fin (a + 1)) (ZMod 2)
  let toRect (i : I) :
      {p : Tally × List Word // ∀ row ∈ p.2, row.length = p.1.length} :=
    ⟨(tally (2 * i.2.1), signSlots i.2.2.1), signSlots_rect i.2.2.1⟩
  let q (i : I) := walshQuadraticRows i.2.2.2
  let cols (i : I) := walshSignColumns (List.ofFn i.2.2.1)
  let middle (i : I) := (cols i, q i)
  have transpose := BoundedTask.of_time (walshSlotTranspose_task.on toRect)
  have framed := boundedTask_left transpose (fun i => send (q i))
  obtain ⟨C,d,sign⟩ := walshTapeQuadraticAddress_bounded
  have signRun := sign.on middle
  have finish : Easy (fun b : Bool => (b, [true], ([] : Tally))) := by fun_prop
  have pack := (BoundedTask.of_time finish).on (fun i => walshTapeQuadraticAddress (middle i))
  have outputEq (i : I) : walshSlotTranspose (toRect i).val = cols i :=
    signSlots_transpose i.2.2.1
  have asPair : BoundedTask _ _
      (fun i => send ((toRect i).val, q i)) (fun i => send (middle i)) :=
    framed.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun i => by rw [send_prod, outputEq])
  have run := (asPair.compose signRun).compose pack
  let trClock (i : I) := 4 * ((toRect i).val.2.length + 1) * (size (toRect i).val + 1)
  let base (i : I) := largestColumn (cols i) + size (q i) + 4
  let columnBudget (i : I) := base i + C * (base i + 1) ^ d + 2
  have slotCount (i : I) : (toRect i).val.2.length = i.1 + 1 := by
    change (signSlots i.2.2.1).length = _
    rw [signSlots_eq, List.length_ofFn]
  have inputSize (i : I) : size (toRect i).val = signTransposeInput (i.1 + 1) (2 * i.2.1) := by
    have slotWidth (row : Word) (hr : row ∈ (toRect i).val.2) : row.length = 2 * i.2.1 :=
      ((toRect i).property row hr).trans (tally_length _)
    rw [size_prod, wordBank_size _ _ slotWidth, slotCount, size_tally, tally_length]
    rfl
  have coefficientSize (i : I) : size (q i) = wordBankSize (i.1 + 1) (i.1 + 1) := by
    obtain ⟨n, rows⟩ := walshQuadraticRows_count i.2.2.2
    change size (walshQuadraticRows i.2.2.2) = _
    rw [wordBank_size _ _ rows, n]
    rfl
  have trCost (i : I) : trClock i = signTransposeClock (i.1 + 1) (2 * i.2.1) := by
    dsimp only [trClock, signTransposeClock]
    rw [slotCount, inputSize]
  have evalSize (i : I) : size (middle i) = signEvaluationInput (i.1 + 1) (2 * i.2.1) := by
    change size (cols i, q i) = _
    rw [size_prod, (signColumns_shape i.2.2.1).2.1, coefficientSize]
    rfl
  have phaseCost (i : I) : columnBudget i ≤ signColumnBudget C d (i.1 + 1) := by
    have baseCost : base i ≤ 2 * (i.1 + 1) + 1 + wordBankSize (i.1 + 1) (i.1 + 1) + 4 := by
      dsimp only [base]
      rw [coefficientSize]
      exact Nat.add_le_add_right (Nat.add_le_add_right (signColumns_shape i.2.2.1).2.2 _) _
    exact Nat.add_le_add_right (Nat.add_le_add baseCost
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ baseCost) _))) _
  have bitSize (b : Bool) : size b = 1 := by cases b <;> rfl
  refine ⟨C,d,run.mono ?_ ?_⟩
  · intro i
    change trClock i + (3 * size (middle i) + ((cols i).length + 1) * columnBudget i) +
      size (walshTapeQuadraticAddress (middle i)) ≤ _
    rw [trCost, evalSize, (signColumns_shape i.2.2.1).1, bitSize]
    exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (phaseCost i)) _) _) _
  · intro i
    change max (max (size (toRect i).val + trClock i + size (q i))
      (4 * size (middle i) + columnBudget i))
        (size (walshTapeQuadraticAddress (middle i)) + size (walshTapeQuadraticAddress (middle i))) ≤ _
    rw [inputSize, trCost, coefficientSize, evalSize, bitSize]
    exact max_le_max (max_le_max le_rfl (Nat.add_le_add_left (phaseCost i) _)) le_rfl

theorem walshPhysicalQuadraticSign_bounded :
    ∃ (time space : (a h : ℕ) → Addr (a + 1) h →
        Matrix (Fin (a + 1)) (Fin (a + 1)) (ZMod 2) → ℕ),
      let I := (a h : ℕ) × Addr (a + 1) h × Matrix (Fin (a + 1)) (Fin (a + 1)) (ZMod 2)
      BoundedTask (fun i : I => time i.1 i.2.1 i.2.2.1 i.2.2.2)
        (fun i => space i.1 i.2.1 i.2.2.1 i.2.2.2)
        (fun i => send ((tally (2 * i.2.1), signSlots i.2.2.1), walshQuadraticRows i.2.2.2))
        (fun i => send (walshTapeQuadraticScalar
          (walshSignColumns (List.ofFn i.2.2.1), walshQuadraticRows i.2.2.2))) := by
  obtain ⟨C,d,h⟩ := walshPhysicalQuadraticSign_budget
  exact ⟨fun a h _ _ => walshPhysicalSignClock C d (a + 1) (2 * h),
    fun a h _ _ => walshPhysicalSignRoom C d (a + 1) (2 * h), h⟩

#print axioms walshPhysicalQuadraticSign_budget
#print axioms walshPhysicalQuadraticSign_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
