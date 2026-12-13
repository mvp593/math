/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedGuards
import AdaptiveWalshVisitCheckProjection
import AdaptiveWalshLocalCheckSolve

/-! An actual check column is read at one common physical frequency, from
both returned parent words. No pinned arithmetic, or fictitious `Data` row,
is needed to identify the packet fractions. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode PhysicalWalsh KernelPass
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical LevelRecursion
open VisitSplice VisitPlacement VisitAxisProjection VisitCheckProjection
open private degree from AdaptiveWalshScheduledChecks
open private asRecord from AdaptiveWalshMomentPacket
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
open private querySign from AdaptiveWalshHermite
noncomputable section
set_option maxHeartbeats 900000

abbrev Check (k : ℕ) := Fin (walshRepairChecks k)
abbrev Shift (k : ℕ) := Fin (walshShiftCount k)
abbrev Place (p : Parent) := (Fin (groups (W p.k) p.s) × WalshFilmLabel p.k) ×
  Addr (A p.k) (H p.k p.s) × Fin p.s.suff

variable {p : Parent}

def slot (a : Place p) (b : Shift p.k) : Fin (count (A p.k) p.s) :=
  projectionSlot p.hl p.hd a.1.1 a.2.2 a.1.2 b a.2.1

def checkSlot (a : Place p) (l : Check p.k) := slot a (degree l)

def column (x : p.Bank) (a : Place p) : List Dusk.Pair :=
  List.ofFn fun l => Dusk.mark (x (checkSlot a l))

/-- Exact byte positions in the `p.words` produced by `conversion`. -/
theorem column_from_words (x : p.Bank) (a : Place p) : column x a =
    List.ofFn fun l => (p.words x)[(checkSlot a l).val]'(by
      rw [Parent.words,List.length_ofFn]; exact (checkSlot a l).isLt) := by
  simp only [Parent.words, List.getElem_ofFn, column, Function.comp_apply]

def sample (part : Bool) (x : p.Bank) (a : Place p) (l : Check p.k) : HermiteFraction :=
  walshLiveSampleFraction (walshCompensatedSampleDenominator p.k l.val)
    (walshLiveSampleWord part (Dusk.mark (x (checkSlot a l))))

def converted (prog : p.Programs) (src : CoreSource) (x : p.Bank) :=
  (p.serialChecks src).foldl (p.advance prog) x

/-- The actual axis fold (finRange order), with every reply feeding the next
operand. Disjoint roles of other labels and degrees do not enter the read. -/
theorem sample_converted (part : Bool) (prog : p.Programs) (src : CoreSource) (x : p.Bank)
    (a : Place p) (l : Check p.k) :
    sample part (converted prog src x) a l =
      walshLiveSampleFraction (walshCompensatedSampleDenominator p.k l.val)
        (walshLiveSampleWord part (Dusk.mark
          (((List.finRange (A p.k)).map fun i => (src,i,role a.1.2 (degree l))).foldl
            (fun Y v => chartStep p prog v Y) (selectedChart p x a.1.2 (degree l))
            (a.1.1,a.2.1,a.2.2)))) := by
  unfold sample converted checkSlot slot
  rw [serialChecks_projectionSlot_on prog src x]
  rfl

/-- We can use *any* physical axis as the compact ordinal chart. It fixes
the representation of all returned rows, not which arithmetic ran last. -/
def ordinalAt (α : Fin (A p.k)) (a : Place p) : Fin (laneCount (A p.k-1) (W p.k) p.s) :=
  ⟨(visitChart p.hl α (a.1.1,a.2.1,a.2.2)).val, by
    unfold laneCount
    rw [Nat.sub_add_cancel (arity_pos p.k), ← child_count p.s α p.hl]
    exact (visitChart p.hl α (a.1.1,a.2.1,a.2.2)).isLt⟩

def rows (width : p.s.w = componentBits p.k) (α : Fin (A p.k))
    (x : p.Bank) (lab : WalshFilmLabel p.k) (l : Check p.k) : Data p.s :=
  bankToData width (x ∘ childLaneEmb p.s p.hl p.hd α (role lab (degree l)))

theorem rows_at (width : p.s.w = componentBits p.k) (α : Fin (A p.k)) (x : p.Bank)
    (a : Place p) (l : Check p.k) :
    asRecord width (rows width α x a.1.2 l (ordinalAt α a).val) = x (checkSlot a l) := by
  unfold rows ordinalAt asRecord
  rw [bankToData_val, Function.comp_apply, visitChart_read, cast_cast]
  rfl

theorem packet_sample (width : p.s.w = componentBits p.k) (α : Fin (A p.k)) (part : Bool)
    (x : p.Bank) (a : Place p) (l : Check p.k) :
    walshPacketCheckEntry part p.s width (rows width α x a.1.2) l (ordinalAt α a) =
      sample part x a l := by
  simp only [walshPacketCheckEntry,walshRowOfData,List.getElem_ofFn,rows_at,sample]

theorem packet_column (width : p.s.w = componentBits p.k) (α : Fin (A p.k))
    (x : p.Bank) (a : Place p) :
    walshLocalMarkColumn width (rows width α x a.1.2) (ordinalAt α a) = column x a := by
  simp only [walshLocalMarkColumn,rows_at,column]

def solveInput (sign : Fin (walshQueryCount p.k) → ZMod 2) (yPx yX : p.Bank) (a : Place p) :
    (ℕ × Word) × WalshLocalCheckInput :=
  ((p.k,List.ofFn fun i => sign i == 1),
    (walshCheckCounters p.k,column yPx a,column yX a))

def solve (part : Bool) (sign : Fin (walshQueryCount p.k) → ZMod 2)
    (yPx yX : p.Bank) (a : Place p) :=
  walshLocalCheckSolve part (solveInput sign yPx yX a)

def correction {k : ℕ} (sign : Fin (walshQueryCount k) → ZMod 2) :=
  binaryHermiteCorrection (fun b => (b.val : ℚ)) (generatedWalshRepairPredictorValue k sign)
    (querySign sign : ℚ) (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)

/-- Exact solver fractions of the two bank columns. `part=true` takes the
real component of *both*; `part=false` takes the imaginary component of both. -/
theorem solve_correct (width : p.s.w = componentBits p.k) (part : Bool)
    (sign : Fin (walshQueryCount p.k) → ZMod 2) (yPx yX : p.Bank) (a : Place p) :
    let out := solve part sign yPx yX a
    let expected := correction sign (hermiteFractionValue ∘ sample part yPx a,
      hermiteFractionValue ∘ sample part yX a)
    (∀ q ∈ out.1, hermiteFractionValid q) ∧ (∀ q ∈ out.2, hermiteFractionValid q) ∧
      (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) =
        (List.ofFn expected.1, List.ofFn expected.2) := by
  let α : Fin (A p.k) := ⟨0,arity_pos _⟩
  have h := walshCheckSolveOfPackets_correct part sign p.s p.hl width
    (rows width α yPx a.1.2) (rows width α yX a.1.2) (ordinalAt α a)
  dsimp only at h
  rw [walshLocalCheckSolve_eq_packets part p.hl width,packet_column,packet_column] at h
  simp only [packet_sample] at h
  exact h

#print axioms column_from_words
#print axioms sample_converted
#print axioms packet_sample
#print axioms packet_column
#print axioms solve_correct
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
