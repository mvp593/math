/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshInverseOrdinal
import Mathlib.Data.List.GetD

namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.FlatWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.KernelPass
open private querySign from AdaptiveWalshHermite

/-- The two actual repair lists attached to a live packet ordinal. -/
noncomputable def walshInverseSolverOutput {a W k : ℕ} {s : Shape} (part : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (width : s.w = componentBits k)
    (x : Fin (walshShiftCount k) → Data s) (sign : Fin (walshQueryCount k) → ZMod 2)
    (n : ℕ) : List HermiteFraction × List HermiteFraction :=
  let yPx := fun l : Fin (walshRepairChecks k) =>
    Reached.applyAxes hw parent s (List.finRange (a+1))
      (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
  let yX := perDegreeConvertedRow hw (parent := parent) width x
  walshCheckSolveOfPackets part ((tally k, List.ofFn (fun i => sign i == 1)), (tally n,
    (packet (WalshMomentPacket a W) s yPx, packet (WalshMomentPacket a W) s yX)))

/-- Turn the logical collection of stored solver outputs into a degree row.
The default is never used at a live ordinal. -/
def walshInverseSolverPick {k : ℕ} (second : Bool) (i : Fin (walshRepairChecks k))
    (out : List HermiteFraction × List HermiteFraction) : HermiteFraction :=
  (if second then out.2 else out.1).getD i.val hermiteFractionZero

/-- Selecting a column from decoded lists agrees exactly with its degree,
with no coercion of the two correction outputs into one another. -/
theorem walshInverseSolverPick_value {k : ℕ} (second : Bool) (i : Fin (walshRepairChecks k))
    (out : List HermiteFraction × List HermiteFraction) (f r : Fin (walshRepairChecks k) → ℚ)
    (h : (out.1.map hermiteFractionValue, out.2.map hermiteFractionValue) = (List.ofFn f,List.ofFn r)) :
    hermiteFractionValue (walshInverseSolverPick second i out) = if second then r i else f i := by
  have h₁ := congrArg Prod.fst h
  have h₂ := congrArg Prod.snd h
  change out.1.map hermiteFractionValue = List.ofFn f at h₁
  change out.2.map hermiteFractionValue = List.ofFn r at h₂
  cases second
  · simp only [walshInverseSolverPick, Bool.false_eq_true, ite_false]
    rw [← List.getD_map out.1 hermiteFractionZero hermiteFractionValue, h₁]
    simp [i.isLt]
  · simp only [walshInverseSolverPick, ite_true]
    rw [← List.getD_map out.2 hermiteFractionZero hermiteFractionValue, h₂]
    simp [i.isLt]

/-- The degree selector inherits validity when the solver lists are valid. -/
theorem walshInverseSolverPick_valid {k : ℕ} (second : Bool) (i : Fin (walshRepairChecks k))
    (out : List HermiteFraction × List HermiteFraction)
    (h₁ : ∀ q ∈ out.1, hermiteFractionValid q) (h₂ : ∀ q ∈ out.2, hermiteFractionValid q) :
    hermiteFractionValid (walshInverseSolverPick second i out) := by
  have hg (L : List HermiteFraction) (h : ∀ q ∈ L, hermiteFractionValid q) :
      hermiteFractionValid (L.getD i.val hermiteFractionZero) := by
    by_cases hi : i.val < L.length
    · have hh : L.getD i.val hermiteFractionZero = L[i.val] := by simp [hi]
      rw [hh]
      exact h _ (List.getElem_mem hi)
    · have hh : L.getD i.val hermiteFractionZero = hermiteFractionZero := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi)]
      rw [hh]
      change 0 < 1
      decide
  cases second
  · exact hg out.1 h₁
  · exact hg out.2 h₂

/-- The exact correction at one ordinal, in the same two-output order as the
packet solver. -/
noncomputable def walshInverseExactOutput {a k : ℕ} {s : Shape} (part : Bool)
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (g : ℕ) (t : Fin s.suff) (z : NodeAddress a s) :=
  binaryHermiteCorrection (fun b => (b.val : ℚ))
    (generatedWalshRepairPredictorValue k sign) (querySign sign : ℚ)
    (walshTapeRepairEmbedding k sign) (walshTapeRepairPositions_fit k sign)
    ((fun i => walshRationalWeightedCheck part width x sign i g t z),
     (fun i => if part then walshLiveCheckRe width x i g t z else walshLiveCheckIm width x i g t z))

set_option maxHeartbeats 1500000 in
/-- Every selected live inverse coefficient has a valid fraction, a concrete
exact reference of magnitude at most `2^(23k)`, and error at most `2^(-58k)`. -/
theorem walshInverseSolverRows_coord {a W k : ℕ} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (g : ℕ) (hg : g < groups W s) (t : Fin s.suff) (z : NodeAddress a s)
    (i : Fin (walshRepairChecks k)) :
    let out := walshInverseSolverOutput part hw parent width x sign (rowPos a s g z t)
    let q := walshInverseSolverPick second i out
    let e := walshInverseExactOutput part width x sign g t z
    let v := if second then e.2 i else e.1 i
    hermiteFractionValid q ∧ |v| ≤ (2:ℚ)^(23*k) ∧
      |hermiteFractionValue q - v| ≤ 1 / (2:ℚ)^(58*k) := by
  intro out q e v
  have hl : 0 < s.level := by omega
  let yPx := fun l : Fin (walshRepairChecks k) =>
    Reached.applyAxes hw parent s (List.finRange (a+1))
      (walshPairedRowField a W s width x sign (walshScaledScale k l.val) l.val)
  let yX := perDegreeConvertedRow hw (parent := parent) width x
  let m := laneOrdinal (a := a) (W := W) s hl g hg z t
  have hc := walshCheckSolveOfPackets_correct (a := a) (W := W) (k := k) part sign s hl width yPx yX m
  have hv : hermiteFractionValid q := walshInverseSolverPick_valid second i out hc.1 hc.2.1
  obtain ⟨f, r, hdecode, herr⟩ := walshLivePacketSolve_accuracy_rational part hw parent hacc
    hpos hd hdepth hvol width x sign hx hsrc g hg t z
  have hq : hermiteFractionValue q = if second then r i else f i :=
    walshInverseSolverPick_value second i out f r hdecode
  have hm := walshLiveExactCorrection_headroom part hl hvol width x hsrc sign hx g hg t z i
  have he : |f i - e.1 i| ≤ 1 / (2:ℚ)^(58*k) ∧ |r i - e.2 i| ≤ 1 / (2:ℚ)^(58*k) := herr i
  refine ⟨hv, ?_⟩
  rw [hq]
  cases second
  · exact ⟨hm.1, he.1⟩
  · exact ⟨hm.2, he.2⟩

set_option maxHeartbeats 1500000 in
/-- The inverse encoder's three input premises hold simultaneously on the
whole live lane, with no assumptions on out-of-lane records. -/
theorem walshInverseSolverRows_lane {a W k : ℕ} (part second : Bool)
    (hw : 0 < W) (parent : Plan (a+1) W W) (hacc : RunAccurateAt hw parent k)
    {s : Shape} (hpos : 2 ≤ s.level) (hd : W^s.level ∣ s.pref)
    (hdepth : 2^s.level ≤ k) (hvol : count (a+1) s ≤ 2^(2*k))
    (width : s.w = componentBits k) (x : Fin (walshShiftCount k) → Data s)
    (sign : Fin (walshQueryCount k) → ZMod 2) (hx : 4076863488 ≤ Nat.clog 2 (2+k))
    (hsrc : ∀ j, ‖nodeValues (a+1) (fractionBits k) s (x j)‖ ≤ (2 : ℝ)^(16*k))
    (i : Fin (walshRepairChecks k)) (n : ℕ) (hn : n < laneCount a W s) :
    let q := walshInverseSolverPick second i (walshInverseSolverOutput part hw parent width x sign n)
    let d := walshInverseOrdinalDecode a s n
    let e := walshInverseExactOutput part width x sign d.1 d.2.2 d.2.1
    let v := if second then e.2 i else e.1 i
    hermiteFractionValid q ∧ |v| ≤ (2:ℚ)^(23*k) ∧
      |hermiteFractionValue q - v| ≤ 1 / (2:ℚ)^(58*k) := by
  intro q d e v
  have hg : d.1 < groups W s := walshInverseOrdinalDecode_group s (by omega)
    (⟨n, hn⟩ : Fin (laneCount a W s))
  have h := walshInverseSolverRows_coord part second hw parent hacc hpos hd hdepth hvol
    width x sign hx hsrc d.1 hg d.2.2 d.2.1 i
  dsimp only at h
  rw [show rowPos a s d.1 d.2.1 d.2.2 = n from walshInverseOrdinalDecode_sound a s n] at h
  exact h

#print axioms walshInverseSolverRows_lane
#print axioms walshInverseSolverRows_coord
#print axioms walshInverseSolverPick_valid
#print axioms walshInverseSolverPick_value
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
