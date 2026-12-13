/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeJoinMint
import AdaptiveNativeJoinFront
import AdaptiveNativeJoinPair
import AdaptiveNativeJoinRaw
import AdaptiveNativePhysicalCoeff
import AdaptiveNativeJoinScan
import AdaptiveNativeJoinTail
import AdaptiveNativeJoinOrder
import AdaptiveNativeJoinCompose
import AdaptiveNativeGoodSlice

namespace AdaptiveTape.NativeGood
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot
noncomputable section
set_option maxHeartbeats 1200000
abbrev Query := {m : ℕ // 2 ≤ m}

def table (m : ℕ) :=
  let d := Nat.clog 2 m
  let v := 6*d
  let raw := List.ofFn (fun r : Fin ((2^d)^v) => phrase (d*v) r.val)
  nativeCoeffShiftRows ((q m,List.ofFn (fun i : Fin m => phrase d i.val)),
    physicalCoeffScan ((tally d,tally v),raw))

private theorem ruler :
    ∃ C e : ℕ,
      let budget (m : Query) := C * (rows m.val + 1)^e
      let z (m : Query) := send (tally (Nat.clog 2 m.val),tally (6 * Nat.clog 2 m.val))
      BoundedTask budget budget z z := by
  refine ⟨10,1,?_⟩
  let z (m : Query) := send (tally (Nat.clog 2 m.val),tally (6 * Nat.clog 2 m.val))
  refine (BoundedTask.of_time (Task.self (b := fun _ : Query => 0) (p := z))).mono
    (fun _ => Nat.zero_le _) ?_
  intro m
  have hl : Nat.clog 2 m.val * (6 * Nat.clog 2 m.val) ≤ rows m.val :=
    (physicalScale_bounds m.property).2.1
  have hd : 0 < Nat.clog 2 m.val := Nat.clog_pos (by decide) m.property
  have hv := (Nat.le_mul_of_pos_left _ hd).trans hl
  change size (tally (Nat.clog 2 m.val),tally (6 * Nat.clog 2 m.val)) + 0 ≤ _
  simp only [size_prod,size_tally,tally_length,pow_one]; omega

/-- One tape command enumerates all rows from the arity alone. The shared
modulus and evaluation points are generated once, not supplied as advice. -/
theorem table_task : ∃ C e : ℕ,
    let budget (m : Query) := C * (rows m.val + 1)^e
    BoundedTask budget budget (fun m => send (tally m.val)) (fun m => send (table m.val)) := by
  let R := fun m : Query => rows m.val
  have raw := nativeJoinRaw_bounded_of_raw rawPhraseRows rawPhraseRows_bounded rawPhraseRows_correct
  have words := boundedTask_fork_pair_poly (R := R) ruler raw
  have chopped := boundedTask_poly_compose (R := R) words physicalCoeffScan_join_bounded
  have both := boundedTask_fork_pair_poly (R := R) nativeJoinFront_bounded chopped
  have prepared := boundedTask_poly_compose (R := R) nativeJoinMint_bounded both
  exact boundedTask_poly_compose (R := R) prepared nativeJoinTail_bounded

theorem table_eq (m : Query) :
    let g := binaryWordPolynomial (q m.val)
    let h := q_spec m.property
    letI : Fact (Irreducible g) := ⟨h.2.1⟩
    let d := Nat.clog 2 m.val
    let v := 6*d
    let hpos : 0 < g.natDegree := h.2.2.1.symm ▸ Nat.clog_pos (by decide : 1 < 2) m.property
    let hm : m.val ≤ 2 ^ g.natDegree := by rw [h.2.2.1]; exact Nat.le_pow_clog (by decide) _
    table m.val = List.ofFn (fun r : Fin ((2^d)^v) => List.ofFn (fun j : Fin m.val =>
      predictorShift (shiftFieldProject h.1 ⟨0,hpos⟩) (shiftFieldNodes h.1 hm)
        (shiftFieldRowOrder h.1 v (r.cast (by rw [h.2.2.1]))) j == 1)) := by
  intro g h d v hpos hm
  letI : Fact (Irreducible g) := ⟨h.2.1⟩
  exact nativeCoeffShiftRows_joinOrder (g := g) (q := q m.val) (v := v) h.1 h.2.2.1 hpos hm h.2.2.2 rfl

#print axioms table_task
#print axioms table_eq
end
end AdaptiveTape.NativeGood
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
