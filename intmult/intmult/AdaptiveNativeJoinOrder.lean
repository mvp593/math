/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalRow
import AdaptiveNativePhysicalPoly
import AdaptiveNativePhysicalScan
import AdaptiveNativePhysicalRank

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open Polynomial OAI.Computability.NearSquareRoot

theorem nativeCoeffShiftRows_joinOrder
    {g : (ZMod 2)[X]} {m v d : ℕ} {q : Word} [Fact (Irreducible g)]
    (hg : g.Monic) (hd : g.natDegree = d) (hpos : 0 < g.natDegree)
    (hm : m ≤ 2 ^ g.natDegree)
    (hq_len : q.length = d + 1) (hq_poly : binaryWordPolynomial q = g) :
    let raw : List Word :=
      List.ofFn (fun r : Fin ((2 ^ d) ^ v) => phrase (d * v) r.val)
    let input : (Word × List Word) × List (List Word) :=
      ((q, List.ofFn (fun i : Fin m => phrase d i.val)),
        physicalCoeffScan ((tally d, tally v), raw))
    nativeCoeffShiftRows input =
      List.ofFn
        (fun r : Fin ((2 ^ d) ^ v) =>
          List.ofFn
            (fun j : Fin m =>
              predictorShift (shiftFieldProject hg ⟨0, hpos⟩)
                  (shiftFieldNodes hg hm)
                  (shiftFieldRowOrder hg v (r.cast (by rw [← hd])))
                  j == 1)) := by
  subst hd
  intro raw input
  have hscan : physicalCoeffScan ((tally g.natDegree, tally v), raw) =
      List.ofFn
        (fun r : Fin ((2 ^ g.natDegree) ^ v) =>
          List.ofFn
            (fun i : Fin v =>
              phrase g.natDegree ((r.val / (2 ^ g.natDegree) ^ i.val) % (2 ^ g.natDegree)))) := by
    simp only [raw]
    exact physicalCoeffScan_all_correct g.natDegree v
  simp only [input, nativeCoeffShiftRows, hscan, List.map_ofFn]
  apply congrArg List.ofFn
  funext r
  have hdigits :
      List.ofFn
        (fun i : Fin v =>
          phrase g.natDegree ((r.val / (2 ^ g.natDegree) ^ i.val) % (2 ^ g.natDegree))) =
      List.ofFn
        (fun i : Fin v =>
          phrase g.natDegree
            ((finFunctionFinEquiv.symm (r.cast (by rfl))) i).val) := by
    apply congrArg List.ofFn
    funext i
    have hv := finFunctionFinEquiv_symm_apply_val (r.cast (by rfl)) i
    have hcast : (r.cast (by rfl : (2 ^ g.natDegree) ^ v = (2 ^ g.natDegree) ^ v)).val = r.val := rfl
    rw [hcast] at hv
    exact congrArg (phrase g.natDegree) hv.symm
  change binaryWordShiftRow
    ((q, List.ofFn
        (fun i : Fin v =>
          phrase g.natDegree ((r.val / (2 ^ g.natDegree) ^ i.val) % (2 ^ g.natDegree)))),
      List.ofFn (fun i : Fin m => phrase g.natDegree i.val)) = _
  rw [hdigits]
  exact binaryWordShiftRow_correct_native hg rfl hpos hm hq_len hq_poly
    (r.cast (by rfl))

end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeCoeffShiftRows_joinOrder
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
