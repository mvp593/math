/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveRows
import AdaptiveNativeMakeSpectral
import AdaptiveNativeShiftTable

/-! # The native packet's actual row order

This bridges the binary shift modulus and its generated table to the exact
`packetSlice` bad embedding, spectral predictor and sign. `Setup.slice`
retains these fields definitionally, using the generated odd power-basis
nodes instead of the abstractly chosen coefficient equivalence. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier NativeLabelWire.Repair.Data NativeGood NativeLiveFrame.Radices
open Polynomial
open private querySign from AdaptiveWalshHermite
set_option maxHeartbeats 1800000

noncomputable section
variable {p m : ℕ} [Fact p.Prime]

/-- Resolve the cast between `(2^d)^v` and `2^(d*v)` without changing
any ordinal in the emitted table. -/
theorem row_cast {d v : ℕ} {g : (ZMod 2)[X]} [Fact (Irreducible g)] (hg : g.Monic)
    (hd : g.natDegree = d) (hpos : 0 < g.natDegree) (hf : m ≤ 2 ^ g.natDegree) :
    let digit := (shiftFieldIndex hg).trans (finCongr (congrArg (fun n : ℕ => 2 ^ n) hd))
    let e := rowOrderEquiv (v := v) digit
    let f := predictorShift (shiftFieldProject hg ⟨0,hpos⟩) (shiftFieldNodes hg hf)
    List.ofFn (fun i : Fin ((2^d)^v) => signs (f (shiftFieldRowOrder hg v
      (i.cast (by rw [hd]))))) = words (fun i => f (e.symm i)) := by
  subst d
  intro digit e f
  rw [List.ofFn_congr (pow_mul 2 g.natDegree v).symm]
  rfl

/-- An unconditional readback certificate for the pre-existing `packetSlice`. -/
def packetRows (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (σ : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) :
    Rows σ (table m) (packetSlice hm hζ σ x) := by
  let g := binaryWordPolynomial (q m)
  have h := q_spec hm
  let _ : Fact (Irreducible g) := ⟨h.2.1⟩
  let _ := shiftFieldFintype h.1
  have hpos : 0 < g.natDegree := h.2.2.1.symm ▸ Nat.clog_pos (by decide : 1 < 2) hm
  have hf : m ≤ 2 ^ g.natDegree := by rw [h.2.2.1]; exact Nat.le_pow_clog (by decide) _
  let digit := (shiftFieldIndex h.1).trans (finCongr (congrArg (fun n : ℕ => 2 ^ n) h.2.2.1))
  have ht := (table_eq ⟨m,hm⟩).trans (row_cast (v := 6 * Nat.clog 2 m) h.1 h.2.2.1 hpos hf)
  refine ht.symm ▸ ?_
  exact compactRows hm hζ digit (shiftFieldProject h.1 ⟨0,hpos⟩)
    (shiftFieldProject_surjective h.1 _) (shiftFieldNodes h.1 hf)
    (shiftFieldNodes_injective h.1 hf) σ (goodNode (p := p) (rows_ge_two hm))
    (goodNode_injective (p := p) (rows_ge_two hm)) x

/-- Only the base prime and the generated shift count are read by `mint`.
The same setup works for all spectral addresses and arbitrary data. -/
structure Setup (p m : ℕ) [Fact p.Prime] where
  P : Presentation p (Extension p m)
  degree : width P.d = Nat.clog p (rows m)
  generated : mint (tally p,tally (rows m)) =
    (P.d,List.ofFn (fun i : Fin (rows m) => digits p (width P.d) i.val))
  distinct : Function.Injective (P.point (r := rows m))

theorem setup_exists (p : ℕ) [Fact p.Prime] (hm : 2 ≤ m) : Nonempty (Setup p m) := by
  have hr := rows_ge_two hm
  have hn : 0 < Nat.clog p (rows m) := clog_pos_of_ge_two hr
  obtain ⟨P,hw,he,hi⟩ := mint_correct (p := p) (Extension p m) hr
    (galoisField_card hr) (GaloisField.finrank p hn.ne')
  exact ⟨⟨P,hw,he,hi⟩⟩

namespace Setup
variable (u : Setup p m)

def slice (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (σ : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) : Slice (Extension p m) (rows m) :=
  { packetSlice hm hζ σ x with nodes := u.P.point, distinct := u.distinct }

def rowsCert (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (σ : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) :
    Rows σ (table m) (u.slice hm hζ σ x) :=
  let w := packetRows hm hζ σ x
  ⟨w.β,w.ordered,w.count,w.pred,w.sign,w.bad⟩

/-- The data on the wire, including every repeated shift index. -/
def encodedNode (i : Fin (rows m)) : E := digits p (width u.P.d) i.val

theorem read_node : read u.P.d u.P.α ∘ u.encodedNode = u.P.point := rfl

/-- The binary predictor and target sign come from the base field, as needed
for commuting projection past the final repair identity. -/
theorem base_pred (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (σ : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) (i : Fin (rows m)) :
    (u.slice hm hζ σ x).pred i ∈ Set.range (algebraMap (ZMod p) (Extension p m)) := by
  let w := u.rowsCert hm hζ σ x
  exact ⟨(predictorInt σ (w.β i) : ZMod p),(map_intCast _ _).trans (w.pred i)⟩

theorem base_sign (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (σ : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) :
    (u.slice hm hζ σ x).sign ∈ Set.range (algebraMap (ZMod p) (Extension p m)) := by
  exact ⟨(querySign σ : ZMod p),(map_intCast _ _).trans (u.rowsCert hm hζ σ x).sign⟩
end Setup
end

#print axioms packetRows
#print axioms setup_exists
#print axioms Setup.rowsCert
#print axioms Setup.base_pred
#print axioms Setup.base_sign
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
