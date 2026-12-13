/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedAddressSign
import AdaptiveWalshTapeQuadraticBudget
import AdaptiveHermiteTapeArithmetic

namespace AdaptiveTape.FreeMiddleRoute
open OAI.Computability.NearSquareRoot KernelPass
open OAI.Computability.IntegerMultiplication Code Bits Space
open private updateAddressSign from AdaptiveWalshTapeQuadraticPhase
open private addressSignSum from AdaptiveWalshChargedAddressSign
open scoped BigOperators

/-- Numerator sign flip preserves both serialized widths. -/
def signedWeight (neg : Bool) (q r : HermiteFraction) : HermiteFraction :=
  let p := hermiteFractionMul (q,r)
  ((neg ^^ p.1.1, p.1.2), p.2)

abbrev PhaseCell := List Word × HermiteFraction
abbrev PhaseBank := List Word × HermiteFraction

/-- One compact coefficient bank and one rectangle fraction, shared by all
cells. Each cell carries exposed address columns and an unsigned query fraction. -/
def phaseCell (p : PhaseBank × PhaseCell) : HermiteFraction :=
  signedWeight (walshTapeQuadraticAddress (p.2.1, p.1.1)) p.2.2 p.1.2

def phaseStream := polyPush phaseCell

private theorem addressPoly : Poly walshTapeQuadraticAddress := by
  let step (p : (List Word × Bool) × Word) :=
    (p.1.1, updateAddressSign p.1.1 p.2 p.1.2)
  have i : Easy (fun p : (List Word × Bool) × Word => (p.2, p.1.1)) := by fun_prop
  have j : Easy (fun p : (List Word × Bool) × Word => p.1.2) := by fun_prop
  have k : Easy (fun p : (List Word × Bool) × Word => p.1.1) := by fun_prop
  have xor : Easy (fun p : Bool × Bool => p.1 ^^ p.2) := Easy.finite _
  have h : Poly step := k.poly.pair ((j.poly.pair (i.poly.compose walshTapeQuadraticPhase_poly)).compose xor.poly)
  have keep (s : List Word × Bool) (l : List Word) : (l.foldl (fun s z => step (s,z)) s).1 = s.1 := by
    induction l generalizing s with
    | nil => rfl
    | cons x l ih => exact ih (step (s,x))
  have hf := Poly.fold_left h 2 1 (by
    intro s l pre
    rw [size_prod, keep]
    have hb (b : Bool) : size b = 1 := by cases b <;> rfl
    rw [hb]
    simp only [size_prod, hb, pow_one]
    omega)
  have prep : Easy (fun p : List Word × List Word => (p.1,(p.2,false))) := by fun_prop
  have eq (s : List Word × Bool) (l : List Word) :
      (l.foldl (fun s z => step (s,z)) s).2 = l.foldl (fun v z => updateAddressSign s.1 z v) s.2 := by
    induction l generalizing s with
    | nil => rfl
    | cons x l ih => exact ih (step (s,x))
  have run := (prep.poly.compose hf).sndCompose
  unfold walshTapeQuadraticAddress
  simpa only [eq] using run

private theorem phaseCell_poly : Poly phaseCell := by
  have i : Easy (fun p : PhaseBank × PhaseCell => (p.2.1,p.1.1)) := by fun_prop
  have j : Easy (fun p : PhaseBank × PhaseCell => (p.2.2,p.1.2)) := by fun_prop
  let flip (p : Bool × HermiteFraction) : HermiteFraction :=
    ((p.1 ^^ p.2.1.1, p.2.1.2), p.2.2)
  have s : Easy (fun p : Bool × HermiteFraction => (p.1,p.2.1.1)) := by fun_prop
  have m : Easy (fun p : Bool × HermiteFraction => p.2.1.2) := by fun_prop
  have d : Easy (fun p : Bool × HermiteFraction => p.2.2) := by fun_prop
  have xor : Easy (fun p : Bool × Bool => p.1 ^^ p.2) := Easy.finite _
  have hf : Easy flip := ((s.compose xor).pair m).pair d
  exact ((i.poly.compose addressPoly).pair (j.poly.compose hermiteFractionMul_poly)).compose hf.poly

/-- Uniform computation on the serialized stream. The clock and room are
polynomial in the input serialization size, not postulated oracle costs. -/
theorem phaseStream_bounded : ∃ C d : ℕ,
    let T (p : PhaseBank × List PhaseCell) := C * (size p + 1)^d
    BoundedTask T (fun p => size p + T p) send (fun p => send (phaseStream p)) := by
  have h : Poly phaseStream := Poly.push ([],((false,[]),[])) ([],((false,[]),[])) phaseCell_poly
  obtain ⟨_,⟨d,C,hc⟩,run⟩ := h
  exact ⟨C,d,BoundedTask.of_time (run.mono hc)⟩

private instance : Std.Associative Bool.xor := ⟨Bool.xor_assoc⟩
private instance : Std.Commutative Bool.xor := ⟨Bool.xor_comm⟩

/-- The selected middle takes one parity over all exposed letters. -/
def columnNegative {A h : ℕ} (phase : KernelPass.Bits A → ZMod 2) (u : Addr A h) : Bool :=
  (Finset.univ : Finset (Fin h × Fin 2)).fold Bool.xor
    false (fun c => decide (phase (expose h u c) ≠ 0))

private theorem xorFold {ι : Type} (s : Finset ι) (f : ι → ZMod 2) :
    s.fold Bool.xor false (fun i => decide (f i ≠ 0)) = ((∑ i ∈ s, f i) == 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert c s hc ih =>
    rw [Finset.fold_insert hc, Finset.sum_insert hc, ih]
    have hb (x y : ZMod 2) : (decide (x ≠ 0) ^^ (y == 1)) = ((x+y) == 1) := by decide +revert
    exact hb _ _

/-- The serialized sign evaluates the selected middle's column parity,
not the independent spectral-query sign. -/
theorem quadraticAddress_columnNegative {A h : ℕ} (q : Matrix (Fin A) (Fin A) (ZMod 2))
    (u : Addr A h) :
    walshTapeQuadraticAddress (walshSignColumns (List.ofFn u), walshQuadraticRows q) =
      columnNegative (fun x => dotProduct x (q.mulVec x)) u := by
  unfold columnNegative
  rw [xorFold, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two]
  change _ = ((∑ c : Fin h, (dotProduct (letterAt (u c) 0) (q.mulVec (letterAt (u c) 0)) +
    dotProduct (letterAt (u c) 1) (q.mulVec (letterAt (u c) 1)))) == 1)
  simpa only [walshTapeQuadraticAddress, zero_add, List.map_ofFn, Function.comp_def,
    List.sum_ofFn, show ((0 : ZMod 2) == 1) = false by decide] using
    addressSignSum q (List.ofFn u) 0

#print axioms quadraticAddress_columnNegative
#print axioms phaseStream_bounded
end AdaptiveTape.FreeMiddleRoute
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
