/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEntries
import AdaptiveWalshTapeQuadraticPhase

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open private fieldWord tapeDotParity tapeDotParity_poly tapeDotParity_correct from AdaptiveWalshTapeQuadraticPhase
noncomputable section
set_option maxHeartbeats 430000
variable {X I : Type} {r : Regime X} {s : Regime I} {j : I → X} {n : X → ℕ}
  {a b : X → ZMod 2} {x y : (i : X) → Bits (n i)}

def BitAt (r : Regime X) (a : X → ZMod 2) := r.Has (fun i => a i == 1)
def VectorAt (r : Regime X) {n : X → ℕ} (x : (i : X) → Bits (n i)) := r.Has (fun i => fieldWord (x i))

theorem BitAt.pull (h : BitAt r a) (g : Access s r j) : BitAt s (fun i => a (j i)) :=
  g.get (f:=fun i => a i == 1) h

theorem VectorAt.pull (h : VectorAt r x) (g : Access s r j) :
    VectorAt s (n:=fun i => n (j i)) (fun i => x (j i)) := g.get (f:=fun i => fieldWord (x i)) h

theorem BitAt.const (r : Regime X) (z : ZMod 2) : BitAt r (fun _ => z) := Regime.fixed (z == 1)

theorem BitAt.add (u : BitAt r a) (v : BitAt r b) : BitAt r (fun i => a i + b i) := by
  unfold BitAt at *
  have t := (u.pair v).ez (Easy.finite (fun p : Bool × Bool => p.1 ^^ p.2))
  have eq (x y : ZMod 2) : ((x == 1) ^^ (y == 1)) = (x+y == 1) := by decide +revert
  simpa only [eq] using t

theorem BitAt.mul (u : BitAt r a) (v : BitAt r b) : BitAt r (fun i => a i * b i) := by
  unfold BitAt at *
  have t := (u.pair v).ez (Easy.finite (fun p : Bool × Bool => p.1 && p.2))
  have eq (x y : ZMod 2) : ((x == 1) && (y == 1)) = (x*y == 1) := by decide +revert
  simpa only [eq] using t

theorem VectorAt.dot (u : VectorAt r x) (v : VectorAt r y) : BitAt r (fun i => x i ⬝ᵥ y i) := by
  unfold VectorAt at *
  have t := (u.pair v).thenDo tapeDotParity_poly
  simp only [tapeDotParity_correct] at t
  exact t

theorem VectorAt.get (u : VectorAt r x) {k : (i : X) → Fin (n i)} (v : r.Has (fun i => tally (k i).val)) :
    BitAt r (fun i => x i (k i)) := by
  unfold VectorAt fieldWord at u
  have t := (u.pair v).ez (Iter.facile false)
  simp only [Iter.entry] at t
  exact t

theorem vectorBy (h : r.Has (fun i => tally (n i))) (v : (i : X) → Bits (n i))
    (entry : ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j → ∀ z : (i : I) → Fin (n (j i)),
      s.Has (fun i => tally (z i).val) → BitAt s (fun i => v (j i) (z i))) : VectorAt r v :=
  tableBy h (fun i z => v i z == 1) entry

theorem basisAt (h : r.Has (fun i => tally (n i))) {k : (i : X) → Fin (n i)}
    (v : r.Has (fun i => tally (k i).val)) : VectorAt r (n:=n) (fun i => Pi.single (k i) 1) := by
  apply vectorBy h
  intro I s j g z hz
  have t := (hz.pair (g.get v)).thenDo Gauss.eqb_poly
  unfold BitAt
  convert t using 1
  funext i
  simp only [Gauss.eqb,tally_length,Pi.single_apply,Fin.ext_iff]
  split <;> simp_all

#print axioms basisAt
#print axioms VectorAt.dot
#print axioms BitAt.add
#print axioms BitAt.mul
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
