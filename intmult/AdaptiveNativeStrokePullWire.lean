/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePullArithmetic
import AdaptiveNativeStrokeWeightSpike
import AdaptiveNativeStrokeWordDistance
import AdaptiveNativeStrokeOddInverse

namespace AdaptiveTape.StrokeMinor.Align36
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot PullArith38 WeightSpikeS38 OddInv38 FieldInv28 WordDistanceSlim38
noncomputable section
set_option maxHeartbeats 620000
set_option synthInstance.maxSize 512

abbrev PullRequest := (Tally × Tally) × Bool × List Tally × List Tally × List Tally

/-- Arguments: modulus, prime, side, axis word, endpoint word, reference word. -/
def pullWire (q : PullRequest) :=
  let w := wordFlags (q.1.2,q.2.2.2.1,q.2.2.1)
  let r := wordFlags (q.1.2,q.2.2.2.2,q.2.2.1)
  pullPair (q.1.1,invTally q.1,q.2.1,w.2,r.2)

theorem pullWire_poly : Poly pullWire := by
  have n : Poly (fun q : PullRequest => q.1.1) := by fun_prop
  have c : Poly (fun q : PullRequest => q.1) := by fun_prop
  have b : Poly (fun q : PullRequest => q.2.1) := by fun_prop
  have w : Poly (fun q : PullRequest => (q.1.2,q.2.2.2.1,q.2.2.1)) := by fun_prop
  have r : Poly (fun q : PullRequest => (q.1.2,q.2.2.2.2,q.2.2.1)) := by fun_prop
  have test := wordFlags_poly.compose Easy.snd.poly
  exact (n.pair ((c.compose invTally_poly).pair (b.pair ((w.compose test).pair
    (r.compose test))))).compose pullPair_poly

theorem pullWire_eq {p k : ℕ} [Fact p.Prime] (hp : 2 < p) (f : ℕ) {b : Bool}
    (e : Endpt k (Fact.out : p.Prime).pos b) (a : Axis p k) :
    pullWire ((tally (2^f),tally p),(point e).side,codedWord a.2,
      codedWord ((point e).lab a.1),codedWord ((selRef e).lab a.1)) =
      (tally (pullL (f := f) e a).val,tally (pullR (f := f) e a).val) := by
  dsimp only [pullWire]
  rw [wordFlags_tally,wordFlags_tally,invTally_oddPrime_pow_two f p Fact.out hp,
    pullPair_zmod (by positivity),pullL_closed,pullR_closed]
  simp only [tsgnZ,tsgn,dZ,indZ,cval,decide_eq_true_eq,mul_assoc]

#print axioms pullWire_poly
#print axioms pullWire_eq
end
end AdaptiveTape.StrokeMinor.Align36
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
