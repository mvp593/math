/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockLiveCycle

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

abbrev SlabShape := List Tally × List Tally × List Tally

def slabShape (xs : Slabs Signed) : SlabShape :=
  (xs.map ruler, xs.flatten.map ruler, xs.flatten.flatten.map ruler)

def repackSlabs (p : List Signed × SlabShape) : Slabs Signed :=
  (Piecework.segment p.2.1
    (Piecework.segment p.2.2.1 (Piecework.segment p.2.2.2 p.1).1).1).1

theorem slabShape_easy : Easy slabShape := by
  have e : Easy (ruler : List (List (List Signed)) → Tally) := Easy.ruler Easy.identity
  have f : Easy (ruler : List (List Signed) → Tally) := Easy.ruler Easy.identity
  have h : Easy (ruler : List Signed → Tally) := Easy.ruler Easy.identity
  exact e.mapping.pair ((Easy.flatten.compose f.mapping).pair
    (Easy.flatten.compose (Easy.flatten.compose h.mapping)))

theorem repackSlabs_easy : Easy repackSlabs := by
  have segment {A : Type} [Codec A] : Easy (fun p : List Tally × List A => (Piecework.segment p.1 p.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  have a : Easy (fun p : List Signed × SlabShape => (p.2.2.2, p.1)) := by fun_prop
  have b : Easy (fun p : List Signed × SlabShape => p.2.2.1) := by fun_prop
  have c : Easy (fun p : List Signed × SlabShape => p.2.1) := by fun_prop
  exact (c.pair ((b.pair (a.compose segment)).compose segment)).compose segment

theorem repackSlabs_exact (xs : Slabs Signed) (ys : Slabs Signed) (h : slabShape xs = slabShape ys) :
    repackSlabs (ys.flatten.flatten.flatten, slabShape xs) = ys := by
  rw [h]
  have eq (A : Type) : (ruler : List A → Tally) = fun l => tally l.length := by
    funext l; simp [ruler, tally]
  unfold repackSlabs slabShape
  rw [eq Signed, eq (List Signed), eq (List (List Signed))]
  rw [segmentPrefixBlocks_exact, segmentPrefixBlocks_exact, segmentPrefixBlocks_exact]

/-- The raw factors are unchanged across ticks. All effective coefficients
are discarded by the tick, then regenerated on its next invocation. -/
def loopStep (p : LiveWire) : LiveWire := (p.1, repackSlabs (liveTick p, slabShape p.2))

def loopTime (p : LiveWire) := size p + liveTime p +
  size (liveTick p, (slabShape p.2, p.1))

def loopPeak (p : LiveWire) := max (2 * size p)
  (max (livePeak p + size (slabShape p.2, p.1)) (2 * size (liveTick p, (slabShape p.2, p.1))))

theorem loopStep_bounded : BoundedTask (fun p : LiveAligned => loopTime p.val)
    (fun p => loopPeak p.val) (fun p => send p.val) (fun p => send (loopStep p.val)) := by
  have prep : Easy (fun p : LiveWire => (p, (slabShape p.2, p.1))) :=
    Easy.identity.pair ((Easy.snd.compose slabShape_easy).pair Easy.fst)
  have done : Easy (fun p : List Signed × SlabShape × List RawHeader =>
      (p.2.2, repackSlabs (p.1, p.2.1))) := by
    have arg : Easy (fun p : List Signed × SlabShape × List RawHeader => (p.1, p.2.1)) := by fun_prop
    exact (Easy.snd.compose Easy.snd).pair (arg.compose repackSlabs_easy)
  have setup := (BoundedTask.of_time prep).on (fun p : LiveAligned => p.val)
  have tick := liveTick_bounded.left (fun p => send (slabShape p.val.2, p.val.1))
  have finish := (BoundedTask.of_time done).on (fun p : LiveAligned =>
    (liveTick p.val, slabShape p.val.2, p.val.1))
  exact ((setup.compose tick).compose finish).conform (fun _ => rfl)
    (fun p => by simp only [loopPeak, two_mul, max_assoc]; rfl) (fun _ => rfl) (fun _ => rfl)

variable (g : Geometry) [NeZero g.side]

theorem rawClockWire_loop (controls : Coord g → RawHeader) (input : Bank g Signed) :
    loopStep (rawClockWire g input controls) = rawClockWire g (liveBankTick g controls input) controls := by
  let x := (rawClockWire g input controls).2
  let y := (rawClockWire g (liveBankTick g controls input) controls).2
  have flat : y.flatten.flatten.flatten = liveTick (rawClockWire g input controls) := by
    simp only [y, rawClockWire, flat_serialize, addr_decode, liveBankTick, read_emit]
    apply List.ext_getElem
    · simp only [List.length_ofFn]
      exact (liveTick_length g input controls).symm
    · intro k hk hk'
      simp
  have shape (f₁ f₂ : Coord g → Signed) : slabShape (serialize g f₁) = slabShape (serialize g f₂) := by
    have rr {A : Type} : (ruler : List A → Tally) = fun l => tally l.length := by funext l; simp [ruler, tally]
    simp only [slabShape, serialize, List.map_flatten, List.map_ofFn, Function.comp_def, rr, List.length_ofFn]
  have hxy : slabShape x = slabShape y :=
    shape (fun k => input.read g (k.addr g)) (fun k => (liveBankTick g controls input).read g (k.addr g))
  exact congrArg (fun z => ((rawClockWire g input controls).1, z))
    (flat ▸ repackSlabs_exact x y hxy)

#print axioms slabShape_easy
#print axioms repackSlabs_easy
#print axioms repackSlabs_exact
#print axioms loopStep_bounded
#print axioms rawClockWire_loop

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
