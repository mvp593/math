import Blank

namespace Replay191

/-- Prepend a run of ones to the low end of a binary tape numeral. -/
def unaryOnes (length tail : Nat) : Nat := ((tail+1) <<< length) - 1

/-- Each register consists of value + 1 ones followed by a zero. -/
def registerFile : List Nat → Nat
  | [] => 0
  | value :: rest => unaryOnes (value+1) (2*registerFile rest)

def sourceFrame (head : Int) (word padding tail : Nat) (registers : List Nat) : Config :=
  let outsideLeft := unaryOnes padding (4 * registerFile registers)
  let left := (List.range 38).foldl (fun l i => 2*l + ((word >>> i) % 2)) outsideLeft
  ⟨156, head, left, (tail <<< 9) + (word >>> 38)⟩

/-- PC 22 has window 0x3f3fffffffff in the ZF192 codebook.
    The gate is two zeros after the 28 padding ones. -/
theorem blank_to_pc22 :
    runBlankSteps 15940 ⟨0,0,0,0⟩ =
      sourceFrame (-22) 0x3f3fffffffff 28 8081 [2,0,0,0,0,0,0,0,0] := by
  exact through15940.trans (by decide)

end Replay191
