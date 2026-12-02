import Startup191

namespace Protocol191
open ZF191Startup191

/-- Drop old label 86 after all its incoming edges have been redirected. -/
def compact (q : Nat) := if 86 < q then q-1 else q

def inc := #[79,59,42,26,67,69,49,52,33,89,102]
def dec := #[118,106,91,74,56,70,51,36,50,66,103]

def rowAgrees (q : Nat) (bit w right : Bool) (next : Nat) : Bool :=
  match machineRows[compact q]? with
  | none => false
  | some pair =>
    let r := if bit then pair.2 else pair.1
    r.write == w && r.right == right && r.next == compact next

def ladderRows (a : Array Nat) : Bool :=
  (List.range 10).all fun k =>
    rowAgrees a[k+1]! false false false a[k]! &&
    rowAgrees a[k+1]! true true false a[k+1]!

/-- These are precisely the row premises of the upstream arbitrary-register
    proof in Machine/RegisterProtocol and Simulation/RegisterFile/Macros. -/
def registerProtocol : Bool :=
  ladderRows inc && ladderRows dec &&
  rowAgrees 79 false true false 96 && rowAgrees 79 true true false 79 &&
  rowAgrees 96 false true true 111 && rowAgrees 96 true false false 79 &&
  rowAgrees 118 false false true 129 && rowAgrees 118 true true false 111 &&
  rowAgrees 111 false false true 124 && rowAgrees 111 true false true 125 &&
  rowAgrees 134 false true true 117 && rowAgrees 134 true true false 96 &&
  rowAgrees 125 false false true 134 && rowAgrees 125 true true false 125 &&
  rowAgrees 124 false false true 118 && rowAgrees 124 true true true 124 &&
  rowAgrees 117 true true true 117 && rowAgrees 129 true true true 129

set_option maxRecDepth 10000 in
theorem protocol_verified : registerProtocol = true := by decide

end Protocol191
