import Startup191
import Decoder191SourceData

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace ZF191Decoder191
open ZF191Startup191

/-- The source-control renumbering used by the candidate: old state 86 is
    deleted, all larger states shift down, and the old halt 192 becomes 191. -/
def compactQ (q : Nat) : Nat := if q > 86 then q - 1 else q

def incLadder : Array Nat := #[79, 59, 42, 26, 67, 69, 49, 52, 33, 89, 102]
def decLadder : Array Nat := #[118, 106, 91, 74, 56, 70, 51, 36, 50, 66, 103]
def registerPermutation : Array Nat := #[0, 2, 5, 8, 1, 3, 4, 7, 6]

def windowWidth : Nat := 47

structure Conf where
  q : Nat
  pos : Nat
  tape : Nat
  deriving Repr, DecidableEq

/-- Initial 47-cell ZF192 code window encoded as a bitset, where bit `i`
    records whether physical cell `i` contains 1. The high sentinel in `code`
    is omitted; its lower bits are the physical address. -/
def sourceFrame (code : Nat) : Nat :=
  let blank : Nat := 2 ^ windowWidth - 1 - 2 ^ 39 - 2 ^ 46
  let address := code - 2 ^ code.log2
  (List.range 38).foldl
    (fun tape i => if address.testBit i then tape - 2 ^ (38 - i) else tape) blank

def readAt (tape pos : Nat) : Bool := tape.testBit pos

def writeAt (tape pos : Nat) (value : Bool) : Nat :=
  let mask := 2 ^ pos
  if value then
    if tape.testBit pos then tape else tape + mask
  else
    if tape.testBit pos then tape - mask else tape

def tableRow (table : Array (Row × Row)) (q : Nat) (b : Bool) : Option Row := do
  let pair ← table[q]?
  pure (if b then pair.2 else pair.1)

def physicalStep (table : Array (Row × Row)) (s : Conf) : Option Conf := do
  let b := readAt s.tape s.pos
  let row ← tableRow table s.q b
  let tape := writeAt s.tape s.pos row.write
  if row.right then
    if s.pos + 1 < windowWidth then
      pure ⟨row.next, s.pos + 1, tape⟩
    else
      none
  else
    if s.pos > 0 then
      pure ⟨row.next, s.pos - 1, tape⟩
    else
      none

def runUntil (table : Array (Row × Row)) (stop : Conf → Bool) : Nat → Conf → Option Conf
  | 0, _ => none
  | fuel + 1, s =>
      if stop s then some s
      else do
        let s' ← physicalStep table s
        runUntil table stop fuel s'

def runForced (table : Array (Row × Row)) (fuel : Nat) (stop : Conf → Bool)
    (s : Conf) : Option Conf := do
  let s' ← physicalStep table s
  runUntil table stop fuel s'

def atRoot (s : Conf) : Bool := s.q == compactQ 157 && s.pos == 38

def decodeOp (table : Array (Row × Row)) (entry : SourceEntry) : Option Conf :=
  let start : Conf := ⟨compactQ 157, 38, sourceFrame entry.code⟩
  if entry.tag == 0 || entry.tag == 1 then
    runUntil table (fun s => s.pos == 0) 400 start
  else if entry.tag == 2 then
    runForced table 400 atRoot start
  else if entry.tag == 3 then
    runUntil table (fun s => s.q == 191) 400 start
  else
    none

def sourceAt (pc : Nat) : SourceEntry :=
  let page := sourcePages[pc / 64]?.getD #[]
  page[pc % 64]?.getD default

def targetFrame (pc : Nat) : Nat :=
  sourceFrame (sourceAt pc).code

def expectedSelector (entry : SourceEntry) : Nat :=
  let slot := registerPermutation.getD entry.a 99
  let depth := slot + 2
  let ladder := if entry.tag == 0 then incLadder else decLadder
  compactQ (ladder.getD depth 999)

def returnArm (table : Array (Row × Row)) (q : Nat) (tape : Nat) : Option Conf :=
  runUntil table atRoot 400 ⟨compactQ q, 1, tape⟩

def checkEntry (table : Array (Row × Row)) (entry : SourceEntry) : Bool :=
  if entry.tag == 4 then true
  else
    match decodeOp table entry with
    | none => false
    | some decoded =>
      if entry.tag == 0 then
        decoded.q == expectedSelector entry && readAt decoded.tape 0 &&
          match returnArm table 117 decoded.tape with
          | none => false
          | some out => out.tape == targetFrame entry.b
      else if entry.tag == 1 then
        decoded.q == expectedSelector entry && readAt decoded.tape 0 &&
          match returnArm table 129 decoded.tape with
          | none => false
          | some zeroOut =>
            zeroOut.tape == targetFrame entry.b &&
              match returnArm table 117 decoded.tape with
              | none => false
              | some posOut => posOut.tape == targetFrame entry.c
      else if entry.tag == 2 then
        decoded.q == compactQ 157 && decoded.pos == 38 && decoded.tape == targetFrame entry.a
      else
        entry.tag == 3 && decoded.q == 191

def sourceWindowCountValue : Nat :=
  sourcePageStats.foldl (fun n page => n + page.slots) 0

def checkedLiveCount : Nat :=
  sourcePageStats.foldl (fun n page => n + page.live) 0

def checkedEntryCount : Nat :=
  sourcePageStats.foldl (fun n page => n + page.cases) 0

def allSourceInterfacesPass : Bool :=
  sourcePages.all (fun page => page.all (checkEntry machineRows))

theorem sourceWindowCount : sourceWindowCountValue = 3689 := by decide
theorem sourceInstructionCount : checkedLiveCount = 3379 := by decide
theorem interfaceCaseCount : checkedEntryCount = 7718 := by decide

theorem all_3379_source_instructions_replay : allSourceInterfacesPass = true := by
  native_decide

end ZF191Decoder191
