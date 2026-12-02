import Lean

set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Replay191

/-- Twelve bits per row, least significant first: write bit, right bit,
    then the new state. A trace may never read outside the 47-cell window. -/
def walk (table : Nat) (endPos endQ : Nat) : Nat → Nat → Nat → Nat → Option Nat
  | 0, _, _, _ => none
  | fuel+1, q, pos, word =>
    if q≥191 || pos≥47 then none else
    let b := (word >>> pos) % 2
    let a := (table >>> (12*(2*q+b))) % 4096
    let t := a/4
    let next := if a/2 % 2 = 1 then pos+1 else if pos=0 then 47 else pos-1
    let word' := if a%2=b then word else word ^^^ (1 <<< pos)
    if next≥47 then none else
    if next=endPos && t=endQ then some word' else
    if (endPos=47 && t=endQ) then some word' else
    if next=0 && endPos=0 then none else
    walk table endPos endQ fuel t next word'

/-- Jump and halt paths. -/
def jump (tab word dest : Nat) :=
  walk tab 38 156 150 156 38 word == some dest
def stop (tab word : Nat) := (walk tab 47 191 150 156 38 word).isSome

/-- The selector has to arrive on the leftmost guard on its first visit
    to position zero. Each arithmetic return must restore the successor
    window at the physical root. -/
def arithmetic (tab word sel success : Nat) (zero : Option Nat) : Bool :=
  match walk tab 0 sel 150 156 38 word with
  | none => false
  | some w =>
    w%2 == 1 && walk tab 38 156 150 116 1 w == some success &&
    match zero with
    | none => true
    | some z => walk tab 38 156 150 128 1 w == some z

end Replay191
