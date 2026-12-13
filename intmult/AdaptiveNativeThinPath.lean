/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalActs
import AdaptiveNativeOpenFold
import AdaptiveNativeAstraFourierReturned

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits
open NativeLiveFrame NativeLiveFrame.Radices NativeLabelWire InterchangeFrameExec
open NativeAstraChart OpenFold Wire.Skinny
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev job := H.clock.radices.job i
abbrev B := (physicalPlan H i).B
abbrev prime (parameter : ℕ) (i : WidePacket cutoff) := Batch.modulus parameter i
local instance instPrime (parameter : ℕ) (i : WidePacket cutoff) : Fact (prime parameter i).Prime :=
  ⟨(modulus_spec parameter i).1⟩

/-- State at the boundaries of the skinny loop. Only the fixed header and
one row of paired checks per physical address are stored. -/
abbrev State := Meta × List AstraSolve.Checks

def records (B : Batch) (a : B.Sheet) : List AstraSolve.Checks :=
  List.ofFn fun u : Fin (B.span * B.S) =>
    let v := (finProdFinEquiv (m := B.span) (n := B.S)).symm u
    a v.1 v.2

def state (a : (B H i).Sheet) : State := (H.clock.radices.context i,records (B H i) a)

def formed : (B H i).Sheet := (B H i).form (p := prime parameter i) (physicalPlan H i).size
  (Plan.predict (physicalPlan H) (Plan.input (physicalPlan H)) i) (Plan.input (physicalPlan H) i)

def decoded : (B H i).Sheet := (B H i).decode (prime parameter i) ((B H i).inCheck (prime parameter i) (formed H i))

def seed (b : Bool) := bif b then decoded H i else formed H i
abbrev Slot := Fin (B H i).m

def indices (b : Bool) : List (Slot H i) :=
  bif b then List.finRange (B H i).m else (List.finRange (B H i).m).reverse

def after (b : Bool) (ks : List (Slot H i)) : (B H i).Sheet :=
  roll (job H i) (physicalArity H i) (physicalStride H i) (prime parameter i) b ks (seed H i b)

theorem after_append (b : Bool) (ks : List (Slot H i)) (k : Slot H i) :
    after H i b (ks ++ [k]) = gateStep (job H i) (physicalArity H i) (physicalStride H i) k
      (after H i b ks) (prime parameter i) b := by
  unfold after roll
  erw [List.foldl_append]; rfl

theorem after_enter : after H i false (indices H i false) =
    (B H i).inCheck (prime parameter i) (formed H i) := by
  apply enter_eq
  exact (B H i).form_length (physicalPlan H i).size (physicalPlan H i).generated
    (modulus_spec parameter i).2 _ _

theorem after_leave : after H i true (indices H i true) =
    (B H i).outCheck (prime parameter i) (decoded H i) := by
  apply leave_eq
  exact (B H i).decode_length (physicalPlan H i).size (physicalPlan H i).generated
    (modulus_spec parameter i).2 _

structure Edge (H : Ready cutoff parameter) (b : Bool) where
  packet : WidePacket cutoff
  prev : List (Slot H packet)
  next : Slot H packet

namespace Edge
variable {H} {b : Bool} (e : Edge H b)
def ticket := tally e.next.val
def input := state H e.packet (after H e.packet b e.prev)
def output := state H e.packet (after H e.packet b (e.prev ++ [e.next]))
end Edge

variable (b : Bool)
def trace (ks : List (Slot H i)) : List (Slot H i) → List (Edge H b)
  | [] => []
  | k::l => ⟨i,ks,k⟩ :: trace (ks ++ [k]) l

theorem compatible (ks l : List (Slot H i)) : Chain Edge.input Edge.output
    (state H i (after H i b ks)) (trace H i b ks l) (state H i (after H i b (ks ++ l))) := by
  induction l generalizing ks with
  | nil => rw [List.append_nil]; exact .nil _
  | cons k l ih =>
    have t := ih (ks ++ [k])
    rw [List.append_assoc,List.singleton_append] at t
    exact Chain.cons (x := @Edge.input _ _ H b) (y := Edge.output) (⟨i,ks,k⟩ : Edge H b) t

theorem tickets (ks l : List (Slot H i)) : (trace H i b ks l).map Edge.ticket =
    l.map (fun k => tally k.val) := by
  induction l generalizing ks with
  | nil => rfl
  | cons k l ih => rw [trace,List.map_cons,List.map_cons,ih]; rfl

def path : OpenFold.Path (@Edge.input _ _ H b) Edge.output :=
  ⟨state H i (seed H i b),trace H i b [] (indices H i b),
    state H i (after H i b (indices H i b)),compatible H i b [] _⟩

#print axioms after_enter
#print axioms after_leave
#print axioms tickets
#print axioms path
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
