import Protocol191

set_option maxRecDepth 10000
set_option maxHeartbeats 0

namespace Protocol191
open ZF191Startup191
structure OldRow where
  q : Nat
  read : Bool
  write : Bool
  right : Bool
  next : Nat
  deriving Inhabited

/-- ZF192 arithmetic and padding premises, in original state numbering. -/
def oldRows : Array OldRow := #[
  ⟨26,false,false,false,42⟩,
  ⟨26,true,true,false,26⟩,
  ⟨33,false,false,false,52⟩,
  ⟨33,true,true,false,33⟩,
  ⟨36,false,false,false,51⟩,
  ⟨36,true,true,false,36⟩,
  ⟨42,false,false,false,59⟩,
  ⟨42,true,true,false,42⟩,
  ⟨49,false,false,false,69⟩,
  ⟨49,true,true,false,49⟩,
  ⟨50,false,false,false,36⟩,
  ⟨50,true,true,false,50⟩,
  ⟨51,false,false,false,70⟩,
  ⟨51,true,true,false,51⟩,
  ⟨52,false,false,false,49⟩,
  ⟨52,true,true,false,52⟩,
  ⟨56,false,false,false,74⟩,
  ⟨56,true,true,false,56⟩,
  ⟨59,false,false,false,79⟩,
  ⟨59,true,true,false,59⟩,
  ⟨66,false,false,false,50⟩,
  ⟨66,true,true,false,66⟩,
  ⟨67,false,false,false,26⟩,
  ⟨67,true,true,false,67⟩,
  ⟨69,false,false,false,67⟩,
  ⟨69,true,true,false,69⟩,
  ⟨70,false,false,false,56⟩,
  ⟨70,true,true,false,70⟩,
  ⟨74,false,false,false,91⟩,
  ⟨74,true,true,false,74⟩,
  ⟨79,false,true,false,96⟩,
  ⟨79,true,true,false,79⟩,
  ⟨89,false,false,false,33⟩,
  ⟨89,true,true,false,89⟩,
  ⟨91,false,false,false,106⟩,
  ⟨91,true,true,false,91⟩,
  ⟨96,false,true,true,111⟩,
  ⟨96,true,false,false,79⟩,
  ⟨102,false,false,false,89⟩,
  ⟨102,true,true,false,102⟩,
  ⟨103,false,false,false,66⟩,
  ⟨103,true,true,false,103⟩,
  ⟨106,false,false,false,118⟩,
  ⟨106,true,true,false,106⟩,
  ⟨111,false,false,true,124⟩,
  ⟨111,true,false,true,125⟩,
  ⟨117,true,true,true,117⟩,
  ⟨118,false,false,true,129⟩,
  ⟨118,true,true,false,111⟩,
  ⟨124,false,false,true,118⟩,
  ⟨124,true,true,true,124⟩,
  ⟨125,false,false,true,134⟩,
  ⟨125,true,true,false,125⟩,
  ⟨129,true,true,true,129⟩,
  ⟨134,false,true,true,117⟩,
  ⟨134,true,true,false,96⟩]

def sourceRow (i : Fin 56) := oldRows[i.val]!

def actual (q : Nat) (b : Bool) : Option (Bool × Bool × Nat) := do
  let pair ← machineRows[q]?
  let r := if b then pair.2 else pair.1
  return (r.write,r.right,r.next)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem all_rows_agree : ∀ i : Fin 56, let r := sourceRow i
    actual (compact r.q) r.read = some (r.write, r.right, compact r.next) := by decide

structure TapeConfig where
  state : Nat
  head : Int
  cells : Int → Bool

def applyRow (c : TapeConfig) (w d : Bool) (q : Nat) : TapeConfig :=
  ⟨q, if d then c.head+1 else c.head-1,
   fun x => if x=c.head then w else c.cells x⟩

def rename (c : TapeConfig) : TapeConfig := ⟨compact c.state,c.head,c.cells⟩

def machineStep191 (c : TapeConfig) : Option TapeConfig := do
  let a ← actual c.state (c.cells c.head)
  return applyRow c a.1 a.2.1 a.2.2

def machineRun : Nat → TapeConfig → Option TapeConfig
  | 0, c => some c
  | n+1, c => (machineRun n c).bind machineStep191

/-- Runs of the old register routines, witnessed by the original physical
    row taken at each step. The tape extends over all integers. -/
inductive RegisterTrace : Nat → TapeConfig → TapeConfig → Prop
  | nil (c) : RegisterTrace 0 c c
  | snoc {n c d} (priorRun : RegisterTrace n c d) (i : Fin 56)
      (atState : d.state = (sourceRow i).q)
      (atBit : d.cells d.head = (sourceRow i).read) :
      RegisterTrace (n+1) c
        (applyRow d (sourceRow i).write (sourceRow i).right (sourceRow i).next)

/-- Every old register-protocol trace is a genuine same-length trajectory
    of the 191-state table with exactly the same head and complete tape. -/
theorem transfer {n c d} (h : RegisterTrace n c d) :
    machineRun n (rename c) = some (rename d) := by
  induction h with
  | nil => rfl
  | @snoc n c d prior i hq hb ih =>
    rw [machineRun, ih]
    change machineStep191 (rename d) = some _
    unfold machineStep191
    change (actual (compact d.state) (d.cells d.head)).bind _ = _
    rw [hq, hb, all_rows_agree i]
    rfl

end Protocol191
