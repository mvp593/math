/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFundedTie

/-! # Root tag: `n.input → n.query` at clock `n.input.count`

For every node `n`, `n.input = send (Header.wire (A n.k) n.s, words)` and
`n.query = Tree.fork (.atom (decide (0 < n.s.level))) n.input` (see
`AdaptiveWalshVisitTie`).  The wire's first field is `tally n.s.level`, so
`!tally(level).isEmpty = decide (0 < level)`.  Hence one `Easy` map
`z ↦ (!z.1.1.1.isEmpty, z)` sends `send z` to
`send (!z.1.1.1.isEmpty, z) = fork (atom flag) (send z)`, exactly `n.query`
on `n.input`.  `BoundedTask.of_time` gives time `size z = (send z).count`
and space `(send z).count + size z`; both are bounded by the clock
`n.input.count` (time with factor `1`, space with factor `2`).  This tagged
query is precisely the input leg consumed by the rooted `funded_close`
tie command in `AdaptiveWalshVisitFundedTie`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open WalshGeneratedPhysical

/-- The level flag read from a wire: the first tally is nonempty iff the
level is positive. -/
private theorem wire_flag (A : ℕ) (s : Shape) :
    (!((Header.wire A s).1.1.isEmpty)) = decide (0 < s.level) := by
  unfold Header.wire
  dsimp only
  cases h : s.level with
  | zero => simp [tally]
  | succ j => simp [tally_succ]

/-- The `Easy` dispatcher preserving the whole pair and prepending the
positive-level flag read from the wire's first tally. -/
private theorem tag_easy :
    Easy (fun z : Header.Wire × List Dusk.Pair => (!z.1.1.1.isEmpty, z)) :=
  (((Easy.fst.compose Easy.fst).compose Easy.fst).compose (Carry.vacant Unit)
    |>.compose (show Easy (! · : Bool → Bool) from Easy.finite _)).pair Easy.identity

/-- Underlying pair of `n.input`. -/
private def pair (n : Node) : Header.Wire × List Dusk.Pair :=
  (Header.wire (A n.k) n.s, List.ofFn (Dusk.mark ∘ n.x))

private theorem send_pair (n : Node) : send (pair n) = n.input := by
  show send (Header.wire (A n.k) n.s, List.ofFn (Dusk.mark ∘ n.x)) = n.input
  rfl

private theorem send_tagged (n : Node) :
    send (! (pair n).1.1.1.isEmpty, pair n) = n.query := by
  rw [send_prod]
  show Tree.fork (send (! (pair n).1.1.1.isEmpty)) (send (pair n)) = n.query
  rw [send_pair]
  unfold Node.query
  congr 1
  show send (! (pair n).1.1.1.isEmpty) = Tree.atom (decide (0 < n.s.level))
  change Tree.atom (! (pair n).1.1.1.isEmpty) = _
  congr 1
  show (!((Header.wire (A n.k) n.s).1.1.isEmpty)) = decide (0 < n.s.level)
  exact wire_flag (A n.k) n.s

/-- **Root tag.** For every node `n`, the input `n.input` is tagged to
`n.query` (the positive-level atom forked over the same input) at time and
space `n.input.count`: one fixed command, linear in the input size. -/
theorem Node.input_boundedTask_query :
    BoundedTask (fun n : Node => n.input.count) (fun n : Node => n.input.count)
      (fun n : Node => n.input) (fun n : Node => n.query) := by
  have h := (BoundedTask.of_time (tag_easy.on pair)).conform
    (fun _ => rfl) (fun _ => rfl) (fun n => send_pair n) (fun n => send_tagged n)
  refine h.bound 2 2 ?_ ?_ <;> intro n
  · have e : n.input.count = size (pair n) := by rw [← send_pair]; rfl
    omega
  · have e : n.input.count = size (pair n) := by rw [← send_pair]; rfl
    have e2 : (send (pair n)).count = size (pair n) := rfl
    omega

#print axioms Node.input_boundedTask_query
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
