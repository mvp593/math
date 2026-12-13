/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEdgesRun

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice AstraWeighted
open private plus from AdaptiveWalshChargedRectangleExecution
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {k : ℕ} {P : Parent}

def fanIn (s : Shift k) (l : List (WalshFilmLabel k)) : List (Edge k) :=
  l.map fun v => (plus,(v,s),(scratchLabel k,s))

theorem edges_cons (x a : P.Bank) (e : Edge P.k) (l : List (Edge P.k)) :
    edges x a (e::l) = edges x (sendEdge x a e) l := rfl

theorem edge_read (x a : P.Bank) (e : Edge P.k) (g : Group P) (t : Fin P.s.suff)
    (w : WalshFilmLabel P.k) (b : Shift P.k) (z : Addr (A P.k) (H P.k P.s)) :
    read (sendEdge x a e) g t w b z = if (w,b) = e.2.2 then
      walshGrainMulAdd e.1 (read x g t e.2.1.1 e.2.1.2 z) (read a g t w b z) else read a g t w b z :=
  transfer_read _ _ _ _ _ _ _ _ _ _

private theorem in_read (s : Shift P.k) (x a : P.Bank) (l : List (WalshFilmLabel P.k))
    (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k) (b : Shift P.k)
    (z : Addr (A P.k) (H P.k P.s)) :
    read (edges x a (fanIn s l)) g t w b z =
      (if w = scratchLabel P.k ∧ b = s then (l.map fun v => read x g t v s z).sum else 0) + read a g t w b z := by
  induction l generalizing a with
  | nil => simp [fanIn,edges]
  | cons v l ih =>
    rw [show fanIn s (v::l) = (plus,(v,s),(scratchLabel P.k,s))::fanIn s l from rfl,edges_cons,ih,edge_read]
    simp only [Prod.mk.injEq,Gather.mac_add,List.map_cons,List.sum_cons]
    split <;> simp [*,add_comm,add_assoc,add_left_comm]

theorem pool_eq (r : Lookup.ChargedRow P.k) (s : Shift P.k) (x : P.Bank) :
    edges x 0 (fanIn s (Gather.destinations r)) = liftRows (pool r s) x := by
  apply Film.ext
  intro g t
  funext w b z
  rw [in_read,liftRows,read_write]
  exact add_zero _

#print axioms pool_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
