/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEndpoint
import AdaptiveWalshFlexFuse

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private p queries_eq from AdaptiveWalshSharedPencil
open private scratchLabel from AdaptiveWalshScheduledDescriptorFilm
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {k h : ℕ}

abbrev Chart (k : ℕ) := WalshFilmLabel k → Signed (A k)

def shuffle (s : Chart k) (x : Rows k h) : Rows k h := fun v b => (s v).act (x v b)

def into (j : Fin (p k+1)) : Chart k := fun v =>
  (common_split k).wings.right.chart.seq (port j false v)

def away (j : Fin (p k+1)) : Chart k := fun v =>
  (port j true v).seq (common_split k).wings.left.chart

def pool (r : Lookup.ChargedRow k) (s : Shift k) (x : Rows k h) : Rows k h := fun w b z =>
  if w = scratchLabel k ∧ b = s then ((Gather.destinations r).map (fun v => x v s z)).sum else 0

def broadcast (s : Shift k) (y : Rows k h) : Rows k h := fun _ _ => y (scratchLabel k) s

def addAt (r : Lookup.ChargedRow k) (j : Fin (p k+1)) (s : Shift k) (x a : Rows k h) : Rows k h :=
  fun w b z => if w ∈ chargedEndpoint r ∧ b = s then
    walshGrainMulAdd (Lookup.chargedWord r (j.cast (queries_eq k)) s) (x w b z) (a w b z) else a w b z

theorem collect_eq (r : Lookup.ChargedRow k) (j : Fin (p k+1)) (s : Shift k) (x : Rows k h) :
    collect r j s x = pool r s (shuffle (into j) x) := by
  funext w b z
  simp only [collect,pool]
  split
  · rw [Signed.act_sum _ _ (fun v y => x v s (endpoint j v false y))]
    simp only [shuffle,into,Signed.fuse,show ∀ v, (port j false v).act (x v s) =
      (fun y => x v s (endpoint j v false y)) from fun v => funext (port_act _ _ _ _)]
  · rfl

theorem scatter_eq (r : Lookup.ChargedRow k) (j : Fin (p k+1)) (s : Shift k) (y a : Rows k h) :
    scatter r j s y a = addAt r j s (shuffle (away j) (broadcast s y)) a := by
  funext w b z
  simp only [scatter,addAt,shuffle,away,Signed.fuse,port_act,broadcast]

#print axioms collect_eq
#print axioms scatter_eq
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
