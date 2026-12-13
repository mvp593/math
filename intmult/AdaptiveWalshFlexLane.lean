/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexShuffle

/-! A bank lane has exactly the child layout at any fixed axis. Hence a
lane transfer can reuse the recursive splitter, without a recursive call. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted Tape
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
variable {P : Parent}

def laneSite (P : Parent) (r : Lane P.k) := P.site (.input,⟨0,arity_pos _⟩,role r.1 r.2)

def transfer (f : Record P.k → Record P.k → Record P.k) (r s : Lane P.k) (x a : P.Bank) :=
  mergeRows (fun u v w b z => if (w,b) = s then f (u r.1 r.2 z) (v w b z) else v w b z) x a

variable (f : Record P.k → Record P.k → Record P.k) (r s : Lane P.k) (x a : P.Bank)

theorem transfer_read (g : Group P) (t : Fin P.s.suff) (w : WalshFilmLabel P.k) (b : Shift P.k)
    (z : Addr (A P.k) (H P.k P.s)) : read (transfer f r s x a) g t w b z =
      if (w,b) = s then f (read x g t r.1 r.2 z) (read a g t w b z) else read a g t w b z := by
  rw [transfer,mergeRows,read_write]

theorem transfer_live (i : Fin (laneSite P s).N) :
    transfer f r s x a ((laneSite P s).emb i) = f (x ((laneSite P r).emb i)) (a ((laneSite P s).emb i)) := by
  let j : Fin (A P.k) := ⟨0,arity_pos _⟩
  let e : Group P × Addr (A P.k) (H P.k P.s) × Fin P.s.suff ≃ Fin (laneSite P s).N := visitChart P.hl j
  let c := e.symm i
  have atSlot (u : Lane P.k) : (laneSite P u).emb i =
      slot (p:=P) ((c.1,u.1),c.2.1,c.2.2) u.2 :=
    (congrArg (fun l : Fin (laneSite P s).N => (laneSite P u).emb l) (e.apply_symm_apply i).symm).trans
      (visitChart_read P.hl P.hd j c.1 c.2.2 u.1 u.2 c.2.1)
  exact (congrArg (transfer f r s x a) (atSlot s)).trans <|
    ((transfer_read f r s x a c.1 c.2.2 s.1 s.2 c.2.1).trans (ite_eq_left (Prod.eta s))).trans
      (congrArg₂ f (congrArg x (atSlot r).symm) (congrArg a (atSlot s).symm))

theorem transfer_saved :
    (laneSite P s).saved (Dusk.mark ∘ transfer f r s x a) = (laneSite P s).saved (Dusk.mark ∘ a) := by
  apply Site.saved_eq
  intro i hi
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical P).surjective i
  obtain ⟨⟨⟨g,w⟩,z,t⟩,rfl⟩ := (placeRank P).surjective j
  rw [physical_slot] at hi ⊢
  have ne : (w,b) ≠ s := by
    rintro rfl
    exact hi ⟨_,visitChart_read P.hl P.hd ⟨0,arity_pos _⟩ g t w b z⟩
  exact congrArg Dusk.mark ((transfer_read f r s x a g t w b z).trans (ite_eq_right ne))

#print axioms transfer_live
#print axioms transfer_saved
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
