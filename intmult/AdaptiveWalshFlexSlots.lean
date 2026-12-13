/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexUnpadded
import AdaptiveWalshFlexColumns

/-! Relate the variable-arity chart layout to the physical XOR's address order. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint PhysicalWalshNode
open FlatWalshNode (NodeAddress axisSize rowPos xorIndex_rowPos)
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private arity_pos inner_eq from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 450000

def predecessor (k : ℕ) := A k - 1

def index {k : ℕ} (j : Fin (A k)) : Fin (predecessor k+1) :=
  Fin.cast (Nat.sub_add_cancel (arity_pos k)).symm j

private def order {n : ℕ} (hn : 0 < n) (s : Shape) (z : Addr n (n^(s.level-1))) : ℕ :=
  let e : n-1+1 = n := Nat.sub_add_cancel hn
  (KernelScaleLayout.rank (cast (congrArg (fun a => Addr a (n^(s.level-1))) e.symm) z)).val

private theorem order_xor {n : ℕ} (hn : 0 < n) (s : Shape) (q : ℕ) (u v : Fin n)
    (z : Addr n (n^(s.level-1))) (t : Fin s.suff) :
    let e := (Nat.sub_add_cancel hn).symm
    let pos (x : Addr n (n^(s.level-1))) :=
      q * (2^(n*(2*(n^(s.level-1)))) * s.suff) + (order hn s x * s.suff + t.val)
    xorIndex (n-1) (Fin.cast e u,Fin.cast e v) s (pos z) = pos (xorColumn (u,v) ∘ z) := by
  cases n with
  | zero => omega
  | succ a =>
    have pos (x : NodeAddress a s) :
        q * (axisSize a s * s.suff) + (order hn s x * s.suff + t.val) = rowPos a s q x t := by
      change q * (axisSize a s * s.suff) + ((KernelScaleLayout.rank x).val * s.suff + t.val) = _
      unfold rowPos; ring
    change xorIndex a (u,v) s (q * (axisSize a s * s.suff) + (order hn s z * s.suff + t.val)) =
      q * (axisSize a s * s.suff) + (order hn s (xorColumn (u,v) ∘ z) * s.suff + t.val)
    rw [pos,pos,xorIndex_rowPos]

variable {P : Parent}

theorem slot_xor (u v : Fin (A P.k)) (g : Group P) (t : Fin P.s.suff) (l : WalshFilmLabel P.k)
    (b : Shift P.k) (z : Addr (A P.k) (H P.k P.s)) :
    xorIndex (predecessor P.k) (index u,index v) P.s (slot (p:=P) ((g,l),z,t) b).val =
      (slot (p:=P) ((g,l),xorColumn (u,v) ∘ z,t) b).val := by
  change xorIndex _ _ _ (ordinal P.hl g t l b z) = ordinal P.hl g t l b (xorColumn (u,v) ∘ z)
  simp only [ordinal,cell_val,inner_eq _ _ P.hl]
  exact order_xor (arity_pos P.k) P.s (g.val*W P.k+(role l b).val) u v z t

#print axioms slot_xor
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
