/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFourierMint
import AdaptiveNativeAstraSolveUniform

namespace AdaptiveTape.NativeFourier
open NativeGood NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512
variable {p m n : ℕ} [Fact p.Prime]

def Generated.solver (g : Generated p m) : AstraSolve.Setup p m :=
  ⟨g.P,g.degree,g.tape,g.inj⟩

namespace Batch
variable (B : Batch) (hn : B.N = n) (hp : 2 < p) (hs : p ≤ B.m+2)

/-- One physical frequency, read from the two routed banks. No correction,
field relation, or node table is part of the solver's input. -/
def request (x : Fin n → ZMod p) (j : B.Freq) : AstraSolve.Request where
  m := B.m
  hm := B.arity
  p := p
  prime := Fact.out
  odd := hp
  small := hs
  σ := B.swaps.sign j.2
  px := B.T hn j (B.predict hn x)
  x := B.T hn j x

variable (g : Generated p B.m) (x : Fin n → ZMod p) (j : B.Freq)

theorem request_slice :
    (B.request hn hp hs x j).view g.solver = B.slice (g.setup hp) hn x j := by
  have hx : (B.request hn hp hs x j).inputX = B.T hn j ((g.setup hp).ι ∘ x) := by
    funext i
    exact (B.T_map hn (g.setup hp).ι.toAddMonoidHom j x i).symm
  unfold AstraSolve.Request.view
  rw [hx]
  rfl

theorem request_intertwined :
    (B.request hn hp hs x j).Intertwined g.solver := by
  unfold AstraSolve.Request.Intertwined
  refine Eq.trans ?_ (congrArg (fun s : NativeLabelWire.Repair.Data.Slice (Extension p B.m) B.R =>
    s.pred * ((g.setup hp).ι ∘ B.T hn j x)) (B.request_slice hn hp hs g x j).symm)
  refine funext (fun i : Fin B.R => ?_)
  change (g.setup hp).ι (B.T hn j (B.predict hn x) i) =
    (B.slice (g.setup hp) hn x j).pred i * (g.setup hp).ι (B.T hn j x i)
  rw [slice_pred,B.T_predict hn (g.setup hp).two,map_mul,map_intCast]

def projectedPair (A : Setup p B.m (Extension p B.m))
    (s : NativeLabelWire.Repair.Data.Slice (Extension p B.m) B.R) :=
  (residueBuffer (A.π ∘ s.z),residueBuffer (A.π ∘ s.fz))

theorem request_result :
    (B.request hn hp hs x j).result =
      (residueBuffer ((g.setup hp).π ∘ (B.slice (g.setup hp) hn x j).z),
       residueBuffer ((g.setup hp).π ∘ (B.slice (g.setup hp) hn x j).fz)) := by
  have ht := AstraSolve.Request.result_eq (B.request hn hp hs x j) g.solver
    (B.request_intertwined hn hp hs g x j)
  exact ht.trans (congrArg (B.projectedPair (g.setup hp)) (B.request_slice hn hp hs g x j))

/-- The computed projected corrections can be inverted over the base field.
This eliminates the extension from the backward chart visits. -/
theorem restore_base (A : Setup p B.m (Extension p B.m))
    (z : B.Freq → Fin B.R → Extension p B.m) :
    B.inverse hn (fun j => A.π ∘ z j) = B.restore A hn z := by
  apply B.faithful hn A.two
  intro j
  funext i
  rw [B.T_inverse hn A.two,restore,T_map,T_inverse _ _ A.twoK]
  rfl

#print axioms request_result
#print axioms restore_base
end Batch
end
end AdaptiveTape.NativeFourier
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
