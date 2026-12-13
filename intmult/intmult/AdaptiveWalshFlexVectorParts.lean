/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexVector

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open private fieldWord from AdaptiveWalshTapeQuadraticPhase
noncomputable section
set_option maxHeartbeats 410000
variable {X : Type} {r : Regime X} {n m : X → ℕ}

theorem tallySum {a b : X → ℕ} (ha : r.Has (fun i => tally (a i))) (hb : r.Has (fun i => tally (b i))) :
    r.Has (fun i => tally (a i+b i)) := by
  simpa only [tally,List.replicate_add] using (ha.pair hb).ez Easy.append

theorem VectorAt.parts {x : (i : X) → Bits (n i+m i)} (h : VectorAt r x)
    (hn : r.Has (fun i => tally (n i))) (hm : r.Has (fun i => tally (m i))) :
    VectorAt r (n:=n) (fun i => (splitBits (n i) (m i) (x i)).1) ∧
    VectorAt r (n:=m) (fun i => (splitBits (n i) (m i) (x i)).2) := by
  constructor
  · apply vectorBy hn
    intro I s j a z hz
    exact (h.pull a).get (k:=fun i => Fin.castAdd (m (j i)) (z i)) hz
  · apply vectorBy hm
    intro I s j a z hz
    exact (h.pull a).get (k:=fun i => Fin.natAdd (n (j i)) (z i)) (tallySum (a.get hn) hz)

theorem VectorAt.join {x : (i : X) → Bits (n i)} {y : (i : X) → Bits (m i)}
    (h : VectorAt r x) (g : VectorAt r y) : VectorAt r (n:=fun i => n i+m i)
      (fun i => (splitBits (n i) (m i)).symm (x i,y i)) := by
  unfold VectorAt fieldWord at *
  have e (i : X) (z : Bits (n i+m i)) :
      (List.ofFn fun j => z j == 1) = (List.ofFn fun j => (splitBits (n i) (m i) z).1 j == 1) ++
        (List.ofFn fun j => (splitBits (n i) (m i) z).2 j == 1) := List.ofFn_add
  simp only [e,LinearEquiv.apply_symm_apply]
  exact (h.pair g).ez Easy.append

theorem VectorAt.move {x : (i : X) → Bits (n i)} (h : VectorAt r x) (e : ∀ i, n i = m i) :
    VectorAt r (n:=m) (fun i => (e i) ▸ x i) := by
  obtain rfl := funext e
  exact h

theorem VectorAt.add {x y : (i : X) → Bits (n i)} (h : VectorAt r x) (g : VectorAt r y)
    (hn : r.Has (fun i => tally (n i))) : VectorAt r (n:=n) (fun i => x i + y i) := by
  apply vectorBy hn
  intro I s j a z hz
  exact ((h.pull a).get (k:=z) hz).add ((g.pull a).get (k:=z) hz)

theorem BitAt.scale {x : (i : X) → Bits (n i)} {b : X → ZMod 2} (g : BitAt r b) (h : VectorAt r x)
    (hn : r.Has (fun i => tally (n i))) : VectorAt r (n:=n) (fun i => b i • x i) := by
  apply vectorBy hn
  intro I s j a z hz
  exact (g.pull a).mul ((h.pull a).get (k:=z) hz)

#print axioms VectorAt.parts
#print axioms VectorAt.join
#print axioms VectorAt.move
#print axioms VectorAt.add
#print axioms BitAt.scale
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
