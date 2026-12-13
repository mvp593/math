/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexVectorParts

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
noncomputable section
set_option maxHeartbeats 420000
variable {X : Type} {r : Regime X} {n : X → ℕ} {j : (i : X) → Fin (n i+1)}

private def skip (z : Tally × Tally) := bif Iter.small z then z.1 else z.1 ++ tally 1
private theorem skip_poly : Poly skip :=
  Poly.choose Iter.small_easy.poly Easy.fst.poly (Easy.fst.poly.app (Easy.const (tally 1)).poly)

theorem skip_index (k : (i : X) → Fin (n i)) (hk : r.Has (fun i => tally (k i).val))
    (hj : r.Has (fun i => tally (j i).val)) : r.Has (fun i => tally ((j i).succAbove (k i)).val) := by
  convert (hk.pair hj).thenDo skip_poly using 1
  funext i
  simp only [skip,Iter.small,tally_length,Fin.succAbove,Fin.lt_def,Fin.val_castSucc]
  split <;> simp [*,tally,List.replicate_add]

theorem VectorAt.remove {x : (i : X) → Bits (n i+1)} (h : VectorAt r x)
    (hn : r.Has (fun i => tally (n i))) (hj : r.Has (fun i => tally (j i).val)) :
    VectorAt r (n:=n) (fun i k => x i ((j i).succAbove k)) := by
  apply vectorBy hn
  intro I s f g k hk
  exact (h.pull g).get (k:=fun i => (j (f i)).succAbove (k i)) (skip_index k hk (j:=fun i => j (f i)) (g.get hj))

/-- Insertion is the transpose of deletion plus the selected coordinate. -/
theorem VectorAt.insert {x : (i : X) → Bits (n i)} {a : X → ZMod 2} (h : VectorAt r x) (ha : BitAt r a)
    (hn : r.Has (fun i => tally (n i))) (hj : r.Has (fun i => tally (j i).val)) :
    VectorAt r (n:=fun i => n i+1) (fun i => (j i).insertNth (α:=fun _ => ZMod 2) (a i) (x i)) := by
  have len := tallySum (b:=fun _ => 1) hn (Regime.fixed _)
  apply vectorBy len
  intro I s f g k hk
  have b := basisAt (n:=fun i => n (f i)+1) (g.get len) (k:=k) hk
  have first := (ha.pull g).mul (b.get (k:=fun i => j (f i)) (g.get hj))
  have rest := (h.pull g).dot (b.remove (n:=fun i => n (f i)) (j:=fun i => j (f i)) (g.get hn) (g.get hj))
  have e {m : ℕ} (p t : Fin (m+1)) (z : ZMod 2) (y : Bits m) :
      (p.insertNth (α:=fun _ => ZMod 2) z y) t = z * (Pi.single t 1 : Bits (m+1)) p +
        y ⬝ᵥ (fun l => (Pi.single t 1 : Bits (m+1)) (p.succAbove l)) := by
    rw [← dotProduct_single_one (p.insertNth (α:=fun _ => ZMod 2) z y) t,dotProduct,Fin.sum_univ_succAbove _ p]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove,dotProduct]
  simp only [e]
  exact first.add rest

#print axioms VectorAt.insert
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
