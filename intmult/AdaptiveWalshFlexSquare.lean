/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexHalves

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot
open WalshGeneratedPhysical VisitSplice AstraWeighted
noncomputable section
set_option maxHeartbeats 490000

abbrev CellTest := (Tally × Tally) × Tally → Bool

def square (f : CellTest) (n : Tally) :=
  let line (z : Tally × Tally) := polyPush f (z,Iter.lineup (z.1 ++ z.1))
  polyPush line (n,Iter.lineup (n ++ n))

theorem square_poly {f : CellTest} (hf : Poly f) : Poly (square f) := by
  have line : Poly (fun z : Tally × Tally => polyPush f (z,Iter.lineup (z.1 ++ z.1))) :=
    (Poly.identity.pair ((Easy.fst.poly.app Easy.fst.poly).compose Iter.poly_line)).compose
      (Poly.push default [] hf)
  exact (Poly.identity.pair ((Poly.identity.app Poly.identity).compose Iter.poly_line)).compose
    (Poly.push [] [] line)

theorem square_eq (f : CellTest) (n : ℕ) (m : Form (n+n))
    (e : ∀ i j : Fin (n+n), f ((tally n,tally i.val),tally j.val) = (m i j == 1)) :
    square f (tally n) = walshQuadraticRows m := by
  have h : tally n ++ tally n = tally (n+n) := by simp only [tally,List.replicate_add]
  simp only [square,polyPush,h,Iter.lined,List.map_ofFn,Function.comp_def,e,walshQuadraticRows]

def same : CellTest := fun p => Gauss.eqb (p.1.2,p.2)
def cross : CellTest := fun p => Gauss.eqb (p.1.2 ++ p.1.1,p.2)
def both : CellTest := fun p => cross p || Gauss.eqb (p.2 ++ p.1.1,p.1.2)

theorem square_same : Poly (square same) := square_poly (by unfold same; fun_prop)
theorem square_cross : Poly (square cross) := square_poly (by unfold cross; fun_prop)
theorem square_both : Poly (square both) := by
  apply square_poly
  have bin : Poly (fun z : Bool × Bool => z.1 || z.2) := Iter.conn_easy.poly
  have h : Poly (fun p : (Tally × Tally) × Tally =>
    (cross p,Gauss.eqb (p.2 ++ p.1.1,p.1.2))) := by unfold cross; fun_prop
  exact h.compose bin

theorem same_eq (n : ℕ) : square same (tally n) = walshQuadraticRows (diagonal n) := by
  apply square_eq; intro i j
  simp only [same,Gauss.eqb,tally_length,diagonal,Matrix.of_apply]
  split <;> simp_all

theorem cross_eq (n : ℕ) : square cross (tally n) = walshQuadraticRows (across n) := by
  apply square_eq; intro i j
  simp only [cross,Gauss.eqb,tally_length,List.length_append,across,Matrix.of_apply]
  split <;> simp_all

theorem both_eq (n : ℕ) : square both (tally n) = walshQuadraticRows (exchange n) := by
  apply square_eq; intro i j
  simp only [both,cross,Gauss.eqb,tally_length,List.length_append,exchange,Matrix.of_apply]
  apply Bool.eq_iff_iff.mpr
  split <;> simp_all

theorem half_realizes : Realizes Mint.width halfWidth :=
  Mint.queries.plus (Mint.labelLength.times Mint.letters)

theorem copies {X : Type} [Codec X] {f : ℕ → X} (h : Mint.width.Has f) :
    Mint.width.Has (fun k => List.ofFn (fun _ : Fin (labelWidth k) => f k)) := by
  have len : Mint.width.Has (fun k => tally (labelWidth k)) := Mint.labels
  simpa only [List.ofFn_const,List.map_const',tally_length] using (len.pair h).thenDo Packed.chamber

theorem constantRows (s : (k : ℕ) → Signed (A k))
    (lin : Mint.width.Has (fun k => walshQuadraticRows (s k).address.toLinearMap.toMatrix'))
    (ph : ∀ k, (s k).phase = (preChart k).phase) : Generated Mint.width (k:=id) (fun k _ => s k) := by
  let q (k : ℕ) : Forms k := fun _ => across (halfWidth k)
  refine generated_of_rows (k:=id) (s:=fun k _ => s k) (copies lin) q ?_ ?_
  · intro k v y
    rw [ph]; exact across_eval (walshQueryCount k) (extra k) y
  · have half : Mint.width.Has (fun k => tally (halfWidth k)) := half_realizes
    have form := half.thenDo square_cross
    simp only [cross_eq] at form
    exact copies (f:=fun k => walshQuadraticRows (across (halfWidth k))) form

theorem pre_generated : Generated Mint.width (k:=id) (fun k _ => preChart k) := by
  apply constantRows preChart _ (fun _ => rfl)
  have half : Mint.width.Has (fun k => tally (halfWidth k)) := half_realizes
  convert half.thenDo square_same using 1
  funext k
  rw [pre_matrix,same_eq]; rfl

theorem post_generated : Generated Mint.width (k:=id) (fun k _ => postChart k) := by
  apply constantRows postChart _ (fun k => funext (outer_phase k))
  have half : Mint.width.Has (fun k => tally (halfWidth k)) := half_realizes
  convert half.thenDo square_both using 1
  funext k
  rw [post_matrix,both_eq]; rfl

#print axioms pre_generated
#print axioms post_generated
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
