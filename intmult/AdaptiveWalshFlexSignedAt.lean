/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexVector

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 470000
variable {X : Type} {r : Regime X} {n : X → ℕ}
  {u v : (i : X) → Signed (n i)}

abbrev Bilinear (n : ℕ) := LinearMap.BilinForm (ZMod 2) (Bits n)

/-- A computational specification using vectors, without expanding any
matrix entries by hand. The two test vectors are independent. -/
def SignedAt (r : Regime X) {n : X → ℕ} (u : (i : X) → Signed (n i)) :=
  ∃ q : (i : X) → Bilinear (n i), (∀ i x, (u i).phase x = q i x x) ∧
    ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j →
      ∀ x y : (i : I) → Bits (n (j i)), VectorAt s x → VectorAt s y →
        VectorAt s (n:=fun i => n (j i)) (fun i => (u (j i)).address (x i)) ∧
        BitAt s (fun i => q (j i) (x i) (y i))

theorem SignedAt.seq (a : SignedAt r u) (b : SignedAt r v) :
    SignedAt r (n:=n) (fun i => (u i).seq (v i)) := by
  obtain ⟨q,hq,f⟩ := a
  obtain ⟨t,ht,g⟩ := b
  refine ⟨fun i => q i + (t i).compl₁₂ (u i).address.toLinearMap (u i).address.toLinearMap,?_,?_⟩
  · intro i x
    change (u i).phase x + (v i).phase ((u i).address x) = _
    rw [hq,ht]; rfl
  · intro I s j h x y hx hy
    obtain ⟨ax,aq⟩ := f j h x y hx hy
    have ay := (f j h y y hy hy).1
    obtain ⟨bx,bq⟩ := g j h _ _ ax ay
    exact ⟨bx,aq.add bq⟩

theorem SignedAt.rows (a : SignedAt r u) (len : r.Has (fun i => tally (n i))) :
    r.Has (fun i => walshQuadraticRows (u i).address.toLinearMap.toMatrix') ∧
    ∃ q : (i : X) → Form (n i), (∀ i x, (u i).phase x = freePhaseEval (q i) x) ∧
      r.Has (fun i => walshQuadraticRows (q i)) := by
  obtain ⟨q,hq,run⟩ := a
  constructor
  · apply matrixBy len (fun i => (u i).address.toLinearMap.toMatrix')
    intro I s j a y x hy hx
    have b := basisAt (n:=fun i => n (j i)) (a.get len) (k:=x) hx
    have f := (run j a _ _ b b).1
    exact f.get (k:=y) hy
  · refine ⟨fun i => (q i).toMatrix',?_,?_⟩
    · intro i x; rw [hq,freePhaseEval,← Matrix.toBilin'_apply',Matrix.toBilin'_toMatrix']
    · apply matrixBy len (fun i => (q i).toMatrix')
      intro I s j a x y hx hy
      have b := basisAt (n:=fun i => n (j i)) (a.get len) (k:=x) hx
      have c := basisAt (n:=fun i => n (j i)) (a.get len) (k:=y) hy
      simp only [LinearMap.BilinForm.toMatrix'_apply]
      exact (run j a _ _ b c).2

theorem generateBy {P : X → Parent} (b : Environment r P) (c : (i : X) → Chart (P i).k)
    (gen : ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j →
      ∀ v : (i : I) → WalshFilmLabel (P (j i)).k, s.Has (fun i => Gather.key (v i)) →
      SignedAt s (n:=fun i => A (P (j i)).k) (fun i => c (j i) (v i))) : Generated r c := by
  have l : r.Has (fun i => tally (labelWidth (P i).k)) := b.atWidth Mint.labels
  let a := indices l
  have access : Access a.item r Sigma.fst := ⟨fun _ => rfl,a.inheritHas (f:=r.header) Regime.self⟩
  let v (z : (i : X) × Fin (labelWidth (P i).k)) := (label (P z.1).k).symm z.2
  have key : a.item.Has (fun z => Gather.key (v z)) := by
    simp only [Gather.key,v,Equiv.apply_symm_apply]
    exact a.readTag
  have one := gen _ access v key
  have len : r.Has (fun i => tally (A (P i).k)) := b.atWidth Mint.arity
  obtain ⟨lin,q,hq,ph⟩ := one.rows (access.get len)
  apply generated_of_rows (s:=c) (tabulate l (fun i t => walshQuadraticRows
    (c i ((label (P i).k).symm t)).address.toLinearMap.toMatrix') lin) (fun i t => q ⟨i,t⟩)
  · intro i w y
    have e := hq ⟨i,label (P i).k w⟩ y
    simp only [v,Equiv.symm_apply_apply] at e
    exact e
  · exact tabulate l (fun i t => walshQuadraticRows (q ⟨i,t⟩)) ph

#print axioms generateBy
#print axioms SignedAt.seq
#print axioms SignedAt.rows
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
