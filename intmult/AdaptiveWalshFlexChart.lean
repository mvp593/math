/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSigns

/-! The uniform signed-permutation compiler. Both the gate program and the
quadratic coefficients are compact; the full mask is never supplied. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice AstraWeighted MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 470000
variable {X : Type} {r : Regime X} {P : X → Parent} {s : (i : X) → Chart (P i).k}

structure Generated (r : Regime X) {k : X → ℕ} (s : (i : X) → Chart (k i)) : Prop where
  tags : r.Has (fun i => (program (s i)).map tag)
  signs : ∃ q : (i : X) → Forms (k i), (∀ i, Quadratic (s i) (q i)) ∧ r.Has (fun i => matrices (q i))

theorem Environment.compile (b : Environment r P) (p : InterchangeProgram) (gen : Generated r s) :
    ∃ N : ℕ, ∀ {I : Type} (pick : I → X) (_ : ∀ i, N ≤ (P (pick i)).k) (x : (i : I) → (P (pick i)).Bank),
    BoundedTask (fun i => routeTime p (P (pick i))) (fun i => stepRoom (P (pick i)))
      (fun i => .fork (r.header (pick i)) (bank (x i))) (fun i => bank (routeBank (s (pick i)) (x i))) := by
  obtain ⟨q,hq,c⟩ := gen.signs
  obtain ⟨u,maskRun⟩ := b.signs (s:=s) (q:=q) hq c
  obtain ⟨v,make⟩ := b.small (queue_has (s:=s) b.wire gen.tags)
  obtain ⟨n,run⟩ := primitive p
  refine ⟨u+v+n,?_⟩
  intro I pick big x
  let R := P ∘ pick
  let chart i := s (pick i)
  let V i := (R i).volume
  let U i := stepRoom (R i)
  let T i := routeTime p (R i)
  have vu i : V i ≤ U i := Nat.le_add_left ..
  have ut i : U i ≤ T i := Nat.le_add_left ..
  obtain ⟨cmd,sz⟩ := make pick (fun i => by have := big i; omega)
  have signs := maskRun pick (fun i => by have := big i; omega)
  have output : BoundedTask V V (r.header ∘ pick) (fun i => send (mask (R i) (chart i),queue (R i) (chart i))) :=
    signs.fan cmd (fun _ => le_rfl)
  have cap i : (instructions R chart (fun j => key (R j)) i).count ≤ U i := by
    rw [queue_eq]; exact (sz i).trans (vu i)
  have body := router R chart (fun j => key (R j)) (run R chart (fun _ => b.good _) (fun i =>
    le_trans (Nat.le_add_left n (u+v)) (big i))) cap vu x
  simp only [queue_eq] at body
  have early : BoundedTask T U (fun i => .fork (r.header (pick i)) (bank (x i)))
      (fun i => send ((mask (R i) (chart i),queue (R i) (chart i)),bank (x i))) := by
    apply (output.left (fun i => bank (x i))).bound 1 2
    · intro i; have := (vu i).trans (ut i); omega
    · intro i
      have h : (bank (x i)).count ≤ V i := (P (pick i)).words_le _
      have := vu i; omega
  have move : Easy (fun z : (List Bool × List (Header.Wire × Tag)) × Tree => (z.1.1,z.1.2,z.2)) := by fun_prop
  exact (early.postEasy move ut).pipe body

#print axioms Environment.compile
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
