/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWave

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice MultiplierWorkDraft
open private pair_size from AdaptiveWalshFlexEdgesRun
noncomputable section
set_option maxHeartbeats 480000
variable {X : Type} {A : X → Type} {r : Regime (Sigma A)} {P : X → Parent}

def sweepTime (p : InterchangeProgram) (u : Parent) (b : ℕ) :=
  routeTime p u + (b+1) * ((b+1) * u.volume)

def waves {p : Parent} {Y : Type} (w : Y → Wave p.k) (l : List Y) (x a : p.Bank) :=
  l.foldl (fun z e => perform x z (w e)) a

private theorem waveFold {p : Parent} {Y : Type} (w : Y → Wave p.k) (l : List Y) (x a : p.Bank) :
    l.foldl (fun z : p.Bank × p.Bank => fun e => (z.1,perform z.1 z.2 (w e))) (x,a) =
      (x,waves w l x a) := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih => exact ih (perform x a (w e))

/-- Both the program and its lane lists vary with the input. No bank-sized
intermediate is ever stored per program entry. -/
theorem waveRun (p : InterchangeProgram) (b : Environment r (fun z => P z.1))
    (w : (i : X) → A i → Wave (P i).k) (l : (i : X) → List (A i))
    (gen : Generated r (k:=fun z => (P z.1).k) (fun z => (w z.1 z.2).1))
    (ls : r.Has (fun z => ticketsOf (P z.1) (w z.1 z.2).2)) :
    ∃ n : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, n ≤ (P (j i)).k) (m : I → ℕ)
      (_ : ∀ i, m i ≤ (P (j i)).k+1)
      (_ : ∀ i, ∀ e ∈ l (j i), (w (j i) e).2.length ≤ m i ∧ ∀ f ∈ (w (j i) e).2, coeffWidth f.1 ≤ m i)
      (_ : ∀ i, (Task.forest (fun e => r.header ⟨j i,e⟩) (l (j i))).count ≤ (P (j i)).volume)
      (x a : (i : I) → (P (j i)).Bank),
      BoundedTask (fun i => ((l (j i)).length+1)*sweepTime p (P (j i)) (m i))
        (fun i => stepRoom (P (j i)))
        (fun i => .fork (Task.forest (fun e => r.header ⟨j i,e⟩) (l (j i))) (send (bank (x i),bank (a i))))
        (fun i => bank (waves (w (j i)) (l (j i)) (x i) (a i))) := by
  obtain ⟨n,run⟩ := waveTask p b (fun z => w z.1 z.2) gen ls
  refine ⟨n,?_⟩
  intro I j big m small limit fit x a
  let R i := P (j i)
  let T i := sweepTime p (R i) (m i)
  let U i := stepRoom (R i)
  let J := (i : I) × {e // e ∈ l (j i)} × (R i).Bank × (R i).Bank
  let pick (z : J) : Sigma A := ⟨j z.1,z.2.1.val⟩
  have one := run pick (fun z => big z.1) (fun z => m z.1) (fun z => (limit z.1 _ z.2.1.property).2)
    (fun z => small z.1) (fun z => z.2.2.1) (fun z => z.2.2.2)
  have cost (z : J) : waveTime p (R z.1) (w (j z.1) z.2.1.val) (m z.1) ≤ T z.1 :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.add_le_add_right (limit _ _ z.2.1.property).1 1)) _
  have vu i : (R i).volume ≤ U i := Nat.le_add_left ..
  have ut i : U i ≤ T i := (show U i ≤ routeTime p (R i) from Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have triple i : U i ≤ 3*U i := Nat.le_mul_of_pos_left _ (by decide)
  have full := replay (D:=fun i => (R i).Bank × (R i).Bank) (fun i => l (j i))
    (fun i e => r.header ⟨j i,e⟩) (fun _ z => send (bank z.1,bank z.2))
    (fun i z e => (z.1,perform z.1 z.2 (w (j i) e))) (fun i => (x i,a i)) T (fun i => 3*U i)
    (one.mono cost (fun z => triple z.1)) (fun i => (fit i).trans ((vu i).trans (triple i)))
    (fun i z => (pair_size z.1 z.2).trans (Nat.mul_le_mul_left 3 (vu i)))
  simp only [waveFold] at full
  apply (full.postEasy Easy.snd (fun i => Nat.le_add_left ..)).bound 3 3
  · intro i
    change (l (j i)).length*T i + 3*U i + 1 ≤ 3*(((l (j i)).length+1)*T i+1)
    rw [Nat.add_mul,one_mul]; have := ut i; omega
  · intro i; change 3*U i+1 ≤ 3*(U i+1); omega

#print axioms waveRun
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
