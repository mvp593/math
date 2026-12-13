/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexEdgesRun
import AdaptiveWalshFlexChart

/-! A single instruction for the charged and free transitions. Transform a
fresh view of the source, then accumulate a list of weighted lanes. The
source survives the instruction; only the accumulator is threaded. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshGrid
open WalshGeneratedPhysical VisitSplice MultiplierWorkDraft
noncomputable section
set_option maxHeartbeats 440000
variable {X : Type} {r : Regime X} {P : X → Parent}

abbrev Wave (k : ℕ) := Chart k × List (Edge k)

def perform {p : Parent} (x a : p.Bank) (w : Wave p.k) := edges (routeBank w.1 x) a w.2

def waveTime (p : InterchangeProgram) (u : Parent) (w : Wave u.k) (b : ℕ) :=
  routeTime p u + edgeTime u w.2 b

theorem waveTask (p : InterchangeProgram) (b : Environment r P) (w : (i : X) → Wave (P i).k)
    (gen : Generated r (k:=fun i => (P i).k) (fun i => (w i).1))
    (ls : r.Has (fun i => ticketsOf (P i) (w i).2)) :
    ∃ n : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, n ≤ (P (j i)).k) (m : I → ℕ)
      (_ : ∀ i, ∀ e ∈ (w (j i)).2, coeffWidth e.1 ≤ m i) (_ : ∀ i, m i ≤ (P (j i)).k+1)
      (x a : (i : I) → (P (j i)).Bank),
      BoundedTask (fun i => waveTime p (P (j i)) (w (j i)) (m i)) (fun i => stepRoom (P (j i)))
        (fun i => .fork (r.header (j i)) (send (bank (x i),bank (a i))))
        (fun i => send (bank (x i),bank (perform (x i) (a i) (w (j i))))) := by
  obtain ⟨h,chart⟩ := b.compile (s:=fun i => (w i).1) p gen
  obtain ⟨l,links⟩ := b.small ls
  obtain ⟨u,loop⟩ := edgeLoop
  refine ⟨h+l+u,?_⟩
  intro I j big m short small x a
  let R := P ∘ j
  let V i := (R i).volume
  let U i := stepRoom (R i)
  let T i := waveTime p (R i) (w (j i)) (m i)
  have vu i : V i ≤ U i := Nat.le_add_left ..
  have ut i : U i ≤ T i := (show U i ≤ routeTime p (R i) from Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have route := chart j (fun i => by have := big i; omega) x
  obtain ⟨make,cap⟩ := links j (fun i => by have := big i; omega)
  have step := loop R (fun i => (w (j i)).2) m (fun i => b.good _) (fun i => (Nat.le_add_left u (h+l)).trans (big i))
    cap short small (fun i => routeBank (w (j i)).1 (x i)) a
  let arg i := (r.header (j i),bank (x i),bank (a i))
  obtain ⟨C,head⟩ := make.endpointSize
  have bound i : size (arg i) ≤ (C+4)*(U i+1) := by
    have v : size (r.header (j i)) ≤ C*(U i+1) :=
      (max_le_iff.mp (head i)).1.trans (Nat.mul_le_mul_left C (Nat.add_le_add_right (vu i) 1))
    have hx : size (bank (x i)) ≤ U i := ((R i).words_le _).trans (vu i)
    have ha : size (bank (a i)) ≤ U i := ((R i).words_le _).trans (vu i)
    simp only [arg,size_prod,Nat.add_mul]; omega
  have get {Y : Type} [Codec Y] {f : Tree × Tree × Tree → Y} (hf : Easy f) :
      BoundedTask T U (send ∘ arg) (fun i => send (f (arg i))) :=
    (easyWithin U hf arg _ bound).mono ut (fun _ => le_rfl)
  have body := (get (f:=fun z => (z.1,z.2.1)) (by fun_prop)).pipe
    (route.mono (fun _ => Nat.le_add_right ..) (fun _ => le_rfl))
  have code := (get Easy.fst).pipe (make.mono (fun i => (vu i).trans (ut i)) vu)
  have both := body.fan (get (f:=fun z => z.2.2) (by fun_prop)) ut
  have result := (code.fan both ut).pipe (step.mono (fun _ => Nat.le_add_left ..) vu)
  exact (get (f:=fun z => z.2.1) (by fun_prop)).fan result ut

#print axioms waveTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
