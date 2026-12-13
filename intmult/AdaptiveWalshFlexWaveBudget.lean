/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexWaveInput
import AdaptiveWalshFlexClosed
import AdaptiveWalshWidthBudget

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex MultiplierWorkDraft Filter
noncomputable section
set_option maxHeartbeats 480000
variable {X : Type} {A : X → Type} {r : Regime (Sigma A)} {P : X → Parent} {s : Regime X}

def MaxBill (p : InterchangeProgram) (d : ℕ) (u : Parent) :=
  (W u.k^d+1) * sweepTime p u (W u.k^d)

def WaveFits {k : ℕ} {Y : Type} (w : Y → Wave k) (l : List Y) (m : ℕ) :=
  l.length ≤ m ∧ ∀ e ∈ l, (w e).2.length ≤ m ∧ ∀ f ∈ (w e).2, coeffWidth f.1 ≤ m

theorem waveBudget (p : InterchangeProgram) (d : ℕ) {D : Budget}
    (cost : D.Covers (MaxBill p d) stepRoom) (base : Environment s P)
    (b : Environment r (fun z => P z.1))
    (w : (i : X) → A i → Wave (P i).k) (l : (i : X) → List (A i))
    (gen : Generated r (k:=fun z => (P z.1).k) (fun z => (w z.1 z.2).1))
    (ls : r.Has (fun z => ticketsOf (P z.1) (w z.1 z.2).2))
    (plan : s.Has (fun i => (l i).map (fun e => r.header ⟨i,e⟩)))
    (fit : ∀ᶠ k : ℕ in atTop, ∀ i, (P i).k = k → WaveFits (w i) (l i) (W k^d)) :
    ∃ n : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, n ≤ (P (j i)).k)
      (x a : (i : I) → (P (j i)).Bank),
      BoundedTask (fun i => D.scan (P (j i))) (fun i => min (D.scan (P (j i))) (D.store (P (j i))))
        (fun i => .fork (s.header (j i)) (send (bank (x i),bank (a i))))
        (fun i => bank (waves (w (j i)) (l (j i)) (x i) (a i))) := by
  obtain ⟨n,run⟩ := waveInput p base b w l gen ls plan
  obtain ⟨C,h⟩ := cost
  obtain ⟨m,hm⟩ := eventually_atTop.1 ((h.and fit).and (walshBatchWidth_pow_fits d))
  refine ⟨n+m,?_⟩
  intro I j big x a
  let R := P ∘ j
  have all i := hm (R i).k (by have := big i; exact (Nat.le_add_left m n).trans this)
  have cap i := (all i).1.1 _ (base.good (j i))
  have lengths i := (all i).1.2 (j i) rfl
  have small i : W (R i).k^d ≤ (R i).k+1 :=
    (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans ((all i).2.trans ((Nat.div_le_self _ _).trans (Nat.le_succ _)))
  apply (run j (fun i => (Nat.le_add_right n m).trans (big i)) _ small (fun i => (lengths i).2) x a).bound C C
  · intro i
    apply le_trans _ ((cap i).1.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))
    exact Nat.succ_le_succ (Nat.mul_le_mul_right _ (Nat.succ_le_succ (lengths i).1))
  · intro i
    have smallU : stepRoom (R i) ≤ MaxBill p d (R i) :=
      (show stepRoom (R i) ≤ routeTime p (R i) from Nat.le_add_left ..).trans
        ((Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _)))
    have scan := (Nat.succ_le_succ smallU).trans (cap i).1
    change stepRoom (R i) + 1 ≤ C * (min (D.scan (R i)) (D.store (R i)) + 1)
    rcases le_total (D.scan (R i)) (D.store (R i)) with v|v
    · rw [min_eq_left v]; exact scan.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))
    · rw [min_eq_right v]; exact (cap i).2.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

#print axioms waveBudget
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
