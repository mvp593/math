/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitFunding
import AdaptiveWalshAstraPredictRoute

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice Filter
noncomputable section
set_option maxHeartbeats 380000

def parked (q : Site) (x : Fin q.M → Record q.k) := q.saved (Dusk.mark ∘ x)
def live (q : Site) (x : Fin q.M → Record q.k) := List.ofFn (Dusk.mark ∘ (x ∘ q.emb))

/-- The control synthesis for any single lane is paid by the bank itself. -/
theorem detach : ∃ n : ℕ, ∀ {I : Type} (q : I → Site)
    (_ : ∀ i, (q i).s.w = componentBits (q i).k)
    (_ : ∀ i, (q i).M ≤ 2^(2*(q i).k)) (_ : ∀ i, 2^((q i).k/2) ≤ (q i).M)
    (_ : ∀ i, n ≤ (q i).k) (x : (i : I) → Fin (q i).M → Record (q i).k),
    BoundedTask (fun i => (q i).payload) (fun i => (q i).payload)
      (fun i => send ((q i).key,List.ofFn (Dusk.mark ∘ x i)))
      (fun i => send (parked (q i) (x i),live (q i) (x i))) := by
  obtain ⟨d,C,r⟩ := Site.dispatch_row
  obtain ⟨n,h⟩ := eventually_atTop.1 (eventually_poly_compactBound_le_pow_half C d)
  refine ⟨n,?_⟩
  intro I q w hi lo big x
  have cost i : Site.localClock d C (q i) + 1 ≤ 2*((q i).payload+1) := by
    have small : size (q i).key ≤ compactBound (q i).k := header_size_le _ (w i) (hi i)
    have cap : (q i).M ≤ (q i).payload :=
      (Nat.le_mul_of_pos_right _ (by omega : 0 < 384*(q i).k+24)).trans (Nat.le_succ _)
    have u := (Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right small 1) d)).trans
      ((h _ (big i)).trans ((lo i).trans cap))
    unfold Site.localClock; omega
  exact (r q x).bound 2 2 cost cost

theorem attach {I : Type} (q : I → Site) (x : (i : I) → Fin (q i).M → Record (q i).k) :
    BoundedTask (fun i => (q i).payload) (fun i => (q i).payload)
      (fun i => send (parked (q i) (x i),live (q i) (x i)))
      (fun i => send (List.ofFn (Dusk.mark ∘ x i))) := by
  apply (Site.install_bank q (fun i => Dusk.mark ∘ x i)).bound 2 4 <;> intro i
  all_goals
    have h : size ((q i).saved (Dusk.mark ∘ x i),List.ofFn ((Dusk.mark ∘ x i) ∘ (q i).emb)) ≤
        2*(q i).payload := (q i).install_cost (x i) (x i ∘ (q i).emb)
    dsimp only
    omega

#print axioms detach
#print axioms attach
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
