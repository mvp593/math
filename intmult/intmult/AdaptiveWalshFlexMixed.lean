/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexReady
import AdaptiveWalshAstraPredictRedeem

namespace AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitOverhead AdaptiveWalshVisitSpace
open private charge from AdaptiveWalshAstraPredictRedeem
noncomputable section
set_option maxHeartbeats 520000
set_option synthInstance.maxSize 1024

/-- Recursive replies are charged once, while only the local time (not the
residual stack) grows with address width. -/
theorem mixed (op : Cmd) : ∃ cmd : Cmd, ∃ i C B : ℕ,
    ∀ (p : Parent) (d : Driver p) (src : CoreSource) (x : State p) (L t u : ℕ),
    p.volume ≤ u → u ≤ t → p.s.w = componentBits p.k → count (A p.k) p.s ≤ 2^(2*p.k) →
    priceBracket p i C ≤ 4*p.volume → size (script p src (canonical p.k)) ≤ p.volume →
    Locals p d src op (L*t) (L*u) x →
    ∀ (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ),
    let qs := reachedJobs p d src x
    let T := (L+2)*t
    let U := (L+2)*u
    (∀ j ∈ qs, Port.Permit body env time S (reached j)) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (.fork (send (script p src (canonical p.k))) (packed p x)) r)
      (pile 0 (packed p (result p d src x)) r)
      (B*((p.predictorVisits src).length+1)*T + (qs.map (time ∘ reached)).sum)
      (b + (S+B*U)) (S+B*U) := by
  obtain ⟨i,C,K,B,c,step⟩ := dispatch op
  refine ⟨batch c,i,C,5*B+225,?_⟩
  intro p d src x L t u hv ht hw hcnt price head loc body env time S qs T U child r b hr
  have huv : p.volume ≤ U := hv.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hu := (volume_pos p).trans huv
  have hh := head.trans huv
  have hut : U ≤ T := Nat.mul_le_mul_left _ ht
  have act := ready (K := K) (R := U) (V := T) hw hcnt price
    (Nat.mul_le_mul_right t (by omega)) (by unfold U; rw [Nat.add_mul]; omega) loc child
  have headerBound (e : Event) (he : e ∈ events p d src x) : size e.header ≤ U := by
    apply le_trans _ hh
    rw [← event_headers p d src x]
    exact (size_bel (List.mem_map_of_mem he)).le
  have fin := loc.ends.2.trans (show L*u ≤ U by apply Nat.mul_le_mul_right; omega)
  have run := run_batch (send ∘ Event.header) Event.input Event.output
    (fun e => B*T+(Credit.fee p e*T+e.bill (time ∘ reached))) c (body :: env) U (S+B*U) (S+B*U)
    (chain p d src x) (fun e he => (act e he).1) fin
    (fun e he => step (loop c) body env time T U S hu hut p e (headerBound e he) (act e he).1 (act e he).2) r b hr
  rw [headers_eq,List.sum_map_add,List.map_const',List.sum_replicate_nat,List.sum_map_add,List.sum_map_mul_right,bill] at run
  refine run.mono ?_ (Nat.add_le_add_left ?_ _) ?_
  · have h := charge (B := B) (event_bound p d src x) (hu.trans hut) (hh.trans hut) (Credit.fee_bound p d src x)
    unfold qs
    change _ + 110*(size (script p src (canonical p.k))+1) ≤ _
    omega
  · change dataSpace U (size (script p src (canonical p.k))) (S+B*U) ≤ _
    unfold dataSpace; rw [Nat.add_mul,Nat.mul_assoc]; omega
  · change returnSpace (size (script p src (canonical p.k))) (S+B*U) ≤ _
    unfold returnSpace; rw [Nat.add_mul,Nat.mul_assoc]; omega

#print axioms mixed
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape.SplitCost
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
