/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTickets
import AdaptiveWalshFlexChargeFits
import AdaptiveWalshFlexProgram

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space
open WalshGeneratedPhysical VisitSplice VisitSplice.Root.Flex AstraWeighted MultiplierWorkDraft Filter
open private p queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 480000
set_option synthInstance.maxSize 1024
variable {X : Type} {r : Regime X} {P : X → Parent} {D : Budget} {d : ℕ}
  {s : (i : X) → Shift (P i).k} {u : (i : X) → Lookup.ChargedRow (P i).k}

theorem collectRun (machine : InterchangeProgram) (hd : 3 ≤ d) (cost : D.Covers (MaxBill machine d) stepRoom)
    (b : Environment r P) (h : r.Has (fun i => tally (s i).val))
    (keys : r.Has (fun i => (Gather.destinations (u i)).map Gather.key))
    (c : (i : X) → Chart (P i).k) (gen : Generated r c) :
    ∃ n : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, n ≤ (P (j i)).k)
      (x : (i : I) → (P (j i)).Bank),
      BoundedTask (fun i => D.scan (P (j i))) (fun i => min (D.scan (P (j i))) (D.store (P (j i))))
        (fun i => .fork (r.header (j i)) (send (bank (x i),bank (p:=P (j i)) 0)))
        (fun i => bank (liftRows (pool (u (j i)) (s (j i))) (routeBank (c (j i)) (x i)))) := by
  let a : Program r (fun _ => [()]) Tally := ⟨fun _ _ => [],Dom.const _ (size ([] : Tally)),Regime.fixed [[]]⟩
  let w (i : X) (_ : Unit) : Wave (P i).k := (c i,fanIn (s i) (Gather.destinations (u i)))
  have t := fanIn_has b (s:=s) h (l:=fun i => Gather.destinations (u i)) keys
  obtain ⟨n,run⟩ := waveBudget machine d cost b (a.env b) w (fun _ => [()]) (a.chart gen)
    (a.inheritHas t) a.plan (Eventually.of_forall fun _ i e => e ▸ fanIn_fits (u i) (s i) (c i) hd)
  refine ⟨n,?_⟩
  intro I j big x
  have z := run j big x (fun _ => 0)
  simp only [waves,List.foldl_cons,List.foldl_nil,w,perform,pool_eq] at z
  exact z

def recipients (b : Environment r P) (keys : r.Has (fun i => (Gather.destinations (u i)).map Gather.key)) :
    Program r (fun i => Gather.destinations (u i)) Tally where
  tag _ := Gather.key
  build := keys
  small := by
    have h : r.Has (fun i => tally (labelWidth (P i).k)) := b.atWidth Mint.labels
    apply (h.extent.map Sigma.fst).mono
    intro z
    change size (tally (label _ z.2).val) ≤ size (tally (labelWidth (P z.1).k))
    have : (label _ z.2).val < labelWidth (P z.1).k := (label _ z.2).isLt
    simp only [size_tally,tally_length]; omega

set_option maxHeartbeats 580000 in
theorem scatterRun (machine : InterchangeProgram) (hd : 3 ≤ d) (cost : D.Covers (MaxBill machine d) stepRoom)
    (b : Environment r P) (h : r.Has (fun i => tally (s i).val))
    (a : Program r (A:=fun i => WalshFilmLabel (P i).k) (fun i => Gather.destinations (u i)) Tally)
    (key : a.item.Has (fun z => Gather.key (k:=(P z.1).k) z.2))
    (f : X → HermiteFraction) (weight : r.Has f)
    (short : ∀ i, coeffWidth (f i) ≤ W (P i).k^d)
    (c : (i : X) → Chart (P i).k)
    (gen : Generated a.item (k:=fun z => (P z.1).k) (fun z _ => c z.1 z.2)) :
    ∃ n : ℕ, ∀ {I : Type} (j : I → X) (_ : ∀ i, n ≤ (P (j i)).k)
      (x y : (i : I) → (P (j i)).Bank),
      BoundedTask (fun i => D.scan (P (j i))) (fun i => min (D.scan (P (j i))) (D.store (P (j i))))
        (fun i => .fork (r.header (j i)) (send (bank (x i),bank (y i))))
        (fun i => bank (waves (dispatch (k:=(P (j i)).k) (f (j i)) (c (j i)) (s (j i)))
          (Gather.destinations (u (j i))) (x i) (y i))) := by
  let w (i : X) := dispatch (k:=(P i).k) (f i) (c i) (s i)
  have t := dispatch_has (X:=Sigma (fun i => WalshFilmLabel (P i).k))
    (r:=a.item) (P:=fun z => P z.1) (s:=fun z => s z.1) (v:=fun z => z.2) (q:=fun z => f z.1)
    (a.env b) (a.inheritHas (f:=fun i => tally (s i).val) h) key (a.inheritHas (f:=f) weight) (fun z => c z.1)
  have fits (i : X) : WaveFits (w i) (Gather.destinations (u i)) (W (P i).k^d) := by
    refine ⟨endpoints_fits (u i) hd,fun v _ => ⟨?_,?_⟩⟩
    · change 1 ≤ W (P i).k^d; have := charge_room (P i).k hd; omega
    · intro e he; obtain rfl := List.mem_singleton.mp he; exact short i
  refine waveBudget (P:=P) (r:=a.item) (A:=fun i => WalshFilmLabel (P i).k) machine d cost b (a.env b) w
    (fun i => Gather.destinations (u i)) ?_ ?_ a.plan ?_
  · exact gen
  · exact t
  · exact Eventually.of_forall fun _ i e => e ▸ fits i

#print axioms scatterRun
#print axioms collectRun
#print axioms recipients
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
