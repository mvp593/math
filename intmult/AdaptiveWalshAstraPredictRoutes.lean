/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictIncidence
import AdaptiveWalshAstraPredictEnrich

/-! Generate both charged endpoint and free lane addresses at reached
rectangle boundaries, from the original marker alone. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Routes
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Filter Route AdaptiveWalshVisitSpace Lookup
open private p queries_eq from AdaptiveWalshSharedPencil
noncomputable section
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 1024

def endpoints {k : ℕ} (b : Block k) := Gather.scan ((Lookup.deliver b).1.1,Gather.inventory k)

def lanes {k : ℕ} (b : Block k) := make (setup (canonical k),(pin b).2.2.2.2.2)

def ready (a : Parent) (b : Block a.k) := (rich a b,endpoints b,lanes b)

theorem setup_has : Mint.width.Has (fun k => setup (canonical k)) := by
  have h := (Mint.numbers_has.pair (Mint.numbers_has.thenDo nativeOrder_poly)).thenDo bankArg_poly
  simp only [nativeOrder_eq,bankArg_eq] at h
  exact h

theorem task : ∃ d C : ℕ, let t (u : Inside) := C*(u.parent.k+1)^d
    BoundedTask t t (fun u => send (input u)) (fun u => send (ready u.parent u.b)) := by
  obtain ⟨d,C,r⟩ := richTask
  have h : reg.Has (fun u => rich u.parent u.b) := ⟨_,⟨d,C,fun _ => le_rfl⟩,r.forget⟩
  have a : reg.Has input := Regime.self
  have k : reg.Has (fun u => tally u.parent.k) := Mint.readWidth Inside.parent Inside.hw (a.ez Easy.fst)
  have take {X : Type} [Codec X] {f : ℕ → X} (v : Mint.width.Has f) : reg.Has (fun u => f u.parent.k) :=
    k.chain (Task.BT.map v Lookup.scale)
  have ch : reg.Has (fun u => endpoints u.b) :=
    ((h.ez (Easy.snd.compose (Easy.fst.compose Easy.fst))).pair (take Gather.inventory_has)).thenDo Gather.scan_poly
  have v : reg.Has (fun u => pin u.b) := a.ez Easy.snd
  have free : reg.Has (fun u => lanes u.b) := ((take setup_has).pair
    (v.ez (show Easy (fun x : Pin => x.2.2.2.2.2) by fun_prop))).thenDo make_poly
  exact Mint.bounded_of_has (h.pair (ch.pair free))

variable {k : ℕ}

theorem charged (n i : ℕ) (hi : i < chargedRectCount k) (q : Fin (p k+1)) (b : Fin (walshShiftCount k)) :
    let r := (chargedList k)[i]'hi
    endpoints (n,Kind.prepare i q.val b) = (Gather.destinations r).map Gather.key ∧
    endpoints (n,Kind.collect i q.val b) = (Gather.destinations r).map Gather.key := by
  intro r
  have h : endpoints (n,Kind.collect i q.val b) = (Gather.destinations r).map Gather.key := by
    unfold endpoints
    rw [Lookup.collect n i hi q b]
    exact Gather.scan_eq r
  exact ⟨h,h⟩

theorem free (n : ℕ) (f : Rect k) : lanes (n,Kind.source f) = freeSeed (canonical k) f ∧
    lanes (n,Kind.deliver f) = freeSeed (canonical k) f ∧ lanes (n,Kind.commit f) = freeSeed (canonical k) f :=
  ⟨make_eq _ _,make_eq _ _,make_eq _ _⟩

#print axioms task
#print axioms charged
#print axioms free
end
end AdaptiveTape.SharedExecution.AstraPredict.Routes
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
