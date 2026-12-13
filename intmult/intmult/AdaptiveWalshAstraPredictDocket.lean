/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictLookup

/-! Each physical mark gives access to its charged descriptor, exact
shifted scatter coefficient or free weight, and the query sign table.
The producer costs poly(k) even though the bank need not be compact. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Lookup
open OAI.Computability.IntegerMultiplication Code Bits Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape
open private beta queryWeight p queries_eq from AdaptiveWalshSharedPencil
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 1024

structure Inside where
  parent : Parent
  hw : parent.s.w = componentBits parent.k
  high : count (A parent.k) parent.s ≤ 2^(2*parent.k)
  b : Block parent.k
  legal : b ∈ plan parent.k

def scale (u : Inside) := u.parent.k

def input (u : Inside) := mark u.parent u.b

theorem extent : Dom scale (fun u => size (input u)) := by
  have h := script_has.extent.map (fun u : Inside => (⟨u.parent,u.hw,u.high⟩,.input))
  apply h.mono
  intro u
  have mem : Sum.inl (β := Child) (input u) ∈ script u.parent .input (canonical u.parent.k) :=
    List.mem_flatMap.mpr ⟨u.b,u.legal,List.mem_cons_self⟩
  have z := (size_bel mem).le
  rw [size_inl] at z
  exact (Nat.le_add_right ..).trans z

def reg : Regime Inside := ⟨scale,fun u => send (input u),extent⟩

def deliver {k : ℕ} (m : Block k) :=
  (charge (tables k,pin m), free (params k,pin m),signs k)

theorem task : ∃ d C : ℕ, let t (u : Inside) := C*(u.parent.k+1)^d
    BoundedTask t t (fun u => send (input u)) (fun u => send (deliver u.b)) := by
  have a : reg.Has input := Regime.self
  have k : reg.Has (fun u => tally u.parent.k) := Mint.readWidth Inside.parent Inside.hw (a.ez Easy.fst)
  have take {X : Type} [Codec X] {f : ℕ → X} (h : Mint.width.Has f) : reg.Has (fun u => f u.parent.k) :=
    k.chain (Task.BT.map h scale)
  have v : reg.Has (fun u => pin u.b) := a.ez Easy.snd
  exact Mint.bounded_of_has ((((take tables_has).pair v).thenDo charge_poly).pair
    ((((take params_has).pair v).thenDo free_poly).pair (take signs_has)))

variable {k : ℕ}

def chargedWord (r : ChargedRow k) (q : Fin (walshQueryCount k)) (b : Fin (walshShiftCount k)) :=
  hermiteFractionMul (half (beta k b q == 1),walshChargedCoefficientWord (walshHalfLabels k) r.1)

theorem collect (n i : ℕ) (hi : i < chargedRectCount k) (q : Fin (p k+1)) (b : Fin (walshShiftCount k)) :
    let r := (chargedList k)[i]'hi
    (deliver (n,Kind.collect i q.val b)).1 = (packet r, chargedWord r (q.cast (queries_eq k)) b) := by
  intro r
  have e : Iter.pick default ((chargedList k).map packet,tally i) = packet r := by
    rw [Iter.search _ _ _ (by rw [List.length_map]; exact hi),List.getElem_map]; rfl
  have c : q.val = (q.cast (queries_eq k)).val := rfl
  simp only [deliver,charge,select,tables,pin,e,weight_packet,signs,Iter.entry,c]
  rfl

theorem scatter {w : ℕ} (r : ChargedRow k) (q : Fin (walshQueryCount k)) (b : Fin (walshShiftCount k))
    (x a : Dusk.Grain w) :
    walshGrainMulAdd (chargedWord r q b) x a = walshGrainMulAdd (exactFraction
      (queryWeight k b q * hermiteFractionValue (walshRectangleAtCoefficientWord k (.inl r)))) x a := by
  apply Mac.substitute
  · exact hermiteFractionMul_valid _ _ (half_correct b q).1 (walshChargedCoefficientWord_spec _ _).2
  · rw [chargedWord,hermiteFractionMul_value,(half_correct b q).2]; rfl

theorem freeWord (n : ℕ) (f : Rect k) :
    (deliver (n,Kind.deliver f)).2.1 = walshRectangleAtCoefficientWord k (.inr f) := by
  have h : bitCutDistance f.val.1 ≤ 2*walshHalfLabels k := by
    unfold bitCutDistance
    calc
      _ ≤ ∑ _ : Fin (2*walshHalfLabels k), 1 := Finset.sum_le_sum fun i _ => by split <;> decide
      _ = _ := by simp
  simp only [deliver,free,params,pin,Tests.fixedFrame,Tests.distance_eq,walshFreeCoeffWordWire_eq _ _ h]
  rfl

#print axioms task
#print axioms collect
#print axioms scatter
#print axioms freeWord
end
end AdaptiveTape.SharedExecution.AstraPredict.Lookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
