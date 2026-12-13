/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictDocket
import AdaptiveWalshAstraPredictRoute

/-! A uniform compiler that discharges all coefficient/descriptor advice
for a rectangle command. The child bank and the parked context are held
on the data stack, not rescanned during coefficient computation. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Lookup
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Filter Route AdaptiveWalshVisitSpace
open private paid from AdaptiveWalshAstraPredictOpen
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 1024

def rich (a : Parent) (b : Block a.k) := (mark a b,deliver b)

theorem richTask : ∃ d C : ℕ, let t (u : Inside) := C*(u.parent.k+1)^d
    BoundedTask t t (fun u => send (input u)) (fun u => send (rich u.parent u.b)) := by
  obtain ⟨d,C,r⟩ := task
  have h : reg.Has (fun u => deliver u.b) := ⟨_,⟨d,C,fun _ => le_rfl⟩,r.forget⟩
  exact Mint.bounded_of_has ((show reg.Has input from Regime.self).pair h)

private theorem cost (d C : ℕ) : ∃ M : ℕ, ∀ p : Parent, Good p p.k → C*(p.k+1)^d ≤ M*p.volume := by
  obtain ⟨n,h⟩ := eventually_atTop.1 (paid C d)
  refine ⟨C*(n+1)^d+1,?_⟩
  intro p g
  rcases le_total n p.k with l|l
  · exact (h _ l p rfl g.low).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  · exact ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.succ_le_succ l) d)).trans (Nat.le_succ _)).trans
      (Nat.le_mul_of_pos_right _ (volume_pos p))

def Enriched (op : Cmd) (L : ℕ) (p : Parent) (b : Block p.k) (x y : Tree) :=
  ∀ env r base, DeckCap base r → BoundedFits env op (pile 0 (.fork (send (rich p b)) x) r) (pile 0 y r)
    (L*p.volume) (base+L*p.volume) (L*p.volume)

private theorem starts {op : Cmd} {L : ℕ} {p : Parent} {b : Block p.k} {x y : Tree}
    (h : Enriched op L p b x y) : x.count ≤ L*p.volume := by
  obtain ⟨_,_,run⟩ := h [] (fun _ => []) 0 (fun _ => le_rfl)
  have a := run.start 0
  rw [letters_here] at a
  simp only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add,Tree.count] at a
  omega

theorem compile (op : Cmd) (L : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ, ∀ p : Parent, Good p p.k →
    ∀ b ∈ plan p.k, ∀ x y : Tree, Enriched op L p b x y → Ordinary cmd (K*p.volume) (mark p b) x y := by
  obtain ⟨d,C,h⟩ := richTask
  obtain ⟨c,A,make⟩ := (h.on (Prod.fst : Inside × Tree → Inside)).left (fun i => i.2)
  obtain ⟨M,price⟩ := cost d C
  let B := A*(M+L+1)
  let K := B+L+2
  refine ⟨c.join op,K,?_⟩
  intro p g b hb x y run env r base hr
  let u : Inside := ⟨p,g.width,g.high,b,hb⟩
  let t := C*(p.k+1)^d
  have m : t ≤ M*p.volume := price _ g
  have xcap := starts run
  have v := volume_pos p
  have sm : A*(t+x.count+1) ≤ B*p.volume := by
    unfold B; rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
    rw [Nat.add_mul,Nat.add_mul,one_mul]; omega
  have tm : A*(t+1) ≤ B*p.volume := (Nat.mul_le_mul_left _ (by omega : t+1 ≤ t+x.count+1)).trans sm
  have k : K*p.volume = B*p.volume+L*p.volume+2*p.volume := by unfold K; ring
  have a := (make (u,x) env r base hr).mono tm (Nat.add_le_add_left (sm.trans (show B*p.volume ≤ K*p.volume by omega)) base) sm
  have z := (run env r base hr).mono le_rfl (show _ ≤ base+K*p.volume by omega) (show _ ≤ K*p.volume by omega)
  exact (a.join z (by omega)).mono (by omega) le_rfl le_rfl

#print axioms richTask
#print axioms compile
end
end AdaptiveTape.SharedExecution.AstraPredict.Lookup
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
