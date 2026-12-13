/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintFleet
import AdaptiveNativeAstraMintAgenda
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! Local accounting algebra for a constant number of full-bank passes or
loops with polynomially many passes. Binary parameters may be unbounded;
no polynomial dependence on the spectator payload is hidden here. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalsh
set_option maxHeartbeats 800000

variable {I J X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
    {R N : I → ℕ} {x : I → X} {y : I → Y} {z : I → Z} {a b : I → ℕ}

def Cost (R N a : I → ℕ) : Prop := ∃ C e, ∀ i, a i ≤ C*bill R N e i

def Fast (R N : I → ℕ) (x : I → X) (y : I → Y) : Prop :=
  ∃ e, BoundedTask (bill R N e) (bill R N e) (fun i => send (x i)) (fun i => send (y i))

def Fits (R N : I → ℕ) (x : I → X) : Prop := Cost R N (fun i => size (x i))

namespace Cost

theorem mono (h : Cost R N a) (le : ∀ i, b i ≤ a i) : Cost R N b := by
  obtain ⟨C,e,H⟩ := h; exact ⟨C,e,fun i => (le i).trans (H i)⟩

theorem add (h : Cost R N a) (k : Cost R N b) : Cost R N (fun i => a i + b i) := by
  obtain ⟨C,d,H⟩ := h; obtain ⟨K,e,G⟩ := k
  refine ⟨C+K,d+e,fun i => ?_⟩; rw [Nat.add_mul]
  exact Nat.add_le_add ((H i).trans (Nat.mul_le_mul_left _ (bill_mono (Nat.le_add_right d e) i)))
    ((G i).trans (Nat.mul_le_mul_left _ (bill_mono (Nat.le_add_left e d) i)))

theorem factor (h : Cost R N a) (k : Dom R b) : Cost R N (fun i => a i*b i) := by
  obtain ⟨C,d,H⟩ := h; obtain ⟨e,K,G⟩ := k
  refine ⟨C*K,d+e,fun i => (Nat.mul_le_mul (H i) (G i)).trans ?_⟩
  unfold bill; rw [pow_add]; exact le_of_eq (by ac_rfl)

theorem clock (R N : I → ℕ) (e : ℕ) : Cost R N (bill R N e) := ⟨1,e,fun _ => by simp⟩

theorem vol (R N : I → ℕ) : Cost R N N := (clock R N 0).mono fun _ => by simp [bill]

theorem setup (h : Dom (overhead R N) a) : Cost R N a := setup_price h

theorem const (R N : I → ℕ) (c : ℕ) : Cost R N (fun _ => c) := setup (Dom.const _ _)

theorem small (N : I → ℕ) (h : Dom R a) : Cost R N a :=
  setup (h.sub ((Dom.base _).mono (fun _ => Nat.le_add_right ..)))

theorem times (c : ℕ) (h : Cost R N a) : Cost R N (fun i => c * a i) := by
  obtain ⟨K,e,H⟩ := h
  exact ⟨c*K,e,fun i => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (H i)⟩

theorem unary (h : Cost R N a) : Fits R N (fun i => tally (a i)) := by
  unfold Fits; simp only [size_tally,tally_length]; exact (h.times 2).add (const _ _ 1)

end Cost

namespace Fits

theorem pair (h : Fits R N x) (g : Fits R N y) : Fits R N (fun i => (x i,y i)) :=
  ((Cost.add h g).add (Cost.const _ _ 1))

theorem easy (h : Fits R N x) {f : X → Y} (g : Easy f) : Fits R N (fun i => f (x i)) := by
  obtain ⟨K,H⟩ := g.length
  exact (Cost.times K h).mono (fun i => H _)

end Fits

namespace Fast

theorem bounded (ha : Cost R N a) (hb : Cost R N b)
    (h : BoundedTask a b (fun i => send (x i)) (fun i => send (y i))) : Fast R N x y := by
  obtain ⟨C,d,H⟩ := ha; obtain ⟨K,e,G⟩ := hb
  refine ⟨d+e,h.bound (C+1) (K+1) ?_ ?_⟩
  · intro i
    have := (H i).trans (Nat.mul_le_mul_left C (bill_mono (Nat.le_add_right d e) i))
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega
  · intro i
    have := (G i).trans (Nat.mul_le_mul_left K (bill_mono (Nat.le_add_left e d) i))
    rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega

theorem task (hx : Fits R N x) (ha : Cost R N a)
    (h : Task a (fun i => send (x i)) (fun i => send (y i))) : Fast R N x y :=
  bounded ha (Cost.add hx ha) (BoundedTask.of_time h)

theorem easy (hx : Fits R N x) {f : X → Y} (g : Easy f) : Fast R N x (fun i => f (x i)) :=
  task hx hx (g.on x)

theorem start (h : Fast R N x y) : Fits R N x := by
  obtain ⟨e,H⟩ := h; obtain ⟨C,hC⟩ := counts H
  exact (Cost.times C ((Cost.clock _ _ e).add (Cost.const _ _ 1))).mono (fun i => (hC i).1)

theorem finish (h : Fast R N x y) : Fits R N y := by
  obtain ⟨e,H⟩ := h; obtain ⟨C,hC⟩ := counts H
  exact (Cost.times C ((Cost.clock _ _ e).add (Cost.const _ _ 1))).mono (fun i => (hC i).2)

theorem on (h : Fast R N x y) (u : J → I) : Fast (R ∘ u) (N ∘ u) (x ∘ u) (y ∘ u) := by
  obtain ⟨e,H⟩ := h; exact ⟨e,H.on u⟩

theorem thenDo (h : Fast R N x y) (k : Fast R N y z) : Fast R N x z := by
  obtain ⟨d,H⟩ := h; obtain ⟨e,G⟩ := k
  have time := (Cost.clock R N d).add (Cost.clock R N e)
  exact bounded time (time.mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))) (H.compose G)

theorem left (h : Fast R N x y) (hz : Fits R N z) : Fast R N (fun i => (x i,z i)) (fun i => (y i,z i)) := by
  obtain ⟨d,H⟩ := h; have t := Cost.clock R N d
  exact bounded t (t.add hz) (H.left (fun i => send (z i)))

theorem right (h : Fast R N x y) (hz : Fits R N z) : Fast R N (fun i => (z i,x i)) (fun i => (z i,y i)) := by
  obtain ⟨d,H⟩ := h; have t := Cost.clock R N d
  exact bounded (Cost.add hz t) (t.add hz) (H.right (fun i => send (z i)))

theorem pair (h : Fast R N x y) (k : Fast R N x z) : Fast R N x (fun i => (y i,z i)) :=
  ((easy h.start (Easy.identity.pair Easy.identity)).thenDo (h.left h.start)).thenDo (k.right h.finish)

theorem eq (h : Fast R N x y) {y' : I → Y} (e : ∀ i, y i = y' i) : Fast R N x y' := funext e ▸ h

theorem mint {r : Regime I} (hs : r.scale = overhead R N) (hh : ∀ i, r.header i = send (x i))
    (h : Mint r y) (hy : Fits R N y) : Fast R N x y := by
  obtain ⟨t,ht,H⟩ := h
  have g := r.gauge
  rw [hs] at ht g
  rw [funext hh] at H g
  exact task (Cost.setup g) ((Cost.setup ht).add hy) H

#print axioms Fast.bounded
#print axioms Fast.pair
#print axioms Fast.mint
end Fast
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
