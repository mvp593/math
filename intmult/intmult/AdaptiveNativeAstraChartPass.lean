/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.BoundedProductRight
import OAI.Computability.IntegerMultiplication.Code.Dup

/-! Linear-in-a-fixed-budget command combinators. They keep *one* budget
throughout (no exponents on a live bank) and get temporary sizes from the
actual stack-height certificate. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space
noncomputable section
variable {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]

def Fits (E t : I → ℕ) := ∃ K : ℕ, ∀ i, t i ≤ K * (E i + 1)

def Pass (E : I → ℕ) (x : I → X) (y : I → Y) :=
  BoundedTask E E (fun i => send (x i)) (fun i => send (y i))

variable {E t s : I → ℕ} {x : I → X} {y : I → Y} {z : I → Z}

namespace Fits

theorem mono (h : Fits E s) (h' : ∀ i, t i ≤ s i) : Fits E t := by
  obtain ⟨K,hK⟩ := h; exact ⟨K,fun i => (h' i).trans (hK i)⟩

theorem add (h : Fits E t) (g : Fits E s) : Fits E (fun i => t i + s i) := by
  obtain ⟨K,hK⟩ := h; obtain ⟨L,hL⟩ := g
  exact ⟨K+L,fun i => by rw [Nat.add_mul]; exact Nat.add_le_add (hK i) (hL i)⟩

theorem scale (h : Fits E t) (K : ℕ) : Fits E (fun i => K*t i) := by
  obtain ⟨L,hL⟩ := h; exact ⟨K*L,fun i => by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (hL i)⟩

theorem const (E : I → ℕ) (K : ℕ) : Fits E (fun _ => K) :=
  ⟨K,fun _ => Nat.le_mul_of_pos_right _ (Nat.succ_pos _)⟩

theorem budget (E : I → ℕ) : Fits E E := ⟨1,fun _ => by simp⟩

theorem succ (h : Fits E t) : Fits E (fun i => t i + 1) := h.add (const _ 1)

end Fits

namespace Pass

theorem ofTask (h : BoundedTask t s (fun i => send (x i)) (fun i => send (y i)))
    (ht : Fits E t) (hs : Fits E s) : Pass E x y := by
  obtain ⟨T,hT⟩ := ht.succ; obtain ⟨S,hS⟩ := hs.succ
  exact h.bound T S hT hS

theorem counts (h : Pass E x y) : Fits E (fun i => size (x i)) ∧ Fits E (fun i => size (y i)) := by
  obtain ⟨cmd,K,hK⟩ := h
  have hsum : ∀ i, size (x i) ≤ K * (E i + 1) ∧ size (y i) ≤ K * (E i + 1) := by
    intro i
    obtain ⟨n,_,run⟩ := hK i [] (fun _ => []) 0 (fun _ => le_rfl)
    have h₁ := run.start 0; have h₂ := run.finish 0
    rw [letters_here] at h₁ h₂
    simp only [Tree.spell_length,letters,List.flatMap_nil,List.append_nil,Nat.zero_add] at h₁ h₂
    exact ⟨h₁,h₂⟩
  exact ⟨⟨K,fun i => (hsum i).1⟩,⟨K,fun i => (hsum i).2⟩⟩

theorem trans (h : Pass E x y) (g : Pass E y z) : Pass E x z :=
  ofTask (BoundedTask.compose h g) ((Fits.budget E).add (Fits.budget E))
    ((Fits.budget E).mono (by simp))

theorem easy (hx : Fits E (fun i => size (x i))) (f : X → Y) (hf : Easy f) :
    Pass E x (fun i => f (x i)) :=
  ofTask (BoundedTask.of_time (hf.on x)) hx (hx.add hx)

theorem post (h : Pass E x y) (f : Y → Z) (hf : Easy f) :
    Pass E x (fun i => f (y i)) := h.trans (easy h.counts.2 f hf)

theorem eq (h : Pass E x y) {w : I → Y} (he : ∀ i, y i = w i) : Pass E x w := by
  rwa [← funext he]

theorem pair (h : Pass E x y) (g : Pass E x z) : Pass E x (fun i => (y i,z i)) := by
  have hx := h.counts.1; have hy := h.counts.2
  have h₁ : Pass E (fun i => (x i,x i)) (fun i => (y i,x i)) :=
    ofTask (BoundedTask.left h (fun i => send (x i))) (Fits.budget E) ((Fits.budget E).add hx)
  have h₂ : Pass E (fun i => (y i,x i)) (fun i => (y i,z i)) :=
    ofTask (BoundedTask.right g (fun i => send (y i))) (hy.add (Fits.budget E)) ((Fits.budget E).add hy)
  exact ((easy hx _ Easy.clone).trans h₁).trans h₂

theorem duplicate {n w : I → ℕ}
    (hn : Pass E x (fun i => tally (n i))) (hw : Pass E x (fun i => tally (w i)))
    (hp : Fits E (fun i => n i * w i)) :
    Pass E x (fun i => List.replicate (n i) (tally (w i))) := by
  let u := fun i => (tally (n i),tally (w i))
  have hu : Pass E x u := hn.pair hw
  have hc : Fits E (fun i => ((u i).1.length+1)*size (u i).2) := by
    apply (((hp.scale 2).add hn.counts.2).add hw.counts.2).mono
    intro i; simp only [u,size_tally,tally_length,Nat.succ_mul,Nat.mul_add,Nat.mul_one,Nat.zero_mul,Nat.mul_zero]
    omega
  have h : Pass E u (fun i => List.replicate (u i).1.length (u i).2) :=
    ofTask (BoundedTask.of_time ((Code.generate (X := Tally)).on u)) hc (hu.counts.2.add hc)
  exact (hu.trans h).eq (fun i => by simp [u])

theorem product {n w : I → ℕ}
    (hn : Pass E x (fun i => tally (n i))) (hw : Pass E x (fun i => tally (w i)))
    (hp : Fits E (fun i => n i * w i)) :
    Pass E x (fun i => tally (n i * w i)) := by
  apply ((duplicate hn hw hp).post List.flatten Easy.flatten).eq
  intro i
  generalize n i = k
  induction k with
  | zero => simp [tally]
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons,ih,Nat.succ_mul,Nat.add_comm]
    simp [tally]
end Pass

#print axioms Pass.pair
#print axioms Pass.product
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
