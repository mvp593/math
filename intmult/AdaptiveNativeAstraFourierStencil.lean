/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierTile
import AdaptiveNativeAstraFourierMeasuring

namespace AdaptiveTape.NativeFourier.Triangle
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
set_option maxHeartbeats 900000
variable {I X : Type} [Codec X] {R N : I → ℕ} {x : I → X}

private theorem submul {a b : I → ℕ} (c : Cost R N (fun i => a i*b i))
    (hp : ∀ i, 0 < a i*b i) : Cost R N a ∧ Cost R N b :=
  ⟨c.mono (fun i => Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left (hp i))),
   c.mono (fun i => Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right (hp i)))⟩

private theorem pieces {p l g s : I → ℕ} (cnt : Makes R N x (fun i => p i * (l i * (g i * (l i * s i)))))
    (pos : ∀ i, 0 < p i * (l i * (g i * (l i * s i))))
    (h : Cost R N l → Cost R N g → Cost R N s →
      Makes R N x l ∧ Makes R N x g ∧ Makes R N x s) :
    Fast R N x (fun i => board (p i) (l i) (g i) (s i)) := by
  have c := Makes.cost cnt
  have hp i := Nat.pos_of_mul_pos_right (pos i)
  have hl i := Nat.pos_of_mul_pos_left (pos i)
  have hg i := Nat.pos_of_mul_pos_left (hl i)
  have hs i := Nat.pos_of_mul_pos_left (hg i)
  have cl := (submul c pos).2
  obtain ⟨l',cg⟩ := submul cl hl
  obtain ⟨g',cs⟩ := submul cg hg
  obtain ⟨u,v,w⟩ := h l' g' (submul cs hs).2
  have t := Makes.mul u (Makes.mul v (Makes.mul u w cs) cg) cl
  have r : Makes R N x p := (Makes.div cnt t).eq (fun i => congrArg tally (Nat.mul_div_cancel _ (hl i)))
  exact generate r u v w (fun i => ⟨hp i,Nat.pos_of_mul_pos_right (hl i),
    Nat.pos_of_mul_pos_right (hg i),Nat.pos_of_mul_pos_left (hs i)⟩) c

theorem stencil {n f a b k u v count p : I → ℕ}
    (hn : Makes R N x n) (hf : Makes R N x f) (ha : Makes R N x a) (hb : Makes R N x b)
    (hk : Makes R N x k) (hu : Makes R N x u) (hv : Makes R N x v) (hc : Makes R N x count)
    (pos : ∀ i, 0 < count i)
    (fit : ∀ i, (a i+k i)*f i ≤ n i)
    (eq : ∀ i, p i * (2^f i * ((2^(n i-f i)*u i) * (2^f i *
      (2^(n i-(b i+(a i+k i)*f i+f i))*v i)))) = count i) :
    Fast R N x (fun i => board (p i) (2^f i) (2^(n i-f i)*u i)
      (2^(n i-(b i+(a i+k i)*f i+f i))*v i)) := by
  have ht := Makes.mul (Makes.add ha hk) hf ((Makes.cost hn).mono fit)
  have hw := Makes.sub hn (Makes.add (Makes.add hb ht) hf)
  apply pieces (hc.eq (fun i => congrArg tally (eq i).symm)) (fun i => (eq i).symm ▸ pos i)
  intro cl cg cs
  have hg i := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (lt_of_lt_of_eq (pos i) (eq i).symm)))
  have hs i := Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left (Nat.pos_of_mul_pos_left
    (Nat.pos_of_mul_pos_left (lt_of_lt_of_eq (pos i) (eq i).symm))))
  exact ⟨Makes.pow hf cl,Makes.mul (Makes.pow (Makes.sub hn hf) (submul cg hg).1) hu cg,
    Makes.mul (Makes.pow hw (submul cs hs).1) hv cs⟩

#print axioms stencil
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
