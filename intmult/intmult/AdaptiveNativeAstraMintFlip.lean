/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSpeed
import AdaptiveNativeAstraMintTranspose

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 800000

variable {I A : Type} [Codec A] [Inhabited A] {P R N B : I → ℕ}

namespace Narrow

theorem reversible (f : (i : I) → Fin (R i) → Fin (P i) → A)
    (hb : ∀ i j u, size (f i j u) ≤ B i)
    (cost : Cost R N (fun i => overhead (P i) (R i) (B i))) :
    Fast R N (fun i => (tally (R i),outer f i)) (inner f) ∧
    Fast R N (fun i => ((tally (R i),tally (P i)),inner f i)) (outer f) := by
  have vol : Cost R N (budget P R B) := by
    unfold budget; simp only [Nat.mul_comm (R _+1)]
    exact (cost.add (Cost.const _ _ 1)).factor ((Dom.base _).add (Dom.const _ 1))
  obtain ⟨h,g⟩ := transpose f hb
  have front : Fast R N (fun i => (tally (R i),outer f i,([] : Rect A)))
      (fun i => (Code.fill ([] : List A) (tally (P i)),(inner f i).reverse)) := Fast.bounded vol vol h
  have back : Fast R N (fun i => (tally (R i),Code.fill ([] : List A) (tally (P i)),(inner f i).reverse))
      (fun i => (outer f i,([] : Rect A))) := Fast.bounded vol vol g
  constructor
  · have ent := front.start.easy (show Easy (fun p : Tally × Rect A × Rect A => (p.1,p.2.1)) by fun_prop)
    have init := Fast.easy ent (show Easy (fun p : Tally × Rect A => (p.1,p.2,([] : Rect A))) by fun_prop)
    exact ((init.thenDo front).thenDo (Fast.easy front.finish (Easy.snd.compose Easy.reverse))).eq
      (fun _ => List.reverse_reverse _)
  have p : Cost R N P := cost.mono (fun i => by
    unfold overhead
    have := Nat.le_mul_of_pos_right (P i) (show 0 < 1+R i*(B i+1)+1 by omega)
    omega)
  have ent := ((Cost.small N (Dom.base R)).unary.pair p.unary).pair
    (show Fits R N (inner f) from (Fast.finish (show Fast R N (fun i => (tally (R i),outer f i,([] : Rect A)))
      (inner f) from (front.thenDo (Fast.easy front.finish (Easy.snd.compose Easy.reverse))).eq
        (fun _ => List.reverse_reverse _))))
  have init := Fast.easy ent (show Easy (fun x : (Tally × Tally) × Rect A =>
    (x.1.1,Code.fill ([] : List A) x.1.2,x.2.reverse)) by fun_prop)
  exact (init.thenDo back).thenDo (Fast.easy back.finish Easy.fst)

end Narrow

variable {T : I → ℕ}

def blockSize (t b : ℕ) := 1+t*(b+1)

theorem outer_cost (hp : ∀ i, 0 < P i) (hr : ∀ i, 0 < R i) (ht : ∀ i, 0 < T i)
    (hN : ∀ i, P i * R i * T i = N i) (hb : Dom R B) :
    Cost R N (fun i => Narrow.overhead (P i) (R i) (blockSize (T i) (B i))) := by
  refine (((Cost.vol R N).factor (hb.add (Dom.const _ 10))).times 3).mono ?_
  intro i
  have h₁ := Nat.le_mul_of_pos_right (P i) (hr i)
  have h₂ := Nat.le_mul_of_pos_left (R i) (hp i)
  have h₃ := Nat.le_mul_of_pos_right (P i*R i) (ht i)
  rw [← hN i,Narrow.overhead,blockSize]
  nlinarith [hp i]

#print axioms Narrow.reversible
#print axioms outer_cost
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
