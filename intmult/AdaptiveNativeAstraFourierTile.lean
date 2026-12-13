/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraFourierWiden

namespace AdaptiveTape.NativeFourier.Triangle
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 750000
variable {I X : Type} [Codec X] {R N P L G S : I → ℕ} {x : I → X}

def base (l g : ℕ) := ((List.ofFn (fun i : Fin l => List.ofFn (cmp i))).map
  (List.replicate g)).flatten.flatten

def tile (l g s : ℕ) := ((base l g).map (List.replicate s)).flatten

def board (p l g s : ℕ) := (List.replicate p (tile l g s)).flatten

theorem tile_eq (l g s : ℕ) : tile l g s =
    (List.ofFn (fun a : Fin l => (List.ofFn (fun _ : Fin g =>
      (List.ofFn (fun b : Fin l => List.ofFn (fun _ : Fin s => cmp a b))).flatten)).flatten)).flatten := by
  simp only [tile,base,List.map_flatten,List.map_ofFn,List.map_replicate,Function.comp_def,
    List.ofFn_const,List.flatten_flatten]

theorem tile_width (l g s : ℕ) : (tile l g s).length = l*(g*(l*s)) := by
  rw [tile_eq,flat_length (w := g*(l*s)) _ ,List.length_ofFn]
  intro y hy; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hy
  rw [flat_length (w := l*s) _,List.length_ofFn]
  intro z hz; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
  rw [flat_length (w := s) _,List.length_ofFn]
  intro a ha; obtain ⟨k,rfl⟩ := List.mem_ofFn.mp ha; exact List.length_ofFn

theorem generate (hp : Fast R N x (fun i => tally (P i))) (hl : Fast R N x (fun i => tally (L i)))
    (hg : Fast R N x (fun i => tally (G i))) (hs : Fast R N x (fun i => tally (S i)))
    (pos : ∀ i, 0 < P i ∧ 0 < L i ∧ 0 < G i ∧ 0 < S i)
    (cost : Cost R N (fun i => P i * (L i * (G i * (L i * S i))))) :
    Fast R N x (fun i => board (P i) (L i) (G i) (S i)) := by
  have c := cost.mono (b := fun i => L i * (G i * (L i * S i))) (fun i => Nat.le_mul_of_pos_left _ (pos i).1)
  have c' := c.mono (b := fun i => L i * (G i * L i)) (fun i =>
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (pos i).2.2.2)))
  have a := square hl (c'.mono (fun i => Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (pos i).2.2.1)))
  have h : Fast R N x (fun i => base (L i) (G i)) := by
    apply flatten; apply flatten; apply widen a hg; apply (c'.times 7).mono
    intro i
    refine (Nat.mul_le_mul_left _ ((sizeTab _ (B := 1+L i*(3+1)) (fun _ =>
      sizeTab _ (B := 3) (fun _ => le_rfl))).trans (factor (pos i).2.1 (pos i).2.1))).trans ?_
    exact le_of_eq (by ac_rfl)
  have t : Fast R N x (fun i => tile (L i) (G i) (S i)) := by
    apply flatten; apply widen h hs; apply (c.times 5).mono
    intro i
    exact (Nat.mul_le_mul_left _ (rawSize _ _ (pos i).2.2.1 (pos i).2.1)).trans (le_of_eq (by ac_rfl))
  apply flatten; apply Fast.replicate hp t
  refine ((cost.times 10)).mono ?_
  intro i
  obtain ⟨p,l,g,s⟩ := pos i
  have hsiz := sizeList (tile (L i) (G i) (S i)) (B := 3) (fun _ _ => le_rfl)
  rw [tile_width] at hsiz
  have hpos := Nat.mul_pos l (Nat.mul_pos g (Nat.mul_pos l s))
  refine (Nat.mul_le_mul (show P i+1 ≤ 2*P i by omega) (hsiz.trans (show _ ≤ 5*(L i*(G i*(L i*S i))) by omega))).trans ?_
  exact le_of_eq (by ring)

#print axioms generate
end AdaptiveTape.NativeFourier.Triangle
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
