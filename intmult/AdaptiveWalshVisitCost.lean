/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitBank

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion

private theorem parked_size {X G : Type} [Codec X] (l : List G) (u v w : G → List X) (b : ℕ) :
    size (park l u w b) + size (l.map v).flatten =
      size (flat l u v w) + l.length * (2*b+6) + 1 := by
  induction l with
  | nil => simp [park,flat]
  | cons i l ih =>
    have hv := size_append_right (v i) (l.map v).flatten
    have hf := size_append_right (u i ++ (v i ++ w i)) (flat l u v w)
    have h₁ := size_append_right (u i) (v i ++ w i)
    have h₂ := size_append_right (v i) (w i)
    change size ((u i,tally b,w i) :: park l u w b) + size (v i ++ (l.map v).flatten) =
      size ((u i ++ (v i ++ w i)) ++ flat l u v w) + (l.length+1) * (2*b+6) + 1
    rw [size_cons,size_prod]; dsimp only
    rw [size_prod]; dsimp only
    rw [size_tally,tally_length,Nat.succ_mul l.length]; omega

private theorem marks_size {m k : ℕ} (x : Fin m → Record k) :
    size (List.ofFn (Dusk.mark ∘ x)) = m * (384*k+24) + 1 := by
  have h (l : List (Fin m)) : size (l.map (Dusk.mark ∘ x)) = l.length * (384*k+24) + 1 := by
    induction l with
    | nil => simp
    | cons i l ih =>
      rw [List.map_cons,size_cons,Function.comp_apply,record_size,ih,List.length_cons,Nat.succ_mul l.length]; omega
  simpa only [← List.ofFn_eq_map,List.length_finRange] using h (List.finRange m)

namespace Site
noncomputable section
variable (p : Site)

def payload := p.M * (384*p.k+24) + 1

private theorem dims : 0 < p.G ∧ 0 < p.D ∧ p.R ≤ p.D := by
  have hr : 0 < p.R := Nat.mul_pos (Nat.two_pow_pos _) p.s.suff_pos
  have hg : 0 < p.G := Nat.zero_lt_one.trans_le (Nat.le_max_left ..)
  have ho := p.offset_le; exact ⟨hg,by omega,by omega⟩

theorem extract_cost (x : Fin p.M → Record p.k) : p.volume (Dusk.mark ∘ x) ≤ 2*p.payload := by
  obtain ⟨hg,hd,hr⟩ := p.dims
  have hctrl : size p.controls.2 + 1 ≤ 10*p.D := by
    simp only [controls,cut,size_prod,size_tally,tally_length]
    have := p.offset_le; omega
  have h := Nat.mul_le_mul (show p.G+1 ≤ 2*p.G by omega) hctrl
  rw [show 2*p.G*(10*p.D) = 20*p.M by rw [p.parent_size]; ring] at h
  unfold volume payload; rw [marks_size]
  have := Nat.mul_le_mul_left p.M (show 20 ≤ 384*p.k+24 by omega)
  omega

theorem parked_payload (x : Fin p.M → Record p.k) (y : Fin p.N → Record p.k) :
    size (p.saved (Dusk.mark ∘ x), List.ofFn (Dusk.mark ∘ y)) =
      p.payload + p.G * (2*p.R+6) + 2 := by
  have h := parked_size (List.finRange p.G) (p.pre (Dusk.mark ∘ x)) (p.block (Dusk.mark ∘ x))
    (p.post (Dusk.mark ∘ x)) p.R
  rw [p.flat_eq,p.live_eq,List.length_finRange,marks_size] at h
  have e : (Dusk.mark ∘ x) ∘ p.emb = Dusk.mark ∘ (x ∘ p.emb) := rfl
  rw [e,marks_size] at h
  rw [size_prod]; dsimp only; rw [marks_size]
  exact congrArg (· + 1) h |>.trans (by unfold payload; omega)

theorem install_cost (x : Fin p.M → Record p.k) (y : Fin p.N → Record p.k) :
    size (p.saved (Dusk.mark ∘ x), List.ofFn (Dusk.mark ∘ y)) ≤ 2*p.payload := by
  obtain ⟨hg,hd,hr⟩ := p.dims
  rw [parked_payload]
  have h := Nat.mul_le_mul_left p.G (show 2*p.R+6 ≤ 8*p.D by omega)
  rw [show p.G*(8*p.D) = 8*p.M by rw [p.parent_size]; ring] at h
  have hm : 0 < p.M := p.parent_size.symm ▸ Nat.mul_pos hg hd
  have hh := Nat.mul_le_mul_left p.M (show 10 ≤ 384*p.k+24 by omega)
  unfold payload; omega

/-- Both halves of the role adapter pay only parent record volume. -/
theorem visit_io {I : Type} (q : I → Site) (x : (i : I) → Fin (q i).M → Record (q i).k)
    (plan : (i : I) → ℕ → Fin (q i).N → WalshArrayEntry (Fin (q i).N)) (len : I → ℕ) :
    let V i := (q i).payload
    let side i := (q i).saved (Dusk.mark ∘ x i)
    let child i := x i ∘ (q i).emb
    BoundedTask V V (fun i => send ((q i).controls,List.ofFn (Dusk.mark ∘ x i)))
      (fun i => send (side i,List.ofFn (Dusk.mark ∘ child i))) ∧
    BoundedTask V V (fun i => send (side i,List.ofFn (Dusk.mark ∘ walshArrayRecords (plan i) (child i) (len i))))
      (fun i => send (List.ofFn (Dusk.mark ∘ walshArrayRecords (walshLanePlan (q i).emb (plan i)) (x i) (len i)))) := by
  intro V side child
  constructor
  · exact (extract_bank q (fun i => Dusk.mark ∘ x i)).bound 2 2
      (fun i => by have := (q i).extract_cost (x i); unfold V; omega)
      (fun i => by have := (q i).extract_cost (x i); unfold V; omega)
  · have h (i) := (q i).install_cost (x i) (walshArrayRecords (plan i) (child i) (len i))
    have a {m n : ℕ} (hm : m ≤ 2*n) : m + 1 ≤ 2*(n+1) := by omega
    have b {m n : ℕ} (hm : m ≤ 2*n) : 2*m + 1 ≤ 4*(n+1) := by omega
    exact (return_records q x plan len).bound 2 4 (fun i => a (h i)) (fun i => b (h i))

#print axioms visit_io
end
end Site
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
