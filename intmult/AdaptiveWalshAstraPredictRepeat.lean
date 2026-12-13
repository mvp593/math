/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PhysicalWalshMint
import OAI.Computability.IntegerMultiplication.Match
import OAI.Computability.IntegerMultiplication.Code.Dup
import Mathlib.Algebra.BigOperators.Ring.List

/-! Materialize a repeated coefficient strip in setup polynomial plus
*linear output* time, even when number of positions is exponential.
The copies_mint counts are binary figures of the compact header. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Expand
open OAI.Computability.IntegerMultiplication Code Strip Carry
open OAI.Computability.NearSquareRoot PhysicalWalsh
noncomputable section
set_option maxHeartbeats 500000

variable {I X Y : Type} [Codec X] [Codec Y] {r : Regime I} {f : I → X} {g : I → Y}

theorem follow {t : I → ℕ} (h : Mint r f) (u : Task t (send ∘ f) (send ∘ g))
    (C : ℕ) (b : ∀ i, size (f i) + t i ≤ C * (size (g i)+1)) : Mint r g := by
  obtain ⟨a,d,v⟩ := h
  refine ⟨a,d,(v.compose u).bound (C+1) ?_⟩
  intro i
  have := b i
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at this ⊢
  omega

theorem copies (n : ℕ) (x : X) : size (List.replicate n x) = n*(size x+1)+1 := by
  rw [← costSum_le_length_size, List.length_replicate,costSum,List.map_replicate,List.sum_replicate_nat]
  ring

theorem copies_mint {n : I → ℕ} (hn : Mint r (fun i => tally (n i))) (hp : ∀ i, 0 < n i) (h : Mint r f) :
    Mint r (fun i => List.replicate (n i) (f i)) := by
  have z := (Code.generate.on (fun i => (tally (n i),f i)))
  simp only [tally_length] at z
  refine follow (hn.pair h) z 4 ?_
  intro i
  simp only [copies,size_prod,size_tally,tally_length,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
  have := Nat.le_mul_of_pos_left (size (f i)) (hp i)
  omega

private theorem full (xs : List (List X)) : size xs + 2 = size xs.flatten + 2*xs.length + 2 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have e := costSum_le_length_size (x ++ xs.flatten)
    rw [List.length_append,costSum_cat] at e
    simp only [List.flatten_cons,List.length_cons,size_cons]
    have := costSum_le_length_size x
    have := costSum_le_length_size xs.flatten
    omega

theorem flatten {xs : I → List (List X)} (h : Mint r xs) (b : ∀ i, (xs i).length ≤ (xs i).flatten.length) :
    Mint r (fun i => (xs i).flatten) := by
  refine follow h (Easy.flatten.on xs) 6 ?_
  intro i
  have := full (xs i)
  have := (b i).trans (duration (xs i).flatten).le
  omega

def ringStrip (m : ℕ) (xs : List X) := (List.replicate m xs).flatten

theorem ring_mint {m : I → ℕ} {xs : I → List X} (hm : Figure r m) (hp : ∀ i, 0 < m i)
    (h : Mint r xs) (hx : ∀ i, 0 < (xs i).length) :
    Mint r (fun i => ringStrip (m i) (xs i)) := by
  apply flatten (copies_mint (Mint.tally hm) hp h)
  intro i
  simp only [List.length_replicate,List.length_flatten,List.map_replicate,List.sum_replicate_nat]
  exact Nat.le_mul_of_pos_right _ (hx i)

def stretch (n : ℕ) (xs : List X) := xs.map (fun x => List.replicate n x)

def cost (z : Tally × X) := (z.1.length+1)*size z.2

private theorem bounds (n : ℕ) (hn : 0 < n) (xs : List X) :
    let f := (List.replicate xs.length (tally n),xs)
    let z := xs.map (fun x => (tally n,x))
    2*size f + size z + costSum cost z ≤ 20*(size (stretch n xs)+1) := by
  induction xs with
  | nil => simp [stretch]
  | cons x xs ih =>
    have a := Nat.le_mul_of_pos_left (size x) hn
    have b := Nat.le_mul_of_pos_right n (size_pos x)
    simp only [cost,stretch,List.map_cons,List.length_cons,size_prod,copies,size_tally,tally_length,
      size_cons,costSum_cons] at ih ⊢
    ring_nf at ih ⊢; omega

theorem stretch_mint [Inhabited X] {n : I → ℕ} {xs : I → List X}
    (hn : Figure r n) (hp : ∀ i, 0 < n i) (h : r.Has xs) (hx : ∀ i, 0 < (xs i).length) :
    Mint r (fun i => stretch (n i) (xs i)) := by
  have len : r.Has (fun i => tally (xs i).length) := by
    have t := h.ez (Easy.ruler Easy.identity)
    have e (l : List X) : ruler l = tally l.length := by rw [← recover_tally (ruler l),ruler_length]
    simpa only [id_eq,e] using t
  have a := (copies_mint (Mint.of_has len) hx (Mint.tally hn)).pair (Mint.of_has h)
  let base i := (List.replicate (xs i).length (tally (n i)),xs i)
  let z i := (xs i).map (fun x => (tally (n i),x))
  have e (i : I) : zipFair [] default (base i) = z i := by
    simpa only [List.map_const',List.map_id_fun,id_eq] using fair (fun _ => tally (n i)) id (xs i) [] default
  have join := (easy_zip ([] : Tally) (default : X)).on base
  simp only [e] at join
  have copy := (Code.generate (X := X)).mapping.on z
  have eq (i : I) : (z i).map (fun j => List.replicate j.1.length j.2) = stretch (n i) (xs i) := by
    simp [z,stretch]
  simp only [eq] at copy
  refine follow a (join.compose copy) 20 ?_
  intro i
  change size (base i) + (size (base i) + (size (z i) + costSum cost (z i))) ≤ _
  have u : 2*size (base i) + size (z i) + costSum cost (z i) ≤ 20*(size (stretch (n i) (xs i))+1) :=
    bounds _ (hp i) _
  omega

#print axioms stretch_mint
#print axioms ring_mint
end
end AdaptiveTape.SharedExecution.AstraPredict.Expand
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
