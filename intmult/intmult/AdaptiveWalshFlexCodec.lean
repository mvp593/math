/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.PhysicalWalshXorDusk

/-! Run a bead permutation on the actual flat Dusk list. Recover both
output rulers by inspecting the input, not by expanding the compact header. -/
namespace OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
open IntegerMultiplication Code Space PhysicalWalshSwapCodec PhysicalWalshGrid
noncomputable section
set_option maxHeartbeats 380000

def records {w : ℕ} (n : ℕ) (x : ℕ → Dusk.Grain w) := (List.range n).map (Dusk.mark ∘ x)

def dims (n w : ℕ) := (tally n,tally (2*(w+1)))

private def start (v : Tree × List Dusk.Pair) :=
  let bits := v.2.map encode
  ((v.1,bits.flatten),ruler bits,ruler (bits.headD []))

private theorem start_easy : Easy start := by
  have h : Easy (fun l : List (List Bool) => l.headD []) := Iter.leader _
  unfold start; fun_prop

private theorem start_eq {n w : ℕ} (h : Tree) (x : ℕ → Dusk.Grain w) (hn : 0 < n) :
    start (h,records n x) = ((h,payload n x 0),dims n w) := by
  have tally_eq {α : Type} (l : List α) : ruler l = tally l.length := by simp [ruler,tally,List.map_const']
  have head : (((List.range n).map (word ∘ x)).headD []).length = 2*(w+1) := by
    obtain ⟨a,l,e⟩ := List.exists_cons_of_ne_nil (l := List.range n) (by simp [hn.ne'])
    simp [e]
  simp only [start,records,List.map_map,tally_eq,List.length_map,List.length_range,dims]
  change ((h,((List.range n).map (word ∘ x)).flatten), tally n,
    tally (((List.range n).map (word ∘ x)).headD []).length) = _
  rw [head]
  simp only [payload,zero_mul,zero_add,Function.comp_def]

private def finish (v : List Bool × Tally × Tally) := (v.2,[v.1])
private theorem finish_easy : Easy finish := by unfold finish; fun_prop

theorem recordAdapter {I : Type} (n w T : I → ℕ) (h : I → Tree)
    (x y : (i : I) → ℕ → Dusk.Grain (w i)) (hn : ∀ i, 0 < n i) :
    let V i := n i * (2*(w i+1))
    (∀ i, (h i).count ≤ V i) → (∀ i, V i ≤ T i) →
    BoundedTask T V (fun i => .fork (h i) (send (payload (n i) (x i) 0)))
      (fun i => send (payload (n i) (y i) 0)) →
    BoundedTask T V (fun i => .fork (h i) (send (records (n i) (x i))))
      (fun i => send (records (n i) (y i))) := by
  intro V head time run
  have cost i : (n i+1)*(w i+1) ≤ V i := by
    rw [show V i = 2*n i*(w i+1) by unfold V; ring]
    exact Nat.mul_le_mul_right _ (by have := hn i; omega)
  have hd i : size (dims (n i) (w i)) ≤ 8*(V i+1) := by
    have a := cost i
    simp only [dims,size_prod,size_tally,tally_length]
    ring_nf at a ⊢; omega
  have init := easyWithin V start_easy (fun i => (h i,records (n i) (x i))) 12 (fun i => by
    rw [size_prod]
    have hh : size (h i) ≤ V i := head i
    have c := cost i
    have sz := PhysicalWalsh.Padding.marks_size ((List.range (n i)).map (x i))
    rw [List.map_map,List.length_map,List.length_range] at sz
    change size (h i) + size ((List.range (n i)).map (Dusk.mark ∘ x i)) + 1 ≤ _
    rw [sz]; ring_nf at c ⊢; omega)
  simp only [start_eq _ _ (hn _)] at init
  have endcap := easyWithin V finish_easy (fun i => (payload (n i) (y i) 0,dims (n i) (w i))) 12 (fun i => by
    rw [size_prod]
    change size (payload (n i) (y i) 0) + size (dims (n i) (w i)) + 1 ≤ _
    rw [Bits.size_word,payload_length]
    have z := hd i
    unfold V at z ⊢; omega)
  have last := unpackOrdinal w n (fun _ => 1) y (fun _ => Nat.zero_lt_one) hn
  simp only [one_mul,show List.range 1 = [0] from rfl,List.map_cons,List.map_nil] at last
  have full := ((init.compose (run.left (fun i => send (dims (n i) (w i))))).compose endcap).compose
    (last.mono cost cost)
  apply full.bound 4 10
  · intro i; have := time i; omega
  · intro i
    have z : (send (dims (n i) (w i))).count ≤ 8*(V i+1) := hd i
    omega

#print axioms recordAdapter
end
end OAI.Computability.NearSquareRoot.Controlled.PositionProgram.FlexStream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
