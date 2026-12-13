/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChain

/-! Small bank circuits. Endpoint bounds supply all intermediate buffer
sizes, so composing a fixed number of operations does not change the rate. -/
namespace OAI.Computability.NearSquareRoot.Space.BoundedTask
open IntegerMultiplication Code PhysicalWalshGrid
noncomputable section
variable {I : Type} {T U : I → ℕ} {x y z w : I → Tree}

theorem pipe (f : BoundedTask T U x y) (g : BoundedTask T U y z) : BoundedTask T U x z := by
  apply (f.compose g).bound 2 1 <;> intro i <;> simp <;> omega

theorem fan (f : BoundedTask T U x y) (g : BoundedTask T U x z) (fit : ∀ i, U i ≤ T i) :
    BoundedTask T U x (fun i => .fork (y i) (z i)) := by
  obtain ⟨A,ha⟩ := f.endpointSize
  simp only [max_le_iff] at ha
  have dup := easyWithin U (Easy.identity.pair Easy.identity) x A (fun i => (ha i).1)
  apply ((dup.compose (f.left x)).compose (g.right y)).bound (A+4) (A+4)
  · intro i
    have := (ha i).2.trans (Nat.mul_le_mul_left A (Nat.add_le_add_right (fit i) 1))
    have := fit i
    rw [Nat.add_mul]; omega
  · intro i
    have := ha i
    rw [Nat.add_mul]; omega

theorem postEasy {A B : Type} [Codec A] [Codec B] {a : I → A} {b : A → B}
    (f : BoundedTask T U x (fun i => send (a i))) (e : Easy b) (fit : ∀ i, U i ≤ T i) :
    BoundedTask T U x (fun i => send (b (a i))) := by
  obtain ⟨C,h⟩ := f.endpointSize
  exact f.pipe ((easyWithin U e a C (fun i => (max_le_iff.mp (h i)).2)).mono fit (fun _ => le_rfl))

theorem view (f : BoundedTask T U x y) {z : I → Tree} {p : Tree → Tree} (e : Easy p)
    (eq : ∀ i, p (x i) = z i) (fit : ∀ i, U i ≤ T i) : BoundedTask T U x z := by
  obtain ⟨C,h⟩ := f.endpointSize
  have read := easyWithin U e x C (fun i => (max_le_iff.mp (h i)).1)
  simp only [eq] at read
  exact read.mono fit (fun _ => le_rfl)

/-- Retain the argument of a bank operation alongside its result. -/
theorem retain (f : BoundedTask T U (fun i => .fork (x i) (y i)) z) (fit : ∀ i, U i ≤ T i) :
    BoundedTask T U (fun i => .fork (x i) (y i)) (fun i => .fork (y i) (z i)) := by
  obtain ⟨C,h⟩ := f.endpointSize
  have read := easyWithin U Easy.snd (fun i => (x i,y i)) C (fun i => (max_le_iff.mp (h i)).1)
  exact (read.mono fit (fun _ => le_rfl)).fan f fit

/-- Project a computed compact descriptor from the left of a larger input.
The sibling need not be scanned to generate the descriptor. -/
theorem headOnly (f : BoundedTask T U x y) (w : I → Tree) (hw : ∀ i, (w i).count ≤ U i)
    (fit : ∀ i, U i ≤ T i) : BoundedTask T U (fun i => .fork (x i) (w i)) y := by
  have a : BoundedTask T U (fun i => .fork (x i) (w i)) (fun i => send (y i,w i)) := by
    apply (f.left w).bound 1 2 <;> intro i <;> have := hw i <;> omega
  exact a.postEasy Easy.fst fit

#print axioms fan
#print axioms retain
#print axioms headOnly
end
end OAI.Computability.NearSquareRoot.Space.BoundedTask
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
