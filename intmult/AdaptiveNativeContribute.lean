/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeTermRun

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLiveFieldStep NativeFieldScan NativeTileSizes
noncomputable section
set_option maxHeartbeats 1600000

private theorem easyPart {X Y : Type} [Codec X] [Codec Y] {f : X → Y} (hf : Easy f)
    (x : Batch → X) {d : ℕ} (h : ∀ q, size (x q) ≤ 1000 * due d q) :
    BoundedTask (due d) (due d) (fun q => send (x q)) (fun q => send (f (x q))) := by
  refine (BoundedTask.of_time (hf.on x)).bound 2000 2000 (fun q => ?_) (fun q => ?_)
  · have := h q; omega
  · change size (x q) + size (x q) + 1 ≤ _; have := h q; omega

private theorem park {a b : Batch → Tree} {d : ℕ} (H : BoundedTask (due d) (due d) a b)
    {X : Type} [Codec X] (x : Batch → X) (h : ∀ q, size (x q) ≤ 500 * due d q) :
    BoundedTask (due d) (due d) (fun q => .fork (send (x q)) (a q))
      (fun q => .fork (send (x q)) (b q)) := by
  refine (H.right (fun q => send (x q))).bound 501 501 (fun q => ?_) (fun q => ?_)
  · change size (x q) + due d q + 1 ≤ _; have := h q; omega
  · change due d q + size (x q) + 1 ≤ _; have := h q; omega

theorem contribute_task : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (due d) (due d)
    (fun q => send q.1.2) (fun q => send (contribute q.1.2.1 q.1.2.2)) := by
  obtain ⟨e,he,A,H⟩ := sweep_task
  obtain ⟨f,hf,G,_⟩ := add_bounded
  let d := max e f
  have hd : 2 ≤ d := he.trans (le_max_left _ _)
  have hsize := sizes_due hd
  have pre : Easy (fun x : List Control × Banks => (x.2,(x.1,x.2.2.1))) := by fun_prop
  have start := easyPart pre (fun q => q.1.2) (fun q => (hsize q).1)
  have hle (q : Batch) :
      A * ((source q).1.2.1.length+1)^2 * price e (source q).1.1 + 1 ≤ (A+1)*(due d q+1) := by
    have h : price e q.1.1 ≤ price d q.1.1 := by
      unfold price
      exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    rw [Nat.mul_assoc]
    have h' : A * (((source q).1.2.1.length+1)^2 * price e (source q).1.1) ≤ A * due d q :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h)
    rw [Nat.add_mul, Nat.mul_add A]; omega
  have sw : BoundedTask (due d) (due d) _ _ := (H.on source).bound (A+1) (A+1) hle hle
  have mid := park sw (fun q => q.1.2.2) (fun q => (hsize q).2.1)
  let z := fun q : Batch => (q.1.2.2,sweep q.1.2.1 q.1.2.2.2.1)
  have prep : Easy (fun x : Banks × Buffer => (x.1.1,x.1.2.1,(x.1.1,[true],x.1.2.2,x.2,([] : Buffer)))) := by fun_prop
  have hz (q : Batch) : size (z q) ≤ 1000 * due d q := by
    have h := (hsize q).2
    have hp : 0 < due d q := by unfold due price; positivity
    unfold z; rw [size_prod]; dsimp only; omega
  have step := easyPart prep z hz
  have sum : BoundedTask (due d) (due d) _ _ := (G.on sumInput).mono
    (fun q => price_due (le_max_right _ _) q) (fun q => price_due (le_max_right _ _) q)
  have sumX := park sum (fun q => q.1.2.2.2.1) (fun q => by
    have h := (hsize q).2.1; rw [size_prod, size_prod q.1.2.2.2] at h; omega)
  have sumPX := park sumX (fun q => q.1.2.2.1) (fun q => by
    have h := (hsize q).2.1; rw [size_prod] at h; omega)
  have fin : BoundedTask (due d) (due d)
      (fun q => send (q.1.2.2.1,q.1.2.2.2.1,(q.1.2.2.1,[true],q.1.2.2.2.2,(z q).2,([] : Buffer))))
      (fun q => send (contribute q.1.2.1 q.1.2.2)) := by
    refine sumPX.conform (fun _ => rfl) (fun _ => rfl) ?_ ?_ <;> intro q <;>
      simp only [sumInput,addStream,contribute,z,q.2.2.1,send_prod]
  refine ⟨d,hd,(((start.compose mid).compose step).compose fin).bound 4 4 ?_ ?_⟩ <;> intro q <;> omega

#print axioms contribute_task
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
