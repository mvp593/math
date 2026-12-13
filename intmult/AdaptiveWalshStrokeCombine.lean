/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeColumns
import AdaptiveWalshStrokeTurn

namespace AdaptiveTape.NativeSite.AstraMint.StrokeCols
open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space FixedPoint PhysicalWalshNode
open AdaptiveTape.SharedExecution.AstraWeighted
open AdaptiveTape.SharedExecution.VisitSplice
open StrokeTurn
noncomputable section
set_option maxHeartbeats 520000
variable {I : Type}

private theorem chain {t v : I → ℕ} {x y z : I → Tree}
    (s : I → Tree) (hv : ∀ i, v i ≤ t i) (hs : ∀ i, (s i).count ≤ 24 * v i)
    (a : BoundedTask t v x y) (b : BoundedTask t v (fun i => .fork (s i) (y i)) z) :
    BoundedTask t v (fun i => .fork (s i) (x i)) z := by
  refine ((a.right s).compose b).bound 28 28 ?_ ?_
  · intro i; have hv' := hv i; have hs' := hs i; omega
  · intro i; have hs' := hs i; omega

variable (P : I → Parent) (x : (i : I) → (P i).Bank)

abbrev turnSource {p : Parent} (u : p.Bank) :=
  (tally (walshShiftCount p.k), (tally (Lift.bits p.k),tally p.k), columnInput u)

theorem turned (small : ∀ i, walshShiftCount (P i).k ≤ (P i).k) :
    BoundedTask (fun i => (walshShiftCount (P i).k + 1) * (P i).volume) (fun i => (P i).volume)
      (fun i => send (turnSource (x i)))
      (fun i => send ((scatterInput (shifted (x i))).2.2.2)) := by
  refine chain (fun i => send (tally (walshShiftCount (P i).k)))
    (fun i => Nat.le_mul_of_pos_left _ (by omega)) ?_ (stroke_columns (P := P) x small)
    (leg_turn P (fun i => shifted (x i)))
  intro i
  change size (tally (walshShiftCount (P i).k)) ≤ _
  obtain ⟨_,hv,_,hr,_,_⟩ := vol_dims (P i)
  rw [size_tally,tally_length]; omega

abbrev fields {p : Parent} (u : p.Bank) :=
  let a := scatterInput u
  (a.1,a.2.1,a.2.2.1,turnSource u)

/-- The complete physical shift, including both transposes and the return
scatter. No transformed word is supplied with the dimension rulers. -/
theorem shift (small : ∀ i, walshShiftCount (P i).k ≤ (P i).k) :
    BoundedTask (fun i => (walshShiftCount (P i).k + 1) * (P i).volume) (fun i => (P i).volume)
      (fun i => send (fields (x i))) (fun i => send ((P i).words (shifted (x i)))) := by
  let ys := fun i => scatterInput (shifted (x i))
  have h (i : I) : size (ys i).1 + size (ys i).2.1 + size (ys i).2.2.1 ≤ 24*(P i).volume := by
    have a : size (ys i) ≤ 24*(P i).volume := scatter_size _
    rw [size_prod, size_prod (ys i).2, size_prod (ys i).2.2] at a; omega
  have v (i : I) : (P i).volume ≤ (walshShiftCount (P i).k + 1) * (P i).volume :=
    Nat.le_mul_of_pos_left _ (by omega)
  have a := turned P x small
  have b := a.right (fun i => send (ys i).2.2.1)
  have c := b.right (fun i => send (ys i).2.1)
  have d := c.right (fun i => send (ys i).1)
  refine (d.compose (scatter_task P (fun i => shifted (x i)))).bound 28 28 ?_ ?_
  · intro i; have hv := v i; have hh := h i; unfold size at hh; omega
  · intro i; have hh := h i; unfold size at hh; omega

#print axioms turned
#print axioms shift
end
end AdaptiveTape.NativeSite.AstraMint.StrokeCols
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
