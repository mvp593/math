/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeTicket
import AdaptiveWalshStrokeForge

namespace AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Ticket
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 690000

theorem columns : reg.Has (fun p => List.ofFn (sampleColumn (k := p.k))) := by
  refine tab checks (fun _ j => sampleColumn j) ?_
  intro J s u a j hj
  have d := a.num bits
  have z := (((Realizes.fix 6).times (d.times d)).times (hj.plus (Realizes.fix 1))).plus (Realizes.fix 1)
  have power : Figure s (fun l => liftFactor (j l)) := by
    have he (l : J) : liftFactor (j l) = 2 ^ walshScaledScale (u l).k (j l).val := (u l).clean _
    simp only [he,walshScaledScale,pow_two]
    exact (Figure.natural 2).repeated z
  have div : Figure s (fun l => divisor (u l).k) := by
    obtain ⟨f,h,e⟩ := den
    exact ⟨_,a.has h,fun _ => e _⟩
  have left : s.Has (fun l => List.ofFn (impulse (j l))) := by
    refine tab (a.num checks) (fun l i => impulse (j l) i) ?_
    intro K t v b i hi
    have test : Classified t (fun x => i x = j (v x)) := by
      simpa only [Fin.ext_iff] using eqNum hi (b.num hj)
    exact branch test (Regime.fixed ((false,[true]),[true])) (Regime.fixed hermiteFractionZero)
  have right : s.Has (fun l => List.ofFn (fun _ : Check (u l).k => hermiteFractionZero)) :=
    tab (a.num checks) (fun _ _ => hermiteFractionZero) (fun _ _ _ => Regime.fixed _)
  exact ((div.multiplied power).write (a.num width)).pair (left.pair right)

theorem recipe : reg.Has (fun p => key p.sign p.i) := by
  have pos : Realizes reg (fun p => p.i.val) := data.ez Easy.snd.sndCompose.sndCompose
  exact predictors.pair ((hdr.ez Easy.fst.sndCompose).pair (checks.pair
    ((hdr.ez Easy.snd.sndCompose).pair (width.pair pos))))

abbrev Slice := Word × List Grid.Coef

def slice (r : Bool) (p : Ticket) : Slice :=
  ((table p.sign).d,List.ofFn ((table p.sign).c r p.i))

theorem produce (r : Bool) : reg.Has (slice r) := by
  have row := (recipe.pair columns).thenDo (forge_row_poly r)
  simp only [forge_row] at row
  exact (den.write width).pair row

theorem service (r : Bool) : ∃ n, ∀ {I : Type} (p : I → Ticket), (∀ i, n ≤ (p i).k) →
    BoundedTask (fun i => (p i).k) (fun i => (p i).k)
      (fun i => send (p i).input) (fun i => send (slice r (p i))) := by
  obtain ⟨t,ht,h⟩ := produce r
  obtain ⟨n,hn⟩ := poly_fits Ticket.k (gauge.add ht)
  refine ⟨n,?_⟩
  intro I p hp
  refine ((BoundedTask.of_time h).on p).mono ?_ ?_ <;> intro i
  · exact le_trans (Nat.le_add_left _ _) (hn _ (hp i))
  · exact hn _ (hp i)

#print axioms service
#print axioms produce
end
end AdaptiveTape.SharedExecution.AstraWeighted.StrokeKernel.Ticket
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
