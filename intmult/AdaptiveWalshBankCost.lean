/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankTerms
import AdaptiveWalshBankMajor
import AdaptiveWalshStrokeLocalError

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
open OAI.Computability.NearSquareRoot PhysicalWalshNode WalshGeneratedPhysical KernelPass
open AstraPredict AstraPredict.Pencil.Film
noncomputable section
set_option maxHeartbeats 390000

def span (p : Parent) := Real.sqrt (Fintype.card (Addr (A p.k) (H p.k p.s)))

abbrev At (p : Parent) := Major p.k (span p)

variable {p : Parent} {z : ℝ}

theorem film_cost (err : At p z (1 / (2:ℝ)^(70*p.k)) 0 0) :
    At p z (localCost p (massBound p.k) (axisBound p.k) (span p * z)) 3 8 := by
  have ep := (Major.start p.k err.spatial err.base le_rfl).space
  have u := ep.batch (by unfold axisBound; positivity : 0 ≤ axisBound p.k) (axis_reserve p.k)
  have mass : 0 ≤ massBound p.k := by unfold massBound; positivity
  have mix := (err.plus (u.batch mass (mass_reserve p.k))).batch (Nat.cast_nonneg _)
    (cast_reserve (pairs_W p.k) (by decide))
  have free := (u.plus mix.space).space
  have common : ((commonAxes p.k).length:ℝ) ≤ reserve p.k := by
    refine le_trans ?_ (common_reserve p.k)
    exact_mod_cast common_length p.k
  have ch := (err.plus ((ep.batch (Nat.cast_nonneg _) common).batch mass (mass_reserve p.k))).space
  have a := ch.batch (Nat.cast_nonneg _) (entries_reserve p.k)
  have cf := rect_reserve p.k
  have b := a.batch (Nat.cast_nonneg _) ((le_add_of_nonneg_right (Nat.cast_nonneg _)).trans cf)
  have c := free.batch (Nat.cast_nonneg _) ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans cf)
  exact err.space.plus (b.plus c)

#print axioms film_cost
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.Scale
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
