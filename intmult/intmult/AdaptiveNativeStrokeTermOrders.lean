/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeGatherEntry

namespace AdaptiveTape.StrokeMinor.Control
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot Interchange
open StageLedger AstraPivot EndpointOrder PrepareOrder35 RankLinkSlim37 FindKey39
noncomputable section
set_option maxHeartbeats 550000
set_option synthInstance.maxSize 512
variable {p k m : ℕ} [Fact p.Prime] {rs : List (Key k (Fact.out : p.Prime).pos)}

def orderedTerms (s : Bool) (l : List (Key k (Fact.out : p.Prime).pos)) : List (Term p k s) :=
  rankList hammingRectangle s (selectedAt p k s) (List.ofFn id) l

theorem orderedTerms_perm (s : Bool) (hr : rs.Perm Finset.univ.toList) :
    (orderedTerms s rs).Perm Finset.univ.toList :=
  rankList_perm_univ (queries_perm _) hr

theorem orderedTerms_eq (s : Bool) (hk : 1 ≤ k) (he : packetKeys (core p k) = rs.map Incidence.key) :
    termFeed s (core p k) = (orderedTerms s rs).map (ticketOf (selectedAt p k s)) := by
  obtain ⟨ls,_,e,h⟩ := termFeed_exact (Fact.out : p.Prime).pos hk
  have inj : Function.Injective (fun r : Key k (Fact.out : p.Prime).pos => Incidence.key r) :=
    fun _ _ h => key_inj h
  have same : ls = rs := List.map_injective_iff.mpr inj (e.symm.trans he)
  subst ls
  exact h s

abbrev Locations (p k m : ℕ) [Fact p.Prime] := Lbl p k ⊕ Fin m × Key k (Fact.out : p.Prime).pos
abbrev TermDest (p k m : ℕ) [Fact p.Prime] (s : Bool) := Locations p k m ⊕ Fin m × Term p k s

def termRows (m : ℕ) (s : Bool) (l : List (Key k (Fact.out : p.Prime).pos)) : List (TermDest p k m s) :=
  sumBank (afterPartial m l) (prodBank (queries m) (orderedTerms s l))

theorem termRows_perm (s : Bool) (hr : rs.Perm Finset.univ.toList) :
    (termRows m s rs).Perm Finset.univ.toList :=
  perm_sumBank_univ (afterPartial_perm hr) (perm_prodBank_univ (queries_perm _) (orderedTerms_perm s hr))

#print axioms orderedTerms_eq
#print axioms termRows_perm
end
end AdaptiveTape.StrokeMinor.Control
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
