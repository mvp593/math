/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.TightCorner.RecordRoleProbability
import Submission.TightCorner.RoleTilt

namespace TightCorner

def recordSixRoleFlatten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) :
    Finset ((ι → Fin 6) × Finset ι) :=
  Finset.univ.biUnion (fun f => (F f).image (fun R => (f, R)))

theorem recordSixRole_sum_flatten {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : (ι → Fin 6) → Finset (Finset ι)) (g : (ι → Fin 6) × Finset ι → ℝ) :
    (∑ q ∈ recordSixRoleFlatten F, g q) =
      ∑ f, ∑ R ∈ F f, g (f, R) := by
  classical
  have hp : ((↑(Finset.univ : Finset (ι → Fin 6)) : Set (ι → Fin 6))).PairwiseDisjoint
      (fun f => (F f).image (fun R => (f, R))) := by
    rw [Finset.pairwiseDisjoint_iff]
    intro f hf f' hf' hnon
    obtain ⟨q, hq⟩ := hnon
    have hqf : q.1 = f := by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hq).1 with ⟨R, hR, heq⟩
      exact (congrArg Prod.fst heq).symm
    have hqf' : q.1 = f' := by
      rcases Finset.mem_image.mp (Finset.mem_inter.mp hq).2 with ⟨R, hR, heq⟩
      exact (congrArg Prod.fst heq).symm
    exact hqf.symm.trans hqf'
  change (∑ q ∈ Finset.univ.biUnion (fun f => (F f).image (fun R => (f, R))), g q) = _
  rw [Finset.sum_biUnion hp]
  apply Finset.sum_congr rfl
  intro f hf
  have hinj : Set.InjOn (fun R => (f, R)) ((F f : Finset (Finset ι)) : Set (Finset ι)) := by
    intro R hR R' hR' heq
    exact congrArg Prod.snd heq
  rw [Finset.sum_image hinj]

end TightCorner
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
