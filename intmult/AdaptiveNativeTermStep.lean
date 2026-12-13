/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathRun
import AdaptiveNativePathAdd

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeLiveFieldStep NativeFieldScan
noncomputable section

abbrev Banks := Word × Buffer × Buffer

def ready (l : Limits) (s : Banks) := s.1 = l.p ∧ Full l s.2.1 ∧ Full l s.2.2 ∧ 1 ≤ l.w

def contribute (cs : List Control) (s : Banks) : Banks :=
  (s.1,s.2.1,liveFieldStream (s.1,[true],s.2.2,sweep cs s.2.1,[]))

theorem ready_contribute {l : Limits} {cs : List Control} {s : Banks} (hs : ready l s)
    (hc : ∀ c ∈ cs, Legal l c) : ready l (contribute cs s) := by
  refine ⟨hs.1,hs.2.1,?_,hs.2.2.2⟩
  simp only [contribute,hs.1]
  exact preserve_add _ _ _ hs.2.2.1 (sweep_full l cs _ hc hs.2.1)

abbrev Batch := {q : Limits × List Control × Banks //
  (∀ c ∈ q.2.1, Legal q.1 c) ∧ ready q.1 q.2.2}

def source (q : Batch) : PathIn := ⟨(q.1.1,q.1.2.1,q.1.2.2.2.1),q.2.1,q.2.2.2.1⟩

def sumInput (q : Batch) : AddInput :=
  ⟨(q.1.1,q.1.2.2.2.2,sweep q.1.2.1 q.1.2.2.2.1),q.2.2.2.2.1,
    sweep_full _ _ _ q.2.1 q.2.2.2.1,q.2.2.2.2.2⟩

#print axioms ready_contribute
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
