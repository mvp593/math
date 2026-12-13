/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePickChannel

namespace AdaptiveTape.NativeSite.AstraMint.Fast
open OAI.Computability.IntegerMultiplication Code
open StrokeMinor.LinearRows NativeLabelWire
noncomputable section
set_option maxHeartbeats 640000
set_option synthInstance.maxSize 512
variable {I H : Type} [Codec H] {R N n : I → ℕ} {D : I → Type} [∀ i, Fintype (D i)]

def selection (direct : ∀ i, D i → Bool) (bias : ∀ i, D i → Tally)
    (idx : ∀ i, D i → Fin (n i) → Tally) (i : I) (d : D i) :=
  (direct i d,bias i d,List.ofFn (idx i d))

theorem runChannels (ds : ∀ i, List (D i)) (perm : ∀ i, (ds i).Perm Finset.univ.toList)
    (len : Dom R n) (height : Dom R (fun i => (ds i).length))
    (direct : ∀ i, D i → Bool) (bias : ∀ i, D i → Tally) (idx : ∀ i, D i → Fin (n i) → Tally)
    {h : I → H} {bank : I → Banks} (aux : Fits R N h) (data : Fits R N bank)
    (controls : Fits R N (fun i => (ds i).map (selection direct bias idx i)))
    (y : ∀ i, D i → Buffer)
    (one : Fast (fun j : Sigma D => R j.1) (fun j => N j.1)
      (fun j => (h j.1,biasAt (direct j.1 j.2,bank j.1,bias j.1 j.2),
        List.ofFn fun k => Iter.pick [] (bank j.1,idx j.1 j.2 k))) (fun j => y j.1 j.2)) :
    Fast R N (fun i => ((h i,bank i),(ds i).map (selection direct bias idx i)))
      (fun i => (ds i).map (y i)) := by
  have c : Fits (fun j : Sigma D => R j.1) (fun j => N j.1)
      (fun j => selection direct bias idx j.1 j.2) := by
    apply (Cost.mono (controls.pull Sigma.fst))
    intro j
    have mem := (perm j.1).mem_iff.mpr (show j.2 ∈ Finset.univ.toList by simp)
    exact (size_bel (List.mem_map_of_mem mem)).le
  have fit := ((aux.pair data).pull Sigma.fst).pair c
  have step := pullChannel (fun j : Sigma D => direct j.1 j.2) (fun j => bias j.1 j.2)
    (fun j => idx j.1 j.2) (len.map Sigma.fst) (Fast.easy fit Easy.fst.sndCompose)
    (Fast.easy fit Easy.fst.fstCompose) (Fast.easy fit Easy.snd)
  exact sharedRows ds (selection direct bias idx) y height (aux.pair data) (step.thenDo one)

#print axioms runChannels
end
end AdaptiveTape.NativeSite.AstraMint.Fast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
