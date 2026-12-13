/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeTaggedCall
import OAI.Computability.IntegerMultiplication.Code.Pace

namespace AdaptiveTape.NativeSite.AstraMint.Fast
open OAI.Computability.IntegerMultiplication Code Staff
noncomputable section
set_option maxHeartbeats 630000
set_option synthInstance.maxSize 512
variable {I X K A : Type} [Codec X] [Codec K] [Codec A] {R N m n : I → ℕ} {x : I → X}

def fan (k : ℕ) (v : List A) := (List.replicate k v).flatten

theorem fanFast {v : I → List A} (width : Dom R n) (count : Fast R N x (fun i => tally (n i)))
    (data : Fast R N x v) : Fast R N x (fun i => fan (n i) (v i)) := by
  have rep := Fast.replicate count data (by
    apply (Cost.factor data.finish (width.add (Dom.const _ 1))).mono
    exact fun i => (Nat.mul_comm _ _).le)
  exact rep.thenDo (Fast.easy rep.finish Easy.flatten)

theorem fanStream (ys : ∀ i, Fin (m i) → List A) (len : Dom R m) (width : Dom R n)
    (count : Fast R N x (fun i => tally (n i))) (data : Fast R N x (fun i => List.ofFn (ys i))) :
    Fast R N x (fun i => List.ofFn fun j => fan (n i) (ys i j)) := by
  have fit : Fits (fun u : Across m => R u.1) (fun u => N u.1)
      (fun u => (tally (n u.1),ys u.1 u.2)) :=
    (count.finish.pull Sigma.fst).pair ((Cost.mono (data.finish.pull Sigma.fst))
      (fun u => (size_bel (List.mem_ofFn.mpr ⟨u.2,rfl⟩)).le))
  exact sharedStream (n := m) (x := fun u => ys u.1 u.2) (y := fun u => fan (n u.1) (ys u.1 u.2))
    len count data (fanFast (width.map Sigma.fst) (Fast.easy fit Easy.fst) (Fast.easy fit Easy.snd))

theorem fanMix (tickets : ∀ i, Fin (m i + 1) → K) (bias : I → List A) (ys : ∀ i, Fin (m i) → List A)
    (len : Dom R m) (width : Dom R n) (count : Fast R N x (fun i => tally (n i)))
    (keys : Fast R N x (fun i => List.ofFn (tickets i))) (seed : Fast R N x bias)
    (data : Fast R N x (fun i => List.ofFn (ys i))) :
    Fast R N x (fun i => (List.ofFn (fun j => (tickets i j.succ,fan (n i) (ys i j))),
      List.ofFn (tickets i),fan (n i) (bias i))) := by
  have tail : Easy (List.tail : List K → List K) := by
    suffices h : (List.tail : List K → List K) = (fun l => List.casesOn l ([] : List K) (fun _ xs => xs)) from
      h ▸ Easy.listCase ([] : List K) (Easy.snd : Easy (fun q : K × List K => q.2))
    funext l; cases l <;> rfl
  let a := fun i => List.ofFn (fun j : Fin (m i) => tickets i j.succ)
  let b := fun i => List.ofFn (fun j => fan (n i) (ys i j))
  have k : Fast R N x a := (keys.thenDo (Fast.easy keys.finish tail)).eq (fun i => by
    simp only [List.ofFn_succ,List.tail_cons,a])
  have z := k.pair (fanStream ys len width count data)
  have paired : Fast R N x (fun i => (a i).zip (b i)) := z.thenDo
    (Fast.task z.finish z.finish (Code.zip_spec.on (fun i => ⟨(a i,b i),by simp [a,b]⟩)))
  refine Fast.pair (paired.eq ?_) (keys.pair (fanFast width count seed))
  intro i
  apply List.ext_getElem
  · simp [a,b]
  · intros; simp [a,b]

#print axioms fanMix
end
end AdaptiveTape.NativeSite.AstraMint.Fast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
