/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexLiftRead

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization Matrix
noncomputable section
variable {a h : ℕ}

theorem chain_read (u v w : Signed a) (l r : List (Fin a)) (M L R : Local a)
    (hl : partialLocal l.reverse = L) (hr : partialLocal r.reverse = R)
    (e : u.mat * (L * (v.mat * R)) * w.mat = M) (x : Addr a h → ℚ) :
    u.act (spineQ l (v.act (spineQ r (w.act x)))) = rationalLift h M *ᵥ x := by
  refine rational_action M (fun z => u.act (spineQ l (v.act (spineQ r (w.act z))))) ?_ x
  intro z
  rw [act_lift,spine_lift,act_lift,spine_lift,act_lift,hl,hr,← e]
  simp only [lift_mul,← mulVec_mulVec]

#print axioms chain_read
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
