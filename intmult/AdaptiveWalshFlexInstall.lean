/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexBoard

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Filter Route
open private pick from AdaptiveWalshStrokeChips
noncomputable section
set_option maxHeartbeats 460000
set_option synthInstance.maxSize 1024
variable {N : ℕ} {T U : Parent → ℕ} {ops : ∀ P : Parent, Ops P}

private theorem growTicket {p : Parent} {op : Cmd} {L K : ℕ} {m : Mark} {x y : Tree}
    (h : SplitCost.Ticket p op (L*T p) (L*U p) m x y) (le : L ≤ K) :
    SplitCost.Ticket p op (K*T p) (K*U p) m x y :=
  h.mono (Nat.mul_le_mul_right _ le) (Nat.mul_le_mul_right _ le)

theorem Kernels.install (h : Kernels N ops T U) (ht : ∀ p, p.volume ≤ T p) (hu : ∀ p, p.volume ≤ U p)
    (ut : ∀ p, U p ≤ T p) :
    ∃ (op : Cmd) (K : ℕ), ∀ᶠ k : ℕ in atTop, ∀ p : Parent, Good p k →
      ∀ (c : Calls p) (src : CoreSource) (x : p.Bank),
        SplitCost.Locals p (Forecast.wrap p x (driver (ops p) c)) src op (K*T p) (K*U p) (empty p x) := by
  obtain ⟨a,A,ra⟩ := Dock.issue _ _ _ ht hu h.gather
  obtain ⟨b,B,rb⟩ := Dock.issue _ _ _ ht hu h.scatter
  obtain ⟨c,C,rc⟩ := Dock.issue _ _ _ ht hu h.front
  obtain ⟨d,D,rd⟩ := Dock.issue _ _ _ ht hu h.middle
  obtain ⟨e,E,re⟩ := Dock.issue _ _ _ ht hu h.back
  let K := A+B+C+D+E
  refine installTable (rect := pick a b c d e) (L := K) ops ht hu ut ?_
  filter_upwards [eventually_ge_atTop N] with k hk p g n hn saved x
  have good : Good p p.k := by rw [g.eq]; exact g
  let data (z y : p.Bank) : Data N := ⟨p,g.eq.symm ▸ hk,good,n,hn,saved,x,z,y⟩
  constructor
  · intro i hi q z
    simp only [hit,work,base,read_back]
    exact growTicket (ra ⟨data z x,i,hi,q⟩) (show A ≤ K by unfold K; omega)
  · intro i hi q z y
    simp only [hit,work,exposed,read_back]
    exact growTicket (rb ⟨data z y,i,hi,q⟩) (show B ≤ K by unfold K; omega)
  · intro f hf z
    simp only [hit,work,base,read_back]
    exact growTicket (rc ⟨data z x,f,hf⟩) (show C ≤ K by unfold K; omega)
  · intro f hf z y
    exact growTicket (rd ⟨data z y,f,hf⟩) (show D ≤ K by unfold K; omega)
  · intro f hf z y
    simp only [hit,work,exposed,read_back]
    exact growTicket (re ⟨data z y,f,hf⟩) (show E ≤ K by unfold K; omega)

#print axioms Kernels.install
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Board
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
