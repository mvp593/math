/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBankInduct
import AdaptiveWalshBankNorm
import AdaptiveWalshAstraWeightedPrecision
import AdaptiveWalshAstraPredictRoute

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
open OAI.Computability.NearSquareRoot PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical AstraPredict Filter
noncomputable section
set_option maxHeartbeats 360000

/-- The pointwise cap is allowed to grow towards the leaves. It is
checked on actual agenda shapes, not arbitrary uncompilable shapes. -/
structure Range (cap : ℕ → ℕ → ℝ) (k : ℕ) : Prop where
  pos : 1 ≤ k
  root : ∀ σ ≤ k/2, ∀ s ∈ agenda k σ, (2:ℝ)^(14*k) ≤ cap k s.level
  bottom : cap k 0 ≤ (2:ℝ)^(19*k)
  sizes : ∀ (σ : ℕ), σ ≤ k/2 → ∀ (r s : Shape) (h : ℕ), r ∈ agenda k σ →
    VisitDescent.Descends k r h s → s.w = componentBits k ∧
      2^(k/2) ≤ count (A k) s ∧ count (A k) s ≤ 2^(2*k)

variable {t : TreeRun} {cap : ℕ → ℕ → ℝ} {P : Node → Prop} {k : ℕ} {n : Node}

theorem Safe.good (h : t.Safe cap n) (g : Range cap n.k) (hl : 0 < n.s.level) :
    Route.Good (n.parent hl) n.k := by
  obtain ⟨σ,hs,_,r,d,hr,path⟩ := h.2.1
  obtain ⟨w,l,u⟩ := g.sizes σ hs r n.s d hr path
  exact ⟨rfl,w,l,u⟩

theorem Safe.input (h : t.Safe cap n) (g : Range cap n.k) (hz : n.s.level = 0) : n.InputBound := by
  intro i
  have a := h.2.2 i
  rw [hz] at a
  exact AstraWeighted.grain_bound g.pos (n.x i) (a.trans g.bottom)

theorem Induction.covers (g : Induction t cap P k) (r : Range cap k)
    (accuracy : ∀ n : Node, n.k = k → t.Safe cap n → P n → Accurate n)
    (σ : ℕ) (hs : σ ≤ k/2) : Covers t.rule (t.Safe cap) k σ := by
  intro s h hd x hx n
  have safe : t.Safe cap n := by
    refine ⟨rfl,⟨σ,hs,rfl,s,0,h,.refl⟩,?_⟩
    intro i
    exact ((PiLp.norm_apply_le (recordArray x) i).trans hx).trans (r.root σ hs s h)
  exact ⟨safe,accuracy n rfl safe (g.prove n rfl safe).1⟩

#print axioms Induction.covers
#print axioms Safe.good
#print axioms Safe.input
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.BankAgenda.TreeRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
