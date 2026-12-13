/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexInterface

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice Tape Film
open private numeratorCoeff from AdaptiveWalshScheduledDescriptorFilm
noncomputable section
set_option maxHeartbeats 440000
variable {P : Parent} {U D ε S C F : ℝ}

def trace (o : Ops P) (c : Calls P) (src : CoreSource) (saved : P.Bank)
    (bs : List (Block P.k)) (s : State P) :=
  let d := Forecast.wrap P saved (driver o c)
  (turns P d src bs s).flatMap (calls P d src (scheduledFreeRoles P.k))

/-- Local contract on one sweep of the actual driver. No control of
roundoff is needed for child calls outside this reached trace. -/
def SweepLaw (o : Ops P) := ∀ {U D ε : ℝ}, Enclosed P U D ε →
  ∀ (c : Calls P) (src : CoreSource) (saved x : P.Bank) (n : ℕ), Quiet x U →
  let jobs := trace o c src saved (Forecast.body P.k n) (Lookup.start P saved x)
  let y := Lookup.sweep P (driver o c) src saved x n
  Pending D ε jobs → Cleared D ε jobs ∧ y = base saved x y.1 ∧ Quiet y.1 (sweepPeak P U ε) ∧
    ∀ v, gap v (read y.1) (pencilQ (extract v (read x))) ≤ errorPer P ε

theorem inject_step (v : View P) (s x y : Panel P) (n : ℕ) (h : Fits v s n y) :
    gap v (injectR s n y) (stepQ (extract v s) (extract v x) n) ≤
    unitError P + gap v y (pencilQ (extract v x)) := by
  have e : vec (injected v s n y) v.w v.b - vec (stepQ (extract v s) (extract v x) n) v.w v.b =
      vec (extract v y) v.w v.b - vec (pencilQ (extract v x)) v.w v.b := by
    ext1 i
    simp only [vec,PiLp.sub_apply,up,injected,stepQ,Rat.cast_add]
    abel
  unfold gap
  refine (norm_sub_le_norm_sub_add_norm_sub _ (vec (injected v s n y) v.w v.b) _).trans
    (add_le_add (inject_gap v s n y h) ?_)
  rw [e]

theorem turn (f : Fence P S C ε F) (saved x y : P.Bank) (n d : ℕ)
    (hs : Strong (read saved) S) (hx : Strong (read x) (prefixPeak P S C ε d))
    (hy : Quiet y (sweepPeak P (2*F) ε))
    (err : ∀ v, gap v (read y) (pencilQ (extract v (read x))) ≤ errorPer P ε) :
    let z := Forecast.inject P n saved y
    Strong (read z) (prefixPeak P S C ε (d+1)) ∧
      ∀ v, gap v (read z) (stepQ (extract v (read saved)) (extract v (read x)) n) ≤ unitError P + errorPer P ε := by
  intro z
  have step (v : View P) : gap v (read z) (stepQ (extract v (read saved)) (extract v (read x)) n) ≤
      unitError P + errorPer P ε := by
    refine (inject_step v (read saved) (read x) (read y) n ?_).trans (add_le_add le_rfl (err v))
    intro i
    refine (norm_add_le _ _).trans (le_trans (add_le_add ?_ (hy v v.w v.b i)) f.inject)
    rw [norm_mul]
    exact mul_le_mul (f.coeff n) (Strong.small v _ hs v.w v.b i) (norm_nonneg _) f.positive.1
  refine ⟨?_,step⟩
  intro v
  refine (norm_le_norm_sub_add _ _).trans (le_trans (add_le_add (step v)
    (affine_strength v (read saved) (read x) hs hx f.coeff n)) ?_)
  have hq : (1:ℝ) ≤ (walshQueryCount P.k : ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have more : intercept P S C ε ≤ prefixPeak P S C ε d :=
    le_mul_of_one_le_right f.positive.2.2.1 (one_le_pow₀ hq)
  rw [show prefixPeak P S C ε (d+1) = prefixPeak P S C ε d * ((walshQueryCount P.k : ℝ)+1) by
    rw [prefixPeak,prefixPeak,pow_succ,mul_assoc]]
  unfold intercept at more
  linarith only [more]

#print axioms turn
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Model
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
