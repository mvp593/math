/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeCharts
import AdaptiveWalshGeneratedNodeNormalized

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.NearSquareRoot KernelPass KernelNormalization
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical Matrix
open private character_if from OAI.Computability.NearSquareRoot.KernelPassFactors
noncomputable section
set_option maxHeartbeats 400000
variable {a h k : ℕ}

theorem Signed.implements_act (s : Signed a) (p : Plan a 1 1) (hp : Implements p s.mat)
    (x : Addr a h → ℚ) : oneRow (p.eval h) *ᵥ x = s.act x := by
  funext z
  apply (algebraMap ℚ ℂ).injective
  have read := s.read (fun i => (x i : ℂ)) z
  rw [← hp h] at read
  have eq : (algebraMap ℚ ℂ) ((oneRow (p.eval h) *ᵥ x) z) =
      ((oneRow (p.eval h)).map (algebraMap ℚ ℂ) *ᵥ fun i => (x i : ℂ)) z := by
    simp [mulVec,dotProduct]
  rw [eq,read,Signed.act]
  rcases s.unit z with e|e <;> norm_num [e]

abbrev extra (k : ℕ) := 2 * walshHalfLabels k * 2 ^ walshAlphabetExponent k

def preChart (k : ℕ) : Signed (A k) :=
  ⟨LinearEquiv.refl _ _, BinaryQuery.phaseBit (m := walshQueryCount k) (u := extra k)⟩

def swapChart (k : ℕ) : Signed (A k) :=
  ⟨(BinaryQuery.swapHalves (walshQueryCount k) (extra k)).symm,fun _ => 0⟩

def postChart (k : ℕ) := (swapChart k).seq (preChart k)

theorem pre_mat (k : ℕ) : (preChart k).mat = BinaryQuery.chirp (walshQueryCount k) (extra k) := by
  ext y x
  by_cases e : y = x <;> simp [Signed.mat,preChart,BinaryQuery.chirp,diagonal_apply,e]

theorem swap_mat (k : ℕ) : (swapChart k).mat = pushAddress (BinaryQuery.swapHalves (walshQueryCount k) (extra k)) := by
  ext y x
  simp [swapChart,Signed.mat,character_if,pushAddress,LinearEquiv.symm_apply_eq]

def signedRows (s : Signed (A k)) (x : WalshGeneratedBank k h) : WalshGeneratedBank k h :=
  fun b => s.act (x b)

theorem outer_exact (x : WalshGeneratedBank k h) (w : WalshFilmLabel k) :
    signedRows (postChart k) (walshGeneratedRepairedCore (signedRows (preChart k) x)) = walshCheckSample x := by
  obtain ⟨front,back,_,_,hf,hb,norm⟩ := walshGeneratedOuter_normalizes k
  have f : Implements front (preChart k).mat := by rw [pre_mat]; exact hf
  have g : Implements back (postChart k).mat := by rw [postChart,Signed.product,swap_mat,pre_mat]; exact hb
  have he := congrFun (norm h (fun _ => x)) w
  have eq : walshGeneratedOuter front (fun _ => x) w = signedRows (preChart k) x :=
    funext fun b => Signed.implements_act _ _ f (x b)
  funext b
  refine Eq.trans ?_ (congrFun he b)
  change _ = oneRow (back.eval h) *ᵥ (walshGeneratedRepairedCore (walshGeneratedOuter front (fun _ => x) w) b)
  rw [eq,Signed.implements_act _ _ g]; rfl

#print axioms outer_exact
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
