/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeAmplitude
import AdaptiveWalshStrokeFreeBound

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice VisitAxisProjection Tape
noncomputable section
set_option maxHeartbeats 740000
set_option synthInstance.maxSize 1024
variable {P : Parent} (v : View P) (c : Calls P) (src : CoreSource) (x : Panel P) (n : ℕ)

def axisBound (k : ℕ) : ℝ := 8 * (W k : ℝ)^2

def mixPeak (P : Parent) (U ε : ℝ) := mixRange P.k (amplitude P U (axisBound P.k) ε)

def freePeak (P : Parent) (U ε : ℝ) := amplitude P (mixPeak P U ε) (axisBound P.k) ε

def FreeReplies (f : Rect P.k) (ε : ℝ) :=
  EachReply (c (n,.source f)) src (srcOps f) (source_split f) x ε ∧
  EachReply (c (n,.deliver f)) src (dstOps f) (target_split f) (mixed src x c n f) ε

def Small (y : Panel P) := SmallRows (y v.g v.t)

theorem peaks_nonneg (P : Parent) {U ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) :
    0 ≤ mixPeak P U ε ∧ 0 ≤ freePeak P U ε := by
  unfold freePeak mixPeak mixRange amplitude lineCost axisBound massBound
  constructor <;> positivity

theorem free_range {U ε : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : Small v x U)
    (safe : mixPeak P U ε ≤ limit P.k) (f : Rect P.k) (rep : FreeReplies c src x n f ε)
    (a : Panel P) (Y : ℝ) (ha : Small v a Y) (cap : Y + freePeak P U ε ≤ limit P.k) :
    FreeReady v c src x n f a (massBound P.k) (axisBound P.k) ε ∧
    Small v (free c src n x a f) (Y + freePeak P U ε) := by
  have ls (w : WalshFilmLabel P.k) : ((sourceAxes (srcOps f w)).length : ℝ) ≤ axisBound P.k := by
    unfold axisBound; exact_mod_cast src_length f w
  have lt (w : WalshFilmLabel P.k) : ((sourceAxes (dstOps f w)).length : ℝ) ≤ axisBound P.k := by
    unfold axisBound; exact_mod_cast dst_length f w
  obtain ⟨load,s⟩ := along_range v _ src _ _ x hu he ls rep.1 hx
  have hs : 0 ≤ amplitude P U (axisBound P.k) ε := by unfold amplitude lineCost axisBound; positivity
  obtain ⟨route,m⟩ := mix_range f _ hs s safe
  obtain ⟨store,b⟩ := along_range v _ src _ _ (mixed src x c n f) (peaks_nonneg P hu he).1 he lt rep.2 m
  have endStep (w : WalshFilmLabel P.k) (j : AstraWeighted.Shift P.k) (z : AstraWeighted.Address P) :=
    add_range _ _ (b w j z) (ha w j z) ((add_comm _ Y).le.trans cap)
  refine ⟨⟨load,route,store,fun z => (endStep v.w v.b z).1⟩,?_⟩
  rw [free_received,add_comm Y]
  exact fun w j z => (endStep w j z).2

def freeTotal (P : Parent) (U ε : ℝ) := (freeList P.k).length * freePeak P U ε

theorem free_safe {U ε Y : ℝ} (hu : 0 ≤ U) (he : 0 ≤ ε) (hx : Small v x U)
    (safe : mixPeak P U ε ≤ limit P.k) (rep : ∀ f ∈ freeList P.k, FreeReplies c src x n f ε)
    (hy : 0 ≤ Y) (ha : Small v (halfway c src x n) Y) (cap : Y + freeTotal P U ε ≤ limit P.k) :
    (∀ l f r, freeList P.k = l ++ f :: r →
      FreeReady v c src x n f (l.foldl (free c src n x) (halfway c src x n))
        (massBound P.k) (axisBound P.k) ε) ∧ Small v (sweep c src x n) (Y + freeTotal P U ε) := by
  have e : sweep c src x n = (freeList P.k).foldl (free c src n x) (halfway c src x n) := by
    have u : (List.finRange (chargedRectCount P.k)).map Fin.val = List.range (chargedRectCount P.k) := by simp
    unfold sweep halfway
    dsimp only
    rw [← u,List.foldl_map]; rfl
  rw [e]
  exact range_fold _ (free c src n x) (Small v)
    (fun a f => FreeReady v c src x n f a (massBound P.k) (axisBound P.k) ε)
    _ _ _ _ (peaks_nonneg P hu he).2 ha cap
    (fun a f hf u _ => free_range v c src x n hu he hx safe f (rep f hf) a u) hy

#print axioms free_safe
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
