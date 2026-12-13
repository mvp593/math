/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeShape

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraTri NativeSite.AstraMint StrokeMicro ScanRaw
open StrokeFirst StrokeSecond SignRecipe AdaptiveNativeStrokePostRecipe
noncomputable section
set_option maxHeartbeats 680000
set_option synthInstance.maxSize 512

abbrev Values := Tally × Tally × ℕ × ℕ × ℕ

def expand (f G S : ℕ) (q : Header) : Values :=
  (q.1,q.2.1,recipeValue f G S q.2.2.1,recipeValue f G S q.2.2.2.1,recipeValue f G S q.2.2.2.2)

variable {p k f m : ℕ} (G S : ℕ)

def values : Scan p k f m → Values
  | .sign b a => (tally 0,tally 0,pre b a f m G,post b a f m G S,1)
  | .feed s a c => (tally 1,tally c.val,pre true a f m G,post true a f m G S,StrokeDose.stride s a f G)
  | .pull false j a c => (tally 2,tally c.val,prePull p k f j,postPull p k f m G S j,
      stridePull (f := f) j a)
  | .pull true j a c => (tally 2,tally c.val,preCountSecond p k f m G j,postCountSecond p k f m S j,
      strideSecond (G := G) (f := f) j a)
  | .post false j a c => (tally 1,tally c.val,pre true a f m G,post true a f m G S,
      StrokeDose.stride (.inr j) a f G)
  | .post true j a c => (tally 3,tally c.val,pre true a f m G,post true a f m G S,
      StrokePostRight.strideRight (f := f) j a)

def encode (s : Scan p k f m) := shape ((tally (hammingReserve p k),tally m),rawScan s)

private theorem eval_feed (s : Slot p k m) (a : Axis p k) :
    recipeValue f G S (FeedRecipe.feedRecipe (isPair s,tally (hammingReserve p k),tally m,axisT a,slotT s)) =
      StrokeDose.stride s a f G := by
  cases s with
  | inl b => exact FeedRecipe.eval_axis (f := f) (G := G) (S := S) (m := m) a b
  | inr j => exact FeedRecipe.eval_pair (f := f) (G := G) (S := S) a j

private theorem eval_last (j : Fin m) (a : Axis p k) :
    recipeValue f G S (rightExponent (tally m,axisT a,tally j.val),false,false) =
      StrokePostRight.strideRight (f := f) j a := by
  simpa [recipeValue,axisT] using pow_rightExponent_strideRight (f := f) j a

private theorem fields (u v : Tally) {a b c x y z : ℕ} (ha : a = x) (hb : b = y) (hc : c = z) :
    (u,v,a,b,c) = (u,v,x,y,z) := by rw [ha,hb,hc]

theorem expand_encode (s : Scan p k f m) : expand f G S (encode s) = values G S s := by
  cases s with
  | sign b a =>
    exact fields (tally 0) (tally 0) (signPre_value b a f m G S) (signPost_value b a f m G S)
      (show recipeValue f G S ([],false,false) = 1 by simp [recipeValue])
  | feed src a c =>
    exact fields (tally 1) (tally c.val) (signPre_value true a f m G S) (signPost_value true a f m G S)
      (eval_feed (f := f) G S src a)
  | pull b j a c =>
    cases b
    · obtain ⟨h₁,h₂,h₃⟩ := PullRecipe.pullRecipe_exact_first (f := f) (G := G) (S := S) a j
      exact fields (tally 2) (tally c.val) h₁ h₂ h₃
    · obtain ⟨h₁,h₂,h₃⟩ := PullRecipe.pullRecipe_exact_second (f := f) (G := G) (S := S) a j
      exact fields (tally 2) (tally c.val) h₁ h₂ h₃
  | post b j a c =>
    cases b
    · exact fields (tally 1) (tally c.val) (signPre_value true a f m G S) (signPost_value true a f m G S)
        (eval_feed (f := f) G S (.inr j) a)
    · have h₁ := signPre_value true a f m G S
      have h₂ := signPost_value true a f m G S
      exact fields (tally 3) (tally c.val) h₁ h₂ (eval_last (f := f) G S j a)

#print axioms expand_encode
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
