/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeScanRaw
import AdaptiveNativeStrokeRecipeSpan

namespace AdaptiveTape.StrokeMinor.Shape
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Interchange
open AstraPivot NativeSite.AstraMint.StrokeMicro ScanRaw
open SignRecipe AdaptiveNativeStrokePostRecipe
noncomputable section
set_option maxHeartbeats 650000
set_option synthInstance.maxSize 512

abbrev Input := (Tally × Tally) × Raw
abbrev Triple := Recipe × Recipe × Recipe
abbrev Header := Tally × Tally × Triple

def tag (q : Input) (n : ℕ) := decide (q.2.1.length = n)

theorem tag_poly (n : ℕ) : Poly (fun q => tag q n) := by
  have h : Easy (fun q : Input => (q.2.1,tally n)) := by fun_prop
  have e := (h.compose Iter.linked).poly
  simpa [tag] using e

def addr (z : Input) : FeedRecipe.FeedInput :=
  (z.2.2.1,z.1.1,z.1.2,z.2.2.2.2.1,z.2.2.2.1)

def cut (z : Input) (b : Bool) (stride : Recipe) : Triple :=
  let q := (b,z.1.1,z.1.2,z.2.2.2.2.1)
  (signPre q,signPost q,stride)

def feedCut (z : Input) (pair : Bool) : Triple :=
  cut z true (FeedRecipe.feedRecipe (pair,(addr z).2))

def lastCut (z : Input) : Triple :=
  cut z true (rightExponent (z.1.2,z.2.2.2.2.1,z.2.2.2.1),false,false)

/-- Convert the four raw scan forms to the four tape arms. The first
post is a pair feed; only the second post uses the last arm. -/
def shape (z : Input) : Header :=
  let c := z.2.2.2.2.2
  let b := z.2.2.1
  bif tag z 0 then (tally 0,c,cut z b ([],false,false)) else
  bif tag z 1 then (tally 1,c,feedCut z b) else
  bif tag z 2 then (tally 2,c,PullRecipe.pullRecipe (addr z)) else
  bif b then (tally 3,c,lastCut z) else (tally 1,c,feedCut z true)

theorem cut_poly {b : Input → Bool} {s : Input → Recipe} (hb : Poly b) (hs : Poly s) :
    Poly (fun z => cut z (b z) (s z)) := by
  have h : Poly (fun z : Input => (z.1.1,z.1.2,z.2.2.2.2.1)) := by fun_prop
  have a := hb.pair h
  exact (a.compose signPre_poly).pair ((a.compose signPost_poly).pair hs)

theorem shape_poly : Poly shape := by
  have hb : Poly (fun z : Input => z.2.2.1) := by fun_prop
  have hc : Poly (fun z : Input => z.2.2.2.2.2) := by fun_prop
  have ha : Poly addr := by unfold addr; fun_prop
  have hl : Poly (fun z : Input => (z.1.2,z.2.2.2.2.1,z.2.2.2.1)) := by fun_prop
  have ht : Poly (fun _ : Input => true) := (Easy.const true).poly
  have hf : ∀ b : Input → Bool, Poly b → Poly (fun z => feedCut z (b z)) := fun b h =>
    cut_poly ht ((h.pair (ha.compose Easy.snd.poly)).compose FeedRecipe.feedRecipe_poly)
  have last : Poly lastCut := cut_poly ht ((hl.compose rightExponent_poly).pair (Easy.const (false,false)).poly)
  have arm : ∀ (j : ℕ) (f : Input → Triple), Poly f → Poly (fun z => (tally j,z.2.2.2.2.2,f z)) :=
    fun j f h => (Easy.const (tally j)).poly.pair (hc.pair h)
  exact (tag_poly 0).choose (arm 0 _ (cut_poly hb (Easy.const ([],false,false)).poly))
    ((tag_poly 1).choose (arm 1 _ (hf _ hb))
      ((tag_poly 2).choose (arm 2 _ (ha.compose PullRecipe.pullRecipe_poly))
        (hb.choose (arm 3 _ last) (arm 1 _ (hf _ ht)))))

#print axioms shape_poly
end
end AdaptiveTape.StrokeMinor.Shape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
