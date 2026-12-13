/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeTileStock
import AdaptiveNativePairScope
import AdaptiveNativePairInit
import AdaptiveNativePairSizes
import AdaptiveNativePairPreserve
import AdaptiveNativePairCanonical

namespace AdaptiveTape.NativePairLoop
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open NativeTileSizes NativeTileStock
noncomputable section
structure Action where
  i : Shape
  prefix_pos : 0 < i.P
  p : Word
  hp : p.length ≤ i.w
  fs : List Factor
  valid : ∀ f ∈ fs, legal i f
  src : List (List Word)
  len : src.length = i.P*i.b*i.S
  bound : ∀ r ∈ src, RecordBound i.k i.w r
  full : ∀ r ∈ src, r.length = i.k

namespace Action
variable (a : Action)
def stock : TileStockInput := ⟨((tally a.i.P,tally a.i.b,tally a.i.S),a.src),by
  simp only [tally_length]; exact ⟨a.prefix_pos,a.i.hb,a.i.pos,a.len⟩⟩
def start := init (a.p,tileBank a.stock)
def wire := (a.fs,(a.p,a.stock.val))
def price (d : ℕ) := (a.fs.length+1)^2 * meter d a.i

theorem good : Good a.i a.start := by
  have h : (tileBank a.stock).length = a.i.P ∧ ∀ t ∈ tileBank a.stock,
      t.length = a.i.b ∧ ∀ d ∈ t, d.length = a.i.S := by
    simpa only [stock,tally_length] using tileBank_shape a.stock
  have he : (tileBank a.stock).flatten.flatten = a.src := tileBank_flatten_flatten a.stock
  apply init_good a.hp _ h.1 (fun t ht => (h.2 t ht).1) (fun t ht => (h.2 t ht).2)
  · rw [he]; exact a.full
  · refine ⟨h.1.le,fun t ht => ⟨(h.2 t ht).1.le,fun d hd => ⟨((h.2 t ht).2 d hd).le,?_⟩⟩⟩
    intro r hr
    apply a.bound
    rw [← he]
    exact List.mem_flatten.mpr ⟨d,List.mem_flatten.mpr ⟨t,ht,hd⟩,hr⟩

def input : LoopIn := ⟨(a.i,a.fs,a.start),a.valid,a.good⟩
def out := (runStages (fun f x => step (f,x)) a.fs a.start).2
#print axioms good
end Action
end
end AdaptiveTape.NativePairLoop
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
