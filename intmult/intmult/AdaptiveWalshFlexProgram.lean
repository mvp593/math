/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexChart

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 390000
variable {X : Type} {A : X → Type} {Y : Type} [Codec Y] {P : X → Parent}

/-- The per-instruction header consists of the same original packet and a small tag. -/
structure Program (r : Regime X) (l : (i : X) → List (A i)) (Y : Type) [Codec Y] where
  tag : (i : X) → A i → Y
  small : Dom (fun z : Sigma A => r.scale z.1) (fun z => size (tag z.1 z.2))
  build : r.Has (fun i => (l i).map (tag i))

namespace Program
variable {r : Regime X} {l : (i : X) → List (A i)} (a : Program r l Y)

def item : Regime (Sigma A) where
  scale z := r.scale z.1
  header z := .fork (r.header z.1) (send (a.tag z.1 z.2))
  gauge := ((r.gauge.map Sigma.fst).add a.small).add (Dom.const _ 1)

theorem readTag : a.item.Has (fun z => a.tag z.1 z.2) := by
  have both : a.item.Has (fun z => (r.header z.1,a.tag z.1 z.2)) := Regime.self
  exact both.ez Easy.snd

theorem inheritHas {Z : Type} [Codec Z] {f : X → Z} (h : r.Has f) :
    a.item.Has (fun z => f z.1) := by
  have both : a.item.Has (fun z => (r.header z.1,a.tag z.1 z.2)) := Regime.self
  exact (both.ez Easy.fst).chain (Task.BT.map h Sigma.fst)

theorem env (b : Environment r P) : Environment a.item (fun z => P z.1) :=
  ⟨fun z => b.scale z.1,fun z => b.good z.1,a.inheritHas b.wire⟩

theorem plan [Inhabited Y] : r.Has (fun i => (l i).map (fun e => a.item.header ⟨i,e⟩)) := by
  have h : r.Has r.header := Regime.self
  have pipe : Easy (send : Tree × Y → Tree) := Easy.identity (X:=Tree × Y)
  have out := (h.pair a.build).thenDo (Poly.push (Tree.atom false) default pipe.poly)
  simp only [polyPush,List.map_map,Function.comp_def] at out
  exact out

theorem chart {k : X → ℕ} {s : (i : X) → Chart (k i)} (g : Generated r s) :
    Generated a.item (k:=fun z => k z.1) (fun z => s z.1) := by
  obtain ⟨q,hq,m⟩ := g.signs
  exact ⟨a.inheritHas g.tags,fun z => q z.1,fun z => hq z.1,a.inheritHas m⟩

#print axioms env
#print axioms plan
#print axioms chart
end Program
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
