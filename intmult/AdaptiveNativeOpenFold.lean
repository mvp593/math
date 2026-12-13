/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeOpenFoldStep

namespace AdaptiveTape.NativeAstraChart.OpenFold
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1400000
variable {I X Y : Type} [Codec X] [Codec Y] {ticket : I → X} {x y : I → Y}

/-- The output of a call is the actual input state for its successor. -/
inductive Chain (x y : I → Y) : Y → List I → Y → Prop where
  | nil (a : Y) : Chain x y a [] a
  | cons (i : I) {l : List I} {z : Y} : Chain x y (y i) l z → Chain x y (x i) (i::l) z

variable (s : FrameStage I (fun i => send (ticket i,x i)) (fun i => send (y i)))

def bill (i : I) := 100*(size (ticket i) + size (x i) + s.localCost i + 1)
def budget (l : List I) (z : Y) := 10 + size z + (l.map (bill s)).sum
abbrev calls (l : List I) := l.flatMap s.calls

theorem cons (i : I) (l : List I) (z : Y) :
    budget s (i::l) z = bill s i + budget s l z := by
  simp only [budget,List.map_cons,List.sum_cons]; omega

theorem size_bound {a z : Y} {l : List I} (h : Chain x y a l z) :
    size (l.map ticket) + size a ≤ budget s l z := by
  induction h with
  | nil => simp [budget]
  | cons i h ih => rw [cons]; simp only [List.map_cons,size_cons,bill]; omega

private theorem stage {a z : Y} {l : List I} (h : Chain x y a l z)
    (parent : Cmd) (env : Env) (time data depth : Packet → ℕ)
    (child : ∀ q ∈ calls s l, ∀ d b, DeckCap b d →
      BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
        (time q) (b + data q) (depth q)) (deck : Deck) (base : ℕ) (room : DeckCap base deck) :
    BoundedFits (body s.cmd :: parent :: env) (body s.cmd)
      (pile 1 (send (l.map ticket)) (pile 0 (send a) deck)) (pile 0 (send z) deck)
      (budget s l z + ((calls s l).map time).sum)
      (base + (budget s l z + InterchangeSpace.childPeak data (calls s l)))
      (budget s l z + InterchangeSpace.childPeak depth (calls s l)) := by
  induction h with
  | nil a =>
    have hb : DeckCap (base + (10 + size a)) (pile 1 (.atom false) (pile 0 (send a) deck)) :=
      ((room.pile _ _).pile _ _).mono (by change base + size a + 1 ≤ _; omega)
    have ha := (room.pile 0 (send a)).mono (show base + size a ≤ base + (10 + size a) by omega)
    exact (BoundedFits.bit (d := _) (c := fun _ => .pass) (BoundedFits.pass (depth := 1) ha)
      hb le_rfl).mono (by unfold budget; omega) (by unfold budget; omega) (by unfold budget; omega)
  | @cons i l z h ih =>
    have hi : ∀ q ∈ s.calls i, ∀ d b, DeckCap b d →
        BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
          (time q) (b + data q) (depth q) := fun q hq =>
      child q (by rw [calls,List.flatMap_cons]; exact List.mem_append_left _ hq)
    have ht := ih (fun q hq => child q (by rw [calls,List.flatMap_cons]; exact List.mem_append_right _ hq))
    have hh := Binder.under (body s.cmd)
      (s.run i parent env time data depth hi _ _ (room.pile 1 (send (l.map ticket))))
    have hsize := size_bound s h
    have hwork : s.work i ≤ s.localCost i := le_max_left _ _
    have hcells : s.cells i ≤ s.localCost i := (le_max_left _ _).trans (le_max_right _ _)
    have hstack : s.stack i ≤ s.localCost i := (le_max_right _ _).trans (le_max_right _ _)
    let cap := base + (budget s (i::l) z + InterchangeSpace.childPeak data (calls s (i::l)))
    let dep := budget s (i::l) z + InterchangeSpace.childPeak depth (calls s (i::l))
    have hc : cap = base + (bill s i + budget s l z +
        max (InterchangeSpace.childPeak data (s.calls i)) (InterchangeSpace.childPeak data (calls s l))) := by
      unfold cap calls; rw [cons,List.flatMap_cons,childPeak_append]
    have hd : dep = bill s i + budget s l z +
        max (InterchangeSpace.childPeak depth (s.calls i)) (InterchangeSpace.childPeak depth (calls s l)) := by
      unfold dep calls; rw [cons,List.flatMap_cons,childPeak_append]
    unfold bill size at hc hd
    unfold size at hsize
    have hl := hh.mono le_rfl (show _ ≤ cap by omega) le_rfl
    have hr := ht.mono le_rfl (show _ ≤ cap by omega) (show _ ≤ dep by omega)
    have hstep := step (ticket := send (ticket i)) (x := send (x i)) (dep := dep) room
      (by omega) (by omega) hl (by omega) hr
    exact hstep.mono (by
      unfold calls; rw [cons,List.flatMap_cons,List.map_append,List.sum_append]
      unfold bill size; omega) le_rfl le_rfl

structure Path (x y : I → Y) where
  start : Y
  schedule : List I
  finish : Y
  valid : Chain x y start schedule finish

def foldStage : FrameStage (Path x y) (fun t => send (t.schedule.map ticket,t.start))
    (fun t => send t.finish) where
  cmd := command s.cmd
  calls t := calls s t.schedule
  work t := 50 * budget s t.schedule t.finish
  cells t := 50 * budget s t.schedule t.finish
  stack t := 50 * budget s t.schedule t.finish
  run t parent env time data depth ih deck base room := by
    have g := stage s t.valid parent env time data depth ih deck base room
    have b := size_bound s t.valid
    have b0 : 10 ≤ budget s t.schedule t.finish := by unfold budget; omega
    unfold size at b
    let cap := base + (50 * budget s t.schedule t.finish + InterchangeSpace.childPeak data (calls s t.schedule))
    let dep := 50 * budget s t.schedule t.finish + InterchangeSpace.childPeak depth (calls s t.schedule)
    have r := g.mono le_rfl (show _ ≤ cap by unfold cap; omega) (show _ ≤ dep by unfold dep; omega)
    exact (wrap room (by unfold cap; omega) (by unfold dep; omega) r).mono (by omega) le_rfl le_rfl

theorem cost (t : Path x y) : (foldStage s).localCost t = 50 * budget s t.schedule t.finish := by
  simp only [FrameStage.localCost,foldStage,max_self]

#print axioms foldStage
#print axioms cost
end
end AdaptiveTape.NativeAstraChart.OpenFold
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
