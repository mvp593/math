/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartRaise
import AdaptiveNativeAstraChartDispatch
import OAI.Computability.IntegerMultiplication.Code.Move

/-! Execute an actual list of open calls. Only the head result is moved,
not the tail; on return, restore the ordered head and pack one node. -/
namespace AdaptiveTape.NativeAstraChart.Stream
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary
open InterchangeFrameExec
noncomputable section
set_option maxHeartbeats 1400000
variable {I X Y : Type} [Codec X] [Codec Y] {x : I → X} {y : I → Y}
variable (s : FrameStage I (fun i => send (x i)) (fun i => send (y i)))

def bill (i : I) := 100*(size (x i) + size (y i) + s.localCost i + 1)

def budget (l : List I) := 10 + (l.map (bill s)).sum

theorem budget_cons (i : I) (l : List I) : budget s (i::l) = bill s i + budget s l := by
  simp only [budget,List.map_cons,List.sum_cons]; omega

theorem budget_bound (l : List I) : size (l.map x) + size (l.map y) ≤ budget s l := by
  induction l with
  | nil => simp [budget]
  | cons i l ih => rw [budget_cons]; simp only [List.map_cons,size_cons,bill]; omega

def body (p : Cmd) : Cmd := splitRoot 0 (give 0)
  ((Binder.lift 0 p).join ((move 0 1 2).join ((Prog.again 0).join ((move 1 0 2).join (pack 0)))))

private theorem step {env : Env} {r : Deck} {a b u v : Tree} {base cap dep H K M N : ℕ}
    {p : Cmd} (hr : DeckCap base r)
    (hcap : base + a.count + 43*b.count + u.count + v.count + 1 ≤ cap)
    (hd : 42*b.count + 1 ≤ dep)
    (h : BoundedFits env (Binder.lift 0 p) (pile 0 a (pile 0 u r))
      (pile 0 b (pile 0 u r)) H cap M) (hm : M+1 ≤ dep)
    (g : BoundedFits env (.again 0) (pile 0 u (pile 1 b r))
      (pile 0 v (pile 1 b r)) K cap N) (hn : N+1 ≤ dep) :
    BoundedFits env (body p) (pile 0 (.fork a u) r) (pile 0 (.fork b v) r)
      (H + K + 84*b.count + 13) cap dep := by
  have hi : DeckCap cap (pile 0 (.fork a u) r) := (hr.pile _ _).mono
    (by change base + (a.count + u.count + 1) ≤ _; omega)
  have ho : DeckCap cap (pile 0 (.fork b v) r) := (hr.pile _ _).mono
    (by change base + (b.count + v.count + 1) ≤ _; omega)
  have f : BoundedFits env (move 0 1 2) (pile 0 b (pile 0 u r)) (pile 0 u (pile 1 b r))
      (42*b.count) cap (42*b.count) := by
    rw [pile_comm 0 u r 1 b (by decide)]
    apply BoundedFits.of_fits (fits_move (by decide) (by decide) _ _ _) _ le_rfl
    intro i; exact (Nat.add_le_add_right (((hr.pile 0 u).pile 0 b) i) _).trans (by omega)
  have z : BoundedFits env (move 1 0 2) (pile 0 v (pile 1 b r)) (pile 0 b (pile 0 v r))
      (42*b.count) cap (42*b.count) := by
    rw [pile_comm 0 v r 1 b (by decide)]
    apply BoundedFits.of_fits (fits_move (by decide) (by decide) _ _ _) _ le_rfl
    intro i; exact (Nat.add_le_add_right (((hr.pile 0 v).pile 1 b) i) _).trans (by omega)
  have w := z.join (BoundedFits.pack b v r 0 env ho) hd
  have full := BoundedFits.pair (c := give 0) (h.join (f.join (g.join w hn) hd) hm) hi (by omega)
  exact full.mono (by omega) le_rfl le_rfl

abbrev calls (l : List I) := l.flatMap s.calls

private theorem stage (l : List I) (parent : Cmd) (env : Env) (time data depth : Packet → ℕ)
    (child : ∀ q ∈ calls s l, ∀ d b, DeckCap b d →
      BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
        (time q) (b + data q) (depth q)) (deck : Deck) (base : ℕ) (room : DeckCap base deck) :
    BoundedFits (body s.cmd :: parent :: env) (body s.cmd)
      (pile 0 (send (l.map x)) deck) (pile 0 (send (l.map y)) deck)
      (budget s l + ((calls s l).map time).sum)
      (base + (budget s l + InterchangeSpace.childPeak data (calls s l)))
      (budget s l + InterchangeSpace.childPeak depth (calls s l)) := by
  induction l generalizing deck base with
  | nil =>
    have hb : DeckCap (base + 10) (pile 0 (.atom false) deck) :=
      (room.pile _ _).mono (by change base + 1 ≤ _; omega)
    exact (BoundedFits.bit (d := _) (c := give 0) (BoundedFits.give false deck 0 _ hb)
      hb (by change 1 ≤ 10; decide)).mono (by change 1 + 4 ≤ 10; decide) le_rfl le_rfl
  | cons i l ih =>
    have hi : ∀ q ∈ s.calls i, ∀ d b, DeckCap b d →
        BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
          (time q) (b + data q) (depth q) := fun q h =>
      child q (by rw [calls,List.flatMap_cons]; exact List.mem_append_left _ h)
    have ht := ih (fun q h => child q (by rw [calls,List.flatMap_cons]; exact List.mem_append_right _ h))
      _ _ (room.pile 1 (send (y i)))
    have hh := Binder.under (body s.cmd)
      (s.run i parent env time data depth hi _ _ (room.pile 0 (send (l.map x))))
    have hsize := budget_bound s l
    have hwork : s.work i ≤ s.localCost i := le_max_left _ _
    have hcells : s.cells i ≤ s.localCost i := (le_max_left _ _).trans (le_max_right _ _)
    have hstack : s.stack i ≤ s.localCost i := (le_max_right _ _).trans (le_max_right _ _)
    let cap := base + (budget s (i::l) + InterchangeSpace.childPeak data (calls s (i::l)))
    let dep := budget s (i::l) + InterchangeSpace.childPeak depth (calls s (i::l))
    have hc : cap = base + (bill s i + budget s l +
        max (InterchangeSpace.childPeak data (s.calls i)) (InterchangeSpace.childPeak data (calls s l))) := by
      unfold cap calls; rw [budget_cons,List.flatMap_cons,childPeak_append]
    have hd : dep = bill s i + budget s l +
        max (InterchangeSpace.childPeak depth (s.calls i)) (InterchangeSpace.childPeak depth (calls s l)) := by
      unfold dep calls; rw [budget_cons,List.flatMap_cons,childPeak_append]
    unfold bill at hc hd
    change (send (l.map x)).count + (send (l.map y)).count ≤ _ at hsize
    unfold size at hc hd
    have hl := hh.mono le_rfl (show _ ≤ cap by omega) le_rfl
    have hr := ht.again0.mono le_rfl (show _ ≤ cap by omega) le_rfl
    have hstep := step (dep := dep) room (by omega) (by omega) hl (by omega) hr (by omega)
    exact hstep.mono (by
      unfold calls; rw [budget_cons,List.flatMap_cons,List.map_append,List.sum_append]
      unfold bill size; omega) le_rfl le_rfl

def mapStage : FrameStage (List I) (fun l => send (l.map x)) (fun l => send (l.map y)) where
  cmd := .tie (body s.cmd)
  calls := calls s
  work l := budget s l + 1
  cells := budget s
  stack := budget s
  run l parent env time data depth ih deck base room := by
    exact (stage s l parent env time data depth ih deck base room).tie.mono (by omega) le_rfl le_rfl

theorem cost (l : List I) : (mapStage s).localCost l = 11 + (l.map (bill s)).sum := by
  change max (budget s l + 1) (max (budget s l) (budget s l)) = _
  unfold budget; omega

#print axioms mapStage
#print axioms cost
end
end AdaptiveTape.NativeAstraChart.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
