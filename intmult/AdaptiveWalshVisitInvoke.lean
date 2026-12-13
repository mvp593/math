/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitControls
import AdaptiveWalshVisitAction
import OAI.Computability.NearSquareRoot.BoundedProductRight
import OAI.Computability.NearSquareRoot.InterchangeTailBatch

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical LevelRecursion

structure Job where
  p : Site
  x : Fin p.M → Record p.k
  action : ChildAction p.k p.N

namespace Job
noncomputable section
variable (j : Job)

def shape := visitShape j.p.s j.p.visit
def wire := Header.wire (A j.p.k) j.shape
def tag := (decide (0 < j.shape.level), j.wire)
def row := List.ofFn (Dusk.mark ∘ j.x)
def side := j.p.saved (Dusk.mark ∘ j.x)
def live := List.ofFn (Dusk.mark ∘ (j.x ∘ j.p.emb))
def returned := List.ofFn (Dusk.mark ∘ j.action.run (j.x ∘ j.p.emb))
def next := List.ofFn (Dusk.mark ∘ j.action.lift j.p.emb j.x)
def query := send (j.tag.1,j.wire,j.live)
def reply := send (j.wire,j.returned)
def instruction := (j.tag,j.p.key)
def work (d C : ℕ) := j.p.localClock d C + size j.tag + size j.p.key

private abbrev Tag := Bool × Header.Wire
private abbrev P := List (Park Dusk.Pair)
private abbrev Row := List Dusk.Pair

private theorem down : ∃ d C, BoundedTask (fun j : Job => j.work d C) (fun j => j.work d C)
    (fun j => send (j.instruction,j.row)) (fun j => Tree.fork j.query (send j.side)) := by
  obtain ⟨d,C,run⟩ := Site.dispatch_row
  refine ⟨d,C,?_⟩
  let h (j : Job) := (j.instruction,j.row)
  have a : Easy (fun z : (Tag × (Tally × Tally) × Header.Wire) × Row => (z.1.1,z.1.2,z.2)) := by fun_prop
  have b : Easy (fun z : Tag × P × Row => ((z.1.1,z.1.2,z.2.2),z.2.1)) := by fun_prop
  have r := ((BoundedTask.of_time (a.on h)).compose ((run Job.p Job.x).right
    (fun j => send j.tag))).compose (BoundedTask.of_time (b.on (fun j : Job => (j.tag,j.side,j.live))))
  have hs (j : Job) : size (j.side,j.live) ≤ 2*j.p.payload := j.p.install_cost j.x (j.x ∘ j.p.emb)
  have hr (j : Job) : size j.row ≤ j.p.payload :=
    PhysicalWalshBank.size_rows_le (Dusk.mark ∘ j.x) _ (fun i => (record_size _ _).le)
  have hh (j : Job) : size (h j) = size j.tag + size j.p.key + 1 + size j.row + 1 := by
    exact (size_prod _).trans (by rw [show size j.instruction = size j.tag + size j.p.key + 1 from size_prod _])
  have hm (j : Job) : size (j.tag,j.side,j.live) = size j.tag + size (j.side,j.live) + 1 := size_prod _
  have ht (j : Job) : (send j.tag).count = size j.tag := rfl
  have hv (j : Job) : j.p.payload ≤ j.p.localClock d C := Nat.le_add_left ..
  refine r.bound 12 12 ?_ ?_
  · intro j; have H := hs j; have R := hr j; have V := hv j
    simp only [work,ht,hh,hm]; omega
  · intro j; have H := hs j; have R := hr j; have V := hv j
    change max (max (size (h j) + size (h j)) (j.p.localClock d C + size j.tag))
      (size (j.tag,j.side,j.live) + size (j.tag,j.side,j.live)) + 1 ≤ 12*(j.work d C+1)
    rw [hh,hm]; unfold work; omega

private theorem up : BoundedTask (fun j : Job => j.p.payload + size j.tag)
    (fun j => j.p.payload + size j.tag) (fun j => Tree.fork j.reply (send j.side)) (fun j => send j.next) := by
  have a : Easy (fun z : (Header.Wire × Row) × P => (z.2,z.1.2)) := by fun_prop
  let z (j : Job) := ((j.wire,j.returned),j.side)
  have r := (BoundedTask.of_time (a.on z)).compose (Site.install_action Job.p Job.x Job.action)
  have he (j : Job) : size (z j) ≤ 2*j.p.payload + size j.tag + 1 := by
    have h : size (j.side,j.returned) ≤ 2*j.p.payload :=
      j.p.install_cost j.x (j.action.run (j.x ∘ j.p.emb))
    rw [size_prod] at h; dsimp only at h
    simp only [z,tag,size_prod]; omega
  refine r.bound 6 6 ?_ ?_
  · intro j; change size (z j) + j.p.payload + 1 ≤ _; have := he j; omega
  · intro j; change max (size (z j) + size (z j)) j.p.payload + 1 ≤ _; have := he j; omega

private def callOne : Cmd := splitRoot 0 (fun _ => .pass) ((.again 1 : Cmd).join (pack 0))

private theorem callOne_fit {loop body : Cmd} {env : Env} {x y saved : Tree} {t s : ℕ}
    (child : ∀ r b, DeckCap b r → BoundedFits (body :: env) body (pile 0 x r) (pile 0 y r) t (b+s) s)
    {r : Deck} {b : ℕ} (hr : DeckCap b r) :
    BoundedFits (loop :: body :: env) callOne (pile 0 (.fork x saved) r) (pile 0 (.fork y saved) r)
      (t+8) (b+saved.count+s+1) (s+1) := by
  obtain ⟨n,hn,h⟩ := child _ _ (hr.pile 0 saved)
  have start : DeckCap (b+saved.count+s) (pile 0 x (pile 0 saved r)) := h.start
  have finish : DeckCap (b+saved.count+s) (pile 0 y (pile 0 saved r)) := h.finish
  have recCall : BoundedFits (loop :: body :: env) (.again 1) (pile 0 x (pile 0 saved r))
      (pile 0 y (pile 0 saved r)) (t+1) (b+saved.count+s+1) s :=
    ⟨1+n,by omega,.again (c := body) (by simp) (by simpa using h.mono (Nat.le_succ _) le_rfl)⟩
  have join := recCall.join (BoundedFits.pack y saved r 0 _ (depth := s+1) finish.coverFork) le_rfl
  exact (BoundedFits.pair (c := fun _ => .pass) join start.coverFork (by omega)).mono (by omega) le_rfl le_rfl

/-- A fixed command for every site and every child trajectory. It calls
lexical index one once. Parent overhead is additive, never a multiplier
on the child time; the parked side is retained only in data space. -/
theorem invoke : ∃ d C K : ℕ, ∃ cmd : Cmd, ∀ (j : Job) (loop body : Cmd) (env : Env) (t s : ℕ),
    (∀ r b, DeckCap b r → BoundedFits (body :: env) body (pile 0 j.query r) (pile 0 j.reply r) t (b+s) s) →
    ∀ r b, DeckCap b r →
    let localCost := K * (j.work d C + 1)
    BoundedFits (loop :: body :: env) cmd (pile 0 (send (j.instruction,j.row)) r)
      (pile 0 (send j.next) r) (localCost + t)
      (b + max localCost ((send j.side).count + s + 1)) (max localCost (s+2)) := by
  obtain ⟨d,C,pre,P,hpre⟩ := down
  obtain ⟨post,Q,hpost⟩ := up
  refine ⟨d,C,P+Q+16,pre.join (callOne.join post),?_⟩
  intro j loop body env t s child r b hr L
  let E := loop :: body :: env
  let B := b + max L ((send j.side).count + s + 1)
  let D := max L (s+2)
  have preBound : P*(j.work d C+1) + Q*(j.p.payload+size j.tag+1) + 16 ≤ L := by
    have hw : j.p.payload+size j.tag+1 ≤ j.work d C+1 := by unfold work Site.localClock; omega
    have := Nat.mul_le_mul_left Q hw
    unfold L; rw [Nat.add_mul,Nat.add_mul]; omega
  have first := hpre j E r b hr
  have last := hpost j E r b hr
  dsimp only at first last
  have u := first.mono le_rfl (show _ ≤ B by unfold B; omega) le_rfl
  have v := last.mono le_rfl (show _ ≤ B by unfold B; omega) (show _ ≤ D by unfold D; omega)
  have a := (callOne_fit (loop := loop) (saved := send j.side) child hr).mono le_rfl
    (show _ ≤ B by unfold B; omega) le_rfl
  exact (u.join (a.join v (by unfold D; omega)) (by unfold D; omega)).mono (by omega) le_rfl le_rfl

#print axioms invoke
end
end Job
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
