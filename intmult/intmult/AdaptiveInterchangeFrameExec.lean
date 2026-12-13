/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeStageWire
import AdaptiveInterchangeSlotPrep
import AdaptiveInterchangeSlotCore
import AdaptivePacketNative

/-!
# One-frame physical deck execution for the wide-width adaptive interchange

This module builds the physical `BoundedFits` execution for one wide-width
interchange frame matching `NativePacketStep.run` in
`AdaptiveInterchangeWorkDraft.lean`:

1. A composable `FrameStage` algebra on the P192 stack machine (`BoundedFits`),
   supporting sequential composition (`seq`), left-branch execution
   (`onLeftTask`), header parking on stack 1 (`withParkedHeader`), lifting of
   `BoundedTask` (`ofBoundedTask`), and lifting of `prepared_recursive_batch`
   (`ofRecursiveBatch`).
2. An explicit `WideStageData` interface structure capturing the stage-generator
   parameters, header preparation, and the five main-slot sub-stages
   (bank split, source chart preparation, pencil/Hermite predictor & spectral
   repair, pivot core & delivery, and destination chart undo / main-slot
   restore).
3. One fixed `Cmd` body composing header preparation, `prepareInterchangeSlotView`,
   the parked main-slot pipeline, and `prepareInterchangePostMain` (reserve
   recursive calls, fragment/remainder width-1 edge swaps, and native repack),
   together with explicit `calls`, `work`, `cells`, `stack` functions and the
   exact `BoundedFits` theorem matching `NativePacketStep.run`.
-/

namespace AdaptiveTape.InterchangeFrameExec

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open AdaptiveTape.InterchangeSlotPrep

noncomputable section

/-! ## 1. Auxiliary `childPeak` lemmas -/

theorem childPeak_nil {X : Type*} (f : X → ℕ) :
    InterchangeSpace.childPeak f [] = 0 := rfl

theorem childPeak_append {X : Type*} (f : X → ℕ) (xs ys : List X) :
    InterchangeSpace.childPeak f (xs ++ ys) =
      max (InterchangeSpace.childPeak f xs) (InterchangeSpace.childPeak f ys) := by
  induction xs with
  | nil =>
    simp [InterchangeSpace.childPeak]
  | cons x rest ih =>
    change max (f x) (InterchangeSpace.childPeak f (rest ++ ys)) =
      max (max (f x) (InterchangeSpace.childPeak f rest)) (InterchangeSpace.childPeak f ys)
    rw [ih, max_assoc]

/-! ## 2. Physical deck stage algebra (`FrameStage`) -/

/-- One physical deck stage with a single fixed command, an explicit list of
recursive `Packet` calls, and local time/data/return-depth budgets. -/
structure FrameStage (I : Type*) (input output : I → Tree) where
  cmd : Cmd
  calls : I → List Packet
  work : I → ℕ
  cells : I → ℕ
  stack : I → ℕ
  run : ∀ (i : I) (parent : Cmd) (env : Env) (time data depth : Packet → ℕ),
    (∀ q ∈ calls i, ∀ d b, DeckCap b d →
      BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
        (time q) (b + data q) (depth q)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) cmd (pile 0 (input i) deck) (pile 0 (output i) deck)
        (work i + ((calls i).map time).sum)
        (base + (cells i + InterchangeSpace.childPeak data (calls i)))
        (stack i + InterchangeSpace.childPeak depth (calls i))

namespace FrameStage

/-- Rewrite the input tree pointwise with zero additional cost. -/
def castInput {I : Type*} {input input' output : I → Tree}
    (h : ∀ i, input' i = input i) (s : FrameStage I input output) :
    FrameStage I input' output where
  cmd := s.cmd
  calls := s.calls
  work := s.work
  cells := s.cells
  stack := s.stack
  run := fun i parent env time data depth ih deck base room => by
    rw [h i]
    exact s.run i parent env time data depth ih deck base room

/-- Rewrite the output tree pointwise with zero additional cost. -/
def castOutput {I : Type*} {input output output' : I → Tree}
    (h : ∀ i, output i = output' i) (s : FrameStage I input output) :
    FrameStage I input output' where
  cmd := s.cmd
  calls := s.calls
  work := s.work
  cells := s.cells
  stack := s.stack
  run := fun i parent env time data depth ih deck base room => by
    rw [← h i]
    exact s.run i parent env time data depth ih deck base room

/-- Sequential composition of two physical deck stages. Child times add,
while local and child data/return-depth budgets combine via `max`. -/
def seq {I : Type*} {a b c : I → Tree}
    (s₁ : FrameStage I a b) (s₂ : FrameStage I b c) :
    FrameStage I a c where
  cmd := s₁.cmd.join s₂.cmd
  calls := fun i => s₁.calls i ++ s₂.calls i
  work := fun i => s₁.work i + s₂.work i + 2
  cells := fun i => max (s₁.cells i) (s₂.cells i)
  stack := fun i => max (s₁.stack i + 1) (s₂.stack i)
  run := fun i parent env time data depth ih deck base room => by
    have ih₁ : ∀ q ∈ s₁.calls i, ∀ d b, DeckCap b d →
        BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
          (time q) (b + data q) (depth q) :=
      fun q hq => ih q (List.mem_append_left _ hq)
    have ih₂ : ∀ q ∈ s₂.calls i, ∀ d b, DeckCap b d →
        BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
          (time q) (b + data q) (depth q) :=
      fun q hq => ih q (List.mem_append_right _ hq)
    let pData := InterchangeSpace.childPeak data (s₁.calls i ++ s₂.calls i)
    let pDepth := InterchangeSpace.childPeak depth (s₁.calls i ++ s₂.calls i)
    have hDataEq : pData = max (InterchangeSpace.childPeak data (s₁.calls i))
        (InterchangeSpace.childPeak data (s₂.calls i)) :=
      childPeak_append data (s₁.calls i) (s₂.calls i)
    have hDepthEq : pDepth = max (InterchangeSpace.childPeak depth (s₁.calls i))
        (InterchangeSpace.childPeak depth (s₂.calls i)) :=
      childPeak_append depth (s₁.calls i) (s₂.calls i)
    let cap := base + (max (s₁.cells i) (s₂.cells i) + pData)
    let ret := max (s₁.stack i + 1) (s₂.stack i) + pDepth
    have r₁ := (s₁.run i parent env time data depth ih₁ deck base room).mono
      le_rfl
      (show base + (s₁.cells i + InterchangeSpace.childPeak data (s₁.calls i)) ≤ cap by
        dsimp only [cap]
        rw [hDataEq]
        have h1 : s₁.cells i ≤ max (s₁.cells i) (s₂.cells i) := le_max_left _ _
        have h2 : InterchangeSpace.childPeak data (s₁.calls i) ≤
            max (InterchangeSpace.childPeak data (s₁.calls i))
              (InterchangeSpace.childPeak data (s₂.calls i)) := le_max_left _ _
        omega)
      le_rfl
    have r₂ := (s₂.run i parent env time data depth ih₂ deck base room).mono
      le_rfl
      (show base + (s₂.cells i + InterchangeSpace.childPeak data (s₂.calls i)) ≤ cap by
        dsimp only [cap]
        rw [hDataEq]
        have h1 : s₂.cells i ≤ max (s₁.cells i) (s₂.cells i) := le_max_right _ _
        have h2 : InterchangeSpace.childPeak data (s₂.calls i) ≤
            max (InterchangeSpace.childPeak data (s₁.calls i))
              (InterchangeSpace.childPeak data (s₂.calls i)) := le_max_right _ _
        omega)
      (show s₂.stack i + InterchangeSpace.childPeak depth (s₂.calls i) ≤ ret by
        dsimp only [ret]
        rw [hDepthEq]
        have h1 : s₂.stack i ≤ max (s₁.stack i + 1) (s₂.stack i) := le_max_right _ _
        have h2 : InterchangeSpace.childPeak depth (s₂.calls i) ≤
            max (InterchangeSpace.childPeak depth (s₁.calls i))
              (InterchangeSpace.childPeak depth (s₂.calls i)) := le_max_right _ _
        omega)
    have hReserve : s₁.stack i + InterchangeSpace.childPeak depth (s₁.calls i) + 1 ≤ ret := by
      dsimp only [ret]
      rw [hDepthEq]
      have h1 : s₁.stack i + 1 ≤ max (s₁.stack i + 1) (s₂.stack i) := le_max_left _ _
      have h2 : InterchangeSpace.childPeak depth (s₁.calls i) ≤
          max (InterchangeSpace.childPeak depth (s₁.calls i))
            (InterchangeSpace.childPeak depth (s₂.calls i)) := le_max_left _ _
      omega
    exact (r₁.join r₂ hReserve).mono (by
      simp only [List.map_append, List.sum_append]
      omega) le_rfl le_rfl

/-- Lift a call-free `BoundedTask` into a `FrameStage`. -/
def ofBoundedTask {I : Type*} {time space : I → ℕ} {input output : I → Tree}
    (h : BoundedTask time space input output) :
    FrameStage I input output :=
  let cmd := Classical.choose h
  let C := Classical.choose (Classical.choose_spec h)
  have cert := Classical.choose_spec (Classical.choose_spec h)
  { cmd := cmd
    calls := fun _ => []
    work := fun i => C * (time i + 1)
    cells := fun i => C * (space i + 1)
    stack := fun i => C * (space i + 1)
    run := fun i parent env _ _ _ _ deck base room => by
      simpa only [List.map_nil, List.sum_nil, childPeak_nil, Nat.add_zero] using
        cert i (parent :: env) deck base room }

/-- Command that unpacks a root fork, runs `c` on the left component while
keeping the right component parked on stack 0, and repacks the root fork. -/
def onLeftCmd (c : Cmd) : Cmd :=
  splitRoot 0 (fun _ => .pass) (c.join (pack 0))

/-- Lift a call-free `BoundedTask` acting on the left child of a root fork
while leaving the right child untouched. -/
def onLeftTask {I : Type*} {time space : I → ℕ} {a a' b : I → Tree}
    (h : BoundedTask time space a a') :
    FrameStage I (fun i => .fork (a i) (b i)) (fun i => .fork (a' i) (b i)) :=
  let c := Classical.choose h
  let C := Classical.choose (Classical.choose_spec h)
  have cert := Classical.choose_spec (Classical.choose_spec h)
  { cmd := onLeftCmd c
    calls := fun _ => []
    work := fun i => C * (time i + 1) + 7
    cells := fun i => (a i).count + (a' i).count + (b i).count + C * (space i + 1) + 2
    stack := fun i => C * (space i + 1) + 1
    run := fun i parent env _ _ _ _ deck base room => by
      simp only [List.map_nil, List.sum_nil, childPeak_nil, Nat.add_zero]
      let cap := base + ((a i).count + (a' i).count + (b i).count + C * (space i + 1) + 2)
      let ret := C * (space i + 1) + 1
      have parked : DeckCap (base + (b i).count) (pile 0 (b i) deck) :=
        room.pile 0 (b i)
      have inner := (cert i (parent :: env) (pile 0 (b i) deck) (base + (b i).count) parked).mono
        le_rfl
        (show base + (b i).count + C * (space i + 1) ≤ cap by dsimp only [cap]; omega)
        le_rfl
      have hOutCap : DeckCap cap (pile 0 (.fork (a' i) (b i)) deck) :=
        (room.pile 0 (.fork (a' i) (b i))).mono (by
          change base + ((a' i).count + (b i).count + 1) ≤ cap
          dsimp only [cap]
          omega)
      have hInCap : DeckCap cap (pile 0 (.fork (a i) (b i)) deck) :=
        (room.pile 0 (.fork (a i) (b i))).mono (by
          change base + ((a i).count + (b i).count + 1) ≤ cap
          dsimp only [cap]
          omega)
      have packStep : BoundedFits (parent :: env) (pack 0)
          (pile 0 (a' i) (pile 0 (b i) deck)) (pile 0 (.fork (a' i) (b i)) deck)
          1 cap ret :=
        BoundedFits.pack (a' i) (b i) deck 0 (parent :: env) hOutCap
      have bodyStep := inner.join packStep (show C * (space i + 1) + 1 ≤ ret by rfl)
      have fullStep := BoundedFits.pair (c := fun _ => .pass) bodyStep hInCap
        (show 1 ≤ ret by dsimp only [ret]; omega)
      exact fullStep.mono (show C * (time i + 1) + 1 + 2 + 4 ≤ C * (time i + 1) + 7 by omega)
        le_rfl le_rfl }

/-- Command that clones the left component of a root fork onto stack 1 while
preserving the root fork on stack 0. -/
def saveHeaderCmd : Cmd :=
  splitRoot 0 (fun _ => .pass) ((clone 0 1 2).join (pack 0))

/-- Command that moves a parked header from stack 1 back to stack 0 and packs
it as the left component of a root fork. -/
def restoreHeaderCmd : Cmd :=
  (move 1 0 2).join (pack 0)

/-- Park a copy of `header i` on stack 1, execute `inner` on
`.fork (header i) (x i) ↦ y i` over the parked deck, and restore `header i`
to produce `.fork (header i) (y i)` on the original deck. -/
def withParkedHeader {I : Type*} {header x y : I → Tree}
    (inner : FrameStage I (fun i => .fork (header i) (x i)) y) :
    FrameStage I (fun i => .fork (header i) (x i)) (fun i => .fork (header i) (y i)) where
  cmd := saveHeaderCmd.join (inner.cmd.join restoreHeaderCmd)
  calls := inner.calls
  work := fun i => 87 * (header i).count + inner.work i + 14
  cells := fun i =>
    max ((header i).count + (x i).count + 1 + (45 * (header i).count + 7))
      (max ((header i).count + inner.cells i)
        ((header i).count + (y i).count + (42 * (header i).count + 3)))
  stack := fun i =>
    max (45 * (header i).count + 8)
      (max (inner.stack i + 1) (42 * (header i).count + 3))
  run := fun i parent env time data depth ih deck base room => by
    let Γ := parent :: env
    let hTree := header i
    let h := hTree.count
    let savedDeck := pile 1 hTree deck
    let dataPeak := InterchangeSpace.childPeak data (inner.calls i)
    let depthPeak := InterchangeSpace.childPeak depth (inner.calls i)
    let localCap :=
      max (h + (x i).count + 1 + (45 * h + 7))
        (max (h + inner.cells i) (h + (y i).count + (42 * h + 3)))
    let localRet := max (45 * h + 8) (max (inner.stack i + 1) (42 * h + 3))
    let cap := base + (localCap + dataPeak)
    let ret := localRet + depthPeak
    have parked : DeckCap (base + h) savedDeck := room.pile 1 hTree
    have saveRun : Fits Γ saveHeaderCmd
        (pile 0 (.fork hTree (x i)) deck)
        (pile 0 (.fork hTree (x i)) savedDeck) (45 * h + 7) := by
      have copy := fits_clone (i := 0) (j := 1) (u := 2) (by decide) (by decide) (by decide)
        hTree Γ (pile 0 (x i) deck)
      rw [← pile_comm 0 (x i) deck 1 hTree (by decide : (0 : ℕ) ≠ 1)] at copy
      exact fits_pair (copy.join (fits_pack hTree (x i) savedDeck 0 Γ))
    have saveBound : BoundedFits Γ saveHeaderCmd
        (pile 0 (.fork hTree (x i)) deck)
        (pile 0 (.fork hTree (x i)) savedDeck)
        (45 * h + 7) cap (45 * h + 7) :=
      BoundedFits.of_fits saveRun (cap := cap) (depth := 45 * h + 7) (fun j => by
        have hd := room.pile 0 (.fork hTree (x i)) j
        have h1 : h + (x i).count + 1 + (45 * h + 7) ≤ localCap := le_max_left _ _
        change (letters (pile 0 (.fork hTree (x i)) deck) j).length + (45 * h + 7) ≤ cap
        have hFork : (Tree.fork hTree (x i)).count = h + (x i).count + 1 := rfl
        dsimp only [cap]
        omega) le_rfl
    have midBound : BoundedFits Γ inner.cmd
        (pile 0 (.fork hTree (x i)) savedDeck)
        (pile 0 (y i) savedDeck)
        (inner.work i + ((inner.calls i).map time).sum)
        cap (inner.stack i + depthPeak) :=
      (inner.run i parent env time data depth ih savedDeck (base + h) parked).mono
        le_rfl
        (by
          have h2 : h + inner.cells i ≤ localCap :=
            (le_max_left _ _).trans (le_max_right _ _)
          dsimp only [cap]
          omega)
        le_rfl
    have restoreRun : Fits Γ restoreHeaderCmd
        (pile 0 (y i) savedDeck)
        (pile 0 (.fork hTree (y i)) deck) (42 * h + 3) := by
      unfold restoreHeaderCmd
      rw [pile_comm 0 (y i) deck 1 hTree (by decide : (0 : ℕ) ≠ 1)]
      exact (fits_move (i := 1) (j := 0) (u := 2) (by decide) (by decide)
        hTree Γ (pile 0 (y i) deck)).join (fits_pack hTree (y i) deck 0 Γ)
    have restoreBound : BoundedFits Γ restoreHeaderCmd
        (pile 0 (y i) savedDeck)
        (pile 0 (.fork hTree (y i)) deck)
        (42 * h + 3) cap ret :=
      BoundedFits.of_fits restoreRun (cap := cap) (depth := ret) (fun j => by
        have hd := parked.pile 0 (y i) j
        have h3 : h + (y i).count + (42 * h + 3) ≤ localCap :=
          (le_max_right _ _).trans (le_max_right _ _)
        change (letters (pile 0 (y i) savedDeck) j).length + (42 * h + 3) ≤ cap
        dsimp only [cap]
        omega) (by
        have h3 : 42 * h + 3 ≤ localRet :=
          (le_max_right _ _).trans (le_max_right _ _)
        dsimp only [ret]
        omega)
    have hMidRet : inner.stack i + depthPeak + 1 ≤ ret := by
      have h2 : inner.stack i + 1 ≤ localRet :=
        (le_max_left _ _).trans (le_max_right _ _)
      dsimp only [ret]
      omega
    have hSaveRet : 45 * h + 7 + 1 ≤ ret := by
      have h1 : 45 * h + 8 ≤ localRet := le_max_left _ _
      dsimp only [ret]
      omega
    exact (saveBound.join (midBound.join restoreBound hMidRet) hSaveRet).mono
      (by dsimp only [h, hTree]; omega) le_rfl le_rfl

private theorem ofRecursiveBatch_exists {I : Type} {r : Strip.Regime I}
    (source target : I → Tree) (uses : I → List Packet)
    (boundV : I → ℕ)
    (small : r.Small (fun i => InterchangeBatch.headers Packet.description (uses i)))
    (chain : ∀ i, InterchangeBatch.Chain
      (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits))
      Packet.output (source i) (uses i) (target i))
    (hx : ∀ i, ∀ q ∈ uses i, (Strip.stripe q.rows (send ∘ q.bits)).count ≤ boundV i)
    (hy : ∀ i, (target i).count ≤ boundV i) :
    ∃ st : FrameStage I (fun i => .fork (r.header i) (source i)) target,
      st.calls = uses ∧ ∃ fee : I → ℕ, Dom r.scale fee ∧ ∀ i,
        max (st.work i) (max (st.cells i) (st.stack i)) ≤
          fee i + (source i).count + boundV i := by
  obtain ⟨u, hu, prep, K, runBatch⟩ := InterchangeSpace.prepared_recursive_batch (I := I) (r := r)
    Packet.description (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits))
    Packet.output source target uses small chain
  refine ⟨{
    cmd := prep.join (InterchangeBatch.batch (.again 1))
    calls := uses
    work := fun i =>
      let T := K * (u i + 1)
      let H := (InterchangeBatch.headers Packet.description (uses i)).count
      T + (uses i).length + 110 * (H + 1) + 2
    cells := fun i =>
      let T := K * (u i + 1)
      let H := (InterchangeBatch.headers Packet.description (uses i)).count
      let inp := Tree.fork (r.header i) (source i)
      max (inp.count + T) (max (boundV i + 100 * (H + 1)) H)
    stack := fun i =>
      let T := K * (u i + 1)
      let H := (InterchangeBatch.headers Packet.description (uses i)).count
      max (T + 1) (max (100 * (H + 1)) 1)
    run := fun i parent env time data depth ih deck base room => by
      have exec := runBatch i parent env time data depth (boundV i) (hx i) (hy i)
        ih deck base room
      let T := K * (u i + 1)
      let H := (InterchangeBatch.headers Packet.description (uses i)).count
      let inp := Tree.fork (r.header i) (source i)
      let pData := InterchangeSpace.childPeak data (uses i)
      let pDepth := InterchangeSpace.childPeak depth (uses i)
      refine exec.mono (by dsimp only [T, H]; omega) ?_ ?_
      · change base + max (inp.count + T) (max (boundV i + 100 * (H + 1)) (H + pData)) ≤
          base + (max (inp.count + T) (max (boundV i + 100 * (H + 1)) H) + pData)
        apply Nat.add_le_add_left
        apply max_le
        · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
        · apply max_le
          · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
          · exact Nat.add_le_add_right ((le_max_right _ _).trans (le_max_right _ _)) pData
      · change max (T + 1) (max (100 * (H + 1)) (pDepth + 1)) ≤
          max (T + 1) (max (100 * (H + 1)) 1) + pDepth
        apply max_le
        · exact (le_max_left _ _).trans (Nat.le_add_right _ _)
        · apply max_le
          · exact ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_add_right _ _)
          · have h1 : 1 ≤ max (T + 1) (max (100 * (H + 1)) 1) :=
              (le_max_right _ _).trans (le_max_right _ _)
            omega
  }, rfl, (fun i => K*(u i+1) + (r.header i).count +
    111*((InterchangeBatch.headers Packet.description (uses i)).count+1) + 2), ?_, ?_⟩
  · exact (((Dom.const r.scale K).mul (hu.add (Dom.const r.scale 1))).add r.gauge).add
      (((Dom.const r.scale 111).mul (small.extent.add (Dom.const r.scale 1))).add (Dom.const r.scale 2))
  · intro i
    let H := (InterchangeBatch.headers Packet.description (uses i)).count
    have len : (uses i).length ≤ H := by
      change (uses i).length ≤ (Task.forest Packet.description (uses i)).count
      rw [Task.forest_count]
      omega
    change max (K*(u i+1)+(uses i).length+110*(H+1)+2)
      (max (max ((r.header i).count+(source i).count+1+K*(u i+1))
        (max (boundV i+100*(H+1)) H)) (max (K*(u i+1)+1) (max (100*(H+1)) 1))) ≤ _
    simp only [max_le_iff]
    change _ ≤ _ ∧ _
    omega

/-- Lift a prepared recursive batch (`InterchangeSpace.prepared_recursive_batch`)
into a `FrameStage`. -/
def ofRecursiveBatch {I : Type} {r : Strip.Regime I}
    (source target : I → Tree) (uses : I → List Packet)
    (boundV : I → ℕ)
    (small : r.Small (fun i => InterchangeBatch.headers Packet.description (uses i)))
    (chain : ∀ i, InterchangeBatch.Chain
      (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits))
      Packet.output (source i) (uses i) (target i))
    (hx : ∀ i, ∀ q ∈ uses i, (Strip.stripe q.rows (send ∘ q.bits)).count ≤ boundV i)
    (hy : ∀ i, (target i).count ≤ boundV i) :
    FrameStage I (fun i => .fork (r.header i) (source i)) target :=
  Classical.choose (ofRecursiveBatch_exists source target uses boundV small chain hx hy)

theorem ofRecursiveBatch_calls {I : Type} {r : Strip.Regime I}
    (source target : I → Tree) (uses : I → List Packet)
    (boundV : I → ℕ)
    (small : r.Small (fun i => InterchangeBatch.headers Packet.description (uses i)))
    (chain : ∀ i, InterchangeBatch.Chain
      (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits))
      Packet.output (source i) (uses i) (target i))
    (hx : ∀ i, ∀ q ∈ uses i, (Strip.stripe q.rows (send ∘ q.bits)).count ≤ boundV i)
    (hy : ∀ i, (target i).count ≤ boundV i) :
    (ofRecursiveBatch source target uses boundV small chain hx hy).calls = uses :=
  (Classical.choose_spec (ofRecursiveBatch_exists source target uses boundV small chain hx hy)).1

theorem ofRecursiveBatch_cost {I : Type} {r : Strip.Regime I}
    (source target : I → Tree) (uses : I → List Packet) (boundV : I → ℕ)
    (small : r.Small (fun i => InterchangeBatch.headers Packet.description (uses i)))
    (chain : ∀ i, InterchangeBatch.Chain
      (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits))
      Packet.output (source i) (uses i) (target i))
    (hx : ∀ i, ∀ q ∈ uses i, (Strip.stripe q.rows (send ∘ q.bits)).count ≤ boundV i)
    (hy : ∀ i, (target i).count ≤ boundV i) :
    ∃ fee : I → ℕ, Dom r.scale fee ∧ ∀ i,
      let st := ofRecursiveBatch source target uses boundV small chain hx hy
      max (st.work i) (max (st.cells i) (st.stack i)) ≤ fee i + (source i).count + boundV i :=
  (Classical.choose_spec (ofRecursiveBatch_exists source target uses boundV small chain hx hy)).2

end FrameStage

/-! ## 3. Wide-width slot geometry and stage-data interface -/

/-- Slot width inside the active `(reserve + main + reserve)` slot bank. -/
def slotWidth (n fragment reserve main : ℕ) : ℕ :=
  (n - fragment) / (reserve + main + reserve)

open AdaptiveTape.MultiplierWorkDraft in
/-- The parent packet after the pinned main-slot permutation has been applied
to the `m` middle slots of `slotSlice`. -/
def mainRestored (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) : Packet :=
  let main := interchangeArity parameter p.n
  let width := slotWidth p.n fragment reserve main
  let s := interchangeSlotView parameter p fragment reserve fits
  let read := AdaptiveInterchangeSlotRows.mainRead s.child reserve main width rfl
  s.restore (s.child.bits ∘ read) (fun k => s.child.exactWidth (read k))

theorem mainRestored_geometry (parameter : ℕ) (p : Packet) (fragment reserve : ℕ)
    (fits : fragment ≤ p.n) :
    let q := mainRestored parameter p fragment reserve fits
    q.n = p.n ∧ q.P = p.P ∧ q.G = p.G ∧ q.B = p.B :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Explicit stage-data interface for one wide-width adaptive interchange frame.
Part A1 supplies an instance of this structure from the computable stage
generator; `compileWideFrame` below compiles it into one fixed `Cmd` body with
exact `BoundedFits` execution matching `NativePacketStep.run`. -/
structure WideStageData where
  cutoff : ℕ
  parameter : ℕ
  regime : Strip.Regime (WidePacket cutoff)
  header : WidePacket cutoff → InterchangeROMBinary.Header
  layout : ∀ i : WidePacket cutoff,
    header i = (tally i.1.n, Strip.Dims.shape i.1.P,
      Strip.Dims.shape i.1.G, Strip.Dims.shape i.1.B)
  fragment : WidePacket cutoff → ℕ
  reserve : WidePacket cutoff → ℕ
  fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n
  geometry : regime.Has (fun i => (header i, (tally (fragment i), tally (reserve i))))
  /-- Stage-header generation from the incoming packet description. -/
  headerWork : WidePacket cutoff → ℕ
  headerSpace : WidePacket cutoff → ℕ
  prepareHeader : BoundedTask headerWork headerSpace
    (fun i => i.1.description) regime.header
  /-- Intermediate bank states across the main-slot pipeline. -/
  bankInit : WidePacket cutoff → Tree
  afterSourceChart : WidePacket cutoff → Tree
  afterPredictorRepair : WidePacket cutoff → Tree
  afterPivotDelivery : WidePacket cutoff → Tree
  /-- Sub-stage 1: split / pack slotted native packet into the main-slot bank. -/
  bankSplit : FrameStage (WidePacket cutoff)
    (fun i => .fork (regime.header i)
      (AdaptivePacketNative.input
        (slotSlice parameter i.1 (fragment i) (reserve i) (fragmentFits i)).child))
    bankInit
  /-- Sub-stage 2: source chart preparation. -/
  sourceChart : FrameStage (WidePacket cutoff) bankInit afterSourceChart
  /-- Sub-stage 3: pencil / Hermite predictor and spectral repair. -/
  predictorRepair : FrameStage (WidePacket cutoff) afterSourceChart afterPredictorRepair
  /-- Sub-stage 4: pivot core and delivery. -/
  pivotStage : FrameStage (WidePacket cutoff) afterPredictorRepair afterPivotDelivery
  /-- Sub-stage 5: destination chart undo and main-slot restore. -/
  destChartRestore : FrameStage (WidePacket cutoff) afterPivotDelivery
    (fun i => AdaptivePacketNative.payload
      (mainRestored parameter i.1 (fragment i) (reserve i) (fragmentFits i)))
  /-- Chart-rect producer: a production prime and a `Signed`-coefficient
  producer (the `(a, c, q, L, V)` tuple of `AdaptiveNativeSlotClock`'s
  `Coefficients` — spelled out here as the raw product it abbreviates)
  whose `q` is of multiplicative order `shifts = L.length` in `ZMod P`,
  fed from the packet description.  The chart pipeline's own rational
  outputs (`ChartFraction`, predictor values) cannot serve here: chart
  values are rationals whose denominators a `Signed` cannot carry, and
  no pinned chart/predictor definition chooses an element of order
  `shifts` (proved in `AdaptiveNativeChartRectBridge`); hence the order
  conditions are *fields* of the production interface, not theorems of
  the chart pipeline.  The positivity and order fields are exactly
  what `RectStageInput` and `rectStageSource_readback_exact_production`
  need (see `AdaptiveNativeWideChartRectProducer`, where the two
  fit inequalities are the named remaining hypotheses). -/
  rectP : ℕ
  rectPrime : rectP.Prime
  rectCoefficients : WidePacket cutoff →
    (Bool × List Bool) × (Bool × List Bool) × (Bool × List Bool) ×
      List (Bool × List Bool) × List (Bool × List Bool)
  rectCoefficientsWork : WidePacket cutoff → ℕ
  rectCoefficientsSpace : WidePacket cutoff → ℕ
  rectCoefficientsBounded : BoundedTask rectCoefficientsWork rectCoefficientsSpace
    (fun i => i.1.description)
    (fun i => send (rectCoefficients i))
  rectShiftsPositive : ∀ i : WidePacket cutoff,
    0 < (rectCoefficients i).2.2.2.1.length
  rectClocksPositive : ∀ i : WidePacket cutoff,
    0 < (rectCoefficients i).2.2.2.2.length
  rectParams : WidePacket cutoff → AdaptiveTape.InterchangePivotHeader.StageParams
  rectLabelsPositive : ∀ i : WidePacket cutoff,
    0 < (rectParams i).2.2.2.2.2.1.length
  /-- The integer a `Signed` spells (`signedMagnitudeValue`,
  `AdaptiveInterpolationSignedUpdate`, which is not in this module's
  import closure), inlined with its sign convention: the sign bit
  `true` reads negative.  Stated at the raw `Bool × List Bool` level
  so this structure needs no clock-module import. -/
  rectRoot : ∀ i : WidePacket cutoff,
    ((if (rectCoefficients i).2.2.1.1
        then -((Bits.value (rectCoefficients i).2.2.1.2 : ℤ))
        else ((Bits.value (rectCoefficients i).2.2.1.2 : ℕ) : ℤ)) : ZMod rectP) ^
        (rectCoefficients i).2.2.2.1.length = 1
  rectPrimitive : ∀ i : WidePacket cutoff, ∀ j : ℕ,
    0 < j → j < (rectCoefficients i).2.2.2.1.length →
      IsUnit (1 -
        ((if (rectCoefficients i).2.2.1.1
            then -((Bits.value (rectCoefficients i).2.2.1.2 : ℤ))
            else ((Bits.value (rectCoefficients i).2.2.1.2 : ℕ) : ℤ)) : ZMod rectP) ^ j)

/-! ## 4. Compilation to one fixed `Cmd` body and `BoundedFits` certificate -/

/-- Compiled wide-width interchange frame matching the `NativePacketStep.run`
contract in `AdaptiveInterchangeWorkDraft.lean`. -/
structure CompiledWideFrame (cutoff : ℕ) where
  body : Cmd
  calls : Packet → List Packet
  work : Packet → ℕ
  cells : Packet → ℕ
  stack : Packet → ℕ
  run : ∀ p, cutoff < p.n → ∀ parent env (time data depth : Packet → ℕ),
    (∀ q ∈ calls p, ∀ d b, DeckCap b d →
      BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
        (time q) (b + data q) (depth q)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (parent :: env) body (pile 0 (AdaptivePacketNative.input p) deck)
        (pile 0 (AdaptivePacketNative.output p) deck) (work p + ((calls p).map time).sum)
        (base + (cells p + InterchangeSpace.childPeak data (calls p)))
        (stack p + InterchangeSpace.childPeak depth (calls p))

/-- Lift `prepareInterchangeSlotView` to a `FrameStage`. -/
def slotViewStage (S : WideStageData) :
    FrameStage (WidePacket S.cutoff)
      (fun i => .fork (S.regime.header i) (AdaptivePacketNative.payload i.1))
      (fun i => .fork (S.regime.header i)
        (AdaptivePacketNative.input
          (slotSlice S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i)).child)) :=
  let prep := prepareInterchangeSlotView S.parameter (fun i => i.1) S.header
    S.fragment S.reserve S.fragmentFits S.geometry S.layout
  FrameStage.ofBoundedTask (Classical.choose_spec prep).2

namespace FrameStage

/-- One majorant for the three independent local resource counters. -/
def localCost {I : Type*} {a b : I → Tree} (s : FrameStage I a b) (i : I) : ℕ :=
  max (s.work i) (max (s.cells i) (s.stack i))

theorem seq_localCost {I : Type*} {a b c : I → Tree}
    (s : FrameStage I a b) (t : FrameStage I b c) (i : I) :
    (s.seq t).localCost i ≤ s.localCost i + t.localCost i + 2 := by
  unfold seq localCost
  simp only [max_le_iff]
  omega

theorem withParkedHeader_localCost {I : Type*} {h a b : I → Tree}
    (s : FrameStage I (fun i => .fork (h i) (a i)) b) (i : I) :
    (withParkedHeader s).localCost i ≤
      s.localCost i + 87*(h i).count + (a i).count + (b i).count + 14 := by
  unfold withParkedHeader localCost
  simp only [max_le_iff]
  omega

theorem ofBoundedTask_localCost {I : Type*} {t u : I → ℕ} {a b : I → Tree}
    (run : BoundedTask t u a b) :
    ∃ C : ℕ, ∀ i, (ofBoundedTask run).localCost i ≤ C * (t i + u i + 1) := by
  refine ⟨Classical.choose (Classical.choose_spec run), fun i => ?_⟩
  unfold localCost ofBoundedTask
  simp only [max_le_iff]
  exact ⟨Nat.mul_le_mul_left _ (by omega), Nat.mul_le_mul_left _ (by omega),
    Nat.mul_le_mul_left _ (by omega)⟩

theorem onLeftTask_localCost {I : Type*} {t u : I → ℕ} {a a' b : I → Tree}
    (run : BoundedTask t u a a') :
    ∃ C : ℕ, ∀ i, (onLeftTask (b := b) run).localCost i ≤
        C * (t i + u i + 1) + (a i).count + (a' i).count + (b i).count + 7 := by
  let C := Classical.choose (Classical.choose_spec run)
  refine ⟨C, fun i => ?_⟩
  have ht := Nat.mul_le_mul_left C (show t i+1 ≤ t i+u i+1 by omega)
  have hu := Nat.mul_le_mul_left C (show u i+1 ≤ t i+u i+1 by omega)
  change max (C*(t i+1)+7) (max ((a i).count+(a' i).count+(b i).count+C*(u i+1)+2)
    (C*(u i+1)+1)) ≤ _
  simp only [max_le_iff]
  omega

end FrameStage

theorem slotViewStage_localCost (S : WideStageData) :
    ∃ setup : WidePacket S.cutoff → ℕ, Dom S.regime.scale setup ∧
      ∃ C : ℕ, ∀ i, (slotViewStage S).localCost i ≤
        C * (setup i + (AdaptivePacketNative.payload i.1).count + 1) := by
  let prep := prepareInterchangeSlotView S.parameter (fun i => i.1) S.header
    S.fragment S.reserve S.fragmentFits S.geometry S.layout
  let setup := Classical.choose prep
  have cert := Classical.choose_spec prep
  obtain ⟨C, h⟩ := FrameStage.ofBoundedTask_localCost cert.2
  refine ⟨setup, cert.1, 2*C, fun i => ?_⟩
  have hh := h i
  let R := setup i + (AdaptivePacketNative.payload i.1).count
  change (slotViewStage S).localCost i ≤ C*(R+R+1) at hh
  change _ ≤ (2*C)*(R+1)
  refine hh.trans ?_
  rw [Nat.mul_comm 2 C, Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The exact reserve-call list emitted by `prepareInterchangePostMain` on
`mainRestored`. -/
def reserveCalls (S : WideStageData) (i : WidePacket S.cutoff) : List Packet :=
  let main := interchangeArity S.parameter i.1.n
  let width := slotWidth i.1.n (S.fragment i) (S.reserve i) main
  let restored := mainRestored S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i)
  let fit : S.fragment i + (S.reserve i + main + S.reserve i) * width ≤ restored.n := by
    change S.fragment i + (S.reserve i + main + S.reserve i) *
      ((i.1.n - S.fragment i) / (S.reserve i + main + S.reserve i)) ≤ i.1.n
    have hdiv := Nat.div_mul_le_self (i.1.n - S.fragment i) (S.reserve i + main + S.reserve i)
    have hfit := S.fragmentFits i
    rw [Nat.mul_comm] at hdiv
    omega
  let cuts := AdaptivePacketSlice.Cut.reserveCuts (S.fragment i) (S.reserve i) main width fit
  ((AdaptivePacketSlice.Cut.schedule restored cuts).1).map AdaptivePacketSlice.Slice.child

def postMainEdgeCount (S : WideStageData) (i : WidePacket S.cutoff) : ℕ :=
  S.fragment i + (i.1.n - (S.fragment i + (S.reserve i + interchangeArity S.parameter i.1.n + S.reserve i) *
    slotWidth i.1.n (S.fragment i) (S.reserve i) (interchangeArity S.parameter i.1.n)))

private theorem postMainStage_exists (S : WideStageData) :
    ∃ st : FrameStage (WidePacket S.cutoff)
      (fun i => .fork (S.regime.header i)
        (AdaptivePacketNative.payload
          (mainRestored S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i))))
      (fun i => AdaptivePacketNative.output i.1),
      st.calls = reserveCalls S ∧
      ∃ u v : WidePacket S.cutoff → ℕ, Dom S.regime.scale u ∧ Dom S.regime.scale v ∧
      ∃ A B K L F : ℕ, ∀ i,
        let V := AdaptivePacketDirect.volume i.1 + 1
        let h := (S.regime.header i).count
        ∃ H J : ℕ,
          (∀ C : ℕ, (∀ (q : Packet) (cs : List (AdaptivePacketSlice.Cut q.n)),
            ∀ s ∈ (AdaptivePacketSlice.Cut.schedule q cs).1, s.child.description.count + 1 ≤ C * (AdaptivePacketDirect.volume q+1)) →
            H ≤ (2*S.reserve i) * (C*V) + 1 ∧
            J ≤ postMainEdgeCount S i * (C*V) + 1) ∧
          max (st.work i) (max (st.cells i) (st.stack i)) =
            A*(h+V) + B*V + 90*(h+1) + (K*(u i+1)+2*S.reserve i+110*(H+1)+2) +
              (L*(v i+1)+(postMainEdgeCount S i+1)*(F*V)+110*(J+1)+2) + 2*V + 20 := by
  let restored (i : WidePacket S.cutoff) : Packet :=
    mainRestored S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i)
  obtain ⟨hExact, C, hLedger, u, v, hud, hvd, cmd, A, B, K, L, F, runPost⟩ :=
    prepareInterchangePostMain S.parameter restored S.header
      S.fragment S.reserve S.fragmentFits S.geometry S.layout
  let main (i : WidePacket S.cutoff) := interchangeArity S.parameter (restored i).n
  let width (i : WidePacket S.cutoff) := slotWidth (restored i).n (S.fragment i) (S.reserve i) (main i)
  let fit (i : WidePacket S.cutoff) :
      S.fragment i + (S.reserve i + main i + S.reserve i) * width i ≤ (restored i).n := by
    change S.fragment i + (S.reserve i + main i + S.reserve i) *
      ((i.1.n - S.fragment i) / (S.reserve i + main i + S.reserve i)) ≤ i.1.n
    have hdiv := Nat.div_mul_le_self (i.1.n - S.fragment i) (S.reserve i + main i + S.reserve i)
    have hfit := S.fragmentFits i
    rw [Nat.mul_comm] at hdiv
    omega
  let cuts (i : WidePacket S.cutoff) :=
    AdaptivePacketSlice.Cut.reserveCuts (S.fragment i) (S.reserve i) (main i) (width i) (fit i)
  let uses (i : WidePacket S.cutoff) := (AdaptivePacketSlice.Cut.schedule (restored i) (cuts i)).1
  let after (i : WidePacket S.cutoff) := (AdaptivePacketSlice.Cut.schedule (restored i) (cuts i)).2
  let tail (i : WidePacket S.cutoff) :=
    S.fragment i + (S.reserve i + main i + S.reserve i) * width i
  let order (i : WidePacket S.cutoff) : S.fragment i ≤ tail i := Nat.le_add_right _ _
  let inside (i : WidePacket S.cutoff) : tail i ≤ (after i).n :=
    (fit i).trans_eq (AdaptivePacketSlice.Cut.schedule_result_geometry (restored i) (cuts i)).1.symm
  let edges (i : WidePacket S.cutoff) := AdaptivePacketSlice.Cut.edgeCuts (order i) (inside i)
  let edgeUses (i : WidePacket S.cutoff) := (AdaptivePacketSlice.Cut.schedule (after i) (edges i)).1
  let ordinary (i : WidePacket S.cutoff) : ℕ :=
    let H := (InterchangeBatch.headers (fun s : AdaptivePacketSlice.Slice => s.child.description) (uses i)).count
    let J := (InterchangeBatch.headers (fun s : AdaptivePacketSlice.Slice => s.child.description) (edgeUses i)).count
    let V := 2 * (AdaptivePacketDirect.volume (restored i) + 1)
    let h := (S.regime.header i).count
    let front := A * (h + AdaptivePacketDirect.volume (restored i) + 1)
    let back := B * (AdaptivePacketDirect.volume (restored i) + 1)
    let res := K * (u i + 1) + 2 * S.reserve i + 110 * (H + 1) + 2
    let edge := L * (v i + 1) + (S.fragment i + ((restored i).n - tail i) + 1) *
      (F * (AdaptivePacketDirect.volume (restored i) + 1)) + 110 * (J + 1) + 2
    front + back + 90 * (h + 1) + res + edge + V + 20
  refine ⟨{
    cmd := cmd
    calls := reserveCalls S
    work := ordinary
    cells := ordinary
    stack := ordinary
    run := fun i parent env time data depth ih deck base room => by
      have hOut : AdaptivePacketNative.payload
          (AdaptivePacketSlice.Cut.schedule (after i) (edges i)).2 =
          AdaptivePacketNative.output i.1 := by
        apply hExact i i.1 (mainRestored_geometry S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i))
        exact (interchangeSlotView_main S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i)).2.2
      have hChild : ∀ s ∈ uses i, ∀ d b, DeckCap b d →
          BoundedFits (parent :: env) parent (pile 0 s.child.input d) (pile 0 s.child.output d)
            (time s.child) (b + data s.child) (depth s.child) :=
        fun s hs => ih s.child (List.mem_map.mpr ⟨s, hs, rfl⟩)
      have exec := runPost i parent env time data depth hChild deck base room
      have hMapTime : ((uses i).map (time ∘ AdaptivePacketSlice.Slice.child)).sum =
          ((reserveCalls S i).map time).sum := by
        change ((uses i).map (time ∘ AdaptivePacketSlice.Slice.child)).sum =
          (((uses i).map AdaptivePacketSlice.Slice.child).map time).sum
        rw [List.map_map]
      have hPeakData : InterchangeSpace.childPeak (data ∘ AdaptivePacketSlice.Slice.child) (uses i) =
          InterchangeSpace.childPeak data (reserveCalls S i) := by
        change InterchangeSpace.childPeak (data ∘ AdaptivePacketSlice.Slice.child) (uses i) =
          InterchangeSpace.childPeak data ((uses i).map AdaptivePacketSlice.Slice.child)
        simp only [InterchangeSpace.childPeak, List.foldr_map, Function.comp_def]
      have hPeakDepth : InterchangeSpace.childPeak (depth ∘ AdaptivePacketSlice.Slice.child) (uses i) =
          InterchangeSpace.childPeak depth (reserveCalls S i) := by
        change InterchangeSpace.childPeak (depth ∘ AdaptivePacketSlice.Slice.child) (uses i) =
          InterchangeSpace.childPeak depth ((uses i).map AdaptivePacketSlice.Slice.child)
        simp only [InterchangeSpace.childPeak, List.foldr_map, Function.comp_def]
      change BoundedFits (parent :: env) cmd
        (pile 0 (.fork (S.regime.header i) (AdaptivePacketNative.payload (restored i))) deck)
        (pile 0 (AdaptivePacketNative.payload (AdaptivePacketSlice.Cut.schedule (after i) (edges i)).2) deck)
        (ordinary i + ((uses i).map (time ∘ AdaptivePacketSlice.Slice.child)).sum)
        (base + (ordinary i + InterchangeSpace.childPeak (data ∘ AdaptivePacketSlice.Slice.child) (uses i)))
        (ordinary i + InterchangeSpace.childPeak (depth ∘ AdaptivePacketSlice.Slice.child) (uses i)) at exec
      rw [hOut, hMapTime, hPeakData, hPeakDepth] at exec
      exact exec
  }, rfl, u, v, hud, hvd, A, B, K, L, F, ?_⟩
  intro i V h
  refine ⟨(InterchangeBatch.headers (fun s => s.child.description) (uses i)).count,
    (InterchangeBatch.headers (fun s => s.child.description) (edgeUses i)).count, ?_, ?_⟩
  · intro C hC
    have forest (ls : List AdaptivePacketSlice.Slice) (cap : ℕ)
        (hb : ∀ s ∈ ls, s.child.description.count+1 ≤ cap) :
        (Task.forest (fun s => s.child.description) ls).count ≤ ls.length*cap+1 := by
      induction ls with
      | nil => simp [Tree.count]
      | cons s ss ih =>
        have a := hb s (by simp)
        have b := ih (fun s hs => hb s (List.mem_cons_of_mem _ hs))
        simp only [Task.forest_cons, Tree.count, List.length_cons, Nat.succ_mul]
        omega
    have kr := forest (uses i) (C*V) (hC (restored i) (cuts i))
    have eVol : AdaptivePacketDirect.volume (after i) = AdaptivePacketDirect.volume i.1 :=
      AdaptivePacketSlice.Cut.schedule_result_volume (restored i) (cuts i)
    have ke := forest (edgeUses i) (C*V) (fun s hs => by
      have p := hC (after i) (edges i) s hs
      rw [eVol] at p
      exact p)
    have ln : (uses i).length = 2*S.reserve i := (hLedger i).1
    have leq : (edgeUses i).length = postMainEdgeCount S i := by
      have sz := congrArg List.length ((Classical.choose_spec AdaptivePacketSlice.Cut.schedule_resources)
        (after i) (edges i)).1
      simp only [List.length_map] at sz
      have n : (after i).n = i.1.n := (AdaptivePacketSlice.Cut.schedule_result_geometry (restored i) (cuts i)).1
      exact sz.trans ((AdaptivePacketSlice.Cut.edgeCuts_length (order i) (inside i)).trans
        (congrArg (fun x => S.fragment i + (x-tail i)) n))
    rw [ln] at kr
    rw [leq] at ke
    exact ⟨kr, ke⟩
  · unfold ordinary
    simp only [max_self]
    -- Both expressions differ only by reassociation of the fixed additions.
    have n : (restored i).n = i.1.n := rfl
    have v : AdaptivePacketDirect.volume (restored i) = AdaptivePacketDirect.volume i.1 := rfl
    dsimp only [postMainEdgeCount, V, h, tail, width, main]
    rw [n, v]
    simp only [Nat.add_assoc]

/-- Lift `prepareInterchangePostMain` (reserve recursive calls, fragment and
remainder edge swaps, and native repack) to a `FrameStage` ending at
`AdaptivePacketNative.output`. -/
def postMainStage (S : WideStageData) :
    FrameStage (WidePacket S.cutoff)
      (fun i => .fork (S.regime.header i)
        (AdaptivePacketNative.payload
          (mainRestored S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i))))
      (fun i => AdaptivePacketNative.output i.1) :=
  Classical.choose (postMainStage_exists S)

theorem postMainStage_calls (S : WideStageData) :
    (postMainStage S).calls = reserveCalls S :=
  (Classical.choose_spec (postMainStage_exists S)).1

/-- Ordinary cost of the actual post-main command, before the geometry-specific
bounds on reserve length and direct edge count are applied. -/
theorem postMainStage_cost (S : WideStageData) :
    ∃ u v : WidePacket S.cutoff → ℕ, Dom S.regime.scale u ∧ Dom S.regime.scale v ∧
      ∃ C : ℕ, ∀ i,
        max ((postMainStage S).work i) (max ((postMainStage S).cells i) ((postMainStage S).stack i)) ≤
          C * (u i + v i + (S.regime.header i).count +
            (2*S.reserve i + postMainEdgeCount S i + 1)*(AdaptivePacketDirect.volume i.1+1) + 1) := by
  obtain ⟨u,v,hu,hv,A,B,K,L,F,cert⟩ := (Classical.choose_spec (postMainStage_exists S)).2
  obtain ⟨D,hd⟩ := AdaptivePacketSlice.Cut.schedule_resources
  let C := A+B+K+L+F+112*D+600
  refine ⟨u,v,hu,hv,C,fun i => ?_⟩
  obtain ⟨H,J,forest,e⟩ := cert i
  have ⟨hH,hJ⟩ := forest D (fun q cs s hs =>
    (Nat.add_le_add_right (Nat.le_add_left _ _) 1).trans
      ((hd q cs).2 s.child (List.mem_map_of_mem hs)))
  let h := (S.regime.header i).count
  let r := 2*S.reserve i
  let b := postMainEdgeCount S i
  let V := AdaptivePacketDirect.volume i.1+1
  let Q := (r+b+1)*V
  change H ≤ r*(D*V)+1 at hH
  change J ≤ b*(D*V)+1 at hJ
  have er : r*(D*V) = D*(r*V) := by ac_rfl
  have eb : b*(D*V) = D*(b*V) := by ac_rfl
  rw [er] at hH
  rw [eb] at hJ
  have hj : H+J ≤ D*Q+2 := by
    have z := Nat.add_le_add hH hJ
    change H+J ≤ D*((r+b+1)*V)+2
    rw [Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_add, Nat.mul_add]
    omega
  have vpos : 0 < V := Nat.succ_pos _
  have vQ : V ≤ Q := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have rQ : r ≤ Q := (Nat.le_add_right r (b+1)).trans (Nat.le_mul_of_pos_right _ vpos)
  have eQ : (b+1)*V ≤ Q := Nat.mul_le_mul_right _ (by omega)
  let T := u i+v i+h+Q+1
  have h₁ : h+V ≤ T := by dsimp only [T]; omega
  have h₂ : u i+1 ≤ T := by dsimp only [T]; omega
  have h₃ : v i+1 ≤ T := by dsimp only [T]; omega
  have h₄ : (b+1)*(F*V) ≤ F*T := by
    rw [Nat.mul_left_comm]
    exact Nat.mul_le_mul_left _ (eQ.trans (by dsimp only [T]; omega))
  have h₅ : 110*(H+1)+110*(J+1) ≤ (112*D)*T+440 := by
    have eq : 110*(H+1)+110*(J+1) = 110*(H+J)+220 := by omega
    rw [eq]
    have e₁ := Nat.mul_le_mul_left 110 hj
    have e₂ : 110*(D*Q) ≤ (112*D)*T := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right D (by decide)) (by dsimp only [T]; omega)
    rw [Nat.mul_add] at e₁
    omega
  -- Each fixed arithmetic and packing term is covered by the same allowance.
  change max _ _ ≤ C*T
  unfold postMainStage
  rw [e]
  change A*(h+V)+B*V+90*(h+1)+(K*(u i+1)+r+110*(H+1)+2)+
      (L*(v i+1)+(b+1)*(F*V)+110*(J+1)+2)+2*V+20 ≤ C*T
  have a := Nat.mul_le_mul_left A h₁
  have bb := Nat.mul_le_mul_left B (show V ≤ T by dsimp only [T]; omega)
  have k := Nat.mul_le_mul_left K h₂
  have l := Nat.mul_le_mul_left L h₃
  have ct : 1 ≤ T := Nat.succ_pos _
  have err : 90*(h+1)+r+2*V+464 ≤ 600*T := by dsimp only [T] at *; omega
  have ec : C*T = A*T+B*T+K*T+L*T+F*T+(112*D)*T+600*T := by unfold C; ring
  rw [ec]
  omega

/-- The complete main-slot pipeline composed sequentially:
`bankSplit → sourceChart → predictorRepair → pivotStage → destChartRestore`. -/
def mainSlotStage (S : WideStageData) :
    FrameStage (WidePacket S.cutoff)
      (fun i => .fork (S.regime.header i)
        (AdaptivePacketNative.input
          (slotSlice S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i)).child))
      (fun i => AdaptivePacketNative.payload
        (mainRestored S.parameter i.1 (S.fragment i) (S.reserve i) (S.fragmentFits i))) :=
  S.bankSplit.seq
    (S.sourceChart.seq
      (S.predictorRepair.seq
        (S.pivotStage.seq S.destChartRestore)))

/-- The complete wide-width frame as a single `FrameStage` on `WidePacket S.cutoff`:
1. Header generation (`onLeftTask S.prepareHeader`),
2. Slot view split (`slotViewStage S`),
3. Parked main-slot pipeline (`withParkedHeader (mainSlotStage S)`),
4. Post-main reserve/fragment/remainder calls and final native restore (`postMainStage S`). -/
def fullWideStage (S : WideStageData) :
    FrameStage (WidePacket S.cutoff)
      (fun i => AdaptivePacketNative.input i.1)
      (fun i => AdaptivePacketNative.output i.1) :=
  let stage1 := FrameStage.onLeftTask (b := fun i : WidePacket S.cutoff => AdaptivePacketNative.payload i.1)
    S.prepareHeader
  let stage2 := slotViewStage S
  let stage3 := FrameStage.withParkedHeader (mainSlotStage S)
  let stage4 := postMainStage S
  (stage1.seq (stage2.seq (stage3.seq stage4))).castInput (fun _ => rfl)

/-- Compile `WideStageData` into one fixed `Cmd` body with explicit `calls`,
`work`, `cells`, `stack` functions and the exact `BoundedFits` theorem matching
`NativePacketStep.run`. -/
def compileWideFrame (S : WideStageData) : CompiledWideFrame S.cutoff :=
  let full := fullWideStage S
  { body := full.cmd
    calls := fun p => if h : S.cutoff < p.n then full.calls ⟨p, h⟩ else []
    work := fun p => if h : S.cutoff < p.n then full.work ⟨p, h⟩ else 0
    cells := fun p => if h : S.cutoff < p.n then full.cells ⟨p, h⟩ else 0
    stack := fun p => if h : S.cutoff < p.n then full.stack ⟨p, h⟩ else 0
    run := fun p hp parent env time data depth ih deck base room => by
      simp only [hp, ↓reduceDIte] at ih ⊢
      exact full.run ⟨p, hp⟩ parent env time data depth ih deck base room }

/-- Resource accounting for the actual compiled sequence, separating header,
slot view, main-slot, and post-main work. -/
theorem compileWideFrame_localCost (S : WideStageData) (i : WidePacket S.cutoff) :
    let st₁ := FrameStage.onLeftTask (b := fun j : WidePacket S.cutoff => AdaptivePacketNative.payload j.1)
      S.prepareHeader
    let st₂ := slotViewStage S
    let st₃ := FrameStage.withParkedHeader (mainSlotStage S)
    let st₄ := postMainStage S
    let F := compileWideFrame S
    max (F.work i.1) (max (F.cells i.1) (F.stack i.1)) ≤
      st₁.localCost i + st₂.localCost i + st₃.localCost i + st₄.localCost i + 6 := by
  intro st₁ st₂ st₃ st₄ F
  have h₁ := FrameStage.seq_localCost st₁ (st₂.seq (st₃.seq st₄)) i
  have h₂ := FrameStage.seq_localCost st₂ (st₃.seq st₄) i
  have h₃ := FrameStage.seq_localCost st₃ st₄ i
  have e : max (F.work i.1) (max (F.cells i.1) (F.stack i.1)) =
      (st₁.seq (st₂.seq (st₃.seq st₄))).localCost i := by
    simp only [F, compileWideFrame, i.property, ↓reduceDIte, fullWideStage,
      FrameStage.localCost, FrameStage.castInput, st₁, st₂, st₃, st₄]
  rw [e]
  omega

/-! ## 5. Explicit call-list decomposition and strict width descent -/

/-- Exact decomposition of the emitted recursive call list of `compileWideFrame S`
into the five main-slot sub-stage lists plus the `2 * reserve` reserve calls. -/
theorem compileWideFrame_calls_eq (S : WideStageData) (p : Packet) (hp : S.cutoff < p.n) :
    (compileWideFrame S).calls p =
      S.bankSplit.calls ⟨p, hp⟩ ++
        (S.sourceChart.calls ⟨p, hp⟩ ++
          (S.predictorRepair.calls ⟨p, hp⟩ ++
            (S.pivotStage.calls ⟨p, hp⟩ ++
              S.destChartRestore.calls ⟨p, hp⟩))) ++
        reserveCalls S ⟨p, hp⟩ := by
  simp only [compileWideFrame, hp, ↓reduceDIte, fullWideStage, mainSlotStage, slotViewStage,
    postMainStage_calls, FrameStage.castInput, FrameStage.seq, FrameStage.onLeftTask,
    FrameStage.ofBoundedTask, FrameStage.withParkedHeader, List.nil_append]

/-- Every reserve call has width `slotWidth` and there are exactly `2 * reserve` of them. -/
theorem reserveCalls_length_width (S : WideStageData) (i : WidePacket S.cutoff) :
    (reserveCalls S i).length = 2 * S.reserve i ∧
      ∀ q ∈ reserveCalls S i,
        q.n = slotWidth i.1.n (S.fragment i) (S.reserve i) (interchangeArity S.parameter i.1.n) := by
  let restored (j : WidePacket S.cutoff) : Packet :=
    mainRestored S.parameter j.1 (S.fragment j) (S.reserve j) (S.fragmentFits j)
  have post := prepareInterchangePostMain S.parameter restored
    S.header S.fragment S.reserve S.fragmentFits S.geometry S.layout
  obtain ⟨_, hLedger, _⟩ := post.2
  obtain ⟨hLen, hEach⟩ := hLedger i
  refine ⟨?_, ?_⟩
  · change ((AdaptivePacketSlice.Cut.schedule (restored i) _).1.map AdaptivePacketSlice.Slice.child).length = _
    rw [List.length_map]
    exact hLen
  · intro q hq
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
    exact (hEach s hs).1

/-- Strict width decrease for every reserve call whenever `0 < p.n`. -/
theorem reserveCalls_smaller (S : WideStageData) (i : WidePacket S.cutoff)
    (hPos : 0 < i.1.n) :
    ∀ q ∈ reserveCalls S i, q.n < i.1.n := by
  intro q hq
  rw [(reserveCalls_length_width S i).2 q hq]
  unfold slotWidth
  have hMain : 2 ≤ interchangeArity S.parameter i.1.n := by
    unfold interchangeArity
    have hPow : 1 ≤ 2 ^ interchangeExponent S.parameter i.1.n :=
      Nat.one_le_pow _ 2 (by decide)
    omega
  have hDen : 2 ≤ S.reserve i + interchangeArity S.parameter i.1.n + S.reserve i := by omega
  have hNum : i.1.n - S.fragment i ≤ i.1.n := Nat.sub_le _ _
  have hLt : (i.1.n - S.fragment i) / (S.reserve i + interchangeArity S.parameter i.1.n + S.reserve i) < i.1.n := by
    by_cases hZero : i.1.n - S.fragment i = 0
    · rw [hZero, Nat.zero_div]
      exact hPos
    · exact (Nat.div_lt_self (Nat.pos_of_ne_zero hZero) hDen).trans_le hNum
  exact hLt

/-- Strict width decrease (`NativePacketStep.smaller`) for the entire compiled
wide frame, given strict width decrease of the five main-slot sub-stages. -/
theorem compileWideFrame_smaller (S : WideStageData)
    (hBank : ∀ i : WidePacket S.cutoff, ∀ q ∈ S.bankSplit.calls i, q.n < i.1.n)
    (hSource : ∀ i : WidePacket S.cutoff, ∀ q ∈ S.sourceChart.calls i, q.n < i.1.n)
    (hPred : ∀ i : WidePacket S.cutoff, ∀ q ∈ S.predictorRepair.calls i, q.n < i.1.n)
    (hPivot : ∀ i : WidePacket S.cutoff, ∀ q ∈ S.pivotStage.calls i, q.n < i.1.n)
    (hDest : ∀ i : WidePacket S.cutoff, ∀ q ∈ S.destChartRestore.calls i, q.n < i.1.n) :
    ∀ p, S.cutoff < p.n → ∀ q ∈ (compileWideFrame S).calls p, q.n < p.n := by
  intro p hp q hq
  rw [compileWideFrame_calls_eq S p hp] at hq
  simp only [List.mem_append] at hq
  rcases hq with (h1 | h2 | h3 | h4 | h5) | hRes
  · exact hBank ⟨p, hp⟩ q h1
  · exact hSource ⟨p, hp⟩ q h2
  · exact hPred ⟨p, hp⟩ q h3
  · exact hPivot ⟨p, hp⟩ q h4
  · exact hDest ⟨p, hp⟩ q h5
  · exact reserveCalls_smaller S ⟨p, hp⟩ (Nat.zero_lt_of_lt hp) q hRes

/-- Every reserve call's packet volume is bounded by a uniform constant multiple
of the parent packet volume. -/
theorem reserveCalls_volume (S : WideStageData) :
    ∃ C : ℕ, ∀ (i : WidePacket S.cutoff), ∀ q ∈ reserveCalls S i,
      AdaptivePacketDirect.volume q + 1 ≤ C * (AdaptivePacketDirect.volume i.1 + 1) := by
  let restored (j : WidePacket S.cutoff) : Packet :=
    mainRestored S.parameter j.1 (S.fragment j) (S.reserve j) (S.fragmentFits j)
  have post := prepareInterchangePostMain S.parameter restored
    S.header S.fragment S.reserve S.fragmentFits S.geometry S.layout
  obtain ⟨C, hLedger, _⟩ := post.2
  refine ⟨C, fun i q hq => ?_⟩
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
  exact ((hLedger i).2 s hs).2

private abbrev packetVolume := AdaptivePacketDirect.volume

structure PacketFrames where
  body : Cmd
  calls : Packet → List Packet
  time : Packet → ℕ
  data : Packet → ℕ
  depth : Packet → ℕ
  smaller : ∀ p q, q ∈ calls p → q.n < p.n
  step : ∀ p env,
    (∀ q ∈ calls p, ∀ deck base, DeckCap base deck →
      BoundedFits (body :: env) body (pile 0 q.input deck) (pile 0 q.output deck)
        (time q) (base + data q) (depth q)) →
    ∀ deck base, DeckCap base deck →
      BoundedFits (body :: env) body (pile 0 p.input deck) (pile 0 p.output deck)
        (time p) (base + data p) (depth p)

/-- Attach the literal width switch to a recursive body. The caller supplies
the large-width frame step under the combined body's return environment.
Only the calls made by that branch enter the recursion ledger. -/
theorem PacketFrames.withCutoff (K : ℕ) :
    ∃ (wrap : Cmd → Cmd) (overhead : Packet → ℕ),
      (∃ C : ℕ, ∀ p, overhead p ≤ C*(packetVolume p+1)) ∧
      ∀ (grow : Cmd) (calls : Packet → List Packet) (time data depth : Packet → ℕ),
        let issued p := if K < p.n then calls p else []
        let clock p := overhead p + (if K < p.n then time p else 0)
        let cells p := overhead p + (if K < p.n then data p else 0)
        let stack p := overhead p + (if K < p.n then depth p else 0)
        (∀ p, K < p.n → ∀ q ∈ calls p, q.n < p.n) →
        (∀ p, K < p.n → ∀ env,
          (∀ q ∈ calls p, ∀ deck base, DeckCap base deck →
            BoundedFits (wrap grow :: env) (wrap grow) (pile 0 q.input deck)
              (pile 0 q.output deck) (clock q) (base+cells q) (stack q)) →
          ∀ deck base, DeckCap base deck →
            BoundedFits (wrap grow :: env) grow (pile 0 p.input deck)
              (pile 0 p.output deck) (time p) (base+data p) (depth p)) →
        ∃ f : PacketFrames, f.body = wrap grow ∧ f.calls = issued ∧
          f.time = clock ∧ f.data = cells ∧ f.depth = stack := by
  obtain ⟨tag,leaf,A,B,run⟩ := AdaptivePacketDirect.cutoffBranches K
  refine ⟨AdaptivePacketDirect.dispatch tag leaf,
    AdaptivePacketDirect.cutoffBudget A B, ⟨A+B+14, ?_⟩, ?_⟩
  · intro p
    change A*(packetVolume p+1) + B*(packetVolume p+1) +
      4*(packetVolume p+1) + 10 ≤ _
    simp only [Nat.add_mul]
    omega
  · intro grow calls time data depth issued clock cells stack smaller large
    let wrap := AdaptivePacketDirect.dispatch tag leaf
    refine ⟨{
      body := wrap grow
      calls := issued
      time := clock
      data := cells
      depth := stack
      smaller := ?_
      step := ?_
    }, rfl, rfl, rfl, rfl, rfl⟩
    · intro p q hq
      by_cases wide : K < p.n
      · exact smaller p wide q (by simpa [issued, wide] using hq)
      · simp [issued, wide] at hq
    · intro p env ih deck base parked
      apply run grow (wrap grow :: env) p deck base (time p) (data p) (depth p) parked
      intro wide
      exact large p wide env (fun q hq => ih q (by simpa [issued, wide] using hq)) deck base parked

#print axioms PacketFrames.withCutoff

/-- Charge the actual emitted list at each width. Addition counts every
invocation, and maximum counts the peak over siblings. -/
def PacketFrames.resource (K : ℕ) (overhead cost : Packet → ℕ) (calls : Packet → List Packet)
    (smaller : ∀ p, K < p.n → ∀ q ∈ calls p, q.n < p.n) (combine : ℕ → ℕ → ℕ)
    (p : Packet) : ℕ :=
  overhead p + if _wide : K < p.n then
    cost p + (calls p).attach.foldr
      (fun q total => combine (PacketFrames.resource K overhead cost calls smaller combine q.val) total) 0
  else 0
termination_by p.n
decreasing_by exact smaller p _wide q.val q.property

theorem PacketFrames.resource_eq (K : ℕ) (overhead cost : Packet → ℕ) (calls : Packet → List Packet)
    (smaller : ∀ p, K < p.n → ∀ q ∈ calls p, q.n < p.n) (combine : ℕ → ℕ → ℕ)
    (p : Packet) :
    PacketFrames.resource K overhead cost calls smaller combine p =
      overhead p + if K < p.n then
        cost p + (calls p).foldr
          (fun q total => combine (PacketFrames.resource K overhead cost calls smaller combine q) total) 0
      else 0 := by
  conv_lhs => rw [PacketFrames.resource]
  split <;> simp [*]

/-- Compile the finite leaf together with a large-width branch whose
certificate uses summed child time and peak child residency. The resulting
frame's resource functions are fixed by its local charges and child list. -/
theorem PacketFrames.fromLocal (K : ℕ) :
    ∃ (wrap : Cmd → Cmd) (overhead : Packet → ℕ),
      (∃ C : ℕ, ∀ p, overhead p ≤ C*(packetVolume p+1)) ∧
      ∀ (grow : Cmd) (calls : Packet → List Packet) (work cells stack : Packet → ℕ)
        (smaller : ∀ p, K < p.n → ∀ q ∈ calls p, q.n < p.n),
        let time := PacketFrames.resource K overhead work calls smaller Nat.add
        let data := PacketFrames.resource K overhead cells calls smaller max
        let depth := PacketFrames.resource K overhead stack calls smaller max
        (∀ p, K < p.n → ∀ env,
          (∀ q ∈ calls p, ∀ deck base, DeckCap base deck →
            BoundedFits (wrap grow :: env) (wrap grow) (pile 0 q.input deck)
              (pile 0 q.output deck) (time q) (base+data q) (depth q)) →
          ∀ deck base, DeckCap base deck →
            BoundedFits (wrap grow :: env) grow (pile 0 p.input deck) (pile 0 p.output deck)
              (work p + ((calls p).map time).sum)
              (base + (cells p + InterchangeSpace.childPeak data (calls p)))
              (stack p + InterchangeSpace.childPeak depth (calls p))) →
        ∃ f : PacketFrames, f.body = wrap grow ∧
          f.calls = (fun p => if K < p.n then calls p else []) ∧
          f.time = time ∧ f.data = data ∧ f.depth = depth := by
  obtain ⟨wrap, overhead, bound, compile⟩ := PacketFrames.withCutoff K
  refine ⟨wrap, overhead, bound, ?_⟩
  intro grow calls work cells stack smaller time data depth large
  let localTime p := work p + ((calls p).map time).sum
  let localData p := cells p + InterchangeSpace.childPeak data (calls p)
  let localDepth p := stack p + InterchangeSpace.childPeak depth (calls p)
  have t : time = fun p => overhead p + (if K < p.n then localTime p else 0) := by
    funext p
    rw [show time p = PacketFrames.resource K overhead work calls smaller Nat.add p from rfl,
      PacketFrames.resource_eq]
    simp only [localTime, List.sum_eq_foldr, List.foldr_map]
    rfl
  have a : data = fun p => overhead p + (if K < p.n then localData p else 0) := by
    funext p
    exact PacketFrames.resource_eq K overhead cells calls smaller max p
  have d : depth = fun p => overhead p + (if K < p.n then localDepth p else 0) := by
    funext p
    exact PacketFrames.resource_eq K overhead stack calls smaller max p
  obtain ⟨f, body, issued, ftime, fdata, fdepth⟩ :=
    compile grow calls localTime localData localDepth smaller (by
      intro p wide env child
      exact large p wide env (fun q hq => by simpa only [t, a, d] using child q hq))
  exact ⟨f, body, issued, ftime.trans t.symm, fdata.trans a.symm, fdepth.trans d.symm⟩

#print axioms PacketFrames.fromLocal

/-- Maximum number of emitted calls along a path. The empty child list has
rank zero, even if the large-width branch performed ordinary work. -/
def PacketFrames.callRank (f : PacketFrames) : Packet → ℕ :=
  PacketFrames.resource 0 (fun _ => 0) (fun _ => 0) f.calls
    (fun p _ => f.smaller p) (fun child peak => max (child+1) peak)

theorem PacketFrames.callRank_eq (f : PacketFrames) (p : Packet) :
    f.callRank p = InterchangeSpace.childPeak (fun q => f.callRank q + 1) (f.calls p) := by
  unfold PacketFrames.callRank
  rw [PacketFrames.resource_eq]
  by_cases large : 0 < p.n
  · simp [large, InterchangeSpace.childPeak]
  · have empty : f.calls p = [] := by
      cases h : f.calls p with
      | nil => rfl
      | cons q tail =>
        have := f.smaller p q (by simp [h])
        omega
    simp [large, empty, InterchangeSpace.childPeak]

private theorem childPeak_attained (score : Packet → ℕ) (children : List Packet)
    (pos : 0 < InterchangeSpace.childPeak score children) :
    ∃ q ∈ children, score q = InterchangeSpace.childPeak score children := by
  induction children with
  | nil => simp [InterchangeSpace.childPeak] at pos
  | cons q tail ih =>
    change 0 < max (score q) (InterchangeSpace.childPeak score tail) at pos
    by_cases dominates : InterchangeSpace.childPeak score tail ≤ score q
    · exact ⟨q, List.mem_cons_self, (max_eq_left dominates).symm⟩
    · have lt := lt_of_not_ge dominates
      have bound := max_eq_right lt.le
      rw [bound] at pos
      obtain ⟨r, present, peak⟩ := ih pos
      exact ⟨r, List.mem_cons_of_mem _ present, peak.trans bound.symm⟩

open scoped BigOperators in
/-- Apply the variable-arity bound directly to the serialized list of child
occurrences. The attained recursion rank is computed from that same list. -/
theorem PacketFrames.time_of_local_charge (f : PacketFrames)
    (logWidth scale : Packet → ℝ) {c C ordinary : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (ho : 0 ≤ ordinary)
    (hWidth : ∀ p, 1 ≤ logWidth p) (hScale : ∀ p, 0 ≤ scale p)
    (hStep : ∀ p q, q ∈ f.calls p → c * Real.sqrt (logWidth p) ≤ logWidth p - logWidth q)
    (hChildren : ∀ p, ((f.calls p).map scale).sum ≤ Real.exp
      (C * ((5 / 6 : ℝ) * c * (logWidth p ^ (1 / 3 : ℝ) *
        Real.log (logWidth p) ^ (1 / 3 : ℝ)))) * scale p)
    (hCost : ∀ p, (f.time p : ℝ) ≤ ordinary*scale p + (((f.calls p).map f.time).sum : ℕ))
    (p : Packet) :
    (f.time p : ℝ) ≤ ordinary * ((2 / c) * Real.sqrt (logWidth p) + 1) *
      Real.exp (C * sharpPenalty (logWidth p)) * scale p := by
  let child (a : Packet) (i : Fin (f.calls a).length) := (f.calls a).get i
  have listSum (a : Packet) (score : Packet → ℝ) :
      (∑ i : Fin (f.calls a).length, score (child a i)) = ((f.calls a).map score).sum := by
    rw [← List.sum_ofFn]
    change (List.ofFn (score ∘ (f.calls a).get)).sum = _
    rw [← List.map_ofFn, List.ofFn_get]
  refine adaptive_exact_time_from_normalized_ledger f.callRank (fun a => (f.calls a).length)
    child logWidth scale (fun a => (f.time a : ℝ)) hc hC ho hWidth hScale ?_ ?_ ?_ ?_ ?_ p
  · intro a i
    have next := InterchangeSpace.le_childPeak (fun q => f.callRank q + 1) (List.get_mem (f.calls a) i)
    rw [← f.callRank_eq] at next
    exact next
  · exact fun a i => hStep a (child a i) (List.get_mem (f.calls a) i)
  · intro a positive
    rw [f.callRank_eq] at positive
    obtain ⟨q, present, extreme⟩ := childPeak_attained _ _ positive
    obtain ⟨i, hi⟩ := List.get_of_mem present
    exact ⟨i, by rw [show child a i = q from hi, extreme, f.callRank_eq]⟩
  · intro a
    rw [listSum]
    exact hChildren a
  · intro a
    rw [listSum a (fun q => (f.time q : ℝ))]
    simpa only [Nat.cast_list_sum, List.map_map, Function.comp_def] using hCost a

#print axioms PacketFrames.time_of_local_charge

def PacketFrames.arena (f : PacketFrames) (p : Packet) : ℕ := max (f.data p) (f.depth p)

/-- A peak-space bound follows a path through an actual maximizing child.
The local and growth hypotheses only need to hold below the root width. -/
theorem PacketFrames.arenaPath (f : PacketFrames) (logWidth volume : Packet → ℝ)
    (localCells : Packet → ℕ) (p : Packet) {c A B : ℝ}
    (hWidth : ∀ q, q.n ≤ p.n → 1 ≤ logWidth q)
    (hVolume : ∀ q, q.n ≤ p.n → 0 ≤ volume q)
    (hFrame : ∀ q, q.n ≤ p.n → (localCells q : ℝ) ≤ volume q * Real.exp A)
    (hStep : ∀ q, q.n ≤ p.n → ∀ r ∈ f.calls q,
      c * Real.sqrt (logWidth q) ≤ logWidth q - logWidth r)
    (hGrowth : ∀ q, q.n ≤ p.n → ∀ r ∈ f.calls q, volume r ≤ volume q * Real.exp B)
    (hArena : ∀ q, f.arena q ≤ localCells q + InterchangeSpace.childPeak f.arena (f.calls q)) :
    ∃ n total, (f.arena p : ℝ) ≤ total ∧
      AdaptiveFramePath logWidth volume (fun q => (localCells q : ℝ)) c A B p n total := by
  suffices walk : ∀ q : Packet, q.n ≤ p.n → ∃ n total, (f.arena q : ℝ) ≤ total ∧
      AdaptiveFramePath logWidth volume (fun r => (localCells r : ℝ)) c A B q n total from
    walk p le_rfl
  intro q
  induction q using (measure Packet.n).wf.induction with
  | h q ih =>
    intro within
    by_cases positive : 0 < InterchangeSpace.childPeak f.arena (f.calls q)
    · obtain ⟨r, present, peak⟩ := childPeak_attained _ _ positive
      have small := f.smaller q r present
      have below := small.le.trans within
      obtain ⟨n, total, bound, path⟩ := ih r small below
      have invoice := hArena q
      rw [← peak] at invoice
      have cast : (f.arena q : ℝ) ≤ (localCells q : ℝ) + f.arena r := by exact_mod_cast invoice
      exact ⟨n+1, (localCells q : ℝ)+total, cast.trans (add_le_add le_rfl bound),
        .step (hWidth q within) (hWidth r below) (hStep q within r present)
          (hVolume q within) (hFrame q within) (hGrowth q within r present) path⟩
    · have zero := Nat.eq_zero_of_not_pos positive
      have invoice := hArena q
      rw [zero, Nat.add_zero] at invoice
      exact ⟨0, (localCells q : ℝ), by exact_mod_cast invoice,
        .done q (hVolume q within) (hFrame q within)⟩

#print axioms PacketFrames.arenaPath

/-- A compiled binary rectangle already is a closed physical command on the
packet ABI.  Regard its entire machine execution as one frame with no
recursive emissions.  This adapter preserves the command's arbitrary parked
deck guarantee and makes explicit which resource functions its `ClosedRuns`
certificate provides.  It is useful for composing a compiled rectangle;
it does not claim the internal recursive calls of that command as an emitted
child ledger. -/
noncomputable def PacketFrames.ofRectPhysical (c : Cmd) (ρ : ℝ) (D : ℕ)
    (h : InterchangeROMBinary.RectPhysical c ρ D) : PacketFrames := by
  let C := Classical.choose h
  have hc := Classical.choose_spec h
  exact {
    body := c
    calls := fun _ => []
    time := fun p => C * (InterchangeROMBinary.time ρ
      (InterchangeROMBinary.Packet.mass D p) p.n + 1)
    data := fun p => C * (InterchangeROMBinary.Packet.mass D p + 1)
    depth := fun p => C * (InterchangeROMBinary.Packet.mass D p + 1)
    smaller := by intro p q hq; simp at hq
    step := by
      intro p env hchild deck base cap
      exact hc p (c :: env) deck base cap
  }

theorem PacketFrames.ofRectPhysical_time_formula (c : Cmd) (ρ : ℝ) (D : ℕ)
    (h : InterchangeROMBinary.RectPhysical c ρ D) :
    ∃ C, ((PacketFrames.ofRectPhysical c ρ D h).time = fun p =>
        C * (InterchangeROMBinary.time ρ
          (InterchangeROMBinary.Packet.mass D p) p.n + 1)) ∧
      (PacketFrames.ofRectPhysical c ρ D h).arena = fun p =>
        C * (InterchangeROMBinary.Packet.mass D p + 1) := by
  let C := Classical.choose h
  have hc := Classical.choose_spec h
  refine ⟨C, ?_, ?_⟩
  · rfl
  · funext p
    simp [PacketFrames.arena, PacketFrames.ofRectPhysical, C, hc]

theorem PacketFrames.close (f : PacketFrames) :
    PhysicalWalsh.ClosedRuns (.tie f.body) f.time f.arena Packet.input Packet.output := by
  have run := InterchangeSpace.resolve_tie_exact f.body Packet.input Packet.output
    f.time f.data f.depth Packet.n f.calls f.smaller f.step
  refine ⟨1, fun p env deck base room => (run p env deck base room).mono ?_ ?_ ?_⟩
  · simp
  · simp only [Nat.one_mul]
    exact Nat.add_le_add_left ((le_max_left ..).trans (Nat.le_succ _)) _
  · simp only [Nat.one_mul]
    exact (le_max_right ..).trans (Nat.le_succ _)

open Strip Strip.Dims Loom Adic in
/-- Encode each bead stripe as the binary packet read by the closed
interchange. The time and arena are evaluated on that packet. -/
noncomputable def PacketFrames.stripePacket {I : Type} (n : I → ℕ) (P G B : I → Tape)
    (good : ∀ i d, d ∈ P i ++ G i ++ B i → 2 ≤ d ∧ d ≤ Net.Shuttle.base)
    {U : I → Type} (u : (i : I) → Series (U i))
    (v : (i : I) → SpanKey (P i) (G i) (B i) (Block 2 (n i)) → U i → Bead)
    (i : I) : Packet :=
  ⟨P i, G i, B i, n i, (u i).count, good i,
    fun a => (u i).tab (notify ∘ v i a), fun _ => (u i).card _⟩

open Strip Strip.Dims Loom Adic in
/-- Run the recursive interchange on the exact stripe packet with any
parked deck. Both resource bounds come from its closed frame ledger. -/
theorem PacketFrames.beads (f : PacketFrames) {I : Type} (n : I → ℕ) (P G B : I → Tape)
    (good : ∀ i d, d ∈ P i ++ G i ++ B i → 2 ≤ d ∧ d ≤ Net.Shuttle.base)
    {U : I → Type} (u : (i : I) → Series (U i))
    (v : (i : I) → SpanKey (P i) (G i) (B i) (Block 2 (n i)) → U i → Bead) :
    let s i := stock 2 (P i) (G i) (B i) (n i)
    let p := PacketFrames.stripePacket n P G B good u v
    PhysicalWalsh.ClosedRuns (.tie f.body) (f.time ∘ p) (f.arena ∘ p)
      (fun i => .fork (header (n i) (P i) (G i) (B i)) (cloth s u v i))
      (cloth s u fun i => v i ∘ swapper _ _ _) := by
  intro s p
  have row (i : I) (a) : send ((p i).bits a) = strip (u i) (v i a) := by
    change send ((u i).tab (notify ∘ v i a)) = stripe (u i) (send ∘ v i a)
    exact (stripe_eq' (u i) (notify ∘ v i a)).symm
  obtain ⟨C, run⟩ := f.close
  refine ⟨C, fun i env deck base ok => ?_⟩
  have h := run (p i) env deck base ok
  unfold Packet.input Packet.output at h
  rw [show (send ∘ (p i).bits) = (fun a => strip (u i) (v i a)) from funext (row i)] at h
  simp only [row] at h
  exact h

#print axioms PacketFrames.beads

open Strip Strip.Dims Loom Adic in
/-- Form the canonical rectangle header from the actual descriptor while
retaining the input stripe. The prepared command calls the same closed
interchange body, with a separate bound for the preparation and parked stripe. -/
theorem PacketFrames.preparedBeads (f : PacketFrames) {I : Type} {r : Regime I}
    (n : I → ℕ) (P G B : I → Tape) (hn : r.Has (tally ∘ n))
    (hp : Told r P) (hg : Told r G) (hb : Told r B)
    (guard : ∀ i d, d ∈ P i ++ G i ++ B i → d ≤ Net.Shuttle.base)
    (V : I → ℕ) (ripe : r.ripe fun i => (V i : ℝ)) :
    ∃ c : Cmd, ∀ {U : I → Type} (u : (i : I) → Series (U i))
      (v : (i : I) → SpanKey (P i) (G i) (B i) (Block 2 (n i)) → U i → Bead),
      let s i := stock 2 (P i) (G i) (B i) (n i)
      let good (i : I) (d : ℕ) (h : d ∈ P i ++ G i ++ B i) :
          2 ≤ d ∧ d ≤ Net.Shuttle.base := ⟨by
        simp only [List.mem_append] at h
        rcases h with (h | h) | h
        · exact hp.solid i d h
        · exact hg.solid i d h
        · exact hb.solid i d h, guard i d h⟩
      let p := PacketFrames.stripePacket n P G B good u v
      EffectiveBoundedTask.Runs (c.join (.tie f.body))
        (fun i => V i + f.time (p i))
        (fun i => max (V i + (cloth s u v i).count) (f.arena (p i)))
        (fun i => .fork (r.header i) (cloth s u v i))
        (cloth s u fun i => v i ∘ swapper _ _ _) := by
  have ready : r.Small (fun i => header (n i) (P i) (G i) (B i)) :=
    hn.pair (hp.shape.pair (hg.shape.pair hb.shape))
  obtain ⟨pre, run⟩ := Controlled.boundedOfCarries (ready.cooked ripe)
  refine ⟨KernelEffectiveFamily.leftCmd pre, ?_⟩
  intro U u v s good p
  exact PhysicalWalsh.AgendaOps.compose
    (PhysicalWalsh.AgendaOps.left (c := pre) run (cloth s u v))
    (f.beads n P G B good u v)

#print axioms PacketFrames.preparedBeads

open Strip Strip.Dims Loom Adic NamedPacked Controlled.Effective in
/-- Supply the packed mask compiler with a rectangle charged on each actual
packet. The row scanner bounds its whole-array space from each row's elapsed steps. -/
theorem PacketFrames.rectangleTemplate (f : PacketFrames) {I : Type} {r : Regime I}
    (n : I → ℕ) (P G B : I → Tape) (hn : r.Has (tally ∘ n))
    (hp : Told r P) (hg : Told r G) (hb : Told r B)
    (good : ∀ i d, d ∈ P i ++ G i ++ B i → 2 ≤ d ∧ d ≤ Net.Shuttle.base)
    (l : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
    (len : ∀ i, (u i).count ≤ l i) :
    let s i := stock 2 (P i) (G i) (B i) (n i)
    let count i := (s i).count
    let payload := (i : I) → SpanKey (P i) (G i) (B i) (Block 2 (n i)) → U i → Bead
    let rect (c : Cmd) (ρ : ℝ) := c = .tie f.body ∧ ∀ v : payload,
      ∃ d C : ℕ, ∀ i, (f.time (PacketFrames.stripePacket n P G B good u v i) : ℝ) + 1 ≤
        C * runrate (Spindle.modes n (τ := ρ)) r count l d i
    ∀ v : payload,
      Program rect n r count l
        (together r.header (cloth s u v)) (cloth s u fun i => v i ∘ swapper _ _ _) := by
  intro s count payload rect v
  obtain ⟨pre, prep⟩ := prepareRect P G B n hn hp hg hb
  refine ⟨.next (.fixed pre) .rectangle, ?_⟩
  rintro c ρ hρ ⟨rfl, charge⟩
  obtain ⟨d, C, price⟩ := charge v
  let speed := Spindle.modes n (τ := ρ)
  let p := PacketFrames.stripePacket n P G B good u v
  let input := together (fun i => header (n i) (P i) (G i) (B i)) (cloth s u v)
  let output := cloth s u fun i => v i ∘ swapper _ _ _
  have step : EffectiveBoundedTask.Runs (.tie f.body) (f.time ∘ p) (f.arena ∘ p) input output :=
    f.beads n P G B good u v
  have trace : EffectiveTask.Runs (.tie f.body) (f.time ∘ p) input output :=
    command_contract (.tie f.body) from step.task.forget
  have pos := Spindle.belly n hρ
  have st : Station r s := hp.station.product ((terminal (p := 2) (by decide) n hn).product
    (hg.station.product ((terminal (p := 2) (by decide) n hn).product hb.station)))
  have header : r.Small (fun i => InterchangeROMBinary.header (n i) (P i) (G i) (B i)) :=
    hn.pair (hp.shape.pair (hg.shape.pair hb.shape))
  obtain ⟨b, start⟩ := (Rip.header (l := l) st.1 header).left (cloth_size s u st v len)
  let D := max b d
  have w (i : I) : mass r count l b i ≤ runrate speed r count l D i :=
    (mass_le (le_max_left b d) i).trans
      (le_mul_of_one_le_right (by unfold mass; positivity) (pos i))
  have bound (i : I) : (f.time (p i) : ℝ) + 1 ≤ C * runrate speed r count l D i :=
    (price i).trans (mul_le_mul_of_nonneg_left (rate_higher i (pos i) (le_max_right b d)) (Nat.cast_nonneg _))
  have execute : BreezeAt (.tie f.body) speed r count l input output :=
    ⟨pos, D, (fun i => (unit_mass st.1 b i).trans (w i)), ⟨_, trace, C, bound⟩, (start.larger w).out⟩
  exact (prep l u len v ρ hρ).next execute

#print axioms PacketFrames.rectangleTemplate

/-- Use the native field program for the large-width branch, with fixed
entry and return scans on the binary packet boundary. The recursive ledger
retains the exact binary packets issued by the native program. -/
theorem PacketFrames.fromNative (K : ℕ) (native : Cmd) (calls : Packet → List Packet)
    (work cells stack : Packet → ℕ) (smaller : ∀ p, K < p.n → ∀ q ∈ calls p, q.n < p.n)
    (run : ∀ p, K < p.n → ∀ parent env (time data depth : Packet → ℕ),
      (∀ q ∈ calls p, ∀ d b, DeckCap b d →
        BoundedFits (parent :: env) parent (pile 0 q.input d) (pile 0 q.output d)
          (time q) (b+data q) (depth q)) →
      ∀ deck base, DeckCap base deck →
        BoundedFits (parent :: env) native (pile 0 (AdaptivePacketNative.input p) deck)
          (pile 0 (AdaptivePacketNative.output p) deck) (work p + ((calls p).map time).sum)
          (base + (cells p + InterchangeSpace.childPeak data (calls p)))
          (stack p + InterchangeSpace.childPeak depth (calls p))) :
    ∃ (A : ℕ) (f : PacketFrames),
      f.calls = (fun p => if K < p.n then calls p else []) ∧
      (∀ p, f.time p ≤ A*(packetVolume p+1) + (if K < p.n then work p else 0) +
        ((f.calls p).map f.time).sum) ∧
      (∀ p, f.arena p ≤ A*(packetVolume p+1) + (if K < p.n then max (cells p) (stack p) else 0) +
        InterchangeSpace.childPeak f.arena (f.calls p)) := by
  obtain ⟨enter,A,front⟩ := AdaptivePacketNative.enter
  obtain ⟨leave,B,back⟩ := AdaptivePacketNative.leave
  obtain ⟨wrap,overhead,⟨C,overhead_le⟩,compile⟩ := PacketFrames.fromLocal K
  let reserve p := (A+B+4)*(packetVolume p+1)
  let grow := enter.join (native.join leave)
  obtain ⟨f,_,issued,ht,hd,hs⟩ := compile grow calls (fun p => reserve p + work p)
    (fun p => reserve p + cells p) (fun p => reserve p + stack p) smaller (by
    intro p wide env timeCall deck base park
    let env' := wrap grow :: env
    let t := PacketFrames.resource K overhead (fun p => reserve p + work p) calls smaller Nat.add
    let d := PacketFrames.resource K overhead (fun p => reserve p + cells p) calls smaller max
    let r := PacketFrames.resource K overhead (fun p => reserve p + stack p) calls smaller max
    let ds := cells p + InterchangeSpace.childPeak d (calls p)
    let rs := stack p + InterchangeSpace.childPeak r (calls p)
    let ds' := base + (reserve p + cells p + InterchangeSpace.childPeak d (calls p))
    let rs' := reserve p + stack p + InterchangeSpace.childPeak r (calls p)
    have extra : A*(packetVolume p+1) + B*(packetVolume p+1) + 4 ≤ reserve p := by
      simp only [reserve, Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    have first := (front p env' deck base park).mono (cap' := ds') le_rfl
      (show base+A*(packetVolume p+1) ≤ ds' by dsimp only [ds']; omega) le_rfl
    have middle := (run p wide (wrap grow) env t d r timeCall deck base park).mono (cap' := ds')
      le_rfl (show base + ds ≤ ds' by dsimp only [ds, ds']; omega) le_rfl
    have last := (back p env' deck base park).mono (cap' := ds') (depth' := rs') le_rfl
      (show base+B*(packetVolume p+1) ≤ ds' by dsimp only [ds']; omega)
      (show B*(packetVolume p+1) ≤ rs' by dsimp only [rs']; omega)
    have suffix := middle.join last (show rs+1 ≤ rs' by dsimp only [rs,rs']; omega)
    apply (first.join suffix (show A*(packetVolume p+1)+1 ≤ rs' by dsimp only [rs']; omega)).mono
      _ le_rfl le_rfl
    change A*(packetVolume p+1) + (work p + ((calls p).map t).sum + B*(packetVolume p+1) + 2) + 2 ≤
      reserve p + work p + ((calls p).map t).sum
    omega)
  refine ⟨C+(A+B+4), f, issued, ?_, ?_⟩
  · intro p
    have paid := overhead_le p
    rw [Nat.add_mul, issued, ht, PacketFrames.resource_eq]
    by_cases wide : K < p.n
    · simp only [ite_eq_left wide, List.sum_eq_foldr, List.foldr_map]
      let spent := (calls p).foldr (fun q total =>
        PacketFrames.resource K overhead (fun z => reserve z + work z) calls smaller Nat.add q + total) 0
      change overhead p + (reserve p + work p + spent) ≤
        C*(packetVolume p+1) + reserve p + work p + spent
      omega
    · simp only [ite_eq_right wide, List.map_nil, List.sum_nil, Nat.add_zero]
      exact paid.trans (Nat.le_add_right _ _)
  · intro p
    have paid := overhead_le p
    rw [Nat.add_mul, issued]
    change max (f.data p) (f.depth p) ≤ _
    rw [hd, hs, PacketFrames.resource_eq, PacketFrames.resource_eq]
    by_cases wide : K < p.n
    · simp only [ite_eq_left wide, ← hd, ← hs]
      have data_le := InterchangeSpace.childPeak_le f.data (calls p) _ fun q hq =>
        (le_max_left (f.data q) (f.depth q)).trans (InterchangeSpace.le_childPeak f.arena hq)
      have depth_le := InterchangeSpace.childPeak_le f.depth (calls p) _ fun q hq =>
        (le_max_right (f.data q) (f.depth q)).trans (InterchangeSpace.le_childPeak f.arena hq)
      apply max_le
      · have local_le := le_max_left (cells p) (stack p)
        change overhead p + (reserve p + cells p + InterchangeSpace.childPeak f.data (calls p)) ≤
          C*(packetVolume p+1) + reserve p + max (cells p) (stack p) + _
        omega
      · have local_le := le_max_right (cells p) (stack p)
        change overhead p + (reserve p + stack p + InterchangeSpace.childPeak f.depth (calls p)) ≤
          C*(packetVolume p+1) + reserve p + max (cells p) (stack p) + _
        omega
    · simp only [ite_eq_right wide, Nat.add_zero, max_self, InterchangeSpace.childPeak, List.foldr_nil]
      exact paid.trans (Nat.le_add_right _ _)


/-- Direct typechecked bridge to the local `PacketFrames.fromNative`
(which is verbatim the successful form from
`AdaptiveInterchangeWorkDraft.lean`), confirming exact signature compatibility
with `NativePacketStep.run`. -/
theorem CompiledWideFrame.toPacketFrames {cutoff : ℕ} (F : CompiledWideFrame cutoff)
    (smaller : ∀ p, cutoff < p.n → ∀ q ∈ F.calls p, q.n < p.n) :
    ∃ (A : ℕ) (f : PacketFrames),
      f.calls = (fun p => if cutoff < p.n then F.calls p else []) ∧
      (∀ p, f.time p ≤ A * (AdaptivePacketDirect.volume p + 1) +
        (if cutoff < p.n then F.work p else 0) + ((f.calls p).map f.time).sum) ∧
      (∀ p, f.arena p ≤ A * (AdaptivePacketDirect.volume p + 1) +
        (if cutoff < p.n then max (F.cells p) (F.stack p) else 0) +
        InterchangeSpace.childPeak f.arena (f.calls p)) :=
  PacketFrames.fromNative cutoff F.body F.calls F.work F.cells F.stack smaller F.run

end

#print axioms FrameStage.seq
#print axioms FrameStage.ofBoundedTask
#print axioms FrameStage.onLeftTask
#print axioms FrameStage.withParkedHeader
#print axioms FrameStage.ofRecursiveBatch_cost
#print axioms postMainStage_cost
#print axioms slotViewStage_localCost
#print axioms compileWideFrame_localCost
#print axioms compileWideFrame
#print axioms compileWideFrame_calls_eq
#print axioms reserveCalls_length_width
#print axioms reserveCalls_volume
#print axioms compileWideFrame_smaller
#print axioms CompiledWideFrame.toPacketFrames

end AdaptiveTape.InterchangeFrameExec
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
