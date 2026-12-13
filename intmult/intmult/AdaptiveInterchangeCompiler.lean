/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeSlotCore
import AdaptiveInterchangeSlotPrep
import AdaptiveWalshPackedRow
import AdaptiveInterchangeSlotRows
import AdaptivePacketNative
import AdaptiveNativePacketStep
import AdaptiveSharperLedger
import AdaptivePositionOpcodeBudget
import AdaptivePositionSharpRate
import OAI.Computability.NearSquareRoot.InterchangeBQuestResolve
import OAI.Computability.NearSquareRoot.InterchangeROMBinaryInterface
import OAI.Computability.NearSquareRoot.PhysicalWalshPositionCommandRate
import OAI.Computability.NearSquareRoot.PhysicalWalshPaddingHeader
import OAI.Computability.NearSquareRoot.CRTControlledEffectiveRectPrep
import OAI.Computability.NearSquareRoot.BoundedProgramForget
import OAI.Computability.IntegerMultiplication.Staff.Nat
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Recursive interchange frame and packet ABI for the sharp proof draft. -/

namespace AdaptiveTape.MultiplierWorkDraft

open Filter
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot Space Controlled Controlled.Reflections
open AdaptiveTape.InterchangeSlotPrep

/-! ## Sections 2–4. The emitted interchange and the Walsh consumer -/

open InterchangeROMBinary

abbrev packetVolume := AdaptivePacketDirect.volume

/-- One program body with the exact emitted child occurrences and return
fences. The child interpreter receives arbitrary parked decks. -/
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

/- Extracted to `AdaptiveInterchangeSlotPrep.lean` (namespace
   `AdaptiveTape.InterchangeSlotPrep`) to break the FrameExec import cycle;
   see `native-final-chain.md` §4. The moved declarations
   (`prepareInterchangeSliceBatch`, `interchangeArity_realizes`,
   `interchangeSlotEnd`, `interchangeSlotView_restore`,
   `interchangeSlotView_main`, `prepareInterchangeSlotView`,
   `interchangeEdgeGeometry`, `prepareInterchangeReserveCore`,
   `prepareInterchangeReserveBatch`, `prepareInterchangeEdgeBatch`,
   `prepareInterchangePostMain`) remain accessible here via
   `open AdaptiveTape.InterchangeSlotPrep` below. -/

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

#print axioms PacketFrames.fromNative

noncomputable def packetLogWidth (p : Packet) : ℝ := max 1 (Real.log (2 + p.n))

private noncomputable def packetScale (p : Packet) : ℝ := (packetVolume p : ℝ) * Real.sqrt (2 + p.n)

private theorem packetLogWidth_eq {p : Packet} (positive : 0 < p.n) :
    packetLogWidth p = Real.log (2 + p.n) := by
  have lower : (3 : ℝ) ≤ 2 + (p.n : ℝ) := by exact_mod_cast (by omega : 3 ≤ 2+p.n)
  have one : 1 ≤ Real.log 3 := by linarith [Real.log_three_gt_d9]
  exact max_eq_right (one.trans (Real.log_le_log (by norm_num) lower))

private theorem packetLogWidth_mono {p q : Packet} (h : q.n ≤ p.n) :
    packetLogWidth q ≤ packetLogWidth p :=
  max_le_max le_rfl (Real.log_le_log (by positivity) (by gcongr))

/-- Every positive-width slot in the selected frame obeys the descent
bound used by both the runtime recurrence and the live arena bound. -/
theorem interchangeSlot_packetLogWidth_drop {p q : Packet} {parameter fragment reserve : ℕ}
    (cutoff : (5*2^parameter)^2 ≤ Nat.log 2 (2+p.n))
    (parentPositive : 0 < p.n) (childPositive : 0 < q.n) (fit : fragment ≤ p.n)
    (slot : q.n ≤ reserveSlotWidth p.n fragment reserve (interchangeArity parameter p.n)) :
    (Real.sqrt (Real.log 2)/(2*(2:ℝ)^parameter))*Real.sqrt (packetLogWidth p) ≤
      packetLogWidth p-packetLogWidth q := by
  rw [packetLogWidth_eq parentPositive, packetLogWidth_eq childPositive]
  have denom : reserve + interchangeArity parameter p.n + reserve =
      interchangeArity parameter p.n + 2*reserve := by omega
  change q.n ≤ (p.n-fragment)/(reserve+interchangeArity parameter p.n+reserve) at slot
  rw [denom] at slot
  exact interchangeFrame_slot_log_drop cutoff fit slot

#print axioms interchangeSlot_packetLogWidth_drop

/-- Pay for the depth factor of the normalized recurrence using the same
subpolynomial correction as the child charges. -/
theorem PacketFrames.sharpClock (f : PacketFrames) {c F L : ℝ} (hc : 0 < c) (hF : 0 ≤ F)
    (hL : 0 ≤ L)
    (step : ∀ p q, q ∈ f.calls p → c * Real.sqrt (packetLogWidth p) ≤ packetLogWidth p - packetLogWidth q)
    (charge : ∀ p, ((f.calls p).map packetScale).sum ≤
      Real.exp (F * adaptiveSharpOneFrameProfile (packetLogWidth p)) * packetScale p)
    (cost : ∀ p, (f.time p : ℝ) ≤ L*packetScale p + (((f.calls p).map f.time).sum : ℕ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ p, (f.time p : ℝ) ≤ C * (packetVolume p : ℝ) * Real.sqrt (2 + p.n) *
      Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + p.n))) := by
  let E := 6 * F / (5 * c)
  let S := L * (2/c + 1)
  let C := max (E+1) (S+1)
  have E0 : 0 ≤ E := by dsimp [E]; positivity
  have S0 : 0 ≤ S := by dsimp [S]; positivity
  have Cpos : 0 < C := lt_of_lt_of_le (by linarith : 0 < E+1) (le_max_left _ _)
  have root0 (p : Packet) : 0 ≤ packetScale p := by unfold packetScale; positivity
  have width1 (p : Packet) : 1 ≤ packetLogWidth p := le_max_left _ _
  have normalized := f.time_of_local_charge packetLogWidth packetScale hc E0 hL width1 root0 step
    (fun p => by
      rw [← mul_assoc, adaptive_sharp_budget_coefficient (D := F) hc]
      exact charge p) cost
  refine ⟨C,Cpos,fun p => ?_⟩
  have factorL : L ≤ C := by
    have : L ≤ S := by dsimp only [S]; nlinarith [mul_nonneg hL (div_nonneg (show 0 ≤ (2:ℝ) by norm_num) hc.le)]
    exact this.trans ((le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _))
  by_cases positive : 0 < p.n
  · let y := packetLogWidth p
    let pen := adaptiveSharpTargetPenalty y
    have y1 : 1 ≤ y := width1 p
    have log1 : 1 ≤ Real.log (2+y) :=
      (show (1:ℝ) ≤ Real.log 3 by linarith [Real.log_three_gt_d9]).trans
        (Real.log_le_log (by norm_num) (by linarith))
    have pay : Real.sqrt y ≤ pen := by
      unfold pen adaptiveSharpTargetPenalty
      rw [Real.sqrt_eq_rpow]
      exact (Real.rpow_le_rpow_of_exponent_le y1 (by norm_num)).trans
        (le_mul_of_one_le_right (Real.rpow_nonneg (by linarith) _) (Real.one_le_rpow log1 (by norm_num)))
    have pen0 : 0 ≤ pen := (Real.sqrt_nonneg y).trans pay
    have depthCost : (2/c)*Real.sqrt y + 1 ≤ (2/c+1)*Real.exp pen := by
      have eu := Real.add_one_le_exp pen
      have hs : Real.sqrt y ≤ Real.exp pen := by linarith
      have he : 1 ≤ Real.exp pen := by linarith
      have hn : 0 ≤ 2/c := by positivity
      rw [add_mul, one_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left hs hn) he
    have first := adaptive_time_target_envelope y1
      (show 0 ≤ L*((2/c)*Real.sqrt y+1) by positivity) E0 (root0 p)
      (show (f.time p : ℝ) ≤ L*((2/c)*Real.sqrt y+1)*packetScale p*Real.exp (E * sharpPenalty y) by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using normalized p)
    have hS : S ≤ C := (le_add_of_nonneg_right zero_le_one).trans (le_max_right _ _)
    have hexp : Real.exp ((E+1)*pen) ≤ Real.exp (C*pen) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) pen0)
    calc
      _ ≤ L*((2/c)*Real.sqrt y+1)*packetScale p*Real.exp (E*pen) := first
      _ ≤ S*Real.exp pen*packetScale p*Real.exp (E*pen) := by
        rw [show S*Real.exp pen = L*((2/c+1)*Real.exp pen) by unfold S; ring]
        gcongr
        exact root0 p
      _ = S*packetScale p*Real.exp ((E+1)*pen) := by rw [add_mul,one_mul,Real.exp_add]; ring
      _ ≤ C*packetScale p*Real.exp (C*pen) := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right hS (root0 p)) hexp (Real.exp_pos _).le
          (mul_nonneg Cpos.le (root0 p))
      _ = _ := by simp only [pen,y,packetLogWidth_eq positive,packetScale]; ring
  · have zero : p.n = 0 := Nat.eq_zero_of_not_pos positive
    have leaf : f.calls p = [] := List.eq_nil_iff_forall_not_mem.mpr fun q hq => by
      have small := f.smaller p q hq
      omega
    have paid : (f.time p : ℝ) ≤ L*packetScale p := by simpa only [leaf,List.map_nil,List.sum_nil,Nat.cast_zero,add_zero] using cost p
    have pen0 : 0 ≤ adaptiveSharpTargetPenalty (Real.log (2 + (p.n : ℝ))) := by
      unfold adaptiveSharpTargetPenalty
      have hl : 0 ≤ Real.log (2 + (p.n : ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.n])
      exact mul_nonneg (Real.rpow_nonneg hl _) (Real.rpow_nonneg (Real.log_nonneg (by linarith)) _)
    have exp1 : 1 ≤ Real.exp (C*adaptiveSharpTargetPenalty (Real.log (2 + (p.n : ℝ)))) :=
      Real.one_le_exp (mul_nonneg Cpos.le pen0)
    calc
      _ ≤ L*packetScale p := paid
      _ ≤ C*packetScale p := mul_le_mul_of_nonneg_right factorL (root0 p)
      _ ≤ C*packetScale p*Real.exp (C*adaptiveSharpTargetPenalty (Real.log (2 + (p.n : ℝ)))) :=
        le_mul_of_one_le_right (mul_nonneg Cpos.le (root0 p)) exp1
      _ = _ := by unfold packetScale; ring

#print axioms PacketFrames.sharpClock

/-- Bound the peak arena by following the child with the largest arena at
each frame. Width descent controls the number of inflations on that path. -/
theorem PacketFrames.sharpArena (f : PacketFrames) (localCells : Packet → ℕ)
    {c G L : ℝ} (hc : 0 < c) (hG : 0 ≤ G) (hL : 1 ≤ L)
    (step : ∀ p q, q ∈ f.calls p →
      c * Real.sqrt (packetLogWidth p) ≤ packetLogWidth p - packetLogWidth q)
    (grow : ∀ p q, q ∈ f.calls p → (packetVolume q : ℝ) ≤ (packetVolume p : ℝ) *
      Real.exp (G * Real.log (2 + packetLogWidth p)))
    (fee : ∀ p, (localCells p : ℝ) ≤ L * (packetVolume p : ℝ) *
      Real.exp ((1/24:ℝ) * packetLogWidth p))
    (arena : ∀ p, f.arena p ≤ localCells p + InterchangeSpace.childPeak f.arena (f.calls p)) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p, (f.arena p : ℝ) ≤ D * (packetVolume p : ℝ) * (2+p.n) ^ (1/12:ℝ) := by
  let depth (Y : ℝ) := (2/c) * Real.sqrt Y
  let inflation (Y : ℝ) := G * Real.log (2+Y)
  let factor (Y : ℝ) := (depth Y + 1) * Real.exp ((1/24:ℝ)*Y + depth Y * inflation Y)
  have Lpos : 0 < L := zero_lt_one.trans_le hL
  have width1 (p : Packet) : 1 ≤ packetLogWidth p := le_max_left _ _
  have depth0 (Y : ℝ) : 0 ≤ depth Y := by dsimp [depth]; positivity
  have inflation0 (Y : ℝ) (hY : 1 ≤ Y) : 0 ≤ inflation Y :=
    mul_nonneg hG (Real.log_nonneg (by linarith))
  have inflationMono {X Y : ℝ} (hX : 1 ≤ X) (hXY : X ≤ Y) : inflation X ≤ inflation Y :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) (by linarith)) hG
  obtain ⟨threshold, eventual⟩ := eventually_atTop.mp
    (adaptiveFrameMultiplier_eventually_le (η := (1/24:ℝ)) hc hG (by norm_num : (0:ℝ) < 1/24))
  let U := max 1 threshold
  let M := max 1 (factor U)
  have M1 : 1 ≤ M := le_max_left _ _
  have envelope (Y : ℝ) (hY : 1 ≤ Y) : factor Y ≤ M * Real.exp ((1/12:ℝ)*Y) := by
    by_cases hwide : threshold ≤ Y
    · have bound := eventual Y hwide
      change factor Y ≤ Real.exp (((1/24:ℝ)+(1/24:ℝ))*Y) at bound
      norm_num at bound
      exact bound.trans (le_mul_of_one_le_left (Real.exp_pos _).le M1)
    · have within : Y ≤ U := (le_of_not_ge hwide).trans (le_max_right _ _)
      have depthMono : depth Y ≤ depth U :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt within) (by positivity : 0 ≤ (2:ℝ)/c)
      have expo : (1/24:ℝ)*Y + depth Y*inflation Y ≤ (1/24:ℝ)*U + depth U*inflation U :=
        add_le_add (mul_le_mul_of_nonneg_left within (by norm_num))
          (mul_le_mul depthMono (inflationMono hY within) (inflation0 Y hY) (depth0 U))
      have lower : factor Y ≤ factor U :=
        mul_le_mul (add_le_add depthMono le_rfl) (Real.exp_le_exp.mpr expo)
          (Real.exp_pos _).le (by linarith [depth0 U])
      exact lower.trans ((le_max_right _ _).trans
        (le_mul_of_one_le_right (zero_le_one.trans M1) (Real.one_le_exp (by positivity))))
  refine ⟨L*M*Real.exp (1/12), by positivity, fun p => ?_⟩
  let Y := packetLogWidth p
  let volume (q : Packet) := (packetVolume q : ℝ)
  have hY : 1 ≤ Y := width1 p
  have volume0 (q : Packet) : 0 ≤ volume q := Nat.cast_nonneg _
  obtain ⟨n,total,hull,path⟩ := f.arenaPath packetLogWidth volume localCells p
    (A := Real.log L + (1/24:ℝ)*Y) (B := inflation Y) (fun q _ => width1 q) (fun q _ => volume0 q)
    (fun q within => by
      rw [Real.exp_add, Real.exp_log Lpos]
      calc
        _ ≤ L * volume q * Real.exp ((1/24:ℝ)*packetLogWidth q) := fee q
        _ ≤ L * volume q * Real.exp ((1/24:ℝ)*Y) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (mul_le_mul_of_nonneg_left (packetLogWidth_mono within) (by norm_num)))
            (mul_nonneg Lpos.le (volume0 q))
        _ = _ := by ring)
    (fun q _ r present => step q r present)
    (fun q within r present => (grow q r present).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (inflationMono (width1 q) (packetLogWidth_mono within))) (volume0 q))) arena
  have subtotal : total ≤ L * volume p * factor Y := by
    calc
      _ ≤ ((depth Y + 1) * volume p) * Real.exp (Real.log L + (1/24:ℝ)*Y + depth Y*inflation Y) :=
        adaptive_independent_stack_sqrt_bound packetLogWidth volume _ hc (inflation0 Y hY) path
      _ = _ := by
        rw [add_assoc, Real.exp_add, Real.exp_log Lpos]
        unfold factor
        ring
  have z0 : 0 ≤ Real.log (2+(p.n:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.n])
  have Ylog : Y ≤ 1 + Real.log (2+(p.n:ℝ)) := max_le (by linarith) (by linarith)
  have hbase : (0:ℝ) < 2+p.n := by positivity
  have power : Real.exp ((1/12:ℝ)*Y) ≤ Real.exp (1/12) * (2+p.n) ^ (1/12:ℝ) := by
    rw [Real.rpow_def_of_pos hbase, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    linarith
  calc
    _ ≤ L * volume p * factor Y := hull.trans subtotal
    _ ≤ L * volume p * (M * Real.exp ((1/12:ℝ)*Y)) :=
      mul_le_mul_of_nonneg_left (envelope Y hY) (mul_nonneg Lpos.le (volume0 p))
    _ ≤ L * volume p * (M * (Real.exp (1/12) * (2+p.n) ^ (1/12:ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left power (zero_le_one.trans M1))
        (mul_nonneg Lpos.le (volume0 p))
    _ = _ := by change _ = L*M*Real.exp (1/12) * volume p * _; ring

#print axioms PacketFrames.sharpArena


/-- Alias of the upstream `AdaptiveTape.InterchangeNativePacketStep.Step`.
Its fields are field-for-field identical (names, order, and types, up to
the defeq-identical `packetVolume`/`packetLogWidth`/`packetScale` copies
in that namespace) to the former private `NativePacketStep` structure:
`cutoff/body/calls/work/cells/stack/smaller/run/descent/excess/growth/
ordinary/descent_pos/excess_nonneg/growth_nonneg/ordinary_nonneg/drop/
charge/inflate/prices`. -/
private abbrev NativePacketStep := AdaptiveTape.InterchangeNativePacketStep.Step

/-- Apply the native wide branch and the finite-width branch with their own
costs, then close the recurrences on the call list of the resulting frame. -/
theorem NativePacketStep.compile (native : NativePacketStep) :
    ∃ f : PacketFrames, ∃ C D : ℝ, 0 < C ∧ 0 ≤ D ∧
      (∀ p, (f.time p : ℝ) ≤ C * (packetVolume p : ℝ) * Real.sqrt (2 + p.n) *
        Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + p.n)))) ∧
      (∀ p, (f.arena p : ℝ) ≤ D * (packetVolume p : ℝ) * (2 + p.n) ^ (1 / 12 : ℝ)) := by
  obtain ⟨A,f,issued,time,space⟩ := PacketFrames.fromNative native.cutoff native.body native.calls
    native.work native.cells native.stack native.smaller native.run
  let L : ℝ := 1 + 2*(A : ℝ) + native.ordinary
  have L1 : 1 ≤ L := by dsimp [L]; linarith [Nat.cast_nonneg (α := ℝ) A, native.ordinary_nonneg]
  have L0 : 0 ≤ L := zero_le_one.trans L1
  let fee (p : Packet) := Real.exp ((1/24:ℝ)*packetLogWidth p)
  have fee1 (p : Packet) : 1 ≤ fee p := Real.one_le_exp
    (mul_nonneg (by norm_num) (zero_le_one.trans (le_max_left 1 (Real.log (2+p.n)))))
  have cost (part : Packet → ℕ)
      (lePrice : ∀ p, part p ≤ max (native.work p) (max (native.cells p) (native.stack p)))
      (p : Packet) : (↑(A*(packetVolume p+1) + (if native.cutoff < p.n then part p else 0)) : ℝ) ≤
        L * (packetVolume p : ℝ) * fee p := by
    have hvol : 1 ≤ (packetVolume p : ℝ) := by
      exact_mod_cast (show 1 ≤ packetVolume p by
        change 1 ≤ p.rows.count * (p.w+1) + p.description.count
        have := p.description.count_pos
        omega)
    have overhead : ((A*(packetVolume p+1) : ℕ) : ℝ) ≤ (2*(A : ℝ)) * (packetVolume p : ℝ) * fee p := by
      calc
        _ ≤ (2*(A : ℝ)) * (packetVolume p : ℝ) := by
          push_cast
          nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) A) (show 0 ≤ (packetVolume p : ℝ)-1 by linarith)]
        _ ≤ _ := le_mul_of_one_le_right (by positivity) (fee1 p)
    have localPart : (↑(if native.cutoff < p.n then part p else 0) : ℝ) ≤
        native.ordinary * (packetVolume p : ℝ) * fee p := by
      split_ifs with wide
      · exact (Nat.cast_le.mpr (lePrice p)).trans (native.prices p wide)
      · simpa only [Nat.cast_zero] using (show 0 ≤ native.ordinary * (packetVolume p : ℝ) * fee p from
          mul_nonneg (mul_nonneg native.ordinary_nonneg (Nat.cast_nonneg _)) (Real.exp_pos _).le)
    rw [Nat.cast_add]
    calc
      _ ≤ (2*(A : ℝ)) * (packetVolume p : ℝ) * fee p + native.ordinary * (packetVolume p : ℝ) * fee p :=
        add_le_add overhead localPart
      _ = (2*(A : ℝ) + native.ordinary) * ((packetVolume p : ℝ) * fee p) := by ring
      _ ≤ L * ((packetVolume p : ℝ) * fee p) :=
        mul_le_mul_of_nonneg_right (by dsimp [L]; linarith)
          (mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le)
      _ = _ := by ring
  have descends (p q : Packet) (present : q ∈ f.calls p) :
      native.descent * Real.sqrt (packetLogWidth p) ≤ packetLogWidth p - packetLogWidth q := by
    rw [issued] at present
    by_cases wide : native.cutoff < p.n
    · exact native.drop p wide q (by simpa only [if_pos wide] using present)
    · simp [wide] at present
  have feeRoot (p : Packet) : fee p ≤ Real.exp (1/24) * Real.sqrt (2+p.n) := by
    have z0 : 0 ≤ Real.log (2+(p.n:ℝ)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) p.n])
    have logBound : packetLogWidth p ≤ 1 + Real.log (2+(p.n:ℝ)) := max_le (by linarith) (by linarith)
    have base1 : (1:ℝ) ≤ 2+p.n := by linarith [Nat.cast_nonneg (α := ℝ) p.n]
    have base0 : (0:ℝ) < 2+p.n := zero_lt_one.trans_le base1
    have power : (2+(p.n:ℝ)) ^ (1/24:ℝ) ≤ Real.sqrt (2+p.n) := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_le base1 (by norm_num)
    calc
      _ ≤ Real.exp (1/24) * (2+p.n) ^ (1/24:ℝ) := by
        rw [Real.rpow_def_of_pos base0, ← Real.exp_add]
        apply Real.exp_le_exp.mpr
        linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left power (Real.exp_pos _).le
  obtain ⟨C,Cpos,hclock⟩ := f.sharpClock native.descent_pos native.excess_nonneg
    (L := L*Real.exp (1/24)) (mul_nonneg L0 (Real.exp_pos _).le) descends
    (fun p => by
      rw [issued]
      by_cases wide : native.cutoff < p.n
      · have hscale : packetScale = AdaptiveTape.InterchangeNativePacketStep.packetScale := rfl
        have hlog : packetLogWidth = AdaptiveTape.InterchangeNativePacketStep.packetLogWidth := rfl
        simpa only [if_pos wide, hscale, hlog] using native.charge p wide
      · simp only [if_neg wide, List.map_nil, List.sum_nil]
        unfold packetScale
        positivity)
    (fun p => by
      have chargeTime : (f.time p : ℝ) ≤
          (↑(A*(packetVolume p+1) + (if native.cutoff < p.n then native.work p else 0)) : ℝ) +
          (((f.calls p).map f.time).sum : ℕ) := by exact_mod_cast time p
      apply chargeTime.trans (add_le_add ?_ le_rfl)
      calc
        _ ≤ L * (packetVolume p : ℝ) * fee p := cost native.work (fun _ => le_max_left _ _) p
        _ ≤ L * (packetVolume p : ℝ) * (Real.exp (1/24) * Real.sqrt (2+p.n)) :=
          mul_le_mul_of_nonneg_left (feeRoot p) (mul_nonneg L0 (Nat.cast_nonneg _))
        _ = L * Real.exp (1/24) * packetScale p := by unfold packetScale; ring)
  let cells (p : Packet) := A*(packetVolume p+1) +
    (if native.cutoff < p.n then max (native.cells p) (native.stack p) else 0)
  obtain ⟨D,D0,harena⟩ := f.sharpArena cells native.descent_pos native.growth_nonneg L1 descends
    (fun p q present => by
      rw [issued] at present
      by_cases wide : native.cutoff < p.n
      · exact native.inflate p wide q (by simpa only [if_pos wide] using present)
      · simp [wide] at present)
    (cost (fun p => max (native.cells p) (native.stack p)) (fun _ => le_max_right _ _)) space
  exact ⟨f,C,D,Cpos,D0,hclock,harena⟩

#print axioms NativePacketStep.compile

open PhysicalWalsh.GatherProgram in
/-- The one native command used by the position gather and scatter.
Its cutoff and bounds are on the actual address width. -/
structure InterchangeProgram where
  frames : PacketFrames
  packetTimeConstant : ℝ
  packetSpaceConstant : ℝ
  packetTimeConstant_pos : 0 < packetTimeConstant
  packetSpaceConstant_nonneg : 0 ≤ packetSpaceConstant
  packetTime : ∀ p, (frames.time p : ℝ) ≤ packetTimeConstant * (packetVolume p : ℝ) *
    Real.sqrt (2 + p.n) * Real.exp (packetTimeConstant *
      adaptiveSharpTargetPenalty (Real.log (2 + p.n)))
  packetSpace : ∀ p, (frames.arena p : ℝ) ≤
    packetSpaceConstant * (packetVolume p : ℝ) * (2 + p.n) ^ (1 / 12 : ℝ)
  native : Cmd
  time : ℕ → ℕ
  space : ℕ → ℕ
  run : NativeAt native (fun q : NativeInput 1024 => time q.val.k)
    (fun q => space q.val.k) (fun q => flatBitPullback q.val.positions)
  timeConstant : ℝ
  spaceConstant : ℝ
  timeConstant_pos : 0 < timeConstant
  spaceConstant_nonneg : 0 ≤ spaceConstant
  timeBound : ∀ᶠ k : ℕ in atTop, (time k : ℝ) ≤
    timeConstant * (nativeVolume k : ℝ) * Real.sqrt (2 + k) *
      Real.exp (timeConstant * adaptiveSharpTargetPenalty (Real.log (2 + k)))
  spaceBound : ∀ᶠ k : ℕ in atTop, (space k : ℝ) ≤
    spaceConstant * (nativeVolume k : ℝ) * (2 + k) ^ (1 / 12 : ℝ)

open PhysicalWalsh.GatherProgram in
theorem InterchangeProgram.positionTask (p : InterchangeProgram) :
    PositionTaskAt 1024 (fun k => p.time k + PhysicalWalsh.Odd.volume k)
      (fun k => p.space k + PhysicalWalsh.Odd.volume k) :=
  (positionRunsAtBudget_of_native p.run).task

/-- The allowance charged to the packed payload for the subpolynomial part
of the rectangle clock. The square-root factor is charged by the row scan. -/
noncomputable def InterchangeProgram.rectangleInflation (p : InterchangeProgram) (n : ℕ) : ℕ :=
  ⌈Real.exp (p.packetTimeConstant * adaptiveSharpTargetPenalty (Real.log (2 + n)))⌉₊

/-- A pointwise clock bound for the actual closed rectangle. The payload
allowance covers both the serialized header and the realized stripe width. -/
theorem InterchangeProgram.rectangleHalfRate (p : InterchangeProgram) :
    ∃ C : ℕ, ∀ x : Packet, 0 < x.rows.count → ∀ l : ℕ,
      (x.w + 1 + x.description.count) * p.rectangleInflation x.n ≤ l →
      (p.frames.time x : ℝ) + 1 ≤
        C * ((x.rows.count : ℝ) * l * ((x.n : ℝ) + 1) ^ (1 / 2 : ℝ)) := by
  refine ⟨⌈2 * p.packetTimeConstant⌉₊ + 1, ?_⟩
  intro x hx l hfit
  let L := x.w + 1 + x.description.count
  let F := p.rectangleInflation x.n
  let a := Real.sqrt ((x.n : ℝ) + 1)
  have hp := p.packetTimeConstant_pos
  have ha₀ : 0 ≤ a := Real.sqrt_nonneg _
  have hv : packetVolume x ≤ x.rows.count * L := by
    change x.rows.count * (x.w + 1) + x.description.count ≤
      x.rows.count * (x.w + 1 + x.description.count)
    calc
      _ ≤ x.rows.count * (x.w + 1) + x.rows.count * x.description.count :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left _ hx) _
      _ = _ := (Nat.mul_add _ _ _).symm
  have hs : Real.sqrt (2 + (x.n : ℝ)) ≤ 2 * a := by
    calc
      _ ≤ Real.sqrt (4 * ((x.n : ℝ) + 1)) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) x.n])
      _ = _ := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by norm_num]
  have hf : Real.exp (p.packetTimeConstant * adaptiveSharpTargetPenalty (Real.log (2 + x.n))) ≤ F :=
    Nat.le_ceil _
  have hfpos : 0 < F := by
    exact_mod_cast (Real.exp_pos _ |>.trans_le hf)
  have hl : 0 < L := by dsimp [L]; omega
  have hlpos : 0 < l := (Nat.mul_pos hl hfpos).trans_le hfit
  have hcast : (L : ℝ) * F ≤ l := by exact_mod_cast hfit
  have ht : (p.frames.time x : ℝ) ≤
      (2 * p.packetTimeConstant) * ((x.rows.count : ℝ) * l * a) := by
    calc
      _ ≤ p.packetTimeConstant * (packetVolume x : ℝ) * Real.sqrt (2 + (x.n : ℝ)) *
          Real.exp (p.packetTimeConstant * adaptiveSharpTargetPenalty (Real.log (2 + x.n))) := p.packetTime x
      _ ≤ p.packetTimeConstant * ((x.rows.count : ℝ) * L) * (2 * a) * F := by
        have hvol : (packetVolume x : ℝ) ≤ (x.rows.count : ℝ) * L := by exact_mod_cast hv
        gcongr
      _ = (2 * p.packetTimeConstant) * ((x.rows.count : ℝ) * ((L : ℝ) * F) * a) := by ring
      _ ≤ _ := by gcongr
  have one : (1 : ℝ) ≤ (x.rows.count : ℝ) * l * a := by
    have hn : (1 : ℝ) ≤ (x.rows.count : ℝ) := by exact_mod_cast hx
    have hm : (1 : ℝ) ≤ (l : ℝ) := by exact_mod_cast hlpos
    have ha : 1 ≤ a := by
      simpa only [a, Real.sqrt_one] using
        Real.sqrt_le_sqrt (le_add_of_nonneg_left (Nat.cast_nonneg (α := ℝ) x.n) :
          (1 : ℝ) ≤ (x.n : ℝ) + 1)
    exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hn hm) ha
  rw [← Real.sqrt_eq_rpow]
  push_cast
  change (p.frames.time x : ℝ) + 1 ≤
    ((⌈2 * p.packetTimeConstant⌉₊ : ℕ) + (1 : ℝ)) * ((x.rows.count : ℝ) * l * a)
  have hC := mul_le_mul_of_nonneg_right (Nat.le_ceil (2 * p.packetTimeConstant))
    (zero_le_one.trans one)
  linarith only [ht, one, hC]

#print axioms InterchangeProgram.rectangleHalfRate

open PhysicalWalsh.GatherProgram in
/-- Emit the width-selected recursive interchange on the binary boundary.
Use the same emitted child list for permutation semantics, strict descent,
and the time/visited-space charge. The pinned call ABI includes all position
tables admitted from CRT permutations and Walsh gather/scatter. -/
private theorem marshalPositionProgram (frames : PacketFrames) (C D : ℝ)
    (hC : 0 < C) (hD : 0 ≤ D)
    (ht : ∀ p, (frames.time p : ℝ) ≤ C * (packetVolume p : ℝ) * Real.sqrt (2 + p.n) *
      Real.exp (C * adaptiveSharpTargetPenalty (Real.log (2 + p.n))))
    (hs : ∀ p, (frames.arena p : ℝ) ≤ D * (packetVolume p : ℝ) * (2 + p.n) ^ (1 / 12 : ℝ)) :
    Nonempty InterchangeProgram := by
  let F := PositionSharpRate.opcode C
  let G := PositionSharpRate.table C
  have Fpos : ∀ k, 1 ≤ F k := PositionSharpRate.opcode_positive hC.le
  have Fmono : Monotone F := PositionSharpRate.opcode_mono hC.le
  have area (p : Packet) : 0 < p.rows.count := by
    have good : Strip.Dims.solid (p.P ++ p.G ++ p.B) := fun d hd => (p.admissible d hd).1
    rw [Strip.Dims.solid_cat, Strip.Dims.solid_cat] at good
    have field : 0 < Strip.Dims.room (Adic.field 2 p.n) :=
      Strip.Dims.wide _ (fun d hd => (Loom.ivory (by decide : 2 ≤ 2) d hd).1)
    simp only [Packet.rows, Loom.stock, Loom.Path, Strip.Series.count_cart, Strip.Dims.space]
    exact Nat.mul_pos (Strip.Dims.wide _ good.1.1) (Nat.mul_pos field
      (Nat.mul_pos (Strip.Dims.wide _ good.1.2) (Nat.mul_pos field (Strip.Dims.wide _ good.2))))
  have massBound (p : Packet) : packetVolume p ≤ p.mass 1 := by
    simp only [packetVolume, AdaptivePacketDirect.volume, Packet.mass, InterchangeROMBinary.charge,
      pow_one, Nat.mul_add, Nat.mul_one]
    have desc := Nat.le_mul_of_pos_left p.description.count (area p)
    omega
  have physical : Effective.RectClockAtRate (.tie frames.body) (fun k => (F k : ℝ)) := by
    refine ⟨frames.time, ⌈C⌉₊ + 1, command_contract (.tie frames.body) from
      Space.BoundedTask.forget ⟨.tie frames.body, frames.close⟩, fun p => ?_⟩
    have volume : (packetVolume p : ℝ) ≤ (p.mass 1 : ℝ) := by exact_mod_cast massBound p
    have ceilBound : PositionSharpRate.rectangle C p.n ≤ (F p.n : ℝ) := Nat.le_ceil _
    have realTime : (frames.time p : ℝ) ≤ C * (p.mass 1 : ℝ) * F p.n := by
      calc
        _ ≤ C * (packetVolume p : ℝ) * PositionSharpRate.rectangle C p.n := by
          simpa only [PositionSharpRate.rectangle, PositionSharpRate.penalty, mul_assoc] using ht p
        _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left volume hC.le) ceilBound
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) (by positivity)
    have one : (1 : ℝ) ≤ (p.mass 1 : ℝ) * F p.n := by
      have hv : 1 ≤ p.mass 1 :=
        (area p).trans_le ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_right ..))
      exact one_le_mul_of_one_le_of_one_le (by exact_mod_cast hv) (by exact_mod_cast Fpos p.n)
    have ceil : C ≤ (⌈C⌉₊ : ℝ) := Nat.le_ceil _
    have time := add_le_add (realTime.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ceil (Nat.cast_nonneg _)) (Nat.cast_nonneg _))) one
    push_cast
    exact time.trans_eq (by ring)
  obtain ⟨dispatch, dispatchRun⟩ := PositionProgram.opcodeAtRate_of_rectangle Fpos Fmono physical
  have tableRun : PositionRows.RowCommand.GroupedRunsAtRate (PositionProgram.tableCmd dispatch) G :=
    PositionProgram.tableGroupedAtRate Fpos Fmono dispatchRun
  obtain ⟨e, fits⟩ := PositionSharpRate.table_high hC.le
  obtain ⟨a, b, K, native⟩ := PhysicalWalsh.GatherProgram.nativeRunsAtRate
    (PositionSharpRate.table_positive hC.le) (PositionProgram.tableCmd dispatch) tableRun e fits 1024
  obtain ⟨A, hA, sharp⟩ := PositionSharpRate.table_sharp hC.le
  let B : ℝ := max (C+1) ((a + b + 3 : ℕ) * A)
  let time (k : ℕ) := (payloadBits a k + payloadBits b k + 1) * nativeVolume k +
    nativeVolume k * (G k + 1)
  refine ⟨{
    frames := frames
    packetTimeConstant := C
    packetSpaceConstant := D
    packetTimeConstant_pos := hC
    packetSpaceConstant_nonneg := hD
    packetTime := ht
    packetSpace := hs
    native := PositionCmd.positionCmd K a b (PositionProgram.tableCmd dispatch)
    time := time
    space := nativeVolume
    run := native
    timeConstant := B
    spaceConstant := 1
    timeConstant_pos := (by linarith : 0 < C+1).trans_le (le_max_left ..)
    spaceConstant_nonneg := zero_le_one
    timeBound := ?_
    spaceBound := ?_
  }⟩
  · filter_upwards [sharp] with k bound
    have lpos : 1 ≤ G k := PositionSharpRate.table_positive hC.le k
    have lg : Nat.clog 2 (k+1) ≤ G k := by
      change Nat.clog 2 (k+1) ≤ (1 + Nat.clog 2 (k+1)) * F k
      exact (show Nat.clog 2 (k+1) ≤ 1 + Nat.clog 2 (k+1) by omega).trans
        (Nat.le_mul_of_pos_right _ (Fpos k))
    have gather : payloadBits a k + payloadBits b k + 1 ≤ (a+b+1) * G k := by
      unfold payloadBits
      simpa only [Nat.add_mul, Nat.one_mul, Nat.add_assoc] using
        Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left a lg) (Nat.mul_le_mul_left b lg)) lpos
    have total : time k ≤ (a+b+3) * nativeVolume k * G k := by
      unfold time
      calc
        _ ≤ ((a+b+1) * G k) * nativeVolume k + nativeVolume k * (G k + G k) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ gather) (Nat.mul_le_mul_left _ (Nat.add_le_add_left lpos _))
        _ = _ := by ring
    have htotal : (time k : ℝ) ≤ (a+b+3 : ℕ) * (nativeVolume k : ℝ) * (G k : ℝ) := by exact_mod_cast total
    have hexp : Real.exp ((C+1) * PositionSharpRate.penalty k) ≤
        Real.exp (B * PositionSharpRate.penalty k) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left ..) (PositionSharpRate.penalty_nonneg k))
    calc
      _ ≤ (a+b+3 : ℕ) * (nativeVolume k : ℝ) *
          (A * Real.sqrt (2+k) * Real.exp ((C+1) * PositionSharpRate.penalty k)) :=
        htotal.trans (mul_le_mul_of_nonneg_left bound (by positivity))
      _ = ((a+b+3 : ℕ) * A) * (nativeVolume k : ℝ) * Real.sqrt (2+k) *
          Real.exp ((C+1) * PositionSharpRate.penalty k) := by ring
      _ ≤ _ := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _))
          hexp (Real.exp_pos _).le (by positivity)
  · exact Filter.Eventually.of_forall fun k => by
      rw [one_mul]
      exact le_mul_of_one_le_right (Nat.cast_nonneg _)
        (Real.one_le_rpow (show (1 : ℝ) ≤ 2+k by linarith [Nat.cast_nonneg (α := ℝ) k])
          (by norm_num : 0 ≤ (1 / 12 : ℝ)))

#print axioms marshalPositionProgram

/-- Assemble the interchange program from a certified native step without
using the legacy unconditional emitter. The producer can live downstream of
this module, while retaining the compiler's exact call list and rates. -/
theorem programOfNativeStep (native : AdaptiveTape.InterchangeNativePacketStep.Step) :
    Nonempty InterchangeProgram := by
  obtain ⟨frames, C, D, hC, hD, ht, hs⟩ := NativePacketStep.compile native
  exact marshalPositionProgram frames C D hC hD ht hs

#print axioms programOfNativeStep

end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
