/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeCompiler
import OAI.Computability.NearSquareRoot.FixedCandidateCRTBatchEffective
import OAI.Computability.NearSquareRoot.CRTControlledEffectiveMaskRows
import OAI.Computability.NearSquareRoot.SynchronizedPermutationSweepEffectiveMask
import OAI.Computability.NearSquareRoot.InterchangeROMBinaryWidth

/-! Control-mask rows evaluated with the adaptive interchange clock. -/

namespace AdaptiveTape.MultiplierWorkDraft

open OAI.Computability.IntegerMultiplication Code Strip Strip.Dims Loom Adic Staff
open OAI.Computability.NearSquareRoot Controlled Controlled.Effective Packed
open Controlled.Reflections NamedPacked
open InterchangeROMBinary hiding width

open private tileEmpty from OAI.Computability.NearSquareRoot.CRTControlledEffectiveHighRow

/-- The row's accounting payload covers the actual control-packet header and
the subpolynomial part of its rectangle time. -/
theorem InterchangeProgram.fixedHighMask {X : Type} {r : Regime X} {l : X → ℕ}
    (p : InterchangeProgram) (A H i : X → ℕ) (hA : r.Has (tally ∘ A))
    {U : X → Type} (u : (x : X) → Series (U x))
    (ctrl : (x : X) → Block 2 (A x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3*cap (i x) (H x) 0+1)*(32*i x) ≤ 2^width (H x) 0)
    (mask : (fixedRowRegime r A hA).Has fun w => List.ofFn (ctrl w.1 w.2))
    (z : ∀ x, (u x).count ≤ l x)
    (fit : ∀ x, ((u x).count + 1 + (header (extent H (fun _ => 0) i x) [] [] []).count) *
      p.rectangleInflation (extent H (fun _ => 0) i x) ≤ l x)
    (f : (x : X) → Block 2 (A x + cap (i x) (H x) 0 + cap (i x) (H x) 0) → U x → Bead) :
    let h := extent H (fun _ => 0) i
    let n x := 0 + h x + 0 + h x + 0
    let join x := prefixRowJoin (A x) 0 (h x) 0 0
    let rr := fixedRowRegime r A hA
    let leaf (x : X) (a : Block 2 (A x + h x + h x)) := strip (u x) (f x a)
    let perm x := flatMask (H := H x) (A x) 0 0 (ctrl x)
    ∃ c, BreezeAt c (Spindle.modes (h ∘ Sigma.fst) (τ := 1/2)) rr
      (fun w => (line 2 (n w.1)).count) (l ∘ Sigma.fst)
      (fun w => Tree.fork (rr.header w) (stripe (line 2 (n w.1)) fun b => leaf w.1 ((join w.1).cast (w.2,b))))
      (fun w => stripe (line 2 (n w.1)) fun b => leaf w.1 (perm w.1 ((join w.1).cast (w.2,b)))) := by
  let h := extent H (fun _ => 0) i
  let n x := 0 + h x + 0 + h x + 0
  let join x := prefixRowJoin (A x) 0 (h x) 0 0
  let rr := fixedRowRegime r A hA
  let W := Sigma (fun x => Block 2 (A x))
  let v (w : W) (lo : Block 2 (n w.1)) := (join w.1).cast (w.2,lo)
  let P : W → Tape := fun _ => field 2 0
  let k : W → ℕ := h ∘ Sigma.fst
  let payload := (w : W) → SpanKey (P w) (P w) (P w) (Block 2 (k w)) → U w.1 → Bead
  let good (w : W) d (hd : d ∈ P w ++ P w ++ P w) : 2 ≤ d ∧ d ≤ Net.Shuttle.base := by
    simp [P, field] at hd
  let count (w : W) := (stock 2 (P w) (P w) (P w) (k w)).count
  let rect (c : Cmd) (ρ : ℝ) := c = .tie p.frames.body ∧ ∀ a : payload,
    ∃ d C : ℕ, ∀ w,
      (p.frames.time (PacketFrames.stripePacket k P P P good (fun w => u w.1) a w) : ℝ) + 1 ≤
        C * runrate (Spindle.modes k (τ := ρ)) rr count (l ∘ Sigma.fst) d w
  have hzero : rr.Has (tally ∘ fun _ => 0) := Regime.fixed (tally 0)
  have empty : Told rr P := Told.carrier (q := 2) (by decide) (fun _ => 0) hzero
  have hk : rr.Has (tally ∘ k) := fixedRowGlobal A hA hc
  have swap : RectangleProgram (r := rr) (l := l ∘ Sigma.fst) rect P P P
      (fun w => u w.1) k :=
    p.frames.rectangleTemplate k P P P hk empty empty empty good _ _ (fun w => z w.1)
  have price : rect (.tie p.frames.body) (1/2) := by
    obtain ⟨C, bounded⟩ := p.rectangleHalfRate
    refine ⟨rfl, fun a => ⟨0, C, fun w => ?_⟩⟩
    let packet := PacketFrames.stripePacket k P P P good (fun w => u w.1) a w
    have st : Station rr (fun w => stock 2 (P w) (P w) (P w) (k w)) :=
      empty.station.product ((terminal (p := 2) (by decide) k hk).product
        (empty.station.product ((terminal (p := 2) (by decide) k hk).product empty.station)))
    have bound := bounded packet (st.1 w) (l w.1) (fit w.1)
    apply bound.trans
    unfold runrate mass
    simp only [Function.comp_apply, pow_zero]
    change (C : ℝ) * ((count w : ℝ) * l w.1 * ((k w : ℝ) + 1) ^ (1/2 : ℝ)) ≤ _
    simp only [Spindle.modes, Nat.cast_add, Nat.cast_one]
    gcongr
    linarith
  have trace := fixedPrefixTrace (r := rr) (fun _ => 0) hzero
  have ready : Strip.Trace rr (fun _ => line 2 0) (fun w _ => send (List.ofFn (ctrl w.1 w.2))) :=
    trace.tune (onboard_small _ trace.meter _ mask)
  obtain ⟨t, run⟩ := flatControlledTemplate rect (H ∘ Sigma.fst) (i ∘ Sigma.fst)
    (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun w => u w.1) (fun w _ => ctrl w.1 w.2)
    hk (fixedRowGlobal A hA shape) (fun w => sparse w.1)
    hzero hzero hzero swap ready (fun w => z w.1) (fun w b => f w.1 (v w b))
  have act (w : W) (b : Block 2 (n w.1)) :
      v w (flatMask 0 0 0 (fun _ => ctrl w.1 w.2) b) =
        flatMask (A w.1) 0 0 (ctrl w.1) (v w b) := by
    simpa only [v,join,h,extent,tileEmpty,Nat.add_zero] using prefixRowJoin_mask (A := A w.1) (p := 0)
      (g := 0) (s := 0) (H := H w.1) (ctrl w.1) w.2 b
  dsimp only
  refine ⟨t.eval (.tie p.frames.body), ?_⟩
  convert run (.tie p.frames.body) (1/2) (by norm_num) price using 1 <;> try rfl
  funext w
  apply congrArg (stripe _)
  funext b
  exact congrArg (fun a => strip (u w.1) (f w.1 a)) (act w b).symm

#print axioms InterchangeProgram.fixedHighMask

open PhysicalWalsh.XorWindow MaskRowCommand in
/-- Run the generated mask on all high prefixes. Each row's proved time
also bounds its workspace. The supplied volume pays for both the packed
payload allowance and the low reserve used by the row scanner. -/
theorem InterchangeProgram.reservedMaskRows {X : Type} {r : Regime X} {l : X → ℕ}
    (p : InterchangeProgram) (A H i : X → ℕ) (hA : r.Has (tally ∘ A))
    {U : X → Type} (u : (x : X) → Series (U x))
    (ctrl : (x : X) → Block 2 (A x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3*cap (i x) (H x) 0+1)*(32*i x) ≤ 2^width (H x) 0)
    (mask : (fixedRowRegime r A hA).Has fun w => List.ofFn (ctrl w.1 w.2))
    (z : ∀ x, (u x).count ≤ l x)
    (fit : ∀ x, ((u x).count + 1 + (header (extent H (fun _ => 0) i x) [] [] []).count) *
      p.rectangleInflation (extent H (fun _ => 0) i x) ≤ l x)
    (f : (x : X) → Block 2 (A x + cap (i x) (H x) 0 + cap (i x) (H x) 0) → U x → Bead) :
    let h := extent H (fun _ => 0) i
    let K x := A x + h x + h x
    ∃ c : Cmd, ∃ D : ℕ, ∀ {Y : Type}
      (pick : Y → X) (B m Q factor : Y → ℕ),
      (∀ y, r.scale (pick y) ≤ Q y) → (∀ y, 0 < m y) →
      (∀ y, l (pick y) = 2^(B y)*m y) → (∀ y, payloadBits D (Q y) ≤ B y) →
      (∀ y, 2*Spindle.modes h (τ := 1/2) (pick y) ≤ factor y) → (∀ y, factor y ≤ 2^(A (pick y))) →
      let V y := 2^(K (pick y)+B y)*m y
      EffectiveBoundedTask.Runs c (fun y => V y*(factor y+1)) V
        (together r.header (cloth (fun x => line 2 (K x)) u f) ∘ pick)
        (cloth (fun x => line 2 (K x)) u (fun x a => f x (flatMask (A x) 0 0 (ctrl x) a)) ∘ pick) := by
  intro h K
  let n (x : X) := 0 + h x + 0 + h x + 0
  let view x := prefixRowJoin (A x) 0 (h x) 0 0
  let perm x := flatMask (H := H x) (A x) 0 0 (ctrl x)
  let src x := rowInput (view x) (f x)
  let dst x := rowInput (view x) (f x ∘ perm x)
  have hn : r.Has (tally ∘ n) := by
    have add := (hc.pair hc).ez (Easy.append (X := Unit))
    convert add using 1
    funext x
    simp only [Function.comp_apply,n,h,tally,Nat.zero_add,Nat.add_zero,List.replicate_add]
  obtain ⟨c, run⟩ := p.fixedHighMask A H i hA u ctrl hc shape sparse mask z fit f
  have step : LocalRowsAt r A n hA u src dst l (Spindle.modes h (τ := 1/2)) c := by
    simpa only [LocalRowsAt,src,dst,rowInput_lookup,Function.comp_def,Spindle.modes,h,n,view,perm] using run
  obtain ⟨D, go⟩ := windowRowsOnNamed r A n hA hn u src dst z step
  refine ⟨windowRowsCmd r A n hA hn u src dst c, D, fun {Y} pick B m Q factor scale pos packed low rate high => ?_⟩
  have out := go pick B m Q factor (fun y => (packed y).le) scale pos low rate high
  apply PhysicalWalsh.AgendaOps.conform out
  · intro y; simp only [PhysicalWalsh.XorReserve.volume,n,K,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
  · intro y; simp only [PhysicalWalsh.XorReserve.volume,n,K,Nat.zero_add,Nat.add_zero,Nat.add_assoc]
  · intro y
    change Tree.fork _ (store _ (rowInput _ _)) = Tree.fork _ _
    exact congrArg (Tree.fork _) (store_input (u (pick y)) (view (pick y)) (f (pick y)))
  · intro y
    exact store_input (u (pick y)) (view (pick y)) (f (pick y) ∘ perm (pick y))

#print axioms InterchangeProgram.reservedMaskRows

open EffectiveBoundedTask in
/-- Group the suffix into the payload, apply the adaptive mask, and restore
the original native record boundaries with the same time and space budgets. -/
theorem InterchangeProgram.nativeReservedMask {X : Type} {r : Regime X}
    (p : InterchangeProgram) (A H i B m : X → ℕ)
    (hA : Realizes r A) (hB : Realizes r B)
    {U : X → Type} (u : (x : X) → Series (U x))
    (ctrl : (x : X) → Block 2 (A x) → Fin (i x) → Bool)
    (hc : Realizes r (extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3*cap (i x) (H x) 0+1)*(32*i x) ≤ 2^width (H x) 0)
    (mask : (fixedRowRegime r A hA).Has fun w => List.ofFn (ctrl w.1 w.2))
    (hm : ∀ x, 0 < m x) (hu : ∀ x, (u x).count ≤ m x)
    (fit : ∀ x, (2^(B x)*(u x).count + 1 + (header (extent H (fun _ => 0) i x) [] [] []).count) *
      p.rectangleInflation (extent H (fun _ => 0) i x) ≤ 2^(B x)*m x)
    (f : (x : X) → Block 2 (A x + cap (i x) (H x) 0 + cap (i x) (H x) 0 + B x) → U x → Bead) :
    let h := extent H (fun _ => 0) i
    let n x := A x + h x + h x
    let k x := n x + B x
    ∃ D : ℕ, ∀ {P : Type} [Primcodable P] {Y : P → Type} (pick : ∀ j, Y j → X)
      (Q factor S : ∀ j, Y j → ℕ),
      (∀ j y, r.scale (pick j y) ≤ Q j y) → (∀ j y, payloadBits D (Q j y) ≤ B (pick j y)) →
      (∀ j y, 2*Spindle.modes h (τ := 1/2) (pick j y) ≤ factor j y) →
      (∀ j y, factor j y ≤ 2^(A (pick j y))) →
      let V j y := 2^(k (pick j y))*m (pick j y)
      (∀ j y, V j y ≤ S j y) →
      Family (fun j y => V j y*(factor j y+1)) S
        (fun j => together r.header (cloth (fun x => line 2 (k x)) u f) ∘ pick j)
        (fun j => cloth (fun x => line 2 (k x)) u (fun x a => f x (flatMask (A x) 0 (B x) (ctrl x) a)) ∘ pick j) := by
  intro h n k
  let mid x := (line 2 (B x)).cart (u x)
  let leaf x (a : Block 2 (n x)) (z : Block 2 (B x) × U x) := f x ((tile 2 (n x) (B x)).cast (a,z.1)) z.2
  have len (x : X) : (mid x).count ≤ 2^(B x)*m x := by
    simp only [mid, Series.count_cart, lineSize]
    exact Nat.mul_le_mul_left _ (hu x)
  have covers (x : X) : ((mid x).count + 1 + (header (h x) [] [] []).count) *
      p.rectangleInflation (h x) ≤ 2^(B x)*m x := by
    simpa only [mid, Series.count_cart, lineSize] using fit x
  obtain ⟨c, d, sweep⟩ := p.reservedMaskRows A H i hA mid ctrl hc shape sparse mask len covers leaf
  obtain ⟨e, restore⟩ := nativePreparedMaskFamilyAt A H i B m hA hB u ctrl hc hm hu f
  refine ⟨max d e, ?_⟩
  intro P inst Y pick Q factor S scale low rate high V room
  have reserve (a : ℕ) (ha : a ≤ max d e) (j : P) (y : Y j) :
      payloadBits a (Q j y) ≤ B (pick j y) :=
    (Nat.mul_le_mul_right _ ha).trans (low j y)
  apply restore pick Q factor S scale (reserve e (le_max_right ..)) room
  apply Family.fixed_run c
  intro j
  exact (sweep (pick j) (B ∘ pick j) (m ∘ pick j) (Q j) (factor j) (scale j) (fun y => hm (pick j y))
    (fun _ => rfl) (reserve d (le_max_left ..) j) (rate j) (high j)).mono
      (fun _ => le_rfl) (room j)

#print axioms InterchangeProgram.nativeReservedMask

open FixedCandidate.CRTKernel Space in
/-- Apply the adaptive mask to the literal CRT batch seed and grouped cloth.
The placement and inverse placement run in the enclosing CRT command. -/
theorem InterchangeProgram.crtGroupedMask {X : Type} (p : InterchangeProgram) (batch : X → Batch)
    {U : X → Type} (u : (x : X) → Series (U x)) (f : (x : X) → (batch x).Address → U x → Bead)
    (sizeBound : Dom (fun x => (batch x).k) (fun x => size (batch x).seed))
    (m : X → ℕ) (hm : ∀ x, 0 < m x) (hu : ∀ x, (u x).count ≤ m x)
    (fit : ∀ x, (2^(batch x).low*(u x).count + 1 +
        (header (Packed.cap (batch x).b ((batch x).G-1) 0) [] [] []).count) *
      p.rectangleInflation (Packed.cap (batch x).b ((batch x).G-1) 0) ≤ 2^(batch x).low*m x) :
    ∃ D : ℕ, ∀ {Y : Type} (pick : Y → X) (factor : Y → ℕ),
      (∀ y, payloadBits D (batch (pick y)).k ≤ (batch (pick y)).low) →
      (∀ y, 2*Spindle.modes (fun x => Packed.cap (batch x).b ((batch x).G-1) 0) (τ := 1/2) (pick y) ≤
        factor y) → (∀ y, factor y ≤ 2^(batch (pick y)).A) →
      let V y := 2^((batch (pick y)).high+(batch (pick y)).low)*m (pick y)
      BoundedTask (fun y => V y*(factor y+1)) V
        (together (fun x => send (batch x).seed) (group batch u (placed batch f)) ∘ pick)
        (group batch u (switched batch f) ∘ pick) := by
  let A x := (batch x).A
  let H x := (batch x).G-1
  let i x := (batch x).b
  let B x := (batch x).low
  let n x := (batch x).high
  let mid x := (line 2 (B x)).cart (u x)
  let ctrl x := (batch x).controller
  let leaf x (a : Block 2 (n x)) (z : Block 2 (B x) × U x) :=
    placed batch f x ((prefixView rfl).cast (a,z.1)) z.2
  obtain ⟨hA, _, hc, shape, mask⟩ := seedReads batch sizeBound
  have len (x : X) : (mid x).count ≤ 2^(B x)*m x := by
    simp only [mid, Series.count_cart, lineSize]
    exact Nat.mul_le_mul_left _ (hu x)
  have covers (x : X) : ((mid x).count + 1 + (header (Packed.cap (i x) (H x) 0) [] [] []).count) *
      p.rectangleInflation (Packed.cap (i x) (H x) 0) ≤ 2^(B x)*m x := by
    simpa only [mid, Series.count_cart, lineSize] using fit x
  obtain ⟨_, D, run⟩ := p.reservedMaskRows A H i hA mid ctrl hc shape (fun x => (batch x).sparse) mask len covers leaf
  refine ⟨D, fun {Y} pick factor low rate high => ?_⟩
  have sweep := run pick (B ∘ pick) (m ∘ pick) (fun y => (batch (pick y)).k) factor
    (fun _ => le_rfl) (fun y => hm (pick y)) (fun _ => rfl) low rate high
  apply sweep.task.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  intro y
  apply congrArg (stripe _)
  funext a
  apply congrArg (strip _)
  funext z
  let x := pick y
  exact congrArg (fun v => placed batch f x v z.2)
    (flatMask_suffix (p := A x) (i := i x) (H := H x) (g := 0) (B := B x) (ctrl x) a z.1).symm

#print axioms InterchangeProgram.crtGroupedMask

end AdaptiveTape.MultiplierWorkDraft
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
