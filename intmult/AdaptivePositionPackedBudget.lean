/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.CRTPositionNamedOpcode
import OAI.Computability.NearSquareRoot.CRTControlledEffectiveRectRate

/-! The packed position compiler with a monotone rate depending on the
actual width of each rectangle. -/

namespace OAI.Computability.NearSquareRoot.Controlled.Effective

open IntegerMultiplication Code Strip Strip.Dims Loom Adic Packed NamedPacked InterchangeROMBinary

noncomputable section

def ProgramAtRate {X : Type} (rect : Cmd → (ℕ → ℝ) → Prop) (width : X → ℕ)
    (r : Regime X) (n l : X → ℕ) (u v : X → Tree) : Prop :=
  ∃ t : Template, ∀ c (F : ℕ → ℝ), (∀ k, 1 ≤ F k) → Monotone F → rect c F →
    BreezeAt (t.eval c) (F ∘ width) r n l u v

namespace ProgramAtRate

variable {X : Type} {rect : Cmd → (ℕ → ℝ) → Prop} {width n l : X → ℕ}
  {r : Regime X} {u v w : X → Tree}

theorem fixed (h : Breeze (Spindle.modes width (τ := 0)) r n l u v) :
    ProgramAtRate rect width r n l u v := by
  obtain ⟨c, run⟩ := BreezeAt.exists_of_breeze h
  refine ⟨.fixed c, fun _ _ positive _ _ => run.raise fun x => ?_⟩
  simpa only [Spindle.modes, Real.rpow_zero, Function.comp_apply] using positive (width x)

theorem ofRip (h : Rip r n l u v) : ProgramAtRate rect width r n l u v :=
  fixed (Strip.Breeze.launch h (Spindle.belly _ le_rfl))

theorem next (h : ProgramAtRate rect width r n l u v) (g : ProgramAtRate rect width r n l v w) :
    ProgramAtRate rect width r n l u w := by
  obtain ⟨a, go⟩ := h
  obtain ⟨b, run⟩ := g
  exact ⟨.next a b, fun c F pos mono rect => (go c F pos mono rect).next (run c F pos mono rect)⟩

theorem right (h : ProgramAtRate rect width r n l u v) {a : X → Tree} (ha : Alive r n l a) :
    ProgramAtRate rect width r n l (together a u) (together a v) := by
  obtain ⟨t, run⟩ := h
  exact ⟨.right t, fun c F pos mono rect => (run c F pos mono rect).right ha⟩

theorem pipe (h : ProgramAtRate rect width r n l (together r.header u) v)
    (g : ProgramAtRate rect width r n l (together r.header v) w)
    (pos : ∀ x, 1 ≤ n x) (data : Alive r n l u) :
    ProgramAtRate rect width r n l (together r.header u) w := by
  have start := Drive.started (l := l) (r := r) pos
  have copy := (Drive.fetch pos data).twice (Rip.alivePair start data)
  exact ((ofRip copy).next (h.right start)).next g

end ProgramAtRate

/-- Time-only contract for the physical rectangle on the pinned packet ABI.
The carved row is charged to the full linear array by its elapsed time. -/
def RectClockAtRate (c : Cmd) (F : ℕ → ℝ) : Prop :=
  ∃ (tick : Packet → ℕ) (C : ℕ), EffectiveTask.Runs c tick Packet.input Packet.output ∧
    ∀ p, (tick p : ℝ) + 1 ≤ C * (p.mass 1 : ℝ) * F p.n

open private charge_bound from OAI.Computability.NearSquareRoot.CRTControlledEffectiveRectRate

theorem rectangleAtRate {X : Type} {r : Regime X} (P G B : X → Tape) (n : X → ℕ)
    (hn : r.Has (tally ∘ n)) (hp : Told r P) (hg : Told r G) (hb : Told r B)
    (guard : ∀ x d, d ∈ P x ++ G x ++ B x → d ≤ Net.Shuttle.base)
    (l : X → ℕ) {T : X → Type} (u : (x : X) → Series (T x)) (len : ∀ x, (u x).count ≤ l x)
    (v : (x : X) → SpanKey (P x) (G x) (B x) (Block 2 (n x)) → T x → Bead) :
    let s x := stock 2 (P x) (G x) (B x) (n x)
    ProgramAtRate RectClockAtRate n r (fun x => (s x).count) l
      (together r.header (cloth s u v)) (cloth s u fun x a => v x (swapper _ _ _ a)) := by
  intro s
  let N (x : X) := (s x).count
  let hdr (x : X) := header (n x) (P x) (G x) (B x)
  let input := together hdr (cloth s u v)
  let output := cloth s u fun x a => v x (swapper _ _ _ a)
  have station : Station r s := hp.station.product ((terminal (p := 2) (by decide) n hn).product
    (hg.station.product ((terminal (p := 2) (by decide) n hn).product hb.station)))
  have ready : r.Small hdr := hn.pair (hp.shape.pair (hg.shape.pair hb.shape))
  obtain ⟨b, start⟩ := (Rip.header (l := l) station.1 ready).left (cloth_size s u station v len)
  obtain ⟨d, A, charge⟩ := charge_bound (N := N) ready len 1
  have solid (x : X) (j : ℕ) (mem : j ∈ P x ++ G x ++ B x) : 2 ≤ j ∧ j ≤ Net.Shuttle.base := by
    refine ⟨?_, guard x j mem⟩
    simp only [List.mem_append] at mem
    rcases mem with (a | a) | a
    · exact hp.solid x j a
    · exact hg.solid x j a
    · exact hb.solid x j a
  let packet (x : X) : Packet := ⟨P x, G x, B x, n x, (u x).count, solid x,
    fun a => (u x).tab (notify ∘ v x a), fun _ => (u x).card _⟩
  have row (x : X) (a) : send ((packet x).bits a) = strip (u x) (v x a) := by
    change send ((u x).tab (notify ∘ v x a)) = stripe (u x) (send ∘ v x a)
    exact (stripe_eq' (u x) (notify ∘ v x a)).symm
  obtain ⟨pre, prep⟩ := prepareRect P G B n hn hp hg hb
  refine ⟨.next (.fixed pre) .rectangle, ?_⟩
  rintro c F positive _ ⟨clock, C, run, time⟩
  have executes : EffectiveTask.Runs c (clock ∘ packet) input output := by
    refine (run.on packet).conform (fun _ => rfl) ?_ ?_
    · intro x
      simp only [Function.comp_apply, Packet.input]
      exact congrArg (Tree.fork (hdr x)) (congrArg (stripe (s x)) (funext (row x)))
    · intro x
      simp only [Function.comp_apply, Packet.output]
      exact congrArg (stripe (s x)) (funext fun a => row x (swapper _ _ _ a))
  let E := max d b
  have pos (x : X) : 1 ≤ (F ∘ n) x := positive (n x)
  have room (x : X) : mass r N l b x ≤ runrate (F ∘ n) r N l E x :=
    (mass_le (le_max_right d b) x).trans
      (le_mul_of_one_le_right (by unfold mass; positivity) (pos x))
  have step : BreezeAt c (F ∘ n) r N l input output := by
    refine ⟨pos, E, ⟨fun x => (unit_mass station.1 b x).trans (room x),
      ⟨_, executes, C * A, fun x => ?_⟩, (start.larger room).out⟩⟩
    have bound := (charge x).trans (mul_le_mul_of_nonneg_left
      (mass_le (r := r) (n := N) (l := l) (le_max_left d b) x) (Nat.cast_nonneg A))
    calc
      _ ≤ (C : ℝ) * ((packet x).mass 1 : ℝ) * F (n x) := time (packet x)
      _ ≤ (C : ℝ) * (A * mass r N l E x) * F (n x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg C))
          (zero_le_one.trans (pos x))
      _ = _ := by simp only [runrate, Function.comp_apply, Nat.cast_mul]; ring
  have preStep := (prep l u len v 0 le_rfl).raise (g := F ∘ n) fun x => by
    simpa only [Spindle.modes, Real.rpow_zero] using pos x
  exact preStep.next step

variable {X : Type} {r : Regime X} {l : X → ℕ} {U : X → Type}
variable (rect : Cmd → (ℕ → ℝ) → Prop) (H L i : X → ℕ) (P G S : X → Tape)
variable (u : (x : X) → Series (U x))

/-- Rectangular subroutine with the regime header already adapted to the
named rectangle's canonical packet. -/
abbrev RectangleProgramAtRate (n : X → ℕ) :=
  ∀ f : (x : X) → SpanKey (P x) (G x) (S x) (Block 2 (n x)) → U x → Bead,
    let s x := stock 2 (P x) (G x) (S x) (n x)
    ProgramAtRate rect n r (fun x => (s x).count) l (together r.header (cloth s u f))
      (cloth s u fun x a => f x (swapper _ _ _ a))

abbrev RowProgramAtRate (e : (x : X) → Pin (P x) → Equiv.Perm (Row (H x) (L x) (i x))) :=
  ∀ f : (x : X) → RotationAddress H L i P G S x → U x → Bead,
    let s := rotationLayout H L i P G S
    ProgramAtRate rect (extent H L i) r (fun x => (s x).count) l
      (together r.header (cloth s u f))
      (cloth s u fun x a => f x (replaceRow a ((e x a.1).symm (sourceRow a))))

variable (hp : Told r P) (hg : Told r G) (hs : Told r S)
variable (shape : r.Has (fun x => signs (H x) (L x) (i x))) (hc : r.Has (tally ∘ extent H L i))
variable (z : ∀ x, (u x).count ≤ l x)
variable (swap : RectangleProgramAtRate (r := r) (l := l) rect P G S u (extent H L i))

include swap in
theorem exchangeTemplateAtRate : RowProgramAtRate rect H L i P G S (r := r) (l := l) u
    (fun _ _ => Equiv.prodComm _ _) := by
  intro f
  let row := rotationLayout H L i P G S
  let raw x := stock 2 (P x) (G x) (S x) (extent H L i x)
  let v (x : X) : Adopt (row x) (raw x) :=
    let q := package (H x) (L x) (i x)
    (Adopt.same _).split (q.split ((Adopt.same _).split (q.split (Adopt.same _))))
  have w := swap (fun x a => f x ((v x).cast.symm a))
  have countEq (x : X) : (raw x).count = (row x).count := (v x).cost.symm
  have transfer (g : (x : X) → RotationAddress H L i P G S x → U x → Bead) :
      cloth raw u (fun x a => g x ((v x).cast.symm a)) = cloth row u g := by
    funext x
    unfold cloth stackRun
    rw [(v x).packet]
    apply congrArg (stripe _)
    funext a
    change strip (u x) (g x ((v x).cast.symm ((v x).cast a))) = _
    rw [Equiv.symm_apply_apply]
  have swapped (x : X) (a : _) : (v x).cast.symm (swapper _ _ _ a) =
      replaceRow ((v x).cast.symm a) (sourceRow ((v x).cast.symm a)).swap := rfl
  change ProgramAtRate _ _ _ (fun x => (raw x).count) _
    (together _ (cloth raw u (fun x a => f x ((v x).cast.symm a))))
    (cloth raw u (fun x a => f x ((v x).cast.symm (swapper _ _ _ a)))) at w
  simp only [countEq, swapped] at w
  rw [transfer f, transfer (fun x a => f x (replaceRow a (sourceRow a).swap))] at w
  exact w

include z in
private theorem composeTemplateAtRate (st : Station r (rotationLayout H L i P G S))
    {a b : (x : X) → Pin (P x) → Equiv.Perm (Row (H x) (L x) (i x))}
    (ha : RowProgramAtRate rect H L i P G S (r := r) (l := l) u a)
    (hb : RowProgramAtRate rect H L i P G S (r := r) (l := l) u b) :
    RowProgramAtRate rect H L i P G S (r := r) (l := l) u (fun x p => (a x p).trans (b x p)) := by
  intro f
  exact (ha f).pipe (hb (fun x v => f x (replaceRow v ((a x v.1).symm (sourceRow v)))))
    st.1 (cloth_size _ _ st f z)

variable (ctrl : (x : X) → Pin (P x) → Queue (H x) (L x) (i x))
variable (ready : Strip.Trace r (fun x => layout (P x)) fun x a => send (badge (ctrl x a)))

include hp hg hs shape hc swap ready z in
private theorem walkTemplateAtRate (t : Turn) (ht : t.shift = 1 ∨ t.shift = -1) :
    RowProgramAtRate rect H L i P G S (r := r) (l := l) u (fun x p => rowWalk (ctrl x p) t) := by
  have last : RowProgramAtRate rect H L i P G S (r := r) (l := l) u (fun x p => lastTurn (ctrl x p) t) :=
    fun f => ProgramAtRate.fixed (lastTurnStage H L i shape hc t ht P G S 0 u hg hs le_rfl z ctrl ready f)
  let exchange := exchangeTemplateAtRate rect H L i P G S u swap
  let st := rotationStation H L i hc P G S hp hg hs
  cases e : t.wing with
  | true =>
    have eq (x p) : rowWalk (ctrl x p) t = lastTurn (ctrl x p) t := by
      ext yz : 1
      change (Packed.walk t (ctrl x p,yz)).2 = _
      rw [Packed.walk,e,ite_eq_left rfl]
      rfl
    simp_rw [eq]
    exact last
  | false =>
    have eq (x p) : rowWalk (ctrl x p) t =
        ((Equiv.prodComm _ _).trans (lastTurn (ctrl x p) t)).trans (Equiv.prodComm _ _) := by
      ext yz : 1
      change (Packed.walk t (ctrl x p,yz)).2 = _
      rw [Packed.walk,e,ite_eq_right (by decide)]
      rfl
    simp_rw [eq]
    exact composeTemplateAtRate rect H L i P G S u z st (composeTemplateAtRate rect H L i P G S u z st exchange last) exchange

include hp hg hs shape hc swap ready z in
private theorem cruiseTemplateAtRate :
    RowProgramAtRate rect H L i P G S (r := r) (l := l) u (fun x p => rowCruise (ctrl x p) Packed.order) := by
  have st := rotationStation H L i hc P G S hp hg hs
  suffices bound : ∀ o : List Turn, (∀ t ∈ o, t ∈ Packed.order) →
      RowProgramAtRate rect H L i P G S (r := r) (l := l) u (fun x p => rowCruise (ctrl x p) o) from
    bound _ fun _ => id
  intro o
  induction o with
  | nil =>
    intro _ f
    exact ProgramAtRate.ofRip (Drive.self st.1 (cloth_size _ _ st f z))
  | cons t ts ih =>
    intro allowed
    have et := allowed t List.mem_cons_self
    have ht : t.shift = 1 ∨ t.shift = -1 := by
      simp only [Packed.order, List.mem_cons, List.not_mem_nil, or_false] at et
      rcases et with h|h|h|h|h|h|h|h <;> subst t <;> decide
    simp_rw [rowCruise_cons]
    exact composeTemplateAtRate rect H L i P G S u z st
      (walkTemplateAtRate rect H L i P G S u hp hg hs shape hc z swap ctrl ready t ht)
      (ih fun t ha => allowed t (List.mem_cons_of_mem _ ha))

include hp hg hs shape hc swap ready z in
theorem rowIdealTemplateAtRate (sparse : ∀ x, (3*extent H L i x+1)*(32*i x) ≤ 2^width (H x) (L x)) :
    RowProgramAtRate rect H L i P G S (r := r) (l := l) u (fun x p => rowIdeal (ctrl x p)) := by
  have st := rotationStation H L i hc P G S hp hg hs
  have cruise := cruiseTemplateAtRate rect H L i P G S u hp hg hs shape hc z swap ctrl ready
  have repair : RowProgramAtRate rect H L i P G S (r := r) (l := l) u (fun x p => rowRepair (ctrl x p)) :=
    fun f => ProgramAtRate.fixed (rowRepairStage H L i P G S 0 u ctrl hc shape sparse hg.station hs.station ready z le_rfl f)
  simpa only [rowRepaired] using composeTemplateAtRate rect H L i P G S u z st cruise repair

include hp hg hs shape hc z swap in
/-- All Boolean control masks share the same fixed setup and finite sequence
of rectangle calls for the chosen runtime family, including the repair pass. -/
theorem maskedXorTemplateAtRate (b : (x : X) → Pin (P x) → Fin (i x) → Bool)
    (sparse : ∀ x, (3*extent H L i x+1)*(32*i x) ≤ 2^width (H x) (L x))
    (controls : Strip.Trace r (fun x => layout (P x)) fun x a => send (List.ofFn (b x a)))
    (f : (x : X) → RotationAddress H L i P G S x → U x → Bead) :
    let s := rotationLayout H L i P G S
    ProgramAtRate rect (extent H L i) r (fun x => (s x).count) l
      (together r.header (cloth s u f)) (cloth s u fun x a =>
        f x (a.1,maskTarget (b x a.1) a.2.1,a.2.2)) := by
  have run := rowIdealTemplateAtRate rect H L i P G S u hp hg hs shape hc z swap
    (fun x p => controlMask (H x) (L x) (b x p)) (controlMaskTrace H L i shape b controls) sparse f
  simpa only [rowIdeal_controlMask_symm,replaceRow,sourceRow] using run


/-- The priced masked XOR on a pair of physical binary blocks. -/
theorem maskedBlockTemplateAtRate {X : Type} {r : Regime X} {l : X → ℕ} (rect : Cmd → (ℕ → ℝ) → Prop) (H i : X → ℕ)
    (P G S : X → Tape) {U : X → Type} (u : (x : X) → Series (U x))
    (b : (x : X) → Pin (P x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : Told r P) (hg : Told r G) (hs : Told r S)
    (sw : RectangleProgramAtRate (r := r) (l := l) rect P G S u (extent H (fun _ => 0) i))
    (ready : Strip.Trace r (fun x => layout (P x)) (fun x a => send (List.ofFn (b x a))))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → SpanKey (P x) (G x) (S x) (Block 2 (cap (i x) (H x) 0)) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let s := fun x => stock 2 (P x) (G x) (S x) (n x)
    ProgramAtRate rect n r (fun x => (s x).count) l
      (together r.header (cloth s u f)) (cloth s u fun x a =>
        f x (a.1, maskBlock (b x a.1) a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2)) := by
  let n := extent H (fun _ => 0) i
  let raw := fun x => stock 2 (P x) (G x) (S x) (n x)
  let rows := rotationLayout H (fun _ => 0) i P G S
  let block (x : X) := package (H x) 0 (i x)
  let v (x : X) : Adopt (rows x) (raw x) := (Adopt.same _).split <|
    (block x).split ((Adopt.same _).split ((block x).split (Adopt.same _)))
  have transfer (g : (x : X) → SpanKey (P x) (G x) (S x) (Block 2 (n x)) → U x → Bead) :
      cloth raw u g = cloth rows u (fun x a => g x ((v x).cast a)) := by
    funext x
    exact (v x).packet _
  have w := maskedXorTemplateAtRate rect H (fun _ => 0) i P G S u hp hg hs shape hc z sw b sparse ready
    (fun x a => f x ((v x).cast a))
  have hb (x : X) (a : RotationAddress H (fun _ => 0) i P G S x) :
      maskBlock (b x a.1) ((block x).cast a.2.1) =
        (block x).cast (maskTarget (b x a.1) a.2.1) := by simp [maskBlock, block]
  change ProgramAtRate rect _ r (fun x => (raw x).count) l (together _ (cloth raw u f))
    (cloth raw u fun x a => f x (a.1, maskBlock (b x a.1) a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2))
  rw [← funext (fun x => (v x).cost), transfer f, transfer]
  convert w using 1
  apply congrArg (cloth rows u)
  funext x a
  change f x (a.1, maskBlock (b x a.1) ((block x).cast a.2.1), a.2.2.1,
    (block x).cast a.2.2.2.1, a.2.2.2.2) = _
  rw [hb x a]
  rfl


/-- One fixed program template for a flat-address mask pass, with an arbitrary named rectangle. -/
theorem flatControlledTemplateAtRate {X : Type} {r : Regime X} {l : X → ℕ} (rect : Cmd → (ℕ → ℝ) → Prop) (H i p g s : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (b : (x : X) → Block 2 (p x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : r.Has (tally ∘ p)) (hg : r.Has (tally ∘ g)) (hs : r.Has (tally ∘ s))
    (sw : RectangleProgramAtRate (r := r) (l := l) rect (fun x => field 2 (p x)) (fun x => field 2 (g x))
      (fun x => field 2 (s x)) u (extent H (fun _ => 0) i))
    (ctrl : Strip.Trace r (fun x => line 2 (p x)) (fun x a => send (List.ofFn (b x a))))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + cap (i x) (H x) 0 + g x + cap (i x) (H x) 0 + s x) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let flat x := line 2 (p x + n x + g x + n x + s x)
    ProgramAtRate rect n r (fun x => (flat x).count) l
      (together r.header (cloth flat u f))
      (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a)) := by
  let n := extent H (fun _ => 0) i
  let P x := field 2 (p x)
  let G x := field 2 (g x)
  let S x := field 2 (s x)
  let raw x := stock 2 (P x) (G x) (S x) (n x)
  let flat x := line 2 (p x + n x + g x + n x + s x)
  let view x := flatSpan (p x) (n x) (g x) (s x)
  have w := maskedBlockTemplateAtRate rect H i P G S u b hc shape sparse
    (Told.carrier (q := 2) (by decide) p hp) (Told.carrier (q := 2) (by decide) g hg)
    (Told.carrier (q := 2) (by decide) s hs) sw ctrl z
    (fun x a => f x ((view x).cast a))
  have transfer (k : (x : X) → Block 2 (p x + n x + g x + n x + s x) → U x → Bead) :
      cloth flat u k = cloth raw u (fun x a => k x ((view x).cast a)) := by
    funext x
    exact (view x).packet _
  dsimp only
  change ProgramAtRate rect _ r (fun x => (flat x).count) l (together r.header (cloth flat u f))
    (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a))
  rw [← funext (fun x => (view x).cost), transfer f, transfer]
  convert w using 1
  apply congrArg (cloth raw u)
  funext x a
  unfold flatMask
  change f x ((view x).cast (((view x).cast.symm ((view x).cast a)).1,
    maskBlock (b x (((view x).cast.symm ((view x).cast a)).1)) (((view x).cast.symm ((view x).cast a)).2.1),
    ((view x).cast.symm ((view x).cast a)).2.2)) = _
  rw [Equiv.symm_apply_apply]


/-- Substitute a rectangular binary program into the prepared masked XOR. -/
theorem flatTemplateAtRate {X : Type} {r : Regime X} {l : X → ℕ} (H i p g s : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (b : (x : X) → Block 2 (p x) → Fin (i x) → Bool)
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : r.Has (tally ∘ p)) (hg : r.Has (tally ∘ g)) (hs : r.Has (tally ∘ s))
    (ctrl : Strip.Trace r (fun x => line 2 (p x)) (fun x a => send (List.ofFn (b x a))))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + cap (i x) (H x) 0 + g x + cap (i x) (H x) 0 + s x) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let flat x := line 2 (p x + n x + g x + n x + s x)
    ProgramAtRate RectClockAtRate n r (fun x => (flat x).count) l
      (together r.header (cloth flat u f))
      (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a)) := by
  let P x := field 2 (p x)
  let G x := field 2 (g x)
  let S x := field 2 (s x)
  have guard (x : X) (j : ℕ) (e : j ∈ P x ++ G x ++ S x) : j ≤ Net.Shuttle.base := by
    simp only [List.mem_append] at e
    rcases e with (a|a)|a
    all_goals exact ((ivory (p := 2) (by decide) j a).2).trans Net.Shuttle.base_large.le
  exact flatControlledTemplateAtRate RectClockAtRate H i p g s u b hc shape sparse hp hg hs
    (rectangleAtRate P G S _ hc (Told.carrier (q := 2) (by decide) p hp)
      (Told.carrier (q := 2) (by decide) g hg) (Told.carrier (q := 2) (by decide) s hs)
      guard l u z) ctrl z f

/-- The selector directory is read from the runtime header for every physical input. -/
theorem flatSelectedTemplateAtRate {X : Type} {r : Regime X} {l : X → ℕ} (H i p g s : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (src : (x : X) → Fin (i x) → Option (Fin (p x)))
    (hc : r.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : r.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : r.Has (tally ∘ p)) (hg : r.Has (tally ∘ g)) (hs : r.Has (tally ∘ s))
    (indices : r.Has fun x => List.ofFn fun j => tally (((src x j).map Fin.val).getD (p x)))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + cap (i x) (H x) 0 + g x + cap (i x) (H x) 0 + s x) → U x → Bead) :
    let n := extent H (fun _ => 0) i
    let flat x := line 2 (p x + n x + g x + n x + s x)
    let b x (a : Block 2 (p x)) j := ((src x j).map (prefixBit a)).getD false
    ProgramAtRate RectClockAtRate n r (fun x => (flat x).count) l
      (together r.header (cloth flat u f))
      (cloth flat u fun x a => f x (flatMask (p x) (g x) (s x) (b x) a)) := by
  let b x (a : Block 2 (p x)) j := ((src x j).map (prefixBit a)).getD false
  have bits : Strip.Trace r (fun x => line 2 (p x)) (fun _ a => send (List.ofFn (prefixBit a))) := by
    simp only [prefixBit_list]
    exact Curtain.aims (fun _ a => least a) (Curtain.issues p hp)
      _ (Easy.finite title).mapping.poly
  have ctrl : Strip.Trace r (fun x => line 2 (p x)) (fun x a => send (List.ofFn (b x a))) := by
    have F := selectedTrace _ _ bits indices
    simpa only [selectBits_ofFn, b] using F
  exact flatTemplateAtRate H i p g s u b hc shape sparse hp hg hs ctrl z f


#print axioms flatSelectedTemplateAtRate

end

end OAI.Computability.NearSquareRoot.Controlled.Effective
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
