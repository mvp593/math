/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentPhysical

/-! # Which guards the check-width moment conversion actually reaches

`AdaptiveWalshMomentPhysical.walshForwardMomentConversion_runs_of_arena`
composes the forward moment sweep with the check-width conversion and leaves
the readiness of the conversion on the *reached* forward packet as a
hypothesis.  This file computes that hypothesis from the pinned plan itself.

The conversion plan is `KernelPass.Plan.convertBank`, i.e. one sequential
chain of `a+1` child calls per output row, wrapped in a fork tree.  Its only
arithmetic instructions are routing mixes: rows whose coefficient list is
`(1,0)` at the selected slot and `(0,0)` elsewhere.  For such a row the
common denominator is `0`, the accumulator is the selected input cell and the
single right shift by zero is the identity, so the rounded mix returns the
selected record unchanged and the numeric fit condition holds on an arbitrary
bank.  Consequently

* every `mix` leaf of the conversion is ready unconditionally
  (`mixFits_select`, `mixFits_identity`), and
* the reached readiness of the whole conversion is exactly one `Good`
  obligation per output row and per axis of the chain, evaluated on the row
  that the plan actually hands to that child (`leafChain`).

The last section instantiates the reduction at the actual forward moment
packet, so the readiness hypothesis of the composed runner is replaced by the
recursive child contract that the parent node itself has to supply. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.KernelPass

variable {U F D : Type} {a : ℕ}

/-! ## A routing row is the identity on the row it selects -/

theorem grid_divA_zero (x : Grid.Cell) : Grid.divA 0 x = x := by
  apply QuadraticAlgebra.ext <;> simp [Grid.divA, Grid.slash, Int.sign_mul_abs]

/-- The common denominator of a routing row is zero. -/
theorem denom_select {i o : ℕ} (r : Fin o → Fin i) (b : Fin o) :
    KernelPassMix.denom (fun a => if a = r b then ((1, 0) : Coefficient) else (0, 0)) = 0 := by
  have h : ∀ j : Fin i, (if j = r b then ((1, 0) : Coefficient) else (0, 0)).2 = 0 :=
    fun j => by split <;> rfl
  simp [KernelPassMix.denom, h]

/-- Its accumulator is the selected input cell. -/
theorem accum_select {i o : ℕ} (r : Fin o → Fin i) (b : Fin o) (v : Fin i → Grid.Cell) :
    KernelPassMix.accum (fun a => if a = r b then ((1, 0) : Coefficient) else (0, 0)) v
      = v (r b) := by
  rw [KernelPassMix.accum, denom_select]
  have term (j : Fin i) :
      KernelPassMix.numerator 0 (if j = r b then ((1, 0) : Coefficient) else (0, 0)) • v j
        = if j = r b then v j else 0 := by
    by_cases h : j = r b <;> simp [KernelPassMix.numerator, h]
  rw [Finset.sum_congr rfl fun j _ => term j, Finset.sum_ite_eq']
  simp

/-- Rounded evaluation of a routing row returns the selected record. -/
theorem rounded_select {i o k : ℕ} (r : Fin o → Fin i) (b : Fin o)
    (v : Fin i → Dusk.Grain k) :
    KernelPassMix.rounded (fun a => if a = r b then ((1, 0) : Coefficient) else (0, 0)) v
      = v (r b) := by
  have h : KernelPassMix.accum (fun a => if a = r b then ((1, 0) : Coefficient) else (0, 0))
      (Grid.aspect ∘ v) = Grid.aspect (v (r b)) := by
    simpa only [Function.comp_def] using accum_select r b (fun j => Grid.aspect (v j))
  show Grid.wrapMap k (Grid.divA (KernelPassMix.denom _) (KernelPassMix.accum _ _)) = _
  rw [denom_select, h, grid_divA_zero]
  exact Grid.back (v (r b))

section Grid

variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ)

/-- The numeric fit condition of a routing row holds on every bank. -/
theorem mixFits_select {i o : ℕ} (r : Fin o → Fin i) (u : U)
    (x : Rows (PhysicalWalshGrid.layout L w) u i) :
    PhysicalWalshGrid.mixFits L w
      (fun b a => if a = r b then ((1, 0) : Coefficient) else (0, 0)) u x := by
  intro z _ b
  have h : KernelPassMix.accum (fun a => if a = r b then ((1, 0) : Coefficient) else (0, 0))
      (Grid.aspect ∘ fun j => x j z) = Grid.aspect (x (r b) z) := by
    simpa only [Function.comp_def] using accum_select r b (fun j => Grid.aspect (x j z))
  rw [denom_select, h, grid_divA_zero]
  exact Grid.aspect_f (x (r b) z)

/-- A routing row returns the selected row. -/
theorem mix_select {i o : ℕ} (r : Fin o → Fin i) (u : U)
    (x : Rows (PhysicalWalshGrid.layout L w) u i) :
    PhysicalWalshGrid.mix L w
        (fun b a => if a = r b then ((1, 0) : Coefficient) else (0, 0)) u x = x ∘ r := by
  funext b z
  exact rounded_select r b (fun j => x j z)

/-- The identity row of `KernelPass.identity` is the same routing row. -/
theorem coeff_identity :
    (fun (_ : Fin 1) (_ : Fin 1) => ((1, 0) : Coefficient))
      = (fun b a => if a = (fun _ => (0 : Fin 1)) b then ((1, 0) : Coefficient) else (0, 0)) := by
  funext b i
  rw [show b = 0 from Subsingleton.elim _ _, show i = 0 from Subsingleton.elim _ _]
  rfl

/-- The identity row also fits on every bank. -/
theorem mixFits_identity (u : U) (x : Rows (PhysicalWalshGrid.layout L w) u 1) :
    PhysicalWalshGrid.mixFits L w
      (fun (_ : Fin 1) (_ : Fin 1) => ((1, 0) : Coefficient)) u x := by
  rw [coeff_identity]
  exact mixFits_select L w (fun _ => 0) u x

theorem mix_identity (u : U) (x : Rows (PhysicalWalshGrid.layout L w) u 1) :
    PhysicalWalshGrid.mix L w (fun (_ : Fin 1) (_ : Fin 1) => ((1, 0) : Coefficient)) u x = x := by
  rw [coeff_identity, mix_select]
  funext i z
  exact congrFun (congrArg x (show (0 : Fin 1) = i from Subsingleton.elim _ _)) z

end Grid

namespace Reached

open OAI.Computability.NearSquareRoot.PhysicalWalshContext

variable (L : KernelScaleBank.Layout a U F) (w : U → ℕ) (desc : U → D)
  (xc : Fin (a + 1) × Fin (a + 1) → ∀ u, PhysicalWalshGrid.Row L w u →
    PhysicalWalshGrid.Row L w u)
  (cc : Fin (a + 1) → ∀ u, PhysicalWalshGrid.Row L w u → PhysicalWalshGrid.Row L w u)
  (xr : Fin (a + 1) × Fin (a + 1) → ∀ u, PhysicalWalshGrid.Row L w u → Prop)
  (cr : Fin (a + 1) → ∀ u, PhysicalWalshGrid.Row L w u → Prop)

/-- The routing mixes of the conversion are ready unconditionally. -/
theorem ready_route {i o : ℕ} (r : Fin o → Fin i) (u : U)
    (x : Rows (PhysicalWalshContext.routeLayout L w desc) u i) :
    Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr) (KernelPass.Plan.route r) u x :=
  mixFits_select L w r u x

/-- A routing mix selects the row it is given. -/
theorem applyPlan_route {i o : ℕ} (r : Fin o → Fin i) (u : U)
    (x : Rows (PhysicalWalshContext.routeLayout L w desc) u i) :
    (routeOps L w desc xc cc).applyPlan (KernelPass.Plan.route r) u x = x ∘ r :=
  mix_select L w r u x

/-- The identity mix of a conversion chain is ready unconditionally. -/
theorem ready_identity (u : U) (x : Rows (PhysicalWalshContext.routeLayout L w desc) u 1) :
    Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr) KernelPass.identity u x :=
  mixFits_identity L w u x

/-- The child obligations of one sequential conversion chain: at every axis of
`axes`, the row that the preceding children of the chain produce for it. -/
def leafChain : List (Fin (a + 1)) → (u : U) →
    Rows (PhysicalWalshContext.routeLayout L w desc) u 1 → Prop
  | [], _, _ => True
  | b :: rest, u, x => leafChain rest u x ∧
      cr b u ((routeOps L w desc xc cc).applyPlan (KernelPass.fullConversion rest) u x 0)

@[simp] theorem leafChain_nil (u : U) (x : Rows (PhysicalWalshContext.routeLayout L w desc) u 1) :
    leafChain L w desc xc cc cr [] u x := trivial

theorem leafChain_cons (b : Fin (a + 1)) (rest : List (Fin (a + 1))) (u : U)
    (x : Rows (PhysicalWalshContext.routeLayout L w desc) u 1) :
    leafChain L w desc xc cc cr (b :: rest) u x ↔
      (leafChain L w desc xc cc cr rest u x ∧
        cr b u ((routeOps L w desc xc cc).applyPlan (KernelPass.fullConversion rest) u x 0)) :=
  Iff.rfl

/-- Readiness of a sequential conversion chain is its identity row fit
together with the child obligations of `leafChain`. -/
theorem ready_fullConversion (axes : List (Fin (a + 1))) (u : U)
    (x : Rows (PhysicalWalshContext.routeLayout L w desc) u 1) :
    Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr) (KernelPass.fullConversion axes) u x ↔
      Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr) KernelPass.identity u x ∧
        leafChain L w desc xc cc cr axes u x := by
  induction axes with
  | nil => exact ⟨fun h => ⟨h, trivial⟩, fun h => h.1⟩
  | cons b rest ih =>
    have step : Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
        (KernelPass.fullConversion (b :: rest)) u x ↔
        Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr) (KernelPass.fullConversion rest) u x ∧
          cr b u ((routeOps L w desc xc cc).applyPlan (KernelPass.fullConversion rest) u x 0) :=
      Iff.rfl
    rw [step, ih, leafChain_cons]
    tauto

/-- Readiness of the fork tree of a row bank is the readiness of every row
program on the same bank, because the mixing instructions of the tree are
routing rows. -/
theorem ready_collect {i : ℕ} (n : ℕ) :
    ∀ (p : Fin n → KernelPass.Plan (a + 1) i 1) (u : U)
      (x : Rows (PhysicalWalshContext.routeLayout L w desc) u i),
      Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
        (KernelPass.Plan.collect n p) u x ↔
        ∀ j : Fin n, Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr) (p j) u x := by
  induction n with
  | zero =>
    intro p u x
    have step : KernelPass.Plan.collect 0 p
        = KernelPass.Plan.mix (fun j => Fin.elim0 j) := rfl
    rw [step]
    refine ⟨fun _ j => j.elim0, fun _ => ?_⟩
    intro z _ b
    exact b.elim0
  | succ n ih =>
    intro p u x
    have step : KernelPass.Plan.collect (n + 1) p
        = ((KernelPass.Plan.collect n (fun j => p j.castSucc)).fork
            (p (Fin.last n))) := rfl
    rw [step, KernelPass.Plan.fork]
    have seqE : Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
        (((KernelPass.Plan.collect n (fun j => p j.castSucc)).parallel
            (p (Fin.last n))).seq (KernelPass.Plan.route (Fin.append id id))) u x ↔
        Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
            (KernelPass.Plan.route (Fin.append id id)) u x ∧
          Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
            ((KernelPass.Plan.collect n (fun j => p j.castSucc)).parallel
              (p (Fin.last n))) u
            ((routeOps L w desc xc cc).applyPlan (KernelPass.Plan.route (Fin.append id id)) u x) := Iff.rfl
    rw [seqE, applyPlan_route]
    have parE : Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
        ((KernelPass.Plan.collect n (fun j => p j.castSucc)).parallel
          (p (Fin.last n))) u (x ∘ Fin.append (id : Fin i → Fin i) id) ↔
        Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
            (KernelPass.Plan.collect n (fun j => p j.castSucc)) u x ∧
          Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
            (p (Fin.last n)) u x := by
      show (Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
              (KernelPass.Plan.collect n (fun j => p j.castSucc)) u
              (fun a' => (x ∘ Fin.append (id : Fin i → Fin i) id) (Fin.castAdd i a')) ∧
            Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
              (p (Fin.last n)) u
              (fun b => (x ∘ Fin.append (id : Fin i → Fin i) id) (Fin.natAdd i b))) ↔ _
      rw [show (fun a' : Fin i => (x ∘ Fin.append (id : Fin i → Fin i) id) (Fin.castAdd i a')) = x from by
            funext a'; simp only [Function.comp_apply, Fin.append_left, id_eq],
          show (fun b : Fin i => (x ∘ Fin.append (id : Fin i → Fin i) id) (Fin.natAdd i b)) = x from by
            funext b; simp only [Function.comp_apply, Fin.append_right, id_eq]]
    rw [parE, ih (fun j => p j.castSucc) u x]
    refine ⟨?_, ?_⟩
    · rintro ⟨-, h1, h2⟩ j
      exact Fin.lastCases (motive := fun j => Ready (routeOps L w desc xc cc)
        (routeGuards L w desc xr cr) (p j) u x) h2 (fun j' => h1 j') j
    · intro h
      exact ⟨ready_route L w desc xc cc xr cr (Fin.append id id) u x,
        (fun j => h j.castSucc), h (Fin.last n)⟩

/-- **Reached readiness of the check-width conversion.** Readiness of the
whole conversion on a bank of `n` moment rows is exactly the chain of child
obligations of the axis chain, on the row that the conversion hands to each
child. The arithmetic instructions of the conversion contribute nothing,
because they are routing rows. -/
theorem ready_walshConversionPlan {n : ℕ} (u : U)
    (x : Rows (PhysicalWalshContext.routeLayout L w desc) u n) :
    Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
        (walshConversionPlan (a + 1) n) u x ↔
      ∀ j : Fin n,
        leafChain L w desc xc cc cr (List.finRange (a + 1)) u (fun _ => x j) := by
  have planEq : walshConversionPlan (a + 1) n
      = KernelPass.Plan.collect n (fun j =>
          (KernelPass.fullConversion (List.finRange (a + 1))).seq
            (KernelPass.Plan.route (fun _ : Fin 1 => j))) := rfl
  rw [planEq, ready_collect]
  refine forall_congr' fun j => ?_
  have seqE : Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
      ((KernelPass.fullConversion (List.finRange (a + 1))).seq
        (KernelPass.Plan.route (fun _ : Fin 1 => j))) u x ↔
      Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
          (KernelPass.Plan.route (fun _ : Fin 1 => j)) u x ∧
        Ready (routeOps L w desc xc cc) (routeGuards L w desc xr cr)
          (KernelPass.fullConversion (List.finRange (a + 1))) u
          ((routeOps L w desc xc cc).applyPlan
            (KernelPass.Plan.route (fun _ : Fin 1 => j)) u x) := Iff.rfl
  rw [seqE, applyPlan_route,
    show (x ∘ (fun _ : Fin 1 => j)) = (fun _ => x j) from rfl,
    ready_fullConversion]
  refine ⟨fun h => h.2.2, fun h => ⟨ready_route L w desc xc cc xr cr _ u x,
    mixFits_identity L w u (fun _ => x j), h⟩⟩

/-! ## The actual forward moment packet -/

section Moment

open OAI.Computability.NearSquareRoot.PhysicalWalshNode

variable {a W k : ℕ} (hw : 0 < W) (parent : Plan (a + 1) W W)

/-- At a child instruction the node guards are exactly the `Good` condition of
that child on the row reaching it. -/
theorem momentGuards_child (axis : Fin (a + 1)) (u : Shape)
    (x : Rows (work a W) u 1) :
    walshMomentNodeGuards hw parent (KernelPass.Plan.child axis) u x
      = Good hw parent (descend (a + 1) W axis u) (x 0) := rfl

/-- **Reached readiness of the moment conversion.** The readiness hypothesis of
`walshForwardMomentConversion_runs_of_arena` holds on the actual forward moment
packet exactly when every child of the check-width conversion is handed a good
input of its descendant shape, in the order the axis chain runs them. -/
theorem walshForwardMomentConversion_readyAt {s : Shape}
    (width : s.w = FixedPoint.componentBits k)
    (x : Fin (walshShiftCount k) → Data s) :
    Ready (walshMomentNodeOps hw parent) (walshMomentNodeGuards hw parent)
        (walshConversionPlan (a + 1) (walshRepairChecks k)) s
        (walshForwardMomentPacketData (a := a) (W := W) s width x) ↔
      ∀ j : Fin (walshRepairChecks k),
        leafChain (coords a W) Shape.w (Header.wire (a + 1)) (xor a)
          (fun axis v => run hw parent (descend (a + 1) W axis v))
          (fun axis v => Good hw parent (descend (a + 1) W axis v))
          (List.finRange (a + 1)) s
          (fun _ => walshForwardMomentPacketData (a := a) (W := W) s width x j) :=
  ready_walshConversionPlan (coords a W) Shape.w (Header.wire (a + 1)) (xor a)
    (fun axis v => run hw parent (descend (a + 1) W axis v))
    (fun _ _ _ => True) (fun axis v => Good hw parent (descend (a + 1) W axis v)) s _

end Moment

/-- The identity mix of `fullConversion []` leaves its row unchanged. -/
theorem applyPlan_identity (u : U) (x : Rows (PhysicalWalshContext.routeLayout L w desc) u 1) :
    (routeOps L w desc xc cc).applyPlan KernelPass.identity u x = x :=
  mix_identity L w u x

/-- The last axis of a conversion chain receives the untouched row of the
bank: no earlier arithmetic step of the chain precedes it. -/
theorem leafChain_snoc (pre : List (Fin (a + 1))) (b : Fin (a + 1)) (u : U)
    (x : Rows (PhysicalWalshContext.routeLayout L w desc) u 1)
    (h : leafChain L w desc xc cc cr (pre ++ [b]) u x) : cr b u (x 0) := by
  induction pre with
  | nil =>
    have h2 : cr b u ((routeOps L w desc xc cc).applyPlan
        (KernelPass.fullConversion ([] : List (Fin (a + 1)))) u x 0) := by
      simpa only [List.nil_append, leafChain_cons, leafChain_nil, true_and] using h
    have h3 : (routeOps L w desc xc cc).applyPlan
        (KernelPass.fullConversion ([] : List (Fin (a + 1)))) u x 0 = x 0 := by
      rw [show KernelPass.fullConversion ([] : List (Fin (a + 1))) = KernelPass.identity from rfl]
      exact congrFun (applyPlan_identity L w desc xc cc u x) 0
    rwa [h3] at h2
  | cons c rest ih =>
    rw [List.cons_append, leafChain_cons] at h
    exact ih h.1

end Reached

open OAI.Computability.NearSquareRoot.PhysicalWalshNode in
/-- At a terminal child shape the `Good` guard is the four-point range fit. -/
theorem good_level_zero {a W : ℕ} (hw : 0 < W) (parent : Plan (a + 1) W W) {c : Shape}
    (hc : c.level = 0) (x : Data c) :
    Good hw parent c x ↔
      ∀ g : Fin c.pref, ∀ b : Fin c.suff,
        PhysicalWalshBase.FitsGroup (fun j => x ((g.val * 4 + j.val) * c.suff + b.val)) := by
  simp only [Good, goodWith, hc, baseGuard]

namespace Reached

open OAI.Computability.NearSquareRoot.PhysicalWalshNode in
/-- The last child of the moment conversion, at a terminal descendant shape,
is handed the forward moment row itself, and its obligation is the explicit
four-point range fit of that row. -/
theorem momentReached_lastAxis {a W : ℕ} (hw : 0 < W) (parent : Plan (a + 1) W W)
    {s : Shape} (pre : List (Fin (a + 1))) (b : Fin (a + 1))
    (hlevel : (descend (a + 1) W b s).level = 0)
    (y : Rows (work a W) s 1)
    (h : leafChain (coords a W) Shape.w (Header.wire (a + 1)) (xor a)
      (fun axis v => run hw parent (descend (a + 1) W axis v))
      (fun axis v => Good hw parent (descend (a + 1) W axis v))
      (pre ++ [b]) s y) :
    ∀ g : Fin (descend (a + 1) W b s).pref, ∀ c : Fin (descend (a + 1) W b s).suff,
      PhysicalWalshBase.FitsGroup
        (fun j => y 0 (((g.val * 4 + j.val) * (descend (a + 1) W b s).suff) + c.val)) := by
  have good := leafChain_snoc (F := ℕ) (coords a W) Shape.w (Header.wire (a + 1)) (xor a)
    (fun axis v => run hw parent (descend (a + 1) W axis v))
    (fun axis v => Good hw parent (descend (a + 1) W axis v))
    pre b s y h
  exact (good_level_zero hw parent hlevel (y 0)).mp good

end Reached


/-! ## The composed runner with the reached readiness computed -/

open OAI.Computability.NearSquareRoot.PhysicalWalshNode OAI.Computability.NearSquareRoot.Space
  OAI.Computability.IntegerMultiplication.Code OAI.Computability.NearSquareRoot.PhysicalWalshContext in
/-- The arena-charged composition of the forward moment sweep with the
check-width conversion, with the readiness hypothesis replaced by the child
invariant that the node's own recursive contract has to supply. -/
theorem walshForwardMomentConversion_runs_of_children {a W k : ℕ} (hw : 0 < W)
    (parent : Plan (a + 1) W W) (scan arena : Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) {cmd : Cmd}
    (compile : WalshSubsidiaryRuns hw parent
      (walshConversionPlan (a + 1) (walshRepairChecks k)) scan arena cost cmd) :
    let vm := spec hw parent scan arena cost
    let shape (t : vm.Step) := t.val.shape
    ∀ (width : ∀ t, (shape t).w = FixedPoint.componentBits k)
      (x : ∀ t, Fin (walshShiftCount k) → Data (shape t)),
      let y (t : vm.Step) :=
        walshForwardMomentPacketData (a := a) (W := W) (shape t) (width t) (x t)
      ∃ K f : ℕ,
        (∀ t, K*(walshWireScale k+1)^f*(walshMomentLaneLength a W (shape t)+1) +
            2*size ((WalshMomentPacket a W).header (shape t)) ≤ arena (shape t)+1) →
        (∀ t, ∀ j : Fin (walshRepairChecks k),
          Reached.leafChain (coords a W) Shape.w (Header.wire (a + 1)) (xor a)
            (fun axis v => run hw parent (descend (a + 1) W axis v))
            (fun axis v => Good hw parent (descend (a + 1) W axis v))
            (List.finRange (a + 1)) (shape t) (fun _ => y t j)) →
        ∃ prep : Cmd, Runs (prep.join cmd) vm.meter (walshRepairChecks k * (a + 1)) shape
          (fun t => send (tally k,packet (WalshMomentPacket a W) (shape t) (x t)))
          (fun t => send (packet (WalshMomentPacket a W) (shape t)
            ((walshMomentNodeOps hw parent).applyPlan
              (walshConversionPlan (a + 1) (walshRepairChecks k)) (shape t) (y t)))) := by
  intro vm shape width x y
  obtain ⟨K, f, run⟩ := walshForwardMomentConversion_runs_of_arena hw parent scan arena cost
    compile width x
  refine ⟨K, f, fun charge children => run charge (fun t => ?_)⟩
  exact (Reached.walshForwardMomentConversion_readyAt hw parent (width t) (x t)).mpr (children t)

end AdaptiveTape

#print axioms AdaptiveTape.grid_divA_zero
#print axioms AdaptiveTape.Reached.ready_walshConversionPlan
#print axioms AdaptiveTape.Reached.walshForwardMomentConversion_readyAt
#print axioms AdaptiveTape.Reached.leafChain_snoc
#print axioms AdaptiveTape.good_level_zero
#print axioms AdaptiveTape.Reached.momentReached_lastAxis
#print axioms AdaptiveTape.Reached.ready_collect
#print axioms AdaptiveTape.walshForwardMomentConversion_runs_of_children
#print axioms AdaptiveTape.Reached.ready_fullConversion
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
