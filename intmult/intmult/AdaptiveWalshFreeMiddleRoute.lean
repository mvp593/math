/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSparseBridge
import OAI.Computability.NearSquareRoot.PrecisionFlatWalshNodeIndex
import OAI.Computability.NearSquareRoot.PhysicalWalshNodeRouteIO

namespace AdaptiveTape.FreeMiddleRoute
open OAI.Computability.NearSquareRoot KernelPass KernelPass.Rect KernelPass.Rect.Binary
open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication Code Space PhysicalWalsh PhysicalWalshNode
open scoped Classical
noncomputable section

/-- The word is compiled in *read* direction (output to input). A forward
matrix `pushAddress` for this permutation would compile the inverse instead. -/
def readWord {A : ℕ} (e : Bits A ≃ₗ[ZMod 2] Bits A) : KernelColumn.Word A :=
  KernelColumn.compile e.toLinearMap.toMatrix' (by
    apply IsUnit.ne_zero
    apply (Matrix.isUnit_iff_isUnit_det _).mp
    apply LinearMap.isUnit_toMatrix'_iff.mpr
    exact ⟨⟨e.toLinearMap, e.symm.toLinearMap, by ext; simp, by ext; simp⟩, rfl⟩)

private def readAddr {A h : ℕ} (w : KernelColumn.Word A) (u : Addr A h) : Addr A h :=
  w.foldr (fun g x => xorColumn g ∘ x) u

private theorem readAddr_spec {A h : ℕ} (w : KernelColumn.Word A) (u : Addr A h) :
    expose h (readAddr w u) = (KernelColumn.wordMatrix w).mulVec ∘ expose h u := by
  induction w with
  | nil => funext c; simp [readAddr, KernelColumn.wordMatrix]
  | cons g w ih =>
    funext c a
    let x := readAddr w u
    let v : KernelColumn.Address A h 2 := fun a c t => x c a t
    have hgate : expose h (xorColumn g ∘ x) c = (KernelColumn.gateMatrix g).mulVec (expose h x c) := by
      simpa [expose, xorColumn, KernelColumn.pass, v] using (KernelColumn.pass_at g c.2 v c.1)
    change expose h (xorColumn g ∘ x) c a = _
    rw [hgate, congrFun ih c]
    exact (congrFun (Matrix.mulVec_mulVec (expose h u c) _ _) a)

private theorem readAddr_compile {A h : ℕ} (e : Bits A ≃ₗ[ZMod 2] Bits A) (u : Addr A h) :
    readAddr (readWord e) u = freeBridgeRoute e.toEquiv u := by
  apply (expose h).injective
  rw [readAddr_spec, show KernelColumn.wordMatrix (readWord e) = e.toLinearMap.toMatrix' from
    KernelColumn.wordMatrix_compile _ _, freeBridgeRoute, Equiv.apply_symm_apply]
  funext c
  exact LinearMap.toMatrix'_mulVec _ _

/-- Apply packed gates in list order to the data. As each gate is a read,
this produces the fold-right address action, not its inverse. -/
def runWord {a : ℕ} (s : Shape) (w : KernelColumn.Word (a+1)) (x : Data s) : Data s :=
  w.foldl (fun x g => xor a g s x) x

private theorem runWord_at {a : ℕ} (s : Shape) (w : KernelColumn.Word (a+1))
    (x : Data s) (n : ℕ) :
    runWord s w x n = x (w.foldr (fun g k => xorIndex a g s k) n) := by
  induction w generalizing x with
  | nil => rfl
  | cons g w ih => exact ih (xor a g s x)

theorem runWord_rowPos {a : ℕ} (s : Shape) (w : KernelColumn.Word (a+1))
    (x : Data s) (g : ℕ) (u : FlatWalshNode.NodeAddress a s) (t : Fin s.suff) :
    runWord s w x (FlatWalshNode.rowPos a s g u t) =
      x (FlatWalshNode.rowPos a s g (readAddr w u) t) := by
  rw [runWord_at]
  congr 1
  induction w with
  | nil => rfl
  | cons gate rest ih =>
    simp only [List.foldr_cons, ih, FlatWalshNode.xorIndex_rowPos]
    rfl

private def packed {a W : ℕ} (t : XorInput W) :=
  PhysicalWalsh.packet (work a W) t.shape (fun _ : Fin 1 => t.row)

private def routed {a W : ℕ} (w : KernelColumn.Word (a+1)) (t : XorInput W) : XorInput W :=
  { t with row := runWord t.shape w t.row }

/-- Compose the actual singleton-packet commands, without gathering an address
at a time. The base copy costs one scan; the deck bound is reused. -/
theorem runWord_task {a W : ℕ} {scan arena : Shape → ℕ}
    (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    (routes : XorRuns a W scan arena) (w : KernelColumn.Word (a+1)) :
    BoundedTask (fun t : XorInput W => (w.length+1)*scan t.shape) (fun t => arena t.shape)
      (fun t => send (packed (a := a) t)) (fun t => send (packed (a := a) (routed (a := a) w t))) := by
  induction w with
  | nil =>
    have room : FitsLayout (⟨scan,arena,cost,fun _ _ _ _ => True⟩ : Meter Shape) (work a W) :=
      PhysicalWalshContext.fitsLayout _ _ _ fit
    exact (PhysicalWalshGrid.easyWithin (fun t : XorInput W => arena t.shape) Easy.identity
      (packed (a := a)) 4 (fun t => room.packet t.shape _)).mono
        (fun t => by simpa using cost t.shape) (fun _ => le_rfl)
  | cons g w ih =>
    let next (t : XorInput W) : XorInput W := { t with row := xor a g t.shape t.row }
    exact ((routes g).compose (ih.on next)).mono
      (fun t => by simp [next, List.length_cons, Nat.add_mul]; omega)
      (fun t => by simp [next])

/-- The compiled read permutation of the live packet. Prefix group and suffix
index are unchanged; the routine does not select individual addresses. -/
theorem compiled_task {a W : ℕ} {scan arena : Shape → ℕ}
    (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    (routes : XorRuns a W scan arena) (e : Bits (a+1) ≃ₗ[ZMod 2] Bits (a+1)) :
    ∃ out : XorInput W → XorInput W, (∀ t, (out t).shape = t.shape) ∧
      BoundedTask (fun t => ((readWord e).length+1)*scan t.shape) (fun t => arena t.shape)
        (fun t => send (packed (a := a) t)) (fun t => send (packed (a := a) (out t))) ∧
      ∀ (t : XorInput W) (g : ℕ) (u : FlatWalshNode.NodeAddress a t.shape) (q : Fin t.shape.suff),
        Dusk.mark ((out t).row (FlatWalshNode.rowPos a t.shape g u q)) =
          Dusk.mark (t.row (FlatWalshNode.rowPos a t.shape g (freeBridgeRoute e.toEquiv u) q)) := by
  refine ⟨routed (a := a) (readWord e), fun _ => rfl, runWord_task cost fit routes _, ?_⟩
  intro t g u q
  change Dusk.mark (runWord t.shape (readWord e) t.row _) = _
  rw [runWord_rowPos, readAddr_compile]

private def retag {A B : ℕ} (h : A = B) : Bits A ≃ₗ[ZMod 2] Bits B :=
  LinearEquiv.piCongrLeft' _ _ (finCongr h)

private theorem route_retag {A B h : ℕ} (eq : A = B) (e : Bits A ≃ₗ[ZMod 2] Bits A) (u : Addr B h) :
    cast (congrArg (fun n => Addr n h) eq.symm)
      (freeBridgeRoute (((retag eq).symm.trans e).trans (retag eq)).toEquiv u) =
      freeBridgeRoute e.toEquiv (cast (congrArg (fun n => Addr n h) eq.symm) u) := by
  subst B
  rfl

/-- One selected free-middle contribution, before applying its output phase.
The matrix entry statement identifies the read chosen by the actual tape
command with the originally selected middle, including its separate sign. -/
theorem selected_quadratic_task {m b a W : ℕ} (p : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (j : Fin (p+1)) {v w : BitLabel (2*m) b} (hw : w ∈ bitTargets f.val) (hv : v ∈ bitSources f.val)
    (axes : Charged.Axes (m := p) (walshRoutingGeometry m b) = a+1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    (routes : FlatXorRuns a W scan arena) :
    ∃ (e : Bits (a+1) ≃ₗ[ZMod 2] Bits (a+1))
      (Q : Matrix (Fin (Charged.Axes (m := p) (walshRoutingGeometry m b)))
        (Fin (Charged.Axes (m := p) (walshRoutingGeometry m b))) (ZMod 2))
      (out : XorInput W → XorInput W),
      (∀ t, (out t).shape = t.shape) ∧
      BoundedTask (fun t => ((readWord e).length+1)*scan t.shape) (fun t => arena t.shape)
        (fun t => send (packed (a := a) t)) (fun t => send (packed (a := a) (out t))) ∧
      (∀ (t : XorInput W) (g : ℕ) (u : FlatWalshNode.NodeAddress a t.shape) (q : Fin t.shape.suff),
        Dusk.mark ((out t).row (FlatWalshNode.rowPos a t.shape g u q)) =
          Dusk.mark (t.row (FlatWalshNode.rowPos a t.shape g (freeBridgeRoute e.toEquiv u) q))) ∧
      ∀ h (u z : Addr (a+1) h),
        let untag := cast (congrArg (fun n => Addr n h) axes.symm)
        oneRow (((walshFreeKernelFactors p f).middle j w v).eval h) (untag u) (untag z) =
          if freeBridgeRoute e.toEquiv u = z then freeBridgeSign (freePhaseEval Q) (untag u) else 0 := by
  obtain ⟨r, Q, hr⟩ := walshFreeMiddle_quadraticRouted p f j hw hv
  let e := ((retag axes).symm.trans r).trans (retag axes)
  obtain ⟨out, shape, run, read⟩ := compiled_task cost fit (xorRuns_of_flat cost fit routes) e
  refine ⟨e, Q, out, shape, run, read, ?_⟩
  intro h u z untag
  rw [hr, ← route_retag axes r u]
  change (if untag (freeBridgeRoute e.toEquiv u) = untag z then _ else _) = _
  simp only [untag, cast_inj]

theorem selected_task {m b a W : ℕ} (p : ℕ) (f : FreeBitRectangle 2 (2*m) b)
    (j : Fin (p+1)) {v w : BitLabel (2*m) b} (hw : w ∈ bitTargets f.val) (hv : v ∈ bitSources f.val)
    (axes : Charged.Axes (m := p) (walshRoutingGeometry m b) = a+1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords a W) Shape.w (Header.wire (a+1)) s ≤ arena s)
    (routes : FlatXorRuns a W scan arena) :
    ∃ (e : Bits (a+1) ≃ₗ[ZMod 2] Bits (a+1))
      (phase : Bits (Charged.Axes (m := p) (walshRoutingGeometry m b)) → ZMod 2)
      (out : XorInput W → XorInput W),
      (∀ t, (out t).shape = t.shape) ∧
      BoundedTask (fun t => ((readWord e).length+1)*scan t.shape) (fun t => arena t.shape)
        (fun t => send (packed (a := a) t)) (fun t => send (packed (a := a) (out t))) ∧
      (∀ (t : XorInput W) (g : ℕ) (u : FlatWalshNode.NodeAddress a t.shape) (q : Fin t.shape.suff),
        Dusk.mark ((out t).row (FlatWalshNode.rowPos a t.shape g u q)) =
          Dusk.mark (t.row (FlatWalshNode.rowPos a t.shape g (freeBridgeRoute e.toEquiv u) q))) ∧
      ∀ h (u z : Addr (a+1) h),
        let untag := cast (congrArg (fun n => Addr n h) axes.symm)
        oneRow (((walshFreeKernelFactors p f).middle j w v).eval h) (untag u) (untag z) =
          if freeBridgeRoute e.toEquiv u = z then freeBridgeSign phase (untag u) else 0 := by
  obtain ⟨e,Q,out,shape,run,read,matrix⟩ := selected_quadratic_task p f j hw hv axes cost fit routes
  exact ⟨e,freePhaseEval Q,out,shape,run,read,matrix⟩

/-- Exact arithmetic still to be applied to the routed payload: one output
sign, not another address selection or a dense middle matrix multiplication. -/
theorem signed_read_mulVec {A h : ℕ} (e : Bits A ≃ₗ[ZMod 2] Bits A) (φ : Bits A → ZMod 2)
    (M : Matrix (Addr A h) (Addr A h) ℚ)
    (hm : ∀ u z, M u z = if freeBridgeRoute e.toEquiv u = z then freeBridgeSign φ u else 0)
    (x : Addr A h → ℚ) (u : Addr A h) :
    M.mulVec x u = freeBridgeSign φ u * x (freeBridgeRoute e.toEquiv u) := by
  classical
  rw [Matrix.mulVec_apply, dotProduct, Finset.sum_eq_single (freeBridgeRoute e.toEquiv u)]
  · simp [hm]
  · intro z _ hz
    simp [hm, Ne.symm hz]
  · simp

#print axioms selected_quadratic_task
#print axioms selected_task

end
end AdaptiveTape.FreeMiddleRoute
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
