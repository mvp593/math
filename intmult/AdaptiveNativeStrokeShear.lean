/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotEmit

/-! Explicit two-gate realization of `PivotLegal.shear_ok`, with the
general shear `g` resolved for `Op.align` / `Op.unalign` as the relative
equiv of the pinned diagram at the endpoint's point. No choice is used:
the gate list, its run, its (empty) trace and its length are all explicit. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeShear
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot

noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512

variable {p k n m f : ℕ} {hp : 0 < p}

/-- The pull-back block of a general `g`, as in `shear_ok`: `x ↦ -(g.symm (x,0)).2`. -/
def pullHom (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    Reserve p k n →+ Pair n where
  toFun := fun x => -(g.symm (x, 0)).2
  map_zero' := by change -(g.symm 0).2 = 0; simp
  map_add' := fun x y => by
    rw [show (x + y, (0 : Pair n)) = (x, 0) + (y, 0) by simp, map_add]; simp [add_comm]

/-- The post block of a general `g`, as in `shear_ok`: `x ↦ (g (0,x)).1`. -/
def postHom (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    Pair n →+ Reserve p k n where
  toFun := fun x => (g (0, x)).1
  map_zero' := by change (g 0).1 = 0; simp
  map_add' := fun x y => by
    rw [show ((0 : Reserve p k n), x + y) = (0, x) + (0, y) by simp, map_add]; rfl

/-- The explicit two-gate list for a general shear at slot `j`. -/
def shearGates (j : Fin m)
    (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    List (Gate p k n m) :=
  [.post j (postHom g), .pull j (pullHom g)]

theorem shearGates_run (j : Fin m)
    (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) (x : Addr p k n m) :
    Gate.run (shearGates j g) x = onPair j (Relative.shear g) x := by
  simp [shearGates, onPair, visit, Relative.shear, Gate.run, Gate.step,
    pullHom, postHom, sub_eq_add_neg]

theorem shearGates_run_fun (j : Fin m)
    (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    Gate.run (shearGates j g) = ⇑(onPair j (Relative.shear g)) :=
  funext (shearGates_run j g)

/-- Both gates are uncharged: the trace is empty. -/
theorem shearGates_trace (j : Fin m)
    (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    Gate.trace (shearGates j g) = [] := by
  simp [shearGates, Gate.trace, Gate.calls]

theorem shearGates_trace_length (j : Fin m)
    (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    (Gate.trace (shearGates j g)).length = 0 := by
  simp [shearGates_trace]

theorem shearGates_length (j : Fin m)
    (g : (Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n)) :
    (shearGates j g).length = 2 := rfl

theorem shearGates_back_back (s : List (Gate p k n m)) : Gate.back (Gate.back s) = s := by
  have hundo : ∀ g : Gate p k n m, g.undo.undo = g := fun g => by cases g <;> simp [Gate.undo]
  have hid : (fun g : Gate p k n m => g.undo.undo) = id := funext hundo
  have hcomp : Gate.undo ∘ Gate.undo = id := funext hundo
  simp [Gate.back, List.map_map, hcomp]

/-- The relative equiv of the pinned diagram at the point of an endpoint:
this is exactly the `g` used by `Pin.atlas` for both local moves. -/
def relAt [Fact p.Prime] (hp2 : 2 < p) {b : Bool} (e : Endpt k (Fact.out : p.Prime).pos b) :
    (Reserve p k (2 ^ f) × Pair (2 ^ f)) ≃+ (Reserve p k (2 ^ f) × Pair (2 ^ f)) :=
  (Pin.diagram (p : ZMod (2 ^ f))⁻¹ e.2.1 (prime_unit hp2 f)).rel (point e)

/-- Explicit gates for `Op.align`: `route` of align is `localSrc`, i.e.
`onPair j (Relative.shear (relAt hp2 e))`. -/
def alignGates [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) : List (Gate p k (2 ^ f) m) :=
  shearGates j (relAt (f := f) hp2 e)

/-- Explicit gates for `Op.unalign`: the reversed undo of the align gates
for the destination endpoint (whose point/diagram give the same form). -/
def unalignGates [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) : List (Gate p k (2 ^ f) m) :=
  Gate.back (shearGates j (relAt (f := f) hp2 e))

theorem alignGates_run [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) (x : Addr p k (2 ^ f) m) :
    Gate.run (alignGates (f := f) hp2 j e) x =
      Pin.route hp2 k m f (.align j e) x := by
  rw [alignGates, shearGates_run]
  simp only [Pin.route, Pin.charts, Pin.atlas, relAt,
    OAI.Computability.NearSquareRoot.Interchange.StageRoute.Layout.perm]

theorem alignGates_run_fun [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    Gate.run (alignGates (f := f) hp2 j e) =
      ⇑(Pin.route hp2 k m f (.align j e)) :=
  funext (alignGates_run hp2 j e)

theorem alignGates_trace [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    Gate.trace (alignGates (f := f) hp2 j e) = [] :=
  shearGates_trace j _

theorem alignGates_trace_length [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    (Gate.trace (alignGates (f := f) hp2 j e)).length = 0 := by
  rw [alignGates_trace]; rfl

theorem alignGates_length [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos false) :
    (alignGates (f := f) hp2 j e).length = 2 :=
  shearGates_length j _

theorem unalignGates_run [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) (x : Addr p k (2 ^ f) m) :
    Gate.run (unalignGates (f := f) hp2 j e) x =
      Pin.route hp2 k m f (.unalign j e) x := by
  have hroute : Pin.route hp2 k m f (.unalign j e) =
      (onPair j (Relative.shear (relAt (f := f) hp2 e))).symm := by
    simp only [Pin.route, Pin.charts, Pin.atlas, relAt,
      OAI.Computability.NearSquareRoot.Interchange.StageRoute.Layout.perm]
  rw [hroute, eq_comm, Equiv.symm_apply_eq]
  show x = onPair j (Relative.shear (relAt (f := f) hp2 e))
    (Gate.run (unalignGates (f := f) hp2 j e) x)
  rw [← shearGates_run]
  have h := Gate.run_back (Gate.back (shearGates j (relAt (f := f) hp2 e))) x
  rw [shearGates_back_back] at h
  exact h.symm

theorem unalignGates_run_fun [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    Gate.run (unalignGates (f := f) hp2 j e) =
      ⇑(Pin.route hp2 k m f (.unalign j e)) :=
  funext (unalignGates_run hp2 j e)

theorem unalignGates_trace [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    Gate.trace (unalignGates (f := f) hp2 j e) = [] := by
  simp [unalignGates, Gate.trace_back, shearGates_trace]

theorem unalignGates_trace_length [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    (Gate.trace (unalignGates (f := f) hp2 j e)).length = 0 := by
  rw [unalignGates_trace]; rfl

theorem unalignGates_length [Fact p.Prime] (hp2 : 2 < p) (j : Fin m)
    (e : Endpt k (Fact.out : p.Prime).pos true) :
    (unalignGates (f := f) hp2 j e).length = 2 := by
  simp [unalignGates, Gate.back, shearGates_length]

end
#print axioms shearGates_run
#print axioms alignGates_run
#print axioms unalignGates_run
#print axioms alignGates_trace_length
#print axioms unalignGates_trace_length
end AdaptiveTape.NativeSite.AstraMint.StrokeShear
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
