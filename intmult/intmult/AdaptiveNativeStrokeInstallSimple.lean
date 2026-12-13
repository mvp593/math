/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeInstallWire
import AdaptiveNativeStrokeBasicWire

/-! # Singleton install gates are `BasicWire.simple`, with a `Poly` RawIssue wire

Per chapters 03-04 (priced gate control expansion), explicitly:
* every member of `StrokeSingleton.switchGates j s` is `BasicWire.simple`;
* every member of `StrokeSingleton.installGates j u axes` (each `oneGates`
  block is `across/feedPair/pair/feedPair/pair/across`, none `pull`/`post`)
  is `BasicWire.simple`, hence so is every member of the append;
* composing `StrokeInstallWireSlim42.installWire` (which outputs exactly
  `(switchGates j s ++ installGates j (mark v) axes).map gateCode`, no pull)
  with `polyPush BasicWire.basic` yields a uniform `Poly` wire producing
  exactly the mapped `BasicWire.RawIssue` list for those gates, via
  `BasicWire.basic_list`.

Gate opcode convention is `StrokeFanWireSlim40.gateCode` throughout
(via the two imported wires). All parameters `p k f m`, and `j s v axes
width`, vary; nothing is hardcoded. No final pull gate. Namespace
`AdaptiveTape.StrokeMinor.StrokeInstallWireSlim44Simple`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.StrokeInstallWireSlim44Simple

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.AstraPivot
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor.EntryWire (encWord encLabel)

noncomputable section

variable {p k f m : ℕ}

/-! ## `BasicWire.simple` for switch and install gates -/

theorem simple_switchGates (j : Fin m) (s : Bool) :
    ∀ g ∈ StrokeSingleton.switchGates (p := p) (k := k) (n := 2 ^ f) (m := m) j s,
      BasicWire.simple g := by
  intro g hg
  cases s with
  | false =>
    simp [StrokeSingleton.switchGates] at hg
  | true =>
    simp [StrokeSingleton.switchGates] at hg
    subst hg
    trivial

theorem simple_oneGates (j : Fin m) (a : Axis p k) (c : ZMod (2 ^ f)) :
    ∀ g ∈ StrokeSingleton.oneGates (p := p) (k := k) (n := 2 ^ f) (m := m) j a c,
      BasicWire.simple g := by
  intro g hg
  simp only [StrokeSingleton.oneGates, List.mem_cons,
    List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> trivial

theorem simple_installGates (j : Fin m) (u : Reserve p k (2 ^ f))
    (axes : List (Axis p k)) :
    ∀ g ∈ StrokeSingleton.installGates (p := p) (k := k) (n := 2 ^ f) (m := m) j u axes,
      BasicWire.simple g := by
  intro g hg
  simp only [StrokeSingleton.installGates, List.mem_flatMap] at hg
  obtain ⟨a, -, hg⟩ := hg
  exact simple_oneGates j a (u a) g hg

/-- **All switch+install gates are simple** (no `pull`, no `post`). -/
theorem simple_switch_append_install (j : Fin m) (s : Bool)
    (u : Reserve p k (2 ^ f)) (axes : List (Axis p k)) :
    ∀ g ∈ StrokeSingleton.switchGates (p := p) (k := k) (n := 2 ^ f) (m := m) j s ++
        StrokeSingleton.installGates (p := p) (k := k) (n := 2 ^ f) (m := m) j u axes,
      BasicWire.simple g := by
  intro g hg
  rw [List.mem_append] at hg
  cases hg with
  | inl hg => exact simple_switchGates j s g hg
  | inr hg => exact simple_installGates j u axes g hg

/-- Specialisation to the actual singleton coefficient `u = mark v`. -/
theorem simple_switch_append_install_mark (j : Fin m) (s : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) :
    ∀ g ∈ StrokeSingleton.switchGates (p := p) (k := k) (n := 2 ^ f) (m := m) j s ++
        StrokeSingleton.installGates (p := p) (k := k) (n := 2 ^ f) (m := m) j (mark v) axes,
      BasicWire.simple g :=
  simple_switch_append_install j s (mark v) axes

/-! ## The composed `Poly` wire to exact mapped `RawIssue`s -/

/-- Physical input: `(width, m)` context tallies paired with the
`StrokeInstallWireSlim42` install input. -/
abbrev InstallSimpleInput := (Tally × Tally) × StrokeInstallWireSlim42.InstallInput

/-- The composed wire: run the install wire to coded gates
`(switchGates ++ installGates).map gateCode`, then push `BasicWire.basic`
over the codes at the `(width, m)` context. -/
def installSimple (q : InstallSimpleInput) : List BasicWire.RawIssue :=
  polyPush BasicWire.basic (q.1, StrokeInstallWireSlim42.installWire q.2)

/-- **`installSimple` is `Poly`**, uniformly for all parameters:
`Poly.push` of `BasicWire.basic` precomposed with the pair of the context
projection and `installWire`. -/
theorem installSimple_poly : Poly installSimple := by
  have hprep : Poly (fun q : InstallSimpleInput =>
      ((q.1, StrokeInstallWireSlim42.installWire q.2) :
        (Tally × Tally) × List StrokeFanWireSlim40.GateCode)) :=
    (by fun_prop : Poly (fun q : InstallSimpleInput => q.1)).pair
      ((by fun_prop : Poly (fun q : InstallSimpleInput => q.2)).compose
        StrokeInstallWireSlim42.installWire_poly)
  have hpush : Poly (polyPush BasicWire.basic) :=
    Poly.push (([], []) : Tally × Tally) (([], [], [], []) :
      StrokeFanWireSlim40.GateCode) BasicWire.basic_poly
  exact hprep.compose hpush

/-- **Exact mapped `RawIssue`s for switch+install gates**: on actual
tallies, `installSimple` outputs exactly
`(switchGates j s ++ installGates j (mark v) axes).map
  (fun g => (g.calls.map (BasicWire.ordinal width), ScanRaw.rawScans g))`,
for arbitrary `p k f m j s v axes width`. No final pull. -/
theorem installSimple_eq_map_raw (width : ℕ) (j : Fin m) (s : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) :
    installSimple
        ((tally width, tally m),
          (((tally (2 ^ f), tally p, tally j.val, encLabel v),
            axes.map (fun a => (tally (axisIndex p k a).val, tally a.1.val,
              encWord a.2))), s)) =
      (StrokeSingleton.switchGates (p := p) (k := k) (n := 2 ^ f) (m := m) j s ++
        StrokeSingleton.installGates (p := p) (k := k) (n := 2 ^ f) (m := m)
          j (mark v) axes).map
        (fun g => (g.calls.map (BasicWire.ordinal width), ScanRaw.rawScans g)) := by
  unfold installSimple
  rw [StrokeInstallWireSlim42.installWire_eq_map (n := 2 ^ f) j s v axes]
  exact BasicWire.basic_list width _ (simple_switch_append_install_mark j s v axes)

#print axioms simple_switchGates
#print axioms simple_oneGates
#print axioms simple_installGates
#print axioms simple_switch_append_install_mark
#print axioms installSimple_poly
#print axioms installSimple_eq_map_raw

end
end AdaptiveTape.StrokeMinor.StrokeInstallWireSlim44Simple
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
