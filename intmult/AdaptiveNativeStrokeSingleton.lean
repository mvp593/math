/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotInstall

/-! # Explicit gate list realizing the singleton chart

`AdaptiveNativeAstraPivotInstall` proves the existential statement
`Compiles.singleton_ok`: *some* gate list realizes
`onPair j (singleton hp c s v)` with charged trace
`4 * Fintype.card (Axis p k) + 1`.  Here the gate list is exhibited
explicitly, following the proof of `install_one`/`singleton_ok`,
with no `Classical.choose`:

* a conditional pair gate for the orientation `s` (`switchGates`:
  `[.pair j]` if `s`, else `[]`);
* for each axis `a` in an arbitrary nodup list `axes`, the six gates
  of `oneGates` (`[.across a, .feedPair j a c, .pair j,
  .feedPair j a (-c), .pair j, .across a]`), combined by `flatMap`
  into `installGates` with `c = mark v a`;
* the final pull gate `[.pull j (readOut c v).toAddMonoidHom]`.

For a nodup axis list this realizes `install j (mark v)` over the
finset of axes in the list; for a full axis list the sum is
`∑ a, mark v a • spike a = mark v`, so the whole list realizes
`onPair j (singleton hp c s v)` exactly.  Charged trace length is
`≤ 4 * axes.length + 1` and total gate-list length is
`≤ 6 * axes.length + 2` (each axis contributes 6 gates, of which
the two `.across` and two `.pair` are charged).  All parameters
`p k n m` vary.  No downstream imports. -/

namespace AdaptiveTape.NativeSite.AstraMint.StrokeSingleton
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot

noncomputable section

variable {p k n m : ℕ}

/-- The six gates installing one spike `c • spike a` (from
`Compiles.install_one`), in order. -/
def oneGates (j : Fin m) (a : Axis p k) (c : ZMod n) : List (Gate p k n m) :=
  [.across a, .feedPair j a c, .pair j, .feedPair j a (-c), .pair j, .across a]

theorem run_oneGates (j : Fin m) (a : Axis p k) (c : ZMod n) (x : Addr p k n m) :
    Gate.run (oneGates j a c) x = Compiles.install j (c • spike (R := ZMod n) a) x := by
  apply Prod.ext
  · funext b; by_cases h : b = a <;>
      simp [Gate.run, Gate.step, Q, Compiles.install, oneGates, h, spike]
    ring
  · apply Prod.ext
    · simp [Gate.run, Gate.step, Q, Compiles.install, oneGates]
    · funext b; by_cases h : b = a <;>
        simp [Gate.run, Gate.step, Q, Compiles.install, oneGates, h, spike]

theorem length_oneGates (j : Fin m) (a : Axis p k) (c : ZMod n) :
    (oneGates j a c).length = 6 := rfl

theorem trace_length_oneGates (j : Fin m) (a : Axis p k) (c : ZMod n) :
    (Gate.trace (oneGates j a c)).length = 4 := by
  simp [Gate.trace, oneGates, Gate.calls]

/-- Installing `u + w` is installing `u` and then `w`. -/
theorem install_add_apply (j : Fin m) (u w : Reserve p k n) (x : Addr p k n m) :
    Compiles.install j (u + w) x = Compiles.install j w (Compiles.install j u x) := by
  simp [Compiles.install, smul_add, add_assoc]

/-- The flatMap of the six-gate blocks over an axis list. -/
def installGates (j : Fin m) (u : Reserve p k n) (axes : List (Axis p k)) :
    List (Gate p k n m) :=
  axes.flatMap fun a => oneGates j a (u a)

theorem run_installGates (j : Fin m) (u : Reserve p k n) :
    ∀ (axes : List (Axis p k)), axes.Nodup → ∀ x : Addr p k n m,
      Gate.run (installGates j u axes) x =
        Compiles.install j (∑ a ∈ axes.toFinset, u a • spike (R := ZMod n) a) x := by
  intro axes
  induction axes with
  | nil =>
    intro _ x; simp [installGates, Compiles.install, Gate.run]
  | cons a axes ih =>
    intro hnd x
    obtain ⟨ha, hnd'⟩ := List.nodup_cons.mp hnd
    have hsum : (∑ b ∈ (a :: axes).toFinset, u b • spike (R := ZMod n) b) =
        u a • spike (R := ZMod n) a + ∑ b ∈ axes.toFinset, u b • spike (R := ZMod n) b := by
      rw [List.toFinset_cons, Finset.sum_insert (by simpa using ha)]
    rw [hsum, install_add_apply]
    show Gate.run (oneGates j a (u a) ++ installGates j u axes) x = _
    rw [Gate.run_append, run_oneGates, ih hnd']

theorem length_installGates (j : Fin m) (u : Reserve p k n) :
    ∀ axes : List (Axis p k), (installGates j u axes).length = 6 * axes.length := by
  intro axes
  induction axes with
  | nil => rfl
  | cons a axes ih =>
    show (oneGates j a (u a) ++ installGates j u axes).length = _
    rw [List.length_append, length_oneGates, ih]
    simp only [List.length_cons]; omega

theorem trace_length_installGates (j : Fin m) (u : Reserve p k n) :
    ∀ axes : List (Axis p k),
      (Gate.trace (installGates j u axes)).length = 4 * axes.length := by
  intro axes
  induction axes with
  | nil => rfl
  | cons a axes ih =>
    show (Gate.trace (oneGates j a (u a) ++ installGates j u axes)).length = _
    rw [Gate.trace_append, List.length_append, trace_length_oneGates, ih]
    simp only [List.length_cons]; omega

/-- The conditional pair gate for the orientation `s`. -/
def switchGates (j : Fin m) (s : Bool) : List (Gate p k n m) :=
  if s then [.pair j] else []

theorem run_switchGates (j : Fin m) (s : Bool) (x : Addr p k n m) :
    Gate.run (switchGates j s) x =
      (x.1, Function.update x.2.1 j (turn s (x.2.1 j)), x.2.2) := by
  cases s <;> simp [switchGates, Gate.run, Gate.step, Q, turn]

theorem length_switchGates (j : Fin m) (s : Bool) :
    ((switchGates j s : List (Gate p k n m))).length ≤ 1 := by
  unfold switchGates; split_ifs <;> simp

theorem trace_length_switchGates (j : Fin m) (s : Bool) :
    (Gate.trace (switchGates j s : List (Gate p k n m))).length ≤ 1 := by
  unfold switchGates; split_ifs <;> simp [Gate.trace, Gate.calls]

/-- The full explicit gate list for the singleton at slot `j`:
conditional pair, per-axis install blocks over `axes`, final pull. -/
def singletonGates (j : Fin m) (c : ZMod n) (s : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) : List (Gate p k n m) :=
  switchGates j s ++ installGates j (mark v) axes ++
    [.pull j (readOut c v).toAddMonoidHom]

theorem run_singletonGates (hp : 0 < p) (j : Fin m) (c : ZMod n) (s : Bool)
    (v : Lbl p k) (axes : List (Axis p k)) (hnd : axes.Nodup)
    (hfull : ∀ a : Axis p k, a ∈ axes) (x : Addr p k n m) :
    Gate.run (singletonGates j c s v axes) x =
      (x.1 + inject v (turn s (x.2.1 j)),
        Function.update x.2.1 j (turn s (x.2.1 j) + readOut c v x.1), x.2.2) := by
  have htoFinset : axes.toFinset = Finset.univ := Finset.eq_univ_of_forall fun a ↦ by
    exact List.mem_toFinset.mpr (hfull a)
  have hsum : (∑ a ∈ axes.toFinset,
        (mark v : Reserve p k n) a • spike (R := ZMod n) a : Reserve p k n) =
      (mark v : Reserve p k n) := by
    rw [htoFinset]
    funext i; simp [Finset.sum_apply, spike, mul_ite]
  show Gate.run (switchGates j s ++ installGates j (mark v) axes ++
    [.pull j (readOut c v).toAddMonoidHom]) x = _
  simp only [Gate.run_append]
  rw [run_installGates j (mark v) axes hnd, hsum, run_switchGates]
  have hwm : (readOut c v) (mark v : Reserve p k n) = 0 := by
    simp only [readOut, LinearMap.coe_mk, AddHom.coe_mk]
    rw [self_weight hp v]; simp
  simp [Gate.run, Gate.step, Compiles.install, inject, hwm]

theorem length_singletonGates (j : Fin m) (c : ZMod n) (s : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) :
    (singletonGates j c s v axes).length ≤ 6 * axes.length + 2 := by
  have h1 := length_switchGates (p := p) (k := k) (n := n) (m := m) j s
  have h2 := length_installGates (p := p) (k := k) (n := n) (m := m) j (mark v) axes
  show ((switchGates j s ++ installGates j (mark v) axes ++
    [Gate.pull j (readOut c v).toAddMonoidHom] : List (Gate p k n m))).length ≤ _
  rw [List.length_append, List.length_append, h2]; simp only [List.length_cons, List.length_nil]
  omega

theorem trace_length_singletonGates (j : Fin m) (c : ZMod n) (s : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) :
    (Gate.trace (singletonGates j c s v axes)).length ≤ 4 * axes.length + 1 := by
  have h1 := trace_length_switchGates (p := p) (k := k) (n := n) (m := m) j s
  have h2 := trace_length_installGates (p := p) (k := k) (n := n) (m := m) j (mark v) axes
  have hpull : (Gate.trace [Gate.pull j (readOut c v).toAddMonoidHom]).length = 0 := by
    simp [Gate.trace, Gate.calls]
  show (Gate.trace (switchGates j s ++ installGates j (mark v) axes ++
    [Gate.pull j (readOut c v).toAddMonoidHom] : List (Gate p k n m))).length ≤ _
  rw [Gate.trace_append, Gate.trace_append, List.length_append, List.length_append, h2, hpull]
  omega

/-- Main theorem: the explicit gate list over any nodup full axis
list runs to the singleton chart, with trace `≤ 4 * |axes| + 1`
and list length `≤ 6 * |axes| + 2`. -/
theorem singletonRun (hp : 0 < p) (j : Fin m) (c : ZMod n) (s : Bool) (v : Lbl p k)
    (axes : List (Axis p k)) (hnd : axes.Nodup) (hfull : ∀ a : Axis p k, a ∈ axes) :
    Gate.run (singletonGates j c s v axes) = ⇑(onPair j (singleton hp c s v)) ∧
      (Gate.trace (singletonGates j c s v axes)).length ≤ 4 * axes.length + 1 ∧
      (singletonGates j c s v axes).length ≤ 6 * axes.length + 2 := by
  refine ⟨?_, trace_length_singletonGates j c s v axes,
    length_singletonGates j c s v axes⟩
  funext x
  rw [run_singletonGates hp j c s v axes hnd hfull x]
  rfl

/-- Specialization to the full axis enumeration
`Finset.univ.toList`, recovering the `4 * Fintype.card (Axis p k) + 1`
charged trace of `Compiles.singleton_ok` with an explicit list. -/
theorem singletonRun_card (hp : 0 < p) (j : Fin m) (c : ZMod n) (s : Bool) (v : Lbl p k) :
    Gate.run (singletonGates j c s v Finset.univ.toList) =
        ⇑(onPair j (singleton hp c s v)) ∧
      (Gate.trace (singletonGates j c s v Finset.univ.toList)).length ≤
        4 * Fintype.card (Axis p k) + 1 ∧
      (singletonGates j c s v Finset.univ.toList).length ≤
        6 * Fintype.card (Axis p k) + 2 := by
  have h := singletonRun (p := p) (k := k) (n := n) (m := m) hp j c s v Finset.univ.toList
    (Finset.nodup_toList Finset.univ) (fun a ↦ Finset.mem_toList.mpr (Finset.mem_univ a))
  have hlen : (Finset.univ : Finset (Axis p k)).toList.length = Fintype.card (Axis p k) := by
    rw [Finset.length_toList, Finset.card_univ]
  rw [hlen] at h
  exact h

end
#print axioms singletonRun
#print axioms singletonRun_card
end AdaptiveTape.NativeSite.AstraMint.StrokeSingleton
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
