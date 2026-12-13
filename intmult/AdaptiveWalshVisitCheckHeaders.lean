/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTag
import AdaptiveWalshConversionOrder
import OAI.Computability.NearSquareRoot.BoundedProgramForget

/-! # Actual `checkBlock` instruction generation from tally data alone

Input tape (exactly): `(tally (A k), tally (W k), Header.wire (A k) p.s,
[tally r₁, tally r₂, …])` where the tallies `rᵢ` are the role numbers
` (role w (degree l)).val` for the lanes `(w, l)` of `lanes k`, in
`lanes k` order (the same order as `scheduledCheckLedger` / `checkBlock`).

Generation, with no supplied axis instructions anywhere:

1. a `Poly` preparation expands the tally input into the list of
   `Parent.Seed`s `(tally (A k), (tally (W k), tally rᵢ), Header.wire …)`,
   one per lane role;
2. `Parent.axisHeaders` (forgotten to a plain `Task`), lifted over lists
   by the `mapRestricted` argument of `AdaptiveWalshVisitTag`, runs once
   per seed and produces, per lane, `((Parent.axes p src r).map p.ins)`;
3. flattening (a `Poly`) concatenates the per-lane blocks.

By `checkBlock_flatMap` the flattened list is exactly
`(checkBlock src p.k).map p.ins`: lane by lane in `lanes k` order, axes
`0, …, A k - 1` in ascending `finRange` order.  The whole pipeline is a
uniform polynomial `BoundedTask` in the size of the tally input. -/
namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode
open WalshGeneratedPhysical LevelRecursion
open private lanes degree from AdaptiveWalshScheduledChecks

noncomputable section

open private mapRestricted from AdaptiveWalshVisitTag

/-- Encoded check-generation input: arity tally, width tally, parent
shape wire, and the lane role tallies in `lanes k` order. -/
abbrev CheckInput := Tally × Tally × Header.Wire × List Tally

/-- One `Parent.Seed` from the compact tally input and one role tally. -/
def checkSeed (inp : CheckInput) (t : Tally) : Parent.Seed :=
  (inp.1, (inp.2.1, t), inp.2.2.1)

/-- All lane seeds from the compact tally input. -/
def checkSeeds (inp : CheckInput) : List Parent.Seed :=
  inp.2.2.2.map (checkSeed inp)

private def emitSeed (z : CheckInput × Tally) : Parent.Seed :=
  (z.1.1, (z.1.2.1, z.2), z.1.2.2.1)

private theorem emitSeed_easy : Easy emitSeed := by
  unfold emitSeed; fun_prop

/-- Preparation is polynomial: it only rearranges tallies already on tape
(stock components of the input) once per role tally. -/
private theorem checkSeeds_poly : Poly checkSeeds := by
  have hpair : Poly (fun inp : CheckInput => (inp, inp.2.2.2)) := by fun_prop
  have h := hpair.compose (Poly.push (default : CheckInput) (default : Tally) emitSeed_easy.poly)
  exact h

/-- Ghost domain: a parent, a check source and the lane roles as actual
`Fin (W p.k)` values. Only their tallies appear in the encoded input. -/
abbrev CheckRequest := Σ' p : Parent, CoreSource × List (Fin (W p.k))

def axisReq (j : CheckRequest) : List Parent.AxisRequest :=
  j.2.2.map (fun r => (⟨j.1, j.2.1, r⟩ : Parent.AxisRequest))

def checkInputOf (j : CheckRequest) : CheckInput :=
  (tally (A j.1.k), tally (W j.1.k), Header.wire (A j.1.k) j.1.s,
    j.2.2.map (fun r => tally r.val))

private theorem checkSeeds_checkInputOf (j : CheckRequest) :
    checkSeeds (checkInputOf j) = (axisReq j).map (fun i => i.1.seed i.2.2) := by
  simp [checkSeeds, checkSeed, checkInputOf, axisReq, Parent.seed]

/-- The flattened instruction list generated lane by lane. -/
def checkIns (j : CheckRequest) :=
  ((axisReq j).map (fun i => (i.1.axes i.2.1 i.2.2).map i.1.ins)).flatten

/-- Lane roles of `checkBlock`: `role w (degree l)` for `(w, l) ∈ lanes k`. -/
def laneRoles (k : ℕ) : List (Fin (W k)) :=
  (lanes k).map (fun a => role a.1 (degree a.2))

private theorem flatten_map (j : CheckRequest) :
    checkIns j = (axisReq j).flatMap (fun i => (i.1.axes i.2.1 i.2.2).map i.1.ins) := by
  simp [checkIns, List.flatMap_def]

private theorem axisReq_laneRoles (p : Parent) (src : CoreSource) :
    axisReq (⟨p, src, laneRoles p.k⟩ : CheckRequest) =
      (lanes p.k).map (fun a => (⟨p, src, role a.1 (degree a.2)⟩ : Parent.AxisRequest)) := by
  simp [axisReq, laneRoles, List.map_map]

/-- Exact identification: the generated list for the lane roles is
exactly `(checkBlock src p.k).map p.ins`, in `lanes k` order with
ascending axes (via `checkBlock_flatMap`). -/
private theorem checkIns_laneRoles (p : Parent) (src : CoreSource) :
    checkIns (⟨p, src, laneRoles p.k⟩ : CheckRequest) = ((checkBlock src p.k).map p.ins) := by
  rw [flatten_map, axisReq_laneRoles, checkBlock_flatMap, List.map_flatMap]
  rw [List.flatMap_map]
  apply List.flatMap_congr
  intro a _
  simp [Parent.axes]

/-- **Generation theorem.** From the tally input alone, a uniform
polynomial bounded task produces exactly the flattened per-lane
instruction lists `((p.axes src r).map p.ins)`. -/
theorem checkHeaders_gen : ∃ d C : ℕ,
    Space.BoundedTask
      (fun j : CheckRequest => C * (size (checkInputOf j) + 1) ^ d)
      (fun j : CheckRequest => C * (size (checkInputOf j) + 1) ^ d)
      (fun j => send (checkInputOf j))
      (fun j => send (checkIns j)) := by
  -- Per-lane task: `Parent.axisHeaders`, forgotten to a plain `Task`.
  obtain ⟨d₀, C₀, hAxis⟩ := Parent.axisHeaders
  have hTask : Code.Task (fun i : Parent.AxisRequest => C₀ * (size (i.1.seed i.2.2) + 1) ^ d₀)
      (fun i => send (i.1.seed i.2.2))
      (fun i => send ((i.1.axes i.2.1 i.2.2).map i.1.ins)) :=
    hAxis.forget
  have hDom : Dom (fun i : Parent.AxisRequest => size (i.1.seed i.2.2))
      (fun i : Parent.AxisRequest => C₀ * (size (i.1.seed i.2.2) + 1) ^ d₀) :=
    ⟨d₀, C₀, fun _ => le_rfl⟩
  have hPer : Task.BT (fun i : Parent.AxisRequest => size (i.1.seed i.2.2))
      (fun i => send (i.1.seed i.2.2))
      (fun i => send ((i.1.axes i.2.1 i.2.2).map i.1.ins)) :=
    ⟨_, hDom, hTask⟩
  -- Lift over the lane list (the `mapRestricted` argument).
  have hLift := (mapRestricted (fun i : Parent.AxisRequest => i.1.seed i.2.2)
    (fun i : Parent.AxisRequest => (i.1.axes i.2.1 i.2.2).map i.1.ins) hPer).map axisReq
  -- Preparation: tally input ↦ seed list, polynomial.
  have hPrep : Task.BT (fun j : CheckRequest => size (checkInputOf j))
      (fun j => send (checkInputOf j))
      (fun j => send ((axisReq j).map (fun i => i.1.seed i.2.2))) := by
    have h := checkSeeds_poly.on (q := checkInputOf) (Dom.base _)
    have heq : (fun j => send (checkSeeds (checkInputOf j)))
        = (fun j => send ((axisReq j).map (fun i => i.1.seed i.2.2))) :=
      funext (fun j => congrArg send (checkSeeds_checkInputOf j))
    rw [heq] at h
    exact h
  -- Compose preparation with the lifted per-lane generation.
  have hComp := hPrep.compose (hLift.mono (hPrep.length (Dom.base _)))
  -- Flatten the per-lane instruction blocks (`Poly`, hence `BT`).
  have hFlat : Task.BT (fun j : CheckRequest => size (checkInputOf j))
      (fun j => send (checkInputOf j))
      (fun j => send (checkIns j)) := by
    have h := hComp.compose ((Easy.flatten.poly).on (hComp.length (Dom.base _)))
    have heq : (fun j => send (((axisReq j).map
          (fun i => (i.1.axes i.2.1 i.2.2).map i.1.ins)).flatten))
        = (fun j => send (checkIns j)) := rfl
    rw [heq] at h
    exact h
  -- Package as a polynomial bounded task in the input size.
  obtain ⟨t, ht, htask⟩ := hFlat
  obtain ⟨d, C, b⟩ := (Dom.base (fun j : CheckRequest => size (checkInputOf j))).add ht
  refine ⟨d, C, ?_⟩
  have r := (Space.BoundedTask.of_time htask).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun _ => rfl)
  exact r.mono (fun j => (Nat.le_add_left ..).trans (b j)) b

/-- **Check headers theorem.** For every parent `p` and check source
`src`, from `(tally (A p.k), tally (W p.k), Header.wire (A p.k) p.s,`
the tallies `tally (role w (degree l)).val` for `(w, l) ∈ lanes p.k` in
`lanes p.k` order`)`, a uniform polynomial bounded task produces exactly
`send ((checkBlock src p.k).map p.ins)` — the actual instruction forest
of the check block, lane by lane with ascending axes. No axis
instructions are assumed or supplied. -/
theorem checkHeaders : ∃ d C : ℕ,
    Space.BoundedTask
      (fun i : Parent × CoreSource =>
        C * (size (checkInputOf (⟨i.1, i.2, laneRoles i.1.k⟩ : CheckRequest)) + 1) ^ d)
      (fun i : Parent × CoreSource =>
        C * (size (checkInputOf (⟨i.1, i.2, laneRoles i.1.k⟩ : CheckRequest)) + 1) ^ d)
      (fun i => send (checkInputOf (⟨i.1, i.2, laneRoles i.1.k⟩ : CheckRequest)))
      (fun i => send ((checkBlock i.2 i.1.k).map i.1.ins)) := by
  obtain ⟨d, C, h⟩ := checkHeaders_gen
  refine ⟨d, C, ?_⟩
  have h' := h.on (fun i : Parent × CoreSource => (⟨i.1, i.2, laneRoles i.1.k⟩ : CheckRequest))
  refine h'.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => ?_)
  exact congrArg send (checkIns_laneRoles i.1 i.2)

#print axioms checkHeaders_gen
#print axioms checkHeaders

end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
