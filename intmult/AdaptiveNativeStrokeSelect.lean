/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSegment

/-! Source selection by tally ranks (chapters 03-04 abstraction).

For every index `i`, controls are `c i : List (Tally × X)` and sources are
`s i : List Y`.  The output at `i` is

  `(c i).map (fun e => (e.2, Iter.pick default (s i, e.1)))`,

i.e. each control `(tally n, x)` is paired with the source at rank `n`
(`Iter.search` when `n < (s i).length`), and with `default` when the rank
is out of range (`Iter.pick` drops past the end and takes `headD`).

The circuit is a *shared-context bounded map*: the source list is replicated
once per control (`Fast.replicate`), paired with the controls by the Easy
`zipFair`, and the Easy step `step` (second projection paired with
`Iter.pick`) is mapped over the pairs (`Easy.mapping`).  No per-control
copy of the sources is recomputed from scratch beyond this one replication.

Budget: the only quantitative premise is

  `Cost R N (fun i => ((c i).length + 1) * (size (c i) + size (s i) + 1))`,

exactly `controls.length * (size controls + size sources + 1)` up to the
 harmless `+1` on the length (needed at length `0`, where reading the input
still costs).  Under it the input fits and every stage is `Fast R N`, so the
selection is a `BoundedTask` at clock `bill R N e` for a fixed exponent `e`,
uniform in all of `I`, `X`, `Y`, `c`, `s`, `R`, `N` (no hardcoded `m`, `p`). -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeSelect
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code

variable {I X Y : Type} [Codec X] [Codec Y] [Inhabited X] [Inhabited Y]
variable {R N : I → ℕ} {c : I → List (Tally × X)} {s : I → List Y}

/-- One selection step: keep the payload `e.2`, select by the tally rank. -/
def step (d : Y) (p : (Tally × X) × List Y) : X × Y :=
  (p.1.2, Iter.pick d (p.2, p.1.1))

/-- Select, for every control, the source at its tally rank (default if out
of range), keeping the control payload. -/
def select (d : Y) (p : List (Tally × X) × List Y) : List (X × Y) :=
  p.1.map (fun e => (e.2, Iter.pick d (p.2, e.1)))

omit [Inhabited X] [Inhabited Y] in
theorem step_easy (d : Y) : Easy (step (X := X) (Y := Y) d) := by
  unfold step
  fun_prop

theorem select_length (d : Y) (p : List (Tally × X) × List Y) :
    (select d p).length = p.1.length := by simp [select]

/-- Every tally is the canonical tally of its length. -/
theorem tally_eq (t : Tally) : t = tally t.length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a
    show () :: t = tally ((() :: t).length)
    rw [List.length_cons, tally_succ, ih, tally_length]

omit [Inhabited X] [Inhabited Y] in
/-- Valid-rank reading: a control whose rank is in range contributes exactly
the source at that rank. -/
theorem select_mem_of_valid {d : Y} {i : I} {e : Tally × X} (he : e ∈ c i)
    (h : e.1.length < (s i).length) :
    (e.2, (s i)[e.1.length]'h) ∈ select d (c i, s i) := by
  rw [select]
  refine List.mem_map.mpr ⟨e, he, ?_⟩
  have hp : Iter.pick d ((c i, s i).2, e.1) = (s i)[e.1.length]'h := by
    have e1 : e.1 = tally e.1.length := tally_eq e.1
    conv_lhs => rw [e1]
    exact Iter.search (s i) d e.1.length h
  rw [hp]

omit [Codec X] [Codec Y] [Inhabited X] [Inhabited Y] in
/-- Out-of-range reading: a control whose rank is past the end of the
sources contributes the default. -/
theorem select_mem_of_invalid {d : Y} {i : I} {e : Tally × X} (he : e ∈ c i)
    (h : (s i).length ≤ e.1.length) :
    (e.2, d) ∈ select d (c i, s i) := by
  rw [select]
  refine List.mem_map.mpr ⟨e, he, ?_⟩
  unfold Iter.pick
  have hd : (s i).drop e.1.length = [] := by
    apply List.eq_nil_of_length_eq_zero
    rw [List.length_drop]
    omega
  simp [hd]

omit [Inhabited X] [Inhabited Y] in
omit [Codec X] [Codec Y] [Inhabited X] [Inhabited Y] in
theorem zipFair_replicate (d₀ : Tally × X) (e₀ : List Y) (l : List (Tally × X))
    (src : List Y) :
    zipFair d₀ e₀ (l, List.replicate l.length src) = l.map (fun e => (e, src)) := by
  have h := fair (fun e : Tally × X => e) (fun _ => src) l d₀ e₀
  simpa [List.map_const'] using h

/-- The selection circuit: one replication of the sources, one `zipFair`
pairing with the controls, one Easy mapped `Iter.pick` step.  The premise
`hc` is exactly the stated runtime budget (up to the harmless `length + 1`). -/
theorem select_fast (d : Y)
    (hc : Cost R N (fun i => ((c i).length + 1) * (size (c i) + size (s i) + 1))) :
    Fast R N (fun i => (c i, s i)) (fun i => select d (c i, s i)) := by
  have ent : Fits R N (fun i => (c i, s i)) :=
    hc.mono (fun i => by rw [size_prod]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have lenF : Fast R N (fun i => (c i, s i)) (fun i => tally (c i).length) := by
    have hr : Fast R N (fun i => (c i, s i)) (fun i => ruler (c i)) :=
      Fast.easy ent (Easy.ruler Easy.fst)
    refine hr.eq (fun i => ?_)
    show ruler (c i) = tally (c i).length
    simp [ruler, tally, List.map_const']
  have srcF : Fast R N (fun i => (c i, s i)) s := Fast.easy ent Easy.snd
  have ctrlF : Fast R N (fun i => (c i, s i)) c := Fast.easy ent Easy.fst
  have repCost : Cost R N (fun i => ((c i).length + 1) * size (s i)) :=
    hc.mono (fun i => Nat.mul_le_mul_left _ (by omega))
  have repF : Fast R N (fun i => (c i, s i))
      (fun i => List.replicate (c i).length (s i)) :=
    Fast.replicate lenF srcF repCost
  have pairF := ctrlF.pair repF
  have zipF : Fast R N (fun i => (c i, s i))
      (fun i => (c i).map (fun e => (e, s i))) := by
    refine (pairF.thenDo (Fast.easy pairF.finish (easy_zip (default : Tally × X) ([] : List Y)))).eq
      (fun i => ?_)
    rw [zipFair_replicate]
  have stepF := zipF.thenDo (Fast.easy zipF.finish (step_easy d).mapping)
  refine stepF.eq (fun i => ?_)
  simp [select, step, List.map_map]

#print axioms select_fast
#print axioms select_mem_of_valid
#print axioms select_mem_of_invalid
end AdaptiveTape.NativeSite.AstraMint.StrokeSelect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
