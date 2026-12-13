/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeSignedLabelMetered

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Exact linear-clock prep for the signed label meter (cluster 1)

`AdaptiveNativeSignedLabelMetered.prep` used `Poly prep` (a polynomial in
the whole `SignedJoinInput`, via `Poly.push` on `fill`).  This file
replaces that leaf charge by an exact `Computes` clock built from
`Code.generate` (replication charged `(len+1)*size value`, i.e. linear in
the replicated tally output) and `Task.left`/`Task.right` parallel
pairing.  The computed function is exactly `prep` (resp. one label's
`(fill width rows, flat)`); no bank reparsing is introduced.

Contents of this first checked cluster:
* `computes_pair` — parallel pairing of two `Computes` tasks on the same
  input, clock `size x + a x + (size (f x) + b x)`;
* `fillLabel_computes` — one `fill` replication via `Code.generate`;
* `labelPrepFn` / `labelPrep_computes` — exact one-label leaf.
-/

namespace AdaptiveTape.NativeLabelPrepLinear

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeLiveFieldStep
open AdaptiveTape.NativeLiveSignedJoin
open AdaptiveTape.NativeFieldUniformRow
open AdaptiveTape.NativeSignedLabelMetered

noncomputable section

/-- Parallel pairing: run `f` on the left (spectator = input), then `g`
on the right (spectator = `f x`).  Clock is the sum of the two leaf
clocks plus one input scan and one scan of the first output. -/
theorem computes_pair {X Y Z : Type*} [Codec X] [Codec Y] [Codec Z]
    {a : X → ℕ} {b : X → ℕ} {f : X → Y} {g : X → Z}
    (ha : Computes a f) (hb : Computes b g) :
    Computes (fun x => size x + a x + (size (f x) + b x)) (fun x => (f x, g x)) :=
  (Task.compose (Easy.clone : Easy (fun x : X => (x, x))) (ha.left send)).compose
    (hb.right (fun x => send (f x)))

/-- One label's prep leaf, exactly as inside `prep`: replicate the width
tally `l.1.2` once per row tally `l.1.1` and keep the flat stream. -/
def labelPrepFn (l : FlatFragmentLabel Record) : List Tally × List Record :=
  (fill l.1.2 l.1.1, l.2)

/-- Exact clock of one label leaf: input scan, the `generate` replication
charge `(rows.length+1) * size width`, one scan of the replicated counts,
one flat scan. -/
def labelWork (l : FlatFragmentLabel Record) : ℕ :=
  size l + (size l + (l.1.1.length + 1) * size l.1.2) +
    (size (fill l.1.2 l.1.1) + size l)

/-- The replication itself, via `Code.generate`: time is proportional to
the number of copies times the encoded size of the copied tally, plus one
scan extracting the two header tallies. -/
theorem fillLabel_computes :
    Computes (fun l : FlatFragmentLabel Record =>
        size l + (l.1.1.length + 1) * size l.1.2)
      (fun l => fill l.1.2 l.1.1) := by
  have hextract : Easy (fun l : FlatFragmentLabel Record => (l.1.1, l.1.2)) := by fun_prop
  have hc := Computes.comp (generate (X := Tally)) hextract
  refine hc.conform (fun _ => rfl) (fun _ => rfl) (fun l => ?_)
  simp [fill_eq]

/-- **One-label leaf (exact prep, linear clock).**  The flat stream is
carried by an `Easy` projection; the counts come from `generate`.  No
polynomial in any larger input appears. -/
theorem labelPrep_computes : Computes labelWork labelPrepFn := by
  have hflat : Easy (fun l : FlatFragmentLabel Record => l.2) := by fun_prop
  exact computes_pair fillLabel_computes hflat

/-- Size of a replicated tally list: one copy of the width tally per row. -/
theorem size_fill (w rows : Tally) :
    size (fill w rows) = rows.length * (size w + 1) + 1 := by
  induction rows with
  | nil => simp [fill]
  | cons t rest ih =>
    have : fill w (t :: rest) = w :: fill w rest := rfl
    rw [this, size_cons, ih]
    simp only [List.length_cons, Nat.succ_mul]
    omega

theorem size_fst_le {X Y : Type*} [Codec X] [Codec Y] (p : X × Y) :
    size p.1 ≤ size p := by
  have h := size_pos p.2
  simp [size_prod]
  omega

theorem size_snd_le {X Y : Type*} [Codec X] [Codec Y] (p : X × Y) :
    size p.2 ≤ size p := by
  have h := size_pos p.1
  simp [size_prod]
  omega

/-- One label's clock is linear in its own input size plus the size of its
replicated counts output: `(rows+1) * size width ≤ size fill + size l`. -/
theorem labelWork_le (l : FlatFragmentLabel Record) :
    labelWork l ≤ 4 * size l + 2 * size (fill l.1.2 l.1.1) := by
  have hw : size l.1.2 ≤ size l :=
    (size_snd_le l.1).trans (size_fst_le l)
  have h1 : l.1.1.length * size l.1.2 ≤ size (fill l.1.2 l.1.1) := by
    rw [size_fill]
    calc l.1.1.length * size l.1.2
        ≤ l.1.1.length * (size l.1.2 + 1) :=
          Nat.mul_le_mul_left _ (Nat.le_succ _)
      _ ≤ l.1.1.length * (size l.1.2 + 1) + 1 := Nat.le_succ _
  have h2 : (l.1.1.length + 1) * size l.1.2
      = l.1.1.length * size l.1.2 + size l.1.2 := by ring
  unfold labelWork
  omega

/-- Exact clock of the full `prep`, assembled from the template `Easy`
projection and three parallel one-label leaves (`computes_pair` nested).
Every term is an input scan, a `generate` replication charge
`(rows.length+1) * size width`, or a scan of an already-produced output. -/
def prepWork (q : SignedJoinInput) : ℕ :=
  size q + size q + (size (q.1, q.2.1) +
    (size q + (size q + labelWork q.2.2.1) + (size (labelPrepFn q.2.2.1) +
      (size q + (size q + labelWork q.2.2.2.1) + (size (labelPrepFn q.2.2.2.1) +
        (size q + labelWork q.2.2.2.2))))))

/-- **Checked linear prep (exact output).** `Computes prepWork prep` with
the same `prep` function as `AdaptiveNativeSignedLabelMetered` (no
reparsing, no changed output), where `prepWork` is the nested parallel
clock above. -/
theorem prep_computes : Computes prepWork prep := by
  have ht : Easy (fun q : SignedJoinInput => (q.1, q.2.1)) := by fun_prop
  have eA : Easy (fun q : SignedJoinInput => q.2.2.1) := by fun_prop
  have eS : Easy (fun q : SignedJoinInput => q.2.2.2.1) := by fun_prop
  have eR : Easy (fun q : SignedJoinInput => q.2.2.2.2) := by fun_prop
  have hA : Computes (fun q : SignedJoinInput => size q + labelWork q.2.2.1)
      (fun q => labelPrepFn q.2.2.1) := Computes.comp labelPrep_computes eA
  have hS : Computes (fun q : SignedJoinInput => size q + labelWork q.2.2.2.1)
      (fun q => labelPrepFn q.2.2.2.1) := Computes.comp labelPrep_computes eS
  have hR : Computes (fun q : SignedJoinInput => size q + labelWork q.2.2.2.2)
      (fun q => labelPrepFn q.2.2.2.2) := Computes.comp labelPrep_computes eR
  exact (computes_pair ht (computes_pair hA (computes_pair hS hR))).conform
    (fun _ => rfl) (fun _ => rfl) (fun q => by simp [prep, labelPrepFn])

/-- Each label is a component of the join input, hence no larger than it. -/
theorem size_label_le (q : SignedJoinInput) :
    size q.2.2.1 ≤ size q ∧ size q.2.2.2.1 ≤ size q ∧ size q.2.2.2.2 ≤ size q := by
  have h22 : size q.2.2.1 ≤ size q.2.2 := size_fst_le q.2.2
  have h221 : size q.2.2.2.1 ≤ size q.2.2.2 := size_fst_le q.2.2.2
  have h222 : size q.2.2.2.2 ≤ size q.2.2.2 := size_snd_le q.2.2.2
  have h2 : size q.2.2 ≤ size q.2 := size_snd_le q.2
  have h : size q.2 ≤ size q := size_snd_le q
  exact ⟨h22.trans (h2.trans h), h221.trans ((size_snd_le q.2.2).trans (h2.trans h)),
    h222.trans ((size_snd_le q.2.2).trans (h2.trans h))⟩

/-- Each replicated counts list and each prepared label is a component of
`prep q`, hence no larger than `prep q`. -/
theorem size_prepParts_le (q : SignedJoinInput) :
    size (fill q.2.2.1.1.2 q.2.2.1.1.1) ≤ size (prep q) ∧
    size (fill q.2.2.2.1.1.2 q.2.2.2.1.1.1) ≤ size (prep q) ∧
    size (fill q.2.2.2.2.1.2 q.2.2.2.2.1.1) ≤ size (prep q) ∧
    size (labelPrepFn q.2.2.1) ≤ size (prep q) ∧
    size (labelPrepFn q.2.2.2.1) ≤ size (prep q) := by
  -- component inequalities inside `prep q = (tpl, (A, (S, R)))`
  have hA1 : size (prep q).2.1 ≤ size (prep q) :=
    (size_fst_le (prep q).2).trans (size_snd_le (prep q))
  have hS1 : size (prep q).2.2.1 ≤ size (prep q) :=
    ((size_fst_le (prep q).2.2).trans (size_snd_le (prep q).2)).trans (size_snd_le (prep q))
  have hR1 : size (prep q).2.2.2 ≤ size (prep q) :=
    ((size_snd_le (prep q).2.2).trans (size_snd_le (prep q).2)).trans (size_snd_le (prep q))
  have eA : (prep q).2.1 = labelPrepFn q.2.2.1 := rfl
  have eS : (prep q).2.2.1 = labelPrepFn q.2.2.2.1 := rfl
  have eR : (prep q).2.2.2 = labelPrepFn q.2.2.2.2 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · have h := size_fst_le (labelPrepFn q.2.2.1)
    rw [← eA] at h
    exact h.trans hA1
  · have h := size_fst_le (labelPrepFn q.2.2.2.1)
    rw [← eS] at h
    exact h.trans hS1
  · have h := size_fst_le (labelPrepFn q.2.2.2.2)
    rw [← eR] at h
    exact h.trans hR1
  · rw [← eA]; exact hA1
  · rw [← eS]; exact hS1

/-- **Linear bound:** the exact prep clock is at most a constant times the
join input size plus the size of the exact prep output (the replicated
tally counts).  No `(size q + 1)^e` polynomial in the whole input. -/
theorem prepWork_le (q : SignedJoinInput) :
    prepWork q ≤ 20 * (size q + size (prep q) + 1) := by
  obtain ⟨hA, hS, hR⟩ := size_label_le q
  obtain ⟨hfA, hfS, hfR, hsA, hsS⟩ := size_prepParts_le q
  have hwA := labelWork_le q.2.2.1
  have hwS := labelWork_le q.2.2.2.1
  have hwR := labelWork_le q.2.2.2.2
  have ht : size (q.1, q.2.1) ≤ size q := by
    have h1 : size q.1 ≤ size q := size_fst_le q
    have h2 : size q.2.1 ≤ size q := ((size_fst_le q.2).trans (size_snd_le q))
    simp only [size_prod]
    omega
  unfold prepWork
  omega

/-- **Target statement.** Checked `prepLinear`: exact `prep` computed at the
linear clock `prepWork`, with the explicit linear bound above and the
`BoundedTask` form (space = input size + time). -/
theorem prepLinear :
    Computes prepWork prep ∧
    (∀ q, prepWork q ≤ 20 * (size q + size (prep q) + 1)) ∧
    BoundedTask prepWork (fun q => size q + prepWork q)
      (fun q => send q) (fun q => send (prep q)) :=
  ⟨prep_computes, prepWork_le, BoundedTask.of_time prep_computes⟩

/-- The actual aligned signed join using the linear header expansion.
The kernel is uniform and charged by the sum of its row clocks. -/
theorem signedJoin_linearPrep_bounded :
    ∃ (a : FieldTemplate × FURecord → ℕ) (C e : ℕ),
      (∀ tpl r, a (tpl, r) ≤ C * (size tpl + recordWidth r + 1) ^ e) ∧
      BoundedTask (totalClock a prepWork)
        (fun q => max (size q + (prepWork q + size (prep q)))
          (size (alignedBank q) + bankClock a (alignedBank q)))
        (fun q => send q) (fun q => send (signedJoin q)) := by
  obtain ⟨a, C, e, _, hrate, hb⟩ := uniformBank_bounded
  have hseg : Computes size segZip := segZip_easy
  have hpre : Computes (fun q => prepWork q + size (prep q)) alignedBank :=
    Computes.comp hseg prep_computes
  have hc := (BoundedTask.of_time hpre).compose (hb.on alignedBank)
  refine ⟨a, C, e, hrate, hc.conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun q => ?_)⟩
  rw [signedJoin_eq_bank]

#print axioms signedJoin_linearPrep_bounded

#print axioms computes_pair
#print axioms fillLabel_computes
#print axioms labelPrep_computes
#print axioms size_fill
#print axioms labelWork_le
#print axioms prep_computes
#print axioms prepWork_le
#print axioms prepLinear

end

end AdaptiveTape.NativeLabelPrepLinear
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
