/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelWire

/-! # Record lengths in the wire layout of an actual stride stage

For every `j : StrideStage cutoff parameter`, every record in every
label of `strideLabels j` has length `j.1.packet.1.w`, and the total
bit length of `bits (strideLabels j)` is
`(strideLabels j).length * (prefixCount j.1.packet.1 *
(labelFullControls j.1).2.1.length) * j.1.packet.1.w`.

Route: the checked `forwardLabels_eq` expresses each label's bundle as
the flattening, over the `P = prefixCount p` stock chunks
(`stockChunks`), of gathered intervals `gatherFragmentPrefix` with
keep `u = (labelFullControls i).2.1.length`; each interval has length
exactly `u` by `fragmentHeader_gather_length` and
`stockChunks_uniform`.  Every entry of a gathered interval lies in
its chunk (a `parentBank` record, length `p.w` by
`parentBank_uniform`) or is the pad `zeroOfControls ctl`, whose length
is `ctl.2.2.1.length = p.w` by `labelFullControls_eq`. -/

namespace AdaptiveTape.NativeLabelWire

open AdaptiveTape.NativeLiveFragment
open AdaptiveTape.NativeLabelControls
open AdaptiveTape.NativeStrideGather
open AdaptiveTape.NativePacketSignedStage
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.InterchangeROMBinary

noncomputable section

variable {cutoff parameter : ℕ}

/-- Entries of a gathered fragment prefix come from the source list or
the pad list. -/
private theorem gatherPrefix_mem_lengths {A : Type*} (skip count : Tally)
    (xs zeroes : List A) {x : A}
    (hx : x ∈ gatherFragmentPrefix ((skip, count), (xs, zeroes))) :
    x ∈ xs ∨ x ∈ zeroes := by
  unfold gatherFragmentPrefix cutLists at hx
  have hx' := List.mem_of_mem_take hx
  rw [List.mem_append] at hx'
  rcases hx' with hx' | hx'
  · exact Or.inl (List.mem_of_mem_drop hx')
  · exact Or.inr hx'

/-- Entries of a stock chunk are parent-bank records. -/
private theorem stockChunk_mem_parentBank_lengths
    (p : OAI.Computability.NearSquareRoot.InterchangeROMBinary.Packet) (b : ℕ)
    {row : List Record} (hrow : row ∈ stockChunks p b)
    {x : Record} (hx : x ∈ row) :
    x ∈ parentBank p := by
  unfold stockChunks at hrow
  obtain ⟨pre, _, rfl⟩ := List.mem_map.mp hrow
  unfold stockChunk at hx
  exact List.mem_of_mem_drop (List.mem_of_mem_take hx)

/-- Flattening a list whose pieces all have constant length `u`. -/
private theorem flatten_length_const {A : Type*} (rows : List (List A))
    (f : List A → List A) (u : ℕ)
    (hf : ∀ row ∈ rows, (f row).length = u) :
    (rows.map f).flatten.length = rows.length * u := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have ih' := ih (fun r hr => hf r (List.mem_cons_of_mem _ hr))
    simp only [List.map_cons, List.flatten_cons, List.length_append, List.length_cons,
      hf row (by simp), ih', Nat.succ_mul]
    omega

/-- Flattening records all of width `w` gives `length * w` bits. -/
private theorem flatten_bool_length (xs : List Record) (w : ℕ)
    (hf : ∀ r ∈ xs, r.length = w) :
    xs.flatten.length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons r xs ih =>
    have ih' := ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      hf r (by simp), ih', Nat.succ_mul]
    omega

/-- **Every record in every label of an actual stride stage has
length `j.1.packet.1.w`.** -/
theorem strideLabels_record_length (j : StrideStage cutoff parameter) :
    ∀ l ∈ strideLabels j, ∀ r ∈ l.2, r.length = j.1.packet.1.w := by
  intro l hl r hr
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hconf := labelFullControls_conform j.1
  have hzero : (zeroOfControls (labelFullControls j.1)).length =
      j.1.packet.1.w := by
    unfold zeroOfControls
    rw [List.length_replicate]
    rw [labelFullControls_eq j.1]
    simp
  have heq : strideLabels j =
      (List.range (labelFullControls j.1).1.length).map (fun jj =>
        (((labelFullControls j.1).2.2.2.1, (labelFullControls j.1).2.1),
          ((stockChunks j.1.packet.1 j.1.fragment).map (fun row =>
            let h := fragmentHeader
              ((tally (liveWidthStock j.1.packet.1 j.1.fragment),
                  tally (jj * (labelFullControls j.1).2.1.length),
                  (labelFullControls j.1).2.1),
                zeroOfControls (labelFullControls j.1))
            gatherFragmentPrefix (h.1, (row, h.2)))).flatten)) :=
    forwardLabels_eq j.1.packet.1 j.1.fragment hb (labelFullControls j.1) hconf
  rw [heq] at hl
  obtain ⟨jj, _, rfl⟩ := List.mem_map.mp hl
  rw [List.mem_flatten] at hr
  obtain ⟨xs, hxs, hrxs⟩ := hr
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hxs
  -- `xs` is the gathered interval of the stock chunk `row`.
  set h := fragmentHeader
    ((tally (liveWidthStock j.1.packet.1 j.1.fragment),
        tally (jj * (labelFullControls j.1).2.1.length),
        (labelFullControls j.1).2.1),
      zeroOfControls (labelFullControls j.1)) with hh
  have hr' : r ∈ gatherFragmentPrefix (h.1, (row, h.2)) := hrxs
  rcases gatherPrefix_mem_lengths h.1.1 h.1.2 row h.2 hr' with hrrow | hrpad
  · exact parentBank_uniform j.1.packet.1 r
      (stockChunk_mem_parentBank_lengths j.1.packet.1 j.1.fragment hrow hrrow)
  · have hr_eq : r = zeroOfControls (labelFullControls j.1) := by
      have h2 : h.2 = List.replicate
          (fragmentHeaderCounts
            (tally (liveWidthStock j.1.packet.1 j.1.fragment),
              tally (jj * (labelFullControls j.1).2.1.length),
              (labelFullControls j.1).2.1)).2.length
            (zeroOfControls (labelFullControls j.1)) := rfl
      rw [h2] at hrpad
      exact (List.mem_replicate.mp hrpad).2
    rw [hr_eq]
    exact hzero

/-- **Every label of an actual stride stage carries exactly
`prefixCount p * u` records**, `u = (labelFullControls i).2.1.length`. -/
theorem strideLabels_label_length (j : StrideStage cutoff parameter) :
    ∀ l ∈ strideLabels j, l.2.length =
      prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length := by
  intro l hl
  have hb : j.1.fragment ≤ j.1.packet.1.n := j.1.fragmentFits
  have hconf := labelFullControls_conform j.1
  have heq := forwardLabels_eq j.1.packet.1 j.1.fragment hb
    (labelFullControls j.1) hconf
  rw [strideLabels, heq] at hl
  obtain ⟨jj, _, rfl⟩ := List.mem_map.mp hl
  have hpart : ∀ row ∈ stockChunks j.1.packet.1 j.1.fragment,
      ((fun row =>
        let h := fragmentHeader
          ((tally (liveWidthStock j.1.packet.1 j.1.fragment),
              tally (jj * (labelFullControls j.1).2.1.length),
              (labelFullControls j.1).2.1),
            zeroOfControls (labelFullControls j.1))
        gatherFragmentPrefix (h.1, (row, h.2))) row).length =
        (labelFullControls j.1).2.1.length := by
    intro row hrow
    exact fragmentHeader_gather_length
      (tally (liveWidthStock j.1.packet.1 j.1.fragment))
      (tally (jj * (labelFullControls j.1).2.1.length))
      (labelFullControls j.1).2.1 (zeroOfControls (labelFullControls j.1)) row (by
        rw [tally_length]
        exact stockChunks_uniform j.1.packet.1 j.1.fragment hb row hrow)
  rw [flatten_length_const _ _ _ hpart, stockChunks_length]

/-- **Total wire length:** `(bits (strideLabels j)).length =
(strideLabels j).length * (prefixCount j.1.packet.1 *
(labelFullControls j.1).2.1.length) * j.1.packet.1.w`. -/
theorem bits_strideLabels_length (j : StrideStage cutoff parameter) :
    (bits (strideLabels j)).length =
      (strideLabels j).length *
        (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) *
        j.1.packet.1.w := by
  have hrec := strideLabels_record_length j
  have hlab := strideLabels_label_length j
  -- Induction over the label list, using the per-label facts.
  have key : ∀ ls : List Label,
      (∀ l ∈ ls, ∀ r ∈ l.2, r.length = j.1.packet.1.w) →
      (∀ l ∈ ls, l.2.length =
        prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) →
      (bits ls).length = ls.length *
        (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) *
        j.1.packet.1.w := by
    intro ls
    induction ls with
    | nil => intro _ _; simp [bits]
    | cons l ls ih =>
      intro hrec' hlab'
      have hlrec : ∀ r ∈ l.2, r.length = j.1.packet.1.w :=
        hrec' l (by simp)
      have hllab : l.2.length =
          prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length :=
        hlab' l (by simp)
      have hih := ih (fun l' hl' => hrec' l' (List.mem_cons_of_mem _ hl'))
        (fun l' hl' => hlab' l' (List.mem_cons_of_mem _ hl'))
      have hhead : l.2.flatten.length =
          (prefixCount j.1.packet.1 * (labelFullControls j.1).2.1.length) *
            j.1.packet.1.w := by
        rw [flatten_bool_length _ _ hlrec, hllab]
      have hbits : bits (l :: ls) = l.2.flatten ++ bits ls := by
        simp [bits, List.flatten_append]
      rw [hbits, List.length_append, hhead, hih]
      simp only [List.length_cons]
      ring
  exact key (strideLabels j) hrec hlab

#print axioms strideLabels_record_length
#print axioms strideLabels_label_length
#print axioms bits_strideLabels_length

end

end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
