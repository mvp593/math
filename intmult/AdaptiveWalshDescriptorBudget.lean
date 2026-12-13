/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedHeaderProducer

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private assignmentWidth supportWeight assignmentRowTime assignmentRowSpace
  assignmentWidthTally assignmentWidthTally_length admittedSupportInputsFromStream_bounded from AdaptiveWalshChargedHeaderProducer

private def maxAssignment (h : WalshChargedHeader) : ℕ := h.2.1.length * h.2.2.length

/-- Scale for the charged descriptor generator. The exponential terms are
in the support width and the largest admitted assignment width only. -/
def walshDescriptorScale (h : WalshChargedHeader) : ℕ :=
  size h + 2 ^ h.1.length + 2 ^ maxAssignment h

private def supports (h : WalshChargedHeader) := scalingRunWords h.1.length
private def rows (h : WalshChargedHeader) := walshChargedAdmittedSupportInputs (h, supports h)
private def assignments (h : WalshChargedHeader) := (rows h).map (fun p => scalingRunWords (assignmentWidth p))
private def seed (h : WalshChargedHeader) := (supports h, (h, ruler h.1))

private theorem rows_len (h : WalshChargedHeader) : (rows h).length ≤ 2 ^ h.1.length := by
  unfold rows supports
  rw [walshChargedAdmittedSupportInputs_eq, List.length_map, ← scalingRunWords_length]
  exact List.length_filter_le _ _

private theorem rows_mem (h : WalshChargedHeader) {q : WalshChargedSupportInput} (hq : q ∈ rows h) :
    q.1 = h ∧ q.2.length = h.1.length ∧ assignmentWidth q ≤ maxAssignment h := by
  unfold rows supports at hq
  rw [walshChargedAdmittedSupportInputs_eq] at hq
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hq
  obtain ⟨hs, hw⟩ := List.mem_filter.mp hs
  have hl : s.length = h.1.length := by
    obtain ⟨n, _, rfl⟩ := List.mem_map.mp hs
    exact phrase_length _ _
  exact ⟨rfl, hl, Nat.mul_le_mul_left _ (of_decide_eq_true hw)⟩

private theorem sum_cap {X : Type} (xs : List X) (f : X → ℕ) (B : ℕ)
    (h : ∀ x ∈ xs, f x ≤ B) : (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem list_size_cap {X : Type} [Codec X] (xs : List X) (B : ℕ)
    (h : ∀ x ∈ xs, size x ≤ B) : size xs ≤ xs.length * (B+1) + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [size_cons, List.length_cons, Nat.succ_mul]
    have hx := h x (by simp)
    have ht := ih (fun y hy => h y (by simp [hy]))
    omega

private theorem sum_options {X : Type} (xs : List X) (f : X → ℕ) :
    (∑ j ∈ Finset.range xs.length, ((xs[j]?.map f).getD 0)) = (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.map_some,
      Option.getD_some, ih, Nat.add_comm]

private theorem dom_header : Dom walshDescriptorScale (size : WalshChargedHeader → ℕ) :=
  (Dom.base walshDescriptorScale).mono (fun h => by change size h ≤ size h + _ + _; exact (Nat.le_add_right ..).trans (Nat.le_add_right ..))

private theorem dom_supportCount : Dom walshDescriptorScale (fun h => 2 ^ h.1.length) :=
  (Dom.base walshDescriptorScale).mono (fun h => by change 2 ^ h.1.length ≤ size h + _ + _; exact (Nat.le_add_left ..).trans (Nat.le_add_right ..))

private theorem dom_assignCount : Dom walshDescriptorScale (fun h => 2 ^ maxAssignment h) :=
  (Dom.base walshDescriptorScale).mono (fun h => by change 2 ^ maxAssignment h ≤ _ + 2 ^ maxAssignment h; exact Nat.le_add_left ..)

private theorem dom_L : Dom walshDescriptorScale (fun h => h.1.length) :=
  dom_supportCount.mono (fun _ => (Nat.lt_two_pow_self).le)

private theorem dom_A : Dom walshDescriptorScale maxAssignment :=
  dom_assignCount.mono (fun _ => (Nat.lt_two_pow_self).le)

private theorem dom_seed : Dom walshDescriptorScale (fun h => size (seed h)) := by
  have words := (((Dom.const _ 2).mul dom_L).add (Dom.const _ 2)).mul dom_supportCount
  have rest := (dom_header.add ((Dom.const _ 2).mul dom_L)).add (Dom.const _ 4)
  apply (words.add rest).mono
  intro h
  simp only [seed, supports, size_prod, scalingRunWords_size, size_tally, ruler_length]
  omega

private theorem dom_rows : Dom walshDescriptorScale (fun h => size (rows h)) := by
  have row := (dom_header.add ((Dom.const _ 2).mul dom_L)).add (Dom.const _ 3)
  apply ((dom_supportCount.mul (row.add (Dom.const _ 1))).add (Dom.const _ 1)).mono
  intro h
  refine (list_size_cap _ _ ?_).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ (rows_len h)) _)
  intro q hq
  obtain ⟨h₁, h₂, _⟩ := rows_mem h hq
  rw [size_prod, size_word, h₁, h₂]
  omega

private theorem dom_assignments : Dom walshDescriptorScale (fun h => size (assignments h)) := by
  have bank := (((Dom.const _ 2).mul dom_A).add (Dom.const _ 2)).mul dom_assignCount
  apply ((dom_supportCount.mul (bank.add (Dom.const _ 2))).add (Dom.const _ 1)).mono
  intro h
  unfold assignments
  refine (list_size_cap _ ((2 * maxAssignment h + 2) * 2 ^ maxAssignment h + 1) ?_).trans ?_
  · intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    have hle := (rows_mem h hp).2.2
    rw [scalingRunWords_size]
    exact Nat.add_le_add_right (Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by decide) hle)) _
  · rw [List.length_map]
    apply Nat.add_le_add_right
    apply Nat.mul_le_mul (rows_len h)
    omega

private theorem dom_rowCaps (C d : ℕ) :
    ∃ F : WalshChargedHeader → ℕ, Dom walshDescriptorScale F ∧
      ∀ h q, q ∈ rows h → assignmentRowTime C d q ≤ F h ∧ assignmentRowSpace C d q ≤ F h := by
  let R (h : WalshChargedHeader) := size h + 2*h.1.length + 3
  let G (h : WalshChargedHeader) := 12 * (maxAssignment h+1) * 2 ^ maxAssignment h
  let F (h : WalshChargedHeader) := R h + C*(R h+1)^d + (2*maxAssignment h+1) + G h
  have hr : Dom walshDescriptorScale R := (dom_header.add ((Dom.const _ 2).mul dom_L)).add (Dom.const _ 3)
  have hg : Dom walshDescriptorScale G :=
    ((Dom.const _ 12).mul (dom_A.add (Dom.const _ 1))).mul dom_assignCount
  refine ⟨F, ((hr.add ((Dom.const _ C).mul ((hr.add (Dom.const _ 1)).pow d))).add
    (((Dom.const _ 2).mul dom_A).add (Dom.const _ 1))).add hg, ?_⟩
  intro h q hq
  obtain ⟨hh, hl, hw⟩ := rows_mem h hq
  have hqsize : size q ≤ R h := by rw [size_prod, size_word, hh, hl]; dsimp [R]; omega
  have ht : C*(size q+1)^d ≤ C*(R h+1)^d :=
    Nat.mul_le_mul_left C (Nat.pow_le_pow_left (Nat.add_le_add_right hqsize 1) d)
  have hgq : 12 * (assignmentWidth q + 1) * 2 ^ assignmentWidth q ≤ G h :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.succ_le_succ hw)) (Nat.pow_le_pow_right (by decide) hw)
  have hs : (send (assignmentWidthTally q)).count ≤ 2*maxAssignment h+1 := by
    change size (assignmentWidthTally q) ≤ _
    have e : (assignmentWidthTally q).length = assignmentWidth q := assignmentWidthTally_length q
    rw [size_tally, e]; omega
  unfold assignmentRowTime assignmentRowSpace F
  change _ ≤ _ ∧ max (size q + _) _ ≤ _
  simp only [max_le_iff]
  omega

private theorem descriptorTask_bounds {t u : WalshChargedHeader → ℕ}
    {a b : WalshChargedHeader → Tree} (run : BoundedTask t u a b)
    (dt : Dom walshDescriptorScale t) (du : Dom walshDescriptorScale u) :
    ∃ C d : ℕ, let B (h : WalshChargedHeader) := C*(walshDescriptorScale h+1)^d
      BoundedTask B B a b := by
  obtain ⟨d,C,h⟩ := dt.add du
  exact ⟨C,d,run.mono (fun i => (Nat.le_add_right ..).trans (h i))
    (fun i => (Nat.le_add_left ..).trans (h i))⟩

/-- The concrete unary-header producer has a uniform polynomial budget in
its admitted enumeration envelope, not in the live record-bank extent. -/
theorem walshChargedHeaderProducer_polyScale :
    ∃ C d : ℕ, let B (h : WalshChargedHeader) := C*(walshDescriptorScale h+1)^d
      BoundedTask B B (send : WalshChargedHeader → Tree) (send ∘ walshChargedHeaderProducer) := by
  let H := WalshChargedHeader
  let hd (h : H) := ruler h.1
  have prepare : Easy (fun h : H => (hd h,(h,hd h))) := by
    unfold hd; fun_prop
  have start := BoundedTask.of_time prepare
  have gen := walshChargedSupportWords_bounded.left (fun h => send (h,hd h))
  have he (h : H) : hd h = tally h.1.length := by simp [hd, ruler, List.map_const', tally]
  have first := start.compose (gen.conform (fun _ => rfl) (fun _ => rfl)
    (fun h => by
      change Tree.fork (send (tally h.1.length)) (send (h,hd h)) =
        Tree.fork (send (hd h)) (send (h,hd h))
      rw [he])
    (fun _ => rfl))
  obtain ⟨A,a,admission⟩ := admittedSupportInputsFromStream_bounded
  have admission' := admission.on seed
  let pair (h : H) := (rows h, assignments h)
  let args (h : H) := (rows h,rows h)
  have dup := BoundedTask.of_time (Task.copy (fun h => send (rows h)))
  obtain ⟨C,d,enumerate⟩ := walshChargedAssignmentBanksOfSupportStream_bounded
    (Prod.fst : List WalshChargedSupportInput × List WalshChargedSupportInput → _)
  have enum := (enumerate.left (send ∘ Prod.snd)).on args
  have swap := BoundedTask.of_time ((Easy.snd.pair Easy.fst).on
    (fun h : H => (assignments h, rows h)))
  obtain ⟨D,e,tag⟩ := walshChargedReattachDescriptorBanks_bounded
  have tagged := tag.on pair
  have run := (((((first.compose admission').compose dup).compose enum).compose swap).compose tagged)
  have result := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun h => congrArg send (walshChargedReattachAdmittedHeader_correct h))
  have maxDom {f g : H → ℕ} (hf : Dom walshDescriptorScale f) (hg : Dom walshDescriptorScale g) :
      Dom walshDescriptorScale (fun h => max (f h) (g h)) :=
    (hf.add hg).mono (fun h => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))
  have genDom (M : ℕ) : Dom walshDescriptorScale (fun h => M * (h.1.length+1) * 2^h.1.length) :=
    ((Dom.const _ M).mul (dom_L.add (Dom.const _ 1))).mul dom_supportCount
  have powerDom {f : H → ℕ} (hf : Dom walshDescriptorScale f) (M j : ℕ) :
      Dom walshDescriptorScale (fun h => M*(f h+1)^j) :=
    (Dom.const _ M).mul ((hf.add (Dom.const _ 1)).pow j)
  have dhd : Dom walshDescriptorScale (fun h => size (h,hd h)) := by
    apply ((dom_header.add ((Dom.const _ 2).mul dom_L)).add (Dom.const _ 2)).mono
    intro h
    rw [he]
    change size h + size (tally h.1.length) + 1 ≤ size h + 2 * h.1.length + 2
    rw [size_tally, tally_length]
    omega
  have dpair : Dom walshDescriptorScale (fun h => size (pair h)) := by
    simpa only [pair, size_prod] using (dom_rows.add dom_assignments).add (Dom.const _ 1)
  have dswap : Dom walshDescriptorScale (fun h => size (assignments h,rows h)) := by
    simpa only [size_prod] using (dom_assignments.add dom_rows).add (Dom.const _ 1)
  obtain ⟨F,hF,hcap⟩ := dom_rowCaps C d
  have sumDom (f : WalshChargedSupportInput → ℕ) (hf : ∀ h q, q ∈ rows h → f q ≤ F h) :
      Dom walshDescriptorScale (fun h => ((rows h).map f).sum) :=
    (dom_supportCount.mul hF).mono (fun h => (sum_cap _ _ _ (hf h)).trans
      (Nat.mul_le_mul_right _ (rows_len h)))
  have dts := sumDom (assignmentRowTime C d) (fun h q hq => (hcap h q hq).1)
  have dus := sumDom (assignmentRowSpace C d) (fun h q hq => (hcap h q hq).2)
  have dtIndex : Dom walshDescriptorScale (fun h =>
      ∑ j ∈ Finset.range (rows h).length, (((rows h)[j]?.map (assignmentRowTime C d)).getD 0)) := by
    simpa only [sum_options] using dts
  apply descriptorTask_bounds result
  · exact (((((dom_header.add (genDom 24)).add (powerDom dom_seed A a)).add dom_rows).add
      ((dom_rows.add dom_assignments).add dtIndex)).add dswap).add (powerDom dpair D e)
  · exact maxDom (maxDom (maxDom (maxDom (maxDom (maxDom (dom_header.add dom_header)
      ((genDom 48).add dhd)) (dom_seed.add (powerDom dom_seed A a))) (dom_rows.add dom_rows))
      (((dom_rows.add dom_assignments).add dus).add dom_rows)) (dswap.add dswap))
      (dpair.add (powerDom dpair D e))

/-- Encoded output volume of the same producer, in its enumeration scale. -/
theorem walshChargedHeaderProducer_size_dom :
    Dom walshDescriptorScale (fun h => size (walshChargedHeaderProducer h)) := by
  let p (h : WalshChargedHeader) := (rows h, assignments h)
  have dp : Dom walshDescriptorScale (fun h => size (p h)) := by
    simpa only [p, size_prod] using (dom_rows.add dom_assignments).add (Dom.const _ 1)
  have tag := walshChargedReattachDescriptorBanks_poly.length
  have result := (tag.map p).sub dp
  apply result.mono
  intro h
  exact (congrArg size (walshChargedReattachAdmittedHeader_correct h)).symm.le

end AdaptiveTape

#print axioms AdaptiveTape.walshChargedHeaderProducer_polyScale
#print axioms AdaptiveTape.walshChargedHeaderProducer_size_dom
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
