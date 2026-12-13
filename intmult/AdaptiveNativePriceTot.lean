/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeMatrixTot
import OAI.Computability.IntegerMultiplication.Staff.Nat
import OAI.Computability.IntegerMultiplication.Staff.Tabs

/-!
# Uniform tape realization of the bounded-loop totient

Chapter 03 §2 / chapter 04 §3: the number of phase coordinates is
`φ h = Nat.totient h` (`AdaptiveNativeMatrixTot` computes it by explicit
nested bounded `%`-loops `h, i, k`).  This file finishes the tape step left
open in `AdaptiveNativeMatrixTot`: in **any** regime `r`, if `n` is realized
then `fun i => (n i).totient` is realized (`Staff.Realizes`), by

* classifying the inner bad-`k` predicate on the double `Across` signal
  (conjunctions/comparisons/`%` via `Staff.Realizes` combinators and
  `Staff.landing`/`Staff.floor_`),
* summing the bad-`k` indicators over `k < h+1` with `Staff.harvest`
  (the sum over a bounded `Fin` is realized), giving `hasCommon` as
  `0 < (bad count)`, hence the good indicator `goodInd h i`,
* summing `goodInd` over `i < h` with `Staff.harvest` again, giving
  `totientLoop h = h.totient` (`AdaptiveNativeMatrixTot.totientLoop_eq_totient`).

No downstream or WalshVisit imports.  No `sorry`/extra axioms.
-/

namespace AdaptiveTape.NativePrice

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open AdaptiveTape.NativeMatrix

/-! ## Classified combinators (same proofs as in `AdaptiveNativeMatrixTot`,
kept local since those helpers are `private` there) -/

private theorem classified_not {I : Type} {r : Strip.Regime I} {P : I → Prop}
    (h : Staff.Classified r P) : Staff.Classified r (fun i => ¬ P i) := by
  obtain ⟨s, hs, hiff⟩ := h
  refine ⟨fun i => !(s i), hs.ez (show Easy Bool.not by fun_prop), fun i => ?_⟩
  cases hv : s i <;> simp [hiff i, hv]

private theorem classified_and {I : Type} {r : Strip.Regime I} {P Q : I → Prop}
    (hP : Staff.Classified r P) (hQ : Staff.Classified r Q) :
    Staff.Classified r (fun i => P i ∧ Q i) := by
  obtain ⟨s, hs, hiffS⟩ := hP
  obtain ⟨t, ht, hiffT⟩ := hQ
  refine ⟨fun i => s i && t i,
    (hs.pair ht).ez (Easy.finite (fun x : Bool × Bool => x.1 && x.2)), fun i => ?_⟩
  cases hv : s i <;> cases hw : t i <;> simp [hiffS i, hiffT i, hv, hw]

private theorem realizes_le {I : Type} {r : Strip.Regime I} {u v : I → ℕ}
    (hu : Staff.Realizes r u) (hv : Staff.Realizes r v) :
    Staff.Classified r (fun i => u i ≤ v i) := by
  have h := classified_not (hv.below hu)
  obtain ⟨s, hs, hiff⟩ := h
  exact ⟨s, hs, fun i => by simpa [Nat.not_lt] using hiff i⟩

private theorem realizes_eq {I : Type} {r : Strip.Regime I} {u v : I → ℕ}
    (hu : Staff.Realizes r u) (hv : Staff.Realizes r v) :
    Staff.Classified r (fun i => u i = v i) := by
  have h := classified_and (realizes_le hu hv) (realizes_le hv hu)
  obtain ⟨s, hs, hiff⟩ := h
  exact ⟨s, hs, fun i => by simpa [le_antisymm_iff] using hiff i⟩

private theorem mod_eq_zero_classified {I : Type} {r : Strip.Regime I}
    {x k : I → ℕ} (hx : Staff.Realizes r x) (hk : Staff.Realizes r k) :
    Staff.Classified r (fun i => x i % k i = 0) :=
  realizes_eq (hx.rem hk) (Staff.Realizes.fix 0)

/-! ## Bounded sums over `Fin` are realized (`Staff.harvest`) -/

/-- A tally is determined by its length. -/
private theorem tally_eq_of_length {l : Tally} {m : ℕ} (h : l.length = m) :
    l = tally m := by
  induction l generalizing m with
  | nil => simp at h; subst h; rfl
  | cons a l ih =>
    simp only [List.length_cons] at h
    rw [ih (m := m - 1) (by omega)]
    cases m with
    | zero => simp at h
    | succ m => simp [tally_succ]

theorem flatten_tally_ofFn (n : ℕ) (g : Fin n → ℕ) :
    (List.ofFn fun j => tally (g j)).flatten = tally (∑ j, g j) := by
  apply tally_eq_of_length
  rw [List.length_flatten]
  simp only [List.map_ofFn, Function.comp_def, tally_length]
  exact List.sum_ofFn (f := g)

theorem realizes_sum_fin {I : Type} {r : Strip.Regime I} {b : I → ℕ}
    (hb : Staff.Realizes r b) {f : Staff.Across b → ℕ}
    (hf : Staff.Realizes (Staff.signal b hb) f) :
    Staff.Realizes r (fun i => ∑ j : Fin (b i), f ⟨i, j⟩) := by
  have hharv := Staff.harvest b hb (fun i j => box (f ⟨i, j⟩)) hf
  have hflat := hharv.ez Easy.flatten
  have heq : (fun i => (List.ofFn fun j : Fin (b i) => box (f ⟨i, j⟩)).flatten)
      = box ∘ (fun i => ∑ j : Fin (b i), f ⟨i, j⟩) := by
    funext i
    simpa [Function.comp_def, box] using
      (flatten_tally_ofFn (b i) (fun j => f ⟨i, j⟩))
  rwa [heq] at hflat

/-! ## The bad-`k` indicator on the double index space -/

/-- Indicator of the inner-loop bad predicate `2 ≤ k ∧ k ≤ h ∧ i % k = 0 ∧
h % k = 0` (exactly `AdaptiveNativeMatrix.badK`). -/
def badIndNat (h i k : ℕ) : ℕ :=
  if 2 ≤ k ∧ k ≤ h ∧ i % k = 0 ∧ h % k = 0 then 1 else 0

theorem badIndNat_eq {h i k : ℕ} :
    badIndNat h i k = (if badK h i k then 1 else 0) := by
  unfold badIndNat badK
  by_cases hc : 2 ≤ k ∧ k ≤ h ∧ i % k = 0 ∧ h % k = 0 <;> simp [hc]

/-- The bad-`k` predicate is classified on the double signal over
`Across (fun i => n i + 1)` (outer candidate `i`, inner divisor `k`),
exactly the predicate in `badIndNat` / `badK`. -/
private theorem badP_classified_double {I : Type} {r : Strip.Regime I}
    {n : I → ℕ} (hn : Staff.Realizes r n) :
    Staff.Classified (Staff.signal (fun x : Staff.Across n =>
        n x.1 + 1)
      ((Staff.landing _ hn n hn).plus
        (Staff.Realizes.fix 1)))
      (fun y : Staff.Across (fun x : Staff.Across n =>
          n x.1 + 1) =>
        2 ≤ y.2.val ∧ y.2.val ≤ n y.1.1 ∧
          y.1.2.val % y.2.val = 0 ∧ n y.1.1 % y.2.val = 0) := by
  let bnd : I → ℕ := fun i => n i
  have hb : Staff.Realizes r bnd := hn
  let r₁ := Staff.signal bnd hb
  have hh₁ : Staff.Realizes r₁ (fun x : Staff.Across bnd => n x.1) :=
    Staff.landing bnd hb n hn
  have hfloor₁ : Staff.Realizes r₁ (fun x : Staff.Across bnd => x.2.val) :=
    Staff.floor_ bnd hb
  let bnd₂ : Staff.Across bnd → ℕ := fun x => n x.1 + 1
  have hb₂ : Staff.Realizes r₁ bnd₂ := hh₁.plus (Staff.Realizes.fix 1)
  have hkk : Staff.Realizes (Staff.signal bnd₂ hb₂)
      (fun y : Staff.Across bnd₂ => y.2.val) :=
    Staff.floor_ bnd₂ hb₂
  have hh₂ : Staff.Realizes (Staff.signal bnd₂ hb₂)
      (fun y : Staff.Across bnd₂ => n y.1.1) :=
    Staff.landing bnd₂ hb₂ (fun x : Staff.Across bnd => n x.1) hh₁
  have hii : Staff.Realizes (Staff.signal bnd₂ hb₂)
      (fun y : Staff.Across bnd₂ => y.1.2.val) :=
    Staff.landing bnd₂ hb₂ (fun x : Staff.Across bnd => x.2.val) hfloor₁
  have hge2 := realizes_le (Staff.Realizes.fix 2) hkk
  have hle_h := realizes_le hkk hh₂
  have hmod_i := mod_eq_zero_classified hii hkk
  have hmod_h := mod_eq_zero_classified hh₂ hkk
  obtain ⟨s, hs, hiff⟩ := classified_and (classified_and hge2 hle_h)
    (classified_and hmod_i hmod_h)
  exact ⟨s, hs, fun y => by simpa [and_assoc] using hiff y⟩

/-! ## Main theorem -/

/-- **Uniform realization of the totient.** In any regime `r`, if `n` is
realized then `fun i => (n i).totient` is realized: the inner bounded sum
over `k < h+1` of the `badK` indicator detects `hasCommon h i` (so its
vanishing selects `goodInd h i`), and the outer bounded sum over `i < h`
of `goodInd` is `totientLoop h = h.totient`. -/
theorem totient_realizes {I : Type} {r : Strip.Regime I} {n : I → ℕ}
    (hn : Staff.Realizes r n) :
    Staff.Realizes r (fun i => (n i).totient) := by
  let bnd : I → ℕ := fun i => n i
  have hb : Staff.Realizes r bnd := hn
  let r₁ := Staff.signal bnd hb
  have hh₁ : Staff.Realizes r₁ (fun x : Staff.Across bnd => n x.1) :=
    Staff.landing bnd hb n hn
  have hfloor₁ : Staff.Realizes r₁ (fun x : Staff.Across bnd => x.2.val) :=
    Staff.floor_ bnd hb
  let bnd₂ : Staff.Across bnd → ℕ := fun x => n x.1 + 1
  have hb₂ : Staff.Realizes r₁ bnd₂ := hh₁.plus (Staff.Realizes.fix 1)
  have hbadclass := badP_classified_double hn
  -- bad indicator realized on the double signal
  have hbadind : Staff.Realizes (Staff.signal bnd₂ hb₂)
      (fun y : Staff.Across bnd₂ => badIndNat (n y.1.1) y.1.2.val y.2.val) := by
    have hsel := (Staff.Realizes.fix (r := Staff.signal bnd₂ hb₂) 1).select
      (Staff.Realizes.fix (r := Staff.signal bnd₂ hb₂) 0) hbadclass
    convert hsel using 1
    funext y
    rfl
  -- inner sum: the bad-count on the outer signal
  have hcount : Staff.Realizes r₁
      (fun x : Staff.Across bnd =>
        ∑ k : Fin (n x.1 + 1), badIndNat (n x.1) x.2.val k.val) :=
    realizes_sum_fin hb₂ hbadind
  -- good indicator: bad-count < 1 selects 1, else 0
  have hlt : Staff.Classified r₁
      (fun x : Staff.Across bnd =>
        (∑ k : Fin (n x.1 + 1), badIndNat (n x.1) x.2.val k.val) < 1) :=
    hcount.below (Staff.Realizes.fix 1)
  have hgoodexpr : Staff.Realizes r₁
      (fun x : Staff.Across bnd =>
        if (∑ k : Fin (n x.1 + 1), badIndNat (n x.1) x.2.val k.val) < 1 then 1 else 0) :=
    (Staff.Realizes.fix (r := r₁) 1).select (Staff.Realizes.fix (r := r₁) 0) hlt
  have hgood : Staff.Realizes r₁
      (fun x : Staff.Across bnd => goodInd (n x.1) x.2.val) := by
    have heq : (fun x : Staff.Across bnd =>
          if (∑ k : Fin (n x.1 + 1), badIndNat (n x.1) x.2.val k.val) < 1 then 1 else 0)
        = (fun x : Staff.Across bnd => goodInd (n x.1) x.2.val) := by
      funext x
      set h := n x.1 with hh
      set i := x.2.val with hi
      by_cases hc : hasCommon h i = true
      · rw [hasCommon_iff] at hc
        obtain ⟨k, hk2, hkh, hkm1, hkm2⟩ := hc
        have hmem : (⟨k, by omega⟩ : Fin (h + 1)) ∈ Finset.univ := Finset.mem_univ _
        have hle : badIndNat h i k ≤
            ∑ j : Fin (h + 1), badIndNat h i j.val := by
          have := Finset.single_le_sum (f := fun j : Fin (h + 1) => badIndNat h i j.val)
            (fun j _ => Nat.zero_le _) hmem
          exact this
        have hbk : badIndNat h i k = 1 := by
          unfold badIndNat; simp [hk2, hkh, hkm1, hkm2]
        have hnotlt : ¬ ((∑ j : Fin (h + 1), badIndNat h i j.val) < 1) := by omega
        have hct : hasCommon h i = true := by
          rw [hasCommon_iff]; exact ⟨k, hk2, hkh, hkm1, hkm2⟩
        simp only [hnotlt, ite_false, goodInd, hct, if_true]
      · have hcf : hasCommon h i = false := by
          cases hcc : hasCommon h i with
          | false => rfl
          | true => exact absurd hcc hc
        have hall : ∀ j : Fin (h + 1), badIndNat h i j.val = 0 := by
          intro j
          unfold badIndNat
          by_cases hp : 2 ≤ j.val ∧ j.val ≤ h ∧ i % j.val = 0 ∧ h % j.val = 0
          · exfalso
            have ht : hasCommon h i = true := by
              rw [hasCommon_iff]; exact ⟨j.val, hp⟩
            rw [hcf] at ht; exact Bool.noConfusion ht
          · simp [hp]
        have hsum0 : (∑ j : Fin (h + 1), badIndNat h i j.val) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          exact hall j
        simp [hsum0, goodInd, hcf]
    rwa [heq] at hgoodexpr
  -- outer sum over i < bnd i = n i is exactly `totientLoop`.
  have hsum := realizes_sum_fin hb hgood
  have heq2 : (fun i => ∑ j : Fin (bnd i), goodInd (n i) j.val)
      = (fun i => (n i).totient) := by
    funext i
    have h1 : (∑ j : Fin (bnd i), goodInd (n i) j.val)
        = ∑ j ∈ Finset.range (n i), goodInd (n i) j := by
      rw [Fin.sum_univ_eq_sum_range]
    rw [h1]
    exact (totientLoop_eq_totient (n i)).symm ▸ rfl
  rwa [heq2] at hsum

/-- The value statement on a single tally input: realizing the identity
`n := id` in any regime gives `(·.totient)` realized; in particular the
bounded-loop count `totientLoop_eq_totient` is the realized function. -/
theorem totient_realizes_id {I : Type} {r : Strip.Regime I} {n : I → ℕ}
    (hn : Staff.Realizes r n) :
    Staff.Realizes r (fun i => totientLoop (n i)) := by
  have h := totient_realizes hn
  have heq : (fun i => (n i).totient) = (fun i => totientLoop (n i)) := by
    funext i; exact (totientLoop_eq_totient (n i)).symm
  rwa [heq] at h

#print axioms totient_realizes
#print axioms totient_realizes_id
#print axioms realizes_sum_fin

end AdaptiveTape.NativePrice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
