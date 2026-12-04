import Sidorenko.Graph
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Sidorenko

/-- Same graph, sorted by decreasing score for the search, not the placement order. -/
def searchOrder : List Pair := [
  (1,3), (1,9), (3,11), (1,7), (1,10), (1,12), (3,4), (3,10), (4,9), (4,11), (6,11),
  (8,9), (8,11), (9,12), (10,11), (0,1), (0,3), (0,9), (2,3), (2,9), (5,11), (6,7),
  (6,8), (6,12), (7,10), (8,12), (2,4), (5,7)]

theorem searchOrder_perm : searchOrder.Perm allowed := by decide

def value (e : Pair) : Nat := 2 * degree e.1 + 2 * degree e.2 - 2

def bestValue (edgeValue : Pair → Nat) : List Pair → Nat
  | [] => 0
  | e :: es => max (edgeValue e) (bestValue edgeValue es)

abbrev Loads := Point → Nat

def bump (load : Loads) (e : Pair) (m : Nat) : Loads :=
  fun a => load a + if touches a e then m else 0

/-- Increase in the v6 objective when inserting `m` double-defect vectors:
linear score minus the increments of the two vertex binomials and the pair penalty.
For m = 2 the three triangular terms are all 1; otherwise they are 0. -/
def gain (edgeValue : Pair → Nat) (load : Loads) (e : Pair) (m : Nat) : Int :=
  (m : Int) * edgeValue e - m * (load e.1 + load e.2 : Nat) - (if m = 2 then 3 else 0)

inductive Profile : List Pair → List Nat → Prop
  | nil : Profile [] []
  | cons {e es m ms} : m ≤ 2 → Profile es ms → Profile (e :: es) (m :: ms)

def score (edgeValue : Pair → Nat) (load : Loads) : List Pair → List Nat → Int
  | e :: es, m :: ms => gain edgeValue load e m + score edgeValue (bump load e m) es ms
  | _, _ => 0

theorem gain_le (edgeValue : Pair → Nat) (load : Loads) (e : Pair) (m : Nat) :
    gain edgeValue load e m ≤ (m : Int) * edgeValue e := by
  unfold gain
  have h : (0 : Int) ≤ m * (load e.1 + load e.2 : Nat) := by positivity
  split <;> omega

theorem gain_le_pair_penalty (load : Loads) (e : Pair) (m : Nat) :
    gain value load e m ≤ (m : Int) * value e - (if m = 2 then 3 else 0) := by
  unfold gain
  have h : (0 : Int) ≤ m * (load e.1 + load e.2 : Nat) := by positivity
  split <;> omega

def profileGross (edgeValue : Pair → Nat) : List Pair → List Nat → Int
  | e :: es, m :: ms => (m : Int) * edgeValue e + profileGross edgeValue es ms
  | _, _ => 0

def doubleMultiplicityCount (ms : List Nat) : Nat :=
  ms.countP (fun m => m == 2)

def profileEndpointLoadPenalty : Loads → List Pair → List Nat → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | load, e :: es, m :: ms =>
      m * (load e.1 + load e.2) +
        profileEndpointLoadPenalty (bump load e m) es ms

def profileOverlap (e f : Pair) : Nat :=
  (if touches f.1 e then 1 else 0) + (if touches f.2 e then 1 else 0)

theorem profileOverlap_symm {e f : Pair} (he : e.1 ≠ e.2) (hf : f.1 ≠ f.2) :
    profileOverlap e f = profileOverlap f e := by
  by_cases h11 : e.1 = f.1 <;> by_cases h12 : e.1 = f.2 <;>
    by_cases h21 : e.2 = f.1 <;> by_cases h22 : e.2 = f.2 <;>
    simp_all [profileOverlap, touches, h11, h12, h21, h22, beq_iff_eq, he, hf] <;> aesop

def profileInitialInteraction : Loads → List Pair → List Nat → Nat
  | _, [], _ => 0
  | _, _, [] => 0
  | load, e :: es, m :: ms =>
      m * (load e.1 + load e.2) + profileInitialInteraction load es ms

def profilePairRow (x : Pair × Nat) (xs : List (Pair × Nat)) : Nat :=
  (xs.map fun y => x.2 * y.2 * profileOverlap x.1 y.1).sum

def profilePairPenalty : List (Pair × Nat) → Nat
  | [] => 0
  | x :: xs => profilePairRow x xs + profilePairPenalty xs

theorem profilePairRow_perm (x : Pair × Nat) {xs ys : List (Pair × Nat)}
    (h : List.Perm xs ys) : profilePairRow x xs = profilePairRow x ys := by
  unfold profilePairRow
  exact (h.map fun y => x.2 * y.2 * profileOverlap x.1 y.1).sum_nat

theorem profilePairPenalty_perm {xs ys : List (Pair × Nat)} (h : List.Perm xs ys)
    (hs : ∀ x ∈ xs, x.1.1 ≠ x.1.2) : profilePairPenalty xs = profilePairPenalty ys := by
  induction h with
  | nil => rfl
  | cons x h ih =>
      simp only [profilePairPenalty]
      rw [profilePairRow_perm x h]
      congr 1
      apply ih
      intro z hz
      exact hs z (by simp [hz])
  | swap x y rest =>
      have hx : x.1.1 ≠ x.1.2 := hs x (by simp)
      have hy : y.1.1 ≠ y.1.2 := hs y (by simp)
      simp [profilePairPenalty, profilePairRow, profileOverlap_symm hx hy]
      ring
  | trans h₁ h₂ ih₁ ih₂ =>
      exact (ih₁ hs).trans (ih₂ (fun z hz => hs z (h₁.mem_iff.mpr hz)))

theorem profileInitialInteraction_add (load₁ load₂ : Loads)
    (es : List Pair) (ms : List Nat) :
    profileInitialInteraction (fun a => load₁ a + load₂ a) es ms =
      profileInitialInteraction load₁ es ms + profileInitialInteraction load₂ es ms := by
  induction es generalizing ms with
  | nil => cases ms <;> simp [profileInitialInteraction]
  | cons e es ih =>
    cases ms with
    | nil => simp [profileInitialInteraction]
    | cons m ms =>
      simp only [profileInitialInteraction]
      rw [ih]
      ring

theorem profileInitialInteraction_bump (load : Loads) (e : Pair) (m : Nat)
    (es : List Pair) (ms : List Nat) :
    profileInitialInteraction (bump load e m) es ms =
      profileInitialInteraction load es ms +
        profileInitialInteraction (bump (fun _ => 0) e m) es ms := by
  have hfun : bump load e m =
      fun a => load a + bump (fun _ => 0) e m a := by
    funext a
    simp [bump]
  rw [hfun, profileInitialInteraction_add]

theorem profileEndpointLoadPenalty_eq_zero_add_initial
    (load : Loads) (es : List Pair) (ms : List Nat) :
    profileEndpointLoadPenalty load es ms =
      profileEndpointLoadPenalty (fun _ => 0) es ms +
        profileInitialInteraction load es ms := by
  induction es generalizing ms load with
  | nil => cases ms <;> simp [profileEndpointLoadPenalty, profileInitialInteraction]
  | cons e es ih =>
    cases ms with
    | nil => simp [profileEndpointLoadPenalty, profileInitialInteraction]
    | cons m ms =>
      simp only [profileEndpointLoadPenalty, profileInitialInteraction, zero_add]
      rw [ih (ms := ms) (load := bump load e m)]
      rw [ih (ms := ms) (load := bump (fun _ => 0) e m)]
      rw [profileInitialInteraction_bump]
      omega

theorem profileInitialInteraction_bump_eq_pairRow (e : Pair) (m : Nat)
    (es : List Pair) (count : Pair → Nat) :
    profileInitialInteraction (bump (fun _ => 0) e m) es (es.map count) =
      (es.map fun f => m * count f * profileOverlap e f).sum := by
  induction es with
  | nil => simp [profileInitialInteraction]
  | cons f es ih =>
      simp only [List.map_cons, profileInitialInteraction]
      rw [ih]
      by_cases h1 : touches f.1 e <;> by_cases h2 : touches f.2 e <;>
        simp [bump, profileOverlap, h1, h2] <;> ring

theorem profileEndpointLoadPenalty_zero_eq_pairPenalty
    (es : List Pair) (count : Pair → Nat) :
    profileEndpointLoadPenalty (fun _ => 0) es (es.map count) =
      profilePairPenalty (es.map fun e => (e, count e)) := by
  induction es with
  | nil => simp [profileEndpointLoadPenalty, profilePairPenalty]
  | cons e es ih =>
      simp only [List.map_cons, profileEndpointLoadPenalty, Nat.zero_add, Nat.mul_zero]
      have hdecomp := profileEndpointLoadPenalty_eq_zero_add_initial
        (bump (fun _ => 0) e (count e)) es (es.map count)
      rw [hdecomp, ih, profileInitialInteraction_bump_eq_pairRow]
      have hrow : profilePairRow (e, count e)
          (es.map fun f => (f, count f)) =
          (es.map fun f => count e * count f * profileOverlap e f).sum := by
        unfold profilePairRow
        rw [List.map_map]
        congr 1
      simp only [profilePairPenalty]
      rw [hrow]
      omega

theorem profileEndpointLoadPenalty_searchOrder_eq_reverse_allowed
    (count : Pair → Nat) :
    profileEndpointLoadPenalty (fun _ => 0) searchOrder (searchOrder.map count) =
      profileEndpointLoadPenalty (fun _ => 0) allowed.reverse
        (allowed.reverse.map count) := by
  rw [profileEndpointLoadPenalty_zero_eq_pairPenalty,
    profileEndpointLoadPenalty_zero_eq_pairPenalty]
  apply profilePairPenalty_perm
    ((searchOrder_perm.trans (List.reverse_perm allowed).symm).map
      (fun e => (e, count e)))
  intro x hx
  rcases List.mem_map.mp hx with ⟨edge, hedge, rfl⟩
  change edge.1 ≠ edge.2
  exact Fin.ne_of_lt (allowed_member_sorted edge (searchOrder_perm.mem_iff.mp hedge))

theorem score_eq_profileGross_sub_load_and_pair_penalty
    (edgeValue : Pair → Nat)
    {es : List Pair} {ms : List Nat} (h : Profile es ms) (load : Loads) :
    score edgeValue load es ms = profileGross edgeValue es ms -
      (profileEndpointLoadPenalty load es ms : Int) -
      3 * (doubleMultiplicityCount ms : Int) := by
  induction h generalizing load with
  | nil => simp [score, profileGross, profileEndpointLoadPenalty, doubleMultiplicityCount]
  | @cons e es m ms hm hp ih =>
    simp only [score, profileGross, profileEndpointLoadPenalty,
      doubleMultiplicityCount, List.countP_cons]
    rw [ih]
    by_cases hm2 : m = 2
    · subst m
      simp [gain, doubleMultiplicityCount]
      omega
    · have hbool : (m == 2) = false := by
        cases h : (m == 2) with
        | false => rfl
        | true => exact False.elim (hm2 (beq_iff_eq.mp h))
      simp [gain, doubleMultiplicityCount, hbool]
      omega

theorem score_le_profileGross_pairPenalty {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (load : Loads) :
    score value load es ms ≤ profileGross value es ms - 3 * (doubleMultiplicityCount ms : Int) := by
  induction h generalizing load with
  | nil => simp [score, profileGross, doubleMultiplicityCount]
  | @cons e es m ms hm hp ih =>
    have hg := gain_le_pair_penalty load e m
    have ht := ih (bump load e m)
    simp [doubleMultiplicityCount] at ht
    by_cases hm2 : m = 2
    · subst m
      simp [score, profileGross, doubleMultiplicityCount, List.countP_cons]
      omega
    · have hbeq : (m == 2) = false := by
        cases h : (m == 2) with
        | false => rfl
        | true => exact False.elim (hm2 (beq_iff_eq.mp h))
      simp [score, profileGross, doubleMultiplicityCount,
        List.countP_cons, hbeq]
      omega

/-- A bound on every completion of the subtree, before testing any descendants. -/
theorem score_le (edgeValue : Pair → Nat) {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (load : Loads) :
    score edgeValue load es ms ≤ (ms.sum : Int) * bestValue edgeValue es := by
  induction h generalizing load with
  | nil => simp [score]
  | @cons e es m ms hm hp ih =>
    let cap := max (edgeValue e) (bestValue edgeValue es)
    have he : (edgeValue e : Int) ≤ cap := by exact_mod_cast le_max_left ..
    have hes : (bestValue edgeValue es : Int) ≤ cap := by exact_mod_cast le_max_right ..
    have h₁ := (gain_le edgeValue load e m).trans
      (Int.mul_le_mul_of_nonneg_left he (by omega))
    have h₂ := (ih (bump load e m)).trans
      (Int.mul_le_mul_of_nonneg_left hes (by omega))
    change _ ≤ (m : Int) * cap at h₁
    change _ ≤ (ms.sum : Int) * cap at h₂
    change _ ≤ ((List.sum (m :: ms) : Nat) : Int) * (cap : Int)
    simp only [score, bestValue, List.sum_cons, Nat.cast_add, add_mul]
    omega

/-- All feasible completions satisfy the same remaining budget. Both score and
budget are in doubled units, so this is an exact rational certificate. -/
def check (edgeValue : Pair → Nat) : List Pair → Loads → Nat → Int → Bool
  | [], _, n, budget => n != 0 || decide (0 ≤ budget)
  | e :: es, load, n, budget =>
    if 2 * (n : Int) * bestValue edgeValue (e :: es) ≤ budget then true
    else ([0,1,2] : List Nat).all fun m => m > n ||
        check edgeValue es (bump load e m) (n - m) (budget - 2 * gain edgeValue load e m)

theorem check_sound (edgeValue : Pair → Nat) {es : List Pair} {ms : List Nat} (h : Profile es ms)
    (load : Loads) (budget : Int) (hc : check edgeValue es load ms.sum budget = true) :
    2 * score edgeValue load es ms ≤ budget := by
  induction h generalizing load budget with
  | nil => simpa [check, score] using hc
  | @cons e es m ms hm hp ih =>
    simp only [check] at hc
    split at hc
    next hb =>
      have hs := score_le edgeValue (Profile.cons (e := e) hm hp) load
      rw [mul_assoc] at hb
      omega
    next hb =>
      have hm' : m ∈ ([0,1,2] : List Nat) := by
        have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
      have hc' := List.all_eq_true.mp hc m hm'
      simp at hc'
      have := ih (bump load e m) (budget - 2 * gain edgeValue load e m) hc'
      simp only [score]
      omega

def budget (n : Nat) : Int := 131 * n + 56 - 2 * (n : Int) * (56 - (n : Int))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem certificate : ((List.range 9).all fun n =>
    check value searchOrder (fun _ => 0) (n + 1) (budget (n + 1))) = true := by decide

/-- R ≤ (131/4) d when d = 2n. No partition restriction on the 28 pairs. -/
theorem double_stratum {ms : List Nat} (h : Profile searchOrder ms) (hn : 0 < ms.sum) :
    2 * (-28 + score value (fun _ => 0) searchOrder ms + (ms.sum : Int) * (56 - (ms.sum : Int)))
      ≤ 131 * ms.sum := by
  let n := ms.sum
  change 2 * (-28 + _ + (n : Int) * (56 - (n : Int))) ≤ 131 * n
  by_cases hs : n ≤ 9
  · have hmem : n - 1 ∈ List.range 9 := List.mem_range.mpr (by omega)
    have hcheck := List.all_eq_true.mp certificate (n - 1) hmem
    have heq : n - 1 + 1 = n := by omega
    rw [heq] at hcheck
    have hbudget := check_sound value h (fun _ => 0) (budget n) hcheck
    unfold budget at hbudget
    rw [mul_assoc] at hbudget
    omega
  · have hbest : bestValue value searchOrder = 22 := by decide
    have hscore := score_le value h (fun _ => 0)
    rw [hbest] at hscore
    change _ ≤ (n : Int) * 22 at hscore
    have hnonneg : 0 ≤ ((n : Int) - 10) * (2 * (n : Int) - 5) :=
      mul_nonneg (by omega) (by omega)
    nlinarith only [hscore, hnonneg]

/-- The relaxation has a witness at exactly 131/4, with multiplicities
1 on (1,3), 2 on (1,9), and 1 on (3,11). -/
theorem double_stratum_witness : ∃ ms, Profile searchOrder ms ∧ ms.sum = 4 ∧
    2 * (-28 + score value (fun _ => 0) searchOrder ms + (ms.sum : Int) * (56 - (ms.sum : Int))) =
      131 * ms.sum := by
  let ms := [1,2,1] ++ List.replicate 25 0
  refine ⟨ms, ?_, by decide, by decide⟩
  repeat' first | apply Profile.cons; decide | exact Profile.nil

theorem score_of_sum_zero (edgeValue : Pair → Nat) {es : List Pair} {ms : List Nat}
    (h : Profile es ms) (hn : ms.sum = 0) (load : Loads) : score edgeValue load es ms = 0 := by
  induction h generalizing load with
  | nil => rfl
  | @cons e es m ms hm h ih =>
    simp only [List.sum_cons, Nat.add_eq_zero_iff] at hn
    obtain ⟨rfl, hzero⟩ := hn
    simp [score, gain, ih hzero]

/-- Arithmetic composition after the sequential-count bridge. The hypothesis
`hR` is the estimate that must be proved from the type sequence, not an axiom. -/
theorem mixed_arithmetic {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ : Nat) (hm : m ≤ 28) (R : Int)
    (hR : R ≤ -(m : Int) + score value (fun _ => 0) searchOrder ms +
      (ms.sum : Int) * (2 * (m : Int) - (n₁ : Int) - (ms.sum : Int)) + 23 * n₁) :
    R ≤ 33 * ((n₁ : Int) + 2 * (ms.sum : Int)) := by
  by_cases hzero : ms.sum = 0
  · rw [score_of_sum_zero value h hzero, hzero] at hR
    simp at hR
    omega
  · have hd := double_stratum h (by omega)
    have hp : 0 ≤ (28 - (m : Int)) * (2 * (ms.sum : Int) - 1) :=
      mul_nonneg (by omega) (by omega)
    have hq : 0 ≤ (ms.sum : Int) * (n₁ : Int) := by positivity
    nlinarith only [hd, hp, hq, hR, Int.natCast_nonneg n₁, Int.natCast_nonneg ms.sum]

theorem exponent_transfer (D d R : Int) (hD : 33 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 33 * d) : -D * d + R ≤ -D + 33 := by
  have h : 0 ≤ (D - 33) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

/-- The most slots that can precede a vector on this pair in placement order. -/
def precedingSlots (e : Pair) : Nat := 2 * allowed.idxOf e + 1

/-- Cap the double-defect charge by the position of the pair. The three
ranges let the same branch-and-bound checker use a fixed score on each range. -/
def positionalValue (q : Nat) (e : Pair) : Nat :=
  if q < 31 then value e
  else min (value e) (value e + precedingSlots e - (if q < 48 then 31 else 48))

theorem le_positionalValue_add (usePosition : Bool) (q : Nat) (e : Pair) (charge own : Nat)
    (hcharge : charge ≤ value e + q + own)
    (hposition : charge ≤ value e + precedingSlots e) :
    charge ≤ (if usePosition then positionalValue q else value) e + q + own := by
  cases usePosition
  · exact hcharge
  change charge ≤ positionalValue q e + q + own
  by_cases hlo : q < 31
  · simpa only [positionalValue, if_pos hlo] using hcharge
  rw [positionalValue, if_neg hlo]
  by_cases hmid : q < 48
  · rw [if_pos hmid]
    omega
  · rw [if_neg hmid]
    omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem positional_certificate : ((List.range 8).all fun n =>
    check (positionalValue 48) searchOrder (fun _ => 0) (n + 1)
      (2 * (15 * (n + 1 : Nat) + 8 : Int))) = true := by decide

/-- The order-sensitive arithmetic bound for the actual number of nondefective slots. -/
theorem positional_arithmetic {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ q : Nat) (hm : m ≤ 28) (hq : q + n₁ + ms.sum = 2 * m) (R : Int)
    (hR : R ≤ -(m : Int) + score (positionalValue q) (fun _ => 0)
        searchOrder ms + (ms.sum : Int) * q + 23 * n₁) :
    R ≤ 31 * ((n₁ : Int) + 2 * (ms.sum : Int)) := by
  let n := ms.sum
  by_cases hz : n = 0
  · rw [score_of_sum_zero (positionalValue q) h hz] at hR
    rw [show ms.sum = 0 from hz] at hR ⊢
    omega
  have hm0 : (0 : Int) ≤ m := by omega
  have hn0 : (0 : Int) ≤ n := by omega
  have hsingle : (0 : Int) ≤ n₁ := by omega
  have hscore := score_le (positionalValue q) h (fun _ => 0)
  change _ ≤ (n : Int) * bestValue (positionalValue q) searchOrder at hscore
  change R ≤ -(m : Int) + _ + (n : Int) * q + 23 * n₁ at hR
  change R ≤ 31 * ((n₁ : Int) + 2 * (n : Int))
  by_cases hlo : q < 31
  · have hv : positionalValue q = value := by funext e; simp [positionalValue, hlo]
    rw [hv] at hscore hR
    have hb : bestValue value searchOrder = 22 := by decide
    rw [hb] at hscore
    norm_num at hscore
    have hmul : (n : Int) * q ≤ n * (30 : Int) :=
      mul_le_mul_of_nonneg_left (by omega) hn0
    linarith
  by_cases hmid : q < 48
  · have hv : positionalValue q = positionalValue 31 := by
      funext e
      simp [positionalValue, hlo, hmid]
    rw [hv] at hscore hR
    have hb : bestValue (positionalValue 31) searchOrder = 18 := by decide
    rw [hb] at hscore
    norm_num at hscore
    have hbudget : (n : Int) * q ≤ 44 * (n : Int) + m := by
      by_cases hsmall : q ≤ 44
      · have := mul_le_mul_of_nonneg_left (show (q : Int) ≤ 44 by omega) hn0
        linarith
      have hcases : q = 45 ∨ q = 46 ∨ q = 47 := by omega
      rcases hcases with rfl | rfl | rfl <;> push_cast <;> omega
    linarith
  · have hv : positionalValue q = positionalValue 48 := by
      funext e
      simp [positionalValue, hlo, hmid]
    rw [hv] at hR
    have hmem : n - 1 ∈ List.range 8 := List.mem_range.mpr (by omega)
    have hcheck := List.all_eq_true.mp positional_certificate (n - 1) hmem
    rw [show n - 1 + 1 = n by omega] at hcheck
    have hbudget := check_sound (positionalValue 48) h (fun _ => 0)
      (2 * (15 * (n : Int) + 8)) hcheck
    have hprod : (n : Int) * (q : Int) ≤ (n : Int) * (56 - (n : Int)) - (28 - (m : Int)) := by
      have hp : 0 ≤ (28 - (m : Int)) * (2 * (n : Int) - 1) :=
        mul_nonneg (by omega) (by omega)
      have hs : (n : Int) * (q : Int) ≤ (n : Int) * (2 * (m : Int) - (n : Int)) :=
        mul_le_mul_of_nonneg_left (by omega) hn0
      nlinarith only [hp, hs]
    have hpoly : 0 ≤ ((n : Int) - 4) * ((n : Int) - 5) := by
      by_cases h : n ≤ 4
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith only [hR, hbudget, hprod, hpoly, hsingle]

theorem profile_arithmetic (usePosition : Bool) {ms : List Nat} (h : Profile searchOrder ms)
    (m n₁ q : Nat) (hm : m ≤ 28) (hq : q + n₁ + ms.sum = 2 * m) (R : Int)
    (hR : R ≤ -(m : Int) + score (if usePosition then positionalValue q else value)
        (fun _ => 0) searchOrder ms + (ms.sum : Int) * q + 23 * n₁) :
    R ≤ (if usePosition then 31 else 33) * ((n₁ : Int) + 2 * (ms.sum : Int)) := by
  cases usePosition
  · have hqInt : (q : Int) = 2 * (m : Int) - (n₁ : Int) - (ms.sum : Int) := by omega
    rw [hqInt] at hR
    exact mixed_arithmetic h m n₁ hm R hR
  · exact positional_arithmetic h m n₁ q hm hq R hR

theorem exponent_transfer_31 (D d R : Int) (hD : 31 ≤ D) (hd : 1 ≤ d)
    (hR : R ≤ 31 * d) : -D * d + R ≤ -D + 31 := by
  have h : 0 ≤ (D - 31) * (d - 1) := mul_nonneg (by omega) (by omega)
  nlinarith only [h, hR]

end Sidorenko
