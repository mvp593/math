/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateEnumeration
import IntegerFactoring.ModularArithmetic
import IntegerFactoring.PolynomialValues

namespace IntegerFactoring

abbrev BezoutState := (Nat × Nat) × (Int × Int) × (Int × Int)

def bezoutStep (s : BezoutState) : BezoutState :=
  if s.1.2 = 0 then s else
    let q := Int.ofNat (s.1.1 / s.1.2)
    (euclidStep s.1, s.2.2, (s.2.1.1 - q * s.2.2.1, s.2.1.2 - q * s.2.2.2))

private def Represents (a b : Nat) (r : Nat) (v : Int × Int) : Prop :=
  Int.ofNat r = Int.ofNat a * v.1 + Int.ofNat b * v.2

private def BezoutInvariant (a b : Nat) (s : BezoutState) : Prop :=
  Represents a b s.1.1 s.2.1 ∧ Represents a b s.1.2 s.2.2

private theorem bezoutStep_remainders (s : BezoutState) : (bezoutStep s).1 = euclidStep s.1 := by
  by_cases hz : s.1.2 = 0 <;> simp [bezoutStep, euclidStep, hz]

private theorem bezoutStep_invariant {a b : Nat} {s : BezoutState}
    (h : BezoutInvariant a b s) : BezoutInvariant a b (bezoutStep s) := by
  by_cases hz : s.1.2 = 0
  · simpa [bezoutStep, hz] using h
  · unfold bezoutStep
    rw [if_neg hz, euclidStep, if_neg hz]
    refine ⟨h.2, ?_⟩
    let q := Int.ofNat (s.1.1 / s.1.2)
    have hd : Int.ofNat (s.1.1 % s.1.2) + Int.ofNat s.1.2 * q = Int.ofNat s.1.1 :=
      congrArg Int.ofNat (Nat.mod_add_div _ _)
    rw [Int.mul_comm (Int.ofNat s.1.2) q] at hd
    have h₁ := h.1
    have h₂ := h.2
    unfold Represents at h₁ h₂ ⊢
    change Int.ofNat (s.1.1 % s.1.2) = Int.ofNat a * (s.2.1.1 - q * s.2.2.1) +
      Int.ofNat b * (s.2.1.2 - q * s.2.2.2)
    calc
      Int.ofNat (s.1.1 % s.1.2) = Int.ofNat s.1.1 - q * Int.ofNat s.1.2 := by omega
      _ = _ := by
        rw [h₁, h₂, Int.mul_add, Int.mul_sub, Int.mul_sub]
        have ha : q * (Int.ofNat a * s.2.2.1) = Int.ofNat a * (q * s.2.2.1) := by ac_rfl
        have hb : q * (Int.ofNat b * s.2.2.2) = Int.ofNat b * (q * s.2.2.2) := by ac_rfl
        rw [ha, hb]
        omega

def bezoutFold (slots : List Bool) (s : BezoutState) : BezoutState :=
  slots.foldl (fun s _ => bezoutStep (bezoutStep s)) s

private theorem bezoutFold_spec (slots : List Bool) (a b : Nat) (s : BezoutState)
    (h : BezoutInvariant a b s) :
    (bezoutFold slots s).1 = euclidWord s.1 slots ∧ BezoutInvariant a b (bezoutFold slots s) := by
  induction slots generalizing s with
  | nil => exact ⟨rfl, h⟩
  | cons x xs ih =>
    have hh := ih (bezoutStep (bezoutStep s)) (bezoutStep_invariant (bezoutStep_invariant h))
    exact ⟨by simpa only [bezoutFold, List.foldl_cons, euclidWord, euclidRound, bezoutStep_remainders] using hh.1,
      hh.2⟩

/-- Run the extended Euclidean algorithm with two divisions per input bit. -/
def binaryBezout (a b : Nat) (slots : List Bool) : Int × Int :=
  (bezoutFold slots ((a, b), (1, 0), (0, 1))).2.1

theorem binaryBezout_spec (a b : Nat) (slots : List Bool) (hslots : b < 2 ^ slots.length) :
    Int.ofNat (a.gcd b) = Int.ofNat a * (binaryBezout a b slots).1 + Int.ofNat b * (binaryBezout a b slots).2 := by
  let seed : BezoutState := ((a, b), (1, 0), (0, 1))
  have hi : BezoutInvariant a b seed := by simp [seed, BezoutInvariant, Represents]
  obtain ⟨he, hrep⟩ := bezoutFold_spec slots a b seed hi
  rw [euclidWord_spec slots seed.1 hslots] at he
  have hr := hrep.1
  change Int.ofNat (bezoutFold slots seed).1.1 = _ at hr
  rw [he] at hr
  exact hr

def BezoutBound (A B : Nat) (s : BezoutState) : Prop :=
  s.1.1 ≤ A ∧ s.1.2 ≤ A ∧ s.2.1.1.natAbs ≤ B ∧ s.2.1.2.natAbs ≤ B ∧
    s.2.2.1.natAbs ≤ B ∧ s.2.2.2.natAbs ≤ B

private theorem bezoutStep_bound {A B : Nat} {s : BezoutState} (h : BezoutBound A B s) :
    BezoutBound A ((A + 1) * B) (bezoutStep s) := by
  obtain ⟨ha, hb, h₀, h₁, h₂, h₃⟩ := h
  have hB : B ≤ (A + 1) * B := by
    simpa only [Nat.one_mul] using Nat.mul_le_mul_right B (Nat.succ_pos A)
  by_cases hz : s.1.2 = 0
  · rw [bezoutStep, if_pos hz]
    exact ⟨ha, hb, Nat.le_trans h₀ hB, Nat.le_trans h₁ hB, Nat.le_trans h₂ hB, Nat.le_trans h₃ hB⟩
  · rw [bezoutStep, if_neg hz, euclidStep, if_neg hz]
    have hq := Nat.le_trans (Nat.div_le_self s.1.1 s.1.2) ha
    have hc (a b : Int) (hₐ : a.natAbs ≤ B) (hᵦ : b.natAbs ≤ B) :
        (a - Int.ofNat (s.1.1 / s.1.2) * b).natAbs ≤ (A + 1) * B := by
      have hm := Int.natAbs_sub_le a (Int.ofNat (s.1.1 / s.1.2) * b)
      rw [Int.natAbs_mul] at hm
      rw [Nat.succ_mul, Nat.add_comm]
      exact Nat.le_trans hm (Nat.add_le_add hₐ (Nat.mul_le_mul hq hᵦ))
    exact ⟨hb, Nat.le_trans (Nat.mod_le _ _) ha, Nat.le_trans h₂ hB, Nat.le_trans h₃ hB,
      hc _ _ h₀ h₂, hc _ _ h₁ h₃⟩

/-- A uniform bound on the six integers kept by every Euclidean prefix. -/
theorem bezoutFold_bound (slots : List Bool) {A B : Nat} {s : BezoutState} (h : BezoutBound A B s) :
    BezoutBound A ((A + 1) ^ (2 * slots.length) * B) (bezoutFold slots s) := by
  induction slots generalizing s B with
  | nil => simpa only [bezoutFold, List.foldl_nil, List.length_nil, Nat.mul_zero, Nat.pow_zero, Nat.one_mul] using h
  | cons _ slots ih =>
    have ht := ih (bezoutStep_bound (bezoutStep_bound h))
    change BezoutBound A ((A + 1) ^ (2 * (slots.length + 1)) * B)
      (bezoutFold slots (bezoutStep (bezoutStep s)))
    rw [Nat.mul_succ, Nat.pow_add, Nat.pow_succ _ 1, Nat.pow_one]
    simpa only [Nat.mul_assoc] using ht

/-- Subtract the correction digits from the low coefficients. -/
def correctLowCoefficients (base step : Nat) : Nat → List Int → List Int
  | _, [] => []
  | t, a :: rest => (a - Int.ofNat step * Int.ofNat (t % base)) :: correctLowCoefficients base step (t / base) rest

def correctLowStep (base step : Nat) (s : Nat × List Int) (a : Int) : Nat × List Int :=
  (s.1 / base, (a - Int.ofNat step * Int.ofNat (s.1 % base)) :: s.2)

theorem correctLowStep_foldl (base step t : Nat) (low seen : List Int) :
    (low.foldl (correctLowStep base step) (t, seen)).2 =
      (correctLowCoefficients base step t low).reverse ++ seen := by
  induction low generalizing t seen with
  | nil => rfl
  | cons a as ih =>
    change (as.foldl (correctLowStep base step) (t / base,
      (a - Int.ofNat step * Int.ofNat (t % base)) :: seen)).2 = _
    rw [ih]
    simp [correctLowCoefficients, List.reverse_cons, List.append_assoc]

theorem correctLowStep_foldl_remainder_le (base step t : Nat) (low seen : List Int) :
    (low.foldl (correctLowStep base step) (t, seen)).1 ≤ t := by
  induction low generalizing t seen with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    exact Nat.le_trans (ih (t / base) _) (Nat.div_le_self _ _)

theorem correctLowCoefficients_height (base step t A T : Nat) (low : List Int)
    (ht : t ≤ T) (hA : ∀ a ∈ low, a.natAbs ≤ A) :
    ∀ c ∈ correctLowCoefficients base step t low, c.natAbs ≤ A + step * T := by
  induction low generalizing t with
  | nil => intro c hc; cases hc
  | cons a as ih =>
    intro c hc
    rw [correctLowCoefficients] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · have h := Int.natAbs_sub_le a (Int.ofNat step * Int.ofNat (t % base))
      rw [Int.natAbs_mul] at h
      exact Nat.le_trans h (Nat.add_le_add (hA a (.head _))
        (Nat.mul_le_mul_left step (Nat.le_trans (Nat.mod_le _ _) ht)))
    · exact ih _ (Nat.le_trans (Nat.div_le_self _ _) ht) (fun z hz => hA z (List.mem_cons_of_mem _ hz)) c hc

theorem correctLowCoefficients_length (base step t : Nat) (low : List Int) :
    (correctLowCoefficients base step t low).length = low.length := by
  induction low generalizing t with
  | nil => rfl
  | cons a as ih => simp [correctLowCoefficients, ih]

private theorem subStep_emod (a step delta : Int) : (a - step * delta) % step = a % step := by
  rw [Int.sub_emod, Int.mul_emod_right, Int.sub_zero, Int.emod_emod]

private theorem addStep_emod (a step delta : Int) : (a + step * delta) % step = a % step := by
  rw [Int.add_emod, Int.mul_emod_right, Int.add_zero, Int.emod_emod]

theorem correctLowCoefficients_residues (base step t : Nat) (low : List Int) :
    (correctLowCoefficients base step t low).map (· % Int.ofNat step) = low.map (· % Int.ofNat step) := by
  induction low generalizing t with
  | nil => rfl
  | cons a as ih =>
    simp only [correctLowCoefficients, List.map_cons, subStep_emod, ih]

theorem correctLowCoefficients_value {base : Nat} (hb : 0 < base) (step t : Nat) (low tail : List Int)
    (ht : t < base ^ low.length) :
    polynomialValue (Int.ofNat base) (correctLowCoefficients base step t low ++ tail) =
      polynomialValue (Int.ofNat base) (low ++ tail) - Int.ofNat step * Int.ofNat t := by
  induction low generalizing t with
  | nil =>
    have hlast : t < 1 := by simpa using ht
    have hz : t = 0 := by omega
    simp [hz, correctLowCoefficients]
  | cons a low ih =>
    have hd : t / base < base ^ low.length := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.pow_succ] using ht)
    change (a - Int.ofNat step * Int.ofNat (t % base)) +
      Int.ofNat base * polynomialValue (Int.ofNat base) (correctLowCoefficients base step (t / base) low ++ tail) =
      a + Int.ofNat base * polynomialValue (Int.ofNat base) (low ++ tail) - Int.ofNat step * Int.ofNat t
    rw [ih _ hd, Int.mul_sub]
    have hv : Int.ofNat (t % base) + Int.ofNat base * Int.ofNat (t / base) = Int.ofNat t :=
      congrArg Int.ofNat (Nat.mod_add_div _ _)
    have he : Int.ofNat base * (Int.ofNat step * Int.ofNat (t / base)) =
        Int.ofNat step * (Int.ofNat base * Int.ofNat (t / base)) := by ac_rfl
    rw [he, ← hv, Int.mul_add]
    omega

/-- Correct the lower coefficients so that the evaluation at the common
base is zero modulo the input. The leading coefficient stays fixed. -/
def correctedCandidatePolynomial (n base step leading : Nat) (slots : List Bool) (low : List Int) : List Int :=
  let y := polynomialValue (Int.ofNat base) (low ++ [Int.ofNat leading])
  let u := (binaryBezout step n slots).1
  let t := ((u * y) % Int.ofNat n).toNat
  correctLowCoefficients base step t low ++ [Int.ofNat leading]

theorem correctedCandidatePolynomial_root {n base step leading : Nat} (hn : 0 < n) (hb : 0 < base)
    (hcoprime : step.gcd n = 1) (slots : List Bool) (hslots : n < 2 ^ slots.length) (low : List Int)
    (hfits : n ≤ base ^ low.length) :
    Int.ofNat n ∣ polynomialValue (Int.ofNat base) (correctedCandidatePolynomial n base step leading slots low) := by
  let y := polynomialValue (Int.ofNat base) (low ++ [Int.ofNat leading])
  let u := (binaryBezout step n slots).1
  let v := (binaryBezout step n slots).2
  let t := ((u * y) % Int.ofNat n).toNat
  have hn' : 0 < Int.ofNat n := Int.ofNat_lt.mpr hn
  have ht : Int.ofNat t = (u * y) % Int.ofNat n :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hn'))
  have htn : t < n := by
    have hl : Int.ofNat t < Int.ofNat n := ht ▸ Int.emod_lt_of_pos _ hn'
    exact Int.ofNat_lt.mp hl
  have hu : 1 = Int.ofNat step * u + Int.ofNat n * v := by
    have he := binaryBezout_spec step n slots hslots
    rw [hcoprime] at he
    exact he
  change Int.ofNat n ∣ polynomialValue (Int.ofNat base)
    (correctLowCoefficients base step t low ++ [Int.ofNat leading])
  rw [correctLowCoefficients_value hb _ _ _ _ (Nat.lt_of_lt_of_le htn hfits)]
  change Int.ofNat n ∣ y - Int.ofNat step * Int.ofNat t
  let q := (u * y) / Int.ofNat n
  have hdiv : Int.ofNat t = u * y - Int.ofNat n * q := by rw [ht, Int.emod_def]
  have hy : 1 * y = (Int.ofNat step * u + Int.ofNat n * v) * y := congrArg (· * y) hu
  rw [Int.one_mul, Int.add_mul] at hy
  refine ⟨v * y + Int.ofNat step * q, ?_⟩
  rw [hdiv, Int.mul_sub, ← Int.mul_assoc (Int.ofNat step) u y, Int.mul_add]
  have ha : Int.ofNat step * (Int.ofNat n * q) = Int.ofNat n * (Int.ofNat step * q) := by ac_rfl
  rw [ha, ← Int.mul_assoc (Int.ofNat n) v y]
  omega

/-- Perturb by `step * (X - base) * (u + v * X)`. -/
def perturbCandidatePolynomial (step base u v : Nat) : List Int → List Int
  | a :: b :: c :: rest =>
    (a - Int.ofNat step * Int.ofNat base * Int.ofNat u) ::
      (b + Int.ofNat step * (Int.ofNat u - Int.ofNat base * Int.ofNat v)) ::
      (c + Int.ofNat step * Int.ofNat v) :: rest
  | xs => xs

theorem perturbCandidatePolynomial_root (step base u v : Nat) (xs : List Int) :
    polynomialValue (Int.ofNat base) (perturbCandidatePolynomial step base u v xs) =
      polynomialValue (Int.ofNat base) xs := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> try rfl
  simp only [perturbCandidatePolynomial, polynomialValue, List.foldr_cons, Int.mul_add, Int.mul_sub]
  have hu : Int.ofNat base * (Int.ofNat step * Int.ofNat u) =
      Int.ofNat step * Int.ofNat base * Int.ofNat u := by ac_rfl
  have hv : Int.ofNat base * (Int.ofNat step * (Int.ofNat base * Int.ofNat v)) =
      Int.ofNat base * (Int.ofNat base * (Int.ofNat step * Int.ofNat v)) := by ac_rfl
  rw [hu, hv]
  omega

theorem perturbCandidatePolynomial_residues (step base u v : Nat) (xs : List Int) :
    (perturbCandidatePolynomial step base u v xs).map (· % Int.ofNat step) = xs.map (· % Int.ofNat step) := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> try rfl
  simp only [perturbCandidatePolynomial, List.map_cons, Int.mul_assoc, subStep_emod, addStep_emod]

theorem perturbCandidatePolynomial_length (step base u v : Nat) (xs : List Int) :
    (perturbCandidatePolynomial step base u v xs).length = xs.length := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> rfl

theorem perturbCandidatePolynomial_getElem?_of_ge (step base u v j : Nat) (xs : List Int) (hj : 3 ≤ j) :
    (perturbCandidatePolynomial step base u v xs)[j]? = xs[j]? := by
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 3 := ⟨j - 3, by omega⟩
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, cs⟩⟩⟩ <;> rfl

/-- Construct the perturbed pair from the two preliminary coefficient lists. -/
def correctedCandidatePair (n base step leading : Nat) (slots : List Bool) (left right : List Int)
    (p : Perturbation) : List Int × List Int :=
  (perturbCandidatePolynomial step base p.1.1 p.1.2 (correctedCandidatePolynomial n base step leading slots left),
    perturbCandidatePolynomial step base p.2.1 p.2.2 (correctedCandidatePolynomial n base step leading slots right))

theorem correctedCandidatePair_shape (n base step leading : Nat) (slots : List Bool) (left right : List Int)
    (p : Perturbation) (second : Bool) (hd : 3 ≤ (if second then right else left).length) :
    let out := correctedCandidatePair n base step leading slots left right p
    let cs := if second then out.2 else out.1
    let d := (if second then right else left).length
    cs.length = d + 1 ∧ cs[d]? = some (Int.ofNat leading) := by
  have hside (u v : Nat) (low : List Int) (h : 3 ≤ low.length) :
      let cs := perturbCandidatePolynomial step base u v (correctedCandidatePolynomial n base step leading slots low)
      cs.length = low.length + 1 ∧ cs[low.length]? = some (Int.ofNat leading) := by
    dsimp only
    rw [perturbCandidatePolynomial_length, perturbCandidatePolynomial_getElem?_of_ge _ _ _ _ _ _ h]
    unfold correctedCandidatePolynomial
    dsimp only
    constructor
    · simp [correctLowCoefficients_length]
    · rw [List.getElem?_append_right (by simp only [correctLowCoefficients_length, Nat.le_refl])]
      simp [correctLowCoefficients_length]
  cases second
  · exact hside p.1.1 p.1.2 left hd
  · exact hside p.2.1 p.2.2 right hd

theorem correctedCandidatePair_residues (n base step leading : Nat) (slots : List Bool) (left right : List Int)
    (p : Perturbation) :
    let out := correctedCandidatePair n base step leading slots left right p
    (out.1.map (· % Int.ofNat step), out.2.map (· % Int.ofNat step)) =
      ((left ++ [Int.ofNat leading]).map (· % Int.ofNat step),
        (right ++ [Int.ofNat leading]).map (· % Int.ofNat step)) := by
  simp only [correctedCandidatePair, perturbCandidatePolynomial_residues, correctedCandidatePolynomial,
    List.map_append, correctLowCoefficients_residues]

theorem correctedCandidatePair_root {n base step leading : Nat} (hn : 0 < n) (hb : 0 < base)
    (hcoprime : step.gcd n = 1) (slots : List Bool) (hslots : n < 2 ^ slots.length) (left right : List Int)
    (hleft : n ≤ base ^ left.length) (hright : n ≤ base ^ right.length) (p : Perturbation) :
    let out := correctedCandidatePair n base step leading slots left right p
    (Int.ofNat n ∣ polynomialValue (Int.ofNat base) out.1) ∧
      (Int.ofNat n ∣ polynomialValue (Int.ofNat base) out.2) := by
  simp only [correctedCandidatePair, perturbCandidatePolynomial_root]
  exact ⟨correctedCandidatePolynomial_root hn hb hcoprime slots hslots left hleft,
    correctedCandidatePolynomial_root hn hb hcoprime slots hslots right hright⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
