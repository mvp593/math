/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean

namespace IntegerFactoring

abbrev RelationEquation := List Int × Int

/-- Dot product with implicit zero padding. In particular, a removed column
can be interpreted against the tail of the original coordinate vector. -/
def relationDot : List Int → List Int → Int
  | a :: as, x :: xs => a * x + relationDot as xs
  | _, _ => 0

theorem relationDot_eq_zip_foldr (xs ys : List Int) :
    relationDot xs ys = ((xs.zip ys).map fun p => p.1 * p.2).foldr (· + ·) 0 := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    cases ys with
    | nil => simp [relationDot]
    | cons y ys => simp [relationDot, ih ys]

/-- Check a rational point represented by integer numerators and a common scale. -/
def equationDefect (row : RelationEquation) (xs : List Int) (scale : Int) : Int :=
  relationDot row.1 xs - row.2 * scale

def equationLead (row : RelationEquation) : Int := row.1.headD 0

def equationTail (row : RelationEquation) : RelationEquation := (row.1.drop 1, row.2)

theorem equationDefect_cons (row : RelationEquation) (x : Int) (xs : List Int) (scale : Int) :
    equationDefect row (x :: xs) scale = equationLead row * x + equationDefect (equationTail row) xs scale := by
  obtain ⟨coeffs, rhs⟩ := row
  cases coeffs <;> simp [equationDefect, equationLead, equationTail, relationDot, Int.add_sub_assoc]

def crossCoefficients (a b : Int) : List Int → List Int → List Int
  | [], ys => ys.map fun y => -(b * y)
  | xs, [] => xs.map fun x => a * x
  | x :: xs, y :: ys => (a * x - b * y) :: crossCoefficients a b xs ys

theorem crossCoefficients_eq_zip (a b : Int) (xs ys : List Int) :
    crossCoefficients a b xs ys = (xs.zip ys).map (fun p => a * p.1 - b * p.2) ++
      (xs.drop ys.length).map (a * ·) ++ (ys.drop xs.length).map (fun y => -(b * y)) := by
  induction xs generalizing ys with
  | nil => simp [crossCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp [crossCoefficients]
    | cons y ys => simp [crossCoefficients, ih ys]

private theorem relationDot_map_mul (a : Int) (coeffs xs : List Int) :
    relationDot (coeffs.map fun c => a * c) xs = a * relationDot coeffs xs := by
  induction coeffs generalizing xs with
  | nil => simp [relationDot]
  | cons c cs ih =>
    cases xs with
    | nil => simp [relationDot]
    | cons x xs => simp [relationDot, ih, Int.mul_assoc, Int.mul_add]

theorem relationDot_cross (a b : Int) (left right xs : List Int) :
    relationDot (crossCoefficients a b left right) xs =
      a * relationDot left xs - b * relationDot right xs := by
  induction left generalizing right xs with
  | nil =>
    cases right with
    | nil => simp [crossCoefficients, relationDot]
    | cons r rs =>
      simpa [crossCoefficients, Int.neg_mul, relationDot] using relationDot_map_mul (-b) (r :: rs) xs
  | cons l ls ih =>
    cases right with
    | nil => simpa [crossCoefficients, relationDot] using relationDot_map_mul a (l :: ls) xs
    | cons r rs =>
      cases xs with
      | nil => simp [crossCoefficients, relationDot]
      | cons x xs =>
        simp only [crossCoefficients, relationDot, ih, Int.sub_mul, Int.mul_assoc, Int.mul_add]
        omega

/-- Cross multiplication eliminates the current coordinate using the pivot. -/
def crossEquation (pivot row : RelationEquation) : RelationEquation :=
  let a := equationLead pivot
  let b := equationLead row
  (crossCoefficients a b (equationTail row).1 (equationTail pivot).1, a * row.2 - b * pivot.2)

theorem crossEquation_defect (pivot row : RelationEquation) (x : Int) (xs : List Int) (scale : Int) :
    equationDefect (crossEquation pivot row) xs scale =
      equationLead pivot * equationDefect row (x :: xs) scale -
        equationLead row * equationDefect pivot (x :: xs) scale := by
  rw [equationDefect_cons row, equationDefect_cons pivot]
  simp only [equationDefect, crossEquation, relationDot_cross, Int.mul_add, Int.mul_sub,
    Int.sub_mul, Int.mul_assoc, equationTail]
  have h : equationLead pivot * (equationLead row * x) = equationLead row * (equationLead pivot * x) := by
    ac_rfl
  omega

theorem crossEquation_iff {pivot row : RelationEquation} {x scale : Int} {xs : List Int}
    (hn : equationLead pivot ≠ 0) (hp : equationDefect pivot (x :: xs) scale = 0) :
    equationDefect (crossEquation pivot row) xs scale = 0 ↔ equationDefect row (x :: xs) scale = 0 := by
  rw [crossEquation_defect pivot row x xs scale, hp, Int.mul_zero, Int.sub_zero, Int.mul_eq_zero]
  exact or_iff_right hn

def coefficientGcd (coeffs : List Int) : Nat :=
  coeffs.foldr (fun c d => c.natAbs.gcd d) 0

theorem coefficientGcd_le (coeffs : List Int) (height : Nat)
    (h : ∀ c ∈ coeffs, c.natAbs ≤ height) : coefficientGcd coeffs ≤ height := by
  induction coeffs with
  | nil => exact Nat.zero_le _
  | cons c cs ih =>
    change c.natAbs.gcd (coefficientGcd cs) ≤ height
    by_cases hz : c.natAbs = 0
    · simpa [hz] using ih (fun a ha => h a (List.mem_cons.mpr (Or.inr ha)))
    · exact Nat.le_trans (Nat.gcd_le_left _ (Nat.pos_of_ne_zero hz)) (h c (List.mem_cons.mpr (Or.inl rfl)))

theorem coefficientGcd_dvd {coeffs : List Int} {c : Int} (h : c ∈ coeffs) :
    coefficientGcd coeffs ∣ c.natAbs := by
  induction coeffs with
  | nil => cases h
  | cons head rest ih =>
    change head.natAbs.gcd (coefficientGcd rest) ∣ c.natAbs
    rcases List.mem_cons.mp h with hc | hc
    · subst c
      exact Nat.gcd_dvd_left _ _
    · exact Nat.dvd_trans (Nat.gcd_dvd_right _ _) (ih hc)

def equationDivisor (row : RelationEquation) : Nat :=
  let g := coefficientGcd (row.2 :: row.1)
  if g = 0 then 1 else g

theorem equationDivisor_pos (row : RelationEquation) : 0 < equationDivisor row := by
  unfold equationDivisor
  dsimp only
  split <;> omega

theorem equationDivisor_dvd (row : RelationEquation) {c : Int} (h : c ∈ row.2 :: row.1) :
    Int.ofNat (equationDivisor row) ∣ c := by
  apply Int.natAbs_dvd_natAbs.mp
  change equationDivisor row ∣ c.natAbs
  unfold equationDivisor
  dsimp only
  split
  · exact Nat.one_dvd _
  · exact coefficientGcd_dvd h

/-- Divide the entire equation by its positive content, including the RHS. -/
def normalizeEquation (row : RelationEquation) : RelationEquation :=
  let d := Int.ofNat (equationDivisor row)
  (row.1.map (fun c => c / d), row.2 / d)

private theorem relationDot_exactDiv (d : Int) (as xs : List Int) (hd : ∀ c ∈ as, d ∣ c) :
    d * relationDot (as.map fun c => c / d) xs = relationDot as xs := by
  induction as generalizing xs with
  | nil => simp [relationDot]
  | cons a rest ih =>
    cases xs with
    | nil => simp [relationDot]
    | cons x xs =>
      simp only [List.map_cons, relationDot, Int.mul_add, ← Int.mul_assoc]
      rw [Int.mul_ediv_cancel' (hd a (by simp))]
      rw [ih xs (fun c hc => hd c (by simp [hc]))]

theorem normalizeEquation_defect (row : RelationEquation) (xs : List Int) (scale : Int) :
    Int.ofNat (equationDivisor row) * equationDefect (normalizeEquation row) xs scale =
      equationDefect row xs scale := by
  unfold normalizeEquation equationDefect
  dsimp only
  rw [Int.mul_sub, relationDot_exactDiv _ _ _ (fun c hc => equationDivisor_dvd row (by simp [hc])), ← Int.mul_assoc,
    Int.mul_ediv_cancel' (equationDivisor_dvd row (by simp))]

theorem normalizeEquation_iff (row : RelationEquation) (xs : List Int) (scale : Int) :
    equationDefect (normalizeEquation row) xs scale = 0 ↔ equationDefect row xs scale = 0 := by
  rw [← normalizeEquation_defect row xs scale, Int.mul_eq_zero]
  have hn : Int.ofNat (equationDivisor row) ≠ 0 := by
    have h := equationDivisor_pos row
    intro he
    have hz : equationDivisor row = 0 := Int.ofNat.inj he
    omega
  exact (or_iff_right hn).symm

/-- Select the first nonzero leading coefficient, keeping every other row
in its original order. -/
def pickRelationPivot : List RelationEquation → Option (RelationEquation × List RelationEquation)
  | [] => none
  | row :: rest =>
    if equationLead row = 0 then
      (pickRelationPivot rest).map fun found => (found.1, row :: found.2)
    else some (row, rest)

theorem pickRelationPivot_eq_scan (rows : List RelationEquation) :
    pickRelationPivot rows =
      match rows.dropWhile (fun row => decide (equationLead row = 0)) with
      | [] => none
      | p :: rest => some (p, rows.takeWhile (fun row => decide (equationLead row = 0)) ++ rest) := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    by_cases hz : equationLead r = 0
    · simp [pickRelationPivot, hz, List.dropWhile_cons, List.takeWhile_cons]
      rw [ih]
      cases rs.dropWhile (fun row => decide (equationLead row = 0)) <;> rfl
    · simp [pickRelationPivot, hz, List.dropWhile_cons, List.takeWhile_cons]

theorem pickRelationPivot_none {rows : List RelationEquation} (h : pickRelationPivot rows = none) :
    ∀ row ∈ rows, equationLead row = 0 := by
  induction rows with
  | nil => simp
  | cons row rest ih =>
    by_cases hz : equationLead row = 0
    · cases hr : pickRelationPivot rest with
      | none =>
        intro r hm
        rcases List.mem_cons.mp hm with rfl | hm
        · exact hz
        · exact ih hr r hm
      | some found => simp [pickRelationPivot, hz, hr] at h
    · simp [pickRelationPivot, hz] at h

theorem pickRelationPivot_some {rows : List RelationEquation} {pivot : RelationEquation}
    {rest : List RelationEquation} (h : pickRelationPivot rows = some (pivot, rest)) :
    equationLead pivot ≠ 0 ∧ rest.length + 1 = rows.length ∧
    ∀ P : RelationEquation → Prop, (∀ row ∈ rows, P row) ↔ P pivot ∧ ∀ row ∈ rest, P row := by
  induction rows generalizing pivot rest with
  | nil => cases h
  | cons row tail ih =>
    by_cases hz : equationLead row = 0
    · cases hr : pickRelationPivot tail with
      | none => simp [pickRelationPivot, hz, hr] at h
      | some found =>
        obtain ⟨p, rs⟩ := found
        simp [pickRelationPivot, hz, hr] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨hn, hl, hp⟩ := ih hr
        refine ⟨hn, by simp [hl], ?_⟩
        intro P
        simp only [List.mem_cons, forall_eq_or_imp, hp P]
        exact ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩
    · simp [pickRelationPivot, hz] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hz, rfl, fun _ => by simp⟩

/-- Remove one coordinate, retaining its pivot if the coordinate occurs. -/
def eliminateRelationColumn (rows : List RelationEquation) : Option RelationEquation × List RelationEquation :=
  (pickRelationPivot rows).elim (none, rows.map equationTail) fun found =>
    (some found.1, found.2.map fun row => normalizeEquation (crossEquation found.1 row))

theorem eliminateRelationColumn_rowCount (rows : List RelationEquation) :
    let next := eliminateRelationColumn rows
    next.2.length + next.1.elim 0 (fun _ => 1) = rows.length := by
  cases h : pickRelationPivot rows with
  | none => simp [eliminateRelationColumn, h, Option.elim]
  | some found =>
    obtain ⟨pivot, rest⟩ := found
    simpa [eliminateRelationColumn, h, Option.elim] using (pickRelationPivot_some h).2.1

def satisfiesEquations (rows : List RelationEquation) (xs : List Int) (scale : Int) : Prop :=
  ∀ row ∈ rows, equationDefect row xs scale = 0

theorem eliminateRelationColumn_iff (rows : List RelationEquation) (x : Int) (xs : List Int) (scale : Int) :
    let next := eliminateRelationColumn rows
    satisfiesEquations rows (x :: xs) scale ↔
      next.1.elim True (fun pivot => equationDefect pivot (x :: xs) scale = 0) ∧ satisfiesEquations next.2 xs scale := by
  cases h : pickRelationPivot rows with
  | none =>
    simp only [eliminateRelationColumn, h, Option.elim, true_and, satisfiesEquations]
    have hrow (row : RelationEquation) (hm : row ∈ rows) :
        equationDefect row (x :: xs) scale = equationDefect (equationTail row) xs scale := by
      rw [equationDefect_cons, pickRelationPivot_none h row hm, Int.zero_mul, Int.zero_add]
    constructor
    · intro orig row hm
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      exact (hrow r hr).symm.trans (orig r hr)
    · intro reduced row hm
      exact (hrow row hm).trans (reduced _ (List.mem_map.mpr ⟨row, hm, rfl⟩))
  | some found =>
    obtain ⟨pivot, rest⟩ := found
    obtain ⟨hn, _, hs⟩ := pickRelationPivot_some h
    simp only [eliminateRelationColumn, h, Option.elim, satisfiesEquations, hs]
    constructor
    · rintro ⟨hp, hr⟩
      refine ⟨hp, ?_⟩
      intro row hm
      obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hm
      exact (normalizeEquation_iff _ _ _).mpr ((crossEquation_iff hn hp).mpr (hr r hmem))
    · rintro ⟨hp, hr⟩
      refine ⟨hp, ?_⟩
      intro row hm
      exact (crossEquation_iff hn hp).mp ((normalizeEquation_iff _ _ _).mp
        (hr _ (List.mem_map.mpr ⟨row, hm, rfl⟩)))

abbrev RelationPivots := List (Option RelationEquation)

def forwardEliminate : Nat → List RelationEquation → RelationPivots × List RelationEquation
  | 0, rows => ([], rows)
  | width + 1, rows =>
    let next := eliminateRelationColumn rows
    let done := forwardEliminate width next.2
    (next.1 :: done.1, done.2)

/-- State for the left-to-right machine loop. New pivots are pushed in
reverse order so recording each pivot takes a single cons. -/
def forwardEliminateStep (s : RelationPivots × List RelationEquation) :
    RelationPivots × List RelationEquation :=
  let next := eliminateRelationColumn s.2
  (next.1 :: s.1, next.2)

theorem forwardEliminate_foldl (slots : List Bool) (pivots : RelationPivots) (rows : List RelationEquation) :
    slots.foldl (fun s _ => forwardEliminateStep s) (pivots, rows) =
      ((forwardEliminate slots.length rows).1.reverse ++ pivots, (forwardEliminate slots.length rows).2) := by
  induction slots generalizing pivots rows with
  | nil => rfl
  | cons _ slots ih =>
    change slots.foldl (fun s _ => forwardEliminateStep s)
      ((eliminateRelationColumn rows).1 :: pivots, (eliminateRelationColumn rows).2) = _
    rw [ih]
    simp [forwardEliminate, List.reverse_cons, List.append_assoc]

def pivotsSatisfied (scale : Int) : RelationPivots → List Int → Prop
  | [], _ => True
  | _ :: _, [] => False
  | pivot :: rest, x :: xs =>
    pivot.elim True (fun row => equationDefect row (x :: xs) scale = 0) ∧ pivotsSatisfied scale rest xs

theorem forwardEliminate_length (width : Nat) (rows : List RelationEquation) :
    (forwardEliminate width rows).1.length = width := by
  induction width generalizing rows with
  | zero => rfl
  | succ width ih => simp [forwardEliminate, ih]

theorem forwardEliminate_residualCount (width : Nat) (rows : List RelationEquation) :
    (forwardEliminate width rows).2.length ≤ rows.length := by
  induction width generalizing rows with
  | zero => exact Nat.le_refl _
  | succ width ih =>
    have h := eliminateRelationColumn_rowCount rows
    dsimp only at h
    exact Nat.le_trans (ih (eliminateRelationColumn rows).2) (by omega)

theorem forwardEliminate_iff (width : Nat) (rows : List RelationEquation) (xs : List Int) (scale : Int)
    (hwidth : width ≤ xs.length) :
    let done := forwardEliminate width rows
    satisfiesEquations rows xs scale ↔
      pivotsSatisfied scale done.1 xs ∧ satisfiesEquations done.2 (xs.drop width) scale := by
  induction width generalizing rows xs with
  | zero => simp [forwardEliminate, pivotsSatisfied]
  | succ width ih =>
    cases xs with
    | nil => simp at hwidth
    | cons x xs =>
      have htail : width ≤ xs.length := by simpa using hwidth
      simp only [forwardEliminate, pivotsSatisfied, List.drop_succ_cons]
      have hstep := eliminateRelationColumn_iff rows x xs scale
      have hrest := ih (eliminateRelationColumn rows).2 xs htail
      dsimp only at hstep hrest
      rw [hstep, hrest]
      exact and_assoc.symm

theorem forwardEliminate_nonzero {width : Nat} {rows : List RelationEquation} {pivot : RelationEquation}
    (hp : some pivot ∈ (forwardEliminate width rows).1) : equationLead pivot ≠ 0 := by
  induction width generalizing rows with
  | zero => cases hp
  | succ width ih =>
    change some pivot ∈ (eliminateRelationColumn rows).1 :: _ at hp
    rcases List.mem_cons.mp hp with hhead | htail
    · cases h : pickRelationPivot rows with
      | none => simp [eliminateRelationColumn, h] at hhead
      | some found =>
        obtain ⟨r, rest⟩ := found
        simp [eliminateRelationColumn, h] at hhead
        subst pivot
        exact (pickRelationPivot_some h).1
    · exact ih htail

private theorem relationDot_scale (a : Int) (coeffs xs : List Int) :
    relationDot coeffs (xs.map fun x => a * x) = a * relationDot coeffs xs := by
  induction coeffs generalizing xs with
  | nil => simp [relationDot]
  | cons c cs ih =>
    cases xs with
    | nil => simp [relationDot]
    | cons x xs =>
      simp only [List.map_cons, relationDot, ih, Int.mul_add]
      rw [show c * (a * x) = a * (c * x) by ac_rfl]

private theorem equationDefect_scale (row : RelationEquation) (xs : List Int) (scale a : Int) :
    equationDefect row (xs.map fun x => a * x) (a * scale) = a * equationDefect row xs scale := by
  simp only [equationDefect, relationDot_scale, Int.mul_sub]
  rw [show row.2 * (a * scale) = a * (row.2 * scale) by ac_rfl]

theorem satisfiesEquations_scale {rows : List RelationEquation} {xs : List Int} {scale : Int}
    (h : satisfiesEquations rows xs scale) (a : Int) :
    satisfiesEquations rows (xs.map (a * ·)) (a * scale) := by
  intro row hr
  rw [equationDefect_scale, h row hr, Int.mul_zero]

theorem pivotsSatisfied_scale {pivots : RelationPivots} {xs : List Int} {scale : Int}
    (h : pivotsSatisfied scale pivots xs) (a : Int) :
    pivotsSatisfied (a * scale) pivots (xs.map fun x => a * x) := by
  induction pivots generalizing xs with
  | nil => trivial
  | cons p ps ih =>
    cases xs with
    | nil => exact False.elim h
    | cons x xs =>
      refine ⟨?_, ih h.2⟩
      cases p with
      | none => trivial
      | some row =>
        change equationDefect row ((x :: xs).map fun v => a * v) (a * scale) = 0
        rw [equationDefect_scale, show equationDefect row (x :: xs) scale = 0 from h.1, Int.mul_zero]

abbrev ScaledRelationPoint := Int × List Int

def backSubstituteStep (value : Int) (pivot : Option RelationEquation) (point : ScaledRelationPoint) :
    ScaledRelationPoint :=
  pivot.elim (point.1, value * point.1 :: point.2) fun row =>
    let a := equationLead row
    let x := row.2 * point.1 - relationDot (equationTail row).1 point.2
    (a * point.1, x :: point.2.map fun v => a * v)

/-- Choose the supplied integer values on free coordinates. Each pivot step
scales the already solved suffix and adds the unique new numerator. -/
def backSubstitute (free : List Int) : RelationPivots → ScaledRelationPoint
  | [] => (1, [])
  | p :: ps =>
    backSubstituteStep (free.headD 0) p (backSubstitute (free.drop 1) ps)

private theorem backSubstitute_foldr_pad (free : List Int) (pivots : RelationPivots)
    (n : Nat) (hn : pivots.length ≤ n) :
    ((pivots.zip (free ++ List.replicate n 0)).foldr
      (fun e s => backSubstituteStep e.2 e.1 s) (1, [])) = backSubstitute free pivots := by
  induction pivots generalizing free n with
  | nil => rfl
  | cons p ps ih =>
    cases free with
    | nil =>
      cases n with
      | zero => simp at hn
      | succ n => simpa [List.replicate_succ, backSubstitute] using
          congrArg (backSubstituteStep 0 p) (ih [] n (Nat.le_of_succ_le_succ hn))
    | cons a as =>
      simpa [backSubstitute] using
        congrArg (backSubstituteStep a p) (ih as n (Nat.le_trans (Nat.le_succ _) hn))

theorem backSubstitute_foldr (free : List Int) (pivots : RelationPivots) :
    ((pivots.zip (free ++ List.replicate pivots.length 0)).foldr
      (fun e s => backSubstituteStep e.2 e.1 s) (1, [])) = backSubstitute free pivots :=
  backSubstitute_foldr_pad free pivots pivots.length (Nat.le_refl _)

theorem backSubstitute_foldr_zip (free : List Int) (pivots : RelationPivots)
    (h : pivots.length ≤ free.length) :
    ((pivots.zip free).foldr (fun e s => backSubstituteStep e.2 e.1 s) (1, [])) =
      backSubstitute free pivots := by
  induction pivots generalizing free with
  | nil => rfl
  | cons p ps ih =>
    cases free with
    | nil => simp at h
    | cons a as =>
      simpa [backSubstitute] using
        congrArg (backSubstituteStep a p) (ih as (Nat.le_of_succ_le_succ h))

theorem backSubstitute_spec (free : List Int) (pivots : RelationPivots) :
    let point := backSubstitute free pivots
    point.2.length = pivots.length ∧ pivotsSatisfied point.1 pivots point.2 := by
  induction pivots generalizing free with
  | nil => exact ⟨rfl, True.intro⟩
  | cons p ps ih =>
    let tail := backSubstitute (free.drop 1) ps
    obtain ⟨hlen, htail⟩ := ih (free.drop 1)
    change tail.2.length = ps.length at hlen
    change pivotsSatisfied tail.1 ps tail.2 at htail
    cases p with
    | none =>
      change tail.2.length + 1 = ps.length + 1 ∧ True ∧ pivotsSatisfied tail.1 ps tail.2
      exact ⟨congrArg (· + 1) hlen, True.intro, htail⟩
    | some row =>
      let a := equationLead row
      let x := row.2 * tail.1 - relationDot (equationTail row).1 tail.2
      change (tail.2.map (fun v => a * v)).length + 1 = ps.length + 1 ∧
        equationDefect row (x :: tail.2.map (fun v => a * v)) (a * tail.1) = 0 ∧
        pivotsSatisfied (a * tail.1) ps (tail.2.map fun v => a * v)
      refine ⟨by simp [hlen], ?_, pivotsSatisfied_scale htail a⟩
      rw [equationDefect_cons, equationDefect_scale]
      change a * x + a * (relationDot (equationTail row).1 tail.2 - (equationTail row).2 * tail.1) = 0
      have he : x = - (relationDot (equationTail row).1 tail.2 - (equationTail row).2 * tail.1) := by
        change row.2 * tail.1 - relationDot (equationTail row).1 tail.2 =
          - (relationDot (equationTail row).1 tail.2 - row.2 * tail.1)
        omega
      rw [he, Int.mul_neg]
      omega

theorem backSubstitute_nonzero (free : List Int) (pivots : RelationPivots)
    (hn : ∀ p, some p ∈ pivots → equationLead p ≠ 0) : (backSubstitute free pivots).1 ≠ 0 := by
  induction pivots generalizing free with
  | nil => change (1 : Int) ≠ 0; decide
  | cons pivot ps ih =>
    have ht := ih (free.drop 1) (fun p hp => hn p (List.mem_cons.mpr (Or.inr hp)))
    cases pivot with
    | none => exact ht
    | some p =>
      change equationLead p * (backSubstitute (free.drop 1) ps).1 ≠ 0
      intro hz
      exact (Int.mul_eq_zero.mp hz).elim (hn p (List.mem_cons.mpr (Or.inl rfl))) ht

def residualConsistent (rows : List RelationEquation) : Bool :=
  rows.all fun row => decide (row.2 = 0)

private theorem residualConsistent_iff (rows : List RelationEquation) (scale : Int) (hn : scale ≠ 0) :
    residualConsistent rows = true ↔ satisfiesEquations rows [] scale := by
  simp only [residualConsistent, List.all_eq_true, decide_eq_true_eq, satisfiesEquations]
  have hrow (row : RelationEquation) : equationDefect row [] scale = 0 ↔ row.2 = 0 := by
    have hd : relationDot row.1 [] = 0 := by cases row.1 <;> rfl
    unfold equationDefect
    rw [hd, Int.zero_sub, Int.neg_eq_zero, Int.mul_eq_zero]
    exact or_iff_left hn
  simp only [hrow]

/-- Return one exact scaled solution, with the free coordinates set to the
supplied integer values, or report that the affine system is inconsistent. -/
def solveRelationSystem (width : Nat) (rows : List RelationEquation) (free : List Int) : Option ScaledRelationPoint :=
  let done := forwardEliminate width rows
  if residualConsistent done.2 then some (backSubstitute free done.1) else none

theorem solveRelationSystem_sound {width : Nat} {rows : List RelationEquation} {free : List Int}
    {point : ScaledRelationPoint} (h : solveRelationSystem width rows free = some point) :
    point.1 ≠ 0 ∧ point.2.length = width ∧ satisfiesEquations rows point.2 point.1 := by
  let done := forwardEliminate width rows
  change (if residualConsistent done.2 then some (backSubstitute free done.1) else none) = some point at h
  split at h
  · rename_i hc
    have he := Option.some.inj h
    subst point
    let point := backSubstitute free done.1
    have hn : point.1 ≠ 0 := backSubstitute_nonzero free done.1 (fun _ hp => forwardEliminate_nonzero hp)
    obtain ⟨hlen, hp⟩ := backSubstitute_spec free done.1
    have hw : point.2.length = width := hlen.trans (forwardEliminate_length width rows)
    have helim := forwardEliminate_iff width rows point.2 point.1 (by rw [hw]; exact Nat.le_refl _)
    have hdrop : point.2.drop width = [] := List.drop_eq_nil_of_le (by rw [hw]; exact Nat.le_refl _)
    dsimp only at helim
    rw [hdrop] at helim
    exact ⟨hn, hw, helim.mpr ⟨hp, (residualConsistent_iff _ _ hn).mp hc⟩⟩
  · cases h

theorem solveRelationSystem_complete {width : Nat} {rows : List RelationEquation} (free : List Int)
    {nums : List Int} {scale : Int} (hn : scale ≠ 0) (hw : nums.length = width)
    (hs : satisfiesEquations rows nums scale) :
    ∃ point, solveRelationSystem width rows free = some point := by
  have helim := forwardEliminate_iff width rows nums scale (by rw [hw]; exact Nat.le_refl _)
  have hdrop : nums.drop width = [] := List.drop_eq_nil_of_le (by rw [hw]; exact Nat.le_refl _)
  dsimp only at helim
  rw [hdrop] at helim
  have hc := (residualConsistent_iff _ _ hn).mpr (helim.mp hs).2
  exact ⟨backSubstitute free (forwardEliminate width rows).1, by simp [solveRelationSystem, hc]⟩

abbrev ForwardInput := List Bool × List RelationEquation

def forwardShape (p : ForwardInput) : Bool :=
  p.2.all (fun r => decide (r.1.length = p.1.length))

def forwardSlots (p : ForwardInput) : List Bool := if forwardShape p then p.1 else []

def forwardRows (p : ForwardInput) : List RelationEquation := if forwardShape p then p.2 else []

/-- A unary column schedule gives the same pivot order as the recursive
solver. Inputs with mismatched row widths return an empty state. -/
def forwardEliminateSlots (slots : List Bool) (rows : List RelationEquation) :
    RelationPivots × List RelationEquation :=
  forwardEliminate (forwardSlots (slots, rows)).length (forwardRows (slots, rows))

theorem forwardEliminateSlots_rectangular (slots : List Bool) (rows : List RelationEquation)
    (h : ∀ r ∈ rows, r.1.length = slots.length) :
    forwardEliminateSlots slots rows = forwardEliminate slots.length rows := by
  have hs : forwardShape (slots, rows) = true := by
    simpa only [forwardShape, List.all_eq_true, decide_eq_true_eq] using h
  simp [forwardEliminateSlots, forwardSlots, forwardRows, hs]

/-- The checked rectangular solver in the finite-alphabet TM2 model. -/
def solveRelationSystemSlots (slots : List Bool) (rows : List RelationEquation) (free : List Int) :
    Option ScaledRelationPoint :=
  if forwardShape (slots, rows) then solveRelationSystem slots.length rows free else none

theorem solveRelationSystemSlots_rectangular (slots : List Bool) (rows : List RelationEquation) (free : List Int)
    (h : ∀ r ∈ rows, r.1.length = slots.length) :
    solveRelationSystemSlots slots rows free = solveRelationSystem slots.length rows free := by
  have hs : forwardShape (slots, rows) = true := by
    simpa only [forwardShape, List.all_eq_true, decide_eq_true_eq] using h
  simp [solveRelationSystemSlots, hs]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
