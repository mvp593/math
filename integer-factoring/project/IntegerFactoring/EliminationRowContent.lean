/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RelationElimination

namespace IntegerFactoring

/-- Keep the right-hand side in the list whose content is being normalized. -/
def augmentedCoefficients (row : RelationEquation) : List Int := row.2 :: row.1

theorem coefficientGcd_scale (scale : Int) (xs : List Int) :
    coefficientGcd (xs.map (scale * ·)) = scale.natAbs * coefficientGcd xs := by
  induction xs with
  | nil => simp [coefficientGcd]
  | cons x rest ih =>
    change (scale * x).natAbs.gcd (coefficientGcd (rest.map (scale * ·))) = _
    rw [Int.natAbs_mul, ih, Nat.gcd_mul_left]
    rfl

theorem normalizeEquation_factors (row : RelationEquation) :
    (augmentedCoefficients (normalizeEquation row)).map (Int.ofNat (equationDivisor row) * ·) =
      augmentedCoefficients row := by
  change ((row.2 :: row.1).map (fun c => c / Int.ofNat (equationDivisor row))).map
    (Int.ofNat (equationDivisor row) * ·) = row.2 :: row.1
  rw [List.map_map]
  calc
    _ = (row.2 :: row.1).map id := by
      apply List.map_congr_left
      intro c hc
      exact Int.mul_ediv_cancel' (equationDivisor_dvd row hc)
    _ = _ := List.map_id _

theorem normalizeEquation_primitive (row : RelationEquation) : equationDivisor (normalizeEquation row) = 1 := by
  let c := coefficientGcd (augmentedCoefficients row)
  let u := coefficientGcd (augmentedCoefficients (normalizeEquation row))
  have hcanon : equationDivisor row * u = c := by
    have h := congrArg coefficientGcd (normalizeEquation_factors row)
    rw [coefficientGcd_scale] at h
    exact h
  change (if u = 0 then 1 else u) = 1
  by_cases hc : c = 0
  · have he : equationDivisor row = 1 := if_pos hc
    rw [he, Nat.one_mul, hc] at hcanon
    rw [hcanon, if_pos rfl]
  · have he : equationDivisor row = c := if_neg hc
    have hu : u = 1 := by
      have hp : 0 < equationDivisor row := equationDivisor_pos row
      apply Nat.mul_left_cancel hp
      rw [hcanon, Nat.mul_one, he]
    simp [hu]

theorem normalizeEquation_width (row : RelationEquation) : (normalizeEquation row).1.length = row.1.length := by
  simp only [normalizeEquation, List.length_map]

theorem equationDivisor_prependZeros (processed : Nat) (row : RelationEquation) :
    equationDivisor (List.replicate processed 0 ++ row.1, row.2) = equationDivisor row := by
  have h : coefficientGcd (List.replicate processed 0 ++ row.1) = coefficientGcd row.1 := by
    induction processed with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, coefficientGcd] using ih
  exact congrArg (fun g => if row.2.natAbs.gcd g = 0 then 1 else row.2.natAbs.gcd g) h

private theorem eliminateRelationColumn_primitive_or (rows : List RelationEquation)
    (P : RelationEquation → Prop)
    (htail : ∀ row, equationLead row = 0 → P row → P (equationTail row))
    (h : ∀ row ∈ rows, equationDivisor row = 1 ∨ P row) :
    ∀ row ∈ (eliminateRelationColumn rows).2, equationDivisor row = 1 ∨ P row := by
  intro row hr
  cases hs : pickRelationPivot rows with
  | none =>
    rw [eliminateRelationColumn, hs] at hr
    obtain ⟨original, hm, rfl⟩ := List.mem_map.mp hr
    have hz := pickRelationPivot_none hs original hm
    rcases h original hm with hp | hp
    · left
      obtain ⟨coeffs, rhs⟩ := original
      cases coeffs with
      | nil => exact hp
      | cons a as =>
        change a = 0 at hz
        subst a
        exact (equationDivisor_prependZeros 1 (as, rhs)).symm.trans hp
    · exact Or.inr (htail original hz hp)
  | some found =>
    obtain ⟨pivot, rest⟩ := found
    rw [eliminateRelationColumn, hs] at hr
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr
    exact Or.inl (normalizeEquation_primitive _)

theorem forwardEliminate_primitive_or (steps : Nat) (rows : List RelationEquation)
    (P : RelationEquation → Prop)
    (htail : ∀ row, equationLead row = 0 → P row → P (equationTail row))
    (h : ∀ row ∈ rows, equationDivisor row = 1 ∨ P row) :
    ∀ row ∈ (forwardEliminate steps rows).2, equationDivisor row = 1 ∨ P row := by
  induction steps generalizing rows with
  | zero => exact h
  | succ _ ih => exact ih _ (eliminateRelationColumn_primitive_or _ P htail h)

theorem augmentedCoefficients_equationTail_subset (row : RelationEquation) :
    ∀ c ∈ augmentedCoefficients (equationTail row), c ∈ augmentedCoefficients row := by
  intro c hc
  obtain ⟨coeffs, rhs⟩ := row
  cases coeffs with
  | nil => exact hc
  | cons a as =>
    change c ∈ rhs :: as at hc
    change c ∈ rhs :: a :: as
    rcases List.mem_cons.mp hc with hrhs | hcoeff
    · exact List.mem_cons.mpr (Or.inl hrhs)
    · exact List.mem_cons.mpr (Or.inr (List.mem_cons_of_mem a hcoeff))

/-- A primitive row is no larger than any nonzero integer witness on its
rational line. The zero row is covered by the same statement. -/
theorem primitiveRow_height_of_proportional {row : RelationEquation} {witness : List Int}
    {leftScale rightScale : Int} {height : Nat} (hs : leftScale ≠ 0) (hp : equationDivisor row = 1)
    (he : (augmentedCoefficients row).map (leftScale * ·) = witness.map (rightScale * ·))
    (hw : ∀ c ∈ witness, c.natAbs ≤ height) :
    ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ height := by
  let g := coefficientGcd (augmentedCoefficients row)
  by_cases hg : g = 0
  · intro c hc
    have hd : g ∣ c.natAbs := coefficientGcd_dvd hc
    rw [hg] at hd
    have hz : c.natAbs = 0 := by obtain ⟨v, hv⟩ := hd; simpa using hv
    rw [hz]
    exact Nat.zero_le _
  have hg' : g = 1 := by
    change (if g = 0 then 1 else g) = 1 at hp
    rw [if_neg hg] at hp
    exact hp
  have hcontent := congrArg coefficientGcd he
  rw [coefficientGcd_scale, coefficientGcd_scale, show coefficientGcd (augmentedCoefficients row) = 1 from hg',
    Nat.mul_one] at hcontent
  have hleft : 0 < leftScale.natAbs := Int.natAbs_pos.mpr hs
  have hright : rightScale.natAbs ≤ leftScale.natAbs := by
    have hgw : 0 < coefficientGcd witness := by
      by_cases hz : coefficientGcd witness = 0
      · exact (Nat.ne_of_gt hleft (by simpa only [hz, Nat.mul_zero] using hcontent)).elim
      · exact Nat.pos_of_ne_zero hz
    rw [hcontent]
    exact Nat.le_mul_of_pos_right _ hgw
  intro c hc
  have hm : leftScale * c ∈ witness.map (rightScale * ·) := by
    rw [← he]
    exact List.mem_map.mpr ⟨c, hc, rfl⟩
  obtain ⟨v, hv, hev⟩ := List.mem_map.mp hm
  have heq := congrArg Int.natAbs hev
  rw [Int.natAbs_mul, Int.natAbs_mul] at heq
  apply Nat.le_of_mul_le_mul_left _ hleft
  rw [← heq]
  exact Nat.mul_le_mul hright (hw v hv)

theorem normalizeEquation_height_le {row : RelationEquation} {height : Nat}
    (h : ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ height) :
    ∀ c ∈ augmentedCoefficients (normalizeEquation row), c.natAbs ≤ height := by
  have he : Int.ofNat (equationDivisor row) ≠ 0 := by
    intro hz
    exact (Nat.ne_of_gt (equationDivisor_pos row)) (Int.ofNat.inj hz)
  apply primitiveRow_height_of_proportional he (normalizeEquation_primitive row) (rightScale := 1) _ h
  calc
    _ = augmentedCoefficients row := normalizeEquation_factors row
    _ = _ := by simp

/-- Restore the processed columns as zeros, while keeping the right-hand
side in the first slot. -/
def restoreEliminationColumns (processed : Nat) (row : RelationEquation) : List Int :=
  row.2 :: (List.replicate processed 0 ++ row.1)

theorem restoreEliminationColumns_normalize (processed : Nat) (row : RelationEquation) :
    (restoreEliminationColumns processed (normalizeEquation row)).map (Int.ofNat (equationDivisor row) * ·) =
      restoreEliminationColumns processed row := by
  have h := normalizeEquation_factors row
  change Int.ofNat (equationDivisor row) * (normalizeEquation row).2 ::
    (normalizeEquation row).1.map (Int.ofNat (equationDivisor row) * ·) = row.2 :: row.1 at h
  obtain ⟨hhead, htail⟩ := List.cons.inj h
  unfold restoreEliminationColumns
  rw [List.map_cons, List.map_append, hhead, htail, List.map_replicate, Int.mul_zero]

private theorem crossCoefficients_prependZeros (a b : Int) (n : Nat) (xs ys : List Int) :
    crossCoefficients a b (List.replicate n 0 ++ xs) (List.replicate n 0 ++ ys) =
      List.replicate n 0 ++ crossCoefficients a b xs ys := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, crossCoefficients, ih]

/-- The restored row of a normalized elimination step is exactly the cross
product of its two restored input rows, up to the content divisor. -/
theorem restoreEliminationColumns_cross (n : Nat) (p x pRhs xRhs : Int) (ps xs : List Int) :
    let pivot : RelationEquation := (p :: ps, pRhs)
    let row : RelationEquation := (x :: xs, xRhs)
    let raw := crossEquation pivot row
    (restoreEliminationColumns (n + 1) (normalizeEquation raw)).map (Int.ofNat (equationDivisor raw) * ·) =
      crossCoefficients p x (restoreEliminationColumns n row) (restoreEliminationColumns n pivot) := by
  dsimp only
  rw [restoreEliminationColumns_normalize]
  change (p * xRhs - x * pRhs) :: (List.replicate (n + 1) 0 ++ crossCoefficients p x xs ps) =
    (p * xRhs - x * pRhs) ::
      crossCoefficients p x (List.replicate n 0 ++ x :: xs) (List.replicate n 0 ++ p :: ps)
  rw [crossCoefficients_prependZeros]
  have h : p * x - x * p = 0 := by rw [Int.mul_comm p x, Int.sub_self]
  simp only [crossCoefficients, h]
  rw [List.replicate_succ]
  have hz (cs : List Int) : List.replicate n 0 ++ 0 :: cs = 0 :: (List.replicate n 0 ++ cs) := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, ih]
  rw [hz]
  rfl

theorem equationTail_primitive_of_zero_lead {c : Int} {cs : List Int} {rhs : Int}
    (hz : c = 0) (h : equationDivisor (c :: cs, rhs) = 1) : equationDivisor (cs, rhs) = 1 := by
  subst c
  have hg : coefficientGcd (rhs :: 0 :: cs) = coefficientGcd (rhs :: cs) := by
    change rhs.natAbs.gcd ((0 : Int).natAbs.gcd (coefficientGcd cs)) = rhs.natAbs.gcd (coefficientGcd cs)
    simp
  simpa only [equationDivisor, hg] using h

private theorem crossTerm_height (a b x y : Int) (height : Nat)
    (ha : a.natAbs ≤ height) (hb : b.natAbs ≤ height) (hx : x.natAbs ≤ height) (hy : y.natAbs ≤ height) :
    (a * x - b * y).natAbs ≤ 2 * (height * height) := by
  have h := Int.natAbs_sub_le (a * x) (b * y)
  rw [Int.natAbs_mul, Int.natAbs_mul] at h
  rw [Nat.two_mul]
  exact Nat.le_trans h (Nat.add_le_add (Nat.mul_le_mul ha hx) (Nat.mul_le_mul hb hy))

private theorem crossCoefficients_height (a b : Int) (xs ys : List Int) (height : Nat)
    (ha : a.natAbs ≤ height) (hb : b.natAbs ≤ height)
    (hx : ∀ x ∈ xs, x.natAbs ≤ height) (hy : ∀ y ∈ ys, y.natAbs ≤ height) :
    ∀ c ∈ crossCoefficients a b xs ys, c.natAbs ≤ 2 * (height * height) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => intro c hc; cases hc
    | cons y ys =>
      intro c hc
      change c ∈ (y :: ys).map (fun z => -(b * z)) at hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      simpa only [Int.zero_mul, Int.zero_sub] using crossTerm_height 0 b 0 v height
        (Nat.zero_le _) hb (Nat.zero_le _) (hy v hv)
  | cons x xs ih =>
    cases ys with
    | nil =>
      intro c hc
      change c ∈ (x :: xs).map (a * ·) at hc
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hc
      simpa only [Int.zero_mul, Int.sub_zero] using crossTerm_height a 0 v 0 height
        ha (Nat.zero_le _) (hx v hv) (Nat.zero_le _)
    | cons y ys =>
      intro c hc
      change c ∈ (a * x - b * y) :: crossCoefficients a b xs ys at hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact crossTerm_height a b x y height ha hb (hx x (by simp)) (hy y (by simp))
      · exact ih ys (fun v hv => hx v (by simp [hv])) (fun v hv => hy v (by simp [hv])) c hc

/-- Include the raw stored values before dividing the output row by its GCD. -/
theorem crossEquation_height (pivot row : RelationEquation) (height : Nat)
    (hp : ∀ c ∈ augmentedCoefficients pivot, c.natAbs ≤ height)
    (hr : ∀ c ∈ augmentedCoefficients row, c.natAbs ≤ height) :
    ∀ c ∈ augmentedCoefficients (crossEquation pivot row), c.natAbs ≤ 2 * (height * height) := by
  have lead (q : RelationEquation) (h : ∀ c ∈ augmentedCoefficients q, c.natAbs ≤ height) :
      (equationLead q).natAbs ≤ height := by
    obtain ⟨coeffs, rhs⟩ := q
    cases coeffs with
    | nil => exact Nat.zero_le _
    | cons a rest => exact h a (by simp [augmentedCoefficients])
  have tail (q : RelationEquation) (h : ∀ c ∈ augmentedCoefficients q, c.natAbs ≤ height) :
      ∀ c ∈ (equationTail q).1, c.natAbs ≤ height := by
    obtain ⟨coeffs, rhs⟩ := q
    cases coeffs with
    | nil => intro c hc; cases hc
    | cons a rest =>
      intro c hc
      change c ∈ rest at hc
      exact h c (by simp [augmentedCoefficients, hc])
  intro c hc
  rcases List.mem_cons.mp hc with he | ht
  · rw [he]
    exact crossTerm_height _ _ _ _ height (lead pivot hp) (lead row hr)
      (hr row.2 (by simp [augmentedCoefficients])) (hp pivot.2 (by simp [augmentedCoefficients]))
  · exact crossCoefficients_height _ _ _ _ height (lead pivot hp) (lead row hr) (tail row hr) (tail pivot hp) c ht

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
