/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.RelationElimination

namespace IntegerFactoring

/-- One unit assignment for each free coordinate, in the order of the pivots. -/
def freeRelationBasis : RelationPivots → List (List Int)
  | [] => []
  | pivot :: rest =>
    let tail := (freeRelationBasis rest).map (fun v => 0 :: v)
    pivot.elim ((1 :: List.replicate rest.length 0) :: tail) (fun _ => tail)

theorem freeRelationBasis_length_le (pivots : RelationPivots) :
    (freeRelationBasis pivots).length ≤ pivots.length := by
  induction pivots with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    cases p with
    | none => simpa [freeRelationBasis] using Nat.succ_le_succ ih
    | some _ => simpa [freeRelationBasis] using Nat.le_trans ih (Nat.le_succ ps.length)

theorem freeRelationBasis_coeff_le_one (pivots : RelationPivots) {v : List Int}
    (hv : v ∈ freeRelationBasis pivots) {a : Int} (ha : a ∈ v) : a.natAbs ≤ 1 := by
  induction pivots generalizing v with
  | nil => simp [freeRelationBasis] at hv
  | cons pivot rest ih =>
    let tail := (freeRelationBasis rest).map (fun xs => 0 :: xs)
    have ht (hm : v ∈ tail) : a.natAbs ≤ 1 := by
      obtain ⟨xs, hxs, rfl⟩ := List.mem_map.mp hm
      rcases List.mem_cons.mp ha with rfl | hm
      · decide
      · exact ih hxs hm
    cases pivot with
    | some row => exact ht hv
    | none =>
      change v ∈ (1 :: List.replicate rest.length 0) :: tail at hv
      rcases List.mem_cons.mp hv with rfl | hm
      · rcases List.mem_cons.mp ha with rfl | hm
        · decide
        · have hz := List.eq_of_mem_replicate hm
          subst a
          decide
      · exact ht hm

def homogeneousPivots (pivots : RelationPivots) : RelationPivots :=
  pivots.map (fun p => p.map (fun row => (row.1, 0)))

theorem homogeneousPivots_length (pivots : RelationPivots) :
    (homogeneousPivots pivots).length = pivots.length := by simp [homogeneousPivots]

private theorem homogeneousPivots_satisfied (scale : Int) (pivots : RelationPivots) (xs : List Int) :
    pivotsSatisfied scale (homogeneousPivots pivots) xs ↔ pivotsSatisfied 0 pivots xs := by
  induction pivots generalizing xs with
  | nil => exact Iff.rfl
  | cons p ps ih =>
    cases xs with
    | nil => cases p <;> exact Iff.rfl
    | cons x xs =>
      simp only [homogeneousPivots] at ih
      cases p <;> simp [homogeneousPivots, pivotsSatisfied, equationDefect, ih]

theorem backSubstitute_shared_scale (free baseline : List Int) (pivots : RelationPivots) :
    (backSubstitute free (homogeneousPivots pivots)).1 = (backSubstitute baseline pivots).1 := by
  induction pivots generalizing free baseline with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | none => exact ih _ _
    | some row =>
      change equationLead row * (backSubstitute (free.drop 1) (homogeneousPivots ps)).1 =
        equationLead row * (backSubstitute (baseline.drop 1) ps).1
      rw [ih]

/-- Shared denominator, affine base numerators, and homogeneous directions
at the same denominator. -/
abbrev AffineRelationFamily := Int × List Int × List (List Int)

def buildAffineRelationFamily (width : Nat) (rows : List RelationEquation) : Option AffineRelationFamily :=
  let done := forwardEliminate width rows
  if residualConsistent done.2 then
    let base := backSubstitute [] done.1
    let homogeneous := homogeneousPivots done.1
    let directions := (freeRelationBasis done.1).map (fun free => (backSubstitute free homogeneous).2)
    some (base.1, base.2, directions)
  else none

theorem buildAffineRelationFamily_sound {width : Nat} {rows : List RelationEquation} {out : AffineRelationFamily}
    (h : buildAffineRelationFamily width rows = some out) :
    out.1 ≠ 0 ∧ out.2.1.length = width ∧ satisfiesEquations rows out.2.1 out.1 ∧
      ∀ v ∈ out.2.2, v.length = width ∧ satisfiesEquations rows v 0 := by
  let done := forwardEliminate width rows
  let base := backSubstitute [] done.1
  let homogeneous := homogeneousPivots done.1
  let directions := (freeRelationBasis done.1).map (fun free => (backSubstitute free homogeneous).2)
  change (if residualConsistent done.2 then some (base.1, base.2, directions) else none) = some out at h
  split at h
  · rename_i hc
    have he := Option.some.inj h
    subst out
    have hbase : solveRelationSystem width rows [] = some base := by
      change (if residualConsistent done.2 then some base else none) = some base
      rw [if_pos hc]
    obtain ⟨hn, hlen, hvalid⟩ := solveRelationSystem_sound hbase
    refine ⟨hn, hlen, hvalid, ?_⟩
    intro v hv
    obtain ⟨free, _, rfl⟩ := List.mem_map.mp hv
    let w := backSubstitute free homogeneous
    obtain ⟨hl, hs⟩ := backSubstitute_spec free homogeneous
    have hw : w.2.length = width := hl.trans ((homogeneousPivots_length _).trans (forwardEliminate_length _ _))
    have hp : pivotsSatisfied 0 done.1 w.2 := (homogeneousPivots_satisfied _ _ _).mp hs
    have hwhole := forwardEliminate_iff width rows w.2 0 (by rw [hw] <;> exact Nat.le_refl _)
    dsimp only at hwhole
    refine ⟨hw, hwhole.mpr ⟨hp, ?_⟩⟩
    rw [List.drop_eq_nil_of_le (by rw [hw] <;> exact Nat.le_refl _)]
    intro row _
    obtain ⟨coeffs, rhs⟩ := row
    cases coeffs <;> simp [equationDefect, relationDot]
  · cases h

theorem buildAffineRelationFamily_complete {width : Nat} {rows : List RelationEquation} {nums : List Int}
    {scale : Int} (hn : scale ≠ 0) (hw : nums.length = width) (hs : satisfiesEquations rows nums scale) :
    ∃ out, buildAffineRelationFamily width rows = some out := by
  obtain ⟨base, h⟩ := solveRelationSystem_complete [] hn hw hs
  by_cases hc : residualConsistent (forwardEliminate width rows).2 = true
  · simp [buildAffineRelationFamily, hc]
  · simp [solveRelationSystem, hc] at h

theorem relationDot_comm (xs ys : List Int) : relationDot xs ys = relationDot ys xs := by
  induction xs generalizing ys with
  | nil => cases ys <;> rfl
  | cons x rest ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [relationDot, ih ys, Int.mul_comm x y]

theorem relationDot_magnitude (coeffs xs : List Int) (A X : Nat)
    (hc : ∀ c ∈ coeffs, c.natAbs ≤ A) (hx : ∀ x ∈ xs, x.natAbs ≤ X) :
    (relationDot coeffs xs).natAbs ≤ (A * X) * coeffs.length := by
  induction coeffs generalizing xs with
  | nil => cases xs <;> simp [relationDot]
  | cons c rest ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons x xs =>
      have hh := ih xs (fun a ha => hc a (by simp [ha])) (fun y hy => hx y (by simp [hy]))
      have hp := Nat.mul_le_mul (hc c (by simp)) (hx x (by simp))
      change (c * x + relationDot rest xs).natAbs ≤ _
      rw [List.length_cons, Nat.mul_succ]
      have h := Int.natAbs_add_le (c * x) (relationDot rest xs)
      rw [Int.natAbs_mul] at h
      exact Nat.le_trans h (by rw [Nat.add_comm]; exact Nat.add_le_add hh hp)

theorem relationDot_cross_right (a b : Int) (coeffs xs ys : List Int) :
    relationDot coeffs (crossCoefficients a b xs ys) = a * relationDot coeffs xs - b * relationDot coeffs ys := by
  rw [relationDot_comm coeffs, relationDot_cross, relationDot_comm xs, relationDot_comm ys]

/-- Use the basis order for the coefficients of a direction combination. -/
def combineRelationDirections (width : Nat) : List Int → List (List Int) → List Int
  | a :: params, v :: dirs => crossCoefficients a (-1) v (combineRelationDirections width params dirs)
  | _, _ => List.replicate width 0

private theorem relationDot_replicate_zero (coeffs : List Int) (width : Nat) :
    relationDot coeffs (List.replicate width 0) = 0 := by
  induction coeffs generalizing width with
  | nil => cases width <;> rfl
  | cons c rest ih =>
    cases width with
    | zero => rfl
    | succ n => simp [List.replicate_succ, relationDot, ih]

theorem relationDot_combineDirections (width : Nat) (coeffs params : List Int) (dirs : List (List Int)) :
    relationDot coeffs (combineRelationDirections width params dirs) =
      relationDot (dirs.map (relationDot coeffs)) params := by
  induction dirs generalizing params with
  | nil => cases params <;> exact relationDot_replicate_zero _ _
  | cons v rest ih =>
    cases params with
    | nil => simpa [combineRelationDirections, relationDot] using relationDot_replicate_zero coeffs width
    | cons a params =>
      simp only [combineRelationDirections, relationDot_cross_right, Int.neg_mul, Int.one_mul, Int.sub_neg,
        ih params, List.map_cons, relationDot]
      rw [Int.mul_comm a]

def applyAffineFamily (fam : AffineRelationFamily) (params : ScaledRelationPoint) : ScaledRelationPoint :=
  (fam.1 * params.1,
    crossCoefficients params.1 (-1) fam.2.1 (combineRelationDirections fam.2.1.length params.2 fam.2.2))

/-- Evaluate one rounded logarithmic equation on the affine base and each
direction. The right-hand side is adjusted for the shared scale. -/
def restrictRelationEquation (fam : AffineRelationFamily) (row : RelationEquation) : RelationEquation :=
  (fam.2.2.map (relationDot row.1), row.2 * fam.1 - relationDot row.1 fam.2.1)

theorem equationDefect_applyAffineFamily (fam : AffineRelationFamily) (row : RelationEquation)
    (params : ScaledRelationPoint) :
    equationDefect row (applyAffineFamily fam params).2 (applyAffineFamily fam params).1 =
      equationDefect (restrictRelationEquation fam row) params.2 params.1 := by
  simp only [applyAffineFamily, equationDefect, restrictRelationEquation, relationDot_cross_right,
    relationDot_combineDirections, Int.neg_mul, Int.one_mul, Int.sub_neg, Int.sub_mul, Int.mul_assoc]
  rw [Int.mul_comm params.1]
  omega

theorem satisfiesEquations_applyAffineFamily (fam : AffineRelationFamily) (rows : List RelationEquation)
    (params : ScaledRelationPoint) :
    satisfiesEquations rows (applyAffineFamily fam params).2 (applyAffineFamily fam params).1 ↔
      satisfiesEquations (rows.map (restrictRelationEquation fam)) params.2 params.1 := by
  constructor
  · intro hall row hrow
    obtain ⟨original, hm, rfl⟩ := List.mem_map.mp hrow
    rw [← equationDefect_applyAffineFamily]
    exact hall original hm
  · intro hall row hrow
    rw [equationDefect_applyAffineFamily]
    exact hall _ (List.mem_map.mpr ⟨row, hrow, rfl⟩)

private theorem crossCoefficients_length (a b : Int) (xs ys : List Int) :
    (crossCoefficients a b xs ys).length = max xs.length ys.length := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [crossCoefficients]
  | cons x rest ih =>
    cases ys with
    | nil => simp [crossCoefficients]
    | cons y ys =>
      simp only [crossCoefficients, List.length_cons, ih]
      omega

private theorem combineRelationDirections_width (width : Nat) (params : List Int) (dirs : List (List Int))
    (h : ∀ v ∈ dirs, v.length = width) : (combineRelationDirections width params dirs).length = width := by
  induction dirs generalizing params with
  | nil => cases params <;> simp [combineRelationDirections]
  | cons v rest ih =>
    cases params with
    | nil => simp [combineRelationDirections]
    | cons a params =>
      simp only [combineRelationDirections, crossCoefficients_length]
      rw [h v (by simp), ih params (fun w hw => h w (by simp [hw])), Nat.max_self]

theorem applyAffineFamily_width (fam : AffineRelationFamily) (params : ScaledRelationPoint)
    (h : ∀ v ∈ fam.2.2, v.length = fam.2.1.length) : (applyAffineFamily fam params).2.length = fam.2.1.length := by
  have hw := combineRelationDirections_width fam.2.1.length params.2 fam.2.2 h
  simp only [applyAffineFamily, crossCoefficients_length]
  rw [hw, Nat.max_self]

private theorem relationDot_map_zero {α : Type} (f : α → Int) (xs : List α) (args : List Int)
    (h : ∀ x ∈ xs, f x = 0) : relationDot (xs.map f) args = 0 := by
  induction xs generalizing args with
  | nil => cases args <;> rfl
  | cons a rest ih =>
    cases args with
    | nil => rfl
    | cons b bs =>
      have ha := h a (by simp)
      have hb := ih bs (fun x hx => h x (by simp [hx]))
      simp [relationDot, ha, hb]

private theorem applyBuiltAffineFamily_valid {width : Nat} {rows : List RelationEquation}
    {fam : AffineRelationFamily} (h : buildAffineRelationFamily width rows = some fam) (params : ScaledRelationPoint) :
    let out := applyAffineFamily fam params
    out.2.length = width ∧ satisfiesEquations rows out.2 out.1 := by
  obtain ⟨_, hwidth, hbase, hdirs⟩ := buildAffineRelationFamily_sound h
  have hlen := applyAffineFamily_width fam params (fun v hv => (hdirs v hv).1.trans hwidth.symm)
  refine ⟨hlen.trans hwidth, ?_⟩
  apply (satisfiesEquations_applyAffineFamily fam rows params).mpr
  intro observed hobs
  obtain ⟨row, hr, rfl⟩ := List.mem_map.mp hobs
  have hzero : relationDot (fam.2.2.map (relationDot row.1)) params.2 = 0 := by
    apply relationDot_map_zero
    intro v hm
    have hh := (hdirs v hm).2 row hr
    simpa [equationDefect] using hh
  have hb : relationDot row.1 fam.2.1 = row.2 * fam.1 := Int.sub_eq_zero.mp (hbase row hr)
  simp [restrictRelationEquation, equationDefect, hzero, hb]

theorem applyBuiltAffineFamily_sound {width : Nat} {rows : List RelationEquation} {fam : AffineRelationFamily}
    (h : buildAffineRelationFamily width rows = some fam) (params : ScaledRelationPoint) (hp : params.1 ≠ 0) :
    let out := applyAffineFamily fam params
    out.1 ≠ 0 ∧ out.2.length = width ∧ satisfiesEquations rows out.2 out.1 := by
  exact ⟨fun hz => (Int.mul_eq_zero.mp hz).elim (buildAffineRelationFamily_sound h).1 hp,
    applyBuiltAffineFamily_valid h params⟩

/-- Read the coordinates that are not determined by pivot equations. -/
def relationFreeCoordinates : RelationPivots → List Int → List Int
  | [], _ => []
  | pivot :: rest, xs =>
    let tail := relationFreeCoordinates rest (xs.drop 1)
    pivot.elim (xs.headD 0 :: tail) (fun _ => tail)

theorem relationFreeCoordinates_length (pivots : RelationPivots) (xs : List Int) :
    (relationFreeCoordinates pivots xs).length = (freeRelationBasis pivots).length := by
  induction pivots generalizing xs with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [relationFreeCoordinates, freeRelationBasis, ih]

private theorem list_mem_prefix_zero {xs : List (List Int)} {v : List Int}
    (h : v ∈ xs.map (0 :: ·)) : ∃ w ∈ xs, v = 0 :: w := by
  obtain ⟨w, hw, he⟩ := List.mem_map.mp h
  exact ⟨w, hw, he.symm⟩

theorem freeRelationBasis_width (pivots : RelationPivots) :
    ∀ v ∈ freeRelationBasis pivots, v.length = pivots.length := by
  induction pivots with
  | nil => simp [freeRelationBasis]
  | cons p ps ih =>
    intro v hv
    have htail (hm : v ∈ (freeRelationBasis ps).map (0 :: ·)) : v.length = ps.length + 1 := by
      obtain ⟨w, hw, rfl⟩ := list_mem_prefix_zero hm
      simp [ih w hw]
    cases p with
    | some row => exact htail hv
    | none =>
      change v ∈ (1 :: List.replicate ps.length 0) :: (freeRelationBasis ps).map (0 :: ·) at hv
      rcases List.mem_cons.mp hv with rfl | hm
      · simp
      · exact htail hm

private theorem relationFreeCoordinates_zero (pivots : RelationPivots) (n : Nat) :
    relationFreeCoordinates pivots (List.replicate n 0) = List.replicate (freeRelationBasis pivots).length 0 := by
  induction pivots generalizing n with
  | nil => rfl
  | cons p ps ih =>
    cases p <;> cases n <;> simp [relationFreeCoordinates, freeRelationBasis, List.replicate_succ, ih] <;> exact ih 0

private theorem relationFreeCoordinates_cross (pivots : RelationPivots) (a b : Int) (xs ys : List Int)
    (hx : xs.length = pivots.length) (hy : ys.length = pivots.length) :
    relationFreeCoordinates pivots (crossCoefficients a b xs ys) =
      crossCoefficients a b (relationFreeCoordinates pivots xs) (relationFreeCoordinates pivots ys) := by
  induction pivots generalizing xs ys with
  | nil => rfl
  | cons p ps ih =>
    cases xs with
    | nil => simp at hx
    | cons x xs =>
      cases ys with
      | nil => simp at hy
      | cons y ys =>
        have h := ih xs ys (by simpa using hx) (by simpa using hy)
        cases p with
        | none =>
          change (a * x - b * y) :: relationFreeCoordinates ps (crossCoefficients a b xs ys) = _
          rw [h]
          rfl
        | some row => exact h

private theorem relationFreeCoordinates_combine (pivots : RelationPivots) (args : List Int) (dirs : List (List Int))
    (hwidth : ∀ v ∈ dirs, v.length = pivots.length) :
    relationFreeCoordinates pivots (combineRelationDirections pivots.length args dirs) =
      combineRelationDirections (freeRelationBasis pivots).length args (dirs.map (relationFreeCoordinates pivots)) := by
  induction dirs generalizing args with
  | nil => cases args <;> exact relationFreeCoordinates_zero _ _
  | cons v rest ih =>
    cases args with
    | nil => exact relationFreeCoordinates_zero _ _
    | cons a args =>
      have htail (w : List Int) (hm : w ∈ rest) : w.length = pivots.length := hwidth w (by simp [hm])
      simp only [List.map_cons, combineRelationDirections]
      rw [relationFreeCoordinates_cross _ _ _ _ _ (hwidth v (by simp)) (combineRelationDirections_width _ _ _ htail),
        ih args htail]

private def scaledCoordinateBasis (scale : Int) : Nat → List (List Int)
  | 0 => []
  | d + 1 => (scale :: List.replicate d 0) :: (scaledCoordinateBasis scale d).map (0 :: ·)

private theorem freeRelationBasis_projects (pivots : RelationPivots) (scale : Int) :
    (freeRelationBasis pivots).map (fun v => (relationFreeCoordinates pivots v).map (scale * ·)) =
      scaledCoordinateBasis scale (freeRelationBasis pivots).length := by
  induction pivots with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | none =>
      simp only [freeRelationBasis, Option.elim, List.length_cons, List.length_map, List.map_cons, scaledCoordinateBasis]
      have hh : (relationFreeCoordinates (none :: ps) (1 :: List.replicate ps.length 0)).map (scale * ·) =
          scale :: List.replicate (freeRelationBasis ps).length 0 := by
        change (1 :: relationFreeCoordinates ps (List.replicate ps.length 0)).map (scale * ·) = _
        simp [relationFreeCoordinates_zero]
      rw [hh, ← ih, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro v _
      change scale * 0 :: (relationFreeCoordinates ps v).map (scale * ·) = _
      simp
    | some _ =>
      simp only [freeRelationBasis, Option.elim, List.length_map]
      rw [← ih, List.map_map]
      rfl

private theorem combineRelationDirections_prefix_zero (width : Nat) (args : List Int) (dirs : List (List Int)) :
    combineRelationDirections (width + 1) args (dirs.map (0 :: ·)) = 0 :: combineRelationDirections width args dirs := by
  induction dirs generalizing args with
  | nil => cases args <;> simp [combineRelationDirections, List.replicate_succ]
  | cons v rest ih =>
    cases args with
    | nil => simp [combineRelationDirections, List.replicate_succ]
    | cons a args =>
      simp [combineRelationDirections, ih, crossCoefficients]

private theorem crossCoefficients_zeros (a : Int) (ys : List Int) :
    crossCoefficients a (-1) (List.replicate ys.length 0) ys = ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [crossCoefficients, List.replicate_succ, Int.neg_mul, ih]

private theorem combine_scaledCoordinateBasis (scale : Int) (d : Nat) (args : List Int) (h : args.length = d) :
    combineRelationDirections d args (scaledCoordinateBasis scale d) = args.map (scale * ·) := by
  induction d generalizing args with
  | zero => cases args <;> simp_all [combineRelationDirections, scaledCoordinateBasis]
  | succ d ih =>
    cases args with
    | nil => simp at h
    | cons a args =>
      have hlen : args.length = d := by simpa using h
      simp only [scaledCoordinateBasis, combineRelationDirections, combineRelationDirections_prefix_zero, List.map_cons,
        ih args hlen]
      simp only [crossCoefficients, Int.mul_zero, Int.sub_zero]
      rw [← hlen, ← List.length_map (f := (scale * ·)), crossCoefficients_zeros, Int.mul_comm a]

theorem relationFreeCoordinates_map (pivots : RelationPivots) (xs : List Int) (f : Int → Int) (hzero : f 0 = 0) :
    relationFreeCoordinates pivots (xs.map f) = (relationFreeCoordinates pivots xs).map f := by
  induction pivots generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    cases xs <;> cases p <;> simp [relationFreeCoordinates, ih, hzero] <;> exact ih []

theorem backSubstitute_free (free : List Int) (pivots : RelationPivots) :
    let point := backSubstitute free pivots
    relationFreeCoordinates pivots point.2 = (relationFreeCoordinates pivots free).map (fun a => point.1 * a) := by
  induction pivots generalizing free with
  | nil => rfl
  | cons p ps ih =>
    let tail := backSubstitute (free.drop 1) ps
    let args := relationFreeCoordinates ps (free.drop 1)
    have h : relationFreeCoordinates ps tail.2 = args.map (fun a => tail.1 * a) := ih _
    cases p with
    | none =>
      change free.headD 0 * tail.1 :: relationFreeCoordinates ps tail.2 =
        (free.headD 0 :: args).map (fun a => tail.1 * a)
      rw [h, List.map_cons, Int.mul_comm (free.headD 0)]
    | some row =>
      let a := equationLead row
      change relationFreeCoordinates ps (tail.2.map (fun v => a * v)) = args.map (fun v => (a * tail.1) * v)
      rw [relationFreeCoordinates_map _ _ _ (Int.mul_zero a), h, List.map_map]
      simp only [Int.mul_assoc]
      rfl

private theorem homogeneousPivots_freeCoordinates (pivots : RelationPivots) (xs : List Int) :
    relationFreeCoordinates (homogeneousPivots pivots) xs = relationFreeCoordinates pivots xs := by
  induction pivots generalizing xs with
  | nil => rfl
  | cons p ps ih =>
    have ht := ih (xs.drop 1)
    cases p with
    | none => exact congrArg (xs.headD 0 :: ·) ht
    | some _ => exact ht

theorem buildAffineRelationFamily_directionCount {width : Nat} {rows : List RelationEquation} {fam : AffineRelationFamily}
    (h : buildAffineRelationFamily width rows = some fam) :
    fam.2.2.length = (freeRelationBasis (forwardEliminate width rows).1).length := by
  unfold buildAffineRelationFamily at h
  dsimp only at h
  split at h
  · cases h
    simp only [List.length_map]
  · cases h

theorem buildAffineRelationFamily_directionCount_le {width : Nat} {rows : List RelationEquation}
    {fam : AffineRelationFamily} (h : buildAffineRelationFamily width rows = some fam) :
    fam.2.2.length ≤ width := by
  rw [buildAffineRelationFamily_directionCount h]
  have hb := freeRelationBasis_length_le (forwardEliminate width rows).1
  rw [forwardEliminate_length] at hb
  exact hb

/-- A nonzero lead in the first equation gives at least one pivot. -/
theorem buildAffineRelationFamily_directionCount_lt_of_lead {width : Nat} {row : RelationEquation}
    {rest : List RelationEquation} {fam : AffineRelationFamily}
    (hw : 0 < width) (hrow : equationLead row ≠ 0)
    (h : buildAffineRelationFamily width (row :: rest) = some fam) :
    fam.2.2.length < width := by
  cases width with
  | zero => omega
  | succ w =>
    rw [buildAffineRelationFamily_directionCount h]
    let next := eliminateRelationColumn (row :: rest)
    have hp : next.1 = some row := by
      simp [next, eliminateRelationColumn, pickRelationPivot, hrow]
    let ps := (forwardEliminate w next.2).1
    have hps : ps.length = w := forwardEliminate_length w next.2
    change (freeRelationBasis (next.1 :: ps)).length < w + 1
    rw [hp]
    simp only [freeRelationBasis, Option.elim, List.length_map]
    have hle := freeRelationBasis_length_le ps
    rw [hps] at hle
    exact Nat.lt_succ_of_le hle

theorem applyBuiltAffineFamily_freeCoordinates {width : Nat} {rows : List RelationEquation} {fam : AffineRelationFamily}
    (h : buildAffineRelationFamily width rows = some fam) (params : ScaledRelationPoint)
    (hp : params.2.length = fam.2.2.length) :
    relationFreeCoordinates (forwardEliminate width rows).1 (applyAffineFamily fam params).2 =
      params.2.map (fam.1 * ·) := by
  let pivots := (forwardEliminate width rows).1
  let homogeneous := homogeneousPivots pivots
  let base := backSubstitute [] pivots
  let dirs := (freeRelationBasis pivots).map fun free => (backSubstitute free homogeneous).2
  let d := (freeRelationBasis pivots).length
  change (if residualConsistent (forwardEliminate width rows).2 then some (base.1, base.2, dirs) else none) = some fam at h
  split at h
  · cases h
    have hlen : base.2.length = pivots.length := (backSubstitute_spec [] pivots).1
    have hw : ∀ v ∈ dirs, v.length = pivots.length := by
      intro v hv
      obtain ⟨free, _, rfl⟩ := List.mem_map.mp hv
      exact (backSubstitute_spec free homogeneous).1.trans (homogeneousPivots_length pivots)
    have hp' : params.2.length = d := hp.trans (by simp only [dirs, d, List.length_map])
    have hbase : relationFreeCoordinates pivots base.2 = List.replicate d 0 := by
      have hb := backSubstitute_free [] pivots
      change relationFreeCoordinates pivots base.2 = (relationFreeCoordinates pivots []).map (base.1 * ·) at hb
      have hz : relationFreeCoordinates pivots [] = List.replicate d 0 := relationFreeCoordinates_zero pivots 0
      simpa only [hz, List.map_replicate, Int.mul_zero] using hb
    have hd : dirs.map (relationFreeCoordinates pivots) = scaledCoordinateBasis base.1 d := by
      rw [← freeRelationBasis_projects pivots base.1]
      simp only [dirs, List.map_map, Function.comp_apply]
      apply List.map_congr_left
      intro free _
      have hb := backSubstitute_free free homogeneous
      dsimp only [homogeneous] at hb
      change relationFreeCoordinates (homogeneousPivots pivots) (backSubstitute free (homogeneousPivots pivots)).2 =
        (relationFreeCoordinates (homogeneousPivots pivots) free).map
          ((backSubstitute free (homogeneousPivots pivots)).1 * ·) at hb
      rw [homogeneousPivots_freeCoordinates, homogeneousPivots_freeCoordinates, backSubstitute_shared_scale free [] pivots] at hb
      exact hb
    change relationFreeCoordinates pivots
      (crossCoefficients params.1 (-1) base.2 (combineRelationDirections base.2.length params.2 dirs)) = params.2.map (base.1 * ·)
    rw [hlen, relationFreeCoordinates_cross _ _ _ _ _ hlen (combineRelationDirections_width _ _ _ hw),
      relationFreeCoordinates_combine _ _ _ hw, hbase, hd, combine_scaledCoordinateBasis base.1 _ _ hp']
    rw [← hp', ← List.length_map (f := (base.1 * ·)), crossCoefficients_zeros]
  · cases h

theorem pivotsSatisfied_eq_of_freeCoordinates {pivots : RelationPivots} {xs ys : List Int} {scale : Int}
    (hpn : ∀ row, some row ∈ pivots → equationLead row ≠ 0)
    (hlx : xs.length = pivots.length) (hly : ys.length = pivots.length)
    (hx : pivotsSatisfied scale pivots xs) (hy : pivotsSatisfied scale pivots ys)
    (hf : relationFreeCoordinates pivots xs = relationFreeCoordinates pivots ys) : xs = ys := by
  induction pivots generalizing xs ys with
  | nil =>
    cases xs with
    | nil => cases ys <;> simp_all
    | cons x rest => simp at hlx
  | cons p ps ih =>
    cases xs with
    | nil => simp at hlx
    | cons x xs =>
      cases ys with
      | nil => simp at hly
      | cons y ys =>
        have hn (row : RelationEquation) (hr : some row ∈ ps) : equationLead row ≠ 0 :=
          hpn row (List.mem_cons.mpr (Or.inr hr))
        have hxl : xs.length = ps.length := by simpa using hlx
        have hyl : ys.length = ps.length := by simpa using hly
        have sameTail := ih hn hxl hyl hx.2 hy.2
        cases p with
        | none =>
          change x :: relationFreeCoordinates ps xs = y :: relationFreeCoordinates ps ys at hf
          cases List.cons.inj hf with
          | intro ha hrest => rw [ha, sameTail hrest]
        | some row =>
          change relationFreeCoordinates ps xs = relationFreeCoordinates ps ys at hf
          have hs := sameTail hf
          subst ys
          have h₁ : equationDefect row (x :: xs) scale = 0 := hx.1
          have h₂ : equationDefect row (y :: xs) scale = 0 := hy.1
          rw [equationDefect_cons] at h₁ h₂
          have hmul : equationLead row * (x - y) = 0 := by
            rw [Int.mul_sub]
            omega
          have hd := (Int.mul_eq_zero.mp hmul).resolve_left (hpn row (List.mem_cons.mpr (Or.inl rfl)))
          rw [Int.sub_eq_zero.mp hd]

private theorem buildAffineRelationFamily_represents {width : Nat} {rows : List RelationEquation}
    {fam : AffineRelationFamily}
    (h : buildAffineRelationFamily width rows = some fam) (point : ScaledRelationPoint)
    (hw : point.2.length = width) (hs : satisfiesEquations rows point.2 point.1) :
    ∃ params : ScaledRelationPoint, params.1 = point.1 ∧ params.2.length = fam.2.2.length ∧
      applyAffineFamily fam params = (fam.1 * point.1, point.2.map (fam.1 * ·)) := by
  let pivots := (forwardEliminate width rows).1
  let params : ScaledRelationPoint := (point.1, relationFreeCoordinates pivots point.2)
  let out := applyAffineFamily fam params
  have hpl : params.2.length = fam.2.2.length :=
    (relationFreeCoordinates_length pivots point.2).trans (buildAffineRelationFamily_directionCount h).symm
  refine ⟨params, rfl, hpl, Prod.ext rfl ?_⟩
  change out.2 = point.2.map (fam.1 * ·)
  obtain ⟨hlen, hok⟩ := applyBuiltAffineFamily_valid h params
  have hp := (forwardEliminate_iff width rows point.2 point.1 (by rw [hw] <;> exact Nat.le_refl _)).mp hs
  have hr := (forwardEliminate_iff width rows out.2 out.1 (by rw [hlen] <;> exact Nat.le_refl _)).mp hok
  have hwidth : pivots.length = width := forwardEliminate_length width rows
  apply pivotsSatisfied_eq_of_freeCoordinates (pivots := pivots) (scale := out.1)
    (fun _ hm => forwardEliminate_nonzero hm) (hlen.trans hwidth.symm)
    (by simpa only [List.length_map, hw] using hwidth.symm) hr.1 (pivotsSatisfied_scale hp.1 fam.1)
  have hproj := applyBuiltAffineFamily_freeCoordinates h params hpl
  rw [relationFreeCoordinates_map _ _ _ (Int.mul_zero _)]
  exact hproj

/-- Every finite solution is represented by its free coordinates. -/
theorem buildAffineRelationFamily_spans {width : Nat} {rows : List RelationEquation} {fam : AffineRelationFamily}
    (h : buildAffineRelationFamily width rows = some fam) (point : ScaledRelationPoint)
    (_hn : point.1 ≠ 0) (hw : point.2.length = width) (hs : satisfiesEquations rows point.2 point.1) :
    ∃ params : ScaledRelationPoint, params.1 = point.1 ∧ params.2.length = fam.2.2.length ∧
      applyAffineFamily fam params = (fam.1 * point.1, point.2.map (fam.1 * ·)) :=
  buildAffineRelationFamily_represents h point hw hs

private theorem crossCoefficients_zero_left (xs ys : List Int) (hlen : xs.length ≤ ys.length) :
    crossCoefficients 0 (-1) xs ys = ys := by
  induction xs generalizing ys with
  | nil => simp [crossCoefficients]
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hs : xs.length ≤ ys.length := by simpa using hlen
      simp [crossCoefficients, ih ys hs]

/-- Every integer vector in the finite kernel is a linear combination of
the actual direction numerators after multiplication by their common scale. -/
theorem buildAffineRelationFamily_homogeneous {width : Nat} {rows : List RelationEquation}
    {fam : AffineRelationFamily} (h : buildAffineRelationFamily width rows = some fam)
    (z : List Int) (hw : z.length = width) (hz : satisfiesEquations rows z 0) :
    ∃ args : List Int, args.length = fam.2.2.length ∧
      combineRelationDirections width args fam.2.2 = z.map (fam.1 * ·) := by
  obtain ⟨params, hzero, hlen, heq⟩ := buildAffineRelationFamily_represents h (0, z) hw hz
  obtain ⟨_, hbase, _, hdirs⟩ := buildAffineRelationFamily_sound h
  have hd : (combineRelationDirections width params.2 fam.2.2).length = width :=
    combineRelationDirections_width width params.2 fam.2.2 (fun v hv => (hdirs v hv).1)
  have hnums := congrArg Prod.snd heq
  change crossCoefficients params.1 (-1) fam.2.1
    (combineRelationDirections fam.2.1.length params.2 fam.2.2) = z.map (fam.1 * ·) at hnums
  have hwidth : fam.2.1.length ≤ (combineRelationDirections width params.2 fam.2.2).length := by
    rw [hbase, hd] <;> exact Nat.le_refl _
  rw [hzero, hbase, crossCoefficients_zero_left _ _ hwidth] at hnums
  exact ⟨params.2, hlen, hnums⟩

def solveRestrictedRelation (fam : AffineRelationFamily) (rows : List RelationEquation) (free : List Int) :
    Option ScaledRelationPoint :=
  (solveRelationSystem fam.2.2.length (rows.map (restrictRelationEquation fam)) free).map (applyAffineFamily fam)

theorem solveRestrictedRelation_sound {width : Nat} {finiteRows rows : List RelationEquation}
    {fam : AffineRelationFamily} {free : List Int} {out : ScaledRelationPoint}
    (hf : buildAffineRelationFamily width finiteRows = some fam)
    (h : solveRestrictedRelation fam rows free = some out) :
    out.1 ≠ 0 ∧ out.2.length = width ∧ satisfiesEquations finiteRows out.2 out.1 ∧ satisfiesEquations rows out.2 out.1 := by
  cases hs : solveRelationSystem fam.2.2.length (rows.map (restrictRelationEquation fam)) free with
  | none => simp [solveRestrictedRelation, hs] at h
  | some params =>
    have he : applyAffineFamily fam params = out := by simpa [solveRestrictedRelation, hs] using h
    subst out
    obtain ⟨hp, _, hrestricted⟩ := solveRelationSystem_sound hs
    obtain ⟨hn, hlen, hfinite⟩ := applyBuiltAffineFamily_sound hf params hp
    exact ⟨hn, hlen, hfinite, (satisfiesEquations_applyAffineFamily fam rows params).mpr hrestricted⟩

theorem solveRestrictedRelation_complete {width : Nat} {finiteRows rows : List RelationEquation}
    {fam : AffineRelationFamily} (hf : buildAffineRelationFamily width finiteRows = some fam)
    (free : List Int) (point : ScaledRelationPoint) (hn : point.1 ≠ 0) (hw : point.2.length = width)
    (hfinite : satisfiesEquations finiteRows point.2 point.1) (hlog : satisfiesEquations rows point.2 point.1) :
    ∃ out, solveRestrictedRelation fam rows free = some out := by
  obtain ⟨params, hp, hlen, hpoint⟩ := buildAffineRelationFamily_spans hf point hn hw hfinite
  have hscaled : satisfiesEquations rows (applyAffineFamily fam params).2 (applyAffineFamily fam params).1 := by
    rw [hpoint]
    exact satisfiesEquations_scale hlog fam.1
  have hrestricted := (satisfiesEquations_applyAffineFamily fam rows params).mp hscaled
  obtain ⟨found, hs⟩ := solveRelationSystem_complete free (fun hh => hn (hp.symm.trans hh)) hlen hrestricted
  exact ⟨applyAffineFamily fam found, by simp [solveRestrictedRelation, hs]⟩

/-- Run the same exact affine elimination using one unary slot per column. -/
def buildAffineRelationFamilySlots (slots : List Bool) (rows : List RelationEquation) :
    Option AffineRelationFamily :=
  let done := forwardEliminateSlots slots rows
  if residualConsistent done.2 then
    let part := backSubstitute [] done.1
    let neutral := homogeneousPivots done.1
    let directions := (freeRelationBasis done.1).map (fun free => (backSubstitute free neutral).2)
    some (part.1, part.2, directions)
  else none

theorem buildAffineRelationFamilySlots_eq (slots : List Bool) (rows : List RelationEquation)
    (h : ∀ row ∈ rows, row.1.length = slots.length) :
    buildAffineRelationFamilySlots slots rows = buildAffineRelationFamily slots.length rows := by
  simp only [buildAffineRelationFamilySlots, buildAffineRelationFamily, forwardEliminateSlots_rectangular slots rows h]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
