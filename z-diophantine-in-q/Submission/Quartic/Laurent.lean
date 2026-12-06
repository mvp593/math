/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.Expansion

namespace Quartic

abbrev LKey := List (Fin 257) × Int × Int
abbrev Laurent := List (LKey × Int)

def lMul (a b : LKey) : LKey := (sortVars (a.1 ++ b.1), a.2.1 + b.2.1, a.2.2 + b.2.2)

def lLE (a b : LKey) : Bool :=
  if a.2.1 != b.2.1 then a.2.1 < b.2.1
  else if a.2.2 != b.2.2 then a.2.2 < b.2.2
  else decide (a.1 ≤ b.1)

def lKeyEval (c w : ℚ) (y : Fin 257 → ℚ) (a : LKey) : ℚ :=
  c ^ a.2.1 * w ^ a.2.2 * (a.1.map y).prod

def lEval (c w : ℚ) (y : Fin 257 → ℚ) (a : Laurent) : ℚ :=
  Sparse.eval (Int.castRingHom ℚ) (lKeyEval c w y) a

private theorem lEval_mul (c w : ℚ) (hc : c ≠ 0) (hw : w ≠ 0) (y : Fin 257 → ℚ)
    (a b : Laurent) : lEval c w y (Sparse.mul lMul a b) = lEval c w y a * lEval c w y b := by
  apply Sparse.eval_mul
  intro a b
  have hp := ((sortVars_perm (a.1 ++ b.1)).map y).prod_eq
  simp only [lKeyEval, lMul, hp, zpow_add₀ hc, zpow_add₀ hw,
    List.map_append, List.prod_append]
  ac_rfl

/-- Interpret a polynomial after assigning a Laurent expression to every coordinate.
    The coefficient parameter is assigned to `C`, not to a witness coordinate. -/
def substitute {n : Nat} (vars : Fin n → Laurent) (r : Raw n) : Laurent :=
  r.flatMap fun ((m, p), a) =>
    m.foldr (fun i t => Sparse.mul lMul (vars i) t) [(([], p, 0), a)]

theorem lEval_substitute {n : Nat} (c w : ℚ) (hc : c ≠ 0) (hw : w ≠ 0)
    (y : Fin 257 → ℚ) (vars : Fin n → Laurent) (r : Raw n) :
    lEval c w y (substitute vars r) = tableEval c (fun i => lEval c w y (vars i)) r := by
  have one (m : List (Fin n)) (p : Nat) (a : Int) :
      lEval c w y (m.foldr (fun i t => Sparse.mul lMul (vars i) t) [(([], p, 0), a)]) =
        (a : ℚ) * c ^ p * (m.map fun i => lEval c w y (vars i)).prod := by
    induction m with
    | nil => simp [lEval, lKeyEval]
    | cons i m ih =>
      simp only [List.foldr_cons, lEval_mul c w hc hw, ih, List.map_cons, List.prod_cons]
      ac_rfl
  induction r with
  | nil => rfl
  | cons t r ih =>
    rcases t with ⟨⟨m,p⟩,a⟩
    simp only [substitute, List.flatMap_cons, lEval, Sparse.eval_append] at ih ⊢
    rw [ih]
    change lEval c w y (m.foldr (fun i t => Sparse.mul lMul (vars i) t) [(([], p, 0), a)]) + _ = _
    rw [one]
    simp [keyEval, tableEval, mul_assoc, lEval]

/-- Compaction map on retained slots; the arbitrary value at slot 157 is not used. -/
def compact (i : Fin 258) : Fin 257 :=
  if h : i.val < 156 then ⟨i.val, by omega⟩
  else if h' : 156 < i.val then ⟨i.val - 1, by omega⟩ else 0

def expandSlot (i : Fin 257) : Fin 258 :=
  if i.val < 156 then ⟨i.val, by omega⟩ else ⟨i.val + 1, by omega⟩

private theorem compact_expandSlot (i : Fin 257) : compact (expandSlot i) = i := by
  apply Fin.ext
  simp only [expandSlot, compact]
  split <;> rename_i h
  · simp [h]
  · have h₁ : ¬i.val + 1 < 156 := by omega
    have h₂ : 156 < i.val + 1 := by omega
    simp [h₁, h₂]

private theorem expandSlot_compact (i : Fin 258) (hi : i ≠ 156) : expandSlot (compact i) = i := by
  apply Fin.ext
  have hi' : i.val ≠ 156 := by intro h; exact hi (Fin.ext h)
  simp only [compact, expandSlot]
  split <;> rename_i h
  · simp [h]
  · have h₁ : 156 < i.val := by omega
    have h₂ : ¬i.val - 1 < 156 := by omega
    simp [h₁, h₂]
    omega

def centeredVar (i : Fin 258) : Laurent :=
  if i = 154 then [(([], 0, -1), 1)]
  else if i = 155 then [(([], 0, 1), 1)]
  else if i = 156 then [(([], 0, 2), 1)]
  else [(([compact i], cWeight (compact i), wWeight i), 1)]

/-- v45 TeX, equations (1)–(3), with zero-based indices. -/
def oldVar (i : Fin 258) : Laurent :=
  if i = 115 then centeredVar 115 ++ centeredVar 154
  else if i = 137 then centeredVar 137 ++
    Sparse.mul lMul [(([], 0, 0), 2)] (centeredVar 115) ++ centeredVar 154
  else if i = 138 then centeredVar 138 ++ centeredVar 116
  else centeredVar i

def finalVar (i : Fin 257) : Laurent :=
  if i = 154 then [(([], 0, -1), 1)]
  else if i = 155 then [(([], 0, 1), 1)]
  else [(([i], 0, 0), 1)]

def reconstruct (c : ℚ) (y : Fin 257 → ℚ) (i : Fin 258) : ℚ :=
  lEval c (y 155) y (oldVar i)

def uncenter (x : Fin 258 → ℚ) (i : Fin 258) : ℚ :=
  if i = 115 then x 115 - x 154
  else if i = 137 then x 137 - 2 * x 115 + x 154
  else if i = 138 then x 138 - x 116
  else x i

def project (c : ℚ) (x : Fin 258 → ℚ) (j : Fin 257) : ℚ :=
  uncenter x (expandSlot j) / (c ^ cWeight j * (x 155) ^ wWeight (expandSlot j))

theorem project_input (c : ℚ) (x : Fin 258 → ℚ) :
    project c x input = x 0 := by
  have hc : cWeight (0 : Fin 257) = 0 := rfl
  have hw : wWeight (0 : Fin 258) = 0 := rfl
  simp [project, uncenter, expandSlot, input, hc, hw]

theorem reconstruct_input (c : ℚ) (y : Fin 257 → ℚ) :
    reconstruct c y 0 = y 0 := by
  have hcompact : compact (0 : Fin 258) = (0 : Fin 257) := rfl
  have hc : cWeight (0 : Fin 257) = 0 := rfl
  have hw : wWeight (0 : Fin 258) = 0 := rfl
  simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval,
    hcompact, hc, hw]

private theorem evalLaurentVar (c w : ℚ) (y : Fin 257 → ℚ) (i : Fin 257)
    (a b : Int) :
    lEval c w y [(([i], a, b), 1)] = c ^ a * w ^ b * y i := by
  simp [lEval, lKeyEval, Sparse.eval]

private theorem reconstruct_regular (c : ℚ) (y : Fin 257 → ℚ) (i : Fin 258)
    (h154 : i ≠ 154) (h155 : i ≠ 155) (h156 : i ≠ 156)
    (h115 : i ≠ 115) (h137 : i ≠ 137) (h138 : i ≠ 138) :
    reconstruct c y i =
      c ^ cWeight (compact i) * (y 155) ^ wWeight i * y (compact i) := by
  simp [reconstruct, oldVar, centeredVar, h154, h155, h156, h115, h137, h138,
    lEval, lKeyEval, Sparse.eval]

private theorem project_reconstruct_regular (c : ℚ) (hc : c ≠ 0)
    (y : Fin 257 → ℚ) (hunit : y 154 * y 155 = 1) (j : Fin 257)
    (hj154 : j ≠ 154) (hj155 : j ≠ 155) (hj115 : j ≠ 115)
    (hj137 : j ≠ 137) (hj138 : j ≠ 138) : project c (reconstruct c y) j = y j := by
  have hw : y 155 ≠ 0 := by intro hz; simp [hz] at hunit
  let i := expandSlot j
  have hi154 : i ≠ 154 := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hlt : j.val < 156
    · simp [i, expandSlot, hlt] at hv
      apply hj154
      apply Fin.ext
      omega
    · simp [i, expandSlot, hlt] at hv
      omega
  have hi155 : i ≠ 155 := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hlt : j.val < 156
    · simp [i, expandSlot, hlt] at hv
      apply hj155
      apply Fin.ext
      omega
    · simp [i, expandSlot, hlt] at hv
      omega
  have hi156 : i ≠ 156 := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hlt : j.val < 156
    · simp [i, expandSlot, hlt] at hv
      omega
    · simp [i, expandSlot, hlt] at hv
      omega
  have hi115 : i ≠ 115 := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hlt : j.val < 156
    · simp [i, expandSlot, hlt] at hv
      apply hj115
      apply Fin.ext
      omega
    · simp [i, expandSlot, hlt] at hv
      omega
  have hi137 : i ≠ 137 := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hlt : j.val < 156
    · simp [i, expandSlot, hlt] at hv
      apply hj137
      apply Fin.ext
      omega
    · simp [i, expandSlot, hlt] at hv
      omega
  have hi138 : i ≠ 138 := by
    intro h
    have hv := congrArg Fin.val h
    by_cases hlt : j.val < 156
    · simp [i, expandSlot, hlt] at hv
      apply hj138
      apply Fin.ext
      omega
    · simp [i, expandSlot, hlt] at hv
      omega
  have hreg := reconstruct_regular c y i hi154 hi155 hi156 hi115 hi137 hi138
  have hbase : reconstruct c y 155 = y 155 := by
    simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval]
  have hcomp : compact i = j := by
    dsimp [i]
    exact compact_expandSlot j
  have hunc : uncenter (reconstruct c y) i =
      c ^ cWeight j * (y 155) ^ wWeight i * y j := by
    simp [uncenter, hi115, hi137, hi138]
    rw [hreg, hcomp]
  have hden : c ^ cWeight j * (y 155) ^ wWeight i ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ hw)
  dsimp [i] at hunc hden
  have hden' : c ^ cWeight j * (y 155) ^ wWeight (expandSlot j) ≠ 0 := hden
  unfold project
  rw [hunc, hbase]
  rw [div_eq_iff hden']
  ring

private theorem reconstruct_154 (c : ℚ) (y : Fin 257 → ℚ) :
    reconstruct c y 154 = (y 155)⁻¹ := by
  simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval]

private theorem reconstruct_155 (c : ℚ) (y : Fin 257 → ℚ) :
    reconstruct c y 155 = y 155 := by
  simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval]

private theorem reconstruct_156 (c : ℚ) (y : Fin 257 → ℚ) :
    reconstruct c y 156 = y 155 ^ 2 := by
  simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval]

private theorem reconstruct_115 (c : ℚ) (y : Fin 257 → ℚ) :
    reconstruct c y 115 =
      c ^ cWeight (compact 115) * (y 155) ^ wWeight 115 * y (compact 115) + (y 155)⁻¹ := by
  simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval]

private theorem reconstruct_137 (c : ℚ) (y : Fin 257 → ℚ) :
    reconstruct c y 137 =
      c ^ cWeight (compact 137) * (y 155) ^ wWeight 137 * y (compact 137) +
        2 * (c ^ cWeight (compact 115) * (y 155) ^ wWeight 115 * y (compact 115)) +
        (y 155)⁻¹ := by
  simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval,
    Sparse.mul, lMul, sortVars]
  ring

private theorem reconstruct_138 (c : ℚ) (y : Fin 257 → ℚ) :
    reconstruct c y 138 =
      c ^ cWeight (compact 138) * (y 155) ^ wWeight 138 * y (compact 138) +
        c ^ cWeight (compact 116) * (y 155) ^ wWeight 116 * y (compact 116) := by
  simp [reconstruct, oldVar, centeredVar, lEval, lKeyEval, Sparse.eval]

private theorem project_guard_left (c : ℚ) (x : Fin 258 → ℚ) :
    project c x 154 = x 154 := by
  have hc : cWeight (154 : Fin 257) = 0 := rfl
  have hw : wWeight (154 : Fin 258) = 0 := rfl
  simp [project, uncenter, expandSlot, hc, hw]

private theorem project_guard_right (c : ℚ) (x : Fin 258 → ℚ) :
    project c x 155 = x 155 := by
  have hc : cWeight (155 : Fin 257) = 0 := rfl
  have hw : wWeight (155 : Fin 258) = 0 := rfl
  simp [project, uncenter, expandSlot, hc, hw]

private theorem project_cancel (c : ℚ) (hc : c ≠ 0) (x : Fin 258 → ℚ)
    (hw : x 155 ≠ 0) (j : Fin 257) :
    c ^ cWeight j * x 155 ^ wWeight (expandSlot j) * project c x j =
      uncenter x (expandSlot j) := by
  have hd : c ^ cWeight j * x 155 ^ wWeight (expandSlot j) ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ hw)
  unfold project
  rw [div_eq_mul_inv]
  calc
    c ^ cWeight j * x 155 ^ wWeight (expandSlot j) *
        (uncenter x (expandSlot j) *
          (c ^ cWeight j * x 155 ^ wWeight (expandSlot j))⁻¹) =
        uncenter x (expandSlot j) *
          (c ^ cWeight j * x 155 ^ wWeight (expandSlot j) *
            (c ^ cWeight j * x 155 ^ wWeight (expandSlot j))⁻¹) := by ring
    _ = uncenter x (expandSlot j) := by rw [mul_inv_cancel₀ hd, mul_one]

theorem project_reconstruct (c : ℚ) (hc : c ≠ 0) (y : Fin 257 → ℚ)
    (hunit : y 154 * y 155 = 1) (j : Fin 257) :
    project c (reconstruct c y) j = y j := by
  by_cases hj154 : j = 154
  · subst j
    rw [project_guard_left, reconstruct_154, inv_eq_of_mul_eq_one_left hunit]
  by_cases hj155 : j = 155
  · subst j
    rw [project_guard_right, reconstruct_155]
  by_cases hj115 : j = 115
  · subst j
    have hcomp : compact (115 : Fin 258) = (115 : Fin 257) := rfl
    change (reconstruct c y 115 - reconstruct c y 154) /
      (c ^ cWeight 115 * (reconstruct c y 155) ^ wWeight 115) = y 115
    rw [reconstruct_115, reconstruct_154, reconstruct_155, hcomp]
    have hd : c ^ cWeight (115 : Fin 257) * y 155 ^ wWeight (115 : Fin 258) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ (by
        intro hz
        simp [hz] at hunit))
    rw [div_eq_iff hd]
    ring
  by_cases hj137 : j = 137
  · subst j
    have hcomp : compact (137 : Fin 258) = (137 : Fin 257) := rfl
    have hcomp115 : compact (115 : Fin 258) = (115 : Fin 257) := rfl
    change (reconstruct c y 137 - 2 * reconstruct c y 115 + reconstruct c y 154) /
      (c ^ cWeight 137 * (reconstruct c y 155) ^ wWeight 137) = y 137
    rw [reconstruct_137, reconstruct_115, reconstruct_154, reconstruct_155, hcomp, hcomp115]
    have hd : c ^ cWeight (137 : Fin 257) * y 155 ^ wWeight (137 : Fin 258) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ (by
        intro hz
        simp [hz] at hunit))
    rw [div_eq_iff hd]
    ring
  by_cases hj138 : j = 138
  · subst j
    have hcomp : compact (138 : Fin 258) = (138 : Fin 257) := rfl
    have hcomp116 : compact (116 : Fin 258) = (116 : Fin 257) := rfl
    have h116 := reconstruct_regular c y 116 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
    change (reconstruct c y 138 - reconstruct c y 116) /
      (c ^ cWeight 138 * (reconstruct c y 155) ^ wWeight 138) = y 138
    rw [reconstruct_138, reconstruct_155, h116, hcomp, hcomp116]
    have hd : c ^ cWeight (138 : Fin 257) * y 155 ^ wWeight (138 : Fin 258) ≠ 0 :=
      mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ (by
        intro hz
        simp [hz] at hunit))
    rw [div_eq_iff hd]
    ring
  exact project_reconstruct_regular c hc y hunit j hj154 hj155 hj115 hj137 hj138

private theorem reconstruct_project_regular (c : ℚ) (hc : c ≠ 0)
    (x : Fin 258 → ℚ) (hw : x 155 ≠ 0) (i : Fin 258)
    (hi154 : i ≠ 154) (hi155 : i ≠ 155) (hi156 : i ≠ 156)
    (hi115 : i ≠ 115) (hi137 : i ≠ 137) (hi138 : i ≠ 138) :
    reconstruct c (project c x) i = x i := by
  have hreg := reconstruct_regular c (project c x) i hi154 hi155 hi156 hi115 hi137 hi138
  have hbase : project c x 155 = x 155 := project_guard_right c x
  have hslot : expandSlot (compact i) = i := expandSlot_compact i hi156
  have hproj : project c x (compact i) =
      x i / (c ^ cWeight (compact i) * x 155 ^ wWeight i) := by
    unfold project
    rw [hslot]
    simp [uncenter, hi115, hi137, hi138]
  rw [hreg, hbase, hproj]
  have hd : c ^ cWeight (compact i) * x 155 ^ wWeight i ≠ 0 :=
    mul_ne_zero (zpow_ne_zero _ hc) (zpow_ne_zero _ hw)
  rw [div_eq_mul_inv]
  calc
    c ^ cWeight (compact i) * x 155 ^ wWeight i *
        (x i * (c ^ cWeight (compact i) * x 155 ^ wWeight i)⁻¹) =
        x i * (c ^ cWeight (compact i) * x 155 ^ wWeight i *
          (c ^ cWeight (compact i) * x 155 ^ wWeight i)⁻¹) := by ring
    _ = x i := by rw [mul_inv_cancel₀ hd, mul_one]

def NewRows (c : ℚ) (y : Fin 257 → ℚ) : Prop := ∀ r ∈ v45Rows, tableEval c y r = 0

def OldRows (c : ℚ) (x : Fin 258 → ℚ) : Prop := ∀ r ∈ v38Rows, tableEval c x r = 0

private def guardRow : Raw 258 := [(([], 0), 1), (([154, 155], 0), -1)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem guardRow_mem : guardRow ∈ v38Rows := by decide +kernel

private theorem guardRow_eval (c : ℚ) (x : Fin 258 → ℚ) :
    tableEval c x guardRow = 1 - x 154 * x 155 := by
  simp [guardRow, tableEval, Sparse.eval, keyEval]
  ring

/-- The old system itself supplies the unit guard required by Laurent division. -/
theorem oldRows_unit_guard (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) :
    x 154 * x 155 = 1 := by
  have hz := h guardRow guardRow_mem
  rw [guardRow_eval] at hz
  linarith

private def deletedSquareRow : Raw 258 := [(([155, 155], 0), 1), (([156], 0), -1)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem deletedSquareRow_mem : deletedSquareRow ∈ v38Rows := by decide +kernel

private theorem deletedSquareRow_eval (c : ℚ) (x : Fin 258 → ℚ) :
    tableEval c x deletedSquareRow = x 155 ^ 2 - x 156 := by
  simp [deletedSquareRow, tableEval, Sparse.eval, keyEval]
  ring

theorem oldRows_deleted_square (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) :
    x 156 = x 155 ^ 2 := by
  have hz := h deletedSquareRow deletedSquareRow_mem
  rw [deletedSquareRow_eval] at hz
  linarith

theorem reconstruct_project_of_oldRows (c : ℚ) (hc : c ≠ 0)
    (x : Fin 258 → ℚ) (hrows : OldRows c x) (i : Fin 258) :
    reconstruct c (project c x) i = x i := by
  have hunit := oldRows_unit_guard c x hrows
  have hw : x 155 ≠ 0 := by intro hz; simp [hz] at hunit
  by_cases hi154 : i = 154
  · subst i
    rw [reconstruct_154, project_guard_right]
    exact inv_eq_of_mul_eq_one_left hunit
  by_cases hi155 : i = 155
  · subst i
    rw [reconstruct_155, project_guard_right]
  by_cases hi156 : i = 156
  · subst i
    rw [reconstruct_156, project_guard_right, oldRows_deleted_square c x hrows]
  by_cases hi115 : i = 115
  · subst i
    have hslot : expandSlot (115 : Fin 257) = (115 : Fin 258) := rfl
    have hcomp : compact (115 : Fin 258) = (115 : Fin 257) := rfl
    have hcan := project_cancel c hc x hw (115 : Fin 257)
    rw [hslot] at hcan
    simp [uncenter] at hcan
    rw [reconstruct_115, project_guard_right, hcomp]
    rw [inv_eq_of_mul_eq_one_left hunit]
    linarith
  by_cases hi137 : i = 137
  · subst i
    have hslot : expandSlot (137 : Fin 257) = (137 : Fin 258) := rfl
    have hslot115 : expandSlot (115 : Fin 257) = (115 : Fin 258) := rfl
    have hcomp : compact (137 : Fin 258) = (137 : Fin 257) := rfl
    have hcomp115 : compact (115 : Fin 258) = (115 : Fin 257) := rfl
    have hcan137 := project_cancel c hc x hw (137 : Fin 257)
    have hcan115 := project_cancel c hc x hw (115 : Fin 257)
    rw [hslot] at hcan137
    simp [uncenter] at hcan137
    rw [hslot115] at hcan115
    simp [uncenter] at hcan115
    rw [reconstruct_137, project_guard_right, hcomp, hcomp115]
    rw [inv_eq_of_mul_eq_one_left hunit, hcan137, hcan115]
    linarith
  by_cases hi138 : i = 138
  · subst i
    have hslot : expandSlot (138 : Fin 257) = (138 : Fin 258) := rfl
    have hslot116 : expandSlot (116 : Fin 257) = (116 : Fin 258) := rfl
    have hcomp : compact (138 : Fin 258) = (138 : Fin 257) := rfl
    have hcomp116 : compact (116 : Fin 258) = (116 : Fin 257) := rfl
    have hcan138 := project_cancel c hc x hw (138 : Fin 257)
    have hcan116 := project_cancel c hc x hw (116 : Fin 257)
    rw [hslot] at hcan138
    simp [uncenter] at hcan138
    rw [hslot116] at hcan116
    simp [uncenter] at hcan116
    rw [reconstruct_138, project_guard_right, hcomp, hcomp116]
    rw [hcan138, hcan116]
    linarith
  exact reconstruct_project_regular c hc x hw i
    (by intro h; exact hi154 h) (by intro h; exact hi155 h)
    hi156 (by intro h; exact hi115 h) (by intro h; exact hi137 h) (by intro h; exact hi138 h)

private def newGuardRow : Raw 257 := [(([], 0), 1), (([154, 155], 0), -1)]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem newGuardRow_mem : newGuardRow ∈ v45Rows := by decide +kernel

private theorem newGuardRow_eval (c : ℚ) (y : Fin 257 → ℚ) :
    tableEval c y newGuardRow = 1 - y 154 * y 155 := by
  simp [newGuardRow, tableEval, Sparse.eval, keyEval]
  ring

theorem newRows_unit_guard (c : ℚ) (y : Fin 257 → ℚ) (h : NewRows c y) :
    y 154 * y 155 = 1 := by
  have hz := h newGuardRow newGuardRow_mem
  rw [newGuardRow_eval] at hz
  linarith

theorem project_unit_guard (c : ℚ) (x : Fin 258 → ℚ) (h : OldRows c x) :
    project c x 154 * project c x 155 = 1 := by
  rw [project_guard_left, project_guard_right]
  exact oldRows_unit_guard c x h

abbrev Shift := Int × Int × Int
abbrev RowPair := Raw 258 × Raw 257 × Shift

def augmentedRows : List (Raw 257) := v45Rows.take 92 ++ [[]] ++ v45Rows.drop 92

def augmentedShifts : List Shift := v45Shifts.take 92 ++ [(0,0,1)] ++ v45Shifts.drop 92

def rowPairs : List RowPair := v38Rows.zip (augmentedRows.zip augmentedShifts)

private theorem v38Rows_length : v38Rows.length = 230 := by decide +kernel
private theorem v45Rows_length : v45Rows.length = 229 := by decide +kernel

private theorem augmentedRows_length : augmentedRows.length = 230 := by
  simp [augmentedRows, v45Rows_length]

private theorem augmentedShifts_length : augmentedShifts.length = 230 := by
  decide +kernel

private theorem rowPairs_old_projection : rowPairs.map Prod.fst = v38Rows := by
  unfold rowPairs
  apply List.map_fst_zip
  rw [List.length_zip, v38Rows_length, augmentedRows_length, augmentedShifts_length]
  omega

private theorem rowPairs_new_projection : rowPairs.map (fun p => p.2.1) = augmentedRows := by
  change (rowPairs.map Prod.snd).map Prod.fst = augmentedRows
  unfold rowPairs
  rw [List.map_snd_zip]
  · apply List.map_fst_zip
    rw [augmentedRows_length, augmentedShifts_length]
  · rw [List.length_zip, v38Rows_length, augmentedRows_length, augmentedShifts_length]
    omega

def linkOK (r : RowPair) : Bool :=
  let (s, w, factor) := r.2.2
  factor != 0 && Sparse.check lLE (fun _ => 0) 0
    (Sparse.mul lMul [(([], -s, -w), factor)] (substitute oldVar r.1))
    (substitute finalVar r.2.1)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem links_checked : rowPairs.all linkOK = true := by decide +kernel

private theorem finalVar_eval (c : ℚ) (y : Fin 257 → ℚ) (h : y 154 * y 155 = 1) (i : Fin 257) :
    lEval c (y 155) y (finalVar i) = y i := by
  have hq : (y 155)⁻¹ = y 154 := inv_eq_of_mul_eq_one_left h
  by_cases h₁ : i = 154
  · subst i; simp [finalVar, lEval, lKeyEval, hq]
  by_cases h₂ : i = 155
  · subst i; simp [finalVar, lEval, lKeyEval]
  · simp [finalVar, h₁, h₂, lEval, lKeyEval]

private theorem oldRows_iff_pairRows (c : ℚ) (y : Fin 257 → ℚ) :
    OldRows c (reconstruct c y) ↔
      ∀ p ∈ rowPairs, tableEval c (reconstruct c y) p.1 = 0 := by
  constructor
  · intro h p hp
    apply h p.1
    have hm : p.1 ∈ rowPairs.map Prod.fst := List.mem_map.mpr ⟨p, hp, rfl⟩
    simpa [rowPairs_old_projection] using hm
  · intro h r hr
    have hm : r ∈ rowPairs.map Prod.fst := by simpa [rowPairs_old_projection] using hr
    obtain ⟨p, hp, hpr⟩ := List.mem_map.mp hm
    rw [← hpr]
    exact h p hp

private theorem newRows_iff_augmented (c : ℚ) (y : Fin 257 → ℚ) :
    NewRows c y ↔ ∀ r ∈ augmentedRows, tableEval c y r = 0 := by
  constructor
  · intro h r hr
    change r ∈ (v45Rows.take 92 ++ [[]]) ++ v45Rows.drop 92 at hr
    rw [List.mem_append] at hr
    rcases hr with hl | hd
    · rw [List.mem_append] at hl
      rcases hl with ht | hs
      · exact h r (by rw [← List.take_append_drop 92 v45Rows]; exact List.mem_append.mpr (Or.inl ht))
      · simp only [List.mem_cons, List.mem_nil_iff] at hs
        rcases hs with rfl | hfalse
        · simp [tableEval]
        · contradiction
    · exact h r (by rw [← List.take_append_drop 92 v45Rows]; exact List.mem_append.mpr (Or.inr hd))
  · intro h r hr
    apply h r
    change r ∈ (v45Rows.take 92 ++ [[]]) ++ v45Rows.drop 92
    have hm : r ∈ v45Rows.take 92 ++ v45Rows.drop 92 := by
      rw [List.take_append_drop]
      exact hr
    rcases List.mem_append.mp hm with hm | hm
    · exact List.mem_append.mpr (Or.inl (List.mem_append.mpr (Or.inl hm)))
    · exact List.mem_append.mpr (Or.inr hm)

private theorem link_iff (c : ℚ) (hc : c ≠ 0) (y : Fin 257 → ℚ)
    (h : y 154 * y 155 = 1) (r : RowPair) (hr : r ∈ rowPairs) :
    tableEval c (reconstruct c y) r.1 = 0 ↔ tableEval c y r.2.1 = 0 := by
  have hw : y 155 ≠ 0 := by intro hz; simp [hz] at h
  have hok := List.all_eq_true.mp links_checked r hr
  rcases r with ⟨old, new, s, j, f⟩
  simp only [linkOK, Bool.and_eq_true, bne_iff_ne] at hok
  have he := Sparse.eval_eq_of_check (Int.castRingHom ℚ) (lKeyEval c (y 155) y) _ _ _ _ _ hok.2
  change lEval c (y 155) y (Sparse.mul lMul [(([], -s, -j), f)] (substitute oldVar old)) =
    lEval c (y 155) y (substitute finalVar new) at he
  rw [lEval_mul _ _ hc hw, lEval_substitute _ _ hc hw, lEval_substitute _ _ hc hw] at he
  have he' : (fun i => lEval c (y 155) y (finalVar i)) = y := funext (finalVar_eval c y h)
  rw [he'] at he
  change lEval c (y 155) y [(([], -s, -j), f)] * tableEval c (reconstruct c y) old = _ at he
  have hn : lEval c (y 155) y [(([], -s, -j), f)] ≠ 0 := by
    simpa [lEval, lKeyEval, mul_ne_zero_iff, zpow_ne_zero _ hc, zpow_ne_zero _ hw] using hok.1
  simpa only [← he, mul_eq_zero, hn, false_or]

private theorem pairRows_equiv (c : ℚ) (hc : c ≠ 0) (y : Fin 257 → ℚ)
    (hunit : y 154 * y 155 = 1) :
    (∀ p ∈ rowPairs, tableEval c (reconstruct c y) p.1 = 0) ↔
      ∀ p ∈ rowPairs, tableEval c y p.2.1 = 0 := by
  constructor
  · intro h p hp
    exact (link_iff c hc y hunit p hp).mp (h p hp)
  · intro h p hp
    exact (link_iff c hc y hunit p hp).mpr (h p hp)

/-- Pointwise equivalence of all 230 old equations and the 229 new equations,
using the old inverse-weight equation as the Laurent-unit guard. -/
theorem oldRows_iff_newRows (c : ℚ) (hc : c ≠ 0) (y : Fin 257 → ℚ)
    (hunit : y 154 * y 155 = 1) :
    OldRows c (reconstruct c y) ↔ NewRows c y := by
  rw [oldRows_iff_pairRows, pairRows_equiv c hc y hunit]
  rw [newRows_iff_augmented]
  constructor
  · intro h r hr
    have hm : r ∈ rowPairs.map (fun p => p.2.1) := by
      rw [rowPairs_new_projection]
      exact hr
    obtain ⟨p, hp, hpr⟩ := List.mem_map.mp hm
    rw [← hpr]
    exact h p hp
  · intro h p hp
    have hm : p.2.1 ∈ rowPairs.map (fun p => p.2.1) := List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [rowPairs_new_projection] at hm
    exact h p.2.1 hm

theorem oldRows_project (c : ℚ) (hc : c ≠ 0) (x : Fin 258 → ℚ)
    (hrows : OldRows c x) : NewRows c (project c x) := by
  have hunit := oldRows_unit_guard c x hrows
  have hinv : reconstruct c (project c x) = x := funext fun i =>
    reconstruct_project_of_oldRows c hc x hrows i
  have hpunit : project c x 154 * project c x 155 = 1 := by
    rw [project_guard_left, project_guard_right]
    exact hunit
  have hrec : OldRows c (reconstruct c (project c x)) := by simpa [hinv] using hrows
  exact (oldRows_iff_newRows c hc (project c x) hpunit).mp hrec

theorem newRows_reconstruct (c : ℚ) (hc : c ≠ 0) (y : Fin 257 → ℚ)
    (hrows : NewRows c y) : OldRows c (reconstruct c y) :=
  (oldRows_iff_newRows c hc y (newRows_unit_guard c y hrows)).mpr hrows

theorem exists_oldRows_iff_exists_newRows (c : ℚ) (hc : c ≠ 0) :
    (∃ x, OldRows c x) ↔ ∃ y, NewRows c y := by
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨project c x, oldRows_project c hc x hx⟩
  · rintro ⟨y, hy⟩
    exact ⟨reconstruct c y, newRows_reconstruct c hc y hy⟩

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
