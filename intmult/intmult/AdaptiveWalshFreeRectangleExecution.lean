/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeSourceFactor
import AdaptiveWalshFreeMiddleExecution
import AdaptiveWalshFreeMiddleSigned

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh
open OAI.LinearAlgebra.FiniteFourier Matrix WalshGeneratedPhysical
open private p axes_eq from AdaptiveWalshSharedPencil
open private address from AdaptiveWalshFreeMiddleExecution
open private columnNegative_sign from AdaptiveWalshFreeMiddleSigned
open scoped Classical

noncomputable section
variable {k precision : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
private abbrev sh := (agenda mask).get j
private abbrev N := count (A k) (sh mask j)
private abbrev width := H k (sh mask j)
private abbrev Rect (k : ℕ) := FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k)

private theorem projected_cast {a a' h : ℕ} (e : a = a') (P : Plan a 1 1)
    (u : Addr a' h → ℚ) (z : Addr a' h) :
    (complexPlan h (cast (congrArg (fun a => Plan a 1 1) e) P) *ᵥ (fun t => (u t : ℂ))) z =
    ((oneRow (P.eval h) *ᵥ (fun t => u (Equiv.cast (congrArg (fun a => Addr a h) e) t)))
      ((Equiv.cast (congrArg (fun a => Addr a h) e)).symm z) : ℂ) := by
  subst a'
  change (complexPlan h P *ᵥ (fun t => (u t : ℂ))) z = ((oneRow (P.eval h) *ᵥ u) z : ℂ)
  simp only [complexPlan, mulVec, dotProduct, Matrix.map_apply, Rat.coe_castHom, Rat.cast_sum, Rat.cast_mul]

/-- Targeting a reached rational middle row on its actual scheduled slots.
The exact complex action and rational delivery use the same address cast. -/
theorem emitGeneratedTarget_reached (hs : (sh mask j).level = 1) (f : Rect k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : WalshPieceState (fun _ : I => precision) (fun _ => N mask j)) (i : I)
    (v : Vector (N mask j)) (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (u : Addr (A k) (width mask j) → ℚ) :
    let slot := projectionSlot (show 0 < (sh mask j).level by omega) (geometry mask j).2.2 g t w b
    (∀ z, v (slot z) = (u z : ℂ)) → ∀ z,
    (emitGeneratedTarget mask j hs f w b x).action i v (slot z) =
      ((oneRow (((walshFreeKernelFactors (p k) f).target w).eval (width mask j)) *ᵥ
        (fun a => u (address k (width mask j) a))) ((address k (width mask j)).symm z) : ℂ) := by
  intro slot hu z
  rw [emitGeneratedTarget_projected, show v ∘ slot = (fun z => (u z : ℂ)) from funext hu]
  exact projected_cast (axes_eq k) _ u z

/-- The analogous bridge for the source, using its already-proved exact action. -/
theorem emitGeneratedSource_reached (hs : (sh mask j).level = 1) (f : Rect k)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (x : WalshPieceState (fun _ : I => precision) (fun _ => N mask j)) (i : I)
    (v : Vector (N mask j)) (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (u : RationalRows k (width mask j)) :
    let slot := projectionSlot (show 0 < (sh mask j).level by omega) (geometry mask j).2.2 g t w b
    (∀ z, v (slot z) = (u w b z : ℂ)) → ∀ z,
    (emitGeneratedSource mask j hs f w b x).action i v (slot z) = (freeSourceRows f u w b z : ℂ) := by
  intro slot hu z
  rw [emitGeneratedSource_projected, show v ∘ slot = (fun z => (u w b z : ℂ)) from funext hu]
  exact projected_cast (axes_eq k) _ (u w b) z

private abbrev RoleKey (k : ℕ) := WalshFilmLabel k × Fin (walshShiftCount k)
private abbrev Bank := WalshPieceState (fun _ : I => precision) (fun _ => N mask j)

open private role_inj from AdaptiveWalshGeneratedPhysicalProjection
open private localCopy localCopy_action from AdaptiveWalshFreeSourceFactor

open private emitOp emitOps from AdaptiveWalshFreeSourceFactor

private theorem freeOps_isometry (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (ops : List (SourceOp (A k)))
    (x : Bank (I := I) (precision := precision) mask j) (i : I) (v : Vector (N mask j)) :
    ‖(emitOps mask j hs w b ops x).action i v‖ = ‖v‖ := by
  have copyNorm (e : Equiv.Perm (Fin (N mask j))) (x' : Bank (I := I) (precision := precision) mask j)
      (u : Vector (N mask j)) : ‖(localCopy e x').action i u‖ = ‖u‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.norm_sq_eq, localCopy_action]
    exact Equiv.sum_comp e (fun a => ‖u a‖ ^ 2)
  induction ops generalizing x with
  | nil => exact copyNorm _ _ _
  | cons op ops ih =>
    rw [emitOps, Pass.then_action, ← ih x]
    let y := (emitOps mask j hs w b ops x).out
    let u := (emitOps mask j hs w b ops x).action i v
    change ‖(emitOp mask j hs w b op y).action i u‖ = ‖u‖
    cases op with
    | xor g => exact copyNorm _ _ _
    | child a => exact terminalLane_isometry _ _ _ _
    | sign φ =>
      apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.norm_sq_eq]
      apply Finset.sum_congr rfl
      intro z _
      simp only [emitOp, mac_action, id_eq]
      split_ifs <;> norm_num [KernelPass.value] <;>
        rw [show -(2 * u z) + u z = -(u z) by ring, norm_neg]

private abbrev freeEps (k : ℕ) : ℝ := 1 / (2 : ℝ)^(70*k)

private def freeVector {k n : ℕ} (a : Fin n → Record k) : Vector n := WithLp.toLp 2 (value k ∘ a)

private theorem freeVector_bound {n : ℕ} (v : Vector n) (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ z, ‖v z‖ ≤ B) : ‖v‖ ≤ Real.sqrt n * B := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _z : Fin n, B^2 := Finset.sum_le_sum fun z _ =>
      pow_le_pow_left₀ (norm_nonneg _) (h z) 2
    _ = _ := by simp

/-- Weighted count in the emitted common spine: copies cost zero precision,
signs one local error, and normalized terminal calls seven. -/
def freeSpineWeight {a : ℕ} : List (SourceOp a) → ℕ
  | [] => 0
  | .xor _ :: ops => freeSpineWeight ops
  | .sign _ :: ops => freeSpineWeight ops + 1
  | .child _ :: ops => freeSpineWeight ops + 7

private theorem freeOps_reached_fault (hs : (sh mask j).level = 1) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (ops : List (SourceOp (A k)))
    (x : Bank (I := I) (precision := k) mask j) (i : I) (U : ℝ)
    (input : ‖freeVector (x i)‖ ≤ U)
    (fit : 8 * (U + freeSpineWeight ops * (Real.sqrt (N mask j) * freeEps k)) + 6 * freeEps k ≤
      (2 : ℝ)^(24*k)) :
    ‖freeVector ((emitOps mask j hs w b ops x).out i) -
      (emitOps mask j hs w b ops x).action i (freeVector (x i))‖ ≤
        freeSpineWeight ops * (Real.sqrt (N mask j) * freeEps k) := by
  let δ := Real.sqrt (N mask j) * freeEps k
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hU : 0 ≤ U := (norm_nonneg _).trans input
  have hε : 0 ≤ freeEps k := by positivity
  induction ops with
  | nil =>
    have eq : freeVector ((emitOps mask j hs w b [] x).out i) =
        (emitOps mask j hs w b [] x).action i (freeVector (x i)) := by
      apply PiLp.ext; intro z
      rw [emitOps, localCopy_action]
      rfl
    rw [eq, sub_self, norm_zero]; simp [freeSpineWeight]
  | cons op ops ih =>
    let g : ℕ := match op with | .xor _ => 0 | .sign _ => 1 | .child _ => 7
    have cnt : freeSpineWeight (op :: ops) = freeSpineWeight ops + g := by cases op <;> simp [freeSpineWeight, g]
    rw [cnt, Nat.cast_add, add_mul] at fit ⊢
    change 8 * (U + ((freeSpineWeight ops : ℝ) * δ + (g : ℝ) * δ)) + 6 * freeEps k ≤ _ at fit
    have hg : 0 ≤ (g : ℝ) * δ := mul_nonneg (by positivity) hδ
    have subfit : 8 * (U + (freeSpineWeight ops : ℝ) * δ) + 6 * freeEps k ≤ (2 : ℝ)^(24*k) := by linarith
    let t := emitOps mask j hs w b ops x
    let q := emitOp mask j hs w b op t.out
    let u := freeVector (t.out i)
    let v := t.action i (freeVector (x i))
    have herr : ‖u-v‖ ≤ (freeSpineWeight ops : ℝ) * δ := ih subfit
    have hn : ‖u‖ ≤ U + (freeSpineWeight ops : ℝ) * δ := by
      refine (norm_le_norm_sub_add u v).trans ?_
      have hv : ‖v‖ ≤ U := (freeOps_isometry mask j hs w b ops x i _).le.trans input
      linarith only [herr,hv]
    have H : ∀ z, ‖freeVector (q.out i) z - q.action i u z‖ ≤ (g : ℝ) * freeEps k := by
      intro z
      cases op with
      | xor a =>
        dsimp [g]
        have eq : freeVector (q.out i) z = q.action i u z := by
          unfold q emitOp; rw [localCopy_action]; rfl
        simp [eq]
      | sign φ =>
        dsimp [g]
        unfold q emitOp
        refine (mac_row_fault _ _ _ _ i z ?_).trans (by simp)
        apply (PiLp.norm_apply_le _ z).trans
        have ns := freeOps_isometry mask j hs w b [.sign φ] t.out i u
        have he : (emitOps mask j hs w b [.sign φ] t.out).action i u = q.action i u := by
          rw [emitOps, Pass.then_action]
          congr 1
          apply PiLp.ext; intro a
          rw [emitOps, localCopy_action]; rfl
        rw [he] at ns
        change ‖q.action i u‖ ≤ _
        rw [ns]
        linarith only [subfit, hε, hn, norm_nonneg u]
      | child a =>
        change ‖value k (q.out i z) - q.action i u z‖ ≤ 7 * freeEps k
        exact terminalLane_row_fault _ _ _ _ ((norm_nonneg u).trans hn)
          (fun r => (PiLp.norm_apply_le u r).trans hn) subfit z
    have loc : ‖freeVector (q.out i) - q.action i u‖ ≤ (g : ℝ) * δ := by
      have hh := freeVector_bound (freeVector (q.out i) - q.action i u) ((g : ℝ) * freeEps k) (by positivity) H
      dsimp [δ]; convert hh using 1; ring
    have hq (a : Vector (N mask j)) : ‖q.action i a‖ = ‖a‖ := by
      have he : (emitOps mask j hs w b [op] t.out).action i a = q.action i a := by
        rw [emitOps, Pass.then_action]
        congr 1
        apply PiLp.ext; intro r
        rw [emitOps, localCopy_action]; rfl
      rw [← he]; exact freeOps_isometry mask j hs w b [op] t.out i a
    rw [emitOps, Pass.then_action]
    change ‖freeVector (q.out i) - q.action i v‖ ≤ _
    rw [show freeVector (q.out i) - q.action i v =
       (freeVector (q.out i) - q.action i u) + q.action i (u-v) by rw [map_sub, sub_add_sub_cancel]]
    refine (norm_add_le ..).trans ?_
    rw [hq]
    linarith only [loc,herr]


private theorem slot_role (hs : (sh mask j).level = 1)
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (r : RoleKey k) (z : Addr (A k) (width mask j)) :
    let hl : 0 < (sh mask j).level := by omega
    (bankChart k _ hl (projectionSlot hl (geometry mask j).2.2 g t r.1 r.2 z)).1.val % W k =
      (role r.1 r.2).val := by
  intro hl
  obtain ⟨a, ha, he⟩ := bankChart_slot hl (geometry mask j).2.2 g t r.1 r.2 z
  rw [he, ha, Nat.mul_add_mod', Nat.mod_eq_of_lt (role r.1 r.2).isLt]

private def endFold (hs : (sh mask j).level = 1) (target : Bool) (f : Rect k) :
    List (RoleKey k) → (x : Bank (I := I) (precision := precision) mask j) → Pass 1 x
  | [], x => localCopy (Equiv.refl _) x
  | r :: rs, x =>
    let a := if target then emitGeneratedTarget mask j hs f r.1 r.2 x
      else emitGeneratedSource mask j hs f r.1 r.2 x
    a.thenDo (endFold hs target f rs a.out)

/-- The two endpoint schedules count the same instructions that their passes execute. -/
private def freeEndOps (target : Bool) (f : Rect k) (w : WalshFilmLabel k) : List (SourceOp (A k)) :=
  (if target then generatedTarget (p k) f w else generatedSource (p k) f w).map
    (fun op => cast (congrArg SourceOp (axes_eq k)) op)

private theorem endFold_cons (hs : (sh mask j).level = 1) (target : Bool) (f : Rect k)
    (r : RoleKey k) (rs : List (RoleKey k)) (x : Bank (I := I) (precision := precision) mask j) :
    endFold mask j hs target f (r :: rs) x =
      let a := emitOps mask j hs r.1 r.2 (freeEndOps target f r.1) x
      a.thenDo (endFold mask j hs target f rs a.out) := by
  cases target <;> rfl

private theorem endFold_isometry (hs : (sh mask j).level = 1) (target : Bool) (f : Rect k)
    (rs : List (RoleKey k)) (x : Bank (I := I) (precision := precision) mask j)
    (i : I) (v : Vector (N mask j)) : ‖(endFold mask j hs target f rs x).action i v‖ = ‖v‖ := by
  induction rs generalizing x v with
  | nil =>
    congr 1
    apply PiLp.ext
    intro a
    rw [endFold, localCopy_action]
    rfl
  | cons r rs ih =>
    rw [endFold_cons, Pass.then_action, ih, freeOps_isometry]

private def freeEndFault (target : Bool) (f : Rect k) (rs : List (RoleKey k)) : ℝ :=
  (rs.map fun r => freeSpineWeight (freeEndOps target f r.1)).sum *
    (Real.sqrt (N mask j) * freeEps k)

private theorem freeEndFault_nonneg (target : Bool) (f : Rect k) (rs : List (RoleKey k)) :
    0 ≤ freeEndFault mask j target f rs := by unfold freeEndFault; positivity

private theorem endFold_fault (hs : (sh mask j).level = 1) (target : Bool) (f : Rect k)
    (rs : List (RoleKey k)) (x : Bank (I := I) (precision := k) mask j) (i : I) (U : ℝ)
    (input : ‖freeVector (x i)‖ ≤ U)
    (fit : 8 * (U + freeEndFault mask j target f rs) + 6 * freeEps k ≤ (2 : ℝ)^(24*k)) :
    ‖freeVector ((endFold mask j hs target f rs x).out i) -
      (endFold mask j hs target f rs x).action i (freeVector (x i))‖ ≤ freeEndFault mask j target f rs := by
  induction rs generalizing x U with
  | nil =>
    have he : freeVector ((endFold mask j hs target f [] x).out i) =
        (endFold mask j hs target f [] x).action i (freeVector (x i)) := by
      apply PiLp.ext; intro z
      rw [endFold, localCopy_action]
      rfl
    rw [he, sub_self, norm_zero]
    exact freeEndFault_nonneg mask j target f []
  | cons r rs ih =>
    let ops := freeEndOps target f r.1
    let a := emitOps mask j hs r.1 r.2 ops x
    let b := endFold mask j hs target f rs a.out
    let d : ℝ := freeSpineWeight ops * (Real.sqrt (N mask j) * freeEps k)
    let e := freeEndFault mask j target f rs
    have he : freeEndFault mask j target f (r :: rs) = d + e := by
      simp only [freeEndFault, List.map_cons, List.sum_cons, Nat.cast_add, add_mul, d, e, ops]
    rw [he] at fit ⊢
    have h₁ := freeOps_reached_fault mask j hs r.1 r.2 ops x i U input
      (by have := freeEndFault_nonneg mask j target f rs; change 0 ≤ e at this; linarith)
    have h₂ : ‖freeVector (a.out i)‖ ≤ U + d := by
      refine (norm_le_norm_sub_add _ (a.action i (freeVector (x i)))).trans ?_
      rw [show ‖a.action i (freeVector (x i))‖ = ‖freeVector (x i)‖ from freeOps_isometry ..]
      exact add_le_add h₁ input |>.trans_eq (add_comm _ _)
    have h₃ := ih a.out (U + d) h₂ (by change 8 * (U + d + e) + _ ≤ _; linarith)
    rw [endFold_cons, Pass.then_action]
    change ‖freeVector (b.out i) - b.action i (a.action i (freeVector (x i)))‖ ≤ _
    rw [show freeVector (b.out i) - b.action i (a.action i (freeVector (x i))) =
      (freeVector (b.out i) - b.action i (freeVector (a.out i))) +
        b.action i (freeVector (a.out i) - a.action i (freeVector (x i))) by rw [map_sub, sub_add_sub_cancel]]
    refine (norm_add_le ..).trans ?_
    rw [show ∀ v, ‖b.action i v‖ = ‖v‖ from endFold_isometry mask j hs target f rs a.out i]
    exact (add_le_add h₃ h₁).trans_eq (add_comm _ _)

private theorem endFold_row (hs : (sh mask j).level = 1) (target : Bool) (f : Rect k)
    (rs : List (RoleKey k)) (hn : rs.Nodup) (x : Bank (I := I) (precision := precision) mask j)
    (i : I) (v : Vector (N mask j))
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff) (r : RoleKey k) :
    let hl : 0 < (sh mask j).level := by omega
    let slot := projectionSlot hl (geometry mask j).2.2 g t r.1 r.2
    ((endFold mask j hs target f rs x).action i v) ∘ slot =
      if r ∈ rs then complexPlan _ (cast (congrArg (fun a => Plan a 1 1) (axes_eq k))
        (if target then (walshFreeKernelFactors (p k) f).target r.1
         else (walshFreeKernelFactors (p k) f).source r.1)) *ᵥ (v ∘ slot) else v ∘ slot := by
  intro hl slot
  induction rs generalizing x v with
  | nil => funext z; simp [endFold, Function.comp_apply, localCopy_action]
  | cons a rs ih =>
    have hnod := List.nodup_cons.mp hn
    rw [endFold, Pass.then_action, ih hnod.2]
    by_cases he : r = a
    · subst a
      rw [ite_eq_right hnod.1, ite_eq_left (List.mem_cons_self)]
      funext z
      cases target
      · exact emitGeneratedSource_projected mask j hs f r.1 r.2 x i v g t z
      · exact emitGeneratedTarget_projected mask j hs f r.1 r.2 x i v g t z
    · have other : ((if target then emitGeneratedTarget mask j hs f a.1 a.2 x
          else emitGeneratedSource mask j hs f a.1 a.2 x).action i v) ∘ slot = v ∘ slot := by
        funext z
        have hne : (role r.1 r.2).val ≠ (role a.1 a.2).val := by
          intro h
          obtain ⟨e₁, e₂⟩ := role_inj (Fin.ext h)
          exact he (Prod.ext e₁ e₂)
        have hh : (bankChart k _ hl (slot z)).1.val % W k ≠ (role a.1 a.2).val := by
          rw [slot_role mask j hs g t r z]; exact hne
        cases target
        · exact emitGeneratedSource_other mask j hs f a.1 a.2 x i v _ hh
        · exact emitGeneratedTarget_other mask j hs f a.1 a.2 x i v _ hh
      rw [other]
      simp only [List.mem_cons, he, false_or]

private abbrev Slice := Fin (groups (W k) (sh mask j)) × Fin (sh mask j).suff
private abbrev C := Coord k (width mask j)

/-- The full film row at one physical spectator slice; its label, shift,
and active address are not interchangeable with a different bank order. -/
def scheduledFreeSlot (hs : (sh mask j).level = 1) (a : Slice mask j) (r : C mask j) : Fin (N mask j) :=
  projectionSlot (show 0 < (sh mask j).level by omega) (geometry mask j).2.2 a.1 a.2 r.1 r.2.1 r.2.2

private theorem scheduledFreeSlot_injective (hs : (sh mask j).level = 1) :
    Function.Injective (fun ar : Slice mask j × C mask j => scheduledFreeSlot mask j hs ar.1 ar.2) := by
  rintro ⟨⟨g,t⟩,w,b,z⟩ ⟨⟨g',t'⟩,w',b',z'⟩ he
  let hl : 0 < (sh mask j).level := by omega
  obtain ⟨a, ha, hca⟩ := bankChart_slot hl (geometry mask j).2.2 g t w b z
  obtain ⟨a', ha', hca'⟩ := bankChart_slot hl (geometry mask j).2.2 g' t' w' b' z'
  change projectionSlot hl _ g t w b z = projectionSlot hl _ g' t' w' b' z' at he
  rw [he, hca'] at hca
  injection hca with ea ez
  injection ez with e₁ e₂
  have er : (role w b).val = (role w' b').val := by
    have eq := congrArg (fun q => (bankChart k _ hl q).1.val % W k) he
    exact (slot_role mask j hs g t (w,b) z).symm.trans (eq.trans (slot_role mask j hs g' t' (w',b') z'))
  obtain ⟨ew, eb⟩ := role_inj (Fin.ext er)
  have eg : g = g' := by
    have eq := congrArg Fin.val ea
    rw [ha', ha, er, Nat.add_right_cancel_iff] at eq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right (Nat.zero_lt_of_lt (role w b).isLt) eq).symm
  subst_vars
  rfl

/-- Two distinct scheduled spectator slices have disjoint slots, while
one such slice embeds the complete simultaneous operand row. -/
theorem scheduledFreeSlot_placement (hs : (sh mask j).level = 1) (a b : Slice mask j) :
    Function.Injective (scheduledFreeSlot mask j hs a) ∧
      (a ≠ b → ∀ r s, scheduledFreeSlot mask j hs a r ≠ scheduledFreeSlot mask j hs b s) := by
  constructor
  · intro r s e
    exact congrArg Prod.snd (scheduledFreeSlot_injective mask j hs (a₁ := (a,r)) (a₂ := (a,s)) e)
  · intro h r s e
    exact h (congrArg Prod.fst (scheduledFreeSlot_injective mask j hs (a₁ := (a,r)) (a₂ := (b,s)) e))

def scheduledFreeRoles (k : ℕ) : List (RoleKey k) := Finset.univ.toList

private theorem endFold_calls (hs : (sh mask j).level = 1) (target : Bool) (f : Rect k)
    (rs : List (RoleKey k)) (x : Bank (I := I) (precision := precision) mask j) :
    (endFold mask j hs target f rs x).code.calls = rs.flatMap (fun r =>
      (if target then generatedTargetAxes f r.1 else generatedSourceAxes f r.1).map (fun _ => (1,0))) := by
  induction rs generalizing x with
  | nil => rfl
  | cons a rs ih =>
    cases target <;> simp [endFold, Pass.thenDo, WalshOpenPiece.calls, ih]

/-- Run every target role once, in the same order used by the call ledger.
Each role call acts simultaneously on every spectator slice. -/
def emitScheduledFreeTargets (hs : (sh mask j).level = 1) (f : Rect k)
    (x : Bank (I := I) (precision := precision) mask j) : Pass 1 x :=
  endFold mask j hs true f (scheduledFreeRoles k) x

/-- The scheduled target sweep, restricted to one full film slice. -/
theorem emitScheduledFreeTargets_rows (hs : (sh mask j).level = 1) (f : Rect k)
    (a : Slice mask j) (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (N mask j)) (u : RationalRows k (width mask j)) :
    readRows (scheduledFreeSlot mask j hs a) v u →
    readRows (scheduledFreeSlot mask j hs a) ((emitScheduledFreeTargets mask j hs f x).action i v)
      (fun w b z => (oneRow (((walshFreeKernelFactors (p k) f).target w).eval (width mask j)) *ᵥ
        (fun y => u w b (address k (width mask j) y))) ((address k (width mask j)).symm z)) := by
  intro hu ⟨w,b,z⟩
  let slot := projectionSlot (show 0 < (sh mask j).level by omega) (geometry mask j).2.2 a.1 a.2 w b
  have he := endFold_row mask j hs true f (scheduledFreeRoles k) (Finset.nodup_toList _) x i v a.1 a.2 (w,b)
  have hm : (w,b) ∈ scheduledFreeRoles k := Finset.mem_toList.mpr (Finset.mem_univ _)
  change _ ∘ slot = (if (w,b) ∈ scheduledFreeRoles k then _ *ᵥ (v ∘ slot) else v ∘ slot) at he
  rw [ite_eq_left hm] at he
  change (((emitScheduledFreeTargets mask j hs f x).action i v) ∘ slot) z = _
  rw [emitScheduledFreeTargets, congrFun he z, show v ∘ slot = (fun y => (u w b y : ℂ)) from funext (fun y => hu (w,b,y))]
  exact projected_cast (axes_eq k) _ (u w b) z

/-- The target sweep has the exact chronological call ledger of its role list. -/
theorem emitScheduledFreeTargets_calls (hs : (sh mask j).level = 1) (f : Rect k)
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitScheduledFreeTargets mask j hs f x).code.calls =
      (scheduledFreeRoles k).flatMap (fun r => (generatedTargetAxes f r.1).map (fun _ => (1,0))) :=
  endFold_calls mask j hs true f (scheduledFreeRoles k) x

/-- The target sweep runs on the same rounded state as its exact action. -/
theorem emitScheduledFreeTargets_rounded (hs : (sh mask j).level = 1) (f : Rect k)
    (x : Bank (I := I) (precision := precision) mask j) :
    let a := emitScheduledFreeTargets mask j hs f x
    WalshOpenPiece.Runs a.code.command a.ticks a.room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank ((a.code.trajectory i).final))) :=
  (emitScheduledFreeTargets mask j hs f x).rounded

/-- Run every source role once, in the same order used by the call ledger.
Each role call acts simultaneously on every spectator slice. -/
def emitScheduledFreeSources (hs : (sh mask j).level = 1) (f : Rect k)
    (x : Bank (I := I) (precision := precision) mask j) : Pass 1 x :=
  endFold mask j hs false f (scheduledFreeRoles k) x

/-- The scheduled source sweep, restricted to one full film slice. -/
theorem emitScheduledFreeSources_rows (hs : (sh mask j).level = 1) (f : Rect k)
    (a : Slice mask j) (x : Bank (I := I) (precision := precision) mask j) (i : I)
    (v : Vector (N mask j)) (u : RationalRows k (width mask j)) :
    readRows (scheduledFreeSlot mask j hs a) v u →
    readRows (scheduledFreeSlot mask j hs a) ((emitScheduledFreeSources mask j hs f x).action i v)
      (fun w b z => (oneRow (((walshFreeKernelFactors (p k) f).source w).eval (width mask j)) *ᵥ
        (fun y => u w b (address k (width mask j) y))) ((address k (width mask j)).symm z)) := by
  intro hu ⟨w,b,z⟩
  let slot := projectionSlot (show 0 < (sh mask j).level by omega) (geometry mask j).2.2 a.1 a.2 w b
  have he := endFold_row mask j hs false f (scheduledFreeRoles k) (Finset.nodup_toList _) x i v a.1 a.2 (w,b)
  have hm : (w,b) ∈ scheduledFreeRoles k := Finset.mem_toList.mpr (Finset.mem_univ _)
  change _ ∘ slot = (if (w,b) ∈ scheduledFreeRoles k then _ *ᵥ (v ∘ slot) else v ∘ slot) at he
  rw [ite_eq_left hm] at he
  change (((emitScheduledFreeSources mask j hs f x).action i v) ∘ slot) z = _
  rw [emitScheduledFreeSources, congrFun he z, show v ∘ slot = (fun y => (u w b y : ℂ)) from funext (fun y => hu (w,b,y))]
  exact projected_cast (axes_eq k) _ (u w b) z

/-- The source sweep has the exact chronological call ledger of its role list. -/
theorem emitScheduledFreeSources_calls (hs : (sh mask j).level = 1) (f : Rect k)
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitScheduledFreeSources mask j hs f x).code.calls =
      (scheduledFreeRoles k).flatMap (fun r => (generatedSourceAxes f r.1).map (fun _ => (1,0))) :=
  endFold_calls mask j hs false f (scheduledFreeRoles k) x

/-- The physical middle-to-target composition already computes the free
rectangle delivery. The middle scratch must be placed on the actual scheduled
slice, not just on an abstract copy of its coordinate type. -/
theorem emitScheduledFreeMiddleTargets_delivery (hs : (sh mask j).level = 1)
    (f : Rect k) (q : HermiteFraction) (a : Slice mask j)
    (L : IterationLayout (C mask j) (N mask j)) (W : FreeWork L)
    (place : ∀ r, W.operand r = scheduledFreeSlot mask j hs a r)
    (x : Bank (I := I) (precision := precision) mask j) (i : I) (v : Vector (N mask j))
    (u : RationalRows k (width mask j)) (hu : readRows W.saved v (freeSourceRows f u)) :
    let m := emitFreeMiddle (l := 1) W f q x
    let cmd := m.thenDo (emitScheduledFreeTargets mask j hs f m.out)
    readRows W.operand (cmd.action i v) (delivery (.inr f,q) u) := by
  intro m cmd r
  rw [place, show cmd.action i v = (emitScheduledFreeTargets mask j hs f m.out).action i
    (m.action i v) from Pass.then_action ..]
  have hm := emitFreeMiddle_action (x := x) (l := 1) W f q i v (freeSourceRows f u) hu
  have hr := emitScheduledFreeTargets_rows mask j hs f a m.out i (m.action i v) _
    (fun r => (congrArg (fun s => m.action i v s) (place r)).symm.trans (hm r)) r
  rw [hr]
  congr 1
  have he := congrArg (fun y => flatten y r) (freeMiddle_target_eq_delivery f q u)
  refine Eq.trans ?_ he
  rcases r with ⟨w,b,z⟩
  by_cases ht : w ∈ bitTargets f.val
  · simp [flatten, ht]
  · simp [flatten, freeMiddleRows, ht, mulVec, dotProduct]

/-- Chronological source, middle, target on one live scheduled bank. -/
def emitScheduledFreePipeline (hs : (sh mask j).level = 1) (f : Rect k)
    (q : HermiteFraction) {L : IterationLayout (C mask j) (N mask j)} (W : FreeWork L)
    (x : Bank (I := I) (precision := precision) mask j) : Pass 1 x :=
  let s := emitScheduledFreeSources mask j hs f x
  let m := emitFreeMiddle (l := 1) W f q s.out
  s.thenDo (m.thenDo (emitScheduledFreeTargets mask j hs f m.out))

/-- Source, middle, and target on two distinct physical scratch slices.
This proves the delivery row, not preservation of the other spectator slices:
those slices also pass through the simultaneous source and target transforms. -/
theorem emitScheduledFreePipeline_delivery (hs : (sh mask j).level = 1)
    (f : Rect k) (q : HermiteFraction) (src dst : Slice mask j)
    (L : IterationLayout (C mask j) (N mask j)) (W : FreeWork L)
    (placeS : ∀ r, W.saved r = scheduledFreeSlot mask j hs src r)
    (placeT : ∀ r, W.operand r = scheduledFreeSlot mask j hs dst r)
    (x : Bank (I := I) (precision := precision) mask j) (i : I) (v : Vector (N mask j))
    (u : RationalRows k (width mask j)) (hu : readRows W.saved v u) :
    readRows W.operand ((emitScheduledFreePipeline mask j hs f q W x).action i v) (delivery (.inr f,q) u) := by
  rw [emitScheduledFreePipeline, Pass.then_action]
  apply emitScheduledFreeMiddleTargets_delivery mask j hs f q dst L W placeT
  intro r
  rw [placeS]
  exact emitScheduledFreeSources_rows mask j hs f src x i v u
    (fun r => (congrArg (fun a => v a) (placeS r)).symm.trans (hu r)) r

theorem emitScheduledFreePipeline_calls (hs : (sh mask j).level = 1) (f : Rect k)
    (q : HermiteFraction) {L : IterationLayout (C mask j) (N mask j)} (W : FreeWork L)
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitScheduledFreePipeline mask j hs f q W x).code.calls =
      (scheduledFreeRoles k).flatMap (fun r => (generatedSourceAxes f r.1).map (fun _ => (1,0))) ++
      (scheduledFreeRoles k).flatMap (fun r => (generatedTargetAxes f r.1).map (fun _ => (1,0))) := by
  have hm := emitFreeMiddle_calls (x := (emitScheduledFreeSources mask j hs f x).out) (l := 1) W f q
  simp only [emitScheduledFreePipeline, Pass.thenDo, WalshOpenPiece.calls,
    emitScheduledFreeSources_calls, emitScheduledFreeTargets_calls, hm, List.nil_append]

/-- Child requests in physical execution order, including the selected axis
and role; the MAC-only middle contributes no requests. -/
def scheduledFreeRequests (f : Rect k) : List (Fin (A k) × Fin (W k)) :=
  (scheduledFreeRoles k).flatMap (fun r => generatedSourceRequests f r.1 r.2) ++
  (scheduledFreeRoles k).flatMap (fun r => (generatedTargetAxes f r.1).map (fun a => (a, role r.1 r.2)))

theorem emitScheduledFreePipeline_requestRanks (hs : (sh mask j).level = 1) (f : Rect k)
    (q : HermiteFraction) {L : IterationLayout (C mask j) (N mask j)} (W : FreeWork L)
    (x : Bank (I := I) (precision := precision) mask j) :
    (emitScheduledFreePipeline mask j hs f q W x).code.calls =
      (scheduledFreeRequests f).map (fun _ => (1,0)) := by
  rw [emitScheduledFreePipeline_calls, scheduledFreeRequests, List.map_append]
  simp [List.map_flatMap, generatedSourceRequests, List.map_map, Function.comp_def]

theorem emitScheduledFreePipeline_rounded (hs : (sh mask j).level = 1) (f : Rect k)
    (q : HermiteFraction) {L : IterationLayout (C mask j) (N mask j)} (W : FreeWork L)
    (x : Bank (I := I) (precision := precision) mask j) :
    let a := emitScheduledFreePipeline mask j hs f q W x
    WalshOpenPiece.Runs a.code.command a.ticks a.room (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank ((a.code.trajectory i).final))) :=
  (emitScheduledFreePipeline mask j hs f q W x).rounded

open FreeMiddleRoute
open PhysicalWalsh
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
open private queryWeight queries_eq beta from AdaptiveWalshSharedPencil
open private packed from AdaptiveWalshFreeMiddleRoute
open private packet_flat laneFlat_ofFn saved mark_cast untag from AdaptiveWalshFreeMiddleSigned
open private pick pick_easy parkIdx parkBank returnLane returnLane_easy rejoinLane from AdaptiveWalshFreeLiveTransforms

private abbrev predAxes (k : ℕ) := A k - 1
private theorem succAxes (k : ℕ) : predAxes k + 1 = A k := Nat.sub_add_cancel (arity_pos k)

/-- The selected middle consumes each compact role in prefix/address/suffix
order, the same order used by `laneFlat` and the physical XOR word. -/
def scheduledRoleIndex (hs : (sh mask j).level = 1) (r : RoleKey k)
    (n : Fin (LaneCount (predAxes k) (W k) (sh mask j))) : Fin (N mask j) :=
  let hl : 0 < (sh mask j).level := by omega
  let c := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl n
  projectionSlot hl (geometry mask j).2.2 c.1.1 c.1.2 r.1 r.2
    (cast (congrArg (fun a => Addr a (a^((sh mask j).level-1))) (succAxes k)) c.2)

private def roleAddr : FlatWalshNode.NodeAddress (predAxes k) (sh mask j) ≃ Addr (A k) (width mask j) :=
  Equiv.cast (congrArg (fun a => Addr a (a^((sh mask j).level-1))) (succAxes k))

@[simp] theorem scheduledRoleIndex_at (hs : (sh mask j).level = 1) (r : RoleKey k)
    (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
    (z : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)) :
    let hl : 0 < (sh mask j).level := by omega
    scheduledRoleIndex mask j hs r ((FlatWalshNode.laneChart _ _ _ hl).symm ((g,t),z)) =
      scheduledFreeSlot mask j hs (g,t) (r.1,r.2,roleAddr mask j z) := by
  intro hl
  simp [scheduledRoleIndex, scheduledFreeSlot, roleAddr]

set_option maxHeartbeats 2000000 in
private def scheduledRoleEmbedding (hs : (sh mask j).level = 1) (r : RoleKey k) :
    Fin (LaneCount (predAxes k) (W k) (sh mask j)) ↪ Fin (N mask j) where
  toFun := scheduledRoleIndex mask j hs r
  inj' := by
    let hl : 0 < (sh mask j).level := by omega
    let e := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl
    intro a b h
    apply e.injective
    rcases ha : e a with ⟨⟨g,t⟩,z⟩
    rcases hb : e b with ⟨⟨g',t'⟩,z'⟩
    have he := h
    rw [← e.symm_apply_apply a, ← e.symm_apply_apply b, ha, hb,
      scheduledRoleIndex_at, scheduledRoleIndex_at] at he
    have H := scheduledFreeSlot_injective mask j hs
      (a₁ := ((g,t),r.1,r.2,roleAddr mask j z)) (a₂ := ((g',t'),r.1,r.2,roleAddr mask j z')) he
    have H₁ := congrArg Prod.fst H
    have H₂ := (roleAddr mask j).injective (congrArg (fun q : Slice mask j × C mask j => q.2.2.2) H)
    exact Prod.ext H₁ H₂

/-- The query payload on a role is the actual shift weight, encoded as a
signed numerator of magnitude one over denominator two. -/
def scheduledQuery (b : Fin (walshShiftCount k)) (d : Fin (p k + 1)) : HermiteFraction :=
  ((decide (beta k b (d.cast (queries_eq k)) = 0), [true]), [false,true])

@[simp] theorem scheduledQuery_value (b : Fin (walshShiftCount k)) (d : Fin (p k + 1)) :
    hermiteFractionValue (scheduledQuery b d) = queryWeight k b (d.cast (queries_eq k)) := by
  unfold scheduledQuery queryWeight
  generalize beta k b (d.cast (queries_eq k)) = z
  fin_cases z <;> decide +kernel

private def scheduledRolePacket (hs : (sh mask j).level = 1) (r : RoleKey k)
    (x : Fin (N mask j) → Record k) : XorInput (W k) :=
  ⟨sh mask j, by omega, (geometry mask j).2.2, fun n =>
    if h : n < LaneCount (predAxes k) (W k) (sh mask j) then
      cast (congrArg Dusk.Grain (geometry mask j).1.symm) (x (scheduledRoleIndex mask j hs r ⟨n,h⟩))
    else cast (congrArg Dusk.Grain (geometry mask j).1.symm) (default : Record k)⟩

set_option maxHeartbeats 2000000 in
private theorem scheduledRolePacket_row (hs : (sh mask j).level = 1) (r : RoleKey k)
    (x : Fin (N mask j) → Record k) (g : Fin (groups (W k) (sh mask j)))
    (t : Fin (sh mask j).suff) (z : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)) :
    let P := scheduledRolePacket mask j hs r x
    cast (congrArg Dusk.Grain (show P.shape.w = componentBits k from (geometry mask j).1)) (P.row (FlatWalshNode.rowPos (predAxes k) (sh mask j) g z t)) =
      x (scheduledFreeSlot mask j hs (g,t) (r.1,r.2,roleAddr mask j z)) := by
  intro P
  let hl : 0 < (sh mask j).level := by omega
  let n := (FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl).symm ((g,t),z)
  rw [← FlatWalshNode.laneChart_symm_val (predAxes k) (W k) _ hl g t z]
  change cast (congrArg Dusk.Grain (geometry mask j).1)
    (if h : n.val < LaneCount (predAxes k) (W k) (sh mask j) then
      cast (congrArg Dusk.Grain (geometry mask j).1.symm) (x (scheduledRoleIndex mask j hs r ⟨n,h⟩))
    else cast (congrArg Dusk.Grain (geometry mask j).1.symm) (default : Record k)) = _
  rw [dite_eq_left n.isLt]
  change cast _ (cast _ (x (scheduledRoleIndex mask j hs r n))) = _
  rw [cast_cast, cast_eq, scheduledRoleIndex_at]

private abbrev ScheduledWire := LiveWire × List (List Dusk.Pair)

set_option maxHeartbeats 2000000 in
private theorem scheduledRolePacket_serialize (hs : (sh mask j).level = 1) (r : RoleKey k)
    (x : Fin (N mask j) → Record k) :
    packed (a := predAxes k) (scheduledRolePacket mask j hs r x) =
      ((work (predAxes k) (W k)).header (sh mask j), [walshPieceProgBank (x ∘ scheduledRoleIndex mask j hs r)]) := by
  rw [packet_flat, laneFlat_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext n
  change Fin (LaneCount (predAxes k) (W k) (sh mask j)) at n
  change @Dusk.mark (sh mask j).w (if h : n.val < LaneCount (predAxes k) (W k) (sh mask j) then
      cast (congrArg Dusk.Grain (geometry mask j).1.symm) (x (scheduledRoleIndex mask j hs r ⟨n,h⟩))
    else cast (congrArg Dusk.Grain (geometry mask j).1.symm) (default : Record k)) =
      Dusk.mark (x (scheduledRoleIndex mask j hs r n))
  rw [dite_eq_left n.isLt]
  exact mark_cast (geometry mask j).1.symm _

private def scheduledSignedInput (hs : (sh mask j).level = 1) (v w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k)) (d : Fin (p k + 1))
    (src acc : Fin (N mask j) → Record k) : SignedInput (predAxes k) (W k) :=
  ⟨scheduledRolePacket mask j hs (v,b) src, k, (geometry mask j).1,
    acc ∘ scheduledRoleIndex mask j hs (w,b), fun _ => scheduledQuery b d⟩

private def roleFrame {r n : ℕ} (e₁ e₂ : Fin r ↪ Fin n) (H : LiveWire) (B : PhaseBank) (q : List HermiteFraction)
    (z : List Dusk.Pair × List Dusk.Pair) :
    (ScheduledWire × ((PhaseBank × List HermiteFraction) × List Dusk.Pair)) ×
      (List Dusk.Pair × List Dusk.Pair) :=
  (((H, [List.ofFn fun a => pick (e₁ a) z.1]), ((B,q), List.ofFn fun a => pick (e₂ a) z.2)),
    (z.1, List.ofFn fun a => pick (parkIdx e₂ a).val z.2))

private theorem roleFrame_easy {r n : ℕ} (e₁ e₂ : Fin r ↪ Fin n) (H : LiveWire) (B : PhaseBank)
    (q : List HermiteFraction) : Easy (roleFrame e₁ e₂ H B q) := by
  have g₁ : Easy (fun z : List Dusk.Pair × List Dusk.Pair => List.ofFn fun a => pick (e₁ a) z.1) := Easy.fst.compose (Toom.easy_ofFn _ (fun a => pick_easy (e₁ a)))
  have g₂ : Easy (fun z : List Dusk.Pair × List Dusk.Pair => List.ofFn fun a => pick (e₂ a) z.2) := Easy.snd.compose (Toom.easy_ofFn _ (fun a => pick_easy (e₂ a)))
  have g₃ : Easy (fun z : List Dusk.Pair × List Dusk.Pair => List.ofFn fun a => pick (parkIdx e₂ a).val z.2) := Easy.snd.compose (Toom.easy_ofFn _ (fun a => pick_easy (parkIdx e₂ a).val))
  exact ((Easy.const H).pair ((g₁.pair (Easy.const [])).compose Easy.cons)).pair
    ((Easy.const (B,q)).pair g₂) |>.pair (Easy.fst.pair g₃)

private def roleRestore {r n : ℕ} (e : Fin r ↪ Fin n)
    (z : (ScheduledWire × ScheduledWire) × (List Dusk.Pair × List Dusk.Pair)) :=
  (z.2.1, returnLane e (z.1.1.2.headD [],z.2.2))

private theorem roleRestore_easy {r n : ℕ} (e : Fin r ↪ Fin n) : Easy (roleRestore e) :=
  (Easy.snd.compose Easy.fst).pair
    ((((Easy.fst.compose Easy.fst).compose Easy.snd |>.compose (Iter.leader [])).pair
      (Easy.snd.compose Easy.snd)).compose (returnLane_easy e))

private theorem roleRestore_bank {r n k : ℕ} (e : Fin r ↪ Fin n) (H : LiveWire)
    (src acc : Fin n → Record k) (y : Fin r → Record k) (P : ScheduledWire) :
    roleRestore e (((H,[walshPieceProgBank y]),P), (walshPieceProgBank src,parkBank e acc)) =
      (walshPieceProgBank src,walshPieceProgBank (rejoinLane e acc y)) := by
  apply Prod.ext
  · rfl
  apply congrArg List.ofFn
  funext j
  by_cases h : ∃ a, e a = j
  · simp [rejoinLane, h, pick, walshPieceProgBank, Iter.entry]
  · simp only [rejoinLane, dite_eq_right h, pick, walshPieceProgBank, parkBank, parkIdx, Iter.entry]
    exact congrArg (fun a : Park e => Dusk.mark (acc a.val)) ((Fintype.equivFin (Park e)).symm_apply_apply ⟨j,h⟩)

private theorem rejoinLane_hit {r n k : ℕ} (e : Fin r ↪ Fin n)
    (x : Fin n → Record k) (y : Fin r → Record k) (a : Fin r) :
    rejoinLane e x y (e a) = y a := by
  have h : ∃ a', e a' = e a := ⟨a,rfl⟩
  have he : Classical.choose h = a := e.injective (Classical.choose_spec h)
  unfold rejoinLane
  rw [dite_eq_left h, he]

private theorem bankSwap_easy : Easy (Prod.swap (α := List Dusk.Pair) (β := List Dusk.Pair)) := Easy.exchange

private theorem freeSigned_valid (neg : Bool) (q r : HermiteFraction)
    (hq : hermiteFractionValid q) (hr : hermiteFractionValid r) :
    hermiteFractionValid (signedWeight neg q r) :=
  hermiteFractionMul_valid q r hq hr

private theorem scheduledQuery_valid (b : Fin (walshShiftCount k)) (d : Fin (p k+1)) :
    hermiteFractionValid (scheduledQuery b d) := by
  change 0 < Bits.value [false,true]
  decide

private theorem freeSigned_abs (neg : Bool) (q r : HermiteFraction) :
    |(hermiteFractionValue (signedWeight neg q r) : ℝ)| =
      |(hermiteFractionValue q : ℝ)| * |(hermiteFractionValue r : ℝ)| := by
  rw [signedWeight_value, Rat.cast_mul, abs_mul, Rat.cast_mul, abs_mul]
  cases neg <;> norm_num

private theorem scheduledQuery_abs (b : Fin (walshShiftCount k)) (d : Fin (p k+1)) :
    |(hermiteFractionValue (scheduledQuery b d) : ℝ)| = 1 / 2 := by
  rw [scheduledQuery_value]
  simp [queryWeight, abs_mul, abs_pow]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 512 in
/-- A streamed MAC on an already-reached source and live accumulator.
The full serialized source is parked; only the selected destination role changes. -/
theorem scheduledStreamedMiddle (hs : (sh mask j).level = 1) (f : Rect k)
    (d : Fin (p k + 1)) (v w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (hv : v ∈ bitSources f.val) (hw : w ∈ bitTargets f.val) (rect : HermiteFraction)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena)
    (src acc : Bank (I := I) (precision := k) mask j) :
    ∃ (y : Bank (I := I) (precision := k) mask j) (ticks room : I → ℕ),
      BoundedTask ticks room
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (acc i)))
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (y i))) ∧
      (∀ i n, (¬ ∃ a, scheduledRoleIndex mask j hs (w,b) a = n) → y i n = acc i n) ∧
      ∀ (i : I) (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
        (u : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)),
        let hl : 0 < (sh mask j).level := by omega
        let a := (FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl).symm ((g,t),u)
        let old := acc i (scheduledRoleIndex mask j hs (w,b) a)
        let e := (axes_eq k).trans (succAxes k).symm
        let h := (predAxes k+1)^((sh mask j).level-1)
        let un : Addr (predAxes k+1) h ≃ Addr (WalshFilmAxes k (p k)) h :=
          Equiv.cast (congrArg (fun n => Addr n h) e.symm)
        ∃ (q : HermiteFraction) (x : Record k),
          y i (scheduledRoleIndex mask j hs (w,b) a) = walshGrainMulAdd q x old ∧
          (hermiteFractionValid rect → hermiteFractionValid q) ∧
          |(hermiteFractionValue q : ℝ)| = |(hermiteFractionValue rect : ℝ)| / 2 ∧
          (∃ u', x = src i (scheduledFreeSlot mask j hs (g,t) (v,b,roleAddr mask j u')) ∧
            ∀ z, (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect) *
              oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h) (un u) z =
              if z = un u' then hermiteFractionValue q else 0) ∧
          ∀ value : Record k → ℚ,
            hermiteFractionValue q * value x + value old =
              (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect) *
                (oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h) *ᵥ
                  (fun t' => value (src i (scheduledFreeSlot mask j hs (g,t)
                    (v,b,roleAddr mask j (un.symm t')))))) (un u) + value old := by
  let e := (axes_eq k).trans (succAxes k).symm
  obtain ⟨phase,x,T,S,_,run,exactMAC⟩ := selected_signed_task (p k) f d hw hv e cost fit routes rect
    (fun z => Finset.univ.sup (fun a => fractionWidth (z.query a)))
    (fun z a => Finset.le_sup (f := fun a => fractionWidth (z.query a)) (Finset.mem_univ a))
  let z (i : I) := scheduledSignedInput mask j hs v w b d (src i) (acc i)
  let E := scheduledRoleEmbedding mask j hs (w,b)
  let D := scheduledRoleEmbedding mask j hs (v,b)
  let H := (work (predAxes k) (W k)).header (sh mask j)
  let q (i : I) (a : Fin (LaneCount (predAxes k) (W k) (sh mask j))) :=
    signedWeight (columnNegative (freePhaseEval phase)
      (cast (congrArg (fun n => Addr n ((predAxes k+1)^((sh mask j).level-1))) e.symm)
        ((FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) (by omega) a).2)))
      (scheduledQuery b d) rect
  let Y (i : I) (a : Fin (LaneCount (predAxes k) (W k) (sh mask j))) :=
    walshGrainMulAdd (q i a) (x (z i) a) ((z i).accum a)
  let y (i : I) := rejoinLane E (acc i) (Y i)
  let parked (i : I) := (walshPieceProgBank (src i), parkBank E (acc i))
  let packet (i : I) := packed (a := predAxes k) (z i).source
  let input (i : I) := (packet i, (((walshQuadraticRows phase, rect), List.ofFn (z i).query), walshPieceProgBank (z i).accum))
  let output (i : I) := ((H,[walshPieceProgBank (Y i)]),packet i)
  have prep := (BoundedTask.of_time (roleFrame_easy D E H (walshQuadraticRows phase,rect)
    (List.ofFn fun _ : Fin (LaneCount (predAxes k) (W k) (sh mask j)) => scheduledQuery b d))).on
      (fun i : I => (walshPieceProgBank (src i), walshPieceProgBank (acc i)))
  have prepOut (i : I) : send (roleFrame D E H (walshQuadraticRows phase,rect)
      (List.ofFn fun _ : Fin (LaneCount (predAxes k) (W k) (sh mask j)) => scheduledQuery b d)
      (walshPieceProgBank (src i),walshPieceProgBank (acc i))) = send (input i,parked i) := by
    change _ = send ((packed (a := predAxes k) (scheduledRolePacket mask j hs (v,b) (src i)), _),_)
    rw [scheduledRolePacket_serialize]
    simp [roleFrame, pick, parkBank, walshPieceProgBank, Iter.entry, z, scheduledSignedInput, parked, H, D, E, scheduledRoleEmbedding, Function.comp_apply]
    repeat' constructor
  have restore := (BoundedTask.of_time (roleRestore_easy E)).on (fun i => (output i,parked i))
  have restoreOut (i : I) : send (roleRestore E (output i,parked i)) =
      send (walshPieceProgBank (src i),walshPieceProgBank (y i)) :=
    congrArg send (roleRestore_bank E H (src i) (acc i) (Y i) (packet i))
  have body := ((prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) prepOut).compose
    ((run.on z).left (fun i => send (parked i)))).compose
      (restore.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) restoreOut)
  refine ⟨y,_,_,body,?_,?_⟩
  · intro i n hn
    exact dite_eq_right hn
  · intro i g t u hl a old ee h un
    have hh := exactMAC (z i) g t u
    dsimp only at hh
    let u' : FlatWalshNode.NodeAddress (predAxes k) (sh mask j) := Classical.choose hh.1
    have H₁ := Classical.choose_spec hh.1
    have hx := H₁.1
    have hr := H₁.2.2
    have hm := hh.2
    refine ⟨q i a, x (z i) a, ?_, ?_, ?_, ?_, ?_⟩
    · exact rejoinLane_hit E (acc i) (Y i) a
    · intro hv
      dsimp only [q]
      exact freeSigned_valid _ _ _ (scheduledQuery_valid b d) hv
    · dsimp only [q]
      rw [freeSigned_abs, scheduledQuery_abs]
      ring
    · refine ⟨u', hx.trans (scheduledRolePacket_row mask j hs (v,b) (src i) g t u'), ?_⟩
      intro t'
      have hr' := hr t'
      change oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h) (un u) t' = _ at hr'
      by_cases he : t' = un u'
      · rw [ite_eq_left he]
        have hr'' : oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h) (un u) t' =
            freeBridgeSign (freePhaseEval phase) (un u) := hr'.trans (ite_eq_left he)
        have hh : hermiteFractionValue (q i a) = freeBridgeSign (freePhaseEval phase) (un u) *
            (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect) := by
          dsimp only [q, a]
          rw [signedWeight_value, columnNegative_sign, Equiv.apply_symm_apply, scheduledQuery_value]
          rfl
        rw [hr'', hh]
        ring
      · rw [ite_eq_right he, hr'.trans (ite_eq_right he), mul_zero]
    · intro value
      specialize hm value
      change hermiteFractionValue (q i a) * value (x (z i) a) + value old = _ at hm
      simp only [z, scheduledSignedInput, scheduledQuery_value] at hm
      have hrow : (fun t' => value (saved (z i) (z i).source.row
          (FlatWalshNode.rowPos (predAxes k) (sh mask j) g (un.symm t') t))) =
          (fun t' => value (src i (scheduledFreeSlot mask j hs (g,t)
            (v,b,roleAddr mask j (un.symm t'))))) := by
        funext t'
        exact congrArg value (scheduledRolePacket_row mask j hs (v,b) (src i) g t (un.symm t'))
      refine hm.trans ?_
      change (_ * ((oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h)) *ᵥ _) (un u) + _) = _
      exact congrArg (fun row => (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect) *
        ((oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h)) *ᵥ row) (un u) + value old) hrow

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxSize 512 in
/-- One scheduled source role, one streamed contribution to a reached target
role, then that role's target endpoint. The original source bank is returned
as a spectator. The target endpoint acts on the accumulator *after* the MAC;
callers folding multiple contributions must postpone that endpoint until the
last contribution. Budgets here are local, not the sharp grouped price. -/
theorem scheduledStreamedRole (hs : (sh mask j).level = 1) (f : Rect k)
    (d : Fin (p k + 1)) (v w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (hv : v ∈ bitSources f.val) (hw : w ∈ bitTargets f.val) (rect : HermiteFraction)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena)
    (src acc : Bank (I := I) (precision := k) mask j) :
    let source := emitGeneratedSource mask j hs f v b src
    ∃ (y : Bank (I := I) (precision := k) mask j) (ticks room : I → ℕ),
      let target := emitGeneratedTarget mask j hs f w b y
      BoundedTask ticks room
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (acc i)))
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank ((target.code.trajectory i).final))) ∧
      (∀ i n, (¬ ∃ a, scheduledRoleIndex mask j hs (w,b) a = n) → y i n = acc i n) ∧
      ∀ (i : I) (g : Fin (groups (W k) (sh mask j))) (t : Fin (sh mask j).suff)
        (u : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)),
        let hl : 0 < (sh mask j).level := by omega
        let a := (FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl).symm ((g,t),u)
        let old := acc i (scheduledRoleIndex mask j hs (w,b) a)
        let e := (axes_eq k).trans (succAxes k).symm
        let h := (predAxes k+1)^((sh mask j).level-1)
        let un : Addr (predAxes k+1) h ≃ Addr (WalshFilmAxes k (p k)) h :=
          Equiv.cast (congrArg (fun n => Addr n h) e.symm)
        ∃ (q : HermiteFraction) (x : Record k),
          y i (scheduledRoleIndex mask j hs (w,b) a) = walshGrainMulAdd q x old ∧
          ∀ value : Record k → ℚ,
            hermiteFractionValue q * value x + value old =
              (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue rect) *
                (oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h) *ᵥ
                  (fun t' => value (source.out i (scheduledFreeSlot mask j hs (g,t)
                    (v,b,roleAddr mask j (un.symm t')))))) (un u) + value old := by
  intro source
  obtain ⟨y,T,S,body,miss,hit⟩ := scheduledStreamedMiddle mask j hs f d v w b hv hw rect
    cost fit routes source.out acc
  let target := emitGeneratedTarget mask j hs f w b y
  have runSource : BoundedTask source.ticks source.room
      (fun i => send (walshPieceProgBank (src i))) (fun i => send (walshPieceProgBank (source.out i))) :=
    ⟨_,source.code.runs⟩
  have runTarget : BoundedTask target.ticks target.room
      (fun i => send (walshPieceProgBank (y i)))
      (fun i => send (walshPieceProgBank ((target.code.trajectory i).final))) :=
    ⟨_,target.code.runs_trajectory⟩
  let swap := BoundedTask.of_time bankSwap_easy
  have first := (runSource.left (fun i => send (walshPieceProgBank (acc i)))).left
    (fun i => send (walshPieceProgBank (src i)))
  have middle := (body.left (fun i => send (walshPieceProgBank (src i)))).compose
    ((BoundedTask.of_time ((Easy.fst.compose Easy.snd).pair Easy.snd : Easy
      (fun a : (List Dusk.Pair × List Dusk.Pair) × List Dusk.Pair => (a.1.2,a.2)))).on
        (fun i => ((walshPieceProgBank (source.out i),walshPieceProgBank (y i)),walshPieceProgBank (src i))))
  have full := ((((BoundedTask.of_time (Easy.identity.pair Easy.fst : Easy
    (fun a : List Dusk.Pair × List Dusk.Pair => (a,a.1)))).on
      (fun i => (walshPieceProgBank (src i),walshPieceProgBank (acc i)))).compose first).compose middle).compose
      ((runTarget.left (fun i => send (walshPieceProgBank (src i)))).compose
        (swap.on (fun i => (walshPieceProgBank ((target.code.trajectory i).final),walshPieceProgBank (src i)))))
  refine ⟨y,_,_,full,miss,?_⟩
  intro i g t u
  obtain ⟨q,x,he,_,_,_,hr⟩ := hit i g t u
  exact ⟨q,x,he,hr⟩

/-- Each contribution fixes only the geometry and the four control indices,
not the source or the evolving destination contents. -/
abbrev ScheduledMiddleEntry (f : Rect k) := Fin (p k + 1) ×
  {v : WalshFilmLabel k // v ∈ bitSources f.val} ×
  {w : WalshFilmLabel k // w ∈ bitTargets f.val} × Fin (walshShiftCount k)

/-- The selected contribution at a physical row; zero off the scheduled role. -/
def scheduledMiddleTerm (hs : (sh mask j).level = 1) (f : Rect k)
    (rect : HermiteFraction) (e : ScheduledMiddleEntry f) (s : Fin (N mask j) → ℚ)
    (n : Fin (N mask j)) : ℚ :=
  if hn : ∃ a, scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2) a = n then
    let hl : 0 < (sh mask j).level := by omega
    let c := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl (Classical.choose hn)
    let h := (predAxes k+1)^((sh mask j).level-1)
    let un : Addr (predAxes k+1) h ≃ Addr (WalshFilmAxes k (p k)) h :=
      Equiv.cast (congrArg (fun a => Addr a h) ((axes_eq k).trans (succAxes k).symm).symm)
    (queryWeight k e.2.2.2 (e.1.cast (queries_eq k)) * hermiteFractionValue rect) *
      (oneRow (((walshFreeKernelFactors (p k) f).middle e.1 e.2.2.1.val e.2.1.val).eval h) *ᵥ
        (fun z => s (scheduledFreeSlot mask j hs c.1
          (e.2.1.val,e.2.2.2,roleAddr mask j (un.symm z))))) (un c.2)
  else 0

/-- The same scheduled row formula, with its rational matrix acting on complex records. -/
def scheduledMiddleComplex (hs : (sh mask j).level = 1) (f : Rect k)
    (rect : HermiteFraction) (e : ScheduledMiddleEntry f) (s : Fin (N mask j) → ℂ)
    (n : Fin (N mask j)) : ℂ :=
  if hn : ∃ a, scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2) a = n then
    let hl : 0 < (sh mask j).level := by omega
    let c := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl (Classical.choose hn)
    let h := (predAxes k+1)^((sh mask j).level-1)
    let un : Addr (predAxes k+1) h ≃ Addr (WalshFilmAxes k (p k)) h :=
      Equiv.cast (congrArg (fun a => Addr a h) ((axes_eq k).trans (succAxes k).symm).symm)
    ∑ z, (((queryWeight k e.2.2.2 (e.1.cast (queries_eq k)) * hermiteFractionValue rect) *
        oneRow (((walshFreeKernelFactors (p k) f).middle e.1 e.2.2.1.val e.2.1.val).eval h) (un c.2) z : ℚ) : ℂ) *
      s (scheduledFreeSlot mask j hs c.1 (e.2.1.val,e.2.2.2,roleAddr mask j (un.symm z)))
  else 0

private abbrev freeCoeff (q : HermiteFraction) : ℂ := ((hermiteFractionValue q : ℝ) : ℂ)
private abbrev freeMass (q : HermiteFraction) : ℝ := |(hermiteFractionValue q : ℝ)| / 2

set_option maxHeartbeats 3000000 in
private theorem scheduledMiddleTerm_slot (hs : (sh mask j).level = 1) (f : Rect k)
    (q : HermiteFraction) (e : ScheduledMiddleEntry f) (s : Fin (N mask j) → ℚ)
    (a : Slice mask j) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (u : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)) :
    scheduledMiddleTerm mask j hs f q e s (scheduledFreeSlot mask j hs a (w,b,roleAddr mask j u)) =
      if (e.2.2.1.val,e.2.2.2) = (w,b) then
        let h := (predAxes k+1)^((sh mask j).level-1)
        let un : Addr (predAxes k+1) h ≃ Addr (WalshFilmAxes k (p k)) h :=
          Equiv.cast (congrArg (fun a => Addr a h) ((axes_eq k).trans (succAxes k).symm).symm)
        (queryWeight k b (e.1.cast (queries_eq k)) * hermiteFractionValue q) *
          (oneRow (((walshFreeKernelFactors (p k) f).middle e.1 w e.2.1.val).eval h) *ᵥ
            (fun z => s (scheduledFreeSlot mask j hs a
              (e.2.1.val,b,roleAddr mask j (un.symm z))))) (un u)
      else 0 := by
  let hl : 0 < (sh mask j).level := by omega
  let chart := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl
  let l := chart.symm (a,u)
  let r : RoleKey k := (e.2.2.1.val,e.2.2.2)
  let n := scheduledFreeSlot mask j hs a (w,b,roleAddr mask j u)
  have here : scheduledRoleIndex mask j hs (w,b) l = n :=
    scheduledRoleIndex_at mask j hs (w,b) a.1 a.2 u
  by_cases hr : r = (w,b)
  · have hh : scheduledRoleIndex mask j hs r l = n := hr ▸ here
    have he : ∃ t, scheduledRoleIndex mask j hs r t = n := ⟨l,hh⟩
    have hl' : Classical.choose he = l := (scheduledRoleEmbedding mask j hs r).injective
      ((Classical.choose_spec he).trans hh.symm)
    have hchart : chart (Classical.choose he) = (a,u) := by rw [hl', Equiv.apply_symm_apply]
    have hr₁ : r.1 = w := congrArg Prod.fst hr
    have hr₂ : r.2 = b := congrArg Prod.snd hr
    change scheduledMiddleTerm mask j hs f q e s n = if r = (w,b) then _ else _
    unfold scheduledMiddleTerm
    rw [dite_eq_left he, ite_eq_left hr]
    dsimp only
    rw [show FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl (Classical.choose he) = (a,u) from hchart]
    change (queryWeight k r.2 _ * _) * (oneRow (((walshFreeKernelFactors (p k) f).middle _ r.1 _).eval _) *ᵥ
      (fun z => s (scheduledFreeSlot mask j hs a (_,r.2,_)))) _ = _
    rw [hr₁, hr₂]
  · have he : ¬ ∃ t, scheduledRoleIndex mask j hs r t = n := by
      rintro ⟨t,ht⟩
      rcases hc : chart t with ⟨a',u'⟩
      have hh : scheduledRoleIndex mask j hs r t = scheduledFreeSlot mask j hs a' (r.1,r.2,roleAddr mask j u') := by
        rw [← chart.symm_apply_apply t, hc]
        exact scheduledRoleIndex_at mask j hs r a'.1 a'.2 u'
      have h := scheduledFreeSlot_injective mask j hs (a₁ := (a',r.1,r.2,roleAddr mask j u')) (a₂ := (a,w,b,roleAddr mask j u)) (hh.symm.trans ht)
      exact hr (congrArg (fun x : Slice mask j × C mask j => (x.2.1,x.2.2.1)) h)
    change scheduledMiddleTerm mask j hs f q e s n = if r = (w,b) then _ else _
    rw [scheduledMiddleTerm, dite_eq_right he, ite_eq_right hr]

private theorem middleCast {a b c l : ℕ} (e : c = b) (e' : a = b)
    (P : Plan c 1 1) (s : Addr b (b^l) → ℚ) (u : Addr a (a^l)) :
    let un : Addr a (a^l) ≃ Addr c (a^l) := Equiv.cast (congrArg (fun n => Addr n (a^l)) (e.trans e'.symm).symm)
    let dst : Addr a (a^l) ≃ Addr b (b^l) := Equiv.cast (congrArg (fun n => Addr n (n^l)) e')
    let frm : Addr c (b^l) ≃ Addr b (b^l) := Equiv.cast (congrArg (fun n => Addr n (b^l)) e)
    (oneRow (P.eval (a^l)) *ᵥ (fun z => s (dst (un.symm z)))) (un u) =
      (oneRow (P.eval (b^l)) *ᵥ (fun z => s (frm z))) (frm.symm (dst u)) := by
  subst b
  subst c
  rfl

set_option maxHeartbeats 700000 in
/-- The streamed control enumeration gives the same middle sum as the free
rectangle factors, not a distinct rational approximation to the MACs. -/
theorem scheduledMiddleSum_rows (hs : (sh mask j).level = 1) (f : Rect k)
    (q : HermiteFraction) (s : Fin (N mask j) → ℚ) (a : Slice mask j)
    (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (u : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)) :
    ((Finset.univ.toList : List (ScheduledMiddleEntry f)).map
      (fun e => scheduledMiddleTerm mask j hs f q e s (scheduledFreeSlot mask j hs a (w,b,roleAddr mask j u)))).sum =
      freeMiddleRows f q (fun v b z => s (scheduledFreeSlot mask j hs a (v,b,z))) w b (roleAddr mask j u) := by
  let h := (predAxes k+1)^((sh mask j).level-1)
  let un : Addr (predAxes k+1) h ≃ Addr (WalshFilmAxes k (p k)) h :=
    Equiv.cast (congrArg (fun a => Addr a h) ((axes_eq k).trans (succAxes k).symm).symm)
  let term (d : Fin (p k+1)) (v : WalshFilmLabel k) :=
    (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue q) *
      (oneRow (((walshFreeKernelFactors (p k) f).middle d w v).eval h) *ᵥ
        (fun z => s (scheduledFreeSlot mask j hs a (v,b,roleAddr mask j (un.symm z))))) (un u)
  have he (e : ScheduledMiddleEntry f) :
      scheduledMiddleTerm mask j hs f q e s (scheduledFreeSlot mask j hs a (w,b,roleAddr mask j u)) =
        if (e.2.2.1.val,e.2.2.2) = (w,b) then term e.1 e.2.1.val else 0 :=
    scheduledMiddleTerm_slot mask j hs f q e s a w b u
  simp only [he, Finset.sum_map_toList, Fintype.sum_prod_type]
  by_cases hw : w ∈ bitTargets f.val
  · let wt : {w : WalshFilmLabel k // w ∈ bitTargets f.val} := ⟨w,hw⟩
    have hb (t : {w : WalshFilmLabel k // w ∈ bitTargets f.val}) (b' : Fin (walshShiftCount k)) :
        (t.val,b') = (w,b) ↔ t = wt ∧ b' = b := by
      rw [Prod.mk.injEq]
      exact and_congr (Subtype.ext_iff (a1 := t) (a2 := wt)).symm Iff.rfl
    simp only [hb, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
      Finset.sum_const_zero]
    rw [freeMiddleRows, ite_eq_left hw]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro d _
    have huv : (Finset.univ : Finset {v : WalshFilmLabel k // v ∈ bitSources f.val}) =
        Finset.univ.subtype (fun v => v ∈ bitSources f.val) := by ext; simp
    rw [huv, Finset.sum_subtype_eq_sum_filter, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v ∈ bitSources f.val
    · simp only [hv, ite_true]
      exact congrArg (fun r => (queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue q) * r)
        (middleCast (l := (sh mask j).level - 1) (axes_eq k) (succAxes k)
          (((walshFreeKernelFactors (p k) f).middle d w v))
          (fun z => s (scheduledFreeSlot mask j hs a (v,b,z))) u)
    · simp [hv, mulVec, dotProduct]
  · have hb (t : {w : WalshFilmLabel k // w ∈ bitTargets f.val}) (b' : Fin (walshShiftCount k)) :
        (t.val,b') ≠ (w,b) := by
      intro H
      have H' : t.val = w := congrArg Prod.fst H
      exact hw (H' ▸ t.property)
    simp [hb, freeMiddleRows, hw]

#print axioms scheduledMiddleSum_rows

private abbrev ScheduledBanks (mask : Finset (Fin k)) (j : Fin (agenda mask).length) :=
  (Fin (N mask j) → Record k) × (Fin (N mask j) → Record k)

private def serialized (z : ScheduledBanks mask j) :=
  (walshPieceProgBank z.1, walshPieceProgBank z.2)

set_option maxHeartbeats 8000000 in
/-- A fixed finite program (straight-line unrolling of the control loop).
The induction is universally indexed by both input banks; in particular each
step's command works on the previous step's *reached* rounded destination.
The error list is chronological and records the local rounded-minus-exact
MAC defects, not an identification of rational and fixed-point arithmetic. -/
theorem scheduledStreamedFold (hs : (sh mask j).level = 1) (f : Rect k)
    (rect : HermiteFraction) {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena) (es : List (ScheduledMiddleEntry f)) :
    ∃ (y : ScheduledBanks mask j → Fin (N mask j) → Record k)
      (T S : ScheduledBanks mask j → ℕ)
      (err : ScheduledBanks mask j → (Record k → ℚ) → Fin (N mask j) → List ℚ),
      BoundedTask T S (fun z => send (serialized mask j z))
        (fun z => send (serialized mask j (z.1,y z))) ∧
      (∀ z value n, (err z value n).length = es.length) ∧
      (∀ z value n, value (y z n) = value (z.2 n) +
        (es.map (fun e => scheduledMiddleTerm mask j hs f rect e (value ∘ z.1) n)).sum +
        (err z value n).sum) ∧
      ∀ (z : ScheduledBanks mask j) (s : (Fin (N mask j) → ℂ) × (Fin (N mask j) → ℂ))
        (X Y D H : ℝ), hermiteFractionValid rect → 0 ≤ X → 0 ≤ D →
        (∀ n, ‖value k (z.1 n)‖ ≤ X) → (∀ n, ‖value k (z.2 n)‖ ≤ Y) →
        (∀ n, ‖value k (z.1 n) - s.1 n‖ ≤ D) → (∀ n, ‖value k (z.2 n) - s.2 n‖ ≤ H) →
        Y + es.length * (freeMass rect * X + freeEps k) ≤ (2 : ℝ)^(24*k) →
        (∀ n, ‖value k (y z n)‖ ≤ Y + es.length * (freeMass rect * X + freeEps k)) ∧
        (∀ n, ‖value k (y z n) - (s.2 n +
          (es.map (fun e => scheduledMiddleComplex mask j hs f rect e s.1 n)).sum)‖ ≤
          H + es.length * (freeMass rect * D + freeEps k)) := by
  induction es with
  | nil =>
    have idle := (BoundedTask.of_time (Easy.identity : Easy (fun z : List Dusk.Pair × List Dusk.Pair => z))).on
      (serialized mask j)
    refine ⟨Prod.snd, _, _, fun _ _ _ => [], idle, by simp, by simp, ?_⟩
    intro z s X Y D H _ _ _ _ ha _ he _
    simpa using And.intro ha he
  | cons e es ih =>
    obtain ⟨a,T,S,run,miss,hit⟩ := scheduledStreamedMiddle mask j hs f e.1 e.2.1.val
      e.2.2.1.val e.2.2.2 e.2.1.property e.2.2.1.property rect cost fit routes
      (Prod.fst : ScheduledBanks mask j → _) Prod.snd
    obtain ⟨y,T',S',err,rest,len,eq,bounds⟩ := ih
    let next (z : ScheduledBanks mask j) := (z.1,a z)
    let defect (z : ScheduledBanks mask j) (value : Record k → ℚ) (n : Fin (N mask j)) :=
      if hn : ∃ a, scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2) a = n then
        let hl : 0 < (sh mask j).level := by omega
        let c := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl (Classical.choose hn)
        let qx := Classical.choose (hit z c.1.1 c.1.2 c.2)
        let xx := Classical.choose (Classical.choose_spec (hit z c.1.1 c.1.2 c.2))
        value (walshGrainMulAdd qx xx (z.2 n)) - (hermiteFractionValue qx * value xx + value (z.2 n))
      else 0
    refine ⟨y ∘ next,_,_,fun z value n => defect z value n :: err (next z) value n,
      run.compose (rest.on next), ?_, ?_, ?_⟩
    · intro z value n
      simp [len]
    · intro z value n
      have localEq : value (a z n) = value (z.2 n) +
          scheduledMiddleTerm mask j hs f rect e (value ∘ z.1) n + defect z value n := by
        by_cases hn : ∃ a, scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2) a = n
        · simp only [defect, dite_eq_left hn]
          let hl : 0 < (sh mask j).level := by omega
          let chart := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl
          let c := chart (Classical.choose hn)
          have hc : ((c.1.1,c.1.2),c.2) = c := rfl
          have hi : scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2)
              (chart.symm ((c.1.1,c.1.2),c.2)) = n := by
            rw [hc, Equiv.symm_apply_apply]
            exact Classical.choose_spec hn
          let qx := Classical.choose (hit z c.1.1 c.1.2 c.2)
          let xx := Classical.choose (Classical.choose_spec (hit z c.1.1 c.1.2 c.2))
          have H := Classical.choose_spec (Classical.choose_spec (hit z c.1.1 c.1.2 c.2))
          let idx := scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2)
            (chart.symm ((c.1.1,c.1.2),c.2))
          have hround : a z idx = walshGrainMulAdd qx xx (z.2 idx) := H.1
          have hround' : a z n = walshGrainMulAdd qx xx (z.2 n) :=
            (congrArg (a z) hi).symm.trans (hround.trans (congrArg (fun m => walshGrainMulAdd qx xx (z.2 m)) hi))
          let term := scheduledMiddleTerm mask j hs f rect e (value ∘ z.1) n
          have he : hermiteFractionValue qx * value xx + value (z.2 n) = term + value (z.2 n) := by
            have hx := H.2.2.2.2 value
            change hermiteFractionValue qx * value xx + value (z.2 idx) = _ at hx
            have hh := congrArg (fun m => value (z.2 m)) hi
            have ht : hermiteFractionValue qx * value xx + value (z.2 idx) = term + value (z.2 idx) := by
              dsimp only [term, scheduledMiddleTerm]
              rw [dite_eq_left hn]
              exact hx
            rwa [hh] at ht
          change value (a z n) = value (z.2 n) + term +
            (value (walshGrainMulAdd qx xx (z.2 n)) - (hermiteFractionValue qx * value xx + value (z.2 n)))
          rw [hround', he]
          ring
        · rw [miss z n hn]
          simp only [scheduledMiddleTerm, defect, dite_eq_right hn, add_zero]
      simp only [Function.comp_apply, List.map_cons, List.sum_cons]
      rw [eq (next z) value n]
      change value (a z n) + _ + _ = _
      rw [localEq]
      dsimp only [next]
      ring

    · intro z s X Y D H valid hX hD srcSize accSize srcErr accErr fit
      let m := freeMass rect
      let P := m * X + freeEps k
      let Q := m * D + freeEps k
      have hm : 0 ≤ m := by dsimp [m]; positivity
      have hε : 0 ≤ freeEps k := by positivity
      have hP : 0 ≤ P := add_nonneg (mul_nonneg hm hX) hε
      have hstep : Y + m * X ≤ (2 : ℝ)^(24*k) := by
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one] at fit
        change Y + ((es.length : ℝ) + 1) * P ≤ _ at fit
        nlinarith only [fit, mul_nonneg (show (0 : ℝ) ≤ es.length by positivity) hP, hε]
      have localBounds (n : Fin (N mask j)) :
          ‖value k (a z n)‖ ≤ Y + P ∧
          ‖value k (a z n) - (s.2 n + scheduledMiddleComplex mask j hs f rect e s.1 n)‖ ≤ H + Q := by
        by_cases hn : ∃ a, scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2) a = n
        · let hl : 0 < (sh mask j).level := by omega
          let chart := FlatWalshNode.laneChart (predAxes k) (W k) (sh mask j) hl
          let c := chart (Classical.choose hn)
          let idx := scheduledRoleIndex mask j hs (e.2.2.1.val,e.2.2.2) (chart.symm ((c.1.1,c.1.2),c.2))
          have hi : idx = n := by
            dsimp only [idx]; rw [show ((c.1.1,c.1.2),c.2) = c from rfl, Equiv.symm_apply_apply]
            exact Classical.choose_spec hn
          obtain ⟨q,x,hr,hvalid,hq,⟨u,hx,hrow⟩,_⟩ := hit z c.1.1 c.1.2 c.2
          change a z idx = walshGrainMulAdd q x (z.2 idx) at hr
          rw [hi] at hr
          let l := scheduledFreeSlot mask j hs c.1 (e.2.1.val,e.2.2.2,roleAddr mask j u)
          change x = z.1 l at hx
          have hc : ‖freeCoeff q‖ = m := (Complex.norm_real _).trans hq
          have hpre : ‖freeCoeff q * value k x + value k (z.2 n)‖ ≤ Y + m * X := by
            refine (norm_add_le ..).trans ?_
            rw [norm_mul, hc, hx]
            linarith only [mul_le_mul_of_nonneg_left (srcSize l) hm, accSize n]
          have err := walshFixedPointMulAdd_accuracy q x (z.2 n) (hvalid valid)
            (walshFixedPoint_headroom _ (hpre.trans hstep))
          have he : scheduledMiddleComplex mask j hs f rect e s.1 n = freeCoeff q * s.1 l := by
            dsimp only [scheduledMiddleComplex]
            rw [dite_eq_left hn]
            apply Eq.trans (Finset.sum_congr rfl (fun t _ => congrArg (fun r : ℚ => (r : ℂ) * _) (hrow t)))
            simp only [apply_ite (fun r : ℚ => (r : ℂ)), Rat.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq',
              Finset.mem_univ, ite_true, Equiv.symm_apply_apply, Complex.ofReal_ratCast]
            rfl
          rw [hr, he]
          constructor
          · refine (norm_le_norm_sub_add _ (freeCoeff q * value k x + value k (z.2 n))).trans ?_
            exact (add_le_add err hpre).trans_eq (by dsimp [P]; ring)
          · let pre := freeCoeff q * value k x + value k (z.2 n)
            rw [show value k (walshGrainMulAdd q x (z.2 n)) - (s.2 n + freeCoeff q * s.1 l) =
              (value k (walshGrainMulAdd q x (z.2 n)) - pre) +
                ((value k (z.2 n) - s.2 n) + freeCoeff q * (value k x - s.1 l)) by dsimp [pre]; ring]
            have hb : ‖(value k (z.2 n) - s.2 n) + freeCoeff q * (value k x - s.1 l)‖ ≤ H + m * D := by
              refine (norm_add_le ..).trans ?_
              rw [norm_mul, hc, hx]
              exact add_le_add (accErr n) (mul_le_mul_of_nonneg_left (srcErr l) hm)
            exact (norm_add_le ..).trans ((add_le_add err hb).trans_eq (by dsimp [Q,freeEps]; ring))
        · rw [miss z n hn]
          simp only [scheduledMiddleComplex, dite_eq_right hn, add_zero]
          exact ⟨(accSize n).trans (by linarith), (accErr n).trans
            (by dsimp [Q]; linarith only [mul_nonneg hm hD,hε])⟩
      let sn := (s.1, fun n => s.2 n + scheduledMiddleComplex mask j hs f rect e s.1 n)
      have nextFit : Y + P + es.length * P ≤ (2 : ℝ)^(24*k) := by
        convert fit using 1
        simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; ring
      obtain ⟨sz,er⟩ := bounds (next z) sn X (Y+P) D (H+Q) valid hX hD srcSize
        (fun n => (localBounds n).1) srcErr (fun n => (localBounds n).2) nextFit
      constructor
      · intro n
        exact (sz n).trans_eq (by simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; dsimp [P]; ring)
      · intro n
        convert er n using 1
        · simp only [Function.comp_apply, sn, List.map_cons, List.sum_cons]; congr 1 <;> ring
        · simp only [List.length_cons, Nat.cast_add, Nat.cast_one]; dsimp [Q]; ring


/-- Scalar precision contract for the two reached endpoint spines, every streamed
MAC prefix, and the final add-to-total. Endpoint costs count the actual words. -/
def scheduledFreePrecision (hs : (sh mask j).level = 1) (f : Rect k)
    (rect : HermiteFraction) (src total mid : Bank (I := I) (precision := k) mask j) : Prop :=
  let source := emitScheduledFreeSources mask j hs f src
  let target := emitScheduledFreeTargets mask j hs f mid
  let es : List (ScheduledMiddleEntry f) := Finset.univ.toList
  let F := freeEndFault mask j false f (scheduledFreeRoles k)
  let G := freeEndFault mask j true f (scheduledFreeRoles k)
  ∀ (i : I) (U A : ℝ), hermiteFractionValid rect →
    ‖freeVector (src i)‖ ≤ U → (∀ n, ‖value k (total i n)‖ ≤ A) →
    8 * (U + F) + 6 * freeEps k ≤ (2 : ℝ)^(24*k) →
    let M := (es.length : ℝ) * (freeMass rect * (U + F) + freeEps k)
    let B := Real.sqrt (N mask j) * M
    M ≤ (2 : ℝ)^(24*k) →
    8 * (B + G) + 6 * freeEps k ≤ (2 : ℝ)^(24*k) →
    A + B + G ≤ (2 : ℝ)^(24*k) →
    let sourceExact := source.action i (freeVector (src i))
    let midExact : Vector (N mask j) := WithLp.toLp 2 fun n =>
      (es.map fun e => scheduledMiddleComplex mask j hs f rect e sourceExact n).sum
    let targetReached := (target.code.trajectory i).final
    (∀ n, ‖value k (walshGrainMulAdd ((false,[true]),[true]) (targetReached n) (total i n))‖ ≤
      A + B + G + freeEps k) ∧
    (∀ n, ‖value k (walshGrainMulAdd ((false,[true]),[true]) (targetReached n) (total i n)) -
      (value k (total i n) + target.action i midExact n)‖ ≤
      G + Real.sqrt (N mask j) * ((es.length : ℝ) * (freeMass rect * F + freeEps k)) + freeEps k)

set_option maxHeartbeats 3000000 in
/-- Complete fixed-geometry level-one free rectangle. The source and target
sweeps run once apiece; the original operand and live total are separate
serialized banks, never assumed to fit into spectator slots of the grid.
The row equation describes the entire middle sum on the *reached* source;
endpoint actions and their rounded runs come from the same `Pass` objects. -/
theorem scheduledStreamedRectangle (hs : (sh mask j).level = 1) (f : Rect k)
    (rect : HermiteFraction) {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena)
    (src total : Bank (I := I) (precision := k) mask j) :
    let source := emitScheduledFreeSources mask j hs f src
    let es : List (ScheduledMiddleEntry f) := Finset.univ.toList
    let zero : Fin (N mask j) → Record k := fun _ => 0
    ∃ (mid : Bank (I := I) (precision := k) mask j) (T S : I → ℕ)
      (err : I → (Record k → ℚ) → Fin (N mask j) → List ℚ),
      let target := emitScheduledFreeTargets mask j hs f mid
      (∀ i, source.out i = (source.code.trajectory i).final ∧
        target.out i = (target.code.trajectory i).final) ∧
      BoundedTask T S
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (total i)))
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank fun n =>
          walshGrainMulAdd ((false,[true]),[true]) ((target.code.trajectory i).final n) (total i n))) ∧
      (∀ i value n, (err i value n).length = es.length) ∧
      (∀ i value (a : Slice mask j) w b (u : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)),
        let z := roleAddr mask j u
        let n := scheduledFreeSlot mask j hs a (w,b,z)
        value (mid i n) = value (zero n) +
          freeMiddleRows f rect (fun v b z => value (source.out i (scheduledFreeSlot mask j hs a (v,b,z)))) w b z +
          (err i value n).sum) ∧
      scheduledFreePrecision mask j hs f rect src total mid := by
  intro source es zero
  obtain ⟨y,T,S,err,fold,len,eq,bounds⟩ := scheduledStreamedFold mask j hs f rect cost fit routes es
  let inp (i : I) := (source.out i, zero)
  let mid (i : I) := y (inp i)
  let target := emitScheduledFreeTargets mask j hs f mid
  let spectator (i : I) := (walshPieceProgBank (src i), walshPieceProgBank (total i))
  let start := ((BoundedTask.of_time (Easy.fst.pair Easy.identity : Easy
    (fun z : List Dusk.Pair × List Dusk.Pair => (z.1,z)))).on spectator)
  have sourceRun : BoundedTask source.ticks source.room
      (fun i => send (walshPieceProgBank (src i))) (fun i => send (walshPieceProgBank (source.out i))) :=
    ⟨_,source.code.runs⟩
  let seed := (BoundedTask.of_time (Easy.identity.pair (Easy.const (walshPieceProgBank zero)) : Easy
    (fun z : List Dusk.Pair => (z,walshPieceProgBank zero)))).on (fun i => walshPieceProgBank (source.out i))
  let dropSource := (BoundedTask.of_time (Easy.snd : Easy
    (fun z : List Dusk.Pair × List Dusk.Pair => z.2))).on (fun i => serialized mask j (source.out i, mid i))
  have targetRun : BoundedTask target.ticks target.room
      (fun i => send (walshPieceProgBank (mid i))) (fun i => send (walshPieceProgBank ((target.code.trajectory i).final))) :=
    ⟨_,target.code.runs_trajectory⟩
  let through := (((start.compose (sourceRun.left (send ∘ spectator))).compose
    (seed.left (send ∘ spectator))).compose ((fold.on inp).left (send ∘ spectator))).compose
    ((dropSource.left (send ∘ spectator)).compose (targetRun.left (send ∘ spectator)))
  let one : HermiteFraction := ((false,[true]),[true])
  let coeffs := List.ofFn (fun _ : Fin (N mask j) => one)
  let plusFrame (z : List Dusk.Pair × List Dusk.Pair × List Dusk.Pair) :=
    ((coeffs,(z.1,z.2.2)),z.2.1)
  have frameEasy : Easy plusFrame := by unfold plusFrame; fun_prop
  have add := walshFixedPointSlice_bounded (I := I) (fun _ => k) (fun _ => N mask j) (fun _ => 3)
    (fun _ _ => one) (fun i => (target.code.trajectory i).final) total (fun _ _ => by decide)
  let frame := (BoundedTask.of_time frameEasy).on
    (fun i => (walshPieceProgBank ((target.code.trajectory i).final), spectator i))
  let swap := (BoundedTask.of_time bankSwap_easy).on (fun i =>
    (walshPieceProgBank (fun n => walshGrainMulAdd one ((target.code.trajectory i).final n) (total i n)),
      walshPieceProgBank (src i)))
  have full := through.compose ((frame.compose (add.left (fun i => send (walshPieceProgBank (src i))))).compose swap)
  refine ⟨mid,_,_,fun i => err (inp i), ?_,full,fun i => len (inp i),?_,?_⟩
  · intro i
    exact ⟨(source.code.trajectory_final i).symm,(target.code.trajectory_final i).symm⟩
  · intro i value a w b u z n
    have H := eq (inp i) value n
    rw [scheduledMiddleSum_rows mask j hs f rect (value ∘ source.out i) a w b u] at H
    exact H

  · intro i U A valid sourceSize totalSize sourceFit M B middleFit targetFit totalFit sourceExact midExact targetReached
    let F := freeEndFault mask j false f (scheduledFreeRoles k)
    let G := freeEndFault mask j true f (scheduledFreeRoles k)
    have hF := freeEndFault_nonneg mask j false f (scheduledFreeRoles k)
    have hU := (norm_nonneg _).trans sourceSize
    have hsErr : ‖freeVector (source.out i) - sourceExact‖ ≤ F :=
      endFold_fault mask j hs false f (scheduledFreeRoles k) src i U sourceSize sourceFit
    have hsSize : ‖freeVector (source.out i)‖ ≤ U + F := by
      refine (norm_le_norm_sub_add _ sourceExact).trans ?_
      have hn : ‖sourceExact‖ = ‖freeVector (src i)‖ :=
        endFold_isometry mask j hs false f (scheduledFreeRoles k) src i _
      linarith only [hsErr,hn,sourceSize]
    have hz : value k (0 : Record k) = 0 := by
      unfold FixedPoint.value Grid.meaning Grid.aspect Grid.toC Grid.lift
      simp
    obtain ⟨midSize,midErr⟩ := bounds (inp i) ((⇑sourceExact),fun _ => 0) (U+F) 0 F 0 valid
      (add_nonneg hU hF) hF (fun n => (PiLp.norm_apply_le _ n).trans hsSize)
      (by intro n; simp [inp,zero,hz]) (fun n => (PiLp.norm_apply_le _ n).trans hsErr)
      (by intro n; simp [inp,zero,hz]) (by simpa only [zero_add] using middleFit)
    have hM : 0 ≤ M := by
      have hm : 0 ≤ freeMass rect := by positivity
      exact mul_nonneg (by positivity) (add_nonneg (mul_nonneg hm (add_nonneg hU hF)) (by positivity))
    have hmSize : ‖freeVector (mid i)‖ ≤ B := by
      apply freeVector_bound _ M hM
      intro n
      change ‖value k (mid i n)‖ ≤ M
      simpa only [zero_add] using midSize n
    let D : ℝ := Real.sqrt (N mask j) * ((es.length : ℝ) * (freeMass rect * F + freeEps k))
    have hmErr : ‖freeVector (mid i) - midExact‖ ≤ D := by
      apply freeVector_bound _ _ (mul_nonneg (by positivity) (add_nonneg
        (mul_nonneg (by positivity : 0 ≤ freeMass rect) hF) (by positivity)))
      intro n
      change ‖value k (mid i n) - midExact n‖ ≤ _
      simpa only [zero_add] using midErr n
    have htErr : ‖freeVector (target.out i) - target.action i (freeVector (mid i))‖ ≤ G :=
      endFold_fault mask j hs true f (scheduledFreeRoles k) mid i B hmSize targetFit
    have htIso (v : Vector (N mask j)) : ‖target.action i v‖ = ‖v‖ :=
      endFold_isometry mask j hs true f (scheduledFreeRoles k) mid i v
    have htSize : ‖freeVector (target.out i)‖ ≤ B + G := by
      refine (norm_le_norm_sub_add _ (target.action i (freeVector (mid i)))).trans ?_
      rw [htIso]
      linarith only [htErr,hmSize]
    have htE : ‖freeVector (target.out i) - target.action i midExact‖ ≤ G + D := by
      rw [← sub_add_sub_cancel (freeVector (target.out i)) (target.action i (freeVector (mid i)))
        (target.action i midExact), ← map_sub]
      exact (norm_add_le ..).trans (add_le_add htErr (by simpa only [htIso] using hmErr))
    have htarget : targetReached = target.out i := target.code.trajectory_final i
    have hone : freeCoeff one = 1 := by
      norm_num [one, hermiteFractionValue, Grid.whole, Grid.tag]
    have htRow (n : Fin (N mask j)) : ‖value k (targetReached n)‖ ≤ B + G := by
      rw [htarget]
      exact (PiLp.norm_apply_le (freeVector (target.out i)) n).trans htSize
    have final (n : Fin (N mask j)) :
        ‖value k (walshGrainMulAdd one (targetReached n) (total i n)) -
          (value k (targetReached n) + value k (total i n))‖ ≤ freeEps k := by
      have hpre : ‖value k (targetReached n) + value k (total i n)‖ ≤ A + B + G := by
        refine (norm_add_le ..).trans ?_
        linarith only [totalSize n, htRow n]
      have he := walshFixedPointMulAdd_accuracy one (targetReached n) (total i n) (by change 0 < Bits.value [true]; decide)
        (walshFixedPoint_headroom _ (by change ‖freeCoeff one * _ + _‖ ≤ _; simpa only [hone,one_mul] using hpre.trans totalFit))
      simpa only [show ((hermiteFractionValue one : ℝ) : ℂ) = 1 from hone,one_mul] using he
    constructor
    · intro n
      refine (norm_le_norm_sub_add _ (value k (targetReached n) + value k (total i n))).trans ?_
      have hloc := norm_add_le (value k (targetReached n)) (value k (total i n))
      linarith only [final n, hloc, totalSize n, htRow n]
    · intro n
      change ‖value k (walshGrainMulAdd one (targetReached n) (total i n)) - _‖ ≤ G + D + _
      rw [show value k (walshGrainMulAdd one (targetReached n) (total i n)) -
          (value k (total i n) + target.action i midExact n) =
        (value k (walshGrainMulAdd one (targetReached n) (total i n)) -
          (value k (targetReached n) + value k (total i n))) +
          (value k (targetReached n) - target.action i midExact n) by ring]
      have hrow : ‖value k (targetReached n) - target.action i midExact n‖ ≤ G + D := by
        rw [htarget]
        exact (PiLp.norm_apply_le _ n).trans htE
      exact (norm_add_le ..).trans ((add_le_add (final n) hrow).trans_eq (add_comm _ _))

#print axioms endFold_isometry
#print axioms endFold_fault
#print axioms scheduledStreamedRectangle

#print axioms scheduledStreamedFold

#print axioms scheduledStreamedMiddle
#print axioms selected_signed_task
#print axioms scheduledStreamedRole
#print axioms scheduledQuery_value
#print axioms scheduledRoleIndex_at

#print axioms emitScheduledFreePipeline_requestRanks
#print axioms emitScheduledFreePipeline_calls
#print axioms emitScheduledFreePipeline_rounded
#print axioms emitScheduledFreePipeline_delivery
#print axioms emitScheduledFreeSources_calls
#print axioms emitScheduledFreeMiddleTargets_delivery
#print axioms emitScheduledFreeTargets_rows
#print axioms emitScheduledFreeTargets_calls
#print axioms emitScheduledFreeTargets_rounded
#print axioms scheduledFreeSlot_placement
#print axioms endFold_row
#print axioms emitGeneratedTarget_reached
#print axioms emitGeneratedSource_reached

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
