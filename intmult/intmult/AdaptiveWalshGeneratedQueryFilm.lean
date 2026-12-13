/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshBinaryLabelCharts
import AdaptiveWalshRectangleDescriptors

namespace AdaptiveTape
open OAI.Computability.NearSquareRoot KernelPass
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical

abbrev WalshFilmLabel (k : ℕ) := BitLabel (2 * walshHalfLabels k) (walshAlphabetExponent k)
private noncomputable abbrev G (k : ℕ) := walshRoutingGeometry (walshHalfLabels k) (walshAlphabetExponent k)
noncomputable abbrev WalshFilmAxes (k p : ℕ) := BinaryQuery.Arity (p + 1) ((G k).D - 1)
private noncomputable abbrev V (k p h : ℕ) := Addr (WalshFilmAxes k p) h → ℚ
private noncomputable abbrev M (k p h : ℕ) := Matrix (Addr (WalshFilmAxes k p) h) (Addr (WalshFilmAxes k p) h) ℚ

private noncomputable def incident {k : ℕ} (v w : WalshFilmLabel k) : WalshRectangleAt k → Prop
  | .inl r => v ∈ chargedEndpoint r ∧ w ∈ chargedEndpoint r
  | .inr r => v ∈ bitSources r.val ∧ w ∈ bitTargets r.val

private noncomputable def factors {k : ℕ} (p h : ℕ) (j : Fin (p+1))
    (v w : WalshFilmLabel k) : WalshRectangleAt k → M k p h
  | .inl r =>
    let c := walshChargedKernelFactors p r
    oneRow ((c.output j w).eval h) * oneRow ((c.common j).eval h) * oneRow ((c.input j v).eval h)
  | .inr r =>
    let f := walshFreeKernelFactors p r
    oneRow ((f.target w).eval h) * oneRow ((f.middle j w v).eval h) * oneRow ((f.source v).eval h)

/-- The ordered descriptor film, acting on independent label rows. This is
its block semantics; repeated matrix factors here are not a child invoice. -/
noncomputable def walshGeneratedQueryFilm (k p h : ℕ) (j : Fin (p+1))
    (x : WalshFilmLabel k → V k p h) (w : WalshFilmLabel k) : V k p h :=
  (walshRectangleDescriptorFilm k).foldl (fun acc d => acc + ∑ v,
    if incident v w d.1 then hermiteFractionValue d.2 • (factors p h j v w d.1 *ᵥ x v)
    else 0) 0

private theorem fold_sum {ι α : Type*} [AddCommMonoid α] (l : List ι) (f : ι → α) (a : α) :
    l.foldl (fun a i => a + f i) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons i l ih => simp [ih, add_assoc]

private theorem sum_blocks {k : ℕ} (v w : WalshFilmLabel k) (f : WalshRectangleAt k → ℚ)
    {α : Type*} [AddCommMonoid α] [Module ℚ α] (T : WalshRectangleAt k → α) :
    ((walshRectangleSchedule k).map (fun r => if incident v w r then f r • T r else 0)).sum =
    (((walshChargedRoutes v w).map Sum.inl ++ (walshFreeRoutes v w).map Sum.inr).map
      (fun r => f r • T r)).sum := by
  let l := walshRectangleSchedule k
  let u := (walshChargedRoutes v w).map (Sum.inl : _ → WalshRectangleAt k) ++
    (walshFreeRoutes v w).map Sum.inr
  have hn : u.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨?_, ?_, ?_⟩
    · exact ((walshChargedRectangles_nodup _ _ _).filter _).map (fun _ _ h => Sum.inl.inj h)
    · exact ((walshFreeRectangleIncidence_nodup false v).filter _).map (fun _ _ h => Sum.inr.inj h)
    · intro a ha b hb e
      obtain ⟨c, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨d, _, rfl⟩ := List.mem_map.mp hb
      cases e
  have hmem : ∀ r, r ∈ l.filter (fun r => decide (incident v w r)) ↔ r ∈ u := by
    intro r
    cases r with
    | inl c =>
      simp [l, u, walshRectangleSchedule, incident, walshChargedRectangles_mem, walshChargedRoutes_mem]
      exact @Iff.intro _ _ (@of_decide_eq_true (incident v w (.inl c)) _) (@decide_eq_true (incident v w (.inl c)) _)
    | inr d =>
      simp [l, u, walshRectangleSchedule, incident, walshFreeRectangles_mem, walshFreeRoutes_mem]
      exact @Iff.intro _ _ (@of_decide_eq_true (incident v w (.inr d)) _) (@decide_eq_true (incident v w (.inr d)) _)
  have perm : (l.filter (fun r => decide (incident v w r))).Perm u :=
    List.perm_ext_iff_of_nodup ((walshRectangleSchedule_nodup k).filter _) hn |>.mpr hmem
  have e : (l.map (fun r => if incident v w r then f r • T r else 0)).sum =
      ((l.filter (fun r => decide (incident v w r))).map (fun r => f r • T r)).sum := by
    induction l with
    | nil => rfl
    | cons r rs ih => by_cases hr : incident v w r <;> simp [hr, ih]
  exact e.trans (perm.map _).sum_eq

/-- Applying the ordered film never mixes two independent label rows. -/
theorem walshGeneratedQueryFilm_eq (k p h : ℕ) (j : Fin (p+1))
    (x : WalshFilmLabel k → V k p h) (w : WalshFilmLabel k) :
    walshGeneratedQueryFilm k p h j x w =
      rationalLift h (BinaryQuery.query (u := (G k).D - 1) j) *ᵥ x w := by
  unfold walshGeneratedQueryFilm
  rw [fold_sum, zero_add]
  simp only [walshRectangleDescriptorFilm, List.map_map, Function.comp_def]
  have swap (l : List (WalshRectangleAt k)) : (l.map (fun r => ∑ v,
      if incident v w r then hermiteFractionValue (walshRectangleAtCoefficientWord k r) •
        (factors p h j v w r *ᵥ x v) else 0)).sum = ∑ v, (l.map (fun r =>
      if incident v w r then hermiteFractionValue (walshRectangleAtCoefficientWord k r) •
        (factors p h j v w r *ᵥ x v) else 0)).sum := by
    induction l with
    | nil => simp
    | cons r l ih => simp [ih, Finset.sum_add_distrib]
  rw [swap]
  have entry (v : WalshFilmLabel k) : ((walshRectangleSchedule k).map (fun r =>
      if incident v w r then hermiteFractionValue (walshRectangleAtCoefficientWord k r) •
        (factors p h j v w r *ᵥ x v) else 0)).sum =
      if v = w then rationalLift h (BinaryQuery.query (u := (G k).D - 1) j) *ᵥ x v else 0 := by
    rw [sum_blocks]
    let l : List (WalshRectangleAt k) := (walshChargedRoutes v w).map Sum.inl ++ (walshFreeRoutes v w).map Sum.inr
    have lin (rs : List (WalshRectangleAt k)) :
        (rs.map (fun r => hermiteFractionValue (walshRectangleAtCoefficientWord k r) •
          (factors p h j v w r *ᵥ x v))).sum =
          (rs.map (fun r => hermiteFractionValue (walshRectangleAtCoefficientWord k r) •
            factors p h j v w r)).sum *ᵥ x v := by
      induction rs with
      | nil => simp
      | cons r rs ih => simp [ih, Matrix.add_mulVec, Matrix.smul_mulVec]
    rw [lin l]
    have block : (l.map (fun r => hermiteFractionValue (walshRectangleAtCoefficientWord k r) •
        factors p h j v w r)).sum =
        if v = w then rationalLift h (BinaryQuery.query (u := (G k).D - 1) j) else 0 := by
      simpa only [l, List.map_append, List.map_map, Function.comp_def, List.sum_append,
        (walshRectangleAtCoefficientWord_spec _ _).1, walshRectangleAtWeight, factors] using
        walshGeneratedQueryBlock p h j v w
    rw [block]
    split <;> simp
  simp only [entry, Finset.sum_ite_eq', Finset.mem_univ, if_true]

#print axioms walshGeneratedQueryFilm_eq
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
