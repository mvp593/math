/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPieceContraction
import AdaptiveWalshEndpointAssembly

namespace AdaptiveTape

open Filter Matrix
open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalsh.Pieces
open OAI.Computability.NearSquareRoot.PhysicalWalshNode

open AdaptiveTape.WalshGeneratedPhysical
open AdaptiveTape.ContractAgenda
open AdaptiveTape.NodeInputConstruction
open AdaptiveTape.NodeInputAssemble
open AdaptiveTape.LevelRecursion
open AdaptiveTape.EmissionError

open private loQ hiQ halfQ loSrc hiSrc loAcc hiAcc
  from AdaptiveWalshTerminalChild
open private termSlot terminalProg from AdaptiveWalshFreeLiveTransforms
open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity

/-- Multiplicity bound for a function `f : Fin m → Fin m` with fibers of
cardinality `≤ 4`: the pull-back sum agrees: `∑ j, F (f j) ≤ 4 ∑ a, F a`
for nonnegative `F`. -/
theorem sum_comp_le_four_mul {m : ℕ} (f : Fin m → Fin m)
    (hf : ∀ a, (Finset.univ.filter (fun j => f j = a)).card ≤ 4)
    (F : Fin m → ℝ) (hF : ∀ a, 0 ≤ F a) :
    (∑ j, F (f j)) ≤ 4 * ∑ a, F a := by
  have hfib : ∀ a, (∑ j ∈ Finset.univ.filter (fun j => f j = a), F (f j)) =
      (Finset.univ.filter (fun j => f j = a)).card * F a := by
    intro a
    simpa only [nsmul_eq_mul] using
      (Finset.sum_eq_card_nsmul (b := F a) (fun j hj =>
        congrArg F (Finset.mem_filter.mp hj).2))
  calc (∑ j, F (f j))
      = ∑ a, (∑ j ∈ Finset.univ.filter (fun j => f j = a), F (f j)) :=
        (Finset.sum_fiberwise_of_maps_to (g := f)
          (fun j _ => Finset.mem_univ (f j)) (fun j => F (f j))).symm
    _ = ∑ a, (Finset.univ.filter (fun j => f j = a)).card * F a :=
        Finset.sum_congr rfl (fun a _ => hfib a)
    _ ≤ ∑ a, 4 * F a := by
        apply Finset.sum_le_sum
        intro a _
        have hc := hf a
        have hFa := hF a
        have hcast : ((Finset.univ.filter (fun j => f j = a)).card : ℝ) ≤ 4 := by
          exact_mod_cast hc
        calc ((Finset.univ.filter (fun j => f j = a)).card : ℝ) * F a
            ≤ 4 * F a := mul_le_mul_of_nonneg_right hcast hFa
          _ = 4 * F a := rfl
    _ = 4 * ∑ a, F a := (Finset.mul_sum ..).symm

/-- Generic multiply-add stage bound: `|value q| ≤ 1` and both operand
maps have multiplicity `≤ 4` give operator norm `≤ 4`. (Sharp bound for
production stages is `√2`; `4` suffices since `A ≥ 8`.) -/
theorem walshArrayMulAddPlan_opNorm_le_four {m : ℕ}
    (q : Fin m → HermiteFraction) (src acc : Fin m → Fin m)
    (hq : ∀ j, |(hermiteFractionValue (q j) : ℝ)| ≤ 1)
    (hsrc : ∀ a, (Finset.univ.filter (fun j => src j = a)).card ≤ 4)
    (hacc : ∀ a, (Finset.univ.filter (fun j => acc j = a)).card ≤ 4) :
    ‖walshArrayOperator (walshArrayMulAddPlan q src acc)‖ ≤ 4 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro v
  apply le_of_sq_le_sq _ (by norm_num : (0 : ℝ) ≤ 4 * ‖v‖)
  have hcoord : ∀ r, (walshArrayOperator (walshArrayMulAddPlan q src acc) v) r =
      ((hermiteFractionValue (q r) : ℝ) : ℂ) * v (src r) + v (acc r) := by
    intro r
    rw [walshArrayOperator_apply]
    simp [walshArrayMulAddPlan, WalshArrayEntry.eval]
  have hrow : ∀ r, ‖(walshArrayOperator (walshArrayMulAddPlan q src acc) v) r‖ ^ 2 ≤
      2 * (‖v (src r)‖ ^ 2 + ‖v (acc r)‖ ^ 2) := by
    intro r
    rw [hcoord r]
    have hqc : ‖((hermiteFractionValue (q r) : ℝ) : ℂ)‖ ≤ 1 := by
      simpa only [Complex.norm_real, Real.norm_eq_abs] using hq r
    have h1 : ‖((hermiteFractionValue (q r) : ℝ) : ℂ) * v (src r)‖ ≤ ‖v (src r)‖ := by
      rw [norm_mul]
      calc ‖((hermiteFractionValue (q r) : ℝ) : ℂ)‖ * ‖v (src r)‖
          ≤ 1 * ‖v (src r)‖ := mul_le_mul_of_nonneg_right hqc (norm_nonneg _)
        _ = ‖v (src r)‖ := one_mul _
    -- `‖x + y‖ ≤ ‖x‖ + ‖y‖`, then `(a + b)^2 ≤ 2(a^2 + b^2)`.
    have htri : ‖((hermiteFractionValue (q r) : ℝ) : ℂ) * v (src r) + v (acc r)‖ ≤
        ‖v (src r)‖ + ‖v (acc r)‖ := (norm_add_le _ _).trans (add_le_add h1 le_rfl)
    have hnn : (0 : ℝ) ≤ ‖v (src r)‖ + ‖v (acc r)‖ := by positivity
    have hmono := pow_le_pow_left₀ (norm_nonneg _) htri 2
    have h2 : (‖v (src r)‖ + ‖v (acc r)‖) ^ 2 ≤
        2 * (‖v (src r)‖ ^ 2 + ‖v (acc r)‖ ^ 2) := by
      nlinarith [sq_nonneg (‖v (src r)‖ - ‖v (acc r)‖)]
    exact hmono.trans h2
  have hsum : ‖walshArrayOperator (walshArrayMulAddPlan q src acc) v‖ ^ 2 ≤
      16 * ‖v‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc (∑ r, ‖(walshArrayOperator (walshArrayMulAddPlan q src acc) v) r‖ ^ 2)
        ≤ ∑ r, 2 * (‖v (src r)‖ ^ 2 + ‖v (acc r)‖ ^ 2) :=
          Finset.sum_le_sum (fun r _ => hrow r)
      _ = 2 * ((∑ r, ‖v (src r)‖ ^ 2) + (∑ r, ‖v (acc r)‖ ^ 2)) := by
          simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
      _ ≤ 2 * (4 * (∑ a, ‖v a‖ ^ 2) + 4 * (∑ a, ‖v a‖ ^ 2)) := by
          gcongr
          · exact sum_comp_le_four_mul src hsrc (fun a => ‖v a‖ ^ 2) (fun a => sq_nonneg ‖v a‖)
          · exact sum_comp_le_four_mul acc hacc (fun a => ‖v a‖ ^ 2) (fun a => sq_nonneg ‖v a‖)
      _ = 16 * (∑ a, ‖v a‖ ^ 2) := by ring
  simpa only [mul_pow, show (4 : ℝ) ^ 2 = 16 by norm_num] using hsum

private theorem termSlot_fiber_le {fibers : ℕ} (f : Fin 4 → Fin 4)
    (a : Fin (fibers * 4)) :
    (Finset.univ.filter (fun j => termSlot j f = a)).card ≤ 4 := by
  let e := SharedExecution.terminalCells fibers
  calc _ ≤ (Finset.univ : Finset (Fin 4)).card := by
         apply Finset.card_le_card_of_injOn (fun j => (e.symm j).2)
         · intro j _; exact Finset.mem_univ _
         · intro j hj j' hj' h
           have h₁ : termSlot j f = a := (Finset.mem_filter.mp hj).2
           have h₂ : termSlot j' f = a := (Finset.mem_filter.mp hj').2
           have he : e ((e.symm j).1, f (e.symm j).2) =
               e ((e.symm j').1, f (e.symm j').2) := h₁.trans h₂.symm
           have he' : ((e.symm j).1, f (e.symm j).2) =
               ((e.symm j').1, f (e.symm j').2) := e.injective he
           have hfst := congrArg (fun p : Fin fibers × Fin 4 => p.1) he'
           exact e.symm.injective (Prod.ext hfst h)
       _ = 4 := by simp

private theorem id_fiber_le {m : ℕ} (a : Fin m) :
    (Finset.univ.filter (fun j => j = a)).card ≤ 4 := by
  have he : Finset.univ.filter (fun j => j = a) = {a} := by ext j; simp
  rw [he, Finset.card_singleton]; decide

/-- Coefficient bound for the three base stages: values are `±1` (lo/hi)
and `-1/2` (half), hence `|value| ≤ 1`. Uses the public value lemmas of
`AdaptiveWalshStateStage`. -/
theorem baseStage_coeff_abs_le :
    (∀ j : Fin 4, |(hermiteFractionValue (loQ j) : ℝ)| ≤ 1) ∧
    (∀ j : Fin 4, |(hermiteFractionValue (hiQ j) : ℝ)| ≤ 1) ∧
    (∀ j : Fin 4, |(hermiteFractionValue (halfQ j) : ℝ)| ≤ 1) := by
  refine ⟨fun j => ?_, fun j => ?_, fun j => ?_⟩
  · rw [StateStage.loQ_value j]
    by_cases hj : j.val % 2 = 0 <;> simp [hj]
  · rw [StateStage.hiQ_value j]
    by_cases hj : j.val < 2 <;> simp [hj]
  · rw [StateStage.halfQ_value j]
    norm_num

/-- Identification of the `terminalProg` stage plans: stage `t < 3` is the
packed MAC `walshArrayMulAddPlan (exactFraction ∘ q_t) src_t acc_t` for
the lo/hi/half butterfly data. This is the `.seq`/`.mac` unfolding of
`WalshPieceProg.segment` on `macProg`, following the simp normal form of
`SharedExecution.mac_action`. -/
theorem terminalProg_stage_plan {fibers precision : ℕ}
    (y : Fin (fibers * 4) → Record precision) (t : ℕ) (ht : t < 3) :
    ∃ q : Fin (fibers * 4) → HermiteFraction,
      ∃ src acc : Fin (fibers * 4) → Fin (fibers * 4),
      ((terminalProg (fun _ => y)).segment ()).2 t =
        walshArrayMulAddPlan q src acc ∧
      (∀ j, |(hermiteFractionValue (q j) : ℝ)| ≤ 1) ∧
      (∀ a, (Finset.univ.filter (fun j => src j = a)).card ≤ 4) ∧
      (∀ a, (Finset.univ.filter (fun j => acc j = a)).card ≤ 4) := by
  have hcoeff := baseStage_coeff_abs_le
  -- The three stages, in order: lo, hi, half.
  interval_cases t
  · refine ⟨fun j => exactFraction (hermiteFractionValue (loQ ((SharedExecution.terminalCells fibers).symm j).2)),
      fun j => termSlot j loSrc, fun j => termSlot j loAcc, ?_, ?_, ?_, ?_⟩
    · rfl
    · intro j
      rw [(exactFraction_spec _).1]
      exact hcoeff.1 _
    · intro a
      exact termSlot_fiber_le loSrc a
    · intro a
      exact termSlot_fiber_le loAcc a
  · refine ⟨fun j => exactFraction (hermiteFractionValue (hiQ ((SharedExecution.terminalCells fibers).symm j).2)),
      fun j => termSlot j hiSrc, fun j => termSlot j hiAcc, ?_, ?_, ?_, ?_⟩
    · rfl
    · intro j
      rw [(exactFraction_spec _).1]
      exact hcoeff.2.1 _
    · intro a
      exact termSlot_fiber_le hiSrc a
    · intro a
      exact termSlot_fiber_le hiAcc a
  · refine ⟨fun _ => exactFraction (hermiteFractionValue (halfQ 0)), id, id, ?_, ?_, ?_, ?_⟩
    · rfl
    · intro j
      rw [(exactFraction_spec _).1]
      exact hcoeff.2.2 _
    · exact id_fiber_le
    · exact id_fiber_le

/-- The three `terminalProg` stages have operator norm `≤ 4`. -/
theorem terminalProg_stage_opNorm_le {fibers precision : ℕ}
    (y : Fin (fibers * 4) → Record precision) (t : ℕ) (ht : t < 3) :
    ‖walshArrayOperator (((terminalProg (fun _ => y)).segment ()).2 t)‖ ≤ 4 := by
  obtain ⟨q, src, acc, hplan, hq, hsrc, hacc⟩ := terminalProg_stage_plan y t ht
  rw [hplan]
  exact walshArrayMulAddPlan_opNorm_le_four q src acc hq hsrc hacc

/-- P7-lane: lane-lift preserves a single-step norm bound `≤ C` for
`C ≥ 1`. Adaptation of the norm-squared split of
`exactInterval_lanePlan_le_one` (LevelRecursion:504) to one stage. -/
theorem walshArrayOperator_lanePlan_opNorm_le {m r : ℕ} (e : Fin r ↪ Fin m)
    (p : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ) {C : ℝ} (hC : 1 ≤ C)
    (h : ‖walshArrayOperator (p t)‖ ≤ C) :
    ‖walshArrayOperator (walshLanePlan e p t)‖ ≤ C := by
  have hact : ∀ (v : EuclideanSpace ℂ (Fin m)) (a : Fin r),
      (walshArrayOperator (walshLanePlan e p t) v) (e a) =
        (walshArrayOperator (p t) (WithLp.toLp 2 fun b => v (e b))) a := by
    intro v a
    rw [walshArrayOperator_apply, walshArrayOperator_apply]
    have hhit : ∃ b, e b = e a := ⟨a, rfl⟩
    have heq : Classical.choose hhit = a := e.injective (Classical.choose_spec hhit)
    simp only [walshLanePlan, dite_eq_left hhit, heq]
    cases p t a <;> rfl
  have hpark : ∀ (v : EuclideanSpace ℂ (Fin m)) (j : Fin m),
      (¬ ∃ a, e a = j) →
        (walshArrayOperator (walshLanePlan e p t) v) j = v j := by
    intro v j hj
    rw [walshArrayOperator_apply]
    have hcopy : walshLanePlan e p t j = .copy j := by simp [walshLanePlan, hj]
    rw [hcopy]
    simp [WalshArrayEntry.eval]
  apply ContinuousLinearMap.opNorm_le_bound _ (by linarith)
  intro v
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have hsplit : ∀ u : EuclideanSpace ℂ (Fin m), (∑ i, ‖u i‖ ^ 2) =
      (∑ a : Fin r, ‖u (e a)‖ ^ 2) +
        ∑ j ∈ Finset.univ \ Finset.univ.map e, ‖u j‖ ^ 2 := by
    intro u
    rw [← Finset.sum_map Finset.univ e (fun j => ‖u j‖ ^ 2)]
    exact (Finset.sum_sdiff (Finset.subset_univ _)).symm.trans (add_comm _ _)
  have hlane_le : (∑ a : Fin r,
      ‖walshArrayOperator (walshLanePlan e p t) v (e a)‖ ^ 2) ≤
      C ^ 2 * (∑ a : Fin r, ‖v (e a)‖ ^ 2) := by
    have h1 : (∑ a : Fin r,
        ‖walshArrayOperator (walshLanePlan e p t) v (e a)‖ ^ 2) =
        ‖walshArrayOperator (p t) (WithLp.toLp 2 fun b => v (e b))‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl (fun a _ => by rw [hact v a])
    rw [h1]
    have hle := (walshArrayOperator (p t)).le_opNorm (WithLp.toLp 2 fun b => v (e b))
    have hlin : ‖walshArrayOperator (p t) (WithLp.toLp 2 fun b => v (e b))‖ ≤
        C * ‖(WithLp.toLp 2 fun b => v (e b) : EuclideanSpace ℂ (Fin r))‖ :=
      hle.trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlin 2
    have hnorm2 : ‖(WithLp.toLp 2 fun b => v (e b) : EuclideanSpace ℂ (Fin r))‖ ^ 2 =
        ∑ a : Fin r, ‖v (e a)‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
    rw [mul_pow, hnorm2] at hsq
    exact hsq
  have hpark_le : (∑ j ∈ Finset.univ \ Finset.univ.map e,
      ‖walshArrayOperator (walshLanePlan e p t) v j‖ ^ 2) ≤
      C ^ 2 * (∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2) := by
    have hC2 : (1 : ℝ) ≤ C ^ 2 := by nlinarith
    calc (∑ j ∈ Finset.univ \ Finset.univ.map e,
          ‖walshArrayOperator (walshLanePlan e p t) v j‖ ^ 2)
        = ∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2 := by
          apply Finset.sum_congr rfl
          intro j hj
          have hnot : ¬ ∃ a, e a = j := by
            rintro ⟨b, hb⟩
            exact (Finset.mem_sdiff.mp hj).2 (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, hb⟩)
          rw [hpark v j hnot]
      _ = 1 * (∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2) := (one_mul _).symm
      _ ≤ C ^ 2 * (∑ j ∈ Finset.univ \ Finset.univ.map e, ‖v j‖ ^ 2) := by
          apply mul_le_mul_of_nonneg_right hC2
          exact Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  rw [hsplit, hsplit v, mul_add]
  exact add_le_add hlane_le hpark_le

/-- Length of `terminalProg` segment is `3` and its stages are as
identified; the transported `contractTerminalSegGeneral` stages are
lane-lifts of those, transported once more by `baseSeg`. -/
theorem contractTerminalSegGeneral_stage_opNorm_le {a k : ℕ}
    (σ : Shape) (h : σ.level = 0) (x : Fin (count a σ) → Record k)
    (t : ℕ) (ht : t < (contractTerminalSegGeneral σ h x).1) :
    ‖walshArrayOperator ((contractTerminalSegGeneral σ h x).2 t)‖ ≤ 4 := by
  have hlen : ((terminalProg (fun _ : Unit => x ∘
      (finCongr (count_level_zero σ h).symm).toEmbedding)).segment ()).1 = 3 := rfl
  have ht3 : t < 3 := by
    have hseg : contractTerminalSegGeneral σ h x =
        (SharedExecution.terminalLane (I := Unit) (precision := k)
          (finCongr (count_level_zero σ h).symm).toEmbedding (fun _ => x)).code.segment () := rfl
    rw [hseg] at ht
    have hlaneseg : (SharedExecution.terminalLane (I := Unit) (precision := k)
          (finCongr (count_level_zero σ h).symm).toEmbedding (fun _ => x)).code.segment () =
        ⟨((terminalProg (fun _ : Unit => x ∘
          (finCongr (count_level_zero σ h).symm).toEmbedding)).segment ()).1,
          walshLanePlan (finCongr (count_level_zero σ h).symm).toEmbedding
            ((terminalProg (fun _ : Unit => x ∘
              (finCongr (count_level_zero σ h).symm).toEmbedding)).segment ()).2⟩ := rfl
    rw [hlaneseg] at ht
    exact ht
  have hseg : contractTerminalSegGeneral σ h x =
      (SharedExecution.terminalLane (I := Unit) (precision := k)
        (finCongr (count_level_zero σ h).symm).toEmbedding (fun _ => x)).code.segment () := rfl
  have hlaneseg : (SharedExecution.terminalLane (I := Unit) (precision := k)
        (finCongr (count_level_zero σ h).symm).toEmbedding (fun _ => x)).code.segment () =
      ⟨((terminalProg (fun _ : Unit => x ∘
        (finCongr (count_level_zero σ h).symm).toEmbedding)).segment ()).1,
        walshLanePlan (finCongr (count_level_zero σ h).symm).toEmbedding
          ((terminalProg (fun _ : Unit => x ∘
            (finCongr (count_level_zero σ h).symm).toEmbedding)).segment ()).2⟩ := rfl
  rw [hseg, hlaneseg]
  exact walshArrayOperator_lanePlan_opNorm_le _ _ t (by norm_num)
    (terminalProg_stage_opNorm_le _ t ht3)

theorem baseStage_opNorm_le {k : ℕ} (σ : Shape) (h : σ.level = 0) :
    ∀ t < 3, ‖walshArrayOperator ((Assemble.baseSeg (k := k) σ h).2 t)‖ ≤ 4 := by
  intro t ht
  unfold Assemble.baseSeg
  have hn := walshArrayOperator_transportEntry_opNorm
    ((Assemble.laneEquivOf (a := contractArity k) σ h).symm.trans
      (Assemble.stridedChartEquiv (a := contractArity k) σ h))
    ((contractTerminalSegGeneral (k := k) σ h (fun _ => 0)).2 t)
  exact hn.le.trans (contractTerminalSegGeneral_stage_opNorm_le σ h (fun _ => 0) t ht)

#print axioms baseStage_opNorm_le

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
