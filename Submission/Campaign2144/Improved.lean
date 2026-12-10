/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Statement
import Submission.Campaign2144.Reach2144

namespace Coupled2144B
open Coupled2144
open Coupled2144B.Lean214 Coupled2144B.Lean214.Concrete144 Coupled2144B.Lean214.Graph144
open scoped Classical

set_option maxRecDepth 6000
noncomputable section

private theorem concreteTransfers (t : Fin 10) :
    StageBounds (stages signedStages144 ⟨t.val % 5, by omega⟩) t.val := by
  fin_cases t
  · exact unaryStageTransfer unaryConcreteWarm 0 (Or.inl rfl)
  · exact pairedStageWithRise (d := 8) signed181 (t := 1) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 1 (by decide) (by decide) (pairedCaps181First 1 rfl))
  · exact pairedStageWithRise (d := 20) signed145 (t := 2) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed145 v).trans_le (by decide))
      (concretePairedRise signed145 2 (by decide) (by decide) (pairedCaps145 2 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 3) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 3 (by decide) (by decide) (pairedCaps181Last 3 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 4) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 4 (by decide) (by decide) (pairedCaps181Final 4 rfl))
  · exact unaryStageTransfer unaryConcreteWarm 5 (Or.inr rfl)
  · exact pairedStageWithRise (d := 8) signed181 (t := 6) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 6 (by decide) (by decide) (pairedCaps181First 6 rfl))
  · exact pairedStageWithRise (d := 20) signed145 (t := 7) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed145 v).trans_le (by decide))
      (concretePairedRise signed145 7 (by decide) (by decide) (pairedCaps145 7 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 8) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 8 (by decide) (by decide) (pairedCaps181Last 8 rfl))
  · exact pairedStageWithRise (d := 15) signed181 (t := 9) (by decide) (by decide)
      (fun v => (Paired144.arena_slots_card signed181 v).trans_le (by decide))
      (concretePairedRise signed181 9 (by decide) (by decide) (pairedCaps181Final 9 rfl))

private def concreteCert : Certificate144 := certificate signedStages144 concreteTransfers

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 4096 in
private theorem refinedGap : sensitivityFactor144 ^ 3201 < blockFactor144 ^ 1493 := by
  decide +kernel

private theorem eventual_power (cert : Certificate144) :
    ∃ M : ℕ, ∀ m ≥ M,
      (sensitivity (Mixed144.func cert.gates (10*m)) : ℝ) ^ ((3201 : ℝ) / 1493) ≤
        (blockSensitivityAt (Mixed144.func cert.gates (10*m)) (fun _ => false) : ℝ) := by
  classical
  let r : ℝ := (sensitivityFactor144 : ℝ) ^ (3201 : ℕ)
  let b : ℝ := (blockFactor144 : ℝ) ^ (1493 : ℕ)
  have rpos : 0 < r := by dsimp [r, sensitivityFactor144, _root_.Lean214.Numeric144.resetFactor]; positivity
  have hrb : r < b := by
    simpa only [r, b, Nat.cast_pow] using (Nat.cast_lt (α := ℝ)).mpr refinedGap
  have hratio : 1 < b / r := (one_lt_div rpos).mpr hrb
  obtain ⟨M, hM⟩ := pow_unbounded_of_one_lt ((cert.prefactor : ℝ) ^ (3201 : ℕ)) hratio
  refine ⟨M, fun m hm => ?_⟩
  let f := Mixed144.func cert.gates (10*m)
  let s := sensitivity f
  let bs := blockSensitivityAt f (fun _ => false)
  have habsorb : (cert.prefactor : ℝ) ^ (3201 : ℕ) ≤ (b / r) ^ m :=
    hM.le.trans (pow_le_pow_right₀ hratio.le hm)
  have hv : (cert.prefactor : ℝ) ^ (3201 : ℕ) * r ^ m ≤ b ^ m :=
    (le_div_iff₀ (pow_pos rpos m)).mp (by simpa only [div_pow] using habsorb)
  have hs : (s : ℝ) ≤ (cert.prefactor : ℝ) * (sensitivityFactor144 : ℝ) ^ m := by
    exact_mod_cast cert.sensitivity_upper m
  have hb : (blockFactor144 : ℝ) ^ m ≤ (bs : ℝ) := by
    exact_mod_cast (cert.rows_at_period m).trans (Mixed144.func_blockSensitivityAt cert.gates (by decide) (10*m))
  have hp : (s : ℝ) ^ (3201 : ℕ) ≤ (bs : ℝ) ^ (1493 : ℕ) := by
    calc
      (s : ℝ) ^ (3201 : ℕ) ≤ ((cert.prefactor : ℝ) * (sensitivityFactor144 : ℝ) ^ m) ^ (3201 : ℕ) := by gcongr
      _ = (cert.prefactor : ℝ) ^ (3201 : ℕ) * r ^ m := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm m 3201, pow_mul]
      _ ≤ b ^ m := hv
      _ = ((blockFactor144 : ℝ) ^ m) ^ (1493 : ℕ) := by
        dsimp only [b]
        rw [← pow_mul, Nat.mul_comm 1493 m, pow_mul]
      _ ≤ (bs : ℝ) ^ (1493 : ℕ) := by gcongr
  have hsn : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  have h := Real.rpow_le_rpow (pow_nonneg hsn 3201) hp
    (by norm_num : 0 ≤ ((1493 : ℕ) : ℝ)⁻¹)
  rw [Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) (by decide : (1493 : ℕ) ≠ 0)] at h
  simpa only [← Real.rpow_natCast_mul hsn, Nat.cast_ofNat, div_eq_mul_inv] using h

/-- The exact rational exponent given by a stronger strict power comparison
on the original ten-stage certificate. -/
theorem SensitivityCampaign.reach_3201_1493 :
    SensitivityCampaign.AchievesExponent ((3201 : ℝ) / 1493) := by
  classical
  intro ε hε S hS
  obtain ⟨M, hM⟩ := eventual_power concreteCert
  let m := max M S
  let f := Mixed144.func concreteCert.gates (10*m)
  have hs : S ≤ sensitivity f := by
    have hb := (concreteCert.sockets_at_period m).trans
      (Mixed144.func_sensitivity concreteCert.gates (by decide) (10*m))
    exact (le_max_right M S).trans (m.lt_two_pow_self.le.trans hb)
  let e := Fintype.equivFin (Mixed144.Coord concreteCert.gates (10*m))
  have hsf := sensitivity_reindex e f
  have hbs := (Finset.le_sup (s := Finset.univ) (f := blockSensitivityAt f)
    (Finset.mem_univ (fun _ => false))).trans (blockSensitivity_reindex_ge e f)
  have hlow : 1 ≤ (sensitivity f : ℝ) := by
    exact_mod_cast (show 1 ≤ sensitivity f by omega)
  have hp := (Real.rpow_le_rpow_of_exponent_le hlow
    (sub_le_self ((3201 : ℝ) / 1493) hε.le)).trans (hM m (le_max_left M S))
  refine ⟨_, reindex e f, ?_, ?_⟩
  · simpa [sensitivity_campaign, hsf] using hs
  · rw [sensitivity_campaign, blockSensitivity_campaign, hsf]
    exact hp.trans (by exact_mod_cast hbs)

private theorem zero_blocks_reindex {I J : Type} [Fintype I] [Fintype J]
    (e : I ≃ J) (f : (I → Bool) → Bool) :
    _root_.OAI.Paper320.blockSensitivityAt f (fun _ => false) ≤
      _root_.OAI.Paper320.blockSensitivityAt (reindex e f) (fun _ => false) := by
  classical
  unfold _root_.OAI.Paper320.blockSensitivityAt
  refine Finset.sup_le_iff.mpr fun blocks _ => ?_
  split
  next good =>
    let em : Finset I ↪ Finset J := ⟨Finset.map e.toEmbedding, Finset.map_injective _⟩
    let mapped := blocks.map em
    have valid : (∀ A ∈ mapped, ∀ B ∈ mapped, A ≠ B → Disjoint A B) ∧
        (∀ B ∈ mapped, B.Nonempty ∧
          reindex e f (_root_.OAI.Paper320.flip (fun _ => false) B) ≠
            reindex e f (fun _ => false)) := by
      constructor
      · intro A hA B hB ne
        obtain ⟨A', hA', rfl⟩ := Finset.mem_map.mp hA
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        exact (Finset.disjoint_map e.toEmbedding).mpr
          (good.1 A' hA' B' hB' (fun h => ne (congrArg em h)))
      · intro B hB
        obtain ⟨B', hB', rfl⟩ := Finset.mem_map.mp hB
        obtain ⟨ne, diff⟩ := good.2 B' hB'
        have flips : _root_.OAI.Paper320.flip (fun _ => false) (em B') ∘ e =
            _root_.OAI.Paper320.flip (fun _ => false) B' := by
          funext i
          simp [em, _root_.OAI.Paper320.flip]
        exact ⟨ne.map, by simpa [reindex, flips] using diff⟩
    simpa only [ite_eq_left valid, mapped, Finset.card_map] using
      (Finset.le_sup (f := fun sets : Finset (Finset J) =>
        if (∀ A ∈ sets, ∀ B ∈ sets, A ≠ B → Disjoint A B) ∧
          (∀ B ∈ sets, B.Nonempty ∧
            reindex e f (_root_.OAI.Paper320.flip (fun _ => false) B) ≠
              reindex e f (fun _ => false)) then sets.card else 0) (Finset.mem_univ mapped))
  next => exact Nat.zero_le _

/-- The stronger exponent holds at the all-false input on an explicit family. -/
theorem _root_.BlockSensitivity.bound_3201_1493 : BlockSensitivity.Bound (3201 / 1493) := by
  classical
  obtain ⟨M, hM⟩ := eventual_power concreteCert
  let depth (m : ℕ) := 10 * (M + m)
  let I (m : ℕ) := Mixed144.Coord concreteCert.gates (depth m)
  let e (m : ℕ) : I m ≃ Fin (Fintype.card (I m)) := Fintype.equivFin _
  let g (m : ℕ) := Mixed144.func concreteCert.gates (depth m)
  let f (m : ℕ) := reindex (e m) (g m)
  have hzero (m : ℕ) : f m (fun _ => false) = false := Mixed144.func_zero _ _
  have hrow (m : ℕ) : blockFactor144 ^ (M + m) ≤
      _root_.OAI.Paper320.blockSensitivityAt (f m) (fun _ => false) := by
    apply le_trans _ (zero_blocks_reindex (e m) (g m))
    exact (concreteCert.rows_at_period (M + m)).trans
      (Mixed144.func_blockSensitivityAt _ (by decide) _)
  refine ⟨fun m => Fintype.card (I m), f, ?_, ?_⟩
  · intro m _
    have : Nonempty (I m) := by
      change Nonempty (Mixed144.Coord concreteCert.gates (depth m))
      exact ⟨(Mixed144.coordEquiv concreteCert.gates (depth m)).symm
        (Classical.choice inferInstance, Classical.choice inferInstance)⟩
    refine ⟨Fintype.card_pos, hzero m, ?_, ?_⟩
    · let w : Mixed144.RowPath concreteCert.gates (depth m) := Classical.choice inferInstance
      have hw : g m (Mixed144.slice _ w (fun _ => true)) = true := by
        simp [g, Mixed144.func, Mixed144.rankAt_slice _ (by decide : 0 < 10)]
      let y := Mixed144.slice _ w (fun _ => true) ∘ (e m).symm
      have hy : f m y = true := by
        simpa [y, f, reindex, Function.comp_def] using hw
      exact ⟨_, y, by rw [hzero, hy]; decide⟩
    · have hs := sensitivity_reindex (e m) (g m)
      have hr : (((3201 / 1493 : ℚ) : ℝ)) = (3201 : ℝ) / 1493 := by norm_num
      rw [hr]
      have hsf : _root_.OAI.Paper320.sensitivity (f m) = sensitivity (g m) := by
        have bridge : _root_.OAI.Paper320.sensitivity (f m) = sensitivity (f m) := by
          unfold _root_.OAI.Paper320.sensitivity sensitivity
          refine Finset.sup_congr (by ext; simp) ?_
          intro x _
          unfold _root_.OAI.Paper320.sensitivityAt sensitivityAt
          congr 1
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          have hf : _root_.OAI.Paper320.flip x {i} = Lean214.flip x {i} := by
            funext j
            by_cases h : j = i <;> simp [_root_.OAI.Paper320.flip, Lean214.flip, h]
          rw [hf]
        exact bridge.trans hs
      rw [hsf]
      exact (hM (M + m) (Nat.le_add_right _ _)).trans
        (by exact_mod_cast zero_blocks_reindex (e m) (g m))
  · have h : (1 : ℝ) < (blockFactor144 : ℝ) := by
      exact_mod_cast (show 1 < blockFactor144 by decide)
    refine Filter.tendsto_atTop_mono (f := fun m : ℕ => (blockFactor144 : ℝ) ^ m)
      (fun m => ?_) (tendsto_pow_atTop_atTop_of_one_lt h)
    have hb : blockFactor144 ^ m ≤ blockFactor144 ^ (M + m) :=
      pow_le_pow_right₀ (by decide : 1 ≤ blockFactor144) (Nat.le_add_left _ _)
    exact_mod_cast hb.trans (hrow m)

end
end Coupled2144B

#print axioms Coupled2144B.SensitivityCampaign.reach_3201_1493
#print axioms BlockSensitivity.bound_3201_1493
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
