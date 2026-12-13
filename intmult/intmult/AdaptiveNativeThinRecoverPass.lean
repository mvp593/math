/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinInterface
import AdaptiveNativeThinUniform
import AdaptiveNativeThinFleet
import AdaptiveNativeThinRecords
import AdaptiveNativeThinRecoverRows
import AdaptiveNativeThinControl

/-! # Thin recovery pass (chapters 03–04)

From `finish H false i = (context i, entered records)` to
`start H true i = (selector tallies, (context i, decoded records))`:

* the tally pair `(tally m, tally p)` and the selector `lineup (tally m)`
  are generated from the actual context (`Batch.tallyM`/`tallyP` are
  `Easy` projections, `Iter.poly_line` is `Poly`);
* the sign stream is the single assumed `Fast` input from the context;
* `Easy.zipSafe` zips signs with the entered records to `recoveryInputs`;
* `ThinRun.recover_rows` (at `Fast Case.R Case.count`, lowered to `N`
  since `count ≤ N`) computes the decoded records.

All parameters `m, p, R, N, count` vary with the case; nothing is
hardcoded. No downstream or `WalshVisit` imports. -/

namespace AdaptiveTape.NativeFourier.ThinRun.RecoverPass

open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Code
open NativeLiveFrame NativeLiveFrame.Radices
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

noncomputable section
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 512

/-- The real meta context of a case. -/
abbrev ctx (v : Case) : Meta := v.H.clock.radices.context v.i

/-- The assumed sign stream: one sign word per `(r, d)` cell. -/
abbrev signsList (v : Case) : List (List Bool) :=
  List.ofFn fun u : Fin v.count =>
    AstraSolve.signs (v.batch.swaps.sign (finProdFinEquiv.symm u).2)

/-- `m ≤ R = rows m` at every case. -/
theorem m_le_R (v : Case) : v.batch.m ≤ v.R := AstraSolve.arity_rows v.batch.arity

/-- `1 ≤ R` at every case. -/
theorem one_le_R (v : Case) : 1 ≤ v.R := le_trans (by have h := v.batch.arity; omega) (m_le_R v)

/-- `count = span * S` divides `N = P * R * C * S` by the factor `R ≥ 1`. -/
theorem count_le_N (v : Case) : v.count ≤ v.N := by
  have hR : 1 ≤ v.R := one_le_R v
  have heq : v.N = v.count * v.R := by
    simp only [Case.N, Case.count, Case.batch, Batch.N, Batch.span, Batch.R]
    ring
  rw [heq]
  exact Nat.le_mul_of_pos_right _ hR

/-- `Fast` is monotone in the bill length parameter. -/
theorem fast_monoN {n' n : Case → ℕ} {X Y : Type} [Codec X] [Codec Y]
    {x : Case → X} {y : Case → Y} (h : ∀ v, n' v ≤ n v)
    (hf : Fast Case.R n' x y) : Fast Case.R n x y := by
  obtain ⟨e, ht⟩ := hf
  refine ⟨e, ht.bound 1 1 (fun v => ?_) (fun v => ?_)⟩ <;>
    · have hv := h v
      have hle : bill Case.R n' e v ≤ bill Case.R n e v := by
        unfold bill
        exact Nat.mul_le_mul_right _ (Nat.add_le_add_right hv 1)
      omega

/-- A `Poly` map is `Fast` on any family whose sizes are `Dom` in `R`. -/
theorem fast_of_poly {X Y : Type} [Codec X] [Codec Y] {f : X → Y}
    (hf : Poly f) {x : Case → X} (hx : Dom Case.R (fun v => size (x v))) :
    Fast Case.R Case.N x (fun v => f (x v)) := by
  obtain ⟨t, htD, htask⟩ := hf
  have ht : Dom Case.R (fun v => t (x v)) := Dom.sub (htD.map x) hx
  have hsp : Dom Case.R (fun v => size (x v) + t (x v)) := hx.add ht
  have hbt := (BoundedTask.of_time htask).on x
  exact Fast.bounded (Cost.small _ ht) (Cost.small _ hsp) hbt

/-- The entered sheet of `finish … false`, as flattened records. -/
abbrev entered (v : Case) : List AstraSolve.Checks :=
  records v.batch (after v.H v.i false (indices v.H v.i false))

theorem entered_length (v : Case) : (entered v).length = v.count := by
  simp [entered, records, Case.count, Case.batch]

theorem signsList_length (v : Case) : (signsList v).length = v.count := by
  simp [signsList]

def checkPair : AstraSolve.Checks := (([] : AstraSolve.Row), ([] : AstraSolve.Row))

/-- `zipSafe` of the sign stream with the entered records is exactly
`recoveryInputs`: equal lengths, entrywise the same pairs. -/
theorem zipSafe_signs_entered (v : Case) :
    (zipSafe ([] : Word) (checkPair) (signsList v, entered v)).take v.count =
      recoveryInputs v := by
  have hlen : (signsList v).length = (entered v).length := by
    rw [signsList_length, entered_length]
  unfold zipSafe
  have hz : ((signsList v) ++ List.replicate (entered v).length ([] : Word)).zip
      ((entered v) ++ List.replicate (signsList v).length checkPair) =
      (signsList v).zip (entered v) ++
        List.replicate (entered v).length (([] : Word), checkPair) := by
    rw [List.zip_append hlen]
    congr 1
    have hrep : ∀ n : ℕ, (List.replicate n ([] : Word)).zip
        (List.replicate n checkPair) =
        List.replicate n (([] : Word), checkPair) := by
      intro n
      induction n with
      | zero => rfl
      | succ k ih =>
        simp only [List.replicate_succ, List.zip_cons_cons, ih]
    rw [← hlen]
    exact hrep _
  rw [hz]
  have hzip_len : ((signsList v).zip (entered v)).length = v.count := by
    simp [List.length_zip, signsList_length, entered_length]
  rw [List.take_append_of_le_length (by rw [hzip_len])]
  have htake : List.take v.count ((signsList v).zip (entered v)) = (signsList v).zip (entered v) := by rw [← hzip_len]; exact List.take_length
  rw [htake]
  apply List.ext_getElem
  · simp [recoveryInputs, entered_length]
  · intro i hi hi'
    have hi'' : i < v.count := by simpa [recoveryInputs] using hi'
    simp only [List.getElem_zip, recoveryInputs, List.getElem_ofFn,
      signsList, entered, records, List.getElem_ofFn]

/-- The tally pair `(tally m, tally p)` is `Fast` from the real context:
`tallyM`/`tallyP` are `Easy` projections of the meta wire. -/
theorem fast_tallyMP_of_ctx (hctx : Fits Case.R Case.N ctx) :
    Fast Case.R Case.N ctx (fun v => (tally v.batch.m, tally v.p)) := by
  have hm : Fast Case.R Case.N ctx (fun v => Batch.tallyM (ctx v)) :=
    Fast.easy hctx Batch.tallyM_easy
  have hp : Fast Case.R Case.N ctx (fun v => Batch.tallyP (ctx v)) :=
    Fast.easy hctx Batch.tallyP_easy
  refine (hm.pair hp).eq (fun v => ?_)
  have e1 : Batch.tallyM (ctx v) = tally v.batch.m := Batch.meta_tallyM v.H v.i
  have e2 : Batch.tallyP (ctx v) = tally v.p := Batch.meta_tallyP v.H v.i
  exact congrArg₂ Prod.mk e1 e2

/-- `Fits` of the end-of-loop state `(context, entered records)`, from
`Fits` of the context and the records gate bound. -/
theorem fits_end (hctx : Fits Case.R Case.N ctx) :
    Fits Case.R Case.N (fun v => v.endLoop false) := by
  obtain ⟨C, e, hC⟩ := hctx
  refine ⟨C + 51, max e 2, fun v => ?_⟩
  have hctxv := hC v
  have hmono : bill Case.R Case.N e v ≤ bill Case.R Case.N (max e 2) v :=
    bill_mono (Nat.le_max_left e 2) v
  have hrec : size (entered v) ≤
      (v.count + 1) * 50 * (v.R + 1) ^ 2 :=
    Batch.records_after_size_le v.H v.i false (indices v.H v.i false)
  have hN : v.count ≤ v.N := count_le_N v
  have hbill2 : (v.N + 1) * (v.R + 1) ^ 2 ≤ bill Case.R Case.N (max e 2) v := by
    unfold bill
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_max_right e 2))
  have hrec' : size (entered v) ≤ 50 * bill Case.R Case.N (max e 2) v := by
    refine hrec.trans ?_
    have h1 : (v.count + 1) * 50 * (v.R + 1) ^ 2 ≤
        (v.N + 1) * (v.R + 1) ^ 2 * 50 := by
      have hge : (v.count + 1) * 50 ≤ (v.N + 1) * 50 :=
        Nat.mul_le_mul_right 50 (Nat.add_le_add_right hN 1)
      calc (v.count + 1) * 50 * (v.R + 1) ^ 2
          ≤ ((v.N + 1) * 50) * (v.R + 1) ^ 2 :=
            Nat.mul_le_mul_right _ hge
        _ = (v.N + 1) * (v.R + 1) ^ 2 * 50 := by ring
    refine h1.trans ?_
    rw [mul_comm 50]
    exact Nat.mul_le_mul_right 50 hbill2
  have hsize : size (v.endLoop false) = size (ctx v) + size (entered v) + 1 := rfl
  have hfact : (C + 51) * bill Case.R Case.N (max e 2) v =
      C * bill Case.R Case.N (max e 2) v +
        50 * bill Case.R Case.N (max e 2) v + bill Case.R Case.N (max e 2) v := by
    rw [Nat.add_mul]; ring
  have hge1 : 1 ≤ bill Case.R Case.N (max e 2) v := by
    unfold bill
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.one_le_pow _ _ (Nat.succ_pos _))
  dsimp only
  have hctxv' : size (ctx v) ≤ C * bill Case.R Case.N (max e 2) v :=
    hctxv.trans (Nat.mul_le_mul_left C hmono)
  rw [hsize, hfact]
  omega

/-- Selector list at `b = true`: `lineup (tally m)` is the forward
`finRange` tally list. -/
theorem selector_eq (v : Case) :
    Iter.lineup (tally v.batch.m) =
      (indices v.H v.i true).map (fun k => tally k.val) := by
  have h1 : Iter.lineup (tally v.batch.m) =
      List.ofFn (fun i : Fin v.batch.m => tally i.val) := by
    simp [Iter.lined]
  rw [h1]
  simp [indices, List.ofFn_eq_map]

/-- **Recovery pass.** The single sign-stream assumption (plus `Fits` of
the context) yields `Locals.recover`:
`Fast Case.R Case.N (endLoop false) (beginLoop true)`. -/
theorem recover_pass
    (hctx : Fits Case.R Case.N (fun v => v.H.clock.radices.context v.i))
    (hsign : Fast Case.R Case.N (fun v => v.H.clock.radices.context v.i)
      (fun v => List.ofFn fun u : Fin v.count =>
        AstraSolve.signs (v.batch.swaps.sign (finProdFinEquiv.symm u).2))) :
    Fast Case.R Case.N (fun v => v.endLoop false) (fun v => v.beginLoop true) := by
  have hend : Fits Case.R Case.N (fun v => v.endLoop false) := fits_end hctx
  -- context projection from the end state
  have hctxEnd : Fast Case.R Case.N (fun v => v.endLoop false) ctx := by
    have h : Fast Case.R Case.N (fun v => v.endLoop false)
        (fun v => (v.endLoop false).1) := Fast.easy hend Easy.fst
    exact h
  -- tally pair from the end state
  have htallyEnd : Fast Case.R Case.N (fun v => v.endLoop false)
      (fun v => (tally v.batch.m, tally v.p)) :=
    hctxEnd.thenDo (fast_tallyMP_of_ctx hctx)
  -- entered records from the end state
  have hrecEnd : Fast Case.R Case.N (fun v => v.endLoop false) entered :=
    Fast.easy hend Easy.snd
  -- sign stream from the end state (the single assumption)
  have hsignEnd : Fast Case.R Case.N (fun v => v.endLoop false) signsList :=
    hctxEnd.thenDo hsign
  -- zip signs with entered records: Easy zip onto `recoveryInputs`
  have hzipRaw : Fast Case.R Case.N (fun v => v.endLoop false)
      (fun v => zipSafe ([] : Word) checkPair (signsList v, entered v)) := by
    have hpair := hsignEnd.pair hrecEnd
    exact hpair.thenDo (Fast.easy hpair.finish (Easy.zipSafe ([] : Word) checkPair))
  have htallyCntEnd : Fast Case.R Case.N (fun v => v.endLoop false)
      (fun v => tally v.count) := by
    have h := hrecEnd.thenDo (Fast.easy hrecEnd.finish (Easy.ruler Easy.identity))
    refine h.eq (fun v => ?_)
    simp [ruler, entered_length, tally, List.map_const']
  have hzipEnd : Fast Case.R Case.N (fun v => v.endLoop false) recoveryInputs := by
    have hpair := htallyCntEnd.pair hzipRaw
    refine (hpair.thenDo (Fast.easy hpair.finish
      ((easy_cut Easy.identity).fstCompose))).eq (fun v => ?_)
    have he := zipSafe_signs_entered v
    simpa [cutLists, tally_length] using he
  -- recovery rows, lifted from count to N
  have hrec2 : Fast Case.R Case.N (fun v => v.endLoop false)
      (fun v => records v.batch (decoded v.H v.i)) :=
    (htallyEnd.pair hzipEnd).thenDo
      (fast_monoN (fun v => count_le_N v) recover_rows)
  -- selector: `lineup (tally m)` via `Iter.poly_line`, from the context
  have htallyMEnd : Fast Case.R Case.N (fun v => v.endLoop false)
      (fun v => tally v.batch.m) :=
    htallyEnd.thenDo (Fast.easy htallyEnd.finish Easy.fst)
  have hdom : Dom Case.R (fun v => size (tally v.batch.m)) := by
    refine ⟨1, 3, fun v => ?_⟩
    dsimp only
    rw [size_tally, tally_length]
    have hm := m_le_R v
    simp only [pow_one]
    omega
  have hselEnd : Fast Case.R Case.N (fun v => v.endLoop false)
      (fun v => (indices v.H v.i true).map (fun k => tally k.val)) := by
    have h := htallyMEnd.thenDo (fast_of_poly Iter.poly_line hdom)
    exact h.eq (fun v => selector_eq v)
  -- assemble the begin state `(selector, (context, decoded records))`
  have hfinal : Fast Case.R Case.N (fun v => v.endLoop false)
      (fun v => ((indices v.H v.i true).map (fun k => tally k.val),
        (ctx v, records v.batch (decoded v.H v.i)))) :=
    hselEnd.pair (hctxEnd.pair hrec2)
  refine hfinal.eq (fun v => ?_)
  show ((indices v.H v.i true).map (fun k => tally k.val),
      (ctx v, records v.batch (decoded v.H v.i))) = v.beginLoop true
  rw [Case.beginLoop]
  simp only [start, state, seed, Bool.cond_true]

#print axioms recover_pass
#print axioms zipSafe_signs_entered
#print axioms fits_end

end
end AdaptiveTape.NativeFourier.ThinRun.RecoverPass
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
