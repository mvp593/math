/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintRate
import AdaptiveNativeGateIndep

/-! The physical shift loops synchronize at each stage. The true number of
stages is read from the uniform formula traversal, not an upper bound. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 512

def height (m : ℕ) := (predictor (fun _ : Fin m => 0) 0 (largeG m)).stageLen

theorem synced (a : Slice) : a.tree.stageLen = height a.m :=
  sameShape_stageLen_eq (sameShape_predictor_predictor _ _ _ _ _)

theorem height_bound {m : ℕ} (hm : 2 ≤ m) : height m ≤ m ^ 10 := by
  obtain ⟨hv,hg,_⟩ := large_predictor_bounds hm (fun _ => 0) 0
  unfold height; rw [Formula.stageLen_eq_grade_of_valid _ hv]
  exact hg.trans (largeG_le_pow_ten hm)

variable {I : Type} {r : Regime I} {m : I → ℕ}

theorem largeRows (hm : Realizes r m) (hR : Dom r.scale (fun i => largeR (m i))) :
    Realizes r (fun i => largeR (m i)) := by
  have d := (Figure.of_spoken hm).short_log
  exact ((Figure.natural 2).repeated (d.times ((Realizes.fix 6).times d))).pay hR

theorem heightTape (hm : Realizes r m) (ha : ∀ i, 2 ≤ m i)
    (hR : Dom r.scale (fun i => largeR (m i))) : Realizes r (fun i => height (m i)) := by
  have enc : r.Has (fun i => row (fun _ : Fin (m i) => 0)) := by
    unfold row; refine tab hm _ ?_; intros; exact Regime.fixed (0 == (1 : ZMod 2))
  have size : Dom r.scale (fun i => 4*(8*(largeG (m i)+1))^Nat.clog 2 (m i)) := by
    apply (hR.pow 12).mono
    intro i
    exact (Nat.le_succ _).trans ((Nat.le_mul_of_pos_left _ (by positivity)).trans (large_formula_le (ha i)))
  have tape := predictDeck (start := fun _ => 0) (Realizes.fix 2) (fun _ => by decide)
    (Realizes.fix 0) hm (Figure.of_spoken hm).short_log (largeDegree hm) enc
    (Realizes.fix _) (Realizes.fix _) size
  exact fpart (spart tape)

/-- Price an arbitrary short setup: any polynomial in the arity charge
and the two binary side lengths fits a single volume times poly(R). -/
def overhead (R n : I → ℕ) (i : I) := R i + Nat.clog 2 (n i+2)

def bill (R n : I → ℕ) (e : ℕ) (i : I) := (n i+1)*(R i+1)^e

theorem bill_mono {R n : I → ℕ} {d e : ℕ} (h : d ≤ e) (i : I) : bill R n d i ≤ bill R n e i :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) h)

theorem setup_price {R n a : I → ℕ} (h : Dom (overhead R n) a) :
    ∃ K e, ∀ i, a i ≤ K * bill R n e i := by
  obtain ⟨e,C,h⟩ := h
  obtain ⟨L,hL⟩ := exists_pow_clog_add_le e
  refine ⟨C*(2*L),e,fun i => (h i).trans ?_⟩
  have hb : (overhead R n i + 1) ^ e ≤ (R i+1)^e * (L*(n i+2)) := by
    apply le_trans _ (Nat.mul_le_mul_left _ (hL (n i)))
    rw [← mul_pow]; apply Nat.pow_le_pow_left
    have hmul := Nat.le_mul_of_pos_right (R i) (show 0 < 1 + (Nat.clog 2 (n i+2) + 2) + 2 by omega)
    unfold overhead; rw [Nat.add_mul,Nat.one_mul]; omega
  calc C * (overhead R n i+1)^e ≤ C * ((R i+1)^e * (L*(2*(n i+1)))) :=
          Nat.mul_le_mul_left C (hb.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
    _ = _ := by unfold bill; ac_rfl

theorem setup_task {X : Type} [Codec X] {R n : I → ℕ} {x : I → X}
    (hr : r.scale = overhead R n) (h : r.Has x) :
    ∃ e, BoundedTask (bill R n e) (bill R n e) r.header (fun i => send (x i)) := by
  obtain ⟨a,da,H⟩ := h
  have bound := r.gauge.add da
  rw [hr] at bound
  obtain ⟨C,e,hC⟩ := setup_price bound
  refine ⟨e,(BoundedTask.of_time H).bound (C+1) (C+1) ?_ ?_⟩ <;>
    intro i <;> have := hC i <;> rw [Nat.add_mul,Nat.one_mul,Nat.mul_add] <;> omega

#print axioms synced
#print axioms heightTape
#print axioms setup_task
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
