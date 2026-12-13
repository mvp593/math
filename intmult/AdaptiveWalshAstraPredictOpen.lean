/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictMixed
import AdaptiveWalshVisitLocalBudget

/-! Wire-only producer plus actual mixed interpreter; the single ordinary
command is explicitly a premise. No ready-made schedule or predecoded
parameters occur on input. State may change at each local marker. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice AdaptiveWalshVisitSpace AdaptiveWalshVisitLocalBudget Filter
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

private theorem paid (C i : ℕ) : ∀ᶠ k : ℕ in atTop,
    ∀ p : Parent, p.k = k → 2^(p.k/2) ≤ count (A p.k) p.s → C*(p.k+1)^i ≤ p.volume := by
  filter_upwards [eventually_poly_compactBound_le_pow_half C i] with k h p hk low
  subst k
  apply (Nat.mul_le_mul_left C (Nat.pow_le_pow_left
    (show p.k+1 ≤ compactBound p.k+1 by unfold compactBound; omega) i)).trans
  exact (h.trans low).trans ((Nat.le_mul_of_pos_right _ (show 0 < 384*p.k+24 by omega)).trans (Nat.le_succ _))

private abbrev Live := (i : Mint.Index) × State i.1.val

private theorem bootstrap : ∃ i C : ℕ,
    let t (x : Live) := C * (x.1.1.val.k + 1)^i
    BoundedTask t (fun x => t x + (packed x.1.1.val x.2).count)
      (fun x => .fork (send (Mint.wire x.1.1.val)) (packed x.1.1.val x.2))
      (fun x => .fork (send (script x.1.1.val x.1.2 (canonical x.1.1.val.k))) (packed x.1.1.val x.2)) := by
  obtain ⟨i,C,h⟩ := script_task
  exact ⟨i,C,(h.on (fun x : Live => x.1)).left (fun x => packed x.1.1.val x.2)⟩

private theorem price {v m A B L n : ℕ} (hv : 1 ≤ v) (hm : m ≤ v) :
    A*(m+1) + B*(n+1)*((L+2)*v) + 2 ≤ ((A+B)*(L+2)+2)*(n+1)*v := by
  have a := Nat.mul_le_mul_left A (show m+1 ≤ 2*v by omega)
  have b := Nat.mul_le_mul_right (A*v) (show 1 ≤ n+1 by omega)
  ring_nf at a b ⊢; omega

/-- Open recursive machine. The driver is semantic only; no table of
intermediate states or child replies is supplied to the machine. -/
theorem execute (op : Cmd) (L : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ p : Parent, p.k = k → p.s.w = componentBits p.k →
    2^(p.k/2) ≤ count (A p.k) p.s → count (A p.k) p.s ≤ 2^(2*p.k) →
    ∀ (d : Driver p) (src : CoreSource) (x : State p), Locals p d src op L x →
    ∀ (body : Cmd) (env : Env) (time : Projected → ℕ) (S : ℕ),
    let qs := reachedJobs p d src x
    (∀ j ∈ qs, Port.Permit body env time S (reached j)) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (.fork (send (Mint.wire p)) (packed p x)) r)
      (pile 0 (packed p (result p d src x)) r)
      (K*((p.predictorVisits src).length+1)*p.volume + (qs.map (time ∘ reached)).sum)
      (b+(S+K*p.volume)) (S+K*p.volume) := by
  obtain ⟨i,C,pre,A,start⟩ := bootstrap
  obtain ⟨step,j,D,B,run⟩ := mixed op
  obtain ⟨e,F,head⟩ := script_has.extent
  let K := (A+B)*(L+2)+2
  refine ⟨pre.join step,K,?_⟩
  filter_upwards [paid C i,paid F e,eventually_local_budget j D]
    with k fund space budget p hk hw low high d src x ok body env time S qs child r b hr
  let m := C*(p.k+1)^i
  have hv := volume_pos p
  have hm : m ≤ p.volume := fund p hk low
  have hH : size (script p src (canonical p.k)) ≤ p.volume := by
    have h := head (⟨p,hw,high⟩,src)
    exact h.trans (space p hk low)
  have hp := (budget p hk (by rw [← hk]; exact hw) (by rw [← hk]; exact low)
    (by rw [← hk]; exact high) [] (Nat.zero_le _)).1
  have hpre : A*(m+(packed p x).count+1)+1 ≤ S+K*p.volume := by
    have a := Nat.mul_le_mul_left A
      (show m+(packed p x).count+1 ≤ (L+2)*p.volume by
        have := ok.endpoints.1; rw [Nat.add_mul]; omega)
    unfold K; ring_nf at a ⊢; omega
  have hpost : S+B*((L+2)*p.volume) ≤ S+K*p.volume := by unfold K; ring_nf; omega
  have a := start (⟨(⟨p,hw,high⟩,src),x⟩ : Live) (body :: env) r b hr
  have z := run p d src x L hw high hp hH ok body env time S child r b hr
  have both := (a.mono le_rfl (Nat.add_le_add_left (Nat.le_of_succ_le hpre) b) le_rfl).join
    (z.mono le_rfl (Nat.add_le_add_left hpost b) hpost) hpre
  refine both.mono ?_ le_rfl le_rfl
  change A*(m+1) + (B*((p.predictorVisits src).length+1)*((L+2)*p.volume) +
    (qs.map (time ∘ reached)).sum) + 2 ≤ _
  have a := price (A := A) (B := B) (L := L) (n := (p.predictorVisits src).length) hv hm
  unfold K; omega

#print axioms execute
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
