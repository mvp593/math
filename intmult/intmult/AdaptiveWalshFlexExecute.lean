/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexMixed
import AdaptiveWalshAstraPredictOpen
import AdaptiveWalshFlexPipe

namespace AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical AdaptiveWalshVisitSpace AdaptiveWalshVisitLocalBudget Filter
open AstraPredict Tape Route
open private paid Live bootstrap price from AdaptiveWalshAstraPredictOpen
noncomputable section
set_option maxHeartbeats 490000
set_option synthInstance.maxSize 1024

variable (a : Budget)

def scratch (p : Parent) := min (a.scan p) (a.store p)

theorem scratch_le (p : Parent) : p.volume ≤ a.scratch p := le_min (a.scan_le p) (a.store_le p)

def Markers (op : Cmd) (L : ℕ) (p : Parent) (d : Driver p) (src : CoreSource) (x : State p) :=
  SplitCost.Locals p d src op (L*a.scan p) (L*a.scratch p) x

theorem execute (op : Cmd) (L : ℕ) : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ p : Parent, Good p k → ∀ (d : Driver p) (src : CoreSource) (x : State p),
    a.Markers op L p d src x → a.Runs p cmd K
      (.fork (send (Mint.wire p)) (packed p x)) (packed p (result p d src x)) (reachedJobs p d src x) := by
  obtain ⟨i,C,pre,A,start⟩ := bootstrap
  obtain ⟨step,j,D,B,run⟩ := SplitCost.mixed op
  obtain ⟨e,F,head⟩ := script_has.extent
  let K := (A+B)*(L+2)+2
  refine ⟨pre.join step,K,?_⟩
  filter_upwards [paid C i,paid F e,eventually_local_budget j D]
    with k fund space budget p g d src x ok body env time S child r b hr
  obtain ⟨hk,hw,low,high⟩ := g
  subst k
  let m := C*(p.k+1)^i
  have hv := volume_pos p
  have hm : m ≤ p.volume := fund p rfl low
  have hH : size (script p src (canonical p.k)) ≤ p.volume :=
    (head (⟨p,hw,high⟩,src)).trans (space p rfl low)
  have hp := (budget p rfl hw low high [] (Nat.zero_le _)).1
  have hu := a.scratch_le p
  have hpre : A*(m+(packed p x).count+1)+1 ≤ S+K*a.scratch p := by
    have z := Nat.mul_le_mul_left A
      (show m+(packed p x).count+1 ≤ (L+2)*a.scratch p by
        have := (SplitCost.Locals.ends ok).1; rw [Nat.add_mul]; omega)
    unfold K; ring_nf at z ⊢; omega
  have hpost : S+B*((L+2)*a.scratch p) ≤ S+K*a.scratch p := by unfold K; ring_nf; omega
  have q := start (⟨(⟨p,hw,high⟩,src),x⟩ : Live) (body :: env) r b hr
  have z := run p d src x L _ _ hu (min_le_left ..) hw high hp hH ok body env time S child r b hr
  have both := (q.mono le_rfl (Nat.add_le_add_left (Nat.le_of_succ_le hpre) b) le_rfl).join
    (z.mono le_rfl (Nat.add_le_add_left hpost b) hpost) hpre
  have room := Nat.add_le_add_left (Nat.mul_le_mul_left K (min_le_right (a.scan p) (a.store p))) S
  refine both.mono ?_ (Nat.add_le_add_left room b) room
  rw [Tape.jobs_length]
  have ht := a.scan_le p
  have u := price (A := A) (B := B) (L := L) (n := (p.predictorVisits src).length)
    (hv.trans ht) (hm.trans ht)
  have v := Nat.mul_le_mul_right (a.scan p) (Nat.mul_le_mul_left K
    (Nat.le_add_right ((p.predictorVisits src).length+1) ((W p.k+1)^9)))
  change A*(m+1) + (B*((p.predictorVisits src).length+1)*((L+2)*a.scan p) + _ ) + 2 ≤ _
  have := u.trans v
  omega

#print axioms execute
end
end AdaptiveTape.SharedExecution.VisitSplice.Root.Flex.Budget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
