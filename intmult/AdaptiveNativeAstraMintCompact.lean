/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintJob

/-! Compact seven-field ABI for the actual numbered-shift call. Neither a
shift row, a phase table nor any formula or program is part of this header. -/
namespace AdaptiveTape.NativeSite.AstraMint.Job
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

abbrev Compact := (Word × Word) × (Tally × Tally) × (Tally × Tally) × Tally

def compact (j : Job) : Compact :=
  ((binary j.c.a.P,binary j.c.a.S),(tally j.c.a.p,tally j.c.a.m),
    (tally j.c.stage.val,tally j.c.query.val),tally j.i.val)

def regime : Regime Job where
  scale j := j.c.scale
  header j := send j.compact
  gauge := by
    have left := domPair (Call.sideDom (fun c => c.sides.1)) (Call.sideDom (fun c => c.sides.2))
    have mid := domPair (domTally Call.pdom) (domTally Call.mdom)
    have idx := domPair (domTally Call.stageDom) (domTally Call.queryDom)
    have iD : Dom (fun j : Job => j.c.scale) (fun j => j.i.val) :=
      (Call.Rdom.map c).mono (fun j => j.i.isLt.le)
    exact domPair (left.map c) (domPair (mid.map c) (domPair (idx.map c) (domTally iD)))

theorem fields : regime.Has compact := Regime.self

theorem prime : Realizes regime (fun j => j.c.a.p) := fpart (fpart (spart fields))

theorem arity : Realizes regime (fun j => j.c.a.m) := spart (fpart (spart fields))

theorem degree : Realizes regime (fun j => largeG j.c.a.m) := largeDegree arity

def Built := regime.Has (fun j => atlas j.c.a.prime (largeG j.c.a.m))

theorem headerHas (ph : Built) : regime.Has header := by
  have rank := (cash arity).pair (spart (spart (spart fields)))
  exact (rank.pair (cash prime)).pair ((fpart fields).pair ((fpart (spart (spart fields))).pair ph))

/-- The setup charge for building the dense phase table is absorbed by the
same fixed polynomial times volume as the real call. -/
theorem prepare (ph : Built) : ∃ e, BoundedTask (due e) (due e)
    (fun j => send j.compact) (fun j => send j.header) := by
  obtain ⟨t,dt,H⟩ := headerHas ph
  obtain ⟨e,C,h⟩ := regime.gauge.add dt
  obtain ⟨K,d,hK⟩ := Call.bound 2 C e
  have hi (j : Job) : (regime.header j).count + t j ≤ K * due d j :=
    (h j).trans ((Nat.le_add_right _ _).trans (hK j.c))
  refine ⟨d,(BoundedTask.of_time H).bound (K+1) (K+1) ?_ ?_⟩
  all_goals intro j; have := hi j; rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega

private theorem x_le {e : ℕ} {out : Job → Code.Tree} (h : BoundedTask (due e) (due e) input out) :
    ∃ K, ∀ j, size j.c.x ≤ K*(due e j+1) := by
  obtain ⟨cmd,K,T⟩ := h
  refine ⟨K,fun j => ?_⟩
  obtain ⟨n,hn,H⟩ := T j [] (fun _ => []) 0 (fun _ => by simp [letters])
  have st := H.start 0
  rw [letters_here,List.length_append,Tree.spell_length] at st
  change size (j.header,j.c.x) + _ ≤ _ at st
  simp only [size_prod,Nat.zero_add] at st; omega

theorem liftTask (ph : Built) {e : ℕ} {out : Job → Code.Tree}
    (h : BoundedTask (due e) (due e) input out) :
    ∃ d, BoundedTask (due d) (due d) (fun j => send (j.compact,j.c.x)) out := by
  obtain ⟨d,pre⟩ := prepare ph
  obtain ⟨K,hx⟩ := x_le h
  refine ⟨d+e,((pre.left (fun j => send j.c.x)).compose h).bound 3 (K+3) ?_ ?_⟩
  · intro j; have := monotone (Nat.le_add_right d e) j; have := monotone (Nat.le_add_left e d) j; omega
  intro j
  change max (due d j + size j.c.x) (due e j) + 1 ≤ _
  have H := (hx j).trans (Nat.mul_le_mul_left K (Nat.succ_le_succ (monotone (Nat.le_add_left e d) j)))
  have := monotone (Nat.le_add_right d e) j; have := monotone (Nat.le_add_left e d) j
  simp only [Nat.succ_eq_add_one] at H; rw [Nat.add_mul]; omega

#print axioms prepare
#print axioms liftTask
end
end AdaptiveTape.NativeSite.AstraMint.Job
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
