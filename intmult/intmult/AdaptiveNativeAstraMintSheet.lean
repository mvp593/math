/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintAgenda
import AdaptiveNativeAstraMintCompact

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

/-- Geometry of one pencil sweep; labels, swaps and buffer data do not
participate in schedule construction. -/
structure Page where
  m : ℕ
  arity : 2 ≤ m
  p : ℕ
  prime : p.Prime
  small : p ≤ 2 + m
  P : ℕ
  S : ℕ
  pre : 0 < P
  post : 0 < S

abbrev Title := (Word × Word) × Tally × Tally
abbrev Ticket := Title × Tally × Tally

namespace Page
variable (b : Page)

abbrev R := largeR b.m
abbrev n := b.P * capacity b.m * b.S
abbrev N := b.P * b.R * capacity b.m * b.S

def title : Title := ((binary b.P,binary b.S),tally b.p,tally b.m)

def ticket (s q : ℕ) : Ticket := (b.title,tally s,tally q)

def ordinal (s q i : ℕ) : Job.Compact :=
  (b.title.1,b.title.2,(tally s,tally q),tally i)

/-- The query-zero ticket is first at every stage. Exactly one ticket per
query, with no duplication per path or per physical shift. -/
def stages : List (List Ticket) := List.ofFn (fun s : Fin (height b.m) =>
  List.ofFn (fun q : Fin (b.m+1) => b.ticket s.val q.val))

theorem split : b.N = b.R * b.n := by unfold N n; ac_rfl

theorem n_le : b.n ≤ b.N := by rw [split]; exact Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _)

theorem Rdom : Dom (overhead R n) R := (Dom.base _).mono (fun _ => Nat.le_add_right ..)

theorem mdom : Dom (overhead R n) m := Rdom.mono (fun b => NativePrice.le_largeR b.arity)

theorem pdom : Dom (overhead R n) p := ((Dom.const _ 2).add mdom).mono small

theorem title_dom : Dom (overhead R n) (fun b => size b.title) := by
  have side {x : Page → ℕ} (h : ∀ b, x b ≤ b.n) : Dom (overhead R n) (fun b => size (binary (x b))) := by
    apply domWord; simp only [binary,phrase_length]
    exact ((Dom.base (overhead R n)).add (Dom.const _ 1)).mono (fun b => Nat.add_le_add
      ((Nat.clog_mono_right 2 ((h b).trans (Nat.le_add_right ..))).trans (Nat.le_add_left ..)) le_rfl)
  have l := side (x := P) (fun b => (Nat.le_mul_of_pos_right _ (capacity_pos _)).trans
    (Nat.le_mul_of_pos_right _ b.post))
  have r := side (x := S) (fun b => Nat.le_mul_of_pos_left _ (Nat.mul_pos b.pre (capacity_pos _)))
  exact domPair (domPair l r) (domPair (domTally pdom) (domTally mdom))

def regime : Regime Page := ⟨overhead R n,fun b => send b.title,title_dom⟩

theorem agenda : regime.Has stages := by
  have h : regime.Has title := Regime.self
  have m := toNum (spart (spart h))
  refine tab (heightTape m arity Rdom) _ ?_
  intro J r u a s hs
  refine tab ((a.num m).plus (Realizes.fix 1)) _ ?_
  intro K w v z q hq
  exact ((a.comp z).has h).pair ((cash (z.num hs)).pair (cash hq))

theorem schedule : ∃ e, BoundedTask (bill R n e) (bill R n e)
    (fun b => send b.title) (fun b => send b.stages) := setup_task rfl agenda

end Page

/-- Exactly one call to the affine query at a stage, across every shift. -/
structure Turn extends Page where
  s : Fin (height m)
  q : Fin (m + 1)

namespace Turn
variable (v : Turn)

abbrev R := v.toPage.R
abbrev n := v.toPage.n
abbrev N := v.toPage.N

def ticket := v.toPage.ticket v.s.val v.q.val

def ordinal (i : Fin v.R) := v.toPage.ordinal v.s.val v.q.val i.val

def list := List.ofFn v.ordinal

theorem ticket_dom : Dom (overhead R n) (fun v => size v.ticket) := by
  have dm := Page.mdom.map toPage
  have ds := (dm.pow 10).mono (fun v => v.s.isLt.le.trans (height_bound v.arity))
  have dq := dm.mono (fun v => Nat.le_of_lt_succ v.q.isLt)
  exact domPair (Page.title_dom.map toPage) (domPair (domTally ds) (domTally dq))

def regime : Regime Turn := ⟨overhead R n,fun v => send v.ticket,ticket_dom⟩

theorem expand : regime.Has list := by
  have h : regime.Has ticket := Regime.self
  have hm := toNum (spart (spart (fpart h)))
  have hr : Realizes regime R := largeRows hm (Page.Rdom.map toPage)
  refine tab hr _ ?_
  intro J r u z i hi
  have ht := z.has h
  exact (fpart (fpart ht)).pair ((spart (fpart ht)).pair ((spart ht).pair (cash hi)))

theorem ordinals : ∃ e, BoundedTask (bill R n e) (bill R n e)
    (fun v => send v.ticket) (fun v => send v.list) := setup_task rfl expand

#print axioms Page.schedule
#print axioms ordinals
end Turn
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
