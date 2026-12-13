/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintOrdinal
import AdaptiveNativeAstraMintWave

/-! Exact flat-bank command for one stage/query on every labelled shift.
Both input and result are in physical order. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path NativeLarge NativeTileSizes
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

namespace Wave
variable (w : Wave)

/-- Reinterpret the legal buffers as records of the batch in physical order. -/
def record (x : Fin w.R → Buffer) (hx : ∀ j, Full (w.B.pencil w.p j).limits (x j))
    (k : Fin w.N) : List Word :=
  let u := (w.B.addr rfl).symm k
  (x u.1).get (u.2.cast (hx u.1).len.symm)

theorem record_at (x : Fin w.R → Buffer) (hx : ∀ j, Full (w.B.pencil w.p j).limits (x j))
    (j : Fin w.R) (z : Fin w.n) :
    w.record x hx (w.B.addr rfl (j,z)) = (x j).get (z.cast (hx j).len.symm) := by
  exact congrArg (fun u : w.B.Index => (x u.1).get (u.2.cast (hx u.1).len.symm))
    ((w.B.addr rfl).symm_apply_apply (j,z))

def packed (x : Fin w.R → Buffer) (hx : ∀ j, Full (w.B.pencil w.p j).limits (x j)) :=
  List.ofFn (w.record x hx)

theorem recover (x : Fin w.R → Buffer) (hx : ∀ j, Full (w.B.pencil w.p j).limits (x j))
    (j : Fin w.R) : List.ofFn (fun z => w.record x hx (w.B.addr rfl (j,z))) = x j := by
  apply List.ext_getElem (by rw [List.length_ofFn,(hx j).len]; rfl)
  intro k hk hk'; rw [List.getElem_ofFn,record_at]; rfl

theorem marks : Rulers R N (fun w => w.B.P) (fun w => w.B.C * w.B.S) header := by
  have h := Turn.rulers
  exact ⟨fun w => w.B.pre,fun w => Nat.two_pow_pos _,fun w => Nat.mul_pos (capacity_pos _) w.B.post,
    fun w => h.split w.turn,h.p.on turn,h.r.on turn,h.t.on turn,h.pr.on turn⟩

theorem convertOrder (x : (w : Wave) → Fin w.R → Buffer)
    (hx : ∀ w j, Full (w.B.pencil w.p j).limits (x w j)) :
    Fast R N (fun w => (w.header,w.packed (x w) (hx w))) (fun w => List.ofFn (x w)) ∧
    Fast R N (fun w => (w.header,List.ofFn (x w))) (fun w => w.packed (x w) (hx w)) := by
  let k w := Wave.record w (x w) (hx w)
  have h : Dom R (fun w => 3*(1+(Nat.clog 2 w.p+1)+2)^2) := by
    have p : Dom R Wave.p := ((Dom.const _ 2).add (Dom.base _)).mono (fun w =>
      w.small.trans (Nat.add_le_add_left (NativePrice.le_largeR w.B.arity) _))
    have l := p.mono (b := fun w => Nat.clog 2 w.p) (fun w =>
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := w.p)).le)
    exact (Dom.const _ 3).mul ((((Dom.const _ 1).add (l.add (Dom.const _ 1))).add (Dom.const _ 2)).pow 2)
  have h₁ i z : size (k i z) ≤ 3*(1+(Nat.clog 2 i.p+1)+2)^2 := by
    let u := (i.B.addr rfl).symm z
    exact record_size_le ((hx i u.1).bound _ (List.get_mem _ _))
  have both := Ordinal.both B k marks h h₁
  have e : Ordinal.shiftRows B k = fun w => List.ofFn (x w) := by
    funext w; apply congrArg List.ofFn; funext j; exact recover w _ _ j
  rw [e] at both
  exact both

def source := w.packed w.x w.full

def physical := w.packed (fun i => (w.family i).toProgram.out)
  (fun i => (w.family i).toProgram.out_full)

theorem feed : Fast R N (fun w => (w.header,w.source)) (fun w => (w.header,List.ofFn w.x)) := by
  have t := (convertOrder x full).1
  exact (Fast.easy t.start Easy.fst).pair t

theorem flat_wire : ∃ f, BoundedTask (cost f) (cost f) (fun w => send (w.header,w.source))
    (fun w => send (List.ofFn (fun i => (w.family i).toProgram.wire))) := by
  exact feed.thenDo (z := fun w : Wave => List.ofFn (fun i : Fin w.R => (w.family i).toProgram.wire)) wire

theorem flat_execute : ∃ f, BoundedTask (cost f) (cost f) (fun w => send (w.header,w.source))
    (fun w => send w.physical) := by
  have out := (convertOrder (fun w i => (w.family i).toProgram.out)
    (fun w i => (w.family i).toProgram.out_full)).2
  have cmd := feed.thenDo (z := fun w : Wave => List.ofFn (fun i : Fin w.R => (w.family i).toProgram.out)) execute
  exact ((Fast.easy feed.start Easy.fst).pair cmd).thenDo out

#print axioms convertOrder
#print axioms flat_wire
#print axioms flat_execute
end Wave
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
