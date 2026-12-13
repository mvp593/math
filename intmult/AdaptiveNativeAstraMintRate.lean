/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintCall
import AdaptiveNativePricePencil
import AdaptiveNativePriceClog
import AdaptiveNativeRepairWidth

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path Formula NativeLarge NativePrice
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

variable {I : Type} {r : Regime I}

theorem initTape {x : I → ℤ} {m : I → ℕ} (hm : Realizes r m) (he : ∀ i, x i = initial (m i)) :
    Realizes r (fun i => (x i).toNat) ∧ Realizes r (fun i => (-x i).toNat) := by
  have d := (Figure.of_spoken hm).short_log
  have t := hm.times ((Realizes.fix 6).times d)
  have rt := (Figure.of_spoken t).rooted.pay ((diameter _ t).mono (fun _ => Nat.sqrt_le_self _))
  have u := hm.dividing (Realizes.fix 2)
  have v := (Realizes.fix 2).times (rt.plus (Realizes.fix 1))
  constructor
  · convert u.minused v using 1; funext i; rw [he,initial]; omega
  · convert v.minused u using 1; funext i; rw [he,initial]; omega

namespace Call

/-- Assembling the feed from the compact shift-row header, without any
phase, sum or path decisions in the tape specification. -/
theorem feed {c : I → Call} (h : r.Has (fun i => (c i).header))
    (hR : Dom r.scale (fun i => (c i).R)) :
    Feed r (fun i => (c i).a) (fun i => (c i).stage.val) (fun i => (c i).query.val) := by
  have shift := fpart (fpart h)
  have hm : Realizes r (fun i => (c i).a.m) := by simpa only [row,List.length_ofFn] using hlen shift
  have hi := initTape hm (fun i => (c i).start)
  exact ⟨toNum (spart (fpart h)),hm,hR,shift,hi.1,hi.2,
    toNum (fpart (fpart (spart (spart h)))),toNum (spart (fpart (spart (spart h)))),
    ⟨_,fpart (fpart (spart h)),fun _ => readBinary _⟩,
    ⟨_,spart (fpart (spart h)),fun _ => readBinary _⟩,spart (spart (spart h))⟩

theorem ready : Feed regime a (fun c => c.stage.val) (fun c => c.query.val) :=
  feed (r := regime) (c := fun c => c) Regime.self Rdom

/-- Each command has one arity-polynomial multiplier, independent of the
clock capacity, the pre/post split, and the data. -/
def due (e : ℕ) (c : Call) := (c.n+1)*(c.R+1)^e

theorem bound (d C e : ℕ) : ∃ K j, ∀ c : Call,
    allow regime family d C e c ≤ K * due j c := by
  obtain ⟨L,hL⟩ := exists_pow_clog_add_le e
  refine ⟨C*(2*L)+1,e+(200+24*d),fun c => ?_⟩
  have h₁ : (c.scale + 1) ^ e ≤ (c.R+1)^e * (L*(c.n+2)) := by
    apply le_trans _ (Nat.mul_le_mul_left _ (hL c.n))
    rw [← mul_pow]; apply Nat.pow_le_pow_left
    have hmul := Nat.le_mul_of_pos_right c.R (show 0 < 1 + (Nat.clog 2 (c.n+2) + 2) + 2 by omega)
    unfold scale; rw [Nat.add_mul,Nat.one_mul]; omega
  have h₂ : C * (c.scale+1)^e ≤ C*(2*L)*due (e+(200+24*d)) c := by
    calc C * (c.scale+1)^e ≤ C * ((c.R+1)^e * (L*(2*(c.n+1)))) :=
          Nat.mul_le_mul_left C (h₁.trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))))
      _ = C*(2*L)*((c.n+1)*(c.R+1)^e) := by ac_rfl
      _ ≤ _ := by unfold due; gcongr; omega
  have h₃ : c.family.clock d ≤ due (e+(200+24*d)) c := by
    apply (family_clock_le_largeR c.a _ _ _ c.full d
      (limits_bkw_add_two_le_pow24 c.a c.prime c.width)).trans
    exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ c.R) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_add_left ..)))
  rw [Nat.add_mul,Nat.one_mul]; exact Nat.add_le_add h₂ h₃

theorem priced {d C e : ℕ} {out : Call → Code.Tree}
    (h : BoundedTask (allow regime family d C e) (allow regime family d C e)
      (fun c => Code.Tree.fork (regime.header c) (send c.x)) out) :
    ∃ j, BoundedTask (due j) (due j) (fun c => send (c.header,c.x)) out := by
  obtain ⟨K,j,H⟩ := bound d C e
  exact ⟨j,h.bound (K+1) (K+1) (fun c => by have := H c; rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega)
    (fun c => by have := H c; rw [Nat.add_mul,Nat.one_mul,Nat.mul_add]; omega)⟩

/-- Exact serialized `Program.wire`, including all control paths and the
unchanged live bank, at a fixed arity polynomial times `n+1`. -/
theorem wire : ∃ e, BoundedTask (due e) (due e) (fun c => send (c.header,c.x))
    (fun c => send c.family.toProgram.wire) := by
  obtain ⟨C,e,h⟩ := ready.wire x full (d := 2) le_rfl
  exact priced (d := 2) (C := C) (e := e) h

/-- The same assertion with actual execution of the materialized controls. -/
theorem execute : ∃ e, BoundedTask (due e) (due e) (fun c => send (c.header,c.x))
    (fun c => send c.family.toProgram.out) := by
  obtain ⟨d,C,e,_,h⟩ := ready.execute x full
  exact priced (d := d) (C := C) (e := e) h

#print axioms wire
#print axioms execute
end Call
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
