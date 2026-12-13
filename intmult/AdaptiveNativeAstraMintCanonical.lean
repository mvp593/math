/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintNormalize
import AdaptiveNativeAstraMintFlat

namespace AdaptiveTape.NativeSite.AstraMint.Wave
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path NativeLarge NativeTileSizes
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

variable (w : Wave)

def out (i : Fin w.R) := (w.family i).toProgram.out

theorem outFull (i : Fin w.R) : Full (w.B.pencil w.p i).limits (w.out i) :=
  (w.family i).toProgram.out_full

def read := w.B.push rfl (fun i => readFlat w.p (w.out i) (w.outFull i).len 0)

theorem read_exact : (fun k => headVal w.p (w.record w.out w.outFull k)) = w.read := by
  funext k
  obtain ⟨⟨i,z⟩,rfl⟩ := (w.B.addr rfl).surjective k
  rw [record_at,read,NativeFourier.Batch.push,Equiv.symm_apply_apply]
  exact readHead _ _ z

theorem prime_small : Dom R p := ((Dom.const _ 2).add (Dom.base _)).mono (fun w =>
  w.small.trans (Nat.add_le_add_left (NativePrice.le_largeR w.B.arity) _))

theorem canonical : Fast R N (fun w => (w.header,w.source)) (fun w => bornBank w.read) := by
  have words : Dom R (fun w => 3*(1+(Nat.clog 2 w.p+1)+2)^2) := by
    have l := prime_small.mono (b := fun w => Nat.clog 2 w.p) (fun w =>
      Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := w.p)).le)
    exact (Dom.const _ 3).mul ((((Dom.const _ 1).add (l.add (Dom.const _ 1))).add (Dom.const _ 2)).pow 2)
  have point : Dom (fun j : Across N => R j.1)
      (fun j => size (j.1.record j.1.out j.1.outFull j.2)) := by
    refine (words.map Sigma.fst).mono ?_
    intro j; let u := (j.1.B.addr rfl).symm j.2
    exact record_size_le ((j.1.outFull u.1).bound _ (List.get_mem _ _))
  have canon : Fast R N (fun w => (tally w.p,w.physical)) (fun w => bornBank w.read) := by
    refine (reduceWords (fun w : Wave => w.record w.out w.outFull) (fun w => w.prime.pos) prime_small point).eq ?_
    intro w; exact congrArg bornBank w.read_exact
  have t : Fast R N (fun w => (w.header,w.source)) physical := flat_execute
  have p : Fast R N (fun w => (w.header,w.source)) (fun w => tally w.p) :=
    Fast.easy t.start (show Easy (fun v : Ticket × Buffer => v.1.1.2.1) by fun_prop)
  exact (p.pair t).thenDo canon

#print axioms read_exact
#print axioms canonical
end
end AdaptiveTape.NativeSite.AstraMint.Wave
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
