/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.FlatMiddleSchedulerRAM
import Submission.Ripple.RoleMoves

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The scheduled Walsh transform on the verifier's canonical bit tapes

The kernel character proof numbers coordinates from the high bit. The verifier
layout numbers them from the low bit. The same reversal of the input and output
indices preserves the dot product, so the actual RAM needs no permutation.
-/

namespace AdaptiveDFT.FlatMiddleCanonicalRAM
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Matrix
open FlatLabelConvolutionRAM (pack)
open AdaptiveSignedRoutingRAM.Butterfly (iterLayers)
noncomputable section

def reverseBits (k : ℕ) : Equiv.Perm (Binary.Bits k) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

private theorem pack_sum (k : ℕ) (x : Binary.Bits k) :
    pack k (reverseBits k x) = ∑ i, (x i).val*2^(i.val) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    let y : Binary.Bits k := fun i => x i.castSucc
    have ht : Fin.tail (reverseBits (k+1) x) = reverseBits k y := by
      funext i
      change x i.succ.rev = x i.rev.castSucc
      rw [Fin.rev_succ]
    rw [pack,ht,ih,Fin.sum_univ_castSucc]
    change (if x (Fin.rev 0)=0 then 0 else 2^k)+(∑ i : Fin k, (y i).val*2^i.val)=_
    rcases Binary.bit_cases (x (Fin.last k)) with hz|hz <;>
      simp [Fin.rev_zero,hz,y,Nat.add_comm]
    decide

theorem pack_loc (k : ℕ) (x : Binary.Bits k) :
    pack k (reverseBits k x) = (Binary.bits k).loc x := (pack_sum k x).trans (Binary.bits_loc k x).symm

theorem reverse_dot (k : ℕ) (u v : Binary.Bits k) :
    AdaptiveLinearCover.dot (reverseBits k u) (reverseBits k v) = Binary.dot u v := by
  exact Equiv.sum_comp Fin.revPerm (fun i => u i*v i)

private theorem transformed (k : ℕ) (v : Binary.Bits k → ℂ) (u : Binary.Bits k) :
    AdaptiveLinearCover.walsh (fun s => ((Binary.bits k).tape v).look (pack k s) 0) (reverseBits k u) =
      (Binary.wal (Fin k) *ᵥ v) u := by
  change (∑ s, AdaptiveLinearCover.sign (AdaptiveLinearCover.dot (reverseBits k u) s) * _) =
    ∑ x, Binary.wal (Fin k) u x * v x
  rw [←Equiv.sum_comp (reverseBits k)]
  apply sum_congr rfl
  intro x _
  rw [pack_loc,Layout.read,Binary.wal_apply,reverse_dot]
  rfl

/-- This is exactly the verifier's WalshBridge.walsh output expression on bits k. -/
theorem canonical_tape (k : ℕ) (v : Binary.Bits k → ℂ) (Z : Tape ℂ) (hZ : Z.len=2^k)
    (he : ∀ u : AdaptiveLinearCover.Bits (Fin k), Z.look (pack k u) 0 =
      AdaptiveLinearCover.walsh (fun x => ((Binary.bits k).tape v).look (pack k x) 0) u) :
    Z=(Binary.bits k).tape (Binary.wal (Fin k) *ᵥ v) := by
  apply Layout.verify _ _ 0 _ hZ
  intro u
  rw [←pack_loc]
  exact (he _).trans (transformed k v u)

/-- The direct finite cutoff and completed scheduled traversal use the same
canonical input and output encoding. -/
theorem direct_canonical (k : ℕ) (v : Binary.Bits k → ℂ) :
    iterLayers 1 ((Binary.bits k).tape v) k = (Binary.bits k).tape (Binary.wal (Fin k) *ᵥ v) := by
  apply canonical_tape k v _ (AdaptiveSignedRoutingRAM.Butterfly.iterLayers_len ..)
  intro u
  simpa using FlatLabelConvolutionRAM.flat_walsh k 1 ((Binary.bits k).tape v) (by simp [Layout.tape]) 0 (by decide) u

open FlatMiddleSchedulerRAM (capacity chunks peak packet solve RowWalsh)
open AdaptiveAxisPassRAM (Signal ChildPort)
open PreparedFlatMiddleBatchRAM (Traversal)
open MiddleGradeInjectionRAM (Data)
open OAI.PowerSaving.RAM.Ty

/-- The direct fallback takes the same width-and-signal argument as a
recursive Walsh child, allocating and charging each butterfly layer. -/
def direct : Prog false (p w Signal) Signal :=
  .comp (.fork (.atom .fst) (.fork (.atom (.lit 1)) (.atom .snd))) AdaptiveSignedRoutingRAM.Butterfly.direct

theorem direct_ok (k : ℕ) (v : Binary.Bits k → ℂ) :
    (run direct (k,(Binary.bits k).tape v)).OK ((Binary.bits k).tape (Binary.wal (Fin k) *ᵥ v))
      (100*(2^k+1)*(k+1)) (2*2^k+k+4) := by
  let X := (Binary.bits k).tape v
  let cap := 2*2^k+k+4
  have hn : X.len=2^k := rfl
  have hargs : (run (.fork (.atom .fst) (.fork (.atom (.lit 1)) (.atom .snd)) :
      Prog false (p w Signal) (AdaptiveSignedRoutingRAM.Butterfly.DirectInput .left)) (k,X)).OK (k,1,X) 5 cap := by
    refine ⟨rfl,?_,?_,?_⟩ <;> simp [Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,cap]
  have hd := AdaptiveSignedRoutingRAM.Butterfly.direct_ok .left 1 X k
  rw [hn,one_mul] at hd
  have h := (hargs.pass (f:=fun u => run AdaptiveSignedRoutingRAM.Butterfly.direct u)
    (hd.mono le_rfl (by dsimp [cap]; omega))).pay (t:=1) (Nat.zero_le cap)
  change (run direct (k,X)).OK _ _ _
  rw [←direct_canonical]
  have hk := Nat.two_pow_pos k
  exact h.mono (by ring_nf; omega) le_rfl

/-- Exact canonical output and charged work for the complete prepared adaptive
branch, with `v` arbitrary and every physical traversal billed once. -/
theorem scheduled_ok (h : Handler ChildPort) (low tail W B S K cap : ℕ) (Q : Traversal.T)
    (v : Binary.Bits (low+tail) → ℂ) (Y : ℕ → ℕ → Data) (work : ℕ → ℕ → ℕ)
    (hW : 0<W) (hB : 0<B) (hS : B≤S) (hN : 2^(low+tail)=K*capacity W (2^low) S)
    (hcap : peak W B (2^low) S (2^(low+tail))≤cap)
    (hfinal : 2^(low+tail)+2^low*2^tail+tail+4≤cap)
    (ht : ∀ b<K, ∀ j<chunks B S, (GradeBoundaryLinkRAM.concrete.run h (Q.1,Q.2,
      MiddleBankPackingRAM.packed W B (2^low) S (b*capacity W (2^low) S) (j*B)
        ((Binary.bits (low+tail)).tape v))).OK (Y b j) (work b j) cap)
    (hY : RowWalsh low W B S K ((Binary.bits (low+tail)).tape v) Y) :
    (solve.run h (tail,packet W B (2^low) S Q ((Binary.bits (low+tail)).tape v))).OK
      ((Binary.bits (low+tail)).tape (Binary.wal (Fin (low+tail)) *ᵥ v))
      (9000*(2^(low+tail)+1)+96*(2^(low+tail)+1)*(tail+1)+20+
        ∑ b ∈ range K, ∑ j ∈ range (chunks B S), work b j) cap := by
  rw [←direct_canonical]
  exact (FlatMiddleSchedulerRAM.solve_rows h low tail W B S K cap Q ((Binary.bits (low+tail)).tape v)
    Y work hW hB hS hN rfl hcap hfinal ht hY).1

end
end AdaptiveDFT.FlatMiddleCanonicalRAM
#print axioms AdaptiveDFT.FlatMiddleCanonicalRAM.pack_loc
#print axioms AdaptiveDFT.FlatMiddleCanonicalRAM.canonical_tape
#print axioms AdaptiveDFT.FlatMiddleCanonicalRAM.direct_canonical

#print axioms AdaptiveDFT.FlatMiddleCanonicalRAM.direct_ok
#print axioms AdaptiveDFT.FlatMiddleCanonicalRAM.scheduled_ok
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
