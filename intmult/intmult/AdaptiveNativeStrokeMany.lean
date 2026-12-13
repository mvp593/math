/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintGroup
import AdaptiveNativeAstraMintSegment
import AdaptiveNativeAstraMintSpeed

/-! Lifting a uniform per-block `Fast` command to many blocks.

The outer index is `I`; each bank `i` has `P i` blocks (the family
`J = Across P`, with `Fin (P i)` the block index in `stream`), and each
block has `N i` entries.  A uniform `Fast R N` command on a block, with
constant-per-bank control `ctl`, is run on every block by
`Fast.parallel` (`AdaptiveNativeAstraMintFleet`), and the nested rows are
rebuilt from the flattened data by `Fast.chunks`
(`AdaptiveNativeAstraMintSegment`).  The conclusion is `Fast R (P*N)`
from `(tally P, tally N, ctl, flattened data)` to the flattened outputs.
All parameters `P`, `N`, `R` vary; positivity of `P` and `N` absorbs the
fleet price `(P+1) * (bill R N e + 1)` into `bill R (P*N) (e+1)`. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeMany
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
set_option maxHeartbeats 800000

variable {I A B C : Type} [Codec A] [Codec B] [Codec C] {R N : I → ℕ}

theorem many {P : I → ℕ} (hP : ∀ i, 0 < P i) (hN : ∀ i, 0 < N i)
    {ctl : I → C}
    {dat : ∀ i, Fin (P i) → Fin (N i) → A} {out : ∀ i, Fin (P i) → Fin (N i) → B}
    (hcall : Fast (fun j : Across P => R j.1) (fun j : Across P => N j.1)
      (fun j => (ctl j.1, List.ofFn (fun q : Fin (N j.1) => dat j.1 j.2 q)))
      (fun j => List.ofFn (fun q : Fin (N j.1) => out j.1 j.2 q))) :
    Fast R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten))
      (fun i => (List.ofFn (fun p : Fin (P i) => List.ofFn (out i p))).flatten) := by
  obtain ⟨e, he⟩ := hcall
  -- Fleet price absorbed: `fleet P (bill R N e) ≤ 8 * bill R (P*N) (e+1)`.
  have hcost : Cost R (fun i => P i * N i) (fleet P (bill R N e)) := by
    refine ⟨8, e + 1, fun i => ?_⟩
    have hP2 : P i + 1 ≤ 2 * P i := by have := hP i; omega
    have hN2 : N i + 1 ≤ 2 * N i := by have := hN i; omega
    have hbill : bill R N e i + 1 ≤ 4 * N i * (R i + 1) ^ e := by
      have h2 : bill R N e i ≤ 2 * N i * (R i + 1) ^ e := by
        unfold bill
        calc (N i + 1) * (R i + 1) ^ e ≤ (2 * N i) * (R i + 1) ^ e :=
              Nat.mul_le_mul_right _ hN2
          _ = 2 * N i * (R i + 1) ^ e := by ac_rfl
      have h3 : (1:ℕ) ≤ 2 * N i * (R i + 1) ^ e := by
        have hn : 0 < N i := hN i
        have hp : 0 < (R i + 1) ^ e := pow_pos (Nat.succ_pos _) _
        have hpos : 0 < N i * (R i + 1) ^ e := Nat.mul_pos hn hp
        have hrewrite : (2:ℕ) * N i * (R i + 1) ^ e = 2 * (N i * (R i + 1) ^ e) := by ring
        omega
      calc bill R N e i + 1 ≤ 2 * N i * (R i + 1) ^ e + 2 * N i * (R i + 1) ^ e :=
            Nat.add_le_add h2 h3
        _ = 4 * N i * (R i + 1) ^ e := by ring
    have hfleet : fleet P (bill R N e) i ≤ 8 * (P i * N i) * (R i + 1) ^ e := by
      unfold fleet
      calc (P i + 1) * (bill R N e i + 1) ≤ (2 * P i) * (4 * N i * (R i + 1) ^ e) :=
            Nat.mul_le_mul hP2 hbill
        _ = 8 * (P i * N i) * (R i + 1) ^ e := by ring
    refine hfleet.trans ?_
    unfold bill
    rw [pow_succ]
    have ha : (R i + 1) ^ e ≤ (R i + 1) ^ e * (R i + 1) := by
      conv_lhs => rw [← Nat.mul_one ((R i + 1) ^ e)]
      exact Nat.mul_le_mul_left _ (Nat.le_add_left 1 _)
    have hcore : P i * N i * (R i + 1) ^ e ≤ (P i * N i + 1) * ((R i + 1) ^ e * (R i + 1)) :=
      (Nat.mul_le_mul_right _ (Nat.le_succ _)).trans (Nat.mul_le_mul_left _ ha)
    have h8 := Nat.mul_le_mul_left 8 hcore
    have heq1 : 8 * (P i * N i) * (R i + 1) ^ e = 8 * (P i * N i * (R i + 1) ^ e) := by ring
    rw [heq1]
    exact h8
  have hrun : Fast R (fun i => P i * N i)
      (fun i => (stream (n := P) (fun j : Across P => ctl j.1) i,
        stream (n := P) (fun j : Across P => List.ofFn (dat j.1 j.2)) i))
      (stream (n := P) (fun j : Across P => List.ofFn (out j.1 j.2))) :=
    Fast.bounded hcost hcost (parallel he)
  have hcostreplicate : Cost R (fun i => P i * N i) (fun i => (P i + 1) * size (ctl i)) := by
    obtain ⟨K,hK⟩ := counts he
    apply (Cost.times K hcost).mono
    intro i
    have h : size (ctl i) ≤ K * (bill R N e i + 1) := by
      apply le_trans _ (hK ⟨i,⟨0,hP i⟩⟩).1
      change size (ctl i) ≤ size (ctl i,List.ofFn (dat i ⟨0,hP i⟩))
      simp only [size_prod]; omega
    exact (Nat.mul_le_mul_left (P i + 1) h).trans (by unfold fleet; exact le_of_eq (by ac_rfl))
  have volume := Cost.vol R (fun i => P i * N i)
  have ctrl : Fits R (fun i => P i * N i) ctl :=
    hcostreplicate.mono (fun i => Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  -- Input sizes follow from the parallel command itself, including the control.
  have hstart : Fits R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten)) :=
    ((volume.mono (b := P) (fun i => Nat.le_mul_of_pos_right _ (hN i))).unary).pair
      (((volume.mono (b := N) (fun i => Nat.le_mul_of_pos_left _ (hP i))).unary).pair
        (ctrl.pair ((hrun.start.easy Easy.snd).easy Easy.flatten)))
  have htallyP : Fast R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten))
      (fun i => tally (P i)) := Fast.easy hstart Easy.fst
  have htallyN : Fast R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten))
      (fun i => tally (N i)) := Fast.easy hstart Easy.snd.fstCompose
  have hctl' : Fast R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten))
      ctl := Fast.easy hstart Easy.snd.sndCompose.fstCompose
  have hflat : Fast R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten))
      (fun i => (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten) :=
    Fast.easy hstart (Easy.snd.sndCompose.sndCompose)
  -- Rebuild the nested input rows (one row per block, `N` wide) by chunks.
  have hrows : Fast R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten))
      (stream (n := P) (fun j : Across P => List.ofFn (fun q : Fin (N j.1) => dat j.1 j.2 q))) :=
    Fast.chunks htallyP htallyN (Cost.vol R (fun i => P i * N i))
      (fun i => List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p)))
      (fun i => List.length_ofFn) (fun i y hy => by
        obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hy; exact List.length_ofFn) hflat
  -- Replicate the constant-per-bank control across the `P` blocks.
  have hctlstream : Fast R (fun i => P i * N i)
      (fun i => (tally (P i), tally (N i), ctl i,
        (List.ofFn (fun p : Fin (P i) => List.ofFn (dat i p))).flatten))
      (stream (n := P) (fun j : Across P => ctl j.1)) := by
    refine (Fast.replicate htallyP hctl' hcostreplicate).eq (fun i => ?_)
    apply List.ext_getElem (by simp [stream])
    intro j hj hj'; simp [stream]
  -- Run the uniform block command on all blocks in parallel.
  have hboth := (hctlstream.pair hrows).thenDo hrun
  exact ((hboth.thenDo (Fast.easy hboth.finish Easy.flatten)).eq (fun i => rfl))

#print axioms many
end AdaptiveTape.NativeSite.AstraMint.StrokeMany
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
