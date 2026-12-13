/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraBookSum
import AdaptiveNativeAstraMintSegment
import AdaptiveNativeStrokeWordSum
/-! # Uniform fast scalar multiplication of a residue bank -/
namespace AdaptiveTape.StrokeMinor.ScaleRows
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativeLiveFrame.Radices
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {I : Type} {R N m p len : I → ℕ}

/-- Number of copies to sum for scalar `a`: `a.val + 1`, always positive. -/
abbrev cnt (a : ∀ i, ZMod (p i)) : I → ℕ := fun i => (a i).val + 1

section Scalar
variable (hp : ∀ i, (p i).Prime) (hodd : ∀ i, p i % 2 = 1)
  (hpm : ∀ i, p i ≤ m i + 2) (hm : Dom R m) (hlen : ∀ i, len i ≤ N i)
  (a : ∀ i, ZMod (p i)) (x : ∀ i, Fin (len i) → ZMod (p i)) (hpR : Dom R p)
include hp hodd hpm hm hlen a x

/-- `(a.val + 1) • x - x = a • x` in `ZMod p`. -/
theorem smul_succ_sub (i : I) : cnt a i • x i - x i = a i • x i := by
  haveI : Fact (p i).Prime := ⟨hp i⟩
  have h1 : cnt a i • x i = a i • x i + x i := by
    show ((a i).val + 1) • x i = _
    rw [add_smul, one_smul]
    congr 1
    rw [← Nat.cast_smul_eq_nsmul (ZMod (p i)) ((a i).val) (x i)]
    simp [ZMod.natCast_zmod_val]
  rw [h1, add_sub_cancel_right]

/-- Sum of `cnt i` constant copies. -/
theorem sum_const_eq (i : I) :
    (∑ _j : Fin (cnt a i), x i) = cnt a i • x i := by
  simp [Finset.sum_const, Finset.card_univ]

/-- The input triple fits its clocks: each component is bounded by
the size of the `addBank` input `(tally p, residueBuffer x, residueBuffer x)`,
with `tally a.val` bounded by `tally p`. -/
theorem input_fits :
    Fits R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i))) := by
  haveI : ∀ i, NeZero (p i) := fun i => ⟨(hp i).pos.ne'⟩
  haveI : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  have hf := (StrokeWordSum.addBank hp hodd hpm hm hlen x x).start
  have htp : Fits R N (fun i => tally (p i)) := hf.easy Easy.fst
  have hrx : Fits R N (fun i => residueBuffer (x i)) := hf.easy Easy.snd.sndCompose
  have htv : Fits R N (fun i => tally (a i).val) := by
    obtain ⟨C, e, H⟩ := htp
    refine ⟨C, e, fun i => ?_⟩
    have hlt : (a i).val < p i := ZMod.val_lt _
    have hZi := H i
    dsimp only [] at hZi ⊢
    simp only [size_tally, tally_length] at hZi ⊢
    omega
  exact ((htp.pair htv).pair hrx).easy (by fun_prop : Easy (fun t : (Tally × Tally) × List (List Word) => (t.1.1, t.1.2, t.2)))

include hpR in
/-- **Uniform fast scalar multiplication.** From
`(tally p, tally a.val, residueBuffer x)` compute
`residueBuffer (a • x)` at clocks `(R, N)`, whenever `p` is dominated
by `R` (hence `a.val + 1` is dominated too) and `len ≤ N`. -/
theorem scaleBank :
    Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => residueBuffer (a i • x i)) := by
  haveI : ∀ i, Fact (p i).Prime := fun i => ⟨hp i⟩
  haveI : ∀ i, NeZero (p i) := fun i => ⟨(hp i).pos.ne'⟩
  have hcnt : Dom R (cnt a) := by
    refine (hpR.add (Dom.const _ 1)).mono (fun i => ?_)
    have hlt : (a i).val < p i := ZMod.val_lt _
    show (a i).val + 1 ≤ p i + 1
    omega
  have hfits := input_fits hp hodd hpm hm hlen a x
  -- tally (cnt) by appending one unit to tally (a.val).
  have htally : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => tally (cnt a i)) := by
    have e1 : Easy (fun t : Tally × Tally × List (List Word) => t.2.1 ++ [()]) :=
      (Easy.snd.fstCompose.pair (Easy.const ([()] : Tally))).compose Easy.append
    have h1 : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
        (fun i => tally (a i).val ++ [()]) :=
      Fast.easy hfits e1
    refine h1.eq (fun i => ?_)
    show tally (a i).val ++ [()] = tally (cnt a i)
    rw [← recover_tally (tally (a i).val ++ [()])]
    congr 1
    simp [cnt]
  have hxbank : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => residueBuffer (x i)) :=
    Fast.easy hfits Easy.snd.sndCompose
  have htp : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => tally (p i)) :=
    Fast.easy hfits Easy.fst
  have hkey : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => (tally (p i), residueBuffer (x i))) :=
    htp.pair hxbank
  -- Replication cost: `(cnt+1) * size key`; `size key` fits, so
  -- `cnt+1` (a Dom) times a Fits is a Cost, by `Cost.factor` flipped.
  have hkcost : Cost R N (fun i => (cnt a i + 1) * size (tally (p i), residueBuffer (x i))) := by
    have hf : Fits R N (fun i => (tally (p i), residueBuffer (x i))) := hkey.finish
    exact (Cost.factor hf (hcnt.add (Dom.const _ 1))).mono (fun i => by rw [Nat.mul_comm])
  have hcopies : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => List.replicate (cnt a i) (tally (p i), residueBuffer (x i))) :=
    Fast.replicate htally hkey hkcost
  -- Book step in `BookSum.fast` shape: key = store's tally component is
  -- ignored; the step adds `x j.1` to the accumulator (second component).
  have hstep : Fast
      (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1)
      (fun j => N j.1)
      (fun j => ((tally (p j.1), residueBuffer (x j.1)), (tally (p j.1), residueBuffer j.2.2)))
      (fun j => (tally (p j.1), residueBuffer (j.2.2 + x j.1))) := by
    -- `addBank` reindexed along the book index: `(tp, rz, rx) ↦ r(z + x)`.
    have hadd : Fast
        (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1)
        (fun j => N j.1)
        (fun j => (tally (p j.1), residueBuffer j.2.2, residueBuffer (x j.1)))
        (fun j => residueBuffer (j.2.2 + x j.1)) :=
      StrokeWordSum.addBank (I := BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)))
        (R := fun j => R j.1) (N := fun j => N j.1) (m := fun j => m j.1)
        (p := fun j => p j.1) (len := fun j => len j.1)
        (fun j => hp j.1) (fun j => hodd j.1) (fun j => hpm j.1)
        (hm.map Sigma.fst) (fun j => hlen j.1)
        (fun j => j.2.2) (fun j => x j.1)
    have hf3 := hadd.start
    have htp_book : Fits
        (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1)
        (fun j => N j.1) (fun j => tally (p j.1)) := hf3.easy Easy.fst
    have hstore_book : Fits
        (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1)
        (fun j => N j.1) (fun j => (tally (p j.1), residueBuffer j.2.2)) :=
      (hf3.easy Easy.fst).pair (hf3.easy Easy.snd.fstCompose)
    have hkey_book : Fits
        (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1)
        (fun j => N j.1) (fun j => (tally (p j.1), residueBuffer (x j.1))) := by
      obtain ⟨C, e, H⟩ := hkey.finish
      exact ⟨C, e, fun j => H j.1⟩
    have hf1 : Fits
        (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1)
        (fun j => N j.1)
        (fun j => ((tally (p j.1), residueBuffer (x j.1)), (tally (p j.1), residueBuffer j.2.2))) :=
      hkey_book.pair hstore_book
    have hreshape : Fast (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1) (fun j => N j.1)
        (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) =>
          ((tally (p j.1), residueBuffer (x j.1)), (tally (p j.1), residueBuffer j.2.2)))
        (fun j => (tally (p j.1), residueBuffer j.2.2, residueBuffer (x j.1))) := by
      have e1 : Easy (fun t : (Tally × List (List Word)) × (Tally × List (List Word)) =>
          (t.2.1, t.2.2, t.1.2)) :=
        (Easy.snd.fstCompose.pair ((Easy.snd.sndCompose).pair Easy.fst.sndCompose))
      exact Fast.easy hf1 e1
    have htpp : Fast (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) => R j.1) (fun j => N j.1)
        (fun j : BookSum.Index (cnt a) (fun i => Fin (len i) → ZMod (p i)) =>
          ((tally (p j.1), residueBuffer (x j.1)), (tally (p j.1), residueBuffer j.2.2)))
        (fun j => tally (p j.1)) :=
      Fast.easy hf1 Easy.snd.fstCompose
    exact htpp.pair (hreshape.thenDo hadd)
  have hsum := BookSum.fast (n := cnt a) (fun i => Nat.succ_pos _)
    (S := fun i => Fin (len i) → ZMod (p i))
    (sendKey := fun i _j => (tally (p i), residueBuffer (x i)))
    (store := fun i z => (tally (p i), residueBuffer z))
    (term := fun i _j => x i) (seed := fun _i => 0)
    hcnt hstep
  have hlist : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => List.ofFn (fun _j : Fin (cnt a i) => (tally (p i), residueBuffer (x i)))) := by
    refine hcopies.eq (fun i => ?_)
    apply List.ext_getElem (by simp)
    intro j hj hj'
    simp only [List.getElem_ofFn, List.getElem_replicate]
  have hseed : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => (tally (p i), residueBuffer (0 : Fin (len i) → ZMod (p i)))) := by
    have hz : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
        (fun i => residueBuffer (0 : Fin (len i) → ZMod (p i))) := by
      have h1 := hxbank.thenDo (Fast.easy hxbank.finish Step.reset_easy)
      exact (h1.thenDo (Fast.easy h1.finish Easy.snd)).eq
        (fun i => congrArg Prod.snd (Step.reset_eq (x i)))
    exact htp.pair hz
  have hboth := (hlist.pair hseed).thenDo hsum
  have hrsum : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => residueBuffer (0 + ∑ _j : Fin (cnt a i), x i)) :=
    hboth.thenDo (Fast.easy hboth.finish Easy.snd)
  have hrear_in : Fast R N (fun i => (tally (p i), tally (a i).val, residueBuffer (x i)))
      (fun i => (tally (p i), residueBuffer (0 + ∑ _j : Fin (cnt a i), x i), residueBuffer (x i))) :=
    htp.pair (hrsum.pair hxbank)
  have hsub := StrokeWordSum.subBank hp hodd hpm hm hlen
    (fun i => 0 + ∑ _j : Fin (cnt a i), x i) x
  refine (hrear_in.thenDo hsub).eq (fun i => ?_)
  rw [zero_add, sum_const_eq hp hodd hpm hm hlen a x i,
    smul_succ_sub hp hodd hpm hm hlen a x i]

end Scalar
end
end AdaptiveTape.StrokeMinor.ScaleRows

#print axioms AdaptiveTape.StrokeMinor.ScaleRows.scaleBank
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
