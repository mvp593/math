/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedSign
import AdaptiveWalshVisitWireMint

/-! Generate all physical adapters' controls from the real parent wire. The
large slab, spectator and site tallies are paid linearly, never raised to
the degree of the compact descriptor's polynomial. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code Bits Staff Strip Carry
open OAI.Computability.NearSquareRoot PhysicalWalshNode PhysicalWalsh Space FixedPoint
open VisitSplice WalshGeneratedPhysical WalshWireBatchInput Filter
open private mint_wire_size_compact from AdaptiveWalshVisitWireMint
noncomputable section
set_option maxHeartbeats 450000
set_option maxRecDepth 4096

abbrev Wire := PhysicalWalshNode.Header.Wire
abbrev wire (p : Parent) : Wire := PhysicalWalshNode.Header.wire (A p.k) p.s
abbrev SignHeader := Tally × (Tally × Tally) × (Tally × Tally)
abbrev SignInput := (Tally × Tally) × SignHeader
abbrev Rulers := ((Tally × Tally) × Tally × Tally × Tally) ×
  (Tally × Tally × Tally × Tally) × SignInput

def rulers (p : Parent) : Rulers :=
  ((seedInput p,tally p.k,tally (walshRepairChecks p.k),tally (padding p)),
    (tally (walshShiftCount p.k),tally (slabs p),tally (slabs p*walshShiftCount p.k),tally (cells p)),
    signInput p)

def mintRegime : Regime MintIdx :=
  ⟨fun i => compactBound i.val.k, fun i => send (wire i.val),
    (Dom.base _).mono (fun i => mint_wire_size_compact i)⟩

theorem mint_k : Realizes mintRegime (fun i => i.val.k) := by
  obtain ⟨d,C,h⟩ := parentHeaderFactors_bounded
  let q (i : MintIdx) : {p : Parent // p.s.w = componentBits p.k} := ⟨i.val,i.property.1⟩
  have f : mintRegime.Has (fun i => (tally (A i.val.k),tally (W i.val.k),wire i.val,tally i.val.k)) :=
    ⟨_,⟨d,C,fun i => Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (Nat.add_le_add_right (mint_wire_size_compact i) 1) d)⟩,(h.on q).forget⟩
  exact f.ez (f := fun z : Tally × Tally × Wire × Tally => z.2.2.2) (by fun_prop)

theorem mint_sign_header : mintRegime.Has (fun i => walshSpectralBankHeader (signIndex i.val)) := by
  let pick (q : WalshSpectralGeometry) : SignHeader := (q.2.1.1,q.1,q.2.2)
  have eq (p : Parent) : pick (walshSpectralGeometry p.k p.s) = walshSpectralBankHeader (signIndex p) := by
    have aw : walshSpectralBankArity (signIndex p) = walshArity p.k := A_eq_walshArity p.k
    have hw := walshSpectralPiece_slotWidth p.k p.s p.hl
    have ab : walshSpectralBankBits (signIndex p) = grow (walshArity p.k) p.s.level := by
      change A p.k * (2 * A p.k^(p.s.level-1)) = _
      rw [A_eq_walshArity]; exact hw.2
    have hh : (signIndex p).2.2.1 = walshArity p.k^(p.s.level-1) := by
      change A p.k^(p.s.level-1) = _; rw [A_eq_walshArity]
    simp only [pick,walshSpectralGeometry,walshSpectralBankHeader,aw,ab,hw.1,hh]
    rfl
  have wh : mintRegime.Has (fun i => PhysicalWalshNode.Header.wire (walshArity i.val.k) i.val.s) := by
    simp_rw [← A_eq_walshArity]
    exact Regime.self
  have inp := Regime.Has.pair mint_k wh
  have scale : Dom mintRegime.scale (fun i => walshWireScale i.val.k +
      PhysicalWalshNode.Header.scale (walshArity i.val.k) i.val.s) := by
    refine ⟨1,3,fun i => ?_⟩
    have hw := mint_wire_size_compact i
    have hb := W_le_poly i.val.k
    dsimp only
    rw [← A_eq_walshArity,pow_one]
    change W i.val.k+i.val.k + size (wire i.val) ≤ 3*(compactBound i.val.k+1)
    change size (wire i.val) ≤ _ at hw
    unfold compactBound at hw ⊢; omega
  have hg : mintRegime.Has (fun i => walshSpectralGeometry i.val.k i.val.s) :=
    Regime.Small.chain inp ((walshSpectralGeometry_task.map (fun i : MintIdx => (i.val.k,i.val.s))).mono scale)
  simp_rw [← eq]
  exact hg.ez (f := pick) (by unfold pick; fun_prop)

theorem rulers_mint : Mint mintRegime (fun i => rulers i.val) := by
  obtain ⟨d,C,h⟩ := wireMint_factors
  have f : mintRegime.Has (fun i => i.val.factors) := ⟨_,⟨d,C,fun _ => le_rfl⟩,h.forget⟩
  have data : mintRegime.Has (fun i => wire i.val) := Regime.self
  have width : Realizes mintRegime (fun i => W i.val.k) := f.ez (Easy.snd.compose Easy.fst)
  have lbl : Realizes mintRegime (fun i => labelWidth i.val.k) :=
    f.ez (f := fun q : Parent.Factors => q.2.2.2.1) (by fun_prop)
  have shift : Realizes mintRegime (fun i => walshShiftCount i.val.k) :=
    f.ez (f := fun q : Parent.Factors => q.2.2.2.2.1) (by fun_prop)
  have chk : Realizes mintRegime (fun i => walshRepairChecks i.val.k) :=
    f.ez (f := fun q : Parent.Factors => q.2.2.2.2.2) (by fun_prop)
  have pref : Figure mintRegime (fun i => i.val.s.pref) :=
    ⟨_,data.ez (Easy.snd.compose Easy.fst),fun i => PhysicalWalshNode.Header.binary_value _⟩
  have suff : Figure mintRegime (fun i => i.val.s.suff) :=
    ⟨_,data.ez (Easy.snd.compose Easy.snd),fun i => PhysicalWalshNode.Header.binary_value _⟩
  have active : Realizes mintRegime (fun i => grow (A i.val.k) i.val.s.level) :=
    data.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
  have gs := (Figure.natural 1).maximum (pref.quotients (Figure.of_spoken width))
  have sl : Figure mintRegime (fun i => slabs i.val) := gs.multiplied (Figure.of_spoken lbl)
  have cell : Figure mintRegime (fun i => cells i.val) := ((Figure.natural 2).repeated active).multiplied suff
  have cb : Realizes mintRegime (fun i => componentBits i.val.k+1) :=
    (((Realizes.fix 96).times mint_k).plus (Realizes.fix 4)).plus (Realizes.fix 1)
  have seed := (Mint.tally (sl.multiplied cell)).pair (Mint.of_has cb)
  have aux := (Mint.of_has mint_k).pair ((Mint.of_has chk).pair (Mint.of_has (shift.minused chk)))
  have lay := (Mint.of_has shift).pair ((Mint.tally sl).pair
    ((Mint.tally (sl.multiplied (Figure.of_spoken shift))).pair (Mint.tally cell)))
  have sg := ((Mint.tally sl).pair (Mint.tally suff)).pair (Mint.of_has mint_sign_header)
  exact (seed.pair aux).pair (lay.pair sg)

#print axioms mint_k
#print axioms mint_sign_header
#print axioms rulers_mint
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
