/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotDelta

/-! # Binary atlas on occupied reserves

`localSrc` and `localDst` use only two triangular shears. Both spare
banks remain occupied, the endpoint exchange is independent of j, and
unselected main slots are passed through at every conversion. -/

namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange StageLedger StageRoute
noncomputable section
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 512
variable {p k n m : ℕ} {hp : 0 < p}

abbrev Reserve (p k n : ℕ) := Outer p k (ZMod n)
abbrev Pair (n : ℕ) := Main (ZMod n)
abbrev Triple (p k n : ℕ) := One (Reserve p k n) (Pair n)
abbrev Addr (p k n m : ℕ) := Space (Reserve p k n) (Pair n) (Fin m)

def singleton (hp : 0 < p) (c : ZMod n) (s : Bool) (v : Lbl p k) : Equiv.Perm (Triple p k n) :=
  normal (chart hp c s v).toEquiv

structure Diagram (r : Key k hp) (c : ZMod n) where
  common : Equiv.Perm (Triple p k n)
  prep : Pt r → Equiv.Perm (Reserve p k n × Reserve p k n)
  rel : Pt r → ((Reserve p k n × Pair n) ≃+ (Reserve p k n × Pair n))
  squares : ∀ i : Pt r,
    (banks (prep i)).trans ((Relative.shear (rel i)).trans common) = singleton hp c i.side i.lab

variable [NeZero n] (c : ZMod n) (hc : c * p = 1)

def diagram (r : Key k hp) (hc : c * p = 1) : Diagram r c := by
  classical
  by_cases h : Nonempty (Pt r)
  · let ref := Classical.choice h
    let e := Relative.exchange (ref.projector n) (Pt.projector_idem ref)
    let a := singleton hp c ref.side ref.lab
    refine ⟨(banks e).trans a,fun i => (Pt.relative_split ref i c hc).prepare,
      Pt.relative c ref,fun i => ?_⟩
    rw [← Equiv.trans_assoc,← Equiv.trans_assoc,Equiv.trans_assoc _ (Relative.shear _),
        (Pt.relative_split ref i c hc).triangle]
    apply Equiv.ext
    rintro ⟨x,m,y⟩
    let g := chart hp c ref.side ref.lab
    let b := chart hp c i.side i.lab (x,m)
    change ((g (g.symm b)).1,(g (g.symm b)).2,y) = (b.1,b.2,y)
    rw [g.apply_symm_apply]
  · exact ⟨.refl _,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim⟩

abbrev Endpt (k : ℕ) (hp : 0 < p) (b : Bool) := Endpoint (hammingRectangle (k := k) (hp := hp)) b

def point {b : Bool} (a : Endpt k hp b) : Pt a.2.1 := ⟨(b,a.1),a.2.2⟩

variable (k m : ℕ) (hp : 0 < p)

def atlas (hc : c * p = 1) :
    Layout (hammingRectangle (k := k) (hp := hp)) (Fin m) (Addr p k n m) where
  S j v := onPair j (singleton hp c false v)
  T j v := onPair j (singleton hp c true v)
  C j r := onPair j (diagram c r hc).common
  prepareSrc e := onBanks ((diagram c e.2.1 hc).prep (point e))
  prepareDst e := onBanks ((diagram c e.2.1 hc).prep (point e))
  localSrc j e := onPair j (Relative.shear ((diagram c e.2.1 hc).rel (point e)))
  localDst j e := onPair j (Relative.shear ((diagram c e.2.1 hc).rel (point e)))
  source_triangle j e := by
    rw [← onPair_banks j,onPair_trans,onPair_trans,(diagram c e.2.1 hc).squares]; rfl
  target_triangle j e := by
    rw [← onPair_banks j,onPair_trans,onPair_trans,(diagram c e.2.1 hc).squares]; rfl

variable {k m}

def Q (j : Fin m) (x : Addr p k n m) : Addr p k n m :=
  (x.1,Function.update x.2.1 j (x.2.1 j).swap,x.2.2)

include hc in
theorem pivot (j : Fin m) (v : Lbl p k) (x : Addr p k n m) :
    ((atlas c k m hp hc).S j v).symm ((atlas c k m hp hc).T j v x) = Q j x := by
  change visit j (singleton hp c false v).symm (visit j (singleton hp c true v) x) = _
  rw [visit_visit]
  let z := (x.1,x.2.1 j,x.2.2)
  have hh : ((singleton hp c true v).trans (singleton hp c false v).symm) z =
      (x.1,(x.2.1 j).swap,x.2.2) := by
    let b := (chart hp c false v).symm (chart hp c true v (x.1,x.2.1 j))
    change (b.1,b.2,x.2.2) = _
    unfold b; rw [chart_pair]
  unfold visit
  dsimp only
  rw [show (x.1,x.2.1 j,x.2.2) = z from rfl,hh]; rfl

/-- The only field division in an address chart is by the odd p. -/
theorem prime_unit [Fact p.Prime] (hp : 2 < p) (f : ℕ) :
    ((p : ZMod (2^f))⁻¹ * p) = 1 := by
  rw [mul_comm]
  apply ZMod.mul_inv_of_unit
  rw [ZMod.isUnit_iff_coprime]
  exact ((Fact.out : p.Prime).odd_of_ne_two hp.ne').coprime_two_right.pow_right _
end
#print axioms diagram
#print axioms pivot
#print axioms prime_unit
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
