/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeAnchor

/-! The explicit pinned projection supplies the exact same diagram as
the abstract PID splitting. -/
namespace AdaptiveTape.AstraPivot
open OAI.Computability.NearSquareRoot.Interchange Pt
noncomputable section
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 512
variable {p k n : ℕ} {hp : 0 < p} {r : Key k hp}
namespace Pin
variable (b : Pin r)

theorem fix_signed (i : Pt r) : mask r (reduce n i.signed) = reduce n i.signed := by
  funext a; by_cases h : live r a
  · simp [mask_apply,h]
  have e : a.2 ≠ i.lab a.1 := fun e => h ⟨i,e.symm⟩
  unfold signed; cases i.side <;> simp [mask_apply,h,mark,e,reduce]

theorem fix_delta (i : Pt r) : b.project (reduce n (i.signed - b.ref.signed)) =
    reduce n (i.signed - b.ref.signed) := by
  have hm : mask r (reduce n (i.signed - b.ref.signed)) = reduce n (i.signed - b.ref.signed) := by
    rw [show reduce n (i.signed - b.ref.signed) = reduce n i.signed - reduce n b.ref.signed by
      funext a; simp [reduce],map_sub,fix_signed,fix_signed]
  rw [project_eq,read_eq,hm,reduced_weight,reduced_weight,vanish b.ref i b.alt,sub_self,zero_smul,sub_zero]

theorem split (i : Pt r) (c : ZMod n) (hc : c * p = 1) :
    Relative b.project (relative c b.ref i) where
  idem := b.idem
  pair := pair_eq c hc b.ref i
  undo := pair_eq c hc i b.ref
  gP m := by
    have hs : reduce n (i.signed - b.ref.signed) = reduce n i.signed - reduce n b.ref.signed := by
      funext j; simp [reduce]
    rw [pair_fst c hc b.ref i m,inject_signed,inject_signed,← smul_sub,← hs,map_smul,fix_delta]
  Pg x := by
    let y := b.project x
    have he : readOut c i.lab y = readOut c b.ref.lab y := by
      simp only [readOut,LinearMap.coe_mk,AddHom.coe_mk,y,b.collapse i]
    change turn i.side ((turn b.ref.side 0 + readOut c b.ref.lab y) -
      readOut c i.lab (y + inject b.ref.lab (turn b.ref.side 0))) = 0
    rw [turn_zero,map_zero,zero_add,add_zero,he,sub_self,turn_zero]

variable (c : ZMod n) [NeZero n] (hc : c * p = 1)

def common : Equiv.Perm (Triple p k n) :=
  (banks (Relative.exchange b.project b.idem)).trans (singleton hp c b.ref.side b.ref.lab)

def make (hc : c * p = 1) : Diagram r c := by
  refine ⟨b.common c,fun i => (b.split i c hc).prepare,Pt.relative c b.ref,fun i => ?_⟩
  unfold common
  rw [← Equiv.trans_assoc,← Equiv.trans_assoc,Equiv.trans_assoc _ (Relative.shear _),
      (b.split i c hc).triangle]
  apply Equiv.ext
  rintro ⟨x,m,y⟩
  let g := chart hp c b.ref.side b.ref.lab
  let u := chart hp c i.side i.lab (x,m)
  change ((g (g.symm u)).1,(g (g.symm u)).2,y) = (u.1,u.2,y)
  rw [g.apply_symm_apply]

def diagram (r : Key k hp) (hc : c * p = 1) : Diagram r c := by
  classical
  by_cases h : Nonempty (Pt r)
  · have present : (NativeSite.AstraMint.StrokeAnchor.pick r).isSome := by
      obtain ⟨b,hb⟩ := (NativeSite.AstraMint.StrokeAnchor.pick_some_iff r).mpr h
      simp [hb]
    exact ((NativeSite.AstraMint.StrokeAnchor.pick r).get present).make c hc
  · exact ⟨.refl _,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim,fun i => (h ⟨i⟩).elim⟩
end Pin
end
#print axioms Pin.split
#print axioms Pin.make
#print axioms Pin.diagram
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
