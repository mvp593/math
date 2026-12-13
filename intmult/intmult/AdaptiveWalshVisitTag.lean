/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitBatch
import OAI.Computability.NearSquareRoot.PhysicalWalshCompileChildHeader

/-! Visit tag for one `VisitSplice.Site`, reusing the compiled-child descriptor
command `PhysicalWalshCompileChild.generated` with `a = A p.k - 1`.

The regime's header is exactly the compact input
`send ((tally (A p.k), tally (W p.k), tally p.visit.2.1.val), Header.wire (A p.k) p.s)`
and its scale is the size of that input, so no parent / role control is used. -/
namespace AdaptiveTape.SharedExecution.VisitSplice

open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode
open WalshGeneratedPhysical LevelRecursion

noncomputable section

namespace Site

variable (p : Site)

/-- The compact input naming arity, batch width, child axis and parent shape. -/
def compactInput : (Tally × Tally × Tally) × Header.Wire :=
  ((tally (A p.k), tally (W p.k), tally p.visit.2.1.val), Header.wire (A p.k) p.s)

/-- The tag produced for the child reached by `p.visit`. -/
def visitTag : Bool × Header.Wire :=
  (decide (0 < (visitShape p.s p.visit).level),
    Header.wire (A p.k) (visitShape p.s p.visit))

private theorem arity_pos : 0 < A p.k := by
  unfold A WalshGeneratedAxes BinaryQuery.Arity walshQueryCount
  positivity

private theorem arity_eq : A p.k - 1 + 1 = A p.k := Nat.sub_add_cancel p.arity_pos

/-- The compiled-child world corresponding to `p`, with `a = A p.k - 1`. -/
def childWorld : PhysicalWalshCompileChild.World where
  a := A p.k - 1
  W := W p.k
  axis := ⟨p.visit.2.1.val, by
    have h := p.visit.2.1.isLt
    rw [p.arity_eq]
    exact h⟩
  shape := p.s


private theorem input_childWorld : PhysicalWalshCompileChild.input p.childWorld = p.compactInput := by
  have h := p.arity_eq
  simp only [PhysicalWalshCompileChild.input, PhysicalWalshCompileChild.descriptor,
    PhysicalWalshCompileChild.params, childWorld, compactInput, h]

private theorem child_childWorld :
    PhysicalWalshCompileChild.child p.childWorld = visitShape p.s p.visit := by
  have hAA : A p.k - 1 + 1 = A p.k := p.arity_eq
  show descend ((A p.k - 1) + 1) (W p.k) p.childWorld.axis p.s
    = descend (A p.k) (W p.k) p.visit.2.1 p.s
  simp [PhysicalWalshNode.descend, childWorld, hAA]

private theorem tag_childWorld :
    PhysicalWalshCompileChild.tag p.childWorld = p.visitTag := by
  have ha : p.childWorld.a + 1 = A p.k := p.arity_eq
  unfold PhysicalWalshCompileChild.tag visitTag
  rw [p.child_childWorld, ha]

/-- Regime on `Site` whose header is the compact input above and whose scale
is its encoded size. -/
def visitRegime : Strip.Regime Site where
  scale := fun q => size q.compactInput
  header := send ∘ compactInput
  gauge := by
    have h := PhysicalWalshCompileChild.regime.gauge.map childWorld
    have hscale : (fun q : Site => PhysicalWalshCompileChild.regime.scale q.childWorld)
        = fun q => size q.compactInput :=
      funext fun q => by
        show size (PhysicalWalshCompileChild.input q.childWorld) = size q.compactInput
        rw [q.input_childWorld]
    have hheader : (fun q : Site => (PhysicalWalshCompileChild.regime.header q.childWorld).count)
        = fun q => ((send ∘ compactInput) q).count :=
      funext fun q => by
        show (send (PhysicalWalshCompileChild.input q.childWorld)).count
          = (send q.compactInput).count
        rw [q.input_childWorld]
    rw [hscale, hheader] at h
    exact h

theorem visitTag_has : visitRegime.Has Site.visitTag := by
  have h := (PhysicalWalshCompileChild.generated).map childWorld
  have hscale : (fun q : Site => PhysicalWalshCompileChild.regime.scale q.childWorld)
      = visitRegime.scale :=
    funext fun q => by
      show size (PhysicalWalshCompileChild.input q.childWorld) = size q.compactInput
      rw [q.input_childWorld]
  have hheader : (fun q : Site => PhysicalWalshCompileChild.regime.header q.childWorld)
      = visitRegime.header :=
    funext fun q => by
      show send (PhysicalWalshCompileChild.input q.childWorld) = send q.compactInput
      rw [q.input_childWorld]
  have htag : (fun q : Site => (send ∘ PhysicalWalshCompileChild.tag) q.childWorld)
      = fun q => send q.visitTag :=
    funext fun q => congrArg send q.tag_childWorld
  rw [hscale, hheader, htag] at h
  exact h

/-- Data for an instruction before the child descriptor is generated. -/
def raw := (p.compactInput,p.key)
def tagged := (p.visitTag,p.key)

theorem expand : Task.BT (size ∘ raw) (send ∘ raw) (send ∘ tagged) := by
  obtain ⟨t,ht,h⟩ := visitTag_has
  have hd : Dom (size ∘ raw) visitRegime.scale := by
    apply (Dom.base _).mono
    intro i
    change size i.compactInput ≤ size (i.compactInput,i.key)
    rw [size_prod (i.compactInput,i.key)]; dsimp only; omega
  exact ⟨t,ht.sub hd,h.left (send ∘ key)⟩

end Site

private theorem mapRestricted {I X Y : Type} [Codec X] [Codec Y] (u : I → X) (v : I → Y)
    (e : Task.BT (size ∘ u) (send ∘ u) (send ∘ v)) :
    Task.BT (fun l : List I => size (l.map u)) (fun l => send (l.map u)) (fun l => send (l.map v)) := by
  obtain ⟨t,⟨d,C,h⟩,task⟩ := e
  have r := Task.mapTask (X := I) Unit (fun _ => send ∘ u) (fun _ => send ∘ v) (a := fun _ => t)
    (B := fun _ _ => True) (task.on (fun i : {x : Unit × I // True} => i.val.2))
  have r' : Task (fun l : List I => costSum t l + size (l.map u))
      (fun l => send (l.map u)) (fun l => send (l.map v)) := by
    refine (r.on (fun l : List I => ⟨((),l),by simp⟩)).conform ?_ ?_ ?_ <;> intro l <;>
      simp only [Function.comp_def,← Task.forest_map,Task.forest_send,size]
  let U (l : List I) := size (l.map u)
  have hd : Dom U (fun l => costSum t l) := by
    apply ((Dom.base U).mul ((Dom.const U C).mul (((Dom.base U).add (Dom.const U 1)).pow d))).mono
    intro l
    have bound : costSum t l ≤ costSum (fun _ => C * (U l+1)^d) l := by
      apply costSum_le
      intro i hi
      exact (h i).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ
        (size_bel (List.mem_map_of_mem (f := u) hi)).le) d))
    refine bound.trans ?_
    simp only [costSum,List.map_const',List.sum_replicate_nat]
    exact Nat.mul_le_mul_right _ (by simpa only [List.length_map] using (duration (l.map u)).le)
  exact ⟨_,hd.add (Dom.base U),r'⟩

namespace Parent
abbrev Seed := Tally × (Tally × Tally) × Header.Wire

def seed (p : Parent) (r : Fin (W p.k)) : Seed :=
  (tally (A p.k),(tally (W p.k),tally r.val),Header.wire (A p.k) p.s)

def axes (p : Parent) (src : CoreSource) (r : Fin (W p.k)) : List (CoreVisit p.k) :=
  (List.finRange (A p.k)).map (fun a => (src,a,r))

private def emitRaw (x : Seed × Tally) := (( (x.1.1,x.1.2.1.1,x.2), x.1.2.2), x.1.2)
private def rawList (x : Seed) := polyPush emitRaw (x, Iter.lineup x.1)
private theorem rawList_poly : Poly rawList :=
  (Poly.identity.pair (Easy.fst.poly.compose Iter.poly_line)).compose
    (Poly.push (default : Seed) [] (show Easy emitRaw by unfold emitRaw; fun_prop).poly)

private theorem rawList_eq (p : Parent) (src : CoreSource) (r : Fin (W p.k)) :
    rawList (p.seed r) = ((p.axes src r).map p.site).map Site.raw := by
  simp only [rawList,seed,polyPush,Iter.lined,axes,← List.ofFn_eq_map,List.map_ofFn]; rfl

abbrev AxisRequest := (p : Parent) × CoreSource × Fin (W p.k)

/-- All axis headers for the chosen physical role, generated from a single
compact input with no payload. The source label is not needed on tape. -/
theorem axisHeaders : ∃ d C : ℕ,
    let time (i : AxisRequest) := C*(size (i.1.seed i.2.2)+1)^d
    BoundedTask time time (fun i => send (i.1.seed i.2.2))
      (fun i => send ((i.1.axes i.2.1 i.2.2).map i.1.ins)) := by
  let inp (i : AxisRequest) := i.1.seed i.2.2
  let sites (i : AxisRequest) := (i.1.axes i.2.1 i.2.2).map i.1.site
  have h₁ := rawList_poly.on (q := inp) (Dom.base _)
  have eq : (fun i => rawList (inp i)) = fun i => (sites i).map Site.raw :=
    funext (fun i => rawList_eq i.1 i.2.1 i.2.2)
  have h₂ := (mapRestricted _ _ Site.expand).map sites
  change Task.BT (size ∘ inp) (send ∘ inp) (fun i => send (rawList (inp i))) at h₁
  have heq : (fun i => send (rawList (inp i))) = (fun i => send ((sites i).map Site.raw)) :=
    funext (fun i => congrArg send (congrFun eq i))
  have h₁' := heq ▸ h₁
  obtain ⟨t,ht,h⟩ := h₁'.compose (h₂.mono (h₁'.length (Dom.base _)))
  obtain ⟨d,C,b⟩ := (Dom.base (size ∘ inp)).add ht
  refine ⟨d,C,?_⟩
  intro time
  have out (i : AxisRequest) : (sites i).map Site.tagged = (i.1.axes i.2.1 i.2.2).map i.1.ins := by
    unfold sites; rw [List.map_map]; rfl
  have r := (BoundedTask.of_time h).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (out i))
  exact r.mono (fun i => (Nat.le_add_left ..).trans (b i)) b

#print axioms axisHeaders
end Parent
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
