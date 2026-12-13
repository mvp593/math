/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictWire
import AdaptiveWalshAstraPredictComposer

/-! Generate a physical mixed event list from the canonical wire alone.
The leading tag is false for ordinary work (real parent wire, descriptor
address and Horner degree), true for recursive work (the complete child
instruction). No bank data are duplicated by this producer. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Tape
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice Mint
open private mapRestricted from AdaptiveWalshVisitTag
noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 1024

abbrev Mark := Header.Wire × Pin
abbrev Child := (Bool × Header.Wire) × (Tally × Tally) × Header.Wire
abbrev Op := Mark ⊕ Child

def mark (p : Parent) (b : Block p.k) : Mark := (wire p,pin b)

def chunk (p : Parent) (src : CoreSource) (rs : List (Lane p.k)) (b : Block p.k) : List Op :=
  .inl (mark p b) :: (visits src rs b).map (Sum.inr ∘ p.ins)

def script (p : Parent) (src : CoreSource) (rs : List (Lane p.k)) : List Op :=
  (plan p.k).flatMap (chunk p src rs)

private abbrev Bundle := List Site × Mark
private def small (x : Bundle) := (x.1.map Site.raw,x.2)
private def large (x : Bundle) := (x.1.map Site.tagged,x.2)

private theorem expand : Task.BT (size ∘ small) (send ∘ small) (send ∘ large) := by
  obtain ⟨t,d,h⟩ := (mapRestricted _ _ Site.expand).map (Prod.fst : Bundle → List Site)
  have g : Dom (size ∘ small) (fun x : Bundle => size (x.1.map Site.raw)) := by
    apply (Dom.base _).mono
    intro x
    simp only [Function.comp_def,small,size_prod]; omega
  exact ⟨t,d.sub g,h.left (fun x => send x.2)⟩

private def prepare (a : Geometry × Packet) :=
  (polyPush raw (a.1,a.2.2),a.1.2.2.1,a.2.1)

private theorem prepare_poly : Poly prepare :=
  ((show Easy (fun a : Geometry × Packet => (a.1,a.2.2)) by fun_prop).poly.compose raw_poly).pair
    (show Easy (fun a : Geometry × Packet => (a.1.2.2.1,a.2.1)) by fun_prop).poly

private def serialize (x : List Child × Mark) : List Op :=
  [Sum.inl x.2] ++ x.1.map Sum.inr

private theorem serialize_poly : Poly serialize := by
  have a : Poly (fun x : List Child × Mark => Sum.inl (β := Child) x.2) :=
    Easy.snd.poly.compose Easy.leftSum.poly
  have b : Poly (fun x : List Child × Mark => x.1.map (Sum.inr (α := Mark))) :=
    Easy.fst.poly.compose (Poly.maps _ Easy.rightSum.poly)
  exact (a.pair b).compose Easy.cons.poly

private def bundles (p : Parent) (src : CoreSource) (rs : List (Lane p.k)) :=
  (plan p.k).map fun b => ((visits src rs b).map p.site,mark p b)

private theorem prepare_eq (p : Parent) (src : CoreSource) (rs : List (Lane p.k)) :
    polyPush prepare (geometry p,(plan p.k).map (packet rs)) =
      (bundles p src rs).map small := by
  simp only [polyPush,bundles,List.map_map,Function.comp_def,prepare,small,packet,visits]; rfl

private theorem serialize_eq (p : Parent) (src : CoreSource) (rs : List (Lane p.k)) :
    (((bundles p src rs).map large).map serialize).flatten = script p src rs := by
  simp only [bundles,List.map_map,Function.comp_def,large,serialize,script,List.flatMap_def]; rfl

variable {I : Type} {ρ : Regime I}

theorem serialize_has (par : I → Parent) (src : I → CoreSource) (rs : (i : I) → List (Lane (par i).k))
    (hg : ρ.Has (fun i => geometry (par i)))
    (hp : ρ.Has (fun i => (plan (par i).k).map (packet (rs i)))) :
    ρ.Has (fun i => script (par i) (src i) (rs i)) := by
  have h := (hg.pair hp).thenDo (Poly.push default default prepare_poly)
  have e := funext (fun i => prepare_eq (par i) (src i) (rs i))
  rw [e] at h
  have b := (mapRestricted _ _ expand).map (fun i => bundles (par i) (src i) (rs i))
  have hh : ρ.Has (fun i => (bundles (par i) (src i) (rs i)).map large) := h.chain (b.mono h.extent)
  have a := hh.thenDo ((Poly.maps _ serialize_poly).compose Easy.flatten.poly)
  simp only [serialize_eq] at a
  exact a

theorem script_has : wireRegime.Has
    (fun i => script i.1.val i.2 (canonical i.1.val.k)) := by
  obtain ⟨g,n⟩ := numbers_from_wire (fun i : Mint.Index => i.1.val) (fun i => i.1.property.1)
    (Regime.self (r := wireRegime))
  have h := n.thenDo assemble_poly
  simp only [assemble_eq] at h
  exact serialize_has (fun i : Mint.Index => i.1.val) (fun i => i.2) (fun i => canonical _) g h

theorem script_task : ∃ d C : ℕ,
    let t (i : Mint.Index) := C * (i.1.val.k + 1)^d
    BoundedTask t t (fun i => send (wire i.1.val))
      (fun i => send (script i.1.val i.2 (canonical i.1.val.k))) :=
  bounded_of_has script_has

theorem script_exact : ∃ d C : ℕ,
    let t (i : Mint.Index) := C * (i.1.val.k + 1)^d
    BoundedTask t t (fun i => send (advisory i.1.val))
      (fun i => send (script i.1.val i.2 (scheduledFreeRoles i.1.val.k))) := by
  have a : advisoryRegime.Has (fun i => advisory i.1.val) := Regime.self
  obtain ⟨g,n⟩ := numbers_from_wire (fun i : Mint.Index => i.1.val) (fun i => i.1.property.1) (a.ez Easy.fst)
  have roles : advisoryRegime.Has (fun i => (scheduledFreeRoles i.1.val.k).map laneKey) := a.ez Easy.snd
  have h := (n.pair roles).thenDo build_poly
  simp only [build_eq] at h
  exact bounded_of_has (serialize_has (fun i : Mint.Index => i.1.val) (fun i => i.2)
    (fun i => scheduledFreeRoles _) g h)

#print axioms script_task
#print axioms script_exact
#print axioms serialize_has
end
end AdaptiveTape.SharedExecution.AstraPredict.Tape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
