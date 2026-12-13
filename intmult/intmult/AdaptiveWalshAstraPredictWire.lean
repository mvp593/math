/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictMint
import AdaptiveWalshVisitTrace

/-! Starting from the real wire without parameter advice: read k from its
third tally, compute arity, batch width and all numeric axes in time poly(k),
and mint the actual tagged child headers and site locators.
Exact old order has its own interface taking only one ordinal permutation. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Mint
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip Staff Carry
open WalshGeneratedPhysical VisitSplice
open private mapRestricted from AdaptiveWalshVisitTag
noncomputable section
set_option maxHeartbeats 1600000

abbrev Index := {p : Parent // p.s.w = componentBits p.k ∧ count (A p.k) p.s ≤ 2^(2*p.k)} × CoreSource

abbrev Geometry := Tally × Tally × Header.Wire × Tally

def geometry (p : Parent) : Geometry :=
  (tally (A p.k),tally (W p.k),Header.wire (A p.k) p.s,tally p.k)

def raw (a : Geometry × Key) :=
  (((a.1.1,a.1.2.1,a.2.1),a.1.2.2.1),(a.1.2.1,a.2.2),a.1.2.2.1)

theorem raw_poly : Poly (polyPush raw) :=
  Poly.push default default (show Easy raw by unfold raw; fun_prop).poly

variable {I : Type} {ρ : Regime I} (p : I → Parent)

/-- Lift the numeric keyed tape to the physically serialized instruction list.
No `Poly` assertion on invalid child worlds is required. -/
theorem headers_has (vs : (i : I) → List (CoreVisit (p i).k))
    (hg : ρ.Has (fun i => geometry (p i)))
    (h : ρ.Has (fun i => (vs i).map (fun v => key v.2))) :
    ρ.Has (fun i => (vs i).map (p i).ins) := by
  let sites i := (vs i).map (p i).site
  have first : ρ.Has (fun i => (sites i).map Site.raw) := by
    have a := (hg.pair h).thenDo raw_poly
    have eq : (fun i => polyPush raw (geometry (p i),(vs i).map (fun v => key v.2))) =
        fun i => (sites i).map Site.raw := by
      funext i
      simp only [polyPush,sites,List.map_map]; rfl
    rw [eq] at a
    exact a
  have b := (mapRestricted _ _ Site.expand).map sites
  have last : ρ.Has (fun i => (sites i).map Site.tagged) := first.chain (b.mono first.extent)
  have e : (fun i => (sites i).map Site.tagged) = fun i => (vs i).map (p i).ins := by
    funext i
    unfold sites; rw [List.map_map]; rfl
  rw [e] at last
  exact last

theorem predictor_has (src : I → CoreSource)
    (hg : ρ.Has (fun i => geometry (p i)))
    (hs : ρ.Has (fun i => seed (p i).k)) :
    ρ.Has (fun i => ((p i).predictorVisits (src i)).map (p i).ins) := by
  apply headers_has p _ hg
  have h := hs.thenDo generate_poly
  simp only [generate_eq] at h
  simp only [Parent.predictorVisits,List.map_map,Function.comp_def]
  exact h

theorem lanes_length (k : ℕ) : (scheduledFreeRoles k).length = W k := by
  change (Finset.univ : Finset (Lane k)).toList.length = _
  rw [Finset.length_toList,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,
    Fintype.card_congr (label k),Fintype.card_fin,mul_comm]
  rfl

private theorem sized {X Y : Type} [Codec Y] (f : X → Y) (xs : List X) {B : ℕ}
    (bound : ∀ x, size (f x) ≤ B) : size (xs.map f) ≤ xs.length * (B + 1) + 1 := by
  rw [← List.ofFn_getElem_eq_map]
  exact PhysicalWalshBank.size_rows_le _ B (fun _ => bound _)

private theorem roles_size (k : ℕ) (rs : List (Lane k)) (h : rs.length ≤ W k) :
    size (rs.map laneKey) ≤ W k * (2 * W k + 1 + 1) + 1 := by
  apply (sized laneKey rs (B := 2 * W k + 1) (fun r => ?_)).trans
  · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ h) _
  simp only [laneKey,size_tally,tally_length]
  have := (role r.1 r.2).isLt; omega

def wire (p : Parent) := Header.wire (A p.k) p.s

def advisory (p : Parent) := (wire p,(scheduledFreeRoles p.k).map laneKey)

def scale (i : Index) := i.1.val.k

theorem wire_dom : Dom scale (fun i => size (wire i.1.val)) := by
  apply (((Dom.const _ 1176).mul (Dom.base scale)).add (Dom.const _ 69)).mono
  intro i
  have h := Header.scale_le_of_count (A_ge_two i.1.val.k) i.1.val.s i.1.property.2
  have hw := i.1.property.1
  simp only [Header.scale] at h
  change i.1.val.s.w = 96*i.1.val.k+4 at hw
  unfold wire scale; omega

def wireRegime : Regime Index :=
  ⟨scale,fun i => send (wire i.1.val),wire_dom⟩

def advisoryRegime : Regime Index where
  scale := scale
  header i := send (advisory i.1.val)
  gauge := by
    have w := width_dom.map (fun i : Index => i.1.val.k)
    have h₁ := Dom.const scale 1
    have t := (w.mul ((((Dom.const _ 2).mul w).add h₁).add h₁)).add h₁
    apply ((wire_dom.add t).add h₁).mono
    intro i
    change size (advisory i.1.val) ≤ _
    rw [advisory,size_prod]
    exact Nat.add_le_add_right (Nat.add_le_add (le_refl _)
      (roles_size _ _ (lanes_length i.1.val.k).le)) _

theorem readWidth (hw : ∀ i, (p i).s.w = componentBits (p i).k)
    (h : ρ.Has (fun i => wire (p i))) : Realizes ρ (fun i => (p i).k) := by
  have z : Realizes ρ (fun i => (p i).s.w+1) := h.ez (Easy.fst.compose (Easy.snd.compose Easy.snd))
  have d := (z.minused (Realizes.fix 5)).dividing (Realizes.fix 96)
  have e : (fun i => ((p i).s.w+1-5)/96) = (fun i => (p i).k) := by
    funext i
    rw [hw]
    change (96*(p i).k+4+1-5)/96 = _
    omega
  rw [e] at d
  exact d

theorem numbers_from_wire (hw : ∀ i, (p i).s.w = componentBits (p i).k)
    (h : ρ.Has (fun i => wire (p i))) :
    ρ.Has (fun i => geometry (p i)) ∧ ρ.Has (fun i => numbers (p i).k) := by
  have k : ρ.Has (fun i => tally (p i).k) := readWidth p hw h
  have dk : Dom ρ.scale (fun i => (p i).k) := k.extent.mono (by
    intro i; change (p i).k ≤ size (tally (p i).k); simp only [size_tally,tally_length]; omega)
  have take {X : Type} [Codec X] {f : ℕ → X} (q : width.Has f) : ρ.Has (fun i => f (p i).k) :=
    k.chain ((Task.BT.map q (fun i => (p i).k)).mono dk)
  exact ⟨(take arity).pair ((take batch).pair (h.pair k)),take numbers_has⟩

theorem wireHeaders : ∃ d C : ℕ,
    let t (i : Index) := C * (i.1.val.k + 1)^d
    BoundedTask t t (fun i => send (wire i.1.val))
      (fun i => send ((canonicalVisits i.1.val i.2).map i.1.val.ins)) := by
  obtain ⟨hg,hnum⟩ := numbers_from_wire (fun i : Index => i.1.val) (fun i => i.1.property.1) (Regime.self (r := wireRegime))
  have h : wireRegime.Has (fun i => (canonicalVisits i.1.val i.2).map fun v => key v.2) := by
    have a := hnum.thenDo compile_poly
    simp only [compile_eq] at a
    simp only [canonicalVisits,List.map_map,Function.comp_def,tag]
    exact a
  have b := headers_has (fun i : Index => i.1.val) (fun i => canonicalVisits i.1.val i.2) hg h
  exact bounded_of_has b

theorem exactHeaders : ∃ d C : ℕ,
    let t (i : Index) := C * (i.1.val.k + 1)^d
    BoundedTask t t (fun i => send (advisory i.1.val))
      (fun i => send ((i.1.val.predictorVisits i.2).map i.1.val.ins)) := by
  have a : advisoryRegime.Has (fun i => advisory i.1.val) := Regime.self
  obtain ⟨hg,hnum⟩ := numbers_from_wire (fun i : Index => i.1.val) (fun i => i.1.property.1) (a.ez Easy.fst)
  have roles : advisoryRegime.Has (fun i => (scheduledFreeRoles i.1.val.k).map laneKey) := a.ez Easy.snd
  have hs := (hnum.pair roles).thenDo synthesize_poly
  simp only [synthesize_eq] at hs
  have h := predictor_has (fun i : Index => i.1.val) (fun i => i.2) hg hs
  exact bounded_of_has h

#print axioms numbers_from_wire
#print axioms wireHeaders
#print axioms exactHeaders
end
end AdaptiveTape.SharedExecution.AstraPredict.Mint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
