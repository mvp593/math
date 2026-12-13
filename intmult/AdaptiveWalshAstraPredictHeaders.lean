/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictFilm
import AdaptiveWalshVisitConversion

/-! Compile numeric visit keys into genuine generated child wires, without
exposing the bank. In particular the predictor source is not an input tag:
it does not affect the generated site instructions. -/
namespace AdaptiveTape.SharedExecution.AstraPredict
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice
open private mapRestricted from AdaptiveWalshVisitTag
noncomputable section

abbrev Geometry := Tally × Tally × Header.Wire × Tally

def geometry (p : Parent) : Geometry :=
  (tally (A p.k),tally (W p.k),Header.wire (A p.k) p.s,tally p.k)

def raw (a : Geometry × Key) :=
  (((a.1.1,a.1.2.1,a.2.1),a.1.2.2.1),(a.1.2.1,a.2.2),a.1.2.2.1)

theorem raw_poly : Poly (polyPush raw) :=
  Poly.push default default (show Easy raw by unfold raw; fun_prop).poly

variable {I : Type} {ρ : Regime I} (p : I → Parent)

theorem geometry_has (hw : ∀ i, (p i).s.w = componentBits (p i).k)
    (h : ρ.Has (fun i => Header.wire (A (p i).k) (p i).s)) :
    ρ.Has (fun i => geometry (p i)) := by
  obtain ⟨d,C,run⟩ := parentHeaderFactors_bounded
  have b : Task.BT (fun i => size (Header.wire (A (p i).k) (p i).s))
      (fun i => send (Header.wire (A (p i).k) (p i).s)) (fun i => send (geometry (p i))) :=
    ⟨_,⟨d,C,fun _ => le_rfl⟩,run.forget.on (fun i => ⟨p i,hw i⟩)⟩
  exact h.chain (b.mono h.extent)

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

def input (p : Parent) := (Header.wire (A p.k) p.s,seed p.k)

abbrev Index := MintIdx × CoreSource

def regime : Regime Index := ⟨fun i => size (input i.1.val),fun i => send (input i.1.val),Dom.base _⟩

theorem bounded_of_has {Y : Type} [Codec Y] {f : I → Y} (h : ρ.Has f) :
    ∃ d C : ℕ, let t i := C * (ρ.scale i + 1)^d
    BoundedTask t t ρ.header (fun i => send (f i)) := by
  obtain ⟨_,ht,r⟩ := h
  obtain ⟨d,C,b⟩ := ρ.gauge.add ht
  exact ⟨d,C,(BoundedTask.of_time r).mono (fun i => (Nat.le_add_left ..).trans (b i)) b⟩

set_option maxHeartbeats 1800000 in
/-- Same command for every width, legal parent, and predictor site (input,
PX, PPX or Z). The seed supplies the arithmetic rulers and free incidence
codec, but not the header arity, batch width, or any child instruction. -/
theorem predictorHeaders : ∃ d C : ℕ,
    let t (i : Index) := C * (size (input i.1.val) + 1)^d
    BoundedTask t t (fun i => send (input i.1.val))
      (fun i => send ((i.1.val.predictorVisits i.2).map i.1.val.ins)) := by
  have h : regime.Has (fun i => input i.1.val) := regime.self
  have hg := geometry_has (fun i : Index => i.1.val) (fun i => i.1.property.1) (h.ez Easy.fst)
  have hseed : regime.Has (fun i => seed i.1.val.k) := h.ez Easy.snd
  have hh := predictor_has (fun i : Index => i.1.val) (fun i => i.2) hg hseed
  exact bounded_of_has hh

#print axioms headers_has
#print axioms predictorHeaders
end
end AdaptiveTape.SharedExecution.AstraPredict
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
