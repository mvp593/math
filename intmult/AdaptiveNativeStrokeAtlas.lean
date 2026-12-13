/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEarly
import AdaptiveNativeStrokeSingleton

namespace AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AstraPivot OAI.Computability.NearSquareRoot.Interchange
noncomputable section
set_option maxHeartbeats 500000
variable {p k m n : ℕ} {hp : 0 < p} {r : Key k hp} (c : ZMod n)

abbrev limit (p k : ℕ) := 22*width p k + 2

def solo (hp : 0 < p) (j : Fin m) (s : Bool) (v : Lbl p k) :
    Script ⇑(onPair j (singleton hp c s v)) (4*width p k+1) (6*width p k+2) := by
  have h := StrokeSingleton.singletonRun hp j c s v _ (unique p k) full
  rw [StrokeFan.fan_card_length _ (unique p k) full] at h
  exact ⟨StrokeSingleton.singletonGates j c s v (axes p k),h.1,h.2.1,h.2.2⟩

structure Atlas (m : ℕ) (d : Diagram r c) where
  common : ∀ j : Fin m, Script ⇑(onPair j d.common) (Compiles.cap p k) (limit p k)
  prep : ∀ i : Pt r, Script (m := m) ⇑(onBanks (d.prep i)) (Compiles.cap p k) (limit p k)

variable [NeZero n] (hc : c * p = 1)

def compilePin (b : Pin r) : Atlas c m (b.make c hc) where
  common j := by
    have e : onPair j (b.make c hc).common = (onBanks (Relative.exchange b.project b.idem)).trans
        (onPair j (singleton hp c b.ref.side b.ref.lab)) := by
      rw [← onPair_banks j,onPair_trans]; rfl
    refine ((cross (m := m) (n := n) b).join (solo c hp j b.ref.side b.ref.lab)).retarget ?_ ?_ ?_
    · exact congrArg Equiv.toFun e.symm
    · unfold Compiles.cap width; omega
    · unfold limit; omega
  prep i := (prepare (m := m) b i c hc).retarget rfl (by unfold Compiles.cap width; omega)
    (by unfold limit; omega)

def chart (r : Key k hp) : Atlas c m (Pin.diagram c r hc) := by
  classical
  by_cases h : Nonempty (Pt r)
  · let b := (StrokeAnchor.pick r).get (Option.isSome_iff_exists.mpr
      ((StrokeAnchor.pick_some_iff r).mpr h))
    have he : b.make c hc = Pin.diagram c r hc := by
      unfold Pin.diagram
      rw [dif_pos h]
    exact cast (congrArg (Atlas c m) he) (compilePin c hc b)
  · unfold Pin.diagram
    rw [dif_neg h]
    refine ⟨fun j => ?_,fun i => (h ⟨i⟩).elim⟩
    refine Script.empty.retarget ?_ (Nat.zero_le _) (Nat.zero_le _)
    funext x; simp [onPair,visit]

/-- Both projections use the very same deterministic pin. Eliminate the
transport of the atlas before comparing its two code projections. -/
theorem chart_codes (i : Pt r) :
    let b := (StrokeAnchor.pick r).get (Option.isSome_iff_exists.mpr
      ((StrokeAnchor.pick_some_iff r).mpr ⟨i⟩))
    ((chart (m := m) c hc r).prep i).code = ((compilePin (m := m) c hc b).prep i).code ∧
    ∀ j : Fin m, ((chart c hc r).common j).code = ((compilePin c hc b).common j).code := by
  classical
  have hd : Nonempty (Pt r) := ⟨i⟩
  have aux {a b : Diagram r c} (e : a = b) (u : Atlas c m a) (v : Atlas c m b)
      (hu : HEq u v) : (u.prep i).code = (v.prep i).code ∧
        ∀ j : Fin m, (u.common j).code = (v.common j).code := by
    cases e
    cases eq_of_heq hu
    exact ⟨rfl,fun _ => rfl⟩
  apply aux
  · unfold Pin.diagram
    rw [dif_pos hd]
  · unfold chart
    rw [dif_pos hd]
    exact cast_heq _ _

#print axioms chart_codes
#print axioms solo
#print axioms compilePin
#print axioms chart
end
end AdaptiveTape.NativeSite.AstraMint.StrokeScript
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
