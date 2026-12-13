/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeEarly
import AdaptiveNativeStrokeBasicWire

/-! # `BasicWire.simple` closure for the actual stroke scripts

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor
repair / frame rates), the concrete stroke scripts `StrokeScript.prepare`
and `StrokeScript.cross` (for any `Pin`) are built only from joins of fan,
gather, masked-across and singleton-sign blocks (`StrokeScript.fan`,
`StrokeScript.gather`/`both`, `StrokeScript.masked`, signL).  None of those
blocks contains a `pull` or `post` gate, and `Gate.undo` (hence `Gate.back`)
preserves every other constructor.  Therefore every member of
`(StrokeScript.prepare b i c hc).code` and of `(StrokeScript.cross b).code`
satisfies `AdaptiveTape.StrokeMinor.BasicWire.simple` (i.e. is not
`pull`/`post`), and its gate code under `StrokeFanWireSlim40.gateCode` has
opcode tally length `< 6` (never the `pull = 6` / `post = 7` opcodes).

All parameters `p k f m` and all pins/points/coefficients vary; nothing is
specialised.  No new dependencies, no downstream imports.
Namespace `AdaptiveTape.StrokeMinor.StrokeSimpleClosure42`.
-/

namespace AdaptiveTape.StrokeMinor.StrokeSimpleClosure42

open AdaptiveTape.AstraPivot
open AdaptiveTape.AstraPivot.Gate
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraMint.StrokeFan
open AdaptiveTape.NativeSite.AstraMint.StrokeGather
open AdaptiveTape.NativeSite.AstraMint.StrokeMask
open AdaptiveTape.NativeSite.AstraMint.StrokeScript
open AdaptiveTape.StrokeMinor.BasicWire

noncomputable section

variable {p k f m : ℕ}

instance (priority := low) : NeZero (2 ^ f) := ⟨pow_ne_zero _ (by norm_num)⟩

/-- `simple` holds of every constructor except `pull`/`post`, definitionally. -/
theorem simple_cases (g : Gate p k (2 ^ f) m) (h : simple g) :
    (∃ a, g = .signL a) ∨ (∃ a, g = .signR a) ∨ (∃ a, g = .across a) ∨
      (∃ j, g = .pair j) ∨ (∃ a b c, g = .feed a b c) ∨
      (∃ j b c, g = .feedPair j b c) := by
  cases g with
  | pull j h => exact absurd h (by simp [simple])
  | post j h => exact absurd h (by simp [simple])
  | signL a => exact Or.inl ⟨a, rfl⟩
  | signR a => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | across a => exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  | pair j => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, rfl⟩)))
  | feed a b c => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, b, c, rfl⟩))))
  | feedPair j b c =>
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j, b, c, rfl⟩))))

/-- The gate opcode of a `simple` gate is never `pull = 6` or `post = 7`. -/
theorem simple_gateCode_opcode_lt (g : Gate p k (2 ^ f) m) (hg : simple g) :
    (StrokeFanWireSlim40.gateCode g).1.length < 6 ∧
      (StrokeFanWireSlim40.gateCode g).1.length ≠ 6 ∧
      (StrokeFanWireSlim40.gateCode g).1.length ≠ 7 := by
  rcases simple_cases g hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨j, rfl⟩ |
    ⟨a, b, c, rfl⟩ | ⟨j, b, c, rfl⟩ <;>
    simp [StrokeFanWireSlim40.gateCode]

/-! ## Closure under append, `Gate.back`, and `Script` combinators -/

theorem simple_of_mem_append_left {s t : List (Gate p k (2 ^ f) m)}
    (h : ∀ g ∈ s, simple g) {g : Gate p k (2 ^ f) m} (hg : g ∈ s ++ t) :
    simple g ∨ g ∈ t := by
  rcases List.mem_append.mp hg with hs | ht
  · exact Or.inl (h g hs)
  · exact Or.inr ht

theorem simple_append {s t : List (Gate p k (2 ^ f) m)}
    (hs : ∀ g ∈ s, simple g) (ht : ∀ g ∈ t, simple g) :
    ∀ g ∈ s ++ t, simple g := by
  intro g hg
  rcases List.mem_append.mp hg with hsm | htm
  · exact hs g hsm
  · exact ht g htm

theorem simple_undo (g : Gate p k (2 ^ f) m) (hg : simple g) : simple g.undo := by
  cases g with
  | pull j h => exact absurd hg (by simp [simple])
  | post j h => exact absurd hg (by simp [simple])
  | feed a b c => trivial
  | feedPair j b c => trivial
  | _ => trivial

/-- **`Gate.back` preservation**: undoing and reversing a simple list stays
simple, memberwise. -/
theorem simple_back {s : List (Gate p k (2 ^ f) m)}
    (h : ∀ g ∈ s, simple g) : ∀ g ∈ Gate.back s, simple g := by
  intro g hg
  unfold Gate.back at hg
  obtain ⟨g₀, hg₀, rfl⟩ := List.mem_map.mp hg
  exact simple_undo g₀ (h g₀ (List.mem_reverse.mp hg₀))

theorem simple_join {F G : Addr p k (2 ^ f) m → Addr p k (2 ^ f) m} {a b c d : ℕ}
    (s : Script F a b) (t : Script G c d)
    (hs : ∀ x ∈ s.code, simple x) (ht : ∀ x ∈ t.code, simple x) :
    ∀ x ∈ (s.join t).code, simple x := by
  intro x hx
  exact simple_append hs ht x hx

theorem simple_retarget {F G : Addr p k (2 ^ f) m → Addr p k (2 ^ f) m} {a b c d : ℕ}
    (s : Script F a b) (e : F = G) (ha : a ≤ c) (hb : b ≤ d)
    (hs : ∀ x ∈ s.code, simple x) :
    ∀ x ∈ (s.retarget e ha hb).code, simple x :=
  hs

theorem simple_signL (a : Axis p k) :
    ∀ g ∈ ([Gate.signL a] : List (Gate p k (2 ^ f) m)), simple g := by
  intro g hg
  simp only [List.mem_singleton] at hg
  subst hg
  trivial

/-! ## Concrete blocks: fan, gather, masked -/

theorem simple_fanBlock (b a : Axis p k) (u : Reserve p k (2 ^ f)) :
    ∀ g ∈ fanBlock (m := m) b u a, simple g := by
  intro g hg
  by_cases h : a = b
  · simp [fanBlock, h] at hg
  · simp [fanBlock, h] at hg
    rcases hg with rfl | rfl | rfl <;> trivial

theorem simple_fan (L : List (Axis p k)) (b : Axis p k) (u : Reserve p k (2 ^ f)) :
    ∀ g ∈ StrokeFan.fan (m := m) L b u, simple g := by
  intro g hg
  simp only [StrokeFan.fan, List.mem_flatMap] at hg
  obtain ⟨a, _, ha⟩ := hg
  exact simple_fanBlock b a u g ha

theorem simple_stroke (side : Bool) (b a : Axis p k) (c : ZMod (2 ^ f)) :
    ∀ g ∈ stroke (m := m) side b a c, simple g := by
  intro g hg
  cases side <;> by_cases h : a = b <;> simp [stroke, h] at hg
  · rcases hg with rfl | rfl | rfl <;> trivial
  · rcases hg with rfl | rfl | rfl <;> trivial

theorem simple_gather_list (side : Bool) (b : Axis p k)
    (φ : Reserve p k (2 ^ f) →ₗ[ZMod (2 ^ f)] ZMod (2 ^ f)) (L : List (Axis p k)) :
    ∀ g ∈ StrokeGather.gather (m := m) side b φ L, simple g := by
  intro g hg
  simp only [StrokeGather.gather, List.mem_flatMap] at hg
  obtain ⟨a, _, ha⟩ := hg
  exact simple_stroke side b a _ g ha

theorem simple_maskGates (P : Axis p k → Prop) [DecidablePred P]
    (L : List (Axis p k)) :
    ∀ g ∈ maskGates (n := 2 ^ f) (m := m) P L, simple g := by
  intro g hg
  simp only [maskGates, List.mem_map, List.mem_filter] at hg
  obtain ⟨a, _, rfl⟩ := hg
  trivial

/-! ## The actual scripts: fan, gather, both, masked -/

theorem simple_fan_script (a : Axis p k) (u : Reserve p k (2 ^ f)) (h : u a = 0) :
    ∀ g ∈ (StrokeScript.fan (m := m) (n := 2 ^ f) a u h).code, simple g :=
  simple_fan _ _ _

theorem simple_gather_script (s : Bool) (a : Axis p k)
    (φ : Reserve p k (2 ^ f) →ₗ[ZMod (2 ^ f)] ZMod (2 ^ f))
    (h : φ (spike a) = 0) :
    ∀ g ∈ (StrokeScript.gather (m := m) (n := 2 ^ f) s a φ h).code, simple g :=
  simple_gather_list s a φ _

theorem simple_both_script (a : Axis p k)
    (φ : Reserve p k (2 ^ f) →ₗ[ZMod (2 ^ f)] ZMod (2 ^ f))
    (h : φ (spike a) = 0) :
    ∀ g ∈ (StrokeScript.both (m := m) (n := 2 ^ f) a φ h).code, simple g := by
  apply simple_retarget
  apply simple_join
  · exact simple_gather_script false a φ h
  · exact simple_gather_script true a φ h

theorem simple_masked_script (P : Axis p k → Prop) [DecidablePred P] :
    ∀ g ∈ (StrokeScript.masked (n := 2 ^ f) (m := m) P).code, simple g :=
  simple_maskGates P _

/-! ## Signed, early, cross, prepare -/

variable {hp : 0 < p} {r : Key k hp} (b : Pin r) (i : Pt r) (c : ZMod (2 ^ f))

theorem simple_signed (hc : c * p = 1) :
    ∀ g ∈ (StrokeScript.signed (m := m) (n := 2 ^ f) b i c hc).code, simple g := by
  by_cases hz : StrokePre.phi b i c (StrokePre.vecA b) = 0
  · have hcode : (StrokeScript.signed (m := m) (n := 2 ^ f) b i c hc).code =
        (StrokeScript.gather (m := m) (n := 2 ^ f) false (StrokePre.anchor b)
          (StrokePre.psi b i c) ((StrokePre.psi_spike b i c).trans hz)).code := by
      unfold StrokeScript.signed
      rw [dif_pos hz]
      rfl
    rw [hcode]
    exact simple_gather_script _ _ _ _
  · have hcode : (StrokeScript.signed (m := m) (n := 2 ^ f) b i c hc).code =
        [Gate.signL (StrokePre.anchor b)] ++
          (StrokeScript.gather (m := m) (n := 2 ^ f) false (StrokePre.anchor b)
            (StrokePre.chi b i c)
            (StrokePre.chi_spike_zero b i c
              ((b.determinant i c hc).resolve_left hz))).code := by
      unfold StrokeScript.signed
      rw [dif_neg hz]
      rfl
    rw [hcode]
    exact simple_append (simple_signL _) (simple_gather_script _ _ _ _)

theorem simple_early (hc : c * p = 1) :
    ∀ g ∈ (StrokeScript.early (m := m) (n := 2 ^ f) b i c hc).code, simple g := by
  unfold StrokeScript.early
  apply simple_retarget
  apply simple_join
  · apply simple_join
    · exact simple_fan_script _ _ _
    · exact simple_signed b i c hc
  · exact simple_fan_script _ _ _

open scoped Classical in
theorem simple_cross :
    ∀ g ∈ (StrokeScript.cross (m := m) (n := 2 ^ f) b).code, simple g := by
  by_cases he : b.alt.side = b.ref.side
  · have hcode : (StrokeScript.cross (m := m) (n := 2 ^ f) b).code =
        (StrokeScript.masked (n := 2 ^ f) (m := m) (Pt.live r)).code := by
      unfold StrokeScript.cross
      rw [dif_pos he]
      rfl
    rw [hcode]
    exact simple_masked_script _
  · have h : b.adjust (spike (R := ZMod (2 ^ f)) b.z) = 0 := b.annihilate he
    have h' : (-b.adjust) (spike (R := ZMod (2 ^ f)) b.z) = 0 := by
      rw [LinearMap.neg_apply, h, neg_zero]
    have hcode : (StrokeScript.cross (m := m) (n := 2 ^ f) b).code =
        (((StrokeScript.both (m := m) (n := 2 ^ f) b.z b.adjust h).join
          (StrokeScript.masked (m := m) (n := 2 ^ f) (fun a => Pt.live r a ∧ a ≠ b.z))).join
          (StrokeScript.both (m := m) (n := 2 ^ f) b.z (-b.adjust) h')).code := by
      unfold StrokeScript.cross
      rw [dif_neg he]
      rfl
    rw [hcode]
    apply simple_join
    · apply simple_join
      · exact simple_both_script _ _ _
      · exact simple_masked_script _
    · exact simple_both_script _ _ _

/-- **Headline**: every member of the actual prepared script's code is
`BasicWire.simple`, for any pin `b`, point `i`, and coefficient `c` with
`c * p = 1` (all parameters `p k f m` vary). -/
theorem simple_prepare (hc : c * p = 1) :
    ∀ g ∈ (StrokeScript.prepare (m := m) (n := 2 ^ f) b i c hc).code, simple g := by
  have hcode : (StrokeScript.prepare (m := m) (n := 2 ^ f) b i c hc).code =
      ((StrokeScript.early (m := m) (n := 2 ^ f) b i c hc).join
        (StrokeScript.cross (m := m) (n := 2 ^ f) b)).code := rfl
  rw [hcode]
  apply simple_join
  · exact simple_early b i c hc
  · exact simple_cross b

/-- **Cross headline (no coefficient)**: every member of the actual cross
script's code, for any pin, is `BasicWire.simple`. -/
theorem simple_cross_all :
    ∀ g ∈ (StrokeScript.cross (m := m) (n := 2 ^ f) b).code, simple g :=
  simple_cross b

/-- Opcode form of the headline: no member of `prepare`'s code uses the
`pull = 6` or `post = 7` gate opcodes. -/
theorem prepare_gateCode_opcode_lt (hc : c * p = 1)
    {g : Gate p k (2 ^ f) m}
    (hg : g ∈ (StrokeScript.prepare (m := m) (n := 2 ^ f) b i c hc).code) :
    (StrokeFanWireSlim40.gateCode g).1.length < 6 :=
  (simple_gateCode_opcode_lt g (simple_prepare b i c hc g hg)).1

theorem cross_gateCode_opcode_lt
    {g : Gate p k (2 ^ f) m}
    (hg : g ∈ (StrokeScript.cross (m := m) (n := 2 ^ f) b).code) :
    (StrokeFanWireSlim40.gateCode g).1.length < 6 :=
  (simple_gateCode_opcode_lt g (simple_cross b g hg)).1

/-- Reversed (`Gate.back`) prepared code stays simple, memberwise. -/
theorem simple_back_prepare (hc : c * p = 1) :
    ∀ g ∈ Gate.back (StrokeScript.prepare (m := m) (n := 2 ^ f) b i c hc).code,
      simple g :=
  simple_back (simple_prepare b i c hc)

theorem simple_back_cross :
    ∀ g ∈ Gate.back (StrokeScript.cross (m := m) (n := 2 ^ f) b).code, simple g :=
  simple_back (simple_cross b)

#print axioms simple_cases
#print axioms simple_gateCode_opcode_lt
#print axioms simple_append
#print axioms simple_back
#print axioms simple_join
#print axioms simple_fan
#print axioms simple_gather_list
#print axioms simple_maskGates
#print axioms simple_signed
#print axioms simple_early
#print axioms simple_cross
#print axioms simple_prepare
#print axioms prepare_gateCode_opcode_lt
#print axioms simple_back_prepare

end
end AdaptiveTape.StrokeMinor.StrokeSimpleClosure42
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
