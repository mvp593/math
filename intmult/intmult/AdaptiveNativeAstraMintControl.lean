/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintAddress

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open NativePairLoop NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

variable {I J : Type} {r : Regime I} {s : Regime J} {u : J → I}
    {a : I → Plan} {id : I → ℕ}

/-- All inputs shared by the instructions of one formula. The bank count
and the final spectator need only binary figures, not unary counts. -/
structure Source (r : Regime I) (a : I → Plan) : Prop where
  prime : Realizes r (fun i => (a i).p)
  modulus : r.Has (fun i => (a i).l.p)
  volume : Figure r (fun i => (a i).l.n)
  post : Figure r (fun i => (a i).D.post)
  sites : r.Has (fun i => (tiles (a i).f).map (tile 0))
  phases : r.Has (fun i => atlas (a i).prime (a i).g)

theorem Source.lift (h : Source r a) (z : Access r s u) : Source s (fun j => a (u j)) :=
  ⟨z.num h.prime,z.has h.modulus,z.fig h.volume,z.fig h.post,z.has h.sites,z.has h.phases⟩

theorem Source.mintShell (h : Source r a) {fs : I → List Factor} {b S : I → ℕ}
    (hf : r.Has fs) (hb : Realizes r b) (hs : Figure r S) :
    Mint r (fun i => shell (a i).l (fs i) (b i) (S i)) := by
  have pre := h.volume.quotients ((Figure.of_spoken hb).multiplied hs)
  exact (Mint.of_has hf).pair ((Mint.of_has h.modulus).pair ((Mint.tally pre).pair
    ((Mint.of_has (cash hb)).pair (Mint.tally hs))))

theorem Source.coeff (h : Source r a) {q : I → ℕ} {z : I → ℤ}
    (hz : Realizes r (fun i => res (a i).p (z i))) :
    Mint r (fun i => ctrl (a i) (.coeff (q i) (z i))) := by
  have hw := (Figure.of_spoken h.prime).short_log.plus (Realizes.fix 1)
  have hc := (Figure.of_spoken hz).phrase_ hw
    (fun i => zmodWord_val_lt (p := (a i).p) (z i : ZMod (a i).p))
  simp only [coeffEq,scalarControl,scalarFactor]
  exact (Mint.of_has (single (hc.pair (Regime.fixed (tally 0,tally 0))))).pair
    ((Mint.of_has h.modulus).pair ((Mint.of_has (Regime.fixed (tally 1))).pair
      ((Mint.of_has (Regime.fixed (tally 1))).pair (Mint.tally h.volume))))

structure Located (r : Regime I) (w : ∀ i, Address (a i) (id i)) : Prop where
  digit : Realizes r (fun i => (w i).b)
  phase : r.Has (fun i => phaseRow (a i).prime (w i).bound.1)
  tail : Figure r (fun i => (w i).tail)

theorem Source.locate (h : Source r a) (w : ∀ i, Address (a i) (id i)) (hid : Realizes r id) :
    Located r w := by
  obtain ⟨digit,right⟩ := hitTile h.sites hid (fun i => (w i).split)
    (fun i => (splitAtId_some_spec (w i).hit).2)
  exact ⟨digit,readAtlas h.phases digit (fun i => (w i).bound.1) (fun i => (w i).bound.2),
    (spanFigure h.phases right (fun i => (w i).small)).multiplied h.post⟩

theorem Located.width {w : ∀ i, Address (a i) (id i)} (h : Located r w) :
    Realizes r (fun i => phaseRadixAt (a i).p (w i).b) := fpart h.phase

theorem Located.suffix {w : ∀ i, Address (a i) (id i)} (h : Located r w)
    {right : I → Bool} (hr : r.Has right) : Figure r (fun i => (w i).suffix (right i)) :=
  h.tail.variant (((Figure.of_spoken h.width).multiplied (Figure.of_spoken h.digit)).multiplied
    h.tail) (Classified.learn _ hr)

theorem Source.advance (h : Source r a) (hid : Realizes r id) (live : ∀ i, id i ∈ (a i).f.sumIds)
    {right : I → Bool} (hr : r.Has right) :
    Mint r (fun i => ctrl (a i) (.advance (id i) (right i))) := by
  let w i := Classical.choice (hasAddress (a i) (live i))
  have H := h.locate w hid
  simp_rw [fun i => (w i).advance (right i)]
  exact h.mintShell ((cash H.digit).thenDo poly_clockWrapFactors) H.digit (H.suffix hr)

theorem Source.mask (h : Source r a) (hid : Realizes r id) (live : ∀ i, id i ∈ (a i).f.sumIds)
    {right : I → Bool} (hr : r.Has right) {lo hi : I → ℕ} (hl : Realizes r lo) (hh : Realizes r hi) :
    Mint r (fun i => ctrl (a i) (.clockTest (id i) (right i) (lo i) (hi i))) := by
  let w i := Classical.choice (hasAddress (a i) (live i))
  have H := h.locate w hid
  simp_rw [fun i => (w i).mask (right i) (lo i) (hi i)]
  exact h.mintShell (((cash H.digit).pair ((cash hl).pair (cash hh))).thenDo
    mintRangeFactors_poly) H.digit (H.suffix hr)

theorem Source.phase (h : Source r a) (hid : Realizes r id) (live : ∀ i, id i ∈ (a i).f.sumIds) :
    Mint r (fun i => ctrl (a i) (.phase (id i))) := by
  let w i := Classical.choice (hasAddress (a i) (live i))
  have H := h.locate w hid
  have b := H.digit.times H.width
  simp_rw [fun i => (w i).phase]
  exact h.mintShell (((cash b).pair (spart H.phase)).thenDo mintMatrixFactors_poly) b
    ((Figure.of_spoken H.digit).multiplied H.tail)

#print axioms Source.advance
#print axioms Source.mask
#print axioms Source.phase
#print axioms Source.coeff
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
