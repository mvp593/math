/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexKey

/-! One gate machine suffices for every signed chart; only the compact
program and final one-bit-per-record sign mask depend on the chart. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot FixedPoint PhysicalWalshNode Space
open Controlled.PositionProgram.FlexStream (cover within)
open WalshGeneratedPhysical VisitSplice AstraWeighted MultiplierWorkDraft Filter
noncomputable section
set_option maxHeartbeats 500000

variable {X : Type} {r : Regime X} {P : X → Parent} {s : (i : X) → Chart (P i).k}

def queue (P : Parent) (s : Chart P.k) := (program s).map (fun q => (Mint.wire P,tag q))

theorem queue_has (wire : r.Has (fun i => Mint.wire (P i)))
    (code : r.Has (fun i => (program (s i)).map tag)) : r.Has (fun i => queue (P i) (s i)) := by
  have run := (wire.pair code).thenDo (Poly.push default default
    (Easy.identity (X := Header.Wire × Tag)).poly)
  simpa only [queue,polyPush,List.map_map,Function.comp_def,id_eq] using run

theorem queue_eq (P : X → Parent) (s : (i : X) → Chart (P i).k) (i : X) :
    instructions P s (fun j => key (P j)) i = send (queue (P i) (s i)) := by
  rw [queue,← Task.forest_send,Task.forest_map]; rfl

def routeTime (p : InterchangeProgram) (P : Parent) :=
  labelWidth P.k * (A P.k * (A P.k+3)) * stepTime p P + stepRoom P

theorem capacity (P : Parent) (h : Route.Good P P.k) : 2^(P.k/2) ≤ P.volume :=
  h.low.trans ((Nat.le_mul_of_pos_right _ (show 0 < 384*P.k+24 by omega)).trans (Nat.le_succ _))

theorem poly_paid (C d : ℕ) : ∀ᶠ k : ℕ in atTop, C*(k+1)^d ≤ 2^(k/2) := by
  filter_upwards [eventually_poly_compactBound_le_pow_half C d] with k hk
  exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by unfold compactBound; omega) _)) hk

/-- From generated tags and a streamed polarity mask to the actual chart on
physical bank trees. The cutoff does not depend on the input bank. -/
theorem chartTask (p : InterchangeProgram) (scale : ∀ i, r.scale i = (P i).k)
    (good : ∀ i, Route.Good (P i) (P i).k)
    (wire : r.Has (fun i => Mint.wire (P i)))
    (code : r.Has (fun i => (program (s i)).map tag))
    (signs : PhysicalWalsh.Mint r (fun i => mask (P i) (s i))) :
    ∃ N : ℕ, ∀ {Y : Type} (pick : Y → X) (big : ∀ y, N ≤ (P (pick y)).k) (x : (y : Y) → (P (pick y)).Bank),
    BoundedTask (fun y => routeTime p (P (pick y))) (fun y => stepRoom (P (pick y)))
      (fun y => .fork (r.header (pick y)) (bank (x y))) (fun y => bank (routeBank (s (pick y)) (x y))) := by
  have built := queue_has (s:=s) wire code
  obtain ⟨d,C,h⟩ := Regime.Small.extent built
  obtain ⟨e,B,emit⟩ := (signs.pair (PhysicalWalsh.Mint.of_has built)).bounded
  obtain ⟨n,run⟩ := primitive p
  obtain ⟨N,large⟩ := eventually_atTop.1 ((poly_paid C d).and (poly_paid B e))
  refine ⟨N+n,?_⟩
  intro Y pick big x
  let V y := (P (pick y)).volume
  let U y := stepRoom (P (pick y))
  let T y := routeTime p (P (pick y))
  have vu y : V y ≤ U y := Nat.le_add_left ..
  have ut y : U y ≤ T y := Nat.le_add_left ..
  have ready y := large _ (le_trans (Nat.le_add_right N n) (big y))
  have paid y : size (queue (P (pick y)) (s (pick y))) ≤ V y := by
    have t := h (pick y)
    rw [scale] at t
    exact t.trans ((ready y).1.trans (capacity _ (good _)))
  have output : BoundedTask V V (fun y => r.header (pick y))
      (fun y => send (mask (P (pick y)) (s (pick y)),queue (P (pick y)) (s (pick y)))) := by
    have bound y : B*(r.scale (pick y)+1)^e +
        size (mask (P (pick y)) (s (pick y)),queue (P (pick y)) (s (pick y))) + 1 ≤ 5*(V y+1) := by
      have m : size (mask (P (pick y)) (s (pick y))) ≤ 2 * V y := by
        simp only [mask,Bits.size_word,List.length_ofFn,extent,V,Parent.volume]; ring_nf; omega
      have h₁ : B*((P (pick y)).k+1)^e ≤ V y := (ready y).2.trans (capacity _ (good _))
      have h₂ := paid y
      rw [scale,size_prod]; dsimp only; omega
    exact (emit.on pick).bound 5 5 bound bound
  let R := P ∘ pick
  let chart y := s (pick y)
  have cap y : (instructions R chart (fun j => key (R j)) y).count ≤ U y := by
    rw [queue_eq]; exact (paid y).trans (vu y)
  have body := router R chart (fun j => key (R j)) (run R chart (fun _ => good _) (fun y => by
    exact le_trans (Nat.le_add_left n N) (big y))) cap vu x
  simp only [queue_eq] at body
  have early : BoundedTask T U (fun y => .fork (r.header (pick y)) (bank (x y)))
      (fun y => send ((mask (R y) (chart y),queue (R y) (chart y)),bank (x y))) := by
    apply (output.left (fun y => bank (x y))).bound 1 2
    · intro y; have := (vu y).trans (ut y); omega
    · intro y
      have h : (bank (x y)).count ≤ V y := (P (pick y)).words_le _
      have := vu y; omega
  have move : Easy (fun z : (List Bool × List (Header.Wire × Tag)) × Tree => (z.1.1,z.1.2,z.2)) := by fun_prop
  exact (early.postEasy move ut).pipe body

#print axioms chartTask
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
