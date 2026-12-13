/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexUnroll

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode
open WalshGeneratedPhysical VisitSplice AstraWeighted Expand Filter
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 480000
variable {X : Type} {r : Regime X} {P : X → Parent}

structure Environment (r : Regime X) (P : X → Parent) : Prop where
  scale : ∀ i, r.scale i = (P i).k
  good : ∀ i, Route.Good (P i) (P i).k
  wire : r.Has (fun i => Mint.wire (P i))

def matrices {k : ℕ} (q : Forms k) := List.ofFn fun j => walshQuadraticRows (q j)

namespace Environment
variable (b : Environment r P)
include b

theorem atWidth {Y : Type} [Codec Y] {f : ℕ → Y} (hf : Mint.width.Has f) :
    r.Has (fun i => f (P i).k) := by
  have k := Mint.readWidth P (fun i => (b.good i).width) b.wire
  have e : (fun i => (P i).k) = r.scale := funext fun i => (b.scale i).symm
  have step := Task.BT.map hf (fun i => (P i).k)
  change Task.BT (fun i => (P i).k) _ _ at step
  exact k.chain (by rw [← e]; exact step)

theorem arity : Realizes r (fun i => A (P i).k) := b.atWidth Mint.arity

theorem span : Realizes r (fun i => 2*H (P i).k (P i).s) := by
  have L : Realizes r (fun i => grow (A (P i).k) (P i).s.level) :=
    b.wire.ez (Easy.fst.compose (Easy.snd.compose Easy.fst))
  convert L.dividing b.arity using 1
  funext i
  have eq : grow (A (P i).k) (P i).s.level = A (P i).k * (2*H (P i).k (P i).s) := by
    unfold grow H
    rw [Nat.mul_left_comm (A _) 2,← pow_succ',Nat.sub_add_cancel (P i).hl]
  rw [eq,Nat.mul_div_cancel_left _ (arity_pos _)]

theorem ribbonMint : PhysicalWalsh.Mint r (fun i => ribbon (P i)) := by
  have pref : Figure r (fun i => (P i).s.pref) :=
    ⟨_,b.wire.ez (Easy.snd.compose Easy.fst),fun _ => Header.binary_value _⟩
  have suff : Figure r (fun i => (P i).s.suff) :=
    ⟨_,b.wire.ez (Easy.snd.compose Easy.snd),fun _ => Header.binary_value _⟩
  have w : Realizes r (fun i => W (P i).k) := b.atWidth Mint.batch
  have g := (Figure.natural 1).maximum (pref.quotients (Figure.of_spoken w))
  have labels : r.Has (fun i => tally (labelWidth (P i).k)) := b.atWidth Mint.labels
  have sh : r.Has (fun i => tally (walshShiftCount (P i).k)) := b.atWidth Mint.shifts
  exact (PhysicalWalsh.Mint.tally g).pair (copies_mint (PhysicalWalsh.Mint.of_has labels)
    (fun _ => (volume_dims _).2.1) ((PhysicalWalsh.Mint.of_has sh).pair (PhysicalWalsh.Mint.tally suff)))

theorem keys {q : (i : X) → Forms (P i).k} (hs : r.Has (fun i => matrices (q i))) :
    r.Has (fun i => formKeys (P i) (q i)) := by
  let pack (v : (Tally × Tally × Tally) × List Word) : FormKey := (v.1.1,v.1.2,v.2)
  have h := (Regime.Has.pair (b.arity.times b.span) (Regime.Has.pair b.arity b.span)).pair hs
  have run := h.thenDo (Poly.push default default (show Easy pack by unfold pack; fun_prop).poly)
  simpa only [matrices,polyPush,List.map_ofFn,Function.comp_def,formKeys,formKey,pack,box] using run

/-- Absorb compact setup, uniformly in every choice of large parent. -/
theorem small {Y : Type} [Codec Y] {y : X → Y} (hy : r.Has y) : ∃ N : ℕ,
    ∀ {I : Type} (pick : I → X) (_ : ∀ i, N ≤ (P (pick i)).k),
      let V i := (P (pick i)).volume
      BoundedTask V V (r.header ∘ pick) (fun i => send (y (pick i))) ∧ ∀ i, size (y (pick i)) ≤ V i := by
  obtain ⟨e,B,run⟩ := Mint.bounded_of_has hy
  obtain ⟨d,C,h⟩ := Regime.Small.extent hy
  obtain ⟨N,big⟩ := eventually_atTop.1 ((poly_paid C d).and (poly_paid B e))
  refine ⟨N,?_⟩
  intro I pick large V
  have pay i : B*(r.scale (pick i)+1)^e ≤ V i := by
    rw [b.scale]; exact (big _ (large i)).2.trans (capacity _ (b.good _))
  refine ⟨(run.on pick).mono pay pay,fun i => ?_⟩
  have z := h (pick i)
  rw [b.scale] at z
  exact z.trans ((big _ (large i)).1.trans (capacity _ (b.good _)))

theorem signs {s : (i : X) → Chart (P i).k} {q : (i : X) → Forms (P i).k}
    (hq : ∀ i, Quadratic (s i) (q i)) (hs : r.Has (fun i => matrices (q i))) : ∃ N : ℕ,
    ∀ {I : Type} (pick : I → X) (_ : ∀ i, N ≤ (P (pick i)).k),
      let V i := (P (pick i)).volume
      BoundedTask V V (r.header ∘ pick) (fun i => send (mask (P (pick i)) (s (pick i)))) := by
  obtain ⟨d,C,emit⟩ := b.ribbonMint.bounded
  obtain ⟨N,big⟩ := eventually_atTop.1 (poly_paid C d)
  obtain ⟨M,run⟩ := b.small (b.keys (q:=q) hs)
  refine ⟨N+M,?_⟩
  intro I pick large V
  have head : BoundedTask V V (r.header ∘ pick) (fun i => send (ribbon (P (pick i)))) := by
    have bound i : C*(r.scale (pick i)+1)^d + size (ribbon (P (pick i))) + 1 ≤ 16*(V i+1) := by
      have pay : C*(r.scale (pick i)+1)^d ≤ V i := by
        rw [b.scale]; exact (big _ ((Nat.le_add_right ..).trans (large i))).trans (capacity _ (b.good _))
      have := ribbon_size (P (pick i)); unfold V at *; omega
    exact (emit.on pick).bound 16 16 bound bound
  have start := (run pick (fun i => (Nat.le_add_left ..).trans (large i))).1
  have scan := allForms (P ∘ pick) (fun i => b.good (pick i)) (fun i => s (pick i))
    (fun i => q (pick i)) (fun i => hq (pick i))
  exact unroll (P ∘ pick) (fun i => s (pick i)) head (cascade start scan)

#print axioms signs
end Environment
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
