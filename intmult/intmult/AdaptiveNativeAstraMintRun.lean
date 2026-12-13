/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.IntegerMultiplication.Staff.Tabs

/-! A bounded iteration combinator for Staff. A loop state may be indexed
by *the number already visited*. Only reached sizes have to be bounded. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Strip Staff
set_option maxHeartbeats 1000000
variable {I J K X Y : Type} [Codec X] [Codec Y]
variable {r : Regime I} {s : Regime J} {t : Regime K} {u : J → I} {v : K → J}

structure Access (r : Regime I) (s : Regime J) (u : J → I) : Prop where
  scale : Dom s.scale (fun j => r.scale (u j))
  get : s.Small (fun j => r.header (u j))

theorem Access.has (a : Access r s u) {x : I → X} (h : r.Has x) :
    s.Has (fun j => x (u j)) := a.get.chain ((Task.BT.map h u).mono a.scale)

theorem Access.num (a : Access r s u) {x : I → ℕ} (h : Realizes r x) :
    Realizes s (fun j => x (u j)) := a.has (x := fun i => tally (x i)) h

theorem Access.comp (a : Access r s u) (b : Access s t v) : Access r t (fun k => u (v k)) :=
  ⟨(a.scale.map v).sub b.scale,b.has (x := fun j => r.header (u j)) a.get⟩

theorem Access.dom (a : Access r s u) {x : I → ℕ} (h : Dom r.scale x) :
    Dom s.scale (fun j => x (u j)) := (h.map u).sub a.scale

theorem tab {n : I → ℕ} (hn : Realizes r n) (w : (i : I) → Fin (n i) → X)
    (h : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ j : (k : J) → Fin (n (u k)), Realizes s (fun k => (j k).val) →
      s.Has (fun k => w (u k) (j k))) : r.Has (fun i => List.ofFn (w i)) := by
  apply harvest n hn w
  exact h (u := at_ n) ⟨Dom.base _,sendRoof n hn _ Regime.self⟩ Sigma.snd (floor_ n hn)

theorem fetch [Inhabited X] {n : I → ℕ} {f : (i : I) → Fin (n i) → X}
    (h : r.Has (fun i => List.ofFn (f i))) (j : (i : I) → Fin (n i))
    (hj : Realizes r (fun i => (j i).val)) : r.Has (fun i => f i (j i)) := by
  have h' := (h.pair (show r.Has (fun i => tally (j i).val) from hj)).ez (Iter.facile default)
  simpa only [Iter.entry] using h'

theorem toNum {n : I → ℕ} (h : r.Has (fun i => tally (n i))) : Realizes r n := h

theorem fpart {x : I → X} {y : I → Y} (h : r.Has (fun i => (x i, y i))) : r.Has x :=
  h.ez Easy.fst

theorem spart {x : I → X} {y : I → Y} (h : r.Has (fun i => (x i, y i))) : r.Has y :=
  h.ez Easy.snd

theorem extent {x : I → X} (h : r.Has x) : Dom r.scale (fun i => size (x i)) :=
  Regime.Small.extent h

theorem branch {x y : I → X} {b : I → Prop} [DecidablePred b]
    (c : Classified r b) (hx : r.Has x) (hy : r.Has y) :
    r.Has (fun i => if b i then x i else y i) := by
  obtain ⟨f,h,e⟩ := c
  convert (h.pair (hy.pair hx)).ez (Easy.ifst Easy.fst Easy.snd) using 1
  funext i; cases v : f i <;> have u := e i <;> simp [v ▸ u]

theorem eqNum {x y : I → ℕ} (hx : Realizes r x) (hy : Realizes r y) :
    Classified r (fun i => x i = y i) := by
  refine ⟨fun i => decide (x i = y i),?_,fun _ => by simp⟩
  simpa only [tally_length] using ((show r.Has (fun i => tally (x i)) from hx).pair
    (show r.Has (fun i => tally (y i)) from hy)).ez Iter.linked

private theorem pay (d : ℕ) (l : Tally) :
    Task.foldCost (fun x _ => d + (send x).count) l = (d+2)*l.length+1 := by
  induction l with
  | nil => simp [Task.foldCost]
  | cons x l ih => rw [Task.foldCost,ih,List.length_cons,Nat.mul_succ]; change d + 1 + 1 + _ = _; omega

/-- The stack contains the original header, the index, and the current state.
The remaining tally lives on the sweep stack, not in the step input. -/
theorem run {n : I → ℕ} (hn : Realizes r n) (w : I → ℕ → X)
    (h₀ : r.Has (fun i => w i 0))
    (bound : Dom (fun k : Across n => r.scale k.1) (fun k => size (w k.1 k.2.val)))
    (step : ∀ {J : Type} {s : Regime J} {u : J → I}, Access r s u →
      ∀ j : J → ℕ, (∀ k, j k < n (u k)) → Realizes s j → s.Has (fun k => w (u k) (j k)) →
      s.Has (fun k => w (u k) (j k+1))) : r.Has (fun i => w i (n i)) := by
  let state (i : I) (j : ℕ) := (r.header i,tally j,w i j)
  let s : Regime (Across n) := ⟨fun k => r.scale k.1,fun k => send (state k.1 k.2.val),
    (((r.gauge.map (at_ n)).add (((stampGauge n hn).add bound).add (Dom.const _ 1))).add (Dom.const _ 1))⟩
  have all : s.Has (fun k => state k.1 k.2.val) := Regime.self
  have a : Access r s (at_ n) := ⟨Dom.base _,fpart all⟩
  have idx : Realizes s (fun k => k.2.val) := fpart (spart all)
  have nw := step a _ (fun k => k.2.isLt) idx (spart (spart all))
  have nxt : s.Has (fun k => state k.1 (k.2.val+1)) :=
    (fpart all).pair ((show s.Has (fun k => tally (k.2.val+1)) from
      idx.plus (Realizes.fix 1)).pair nw)
  obtain ⟨d,⟨e,C,hC⟩,hd⟩ := nxt
  let time (i : I) := C * (r.scale i + 1)^e
  let D (l : Tally) (i : I) := l.length ≤ n i
  let wr (l : Tally) (i : I) := send (state i (n i - l.length))
  let A := {z : Unit × Tally × I // D (z.1 :: z.2.1) z.2.2}
  let sel (k : A) : Across n := ⟨k.val.2.2,⟨n k.val.2.2 - (k.val.2.1.length + 1),by
    have h : k.val.2.1.length + 1 ≤ n k.val.2.2 := k.property; omega⟩⟩
  have T := (hd.mono hC).on sel
  have drop : Task (fun _ : A => 1)
      (fun k => send (k.val.1,state k.val.2.2 (n k.val.2.2 - (k.val.2.1.length+1))))
      (fun k => s.header (sel k)) := by
    -- projecting the second component is charged to the discarded unit
    exact Task.dropLeft (fun k : A => send k.val.1) (fun k => s.header (sel k))
  have H := Task.sweep (p := fun _ : I => (send : Unit → Tree)) (w := wr)
    (a := fun _ _ i => 1 + time i) (D := D)
    (fun _ _ _ h => Nat.le_trans (Nat.le_succ _) h)
    ((drop.compose T).conform (fun k => rfl) (fun _ => rfl) (fun k => by
      change send (state k.val.2.2 (_ + 1)) = send (state _ _)
      have h : k.val.2.1.length + 1 ≤ n k.val.2.2 := k.property
      simp only [sel]; congr 2; omega))
  have start : r.Has (fun i => (tally (n i),state i 0)) :=
    (show r.Has (fun i => tally (n i)) from hn).pair
      ((show r.Has r.header from Regime.self).pair ((Regime.fixed (tally 0)).pair h₀))
  have ready : r.Has (fun i => state i (n i)) := by
    refine Regime.Small.chain start ⟨fun i => (1 + time i + 2)*n i + 1,?_,?_⟩
    · exact ((((Dom.const _ 1).add ((Dom.const _ C).mul (((Dom.base _).add
        (Dom.const _ 1)).pow e))).add (Dom.const _ 2)).mul (diameter _ hn)).add (Dom.const _ 1)
    exact (H.on (fun i => ⟨(tally (n i),i),(tally_length _).le⟩)).conform
      (fun i => by simp only [pay,tally_length])
      (fun i => by simp only [Function.comp_apply,send_prod,Task.forest_send,wr,tally_length,Nat.sub_self])
      (fun i => by simp only [Function.comp_apply,wr,List.length_nil,Nat.sub_zero])
  exact spart (spart ready)

#print axioms run
#print axioms tab
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
