/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeThinExchange
import AdaptiveNativeThinPacketCost
import AdaptiveNativeThinGateRows
import AdaptiveNativeAstraMintZip
import AdaptiveNativeSlimPrice

namespace AdaptiveTape.NativeFourier.ThinRun
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeSite.AstraMint
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

theorem enlarge {I X Y : Type} [Codec X] [Codec Y] {v : I → Case} {x : I → X} {y : I → Y}
    (h : Fast (Case.R ∘ v) (Case.count ∘ v) x y) : Fast (Case.R ∘ v) (Case.N ∘ v) x y := by
  obtain ⟨e,t⟩ := h
  have le (i : I) : bill (Case.R ∘ v) (Case.count ∘ v) e i ≤ bill (Case.R ∘ v) (Case.N ∘ v) e i := by
    apply Nat.mul_le_mul_right
    apply Nat.succ_le_succ
    have hn := (v i).batch.call_le (D := 1) rfl
    rw [one_mul,one_mul] at hn
    exact hn
  exact ⟨e,t.mono le le⟩

private theorem zipFn {n : ℕ} {X Y : Type} [Inhabited X] [Inhabited Y]
    (x : Fin n → X) (y : Fin n → Y) :
    align (List.ofFn x,List.ofFn y) = List.ofFn (fun j => (x j,y j)) :=
  align_eq (N := fun _ : Unit => n) (fun i => x i.2) (fun i => y i.2) ()

namespace Event
variable {b : Bool}

def flags (e : Event b) := List.ofFn fun u : Fin e.c.count =>
  let d := ((finProdFinEquiv (m := e.c.batch.span) (n := e.c.batch.S)).symm u).2
  let q := e.c.batch.swaps.Q e.nextSlot d
  (decide (d < q),decide (q < d))

abbrev Row := AstraSolve.Checks
private def blend (b : Bool) (z : (Bool × Bool) × Row × Row) := (b,z.1.1,z.1.2,z.2)
private def merge (b : Bool) (z : List (Bool × Bool) × List Row × List Row) :=
  (align (z.1,align z.2)).map (blend b)

private theorem merge_easy (b : Bool) : Easy (merge b) := by
  have h : Easy (blend b) := (Easy.const b).pair ((Easy.fst.compose Easy.fst).pair
    ((Easy.fst.compose Easy.snd).pair Easy.snd))
  exact ((Easy.fst.pair (Easy.snd.compose align_easy)).compose align_easy).compose h.mapping

private theorem merge_eq (e : Event b) :
    merge b (e.flags,e.edge.input.2,e.moved) = GateRows.gateInputs c b past nextSlot e := by
  change merge b (e.flags,records _ _,SkinnyPass.moved _ _ _ _) = _
  unfold merge flags SkinnyPass.moved records
  rw [zipFn,zipFn,List.map_ofFn]
  rfl

def reply (e : Event b) := (e.sheet.result,e.input)
def params (e : Event b) := (tally e.c.batch.m,tally e.c.p,tally e.c.batch.thin)

theorem post (hp : Fast R N (input (b := b)) params) (hf : Fast R N (input (b := b)) flags) :
    Fast R N (reply (b := b)) output := by
  have ht := hp.thenDo (Fast.easy hp.finish (Easy.snd.compose Easy.snd))
  have hx := Fast.easy hp.start (Easy.snd.compose Easy.snd)
  have hc : Fast R N (input (b := b)) (fun e => tally e.c.count) := by
    apply (hx.thenDo (Fast.easy hx.finish Easy.identity.ruler)).eq
    intro e
    rw [← recover_tally (ruler _),ruler_length]
    exact congrArg tally List.length_ofFn
  have lift : Fast R N (reply (b := b)) input :=
    Fast.easy (((transfer_tasks b).2.start.easy Easy.snd).pair hp.start) Easy.snd
  have rd := Fast.easy lift.start Easy.fst
  have got := ((lift.thenDo (ht.pair hc)).pair rd).thenDo (transfer_tasks b).2
  have fields := (lift.thenDo hf).pair ((lift.thenDo hx).pair got)
  have rows := (fields.thenDo (Fast.easy fields.finish (merge_easy b))).eq merge_eq
  have out := ((lift.thenDo hp).pair rows).thenDo
    (enlarge (v := c) (GateRows.gate_rows_fast c b past nextSlot))
  exact (lift.thenDo (Fast.easy hp.start (Easy.snd.compose Easy.fst))).pair out

#print axioms post
end Event
end
end AdaptiveTape.NativeFourier.ThinRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
