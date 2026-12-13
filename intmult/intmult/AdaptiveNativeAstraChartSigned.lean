/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartScoped
import AdaptiveNativeAstraChartSweep

/-! A real positive-selector, signed field stage. Both contributing
streams are made by smaller swaps from the original injected input; no
aligned source or subtraction stream appears on the initial tape.
This certifies a signed chart update, not the low-rank pencil identity. -/
namespace AdaptiveTape.NativeAstraChart.Signed
open OAI.Computability.IntegerMultiplication Code Bits Carry
open NativeLabelWire NativeTileInject NativeStrideGather NativeLiveFrame NativeMergeDims InterchangeFrameExec
open InterchangeStepLedger Layout NativeLiveFrame.Radices NativeFieldZmod NativeLiveFieldStep
open AdaptiveNativeStagePrime
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ}

def coefficient : Word := [false,true]

def init (j : StrideStage cutoff parameter) (k l : Fin (m j)) (p : Word)
    (hp : 0 < value p) (hw : p.length ≤ mintWidth (m j)) : Sweep where
  n := (bits (strideLabels j)).length
  m := m j
  p := p
  a := coefficient
  acc := (Input.initialTicket j k).x
  col := (Input.initialTicket j k).x ∘ Q j k
  rect := (Input.initialTicket j l).x ∘ Q j l
  pos := hp
  hp := hw
  ha := Nat.le_add_left _ _
  hacc _ := Nat.succ_pos _
  hcol _ := Nat.succ_pos _
  hrect _ := Nat.succ_pos _

private theorem init_price (j : StrideStage cutoff parameter) (k l : Fin (m j)) (p : Word)
    (hp : 0 < value p) (hw : p.length ≤ mintWidth (m j)) :
    (init j k l p hp hw).E = ((bits (strideLabels j)).length+1)*(m j+2) := rfl

private theorem init_wire (j : StrideStage cutoff parameter) (k l : Fin (m j)) (p : Word)
    (hp : 0 < value p) (hw : p.length ≤ mintWidth (m j)) :
    (p,coefficient,serialize (Input.initialTicket j k).x,(Input.initialTicket j k).response,
     (Input.initialTicket j l).response) = (init j k l p hp hw).wire := rfl

variable (c : Clock cutoff parameter)

abbrev Slot := Input.Slots c.radices
abbrev prime (i : WidePacket cutoff) := stagePrimeWord parameter i.val.n
abbrev X := c.radices.metaStock.pair c.radices.xStock

theorem mint (i : WidePacket cutoff) :
    0 < value (prime (parameter := parameter) i) ∧
    (prime (parameter := parameter) i).length ≤ mintWidth (m (c.radices.job i)) := by
  have hh := stageMint_modulus_half (parameter := parameter) i
    (le_trans (by decide : 14 ≤ 40000) c.large) (clock_arity_ge_fourteen c i)
  exact ⟨hh.1.pos,hh.2.2.2.1⟩

variable (k l : Slot c)

abbrev T (k : Slot c) := Input.bitsTicket c.radices k

def arithmetic (i : WidePacket cutoff) : Sweep :=
  init (c.radices.job i) (k i) (l i) (prime (parameter := parameter) i) (mint c i).1 (mint c i).2

theorem priced : NativeAstraChart.Fits (Slab.Setup.scale (parameter := parameter))
    (fun i => (arithmetic c k l i).E) := by
  refine ⟨2,fun i => ?_⟩
  let v := Visit.visit (Ticket.pick (T c k)) i
  have h : (bits (strideLabels v.j)).length ≤ 2*v.V := by rw [length]; exact v.entries
  have hu : (bits (strideLabels v.j)).length + 1 ≤ 2*(v.V+1) := by omega
  refine (init_price (c.radices.job i) (k i) (l i) _ (mint c i).1 (mint c i).2).le.trans ?_
  exact (Nat.mul_le_mul_right _ hu).trans ((Nat.mul_assoc _ _ _).le.trans
    (Nat.mul_le_mul_left 2 (v.paid.trans (Nat.le_succ _))))

theorem task : Pass (Slab.Setup.scale (parameter := parameter))
    (fun i => (arithmetic c k l i).wire) (fun i => (arithmetic c k l i).out) :=
  Pass.ofTask (Sweep.stage.on (arithmetic c k l)) (priced c k l) (priced c k l)

private theorem pay {Y : Type} [Codec Y] (y : WidePacket cutoff → Y)
    (h : NativeAstraChart.Fits (Slab.Setup.scale (parameter := parameter)) (fun i => size (y i))) :
    ∃ K, ∀ i, size (y i) ≤ K*Entry.scale parameter i 100000 := by
  obtain ⟨K,hK⟩ := h
  refine ⟨K*2,fun i => (hK i).trans ?_⟩
  rw [Nat.mul_assoc]; apply Nat.mul_le_mul_left
  exact (Nat.add_le_add le_rfl (Slab.Plan.positive i)).trans (Nat.two_mul _).symm.le

def carry {Y : Type} [Codec Y] (y : WidePacket cutoff → Y)
    (h : NativeAstraChart.Fits (Slab.Setup.scale (parameter := parameter)) (fun i => size (y i))) :
    Stock cutoff parameter Y := ⟨y,pay y h⟩

theorem carry_get {Y : Type} [Codec Y] (y : WidePacket cutoff → Y)
    (h : NativeAstraChart.Fits (Slab.Setup.scale (parameter := parameter)) (fun i => size (y i))) :
    (carry y h).get = y := rfl

private theorem carry_run {A B : Type} [Codec A] [Codec B] {x : WidePacket cutoff → A} {y : WidePacket cutoff → B}
    (h : Pass (Slab.Setup.scale (parameter := parameter)) x y) :
    Scoped (carry x h.counts.1) (carry y h.counts.2) (fun _ => []) := Scoped.costed h

def arg : Stock cutoff parameter LiveFieldStreamInput :=
  carry (fun i => (arithmetic c k l i).wire) (task c k l).counts.1

def result : Stock cutoff parameter TapeBuffer :=
  carry (fun i => (arithmetic c k l i).out) (task c k l).counts.2

theorem result_eq (i : WidePacket cutoff) : (result c k l).get i = (arithmetic c k l i).out :=
  congrFun (carry_get _ (task c k l).counts.2) i

abbrev Joined := (Radices.Meta × TapeBuffer) × TapeBuffer × TapeBuffer

def combine (z : Joined) : LiveFieldStreamInput :=
  (born z.1.1.1.2.2.1.length,coefficient,z.1.2,z.2.1,z.2.2)

theorem combine_easy : Easy combine := by
  have hp : Easy (fun z : Joined => born z.1.1.1.2.2.1.length) := (show Easy (fun z : Joined => z.1.1.1.2.2.1) by fun_prop).compose easy_chart
  unfold combine; fun_prop

def joined := (X c).pair ((Ticket.output (T c k)).pair (Ticket.output (T c l)))

private theorem minted (i : WidePacket cutoff) :
    born (c.radices.metaStock.get i).1.2.2.1.length = prime (parameter := parameter) i := by
  change born (tally (NativeLedger.framePrime parameter i.val.n)).length = _
  rw [tally_length]; rfl

private theorem expose (w : Stock cutoff parameter Radices.Meta)
    (x y z : Stock cutoff parameter TapeBuffer) (i : WidePacket cutoff) :
    combine (((w.pair x).pair (y.pair z)).get i) =
      (born (w.get i).1.2.2.1.length,coefficient,x.get i,y.get i,z.get i) := rfl

private theorem mergeWire (j : StrideStage cutoff parameter) (k l : Fin (m j)) (p : Word)
    (hp : 0 < value p) (hw : p.length ≤ mintWidth (m j)) (b : Word) (x y z : TapeBuffer)
    (hb : b = p) (hx : x = serialize (Input.initialTicket j k).x)
    (hy : y = (Input.initialTicket j k).response) (hz : z = (Input.initialTicket j l).response) :
    (b,coefficient,x,y,z) = (init j k l p hp hw).wire := by
  rw [hb,hx,hy,hz]; exact init_wire _ _ _ _ _ _

theorem after (i : WidePacket cutoff) : combine ((joined c k l).get i) = (arg c k l).get i := by
  have h₁ := congrFun (Input.inputs c.radices k) i
  have h₂ := Ticket.output_eq (T c k) i
  have h₃ := Ticket.output_eq (T c l) i
  have ha : (arg c k l).get i = (arithmetic c k l i).wire := congrFun (carry_get _ (task c k l).counts.1) i
  refine (expose c.radices.metaStock c.radices.xStock (Ticket.output (T c k)) (Ticket.output (T c l)) i).trans ?_
  refine Eq.trans ?_ ha.symm
  exact mergeWire (c.radices.job i) (k i) (l i) _ (mint c i).1 (mint c i).2 _ _ _ _
    (minted c i) h₁ h₂ h₃

def trace (i : WidePacket cutoff) := [Ticket.child (T c k) i,Ticket.child (T c l) i]

theorem run {d e : ℕ} (hk : ∀ i, (k i).val + 1 = d) (hl : ∀ i, (l i).val + 1 = e) :
    Scoped (X c) (result c k l) (trace c k l) := by
  have h₁ := Ticket.given (T c k) d c.radices.xStock hk (congrFun (Input.inputs c.radices k))
  have h₂ := Ticket.given (T c l) e c.radices.xStock hl (congrFun (Input.inputs c.radices l))
  have hcollect : Scoped (X c) (joined c k l) (trace c k l) := (Scoped.alone (X c)).pair (h₁.pair h₂)
  have h₃ := Scoped.route (joined c k l) (arg c k l) _ combine_easy (after c k l)
  have hscan : Scoped (arg c k l) (result c k l) (fun _ => []) := carry_run (task c k l)
  exact (hcollect.after h₃).after hscan

/-- Query 1 and query 2. Neither input selector is supplied as advice. -/
def second : Slot c := fun i => ⟨1,lt_of_lt_of_le (by decide : 1 < 14) (clock_arity_ge_fourteen c i)⟩

theorem actual : Scoped (X c) (result c (Input.first c.radices) (second c))
    (trace c (Input.first c.radices) (second c)) := run c _ _ (d := 1) (e := 2) (fun _ => rfl) (fun _ => rfl)

#print axioms task
#print axioms after
#print axioms run
#print axioms actual
end
end AdaptiveTape.NativeAstraChart.Signed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
