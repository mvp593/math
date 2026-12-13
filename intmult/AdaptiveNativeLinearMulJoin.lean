/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLiveFragment
import AdaptiveNativeLinearMulTally

/-!
# Native linear multiplication seam at `genCtl` — first two width products

`AdaptiveNativeLinearMulTally` supplies output-linear tally multiplication.That leaf proves
`linearMulTally (tally x, tally y) = tally (x*y)` at time
`≤ 16*(size input + size output + 1)`, but it is convention-swapped
w.r.t. the `tallyMul` used inside `genCtl`.  This file is the **new
bounded seam** that plugs it into the actual `genCtl` expression without
touching `AdaptiveNativeLiveFragment`:

* §1  `linearTallyMul`: the exact `genCtl`-convention leaf,
  `linearTallyMul p = tallyMul p` for *all* `p` (definitional `rfl`),
  with exact tally value `tally (b*a)` and length `p.2.length * p.1.length`.
* §2  `linearTallyMul_bounded`: the same function `tallyMul` **repriced
  output-linearly**: one `BoundedTask` whose time ≤ `16*(size p +
  size (tallyMul p) + 1)` and space ≤ `20*(size p + size (tallyMul p) + 1)`.
* §3  The `genCtl` width chain named (`w1,w2,w3,w4`); `genCtlLinear`
  replaces `tallyMul` by `linearTallyMul` at the **first two useful**
  products `w1 = 2^n * roomB`, `w2 = roomG * w1` only, and
  `genCtlLinear_eq_genCtl : genCtlLinear z = genCtl z` — **exact
  equality** for every `z`.
* §4  Bounded tasks `w1Of`/`w2Of` (`genCtlLinear_firstTwo_bounded`) and
  the assembled `genCtlLinearBounded`/`genCtlLinear_bounded_genCtl`
  seam: the checked `genCtl_bounded` assembly with exactly the
  `hmul1`/`hmul2` steps repriced output-linearly.  The outer two
  products and `tallyPow`/`roomTally` keep their stock clocks — no
  end-to-end linear claim is made.

-/

set_option maxHeartbeats 1000000

namespace AdaptiveTape.NativeLinearMulJoin

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.InterchangeFrameExec.WideRectBridge
open AdaptiveTape.NativeLiveFragment

open AdaptiveTape.NativeLinearMul (linearMulTally linearMulTime linearMulTally_tally
  linearMulTally_length linearMulTime_le linearMulTally_bounded)

/-!## §1. The `genCtl`-convention leaf: exact equality with `tallyMul` -/

/-- **`genCtl`-convention linear tally multiplication.**  Stock
`tallyMul (a,b) = (fill a b).flatten`; the sibling leaf fills along the
second argument.  Swapping the pair makes them definitionally equal. -/
def linearTallyMul (p : Tally × Tally) : Tally := linearMulTally (p.2, p.1)

/-- **Exact equality (all inputs):** `linearTallyMul = tallyMul`. -/
theorem linearTallyMul_eq_tallyMul (p : Tally × Tally) :
    linearTallyMul p = tallyMul p := rfl

theorem linearTallyMul_tally (a b : ℕ) :
    linearTallyMul (tally a, tally b) = tally (b * a) := by
  unfold linearTallyMul
  rw [linearMulTally_tally]

theorem linearTallyMul_length (p : Tally × Tally) :
    (linearTallyMul p).length = p.2.length * p.1.length := by
  unfold linearTallyMul
  rw [linearMulTally_length]

/-!## §2. Output-linear bounded leaf for `tallyMul` itself

`linearTallyMulTime p = linearMulTime (p.2, p.1)`; `linearTallyMul` is
definitionally `linearMulTally ∘ swap`, so `linearMulTally_computes.on
swap` (a `Task`) conforms to `Computes linearTallyMulTime linearTallyMul`
with clock `fun p => linearMulTime (p.2,p.1)` — no extra swap task is
charged (`.on` is precomposition).  Since `linearTallyMul p = tallyMul p`
definitionally, the same task is a bounded task for `tallyMul` with
time/space linear in `size p + size (tallyMul p) + 1` — priced
output-linearly, unlike `tallyMul_poly`. -/

def linearTallyMulTime (p : Tally × Tally) : ℕ := linearMulTime (p.2, p.1)

theorem linearTallyMulTime_le (p : Tally × Tally) :
    linearTallyMulTime p ≤ 16 * (size p + size (linearTallyMul p) + 1) := by
  have h := linearMulTime_le (p.2, p.1)
  have hsz : size (p.2, p.1) = size p := by
    have e1 : size (p.2, p.1) = size p.2 + size p.1 + 1 := size_prod _
    have e2 : size p = size p.1 + size p.2 + 1 := size_prod _
    omega
  rw [hsz] at h
  exact h

/-- Swap task with explicit linear clocks. -/
theorem swapTally_bounded :
    ∃ t r, BoundedTask t r (send : Tally × Tally → Tree)
        (fun p => send (p.2, p.1)) ∧
      (∀ p, t p ≤ 2 * (size p + 1)) ∧ (∀ p, r p ≤ 2 * (size p + 1)) := by
  have h := BoundedTask.swap (fun p : Tally × Tally => send p.1)
    (fun p : Tally × Tally => send p.2)
  refine ⟨fun p => (send p.1).count + (send p.2).count,
    fun p => (send p.1).count + (send p.2).count,
    h.conform (fun _ => rfl) (fun _ => rfl) (fun p => by simp [send_prod])
      (fun p => by simp [send_prod]), fun p => ?_, fun p => ?_⟩
  · have e : size p = size p.1 + size p.2 + 1 := size_prod p
    have c1 : (send p.1).count = size p.1 := rfl
    have c2 : (send p.2).count = size p.2 := rfl
    show (send p.1).count + (send p.2).count ≤ 2 * (size p + 1)
    omega
  · have e : size p = size p.1 + size p.2 + 1 := size_prod p
    have c1 : (send p.1).count = size p.1 := rfl
    have c2 : (send p.2).count = size p.2 := rfl
    show (send p.1).count + (send p.2).count ≤ 2 * (size p + 1)
    omega

/-- Bounded task for `linearTallyMul` with explicit output-linear clocks:
`swap ∘ linearMulTally`, composed clocks bounded by
`20 * (size p + size (linearTallyMul p) + 1)` via `linearTallyMulTime_le`. -/
theorem linearTallyMul_bounded_ex :
    ∃ time space : Tally × Tally → ℕ,
      BoundedTask time space send (fun p => send (linearTallyMul p)) ∧
      (∀ p, time p ≤ 20 * (size p + size (linearTallyMul p) + 1)) ∧
      (∀ p, space p ≤ 20 * (size p + size (linearTallyMul p) + 1)) := by
  obtain ⟨ts, rs, hs, hts, hrs⟩ := swapTally_bounded
  -- beta-reduce the existential clocks before omega
  have hM : BoundedTask linearMulTime (fun p => (send p).count + linearMulTime p)
      send (fun p => send (linearMulTally p)) := linearMulTally_bounded
  have hcomp := hs.compose (hM.on (fun p : Tally × Tally => (p.2, p.1)))
  have hcount : ∀ p : Tally × Tally, (send (p.2, p.1)).count = size p := by
    intro p
    show size p.2 + size p.1 + 1 = size p
    have e : size p = size p.1 + size p.2 + 1 := size_prod p
    omega
  refine ⟨fun p => ts p + linearMulTime (p.2, p.1),
    fun p => max (rs p) ((send (p.2, p.1)).count + linearMulTime (p.2, p.1)),
    hcomp, fun p => ?_, fun p => ?_⟩
  · have hleaf := linearTallyMulTime_le p
    unfold linearTallyMulTime at hleaf
    have ht := hts p
    show ts p + linearMulTime (p.2, p.1) ≤ 20 * (size p + size (linearTallyMul p) + 1)
    omega
  · have hleaf := linearTallyMulTime_le p
    unfold linearTallyMulTime at hleaf
    have hr := hrs p
    have hc := hcount p
    show max (rs p) ((send (p.2, p.1)).count + linearMulTime (p.2, p.1)) ≤ _
    rw [max_le_iff]
    constructor <;> omega

/-- **Sharp-rate leaf in stock `tallyMul` clothing.** -/
theorem linearTallyMul_linear_bounded :
    (∃ time space : Tally × Tally → ℕ,
      BoundedTask time space send (fun p => send (tallyMul p)) ∧
      (∀ p, time p ≤ 20 * (size p + size (tallyMul p) + 1)) ∧
      (∀ p, space p ≤ 20 * (size p + size (tallyMul p) + 1))) ∧
    (∀ a b : ℕ, tallyMul (tally a, tally b) = tally (b * a)) := by
  obtain ⟨t, r, h, ht, hr⟩ := linearTallyMul_bounded_ex
  refine ⟨⟨t, r, ?_, ht, hr⟩, fun a b => tallyMul_tally a b⟩
  exact h.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

/-!## §3. `genCtl` width chain with the first two products linearised -/

/-- First useful width product: `2^n * room B`, linearised. -/
def w1Of (z : GenInput) : Tally :=
  linearTallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)

/-- Second useful width product: `room G * w1`, linearised. -/
def w2Of (z : GenInput) : Tally :=
  linearTallyMul (roomTally z.2.2.2.2.1, w1Of z)

/-- Third width product (stock leaf): `2^(n-b) * w2`. -/
def w3Of (z : GenInput) : Tally :=
  tallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)), w2Of z)

/-- Fourth width product (stock leaf): `2^b * w3` — the stock `w`. -/
def w4Of (z : GenInput) : Tally :=
  tallyMul (tallyPow z.2.1, w3Of z)

/-- The linearised-semantics control generator: first two products via
`linearTallyMul`, outer two and `roomP` stock. -/
def genCtlLinear (z : GenInput) : ForwardControls :=
  (z.1.1, z.1.2.1, z.1.2.2, roomTally z.2.2.2.1, w4Of z)

/-- **Exact equality:** `genCtlLinear = genCtl` for every `z`. -/
theorem genCtlLinear_eq_genCtl (z : GenInput) :
    genCtlLinear z = genCtl z := rfl

theorem genCtlLinear_width_eq (z : GenInput) :
    (genCtlLinear z).2.2.2.2 = (genCtl z).2.2.2.2 := rfl

theorem w1Of_eq (z : GenInput) :
    w1Of z = tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2) := rfl

theorem w2Of_eq (z : GenInput) :
    w2Of z = tallyMul (roomTally z.2.2.2.2.1,
      tallyMul (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)) := rfl

theorem w1Of_tally (n rb : ℕ) (z : GenInput)
    (hn : tallyPow z.2.2.1 = tally n) (hr : roomTally z.2.2.2.2.2 = tally rb) :
    w1Of z = tally (rb * n) := by
  rw [w1Of, hn, hr, linearTallyMul_tally]

theorem w2Of_tally (n rb rg : ℕ) (z : GenInput)
    (hn : tallyPow z.2.2.1 = tally n) (hr : roomTally z.2.2.2.2.2 = tally rb)
    (hg : roomTally z.2.2.2.2.1 = tally rg) :
    w2Of z = tally ((rb * n) * rg) := by
  rw [w2Of_eq, hn, hr, hg, tallyMul_tally, tallyMul_tally]

/-!## §4. Bounded tasks for the first two products (the seam) -/

theorem genCtlLinear_firstTwo_bounded :
    (∃ t r, BoundedTask t r send (fun z : GenInput => send (w1Of z))) ∧
    (∃ t r, BoundedTask t r send (fun z : GenInput => send (w2Of z))) := by
  have hid : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z) :=
    ⟨fun _ => 0, fun i => (send i).count, BoundedTask.of_time Task.self⟩
  have hn : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.1) (by fun_prop) hid
  have hshapeG : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.2.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.2.2.1) (by fun_prop) hid
  have hshapeB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.2.2.2) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.2.2.2) (by fun_prop) hid
  obtain ⟨tr, rr, hr⟩ := roomTally_bounded
  obtain ⟨tb, rb, hb⟩ := hshapeB
  have hroomB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (roomTally z.2.2.2.2.2)) :=
    ⟨_, _, (hb.compose (hr.on (fun z : GenInput => z.2.2.2.2.2))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tg, rg, hg⟩ := hshapeG
  have hroomG : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (roomTally z.2.2.2.2.1)) :=
    ⟨_, _, (hg.compose (hr.on (fun z : GenInput => z.2.2.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tt, rt, ht⟩ := tallyPow_bounded
  obtain ⟨tnn, rnn, hnn⟩ := hn
  have hpowN : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyPow z.2.2.1)) :=
    ⟨_, _, (hnn.compose (ht.on (fun z : GenInput => z.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tlin, rlin, hlin, -, -⟩ := linearTallyMul_bounded_ex
  have hmul1 : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (w1Of z)) := by
    obtain ⟨tp1, rp1, hp1⟩ := boundedTask_pair hpowN hroomB
    exact ⟨_, _, (hp1.compose
      (hlin.on (fun z : GenInput =>
        (tallyPow z.2.2.1, roomTally z.2.2.2.2.2)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  have hmul2 : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (w2Of z)) := by
    obtain ⟨tp2, rp2, hp2⟩ := boundedTask_pair hroomG hmul1
    exact ⟨_, _, (hp2.compose
      (hlin.on (fun z : GenInput =>
        (roomTally z.2.2.2.2.1, w1Of z)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  exact ⟨hmul1, hmul2⟩

/-- **Assembled seam:** bounded generation of `genCtlLinear` (hence, by
pointwise equality, of stock `genCtl`), continuing the checked
`genCtl_bounded` assembly from `w2Of`. -/
theorem genCtlLinear_bounded :
    ∃ time space, BoundedTask time space send
      (fun z : GenInput => send (genCtlLinear z)) := by
  obtain ⟨hw1, hw2⟩ := genCtlLinear_firstTwo_bounded
  have hid : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z) :=
    ⟨fun _ => 0, fun i => (send i).count, BoundedTask.of_time Task.self⟩
  have hq : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.1.1) :=
    apply_easy_bounded (fun z : GenInput => z.1.1) (by fun_prop) hid
  have hu : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.1.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.1.2.1) (by fun_prop) hid
  have hzero : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.1.2.2) :=
    apply_easy_bounded (fun z : GenInput => z.1.2.2) (by fun_prop) hid
  have hf : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.1) (by fun_prop) hid
  have hn : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.1) (by fun_prop) hid
  have hshapeP : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send z.2.2.2.1) :=
    apply_easy_bounded (fun z : GenInput => z.2.2.2.1) (by fun_prop) hid
  have hsubpair : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (z.2.2.1, z.2.1)) :=
    boundedTask_pair hn hf
  obtain ⟨tp_, rp_, hp_⟩ := hshapeP
  obtain ⟨tr, rr, hr⟩ := roomTally_bounded
  have hroomP : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (roomTally z.2.2.2.1)) :=
    ⟨_, _, (hp_.compose (hr.on (fun z : GenInput => z.2.2.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  obtain ⟨tt, rt, ht⟩ := tallyPow_bounded
  obtain ⟨tfn, rfn, hfn⟩ := hf
  have hpowB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyPow z.2.1)) :=
    ⟨_, _, (hfn.compose (ht.on (fun z : GenInput => z.2.1))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  have hsub : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallySub (z.2.2.1, z.2.1))) :=
    apply_easy_bounded tallySub tallySub_easy hsubpair
  obtain ⟨ts, rs, hs⟩ := hsub
  have hpowNB : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyPow (tallySub (z.2.2.1, z.2.1)))) :=
    ⟨_, _, (hs.compose (ht.on (fun z : GenInput => tallySub (z.2.2.1, z.2.1)))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)⟩
  have hmul3 : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)), w2Of z))) :=
    apply_poly_bounded tallyMul tallyMul_poly (boundedTask_pair hpowNB hw2)
  have hw : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (tallyMul (tallyPow z.2.1,
        tallyMul (tallyPow (tallySub (z.2.2.1, z.2.1)), w2Of z)))) :=
    apply_poly_bounded tallyMul tallyMul_poly (boundedTask_pair hpowB hmul3)
  have hrest : ∃ t r, BoundedTask t r (send : GenInput → Tree)
      (fun z => send (z.1.2.1, z.1.2.2, roomTally z.2.2.2.1, w4Of z)) :=
    boundedTask_pair hu (boundedTask_pair hzero (boundedTask_pair hroomP hw))
  exact boundedTask_pair hq hrest

/-- Transport to stock `genCtl`. -/
theorem genCtlLinear_bounded_genCtl :
    ∃ time space, BoundedTask time space send
      (fun z : GenInput => send (genCtl z)) := by
  obtain ⟨t, r, h⟩ := genCtlLinear_bounded
  refine ⟨t, r, h.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun z => ?_)⟩
  rw [genCtlLinear_eq_genCtl]

#print axioms linearTallyMul_eq_tallyMul
#print axioms linearTallyMul_linear_bounded
#print axioms genCtlLinear_eq_genCtl
#print axioms w2Of_tally
#print axioms genCtlLinear_firstTwo_bounded
#print axioms genCtlLinear_bounded
#print axioms genCtlLinear_bounded_genCtl

end AdaptiveTape.NativeLinearMulJoin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
