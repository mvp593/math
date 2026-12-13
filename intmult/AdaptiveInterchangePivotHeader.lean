/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveInterchangeStageWire
import AdaptiveInterchangeFrameExec
import AdaptiveInterchangeGenerator
import AdaptiveInterchangeStepLedger
import ChartBatch

/-!
# Stage Header Generation, Pivot Core Delivery, and Destination Chart Restore

This module constructs the remaining components of `WideStageData` (from
`AdaptiveInterchangeFrameExec.lean`):

1. **Description-to-volume domination** (`packet_description_pow_le_volume`,
   `dom_description_le_volume`): any polynomial in `p.description.count` is
   bounded by a uniform constant multiple of `AdaptivePacketDirect.volume p`.
2. **Tape-bounded stage header generator** (`stageRegime`, `prepareHeader`):
   computes all deterministic stage parameters of `generateStageData`
   (`stageArity`, `stagePrime`, `stageRadixExponent`, `stageAlphabet`,
   `stageReserve`, `stageLabelCount`, `stagePencilOrder`, `stageHalfCode`,
   `slotWidth`) on tape from `p.description` as a `BoundedTask`, with
   polynomial-in-`m` (`≤ exp((1/24) * log (2 + w))`) stage-parameter size and
   `O(volume p)` total work/space.
3. **Pivot star reduction & coefficient-table delivery** (`pivotReductionCert`,
   `oddFractionToChartFraction`, `PivotBatchSpec`, `buildPivotStage`):
   bridges `generateStageData.reduceAddress`, `generateStageData.coefficientTable`,
   `InterchangeSaturatedBasis.OddFraction`, and `FrameStage.ofRecursiveBatch`
   into a concrete `pivotStage : FrameStage` with explicit contracted child calls
   (`q.n * m ≤ p.n`) and `AdaptiveStepLedger`-compatible bounds.
4. **Destination chart undo, zero-query addition, and main-slot restore**
   (`destChartUndo_bounded`, `zeroQueryAdd_bounded`, `destChartRestore`):
   uses `ChartBatch.computedChartRows_payload_bounded` with
   `ChartUnits.chartRationalShift`, adds the zero-query rows in native residue
   format, and outputs `AdaptivePacketNative.payload (mainRestored ...)`.
-/

namespace AdaptiveTape.InterchangePivotHeader

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.IntegerMultiplication.Staff
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open OAI.Computability.NearSquareRoot.AdaptiveTape
open OAI.Computability.NearSquareRoot.Interchange
open AdaptiveTape.MultiplierWorkDraft
open AdaptiveTape.InterchangeSlotPrep
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeStepLedger

noncomputable section

/-! ## 1. Description-scale to packet-volume domination -/

/-- Elementary exponential domination: `(n + 1)^d ≤ d! * 2^d * 2^n`. -/
private theorem add_one_pow_le_two_pow (d n : ℕ) :
    (n + 1) ^ d ≤ d.factorial * 2 ^ d * 2 ^ n := by
  simpa [Nat.mul_assoc] using pow_le_factorial_mul_two_pow n d

private theorem tape_shape_size_le (t : Strip.Dims.Tape)
    (ht : ∀ d ∈ t, d ≤ Net.Shuttle.base) :
    size (Strip.Dims.shape t) ≤ (2 * Net.Shuttle.base + 2) * t.length + 1 := by
  induction t with
  | nil =>
    simp [Strip.Dims.shape]
  | cons x xs ih =>
    have hx : x ≤ Net.Shuttle.base := ht x List.mem_cons_self
    have hxs : ∀ d ∈ xs, d ≤ Net.Shuttle.base :=
      fun d hd => ht d (List.mem_cons_of_mem x hd)
    have hrest := ih hxs
    change size (tally x :: Strip.Dims.shape xs) ≤ _
    rw [size_cons, size_tally, tally_length]
    simp only [List.length_cons, Nat.mul_succ]
    omega

private theorem layout_count_ge_two_pow (t : Strip.Dims.Tape)
    (ht : ∀ d ∈ t, 2 ≤ d) :
    2 ^ t.length ≤ (Strip.Dims.layout t).count := by
  rw [Strip.Dims.space]
  change 2 ^ t.length ≤ t.prod
  induction t with
  | nil => simp
  | cons x xs ih =>
    have hx : 2 ≤ x := ht x List.mem_cons_self
    have hxs : ∀ d ∈ xs, 2 ≤ d := fun d hd => ht d (List.mem_cons_of_mem x hd)
    have hrest := ih hxs
    rw [List.length_cons, List.prod_cons, pow_succ]
    calc 2 ^ xs.length * 2 = 2 * 2 ^ xs.length := Nat.mul_comm _ _
      _ ≤ 2 * xs.prod := Nat.mul_le_mul_left 2 hrest
      _ ≤ x * xs.prod := Nat.mul_le_mul_right _ hx

/-- Every admissible packet has `description.count` bounded linearly in the
log-row count `2 * p.n + |P| + |G| + |B|`, while `p.rows.count` is at least
`2 ^ (2 * p.n + |P| + |G| + |B|)`. -/
theorem packet_description_and_rows_bounds (p : Packet) :
    let L := 2 * p.n + p.P.length + p.G.length + p.B.length
    p.description.count ≤ (2 * Net.Shuttle.base + 4) * (L + 1) ∧
      2 ^ L ≤ p.rows.count := by
  intro L
  have hP : ∀ d ∈ p.P, 2 ≤ d ∧ d ≤ Net.Shuttle.base :=
    fun d hd => p.admissible d (by simp [hd])
  have hG : ∀ d ∈ p.G, 2 ≤ d ∧ d ≤ Net.Shuttle.base :=
    fun d hd => p.admissible d (by simp [hd])
  have hB : ∀ d ∈ p.B, 2 ≤ d ∧ d ≤ Net.Shuttle.base :=
    fun d hd => p.admissible d (by simp [hd])
  have hsP := tape_shape_size_le p.P (fun d hd => (hP d hd).2)
  have hsG := tape_shape_size_le p.G (fun d hd => (hG d hd).2)
  have hsB := tape_shape_size_le p.B (fun d hd => (hB d hd).2)
  have hcP := layout_count_ge_two_pow p.P (fun d hd => (hP d hd).1)
  have hcG := layout_count_ge_two_pow p.G (fun d hd => (hG d hd).1)
  have hcB := layout_count_ge_two_pow p.B (fun d hd => (hB d hd).1)
  constructor
  · change size ((tally p.n, Strip.Dims.shape p.P, Strip.Dims.shape p.G, Strip.Dims.shape p.B) :
      InterchangeROMBinary.Header) ≤ _
    simp only [size_prod, size_tally, tally_length]
    have hBase : 2 ≤ Net.Shuttle.base := by
      have := Net.Shuttle.base_large
      omega
    dsimp only [L]
    nlinarith
  · have hrows : p.rows.count =
        (Strip.Dims.layout p.P).count *
          (2 ^ p.n * ((Strip.Dims.layout p.G).count *
            (2 ^ p.n * (Strip.Dims.layout p.B).count))) := by
      change (Loom.stock 2 p.P p.G p.B p.n).count = _
      simp only [Loom.stock, Loom.Path, Strip.Series.count_cart, Adic.lineSize]
    rw [hrows]
    have hpow : 2 ^ L =
        2 ^ p.P.length * (2 ^ p.n * (2 ^ p.G.length * (2 ^ p.n * 2 ^ p.B.length))) := by
      dsimp only [L]
      rw [show 2 * p.n + p.P.length + p.G.length + p.B.length =
          p.P.length + (p.n + (p.G.length + (p.n + p.B.length))) by omega]
      simp only [pow_add]
    rw [hpow]
    exact Nat.mul_le_mul hcP (Nat.mul_le_mul_left _
      (Nat.mul_le_mul hcG (Nat.mul_le_mul_left _ hcB)))

/-- Any fixed power `(p.description.count + 1) ^ d` is bounded by a uniform
constant multiple of `AdaptivePacketDirect.volume p`. -/
theorem packet_description_pow_le_volume (d : ℕ) :
    ∃ C : ℕ, ∀ p : Packet,
      (p.description.count + 1) ^ d ≤ C * AdaptivePacketDirect.volume p := by
  let K := 2 * Net.Shuttle.base + 5
  refine ⟨K ^ d * (d.factorial * 2 ^ d), fun p => ?_⟩
  obtain ⟨hdesc, hrows⟩ := packet_description_and_rows_bounds p
  let L := 2 * p.n + p.P.length + p.G.length + p.B.length
  have h1 : p.description.count + 1 ≤ K * (L + 1) := by
    dsimp only [K, L] at hdesc ⊢
    nlinarith
  have hvol : p.rows.count ≤ AdaptivePacketDirect.volume p := by
    change p.rows.count ≤ p.rows.count * (p.w + 1) + p.description.count
    have : p.rows.count ≤ p.rows.count * (p.w + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  calc
    (p.description.count + 1) ^ d
        ≤ (K * (L + 1)) ^ d := Nat.pow_le_pow_left h1 d
    _ = K ^ d * (L + 1) ^ d := Nat.mul_pow K (L + 1) d
    _ ≤ K ^ d * (d.factorial * 2 ^ d * 2 ^ L) :=
        Nat.mul_le_mul_left _ (add_one_pow_le_two_pow d L)
    _ = K ^ d * (d.factorial * 2 ^ d) * 2 ^ L := by ring
    _ ≤ K ^ d * (d.factorial * 2 ^ d) * p.rows.count :=
        Nat.mul_le_mul_left _ hrows
    _ ≤ K ^ d * (d.factorial * 2 ^ d) * AdaptivePacketDirect.volume p :=
        Nat.mul_le_mul_left _ hvol

/-- Any quantity dominated polynomially by `p.description.count` is bounded by a
uniform constant multiple of `AdaptivePacketDirect.volume p + 1`. -/
theorem dom_description_le_volume {I : Type*} {p : I → Packet} {f : I → ℕ}
    (hf : Dom (fun i => (p i).description.count) f) :
    ∃ C : ℕ, ∀ i, f i ≤ C * AdaptivePacketDirect.volume (p i) := by
  obtain ⟨d, A, hA⟩ := hf
  obtain ⟨B, hB⟩ := packet_description_pow_le_volume d
  refine ⟨A * B, fun i => ?_⟩
  calc
    f i ≤ A * ((p i).description.count + 1) ^ d := hA i
    _ ≤ A * (B * AdaptivePacketDirect.volume (p i)) := Nat.mul_le_mul_left A (hB (p i))
    _ = A * B * AdaptivePacketDirect.volume (p i) := by ring

/-! ## 2. Base description regime and tape-bounded stage parameter computation -/

theorem packetHeader_send {cutoff : ℕ} (i : WidePacket cutoff) :
    send (packetHeader i) = i.1.description := rfl

/-- Base `Strip.Regime` on `WidePacket cutoff` whose header is `p.description`
and whose scale is `p.description.count`. -/
def descRegime (cutoff : ℕ) : Strip.Regime (WidePacket cutoff) where
  scale := fun i => i.1.description.count
  header := fun i => i.1.description
  gauge := Dom.base _

theorem descRegime_has_header (cutoff : ℕ) :
    (descRegime cutoff).Has (packetHeader (cutoff := cutoff)) :=
  Strip.Regime.self

theorem descRegime_width_realizes (cutoff : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => i.1.n) := by
  have h := (descRegime_has_header cutoff).ez
    (show Easy (fun x : InterchangeROMBinary.Header => x.1) by fun_prop)
  simpa only [Staff.Realizes, Staff.box, Function.comp_def, packetHeader] using h

/-! ### Generic `Staff.Realizes` combinators for `generateStageData` -/

private theorem classified_not {I : Type} {r : Strip.Regime I} {P : I → Prop}
    (h : Staff.Classified r P) : Staff.Classified r (fun i => ¬ P i) := by
  obtain ⟨s, hs, hiff⟩ := h
  refine ⟨fun i => !(s i), hs.ez (show Easy Bool.not by fun_prop), fun i => ?_⟩
  cases hv : s i <;> simp [hiff i, hv]

private theorem classified_and {I : Type} {r : Strip.Regime I} {P Q : I → Prop}
    (hP : Staff.Classified r P) (hQ : Staff.Classified r Q) :
    Staff.Classified r (fun i => P i ∧ Q i) := by
  obtain ⟨s, hs, hiffS⟩ := hP
  obtain ⟨t, ht, hiffT⟩ := hQ
  refine ⟨fun i => s i && t i,
    (hs.pair ht).ez (Easy.finite (fun x : Bool × Bool => x.1 && x.2)), fun i => ?_⟩
  cases hv : s i <;> cases hw : t i <;> simp [hiffS i, hiffT i, hv, hw]

private theorem realizes_le {I : Type} {r : Strip.Regime I} {u v : I → ℕ}
    (hu : Staff.Realizes r u) (hv : Staff.Realizes r v) :
    Staff.Classified r (fun i => u i ≤ v i) := by
  have h := classified_not (hv.below hu)
  obtain ⟨s, hs, hiff⟩ := h
  exact ⟨s, hs, fun i => by simpa [Nat.not_lt] using hiff i⟩

private theorem realizes_eq {I : Type} {r : Strip.Regime I} {u v : I → ℕ}
    (hu : Staff.Realizes r u) (hv : Staff.Realizes r v) :
    Staff.Classified r (fun i => u i = v i) := by
  have h := classified_and (realizes_le hu hv) (realizes_le hv hu)
  obtain ⟨s, hs, hiff⟩ := h
  exact ⟨s, hs, fun i => by simpa [le_antisymm_iff] using hiff i⟩

private theorem realizes_max {I : Type} {r : Strip.Regime I} {u v : I → ℕ}
    (hu : Staff.Realizes r u) (hv : Staff.Realizes r v) :
    Staff.Realizes r (fun i => max (u i) (v i)) := by
  have h := hv.select hu (hu.below hv)
  convert h using 1
  funext i
  by_cases hlt : u i < v i <;> simp [hlt, max_def] <;> omega

private theorem realizes_sqrt {I : Type} {r : Strip.Regime I} {u : I → ℕ}
    (hu : Staff.Realizes r u) :
    Staff.Realizes r (fun i => (u i).sqrt) := by
  have hdom : Dom r.scale (fun i => (u i).sqrt) :=
    (Staff.diameter u hu).mono (fun i => Nat.sqrt_le_self (u i))
  exact (Carry.Figure.of_spoken hu).rooted.pay hdom

/-- Realize `adaptiveScaleRoot` in `Staff.Realizes` via a bounded unary scan
using `Staff.harvest` and `PhysicalWalsh.PaddingHeader.markedPrefix`. -/
theorem adaptiveScaleRoot_realizes {I : Type} {r : Strip.Regime I} {n : I → ℕ}
    (hn : Staff.Realizes r n) :
    Staff.Realizes r (fun i => adaptiveScaleRoot (n i)) := by
  let bound (i : I) := n i + 1
  have hbound : Staff.Realizes r bound := hn.plus (Staff.Realizes.fix 1)
  let r' := Staff.signal bound hbound
  have hj : Staff.Realizes r' (fun x : Staff.Across bound => x.2.val + 1) :=
    (Staff.floor_ bound hbound).plus (Staff.Realizes.fix 1)
  have hcube : Staff.Realizes r' (fun x : Staff.Across bound => (x.2.val + 1) * (x.2.val + 1) * (x.2.val + 1)) :=
    (hj.times hj).times hj
  have hn' : Staff.Realizes r' (fun x : Staff.Across bound => n x.1) :=
    Staff.landing bound hbound n hn
  have hle := realizes_le hcube hn'
  have hmark := (Staff.Realizes.fix 1).select (Staff.Realizes.fix 0) hle
  have hrows : r.Has (fun i => List.ofFn (fun j : Fin (bound i) =>
      tally (if (j.val + 1) * (j.val + 1) * (j.val + 1) ≤ n i then 1 else 0))) :=
    Staff.harvest bound hbound _ hmark
  have hflat := hrows.ez Easy.flatten
  have hfloor : Staff.Realizes r (fun i => Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) := by
    have htest (i : I) (j : Fin (bound i)) :
        (if (j.val + 1) * (j.val + 1) * (j.val + 1) ≤ n i then 1 else 0) =
        (if j.val < Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1) then 1 else 0) := by
      have hpow : (j.val + 1) * (j.val + 1) * (j.val + 1) = (j.val + 1) ^ 3 := by ring
      rw [hpow]
      by_cases h : (j.val + 1) ^ 3 ≤ n i
      · have hle_fg : j.val + 1 ≤ Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1) :=
          Nat.le_findGreatest (P := fun s => s ^ 3 ≤ n i) (by have := j.isLt; dsimp [bound] at this; omega) h
        simp [h, show j.val < Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1) by omega]
      · have hnot : ¬ j.val < Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1) := by
          intro hlt
          have hfg_spec : (Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) ^ 3 ≤ n i :=
            Nat.findGreatest_spec (m := 0) (P := fun s => s ^ 3 ≤ n i) (n := n i + 1) (by omega) (by omega)
          have hmono : (j.val + 1) ^ 3 ≤ (Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) ^ 3 :=
            Nat.pow_le_pow_left (by omega) 3
          exact h (hmono.trans hfg_spec)
        simp [h, hnot]
    have hle_b (i : I) : Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1) ≤ bound i :=
      Nat.findGreatest_le _
    simpa only [Function.comp_def, htest,
      PhysicalWalsh.PaddingHeader.markedPrefix _ _ (hle_b _), Staff.Realizes, Staff.box] using hflat
  have hfcube : Staff.Realizes r (fun i =>
      Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1) *
      Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1) *
      Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) :=
    (hfloor.times hfloor).times hfloor
  have heq := realizes_eq hfcube hn
  have hres := hfloor.select (hfloor.plus (Staff.Realizes.fix 1)) heq
  convert hres using 1
  funext i
  rw [adaptiveScaleRoot]
  have hpow : (Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) *
      (Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) *
      (Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) =
      (Nat.findGreatest (fun s => s ^ 3 ≤ n i) (n i + 1)) ^ 3 := by ring
  rw [hpow]
  rfl

/-- `Poly` fold computing `List.all id` on `List Bool`. -/
private def boolAllStep (p : Unit × Bool × Bool) : Bool := p.2.1 && p.2.2

private theorem boolAllStep_poly : Poly boolAllStep := by
  unfold boolAllStep
  fun_prop

private def listAllTrue (xs : List Bool) : Bool :=
  trek boolAllStep (xs, (), true)

private theorem listAllTrue_poly : Poly listAllTrue := by
  have hstart : Poly (fun xs : List Bool => (xs, (), true)) := by fun_prop
  refine hstart.compose (polyTrek boolAllStep boolAllStep_poly 2 ?_)
  intro u s b
  cases u
  cases s <;> cases b <;> decide

private theorem listAllTrue_eq (xs : List Bool) :
    listAllTrue xs = xs.all id := by
  have hgen : ∀ (acc : Bool), trek boolAllStep (xs, (), acc) = (acc && xs.all id) := by
    induction xs with
    | nil => intro acc; simp [trek]
    | cons b bs ih =>
      intro acc
      change trek boolAllStep (bs, (), acc && b) = _
      rw [ih (acc && b)]
      cases acc <;> cases b <;> simp
  simpa [listAllTrue] using hgen true

/-- `Poly` fold finding the largest index `j` where `xs[j] = true` (matching
`Fifths.Scan.pick`). State is `(gap, best)` with `best.length + gap.length = current_index`,
so each step grows the serialized state size by at most 2. -/
private def listPickStep (p : Unit × (Tally × Tally) × Bool) : Tally × Tally :=
  bif p.2.2 then ([()], p.2.1.2 ++ p.2.1.1) else (() :: p.2.1.1, p.2.1.2)

private theorem listPickStep_poly : Poly listPickStep := by
  unfold listPickStep
  fun_prop

private def listPickLast (xs : List Bool) : Tally :=
  (trek listPickStep (xs, (), ([], []))).2

private theorem listPickLast_poly : Poly listPickLast := by
  have hstart : Poly (fun xs : List Bool => (xs, (), (([] : Tally), ([] : Tally)))) := by fun_prop
  have htrek := polyTrek listPickStep listPickStep_poly 4 (by
    intro u s b
    rcases s with ⟨gap, best⟩
    have hu : size u = 1 := by cases u; rfl
    have hb : 1 ≤ size b := size_pos b
    unfold listPickStep
    cases b <;> simp only [Bool.cond_true, Bool.cond_false, size_prod, size_tally,
      List.length_cons, List.length_append, List.length_nil] <;> omega)
  exact (hstart.compose htrek).sndCompose

private theorem tally_of_length (t : Tally) : t = tally t.length := by
  induction t with
  | nil => rfl
  | cons u rest ih =>
    cases u
    simpa [tally_succ] using congrArg (List.cons ()) ih

private theorem listPickLast_ofFn (p : ℕ → Bool) (n : ℕ) :
    listPickLast (List.ofFn (fun j : Fin n => p j.val)) =
      tally (OAI.Fifths.Scan.pick p n) := by
  have htrek_append : ∀ (l1 l2 : List Bool) (st : Tally × Tally),
      trek listPickStep (l1 ++ l2, (), st) =
        trek listPickStep (l2, (), trek listPickStep (l1, (), st)) := by
    intro l1
    induction l1 with
    | nil => intro l2 st; rfl
    | cons x xs ih1 =>
      intro l2 st
      change trek listPickStep (xs ++ l2, (), listPickStep ((), st, x)) = _
      exact ih1 l2 (listPickStep ((), st, x))
  have hsum_len : ∀ (l : List Bool) (st : Tally × Tally),
      (trek listPickStep (l, (), st)).1.length + (trek listPickStep (l, (), st)).2.length =
        st.1.length + st.2.length + l.length := by
    intro l
    induction l with
    | nil => intro st; simp [trek]
    | cons x xs ih1 =>
      intro st
      change (trek listPickStep (xs, (), listPickStep ((), st, x))).1.length +
        (trek listPickStep (xs, (), listPickStep ((), st, x))).2.length = _
      rw [ih1]
      unfold listPickStep
      cases x <;> simp only [Bool.cond_true, Bool.cond_false, List.length_cons,
        List.length_append, List.length_nil] <;> omega
  have hmain : ∀ m : ℕ,
      (trek listPickStep (List.ofFn (fun j : Fin m => p j.val), (), ([], []))).2 =
        tally (OAI.Fifths.Scan.pick p m) := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      have hof : List.ofFn (fun j : Fin (m + 1) => p j.val) =
          List.ofFn (fun j : Fin m => p j.val) ++ [p m] := by
        apply List.ext_getElem
        · simp
        · intro i h1 h2
          rw [List.getElem_ofFn]
          by_cases hi : i < m
          · rw [List.getElem_append_left (by simpa using hi), List.getElem_ofFn]
          · have heq : i = m := by simp at h1; omega
            subst heq
            rw [List.getElem_append_right (by simp)]
            simp
      rw [hof, htrek_append]
      let st := trek listPickStep (List.ofFn (fun j : Fin m => p j.val), (), ([], []))
      change (listPickStep ((), st, p m)).2 = tally (OAI.Fifths.Scan.pick p (m + 1))
      have hlen : st.1.length + st.2.length = m := by
        have h := hsum_len (List.ofFn (fun j : Fin m => p j.val)) ([], [])
        simpa [st] using h
      have hbest : st.2 = tally (OAI.Fifths.Scan.pick p m) := ih
      unfold listPickStep OAI.Fifths.Scan.pick
      cases hpm : p m
      · simpa using hbest
      · dsimp only [Bool.cond_true, ↓reduceIte]
        rw [tally_of_length (st.2 ++ st.1), List.length_append]
        rw [show st.2.length + st.1.length = m by omega]
        simp
  exact hmain n

/-- Realize `Fifths.Modulus.isPrime` as a `Staff.Classified` predicate. -/
theorem isPrime_classified {I : Type} {r : Strip.Regime I} {n : I → ℕ}
    (hn : Staff.Realizes r n) :
    Staff.Classified r (fun i => OAI.Fifths.Modulus.isPrime (n i) = true) := by
  let r' := Staff.signal n hn
  have hm : Staff.Realizes r' (fun x : Staff.Across n => x.2.val) := Staff.floor_ n hn
  have hn' : Staff.Realizes r' (fun x : Staff.Across n => n x.1) := Staff.landing n hn n hn
  have hge2 := realizes_le (Staff.Realizes.fix 2) hm
  have hrem0 := realizes_eq (hn'.rem hm) (Staff.Realizes.fix 0)
  have hok := classified_not (classified_and hge2 hrem0)
  obtain ⟨tok, htok, hiff⟩ := hok
  have hrows : r.Has (fun i => List.ofFn (fun j : Fin (n i) => tok ⟨i, j⟩)) :=
    Staff.harvest n hn (fun i j => tok ⟨i, j⟩) htok
  have hall : r.Has (fun i => listAllTrue (List.ofFn (fun j : Fin (n i) => tok ⟨i, j⟩))) :=
    hrows.thenDo listAllTrue_poly
  have hall_spec : Staff.Classified r (fun i => OAI.Fifths.Scan.all (OAI.Fifths.Modulus.divisorsOK (n i)) (n i) = true) := by
    refine ⟨_, hall, fun i => ?_⟩
    rw [listAllTrue_eq, List.all_eq_true]
    beta_reduce
    rw [OAI.Fifths.Scan.all_iff]
    constructor
    · intro h x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have hd := h j.val j.isLt
      simp only [OAI.Fifths.Modulus.divisorsOK, Bool.not_eq_true', Bool.and_eq_false_imp,
        decide_eq_true_eq, decide_eq_false_iff_not] at hd
      exact (hiff ⟨i, j⟩).mp (fun ⟨h2, h0⟩ => hd h2 h0)
    · intro h j hj
      have hmem : tok ⟨i, ⟨j, hj⟩⟩ ∈ List.ofFn (fun k : Fin (n i) => tok ⟨i, k⟩) :=
        List.mem_ofFn.mpr ⟨⟨j, hj⟩, rfl⟩
      have ht : tok ⟨i, ⟨j, hj⟩⟩ = true := h _ hmem
      have hprop := (hiff ⟨i, ⟨j, hj⟩⟩).mpr ht
      simp only [OAI.Fifths.Modulus.divisorsOK, Bool.not_eq_true', Bool.and_eq_false_imp,
        decide_eq_true_eq, decide_eq_false_iff_not]
      intro h2 h0
      exact hprop ⟨h2, h0⟩
  have hge2n := realizes_le (Staff.Realizes.fix 2) hn
  have hcomb := classified_and hge2n hall_spec
  obtain ⟨s, hs, hsiff⟩ := hcomb
  refine ⟨s, hs, fun i => ?_⟩
  change OAI.Fifths.Modulus.isPrime (n i) = true ↔ s i = true
  have hunfold : OAI.Fifths.Modulus.isPrime (n i) =
      (decide (2 ≤ n i) &&
        OAI.Fifths.Scan.all (OAI.Fifths.Modulus.divisorsOK (n i)) (n i)) := rfl
  rw [hunfold, Bool.and_eq_true, decide_eq_true_eq]
  exact hsiff i

/-- Realize `adaptivePrimeAtScale` in `Staff.Realizes`. -/
theorem adaptivePrimeAtScale_realizes {I : Type} {r : Strip.Regime I} {s : I → ℕ}
    (hs : Staff.Realizes r s) :
    Staff.Realizes r (fun i => adaptivePrimeAtScale (s i)) := by
  let d (i : I) := s i - 1
  have hd : Staff.Realizes r d := hs.minused (Staff.Realizes.fix 1)
  let N (i : I) := OAI.Fifths.Modulus.rangeSize (d i)
  have hN : Staff.Realizes r N :=
    ((Staff.Realizes.fix 2).times (hd.plus (Staff.Realizes.fix 1))).plus (Staff.Realizes.fix 1)
  let r' := Staff.signal N hN
  have hj : Staff.Realizes r' (fun x : Staff.Across N => x.2.val) := Staff.floor_ N hN
  have hd1 : Staff.Realizes r' (fun x : Staff.Across N => d x.1 + 1) :=
    (Staff.landing N hN d hd).plus (Staff.Realizes.fix 1)
  have hacc := classified_and (hd1.below hj) (isPrime_classified hj)
  obtain ⟨tok, htok, hiff⟩ := hacc
  have hrows : r.Has (fun i => List.ofFn (fun j : Fin (N i) => tok ⟨i, j⟩)) :=
    Staff.harvest N hN (fun i j => tok ⟨i, j⟩) htok
  have hpick := hrows.thenDo listPickLast_poly
  have heq (i : I) :
      List.ofFn (fun j : Fin (N i) => tok ⟨i, j⟩) =
        List.ofFn (fun j : Fin (N i) => OAI.Fifths.Modulus.accepted (d i) j.val) := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.getElem_ofFn]
    apply Bool.eq_iff_iff.mpr
    rw [OAI.Fifths.Modulus.accepted, Bool.and_eq_true, decide_eq_true_eq]
    exact (hiff ⟨i, ⟨k, by simpa using hk1⟩⟩).symm
  simpa only [Function.comp_def, heq, listPickLast_ofFn, adaptivePrimeAtScale, N, d,
    Staff.Realizes, Staff.box] using hpick

/-! ### Realizing every numeric parameter of `generateStageData` on `descRegime` -/

theorem stageArity_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stageArity parameter i.1.n) := by
  have h := interchangeArity_realizes parameter (fun i : WidePacket cutoff => i.1.n)
    (descRegime_width_realizes cutoff)
  exact h

theorem stagePrime_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stagePrime parameter i.1.n) := by
  have hm := stageArity_realizes cutoff parameter
  have ht := PhysicalWalsh.PaddingHeader.log_realizes 2 ((Staff.Realizes.fix 2).plus hm)
  have hL := PhysicalWalsh.PaddingHeader.log_realizes 2 ((Staff.Realizes.fix 2).plus ht)
  have hq := ht.dividing hL
  have hroot := adaptiveScaleRoot_realizes hq
  have hs := realizes_max (Staff.Realizes.fix 3) hroot
  exact adaptivePrimeAtScale_realizes hs

/-- `Nat.log2 (x - 1) = Nat.clog 2 x - 1` for every natural number `x`. -/
private theorem log2_sub_one_eq_clog_sub_one (x : ℕ) :
    (x - 1).log2 = Nat.clog 2 x - 1 := by
  cases x with
  | zero => simp
  | succ y =>
    cases y with
    | zero => simp
    | succ z =>
      have hpos : 0 < z + 1 := Nat.succ_pos z
      rw [Nat.add_one_sub_one, Nat.log2_eq_log_two]
      have hclog : Nat.clog 2 (z + 2) = Nat.log 2 (z + 1) + 1 := by
        have hlt : z + 1 < 2 ^ (Nat.log 2 (z + 1) + 1) :=
          Nat.lt_pow_succ_log_self (by decide : 1 < 2) (z + 1)
        have hle : 2 ^ (Nat.log 2 (z + 1)) ≤ z + 1 :=
          Nat.pow_log_le_self 2 hpos.ne'
        have h1 : Nat.clog 2 (z + 2) ≤ Nat.log 2 (z + 1) + 1 :=
          Nat.clog_le_of_le_pow (by omega)
        have hpow_lt : 2 ^ Nat.log 2 (z + 1) < 2 ^ Nat.clog 2 (z + 2) :=
          lt_of_le_of_lt hle (lt_of_lt_of_le (by omega) (Nat.le_pow_clog (by decide : 1 < 2) (z + 2)))
        have h2 : Nat.log 2 (z + 1) < Nat.clog 2 (z + 2) :=
          (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt
        omega
      rw [show z + 1 + 1 = z + 2 by omega, hclog, Nat.add_sub_cancel]

theorem stageRadixExponent_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stageRadixExponent parameter i.1.n) := by
  have hm := stageArity_realizes cutoff parameter
  have hp := stagePrime_realizes cutoff parameter
  have h2p1 : Staff.Realizes (descRegime cutoff) (fun i => 2 * stagePrime parameter i.1.n - 1) :=
    ((Staff.Realizes.fix 2).times hp).minused (Staff.Realizes.fix 1)
  have hp1 : Staff.Realizes (descRegime cutoff) (fun i => stagePrime parameter i.1.n - 1) :=
    hp.minused (Staff.Realizes.fix 1)
  have hp2 : Staff.Realizes (descRegime cutoff) (fun i => stagePrime parameter i.1.n * stagePrime parameter i.1.n) :=
    hp.times hp
  have hinner : Carry.Figure (descRegime cutoff)
      (fun i => (2 * stagePrime parameter i.1.n - 1) ^ (stagePrime parameter i.1.n - 1)) :=
    (Carry.Figure.of_spoken h2p1).repeated hp1
  have hbase : Carry.Figure (descRegime cutoff)
      (fun i => 1 + (2 * stagePrime parameter i.1.n - 1) ^ (stagePrime parameter i.1.n - 1)) :=
    (Carry.Figure.natural 1).added hinner
  have hrank : Carry.Figure (descRegime cutoff)
      (fun i => adaptiveRankSavingConstant (stagePrime parameter i.1.n)) := by
    have h := hbase.repeated hp2
    convert h using 1
    funext i
    simp [adaptiveRankSavingConstant, sq]
  have hprod : Carry.Figure (descRegime cutoff)
      (fun i => stageArity parameter i.1.n * adaptiveRankSavingConstant (stagePrime parameter i.1.n)) :=
    (Carry.Figure.of_spoken hm).multiplied hrank
  have hclog := hprod.short_log
  have hres := ((hclog.minused (Staff.Realizes.fix 1)).dividing hp2).plus (Staff.Realizes.fix 1)
  convert hres using 1
  funext i
  simp [stageRadixExponent, adaptiveLabelRadixExponent, labelRadixExponent,
    log2_sub_one_eq_clog_sub_one, sq]

private theorem two_add_arity_le_desc_succ {cutoff : ℕ} (parameter : ℕ) (i : WidePacket cutoff) :
    2 + stageArity parameter i.1.n ≤ i.1.description.count + 1 := by
  have hm : stageArity parameter i.1.n ≤ 2 * i.1.n + 6 := by
    dsimp [stageArity, _root_.AdaptiveTape.interchangeArity]
    have he : _root_.AdaptiveTape.interchangeExponent parameter i.1.n ≤ Nat.log 2 (2 + i.1.n) :=
      (Nat.div_le_self _ _).trans (Nat.sqrt_le_self _)
    have hpow : 2 ^ _root_.AdaptiveTape.interchangeExponent parameter i.1.n ≤ 2 + i.1.n :=
      (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (Nat.pow_log_le_self 2 (by omega))
    omega
  have hdesc : 2 * i.1.n + 7 ≤ i.1.description.count := by
    change 2 * i.1.n + 7 ≤ size (packetHeader i)
    simp only [packetHeader, size_prod, size_tally, tally_length]
    have h1 := size_pos (Strip.Dims.shape i.1.P)
    have h2 := size_pos (Strip.Dims.shape i.1.G)
    have h3 := size_pos (Strip.Dims.shape i.1.B)
    omega
  omega

theorem stageAlphabet_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stageAlphabet parameter i.1.n) := by
  have hk := stageRadixExponent_realizes cutoff parameter
  have hfig : Carry.Figure (descRegime cutoff) (fun i => stageAlphabet parameter i.1.n) :=
    (Carry.Figure.natural 2).repeated hk
  refine hfig.pay ⟨2300, 1, fun i => ?_⟩
  have hm : 2 ≤ stageArity parameter i.1.n := stageArity_ge_two parameter i.1.n
  have hp2 : 1 ≤ (stagePrime parameter i.1.n) ^ 2 := by
    have := (stagePrime_spec parameter i.1.n).2
    nlinarith
  have hq : stageAlphabet parameter i.1.n ≤ (stageAlphabet parameter i.1.n) ^ ((stagePrime parameter i.1.n) ^ 2) :=
    Nat.le_self_pow (by omega) _
  have hpoly : (stageAlphabet parameter i.1.n) ^ ((stagePrime parameter i.1.n) ^ 2) ≤
      (2 + stageArity parameter i.1.n) ^ 2300 :=
    stageAlphabet_pow_sq_poly_arity hm
  have hbase := two_add_arity_le_desc_succ parameter i
  change stageAlphabet parameter i.1.n ≤ 1 * (i.1.description.count + 1) ^ 2300
  rw [Nat.one_mul]
  exact (hq.trans hpoly).trans (Nat.pow_le_pow_left hbase 2300)

theorem stageReserve_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stageReserve parameter i.1.n) := by
  have hp := stagePrime_realizes cutoff parameter
  have hq := stageAlphabet_realizes cutoff parameter
  have h2p1 : Staff.Realizes (descRegime cutoff) (fun i => 2 * stagePrime parameter i.1.n - 1) :=
    ((Staff.Realizes.fix 2).times hp).minused (Staff.Realizes.fix 1)
  have hpowFig : Carry.Figure (descRegime cutoff)
      (fun i => (stageAlphabet parameter i.1.n) ^ (2 * stagePrime parameter i.1.n - 1)) :=
    (Carry.Figure.of_spoken hq).repeated h2p1
  have hpow : Staff.Realizes (descRegime cutoff)
      (fun i => (stageAlphabet parameter i.1.n) ^ (2 * stagePrime parameter i.1.n - 1)) := by
    refine hpowFig.pay ⟨2301, 8, fun i => ?_⟩
    have h1 : (stageAlphabet parameter i.1.n) ^ (2 * stagePrime parameter i.1.n - 1) ≤
        stageReserve parameter i.1.n := by
      unfold stageReserve
      have : 1 ≤ 2 * stagePrime parameter i.1.n - 1 := by
        have := (stagePrime_spec parameter i.1.n).2; omega
      exact Nat.le_mul_of_pos_left _ this
    have h2 := stageReserve_poly_arity parameter i.1.n
    have h3 := two_add_arity_le_desc_succ parameter i
    exact (h1.trans h2).trans (Nat.mul_le_mul_left 8 (Nat.pow_le_pow_left h3 2301))
  exact h2p1.times hpow

theorem stageLabelCount_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stageLabelCount parameter i.1.n) := by
  have hp := stagePrime_realizes cutoff parameter
  have hq := stageAlphabet_realizes cutoff parameter
  have h2p1 : Staff.Realizes (descRegime cutoff) (fun i => 2 * stagePrime parameter i.1.n - 1) :=
    ((Staff.Realizes.fix 2).times hp).minused (Staff.Realizes.fix 1)
  have hpowFig := (Carry.Figure.of_spoken hq).repeated h2p1
  have hNFig : Carry.Figure (descRegime cutoff) (fun i => stageLabelCount parameter i.1.n) :=
    hpowFig.repeated h2p1
  refine hNFig.pay ⟨9200, 1, fun i => ?_⟩
  have h1 := stageLabelCount_poly_arity parameter i.1.n
  have h2 := two_add_arity_le_desc_succ parameter i
  change stageLabelCount parameter i.1.n ≤ 1 * (i.1.description.count + 1) ^ 9200
  rw [Nat.one_mul]
  exact h1.trans (Nat.pow_le_pow_left h2 9200)

theorem stagePencilOrder_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stagePencilOrder parameter i.1.n) := by
  have hm := stageArity_realizes cutoff parameter
  have h2m := (Staff.Realizes.fix 2).times hm
  have hclog2m := (Carry.Figure.of_spoken h2m).short_log
  have hradArg := h2m.times hclog2m
  have hsqrt : Staff.Realizes (descRegime cutoff)
      (fun i => InterchangeROMRepair.Sizes.windowRadius (stageArity parameter i.1.n)) := by
    have hzero := realizes_eq hradArg (Staff.Realizes.fix 0)
    have hpos := (realizes_sqrt (hradArg.minused (Staff.Realizes.fix 1))).plus (Staff.Realizes.fix 1)
    have hsel := (Staff.Realizes.fix 0).select hpos hzero
    convert hsel using 1
    funext i
    simp [InterchangeROMRepair.Sizes.windowRadius, InterchangeROMRepair.Sizes.sqrtUp]
  have hdeg : Staff.Realizes (descRegime cutoff)
      (fun i => InterchangeROMRepair.Sizes.windowDegree (stageArity parameter i.1.n)) :=
    ((Staff.Realizes.fix 2).times hsqrt).plus (hm.rem (Staff.Realizes.fix 2))
  have hmax := realizes_max (Staff.Realizes.fix 2) hdeg
  have hclog := (Carry.Figure.of_spoken hmax).short_log
  have hfig : Carry.Figure (descRegime cutoff) (fun i => stagePencilOrder parameter i.1.n) :=
    (Carry.Figure.natural 2).repeated hclog
  refine hfig.pay ⟨1, 20, fun i => ?_⟩
  have h1 := stagePencilOrder_poly_arity parameter i.1.n
  have h2 := two_add_arity_le_desc_succ parameter i
  change stagePencilOrder parameter i.1.n ≤ 20 * (i.1.description.count + 1) ^ 1
  rw [pow_one]
  exact h1.trans (Nat.mul_le_mul_left 20 h2)

theorem stageHalfCode_realizes (cutoff parameter : ℕ) :
    Staff.Realizes (descRegime cutoff) (fun i => stageHalfCode parameter i.1.n) := by
  have hp := stagePrime_realizes cutoff parameter
  have hres := ((hp.minused (Staff.Realizes.fix 1)).plus (Staff.Realizes.fix 2)).dividing
    (Staff.Realizes.fix 2)
  simpa [stageHalfCode, InterchangeROMRepair.Raw.halfCode] using hres

theorem slotWidth_realizes (cutoff parameter : ℕ)
    (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    Staff.Realizes (descRegime cutoff)
      (fun i => slotWidth i.1.n (fragment i) (stageReserve parameter i.1.n)
        (stageArity parameter i.1.n)) := by
  have hw := descRegime_width_realizes cutoff
  have hm := stageArity_realizes cutoff parameter
  have ha := stageReserve_realizes cutoff parameter
  exact (hw.minused hFrag).dividing ((ha.plus hm).plus ha)

/-! ## 3. Concrete `stageRegime` and `prepareHeader : BoundedTask` -/

/-- Concrete `StageParams` computed from `(parameter, w, fragment)`. -/
def mkStageParams (parameter w frag : ℕ) : StageParams :=
  let m := stageArity parameter w
  let p := stagePrime parameter w
  let k := stageRadixExponent parameter w
  let q := stageAlphabet parameter w
  let a := stageReserve parameter w
  let N := stageLabelCount parameter w
  let ord := stagePencilOrder parameter w
  let half := stageHalfCode parameter w
  let sw := slotWidth w frag a m
  (tally m, tally p, tally k, tally q, tally a, tally N, tally ord, tally half, tally sw)

/-- Concrete `StageHeader` for a wide packet. -/
def mkStageHeader {cutoff : ℕ} (parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (i : WidePacket cutoff) : StageHeader :=
  stageWire i (fragment i) (stageReserve parameter i.1.n)
    (mkStageParams parameter i.1.n (fragment i))

theorem descRegime_has_stageHeader (cutoff parameter : ℕ)
    (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    (descRegime cutoff).Has (mkStageHeader parameter fragment) := by
  have hHdr := descRegime_has_header cutoff
  have ha := stageReserve_realizes cutoff parameter
  have hGeom := hHdr.pair (hFrag.pair ha)
  have hm := stageArity_realizes cutoff parameter
  have hp := stagePrime_realizes cutoff parameter
  have hk := stageRadixExponent_realizes cutoff parameter
  have hq := stageAlphabet_realizes cutoff parameter
  have hN := stageLabelCount_realizes cutoff parameter
  have hord := stagePencilOrder_realizes cutoff parameter
  have hhalf := stageHalfCode_realizes cutoff parameter
  have hsw := slotWidth_realizes cutoff parameter fragment hFrag
  have hParams : (descRegime cutoff).Has (fun i => mkStageParams parameter i.1.n (fragment i)) :=
    hm.pair (hp.pair (hk.pair (hq.pair (ha.pair (hN.pair (hord.pair (hhalf.pair hsw)))))))
  exact hGeom.pair hParams

/-- The concrete `Strip.Regime` for a wide-width adaptive interchange frame. -/
def stageRegime (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    Strip.Regime (WidePacket cutoff) where
  scale := fun i => i.1.description.count
  header := fun i => send (mkStageHeader parameter fragment i)
  gauge := (descRegime_has_stageHeader cutoff parameter fragment hFrag).extent

/-- Exact `WideStageData.geometry` field for `stageRegime`. -/
theorem stageRegime_geometry (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => (packetHeader i, (tally (fragment i), tally (stageReserve parameter i.1.n)))) := by
  have hself : (stageRegime cutoff parameter fragment hFrag).Has (mkStageHeader parameter fragment) :=
    Strip.Regime.self
  exact hself.ez Easy.fst

/-- Extract the 9-tuple of generated stage parameters from `stageRegime`. -/
theorem stageRegime_params (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    (stageRegime cutoff parameter fragment hFrag).Has
      (fun i => mkStageParams parameter i.1.n (fragment i)) := by
  have hself : (stageRegime cutoff parameter fragment hFrag).Has (mkStageHeader parameter fragment) :=
    Strip.Regime.self
  exact hself.ez Easy.snd

/-- Size bound on the 8 width-independent stage parameters (all components of
`mkStageParams` except `slotWidth`): polynomial in `2 + stageArity parameter w`. -/
def stageParamsCoreSize (parameter w : ℕ) : ℕ :=
  size (tally (stageArity parameter w), tally (stagePrime parameter w),
    tally (stageRadixExponent parameter w), tally (stageAlphabet parameter w),
    tally (stageReserve parameter w), tally (stageLabelCount parameter w),
    tally (stagePencilOrder parameter w), tally (stageHalfCode parameter w))

set_option maxHeartbeats 1000000 in
theorem stageParamsCoreSize_poly_arity (parameter w : ℕ) :
    stageParamsCoreSize parameter w ≤ 200 * (2 + stageArity parameter w) ^ 9200 := by
  let m := stageArity parameter w
  let B := (2 + m) ^ 9200
  have hm2 : 2 ≤ m := stageArity_ge_two parameter w
  have hpow1 : 1 ≤ B := Nat.one_le_pow _ _ (by omega)
  have hpowM : 2 + m ≤ B := by
    calc 2 + m = (2 + m) ^ 1 := (pow_one _).symm
      _ ≤ B := Nat.pow_le_pow_right (by omega) (by decide : 1 ≤ 9200)
  have hpow2300 : (2 + m) ^ 2300 ≤ B :=
    Nat.pow_le_pow_right (by omega) (by decide : 2300 ≤ 9200)
  have hpow2301 : (2 + m) ^ 2301 ≤ B :=
    Nat.pow_le_pow_right (by omega) (by decide : 2301 ≤ 9200)
  have hp_le : stagePrime parameter w ≤ 4 * (2 + m) := by
    have h4 := adaptivePrimeForArity_le_four_log hm2
    have hlog : Nat.log 2 (2 + m) ≤ 2 + m :=
      (Nat.lt_two_pow_self.le).trans (Nat.pow_log_le_self 2 (by omega))
    change adaptivePrimeForArity m ≤ 4 * (2 + m)
    omega
  have hq_le : stageAlphabet parameter w ≤ (2 + m) ^ 2300 := by
    have hp2 : 1 ≤ (stagePrime parameter w) ^ 2 := by
      have h2 := (stagePrime_spec parameter w).2
      have h1 : 1 ≤ stagePrime parameter w := by omega
      calc (1 : ℕ) ≤ stagePrime parameter w := h1
        _ = (stagePrime parameter w) ^ 1 := (pow_one _).symm
        _ ≤ (stagePrime parameter w) ^ 2 := Nat.pow_le_pow_right h1 (by decide : 1 ≤ 2)
    have hq1 : 1 ≤ stageAlphabet parameter w :=
      Nat.one_le_pow (stageRadixExponent parameter w) 2 (by decide)
    have hstep : stageAlphabet parameter w ≤
        stageAlphabet parameter w ^ ((stagePrime parameter w) ^ 2) := by
      calc stageAlphabet parameter w = stageAlphabet parameter w ^ 1 := (pow_one _).symm
        _ ≤ stageAlphabet parameter w ^ ((stagePrime parameter w) ^ 2) :=
            Nat.pow_le_pow_right hq1 hp2
    exact hstep.trans (stageAlphabet_pow_sq_poly_arity hm2)
  have hk_le : stageRadixExponent parameter w ≤ stageAlphabet parameter w :=
    Nat.lt_two_pow_self.le
  have ha_le : stageReserve parameter w ≤ 8 * (2 + m) ^ 2301 :=
    stageReserve_poly_arity parameter w
  have hN_le : stageLabelCount parameter w ≤ B :=
    stageLabelCount_poly_arity parameter w
  have hord_le : stagePencilOrder parameter w ≤ 20 * (2 + m) :=
    stagePencilOrder_poly_arity parameter w
  have hhalf_le : stageHalfCode parameter w ≤ stagePrime parameter w + 1 := by
    unfold stageHalfCode InterchangeROMRepair.Raw.halfCode
    omega
  unfold stageParamsCoreSize
  simp only [size_prod, size_tally, tally_length]
  have hB : B = (2 + stageArity parameter w) ^ 9200 := rfl
  rw [← hB]
  omega

/-- Above an explicit width cutoff, the serialized core stage-parameter bundle
fits strictly inside `exp((1/24) * log (2 + w))`. -/
theorem stageParamsCoreSize_le_exp_twentyfourth (parameter : ℕ) :
    ∃ W₀ : ℕ, stageWidthCutoff parameter ≤ W₀ ∧
      ∀ w : ℕ, W₀ ≤ w →
        (stageParamsCoreSize parameter w : ℝ) ≤
          Real.exp ((1 / 24 : ℝ) * Real.log (2 + (w : ℝ))) := by
  obtain ⟨W₁, hpoly⟩ := poly_stageArity_le_exp_twentyfourth parameter 9200 (C := 200) (by norm_num)
  refine ⟨max (stageWidthCutoff parameter) W₁, le_max_left _ _, fun w hw => ?_⟩
  have h1 : (stageParamsCoreSize parameter w : ℝ) ≤
      (200 : ℝ) * ((2 + stageArity parameter w : ℕ) : ℝ) ^ 9200 := by
    exact_mod_cast stageParamsCoreSize_poly_arity parameter w
  exact h1.trans (hpoly w ((le_max_right _ _).trans hw))

/-- Existence of the concrete `BoundedTask` compiling `p.description` into
`(stageRegime cutoff parameter fragment hFrag).header`, with explicit polynomial
bound in `p.description.count` and uniform `O(volume p)` domination. -/
theorem prepareHeader_exists (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    ∃ (d C : ℕ),
      let cost (i : WidePacket cutoff) :=
        C * (i.1.description.count + 1) ^ d + size (mkStageHeader parameter fragment i)
      BoundedTask cost cost
        (fun i => i.1.description)
        (stageRegime cutoff parameter fragment hFrag).header ∧
      ∃ V : ℕ, ∀ i : WidePacket cutoff, cost i ≤ V * AdaptivePacketDirect.volume i.1 := by
  have hHas := descRegime_has_stageHeader cutoff parameter fragment hFrag
  obtain ⟨d, C, hTask⟩ := PhysicalWalsh.Mint.bounded (PhysicalWalsh.Mint.of_has hHas)
  refine ⟨d, C, hTask, ?_⟩
  have hDomSize : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => size (mkStageHeader parameter fragment i)) := hHas.extent
  have hpoly : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => C * (i.1.description.count + 1) ^ d) :=
    ⟨d, C, fun _ => le_rfl⟩
  have hDomCost : Dom (fun i : WidePacket cutoff => i.1.description.count)
      (fun i => C * (i.1.description.count + 1) ^ d + size (mkStageHeader parameter fragment i)) :=
    hpoly.add hDomSize
  exact dom_description_le_volume hDomCost

/-- Concrete `headerWork` / `headerSpace` for `WideStageData.prepareHeader`. -/
def stageHeaderCost (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) : WidePacket cutoff → ℕ :=
  let h := prepareHeader_exists cutoff parameter fragment hFrag
  let d := Classical.choose h
  let C := Classical.choose (Classical.choose_spec h)
  fun i => C * (i.1.description.count + 1) ^ d + size (mkStageHeader parameter fragment i)

/-- Concrete `prepareHeader : BoundedTask` matching `WideStageData.prepareHeader`. -/
theorem prepareHeader (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    BoundedTask (stageHeaderCost cutoff parameter fragment hFrag)
      (stageHeaderCost cutoff parameter fragment hFrag)
      (fun i => i.1.description)
      (stageRegime cutoff parameter fragment hFrag).header :=
  (Classical.choose_spec (Classical.choose_spec (prepareHeader_exists cutoff parameter fragment hFrag))).1

/-- Uniform `O(packetVolume)` bound on `stageHeaderCost`, compatible with
`AdaptiveStepLedger.local_bound`. -/
theorem stageHeaderCost_le_volume (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) :
    ∃ V : ℕ, ∀ i : WidePacket cutoff,
      stageHeaderCost cutoff parameter fragment hFrag i ≤ V * AdaptivePacketDirect.volume i.1 :=
  (Classical.choose_spec (Classical.choose_spec (prepareHeader_exists cutoff parameter fragment hFrag))).2

/-! ## 4. Pivot Star Reduction, Coefficient Table Delivery & `pivotStage` -/

/-- Verified certificate bundling the computable pivot star reduction (`≤ 3 * r`
star batches) and deterministic prime-radix `Pinpoint` coefficient table from
`generateStageData` for any rational address matrix catalog. -/
theorem pivotReductionCert (parameter w threshold r : ℕ)
    (Ms : List (Matrix (Fin r) (Fin r) ℚ)) :
    let data := generateStageData parameter w
    let cs := catalogCoefficientStream Ms
    let b := data.coefficientRadix threshold cs
    (∀ M ∈ Ms, (data.reduceAddress M).Spec M (3 * r)) ∧
    b.Prime ∧ threshold < b ∧ stageReserve parameter w < b ∧
    (∀ M ∈ Ms, ∀ q ∈ (finiteReductionOutput r M).coefficientStream,
      (data.coefficientTable threshold cs q = none ↔ q = 0) ∧
      ∀ f, OAI.Computability.IntegerMultiplication.Port.Token q
        ((data.coefficientTable threshold cs q).stamp f)) := by
  refine ⟨fun M _ => generateStageData_reduceAddress_spec parameter w r M, ?_, ?_, ?_, ?_⟩
  · exact (generateStageData_coefficientRadix_spec parameter w threshold _).1
  · exact (generateStageData_coefficientRadix_spec parameter w threshold _).2.1
  · exact (generateStageData_coefficientRadix_spec parameter w threshold _).2.2.1
  · exact generateStageData_catalog_code_spec parameter w threshold r Ms

/-- Executable rational coefficient with certified odd denominator, used to
bridge rational pivot entries directly into `ChartUnits.ChartFraction`. -/
structure PivotOddFraction where
  numerator : ℤ
  denominator : ℤ
  denominator_odd : denominator % 2 = 1
  denominator_ne : denominator ≠ 0

/-- Convert a `PivotOddFraction` into a `ChartFraction` (from `ChartUnits`)
with a certified odd denominator word. -/
def oddFractionToChartFraction (q : PivotOddFraction) : ChartFraction :=
  (decide (q.numerator < 0), born q.numerator.natAbs, born q.denominator.natAbs)

theorem oddFractionToChartFraction_odd (q : PivotOddFraction) :
    value (oddFractionToChartFraction q).2.2 % 2 = 1 := by
  simp only [oddFractionToChartFraction, birthValue]
  have h := q.denominator_odd
  omega

/-- The `ChartUnits.chartFractionResidue` of any `PivotOddFraction` satisfies
the exact modular recovery specification modulo `2 ^ w.length`. -/
theorem oddFraction_chartResidue_spec (w : Tally) (q : PivotOddFraction) :
    let cf := oddFractionToChartFraction q
    let c := chartFractionResidue (w, cf)
    let M := 2 ^ w.length
    c.length = w.length ∧
      (if cf.1 then (value cf.2.2 * value c + value cf.2.1) % M = 0
        else value cf.2.2 * value c % M = value cf.2.1 % M) :=
  chartFractionResidue_spec w (oddFractionToChartFraction q).1
    (oddFractionToChartFraction q).2.1 (oddFractionToChartFraction q).2.2
    (oddFractionToChartFraction_odd q)

/-- Specification of the recursive pivot-star batch emitted by `pivotStage`.
Every child call has width `≤ slotWidth` (so `q.n * m ≤ p.n`), volume bounded
by a uniform constant multiple of `volume p`, and forms an `InterchangeBatch.Chain`
whose header forest is `regime.Small`. -/
structure PivotBatchSpec (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (hFrag : Staff.Realizes (descRegime cutoff) fragment) where
  source : WidePacket cutoff → Tree
  afterBatch : WidePacket cutoff → Tree
  afterPivotDelivery : WidePacket cutoff → Tree
  uses : WidePacket cutoff → List Packet
  boundV : WidePacket cutoff → ℕ
  small : (stageRegime cutoff parameter fragment hFrag).Small
    (fun i => InterchangeBatch.headers Packet.description (uses i))
  chain : ∀ i, InterchangeBatch.Chain
    (fun q : Packet => Strip.stripe q.rows (send ∘ q.bits))
    Packet.output (source i) (uses i) (afterBatch i)
  hx : ∀ i, ∀ q ∈ uses i, (Strip.stripe q.rows (send ∘ q.bits)).count ≤ boundV i
  hy : ∀ i, (afterBatch i).count ≤ boundV i
  /-- Every emitted pivot child has width at most `slotWidth`. -/
  width_le : ∀ i, ∀ q ∈ uses i,
    q.n ≤ slotWidth i.1.n (fragment i) (stageReserve parameter i.1.n)
      (stageArity parameter i.1.n)
  /-- Post-batch delivery & coefficient-table fan-out `BoundedTask`. -/
  deliverWork : WidePacket cutoff → ℕ
  deliverSpace : WidePacket cutoff → ℕ
  deliver : BoundedTask deliverWork deliverSpace afterBatch afterPivotDelivery

/-- Concrete `pivotStage : FrameStage` built from a `PivotBatchSpec`:
runs `FrameStage.ofRecursiveBatch` for the star-batched recursive slot calls,
followed by `FrameStage.ofBoundedTask` for coefficient-table delivery. -/
def buildPivotStage {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (spec : PivotBatchSpec cutoff parameter fragment hFrag) :
    FrameStage (WidePacket cutoff)
      (fun i => .fork ((stageRegime cutoff parameter fragment hFrag).header i) (spec.source i))
      spec.afterPivotDelivery :=
  (FrameStage.ofRecursiveBatch (r := stageRegime cutoff parameter fragment hFrag)
    spec.source spec.afterBatch spec.uses spec.boundV spec.small spec.chain spec.hx spec.hy).seq
    (FrameStage.ofBoundedTask spec.deliver)

/-- Ordinary cost of the actual pivot stage, excluding the recursive replies.
Header preparation is uniformly linear in parent volume; the bank and delivery
allowances are kept explicit. -/
theorem buildPivotStage_localCost {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (spec : PivotBatchSpec cutoff parameter fragment hFrag) :
    ∃ A C : ℕ, ∀ i, (buildPivotStage spec).localCost i ≤
      A * AdaptivePacketDirect.volume i.val + (spec.source i).count + spec.boundV i +
        C * (spec.deliverWork i + spec.deliverSpace i + 1) + 2 := by
  let batch := FrameStage.ofRecursiveBatch (r := stageRegime cutoff parameter fragment hFrag)
    spec.source spec.afterBatch spec.uses spec.boundV spec.small spec.chain spec.hx spec.hy
  let deliver := FrameStage.ofBoundedTask spec.deliver
  obtain ⟨fee, hf, hb⟩ := FrameStage.ofRecursiveBatch_cost spec.source spec.afterBatch
    spec.uses spec.boundV spec.small spec.chain spec.hx spec.hy
  obtain ⟨A,hA⟩ := dom_description_le_volume (p := fun i : WidePacket cutoff => i.val) hf
  obtain ⟨C,hC⟩ := FrameStage.ofBoundedTask_localCost spec.deliver
  refine ⟨A,C,fun i => ?_⟩
  have h : batch.localCost i ≤ fee i + (spec.source i).count + spec.boundV i := hb i
  have h' := h.trans (Nat.add_le_add_right (Nat.add_le_add_right (hA i) _) _)
  exact (FrameStage.seq_localCost batch deliver i).trans
    (Nat.add_le_add_right (Nat.add_le_add h' (hC i)) _)

theorem buildPivotStage_volume_cost {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (spec : PivotBatchSpec cutoff parameter fragment hFrag)
    (B d : ℕ) (bound : ∀ i,
      (spec.source i).count + spec.boundV i + spec.deliverWork i + spec.deliverSpace i ≤
        B * (AdaptivePacketDirect.volume i.val * (2+stageArity parameter i.val.n)^d)) :
    ∃ K : ℕ, ∀ i, (buildPivotStage spec).localCost i ≤
      K * (AdaptivePacketDirect.volume i.val * (2+stageArity parameter i.val.n)^d) := by
  obtain ⟨A,C,h⟩ := buildPivotStage_localCost spec
  refine ⟨A + (C+1)*(B+1) + 2, fun i => (h i).trans ?_⟩
  let V := AdaptivePacketDirect.volume i.val
  let P := V * (2+stageArity parameter i.val.n)^d
  have base : V ≤ P := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by omega))
  have pos : 1 ≤ P := (show 1 ≤ V from i.val.description.count_pos.trans_le (Nat.le_add_left _ _)).trans base
  have bs : (spec.source i).count + spec.boundV i + spec.deliverWork i + spec.deliverSpace i ≤ B*P := bound i
  have t : spec.deliverWork i + spec.deliverSpace i + 1 ≤ (B+1)*P := by
    rw [Nat.add_mul B 1 P, Nat.one_mul]
    omega
  have sc := Nat.mul_le_mul_left A base
  have tc := Nat.mul_le_mul_left C t
  have eq (a c b p : ℕ) : (a+(c+1)*(b+1)+2)*p = a*p+c*((b+1)*p)+b*p+3*p := by ring
  change A*V + (spec.source i).count + spec.boundV i +
    C*(spec.deliverWork i + spec.deliverSpace i + 1) + 2 ≤ (A + (C+1)*(B+1) + 2)*P
  rw [eq A C B P]
  omega

theorem buildPivotStage_calls {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (spec : PivotBatchSpec cutoff parameter fragment hFrag) :
    (buildPivotStage spec).calls = spec.uses := by
  funext i
  simp [buildPivotStage, FrameStage.seq, FrameStage.ofRecursiveBatch_calls,
    FrameStage.ofBoundedTask]

/-- Every child emitted by `buildPivotStage` satisfies `q.n * m ≤ p.n`. -/
theorem buildPivotStage_calls_contract {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (spec : PivotBatchSpec cutoff parameter fragment hFrag)
    (i : WidePacket cutoff) :
    ∀ q ∈ (buildPivotStage spec).calls i,
      q.n * interchangeArity parameter i.1.n ≤ i.1.n := by
  intro q hq
  rw [buildPivotStage_calls] at hq
  exact child_mul_arity_le_of_slot (spec.width_le i q hq)

/-- Every child emitted by `buildPivotStage` has strictly smaller width `q.n < p.n`
above the adaptive cutoff. -/
theorem buildPivotStage_calls_smaller {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    (hcut : adaptiveCutoffAt parameter ≤ cutoff + 1)
    (spec : PivotBatchSpec cutoff parameter fragment hFrag)
    (i : WidePacket cutoff) :
    ∀ q ∈ (buildPivotStage spec).calls i, q.n < i.1.n := by
  intro q hq
  exact packet_width_lt_of_contract (cutoff_log_of_gt hcut i.2)
    (buildPivotStage_calls_contract spec i q hq)

/-! ## 5. Destination Chart Undo, Zero-Query Addition, and Main-Slot Restore -/

/-- One destination-chart fiber row: a rational-control chart descriptor
`(w, entries)` paired with a fiber of native-encoded rows `List (List Tally)`. -/
abbrev DestChartFiber := ChartRow (List (ChartFraction × Word)) (List Tally)

/-- Native XOR on two bit-tallies (`[]` for `false`, `[()]` for `true`). -/
def xorBitTally (p : Tally × Tally) : Tally :=
  bitTally (Bool.xor (readTally p.1) (readTally p.2))

theorem xorBitTally_easy : Easy xorBitTally :=
  ((Easy.fst.compose easy_readTally).pair (Easy.snd.compose easy_readTally)).compose
    ((Easy.finite (fun p : Bool × Bool => Bool.xor p.1 p.2)).compose easy_bitTally)

theorem xorBitTally_bitTally (a b : Bool) :
    xorBitTally (bitTally a, bitTally b) = bitTally (Bool.xor a b) := by
  simp [xorBitTally]

/-- Entrywise XOR of two native bit-tally rows. -/
def xorNativeRowPair (p : List Tally × List Tally) : List Tally :=
  (zipSafe ([] : Tally) ([] : Tally) p).map xorBitTally

theorem xorNativeRowPair_easy : Easy xorNativeRowPair :=
  (Easy.zipSafe ([] : Tally) ([] : Tally)).compose xorBitTally_easy.mapping

/-- Entrywise zero-query addition (XOR) of two native row banks. -/
def zeroQueryAdd (p : List (List Tally) × List (List Tally)) : List (List Tally) :=
  (zipSafe ([] : List Tally) ([] : List Tally) p).map xorNativeRowPair

theorem zeroQueryAdd_easy : Easy zeroQueryAdd :=
  (Easy.zipSafe ([] : List Tally) ([] : List Tally)).compose xorNativeRowPair_easy.mapping

/-- Tape-bounded zero-query addition on any family of paired native row banks. -/
theorem zeroQueryAdd_bounded {I : Type*}
    (delivered zeroQuery : I → List (List Tally)) :
    BoundedTask (fun i => size (delivered i, zeroQuery i))
      (fun i => size (delivered i, zeroQuery i))
      (fun i => send (delivered i, zeroQuery i))
      (fun i => send (zeroQueryAdd (delivered i, zeroQuery i))) := by
  have htask : Task (fun i => size (delivered i, zeroQuery i))
      (fun i => send (delivered i, zeroQuery i))
      (fun i => send (zeroQueryAdd (delivered i, zeroQuery i))) :=
    zeroQueryAdd_easy.on (fun i => (delivered i, zeroQuery i))
  exact (BoundedTask.of_time htask).bound 1 2
    (fun i => by omega)
    (fun i => by change size (delivered i, zeroQuery i) + size (delivered i, zeroQuery i) + 1 ≤ _; omega)

/-- Undo destination-chart rational shifts across a list of `DestChartFiber`s and
flatten the resulting fibers into a single native row bank. -/
def destChartUndo (fibers : List DestChartFiber) : List (List Tally) :=
  (fibers.map (ChartRow.translate chartRationalShift)).flatten

/-- Tape-bounded destination chart undo: runs `ChartBatch.computedChartRows_payload_bounded`
with `ChartUnits.chartRationalShift` and flattens the unshifted fibers. -/
theorem destChartUndo_bounded :
    ∃ degree : ℕ,
      let J := { p : List DestChartFiber × ℕ //
        ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
          size r.1 + 1 ≤ p.2 * (r.1.1.length + 1) }
      let budget (p : J) :=
        (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4) * size p.val.1
      BoundedTask budget budget
        (fun p : J => send p.val.1)
        (fun p : J => send (destChartUndo p.val.1)) := by
  obtain ⟨degree, hchart⟩ := computedChartRows_payload_bounded (A := List Tally)
    chartRationalShift chartRationalShift_poly (fun p => (chartRationalShift_spec p.1 p.2).1)
  refine ⟨degree, ?_⟩
  let J := { p : List DestChartFiber × ℕ //
    ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
      size r.1 + 1 ≤ p.2 * (r.1.1.length + 1) }
  have hflat : BoundedTask
      (fun p : J => size (p.val.1.map (ChartRow.translate chartRationalShift)))
      (fun p : J => size (p.val.1.map (ChartRow.translate chartRationalShift)))
      (fun p : J => send (p.val.1.map (ChartRow.translate chartRationalShift)))
      (fun p : J => send (destChartUndo p.val.1)) := by
    have ht := Easy.flatten.on (fun p : J => p.val.1.map (ChartRow.translate chartRationalShift))
    exact (BoundedTask.of_time ht).bound 1 2
      (fun p => by change size (p.val.1.map (ChartRow.translate chartRationalShift)) + 1 ≤ _; omega)
      (fun p => by change size (p.val.1.map (ChartRow.translate chartRationalShift)) + size (p.val.1.map (ChartRow.translate chartRationalShift)) + 1 ≤ _; omega)
  refine (hchart.compose hflat).bound 1 2 ?_ ?_
  · intro p
    have hsz : size (p.val.1.map (ChartRow.translate chartRationalShift)) ≤ size p.val.1 :=
      ChartRow.batch_size_le chartRationalShift p.val.1
    change (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1 +
      size (p.val.1.map (ChartRow.translate chartRationalShift)) + 1 ≤
      1 * ((p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4) * size p.val.1 + 1)
    have hshift : (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4) * size p.val.1 =
        (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1 + size p.val.1 := by
      rw [show p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4 =
          (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) + 1 by omega,
        Nat.add_mul, Nat.one_mul]
    rw [hshift]
    omega
  · intro p
    have hsz : size (p.val.1.map (ChartRow.translate chartRationalShift)) ≤ size p.val.1 :=
      ChartRow.batch_size_le chartRationalShift p.val.1
    change max ((p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1)
      (size (p.val.1.map (ChartRow.translate chartRationalShift))) + 1 ≤
      2 * ((p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4) * size p.val.1 + 1)
    have hle : max ((p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1)
        (size (p.val.1.map (ChartRow.translate chartRationalShift))) ≤
        (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4) * size p.val.1 := by
      have hshift : (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4) * size p.val.1 =
          (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) * size p.val.1 +
            size p.val.1 := by
        rw [show p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 4 =
            (p.val.2 ^ degree * (degree.factorial * 2 ^ degree) + 3) + 1 by omega,
          Nat.add_mul, Nat.one_mul]
      rw [hshift]
      apply max_le
      · exact Nat.le_add_right _ _
      · exact hsz.trans (Nat.le_add_left _ _)
    omega

/-- Specification of the destination-chart-shifted bank and zero-query rows
arriving at `destChartRestore`. -/
structure DestChartSpec (cutoff parameter : ℕ) (fragment : WidePacket cutoff → ℕ)
    (fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n) where
  fibers : WidePacket cutoff → List DestChartFiber
  zeroQuery : WidePacket cutoff → List (List Tally)
  shapeBound : WidePacket cutoff → ℕ
  admissible : ∀ i, ∀ r ∈ fibers i,
    2 ^ r.1.1.length ≤ r.2.length ∧
    size r.1 + 1 ≤ shapeBound i * (r.1.1.length + 1)
  /-- Exact delivery identity: undoing the destination chart shifts and adding
  the zero-query rows recovers the native payload of `mainRestored`. -/
  delivery_eq : ∀ i : WidePacket cutoff,
    send (zeroQueryAdd (destChartUndo (fibers i), zeroQuery i)) =
      AdaptivePacketNative.payload
        (mainRestored parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fragmentFits i))

/-- Concrete `BoundedTask` implementing destination chart undo + zero-query
addition + main-slot restore to `AdaptivePacketNative.payload (mainRestored ...)`. -/
theorem destChartRestore_task {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n}
    (spec : DestChartSpec cutoff parameter fragment fragmentFits) :
    ∃ degree : ℕ,
      let cost (i : WidePacket cutoff) :=
        (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5) *
          size (spec.fibers i) + size (spec.zeroQuery i) + 2
      BoundedTask cost cost
        (fun i => send (spec.fibers i, spec.zeroQuery i))
        (fun i => AdaptivePacketNative.payload
          (mainRestored parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fragmentFits i))) := by
  obtain ⟨degree, hundo⟩ := destChartUndo_bounded
  refine ⟨degree, ?_⟩
  let J := { p : List DestChartFiber × ℕ //
    ∀ r ∈ p.1, 2 ^ r.1.1.length ≤ r.2.length ∧
      size r.1 + 1 ≤ p.2 * (r.1.1.length + 1) }
  let proj (i : WidePacket cutoff) : J := ⟨(spec.fibers i, spec.shapeBound i), spec.admissible i⟩
  have hundoOn := hundo.on proj
  have hleft := boundedTask_left hundoOn (fun i => send (spec.zeroQuery i))
  have hadd := zeroQueryAdd_bounded (fun i => destChartUndo (spec.fibers i)) spec.zeroQuery
  have hcomp := (hleft.compose hadd).conform (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun i => spec.delivery_eq i)
  have hflat_le (i : WidePacket cutoff) :
      size (destChartUndo (spec.fibers i)) ≤ size (spec.fibers i) := by
    have h1 : size (destChartUndo (spec.fibers i)) ≤
        size ((spec.fibers i).map (ChartRow.translate chartRationalShift)) := by
      unfold destChartUndo
      generalize ((spec.fibers i).map (ChartRow.translate chartRationalShift)) = xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        rw [List.flatten_cons, size_cons]
        have happ := size_append_right x rest.flatten
        omega
    exact h1.trans (ChartRow.batch_size_le chartRationalShift (spec.fibers i))
  refine hcomp.bound 2 3 ?_ ?_
  · intro i
    have hfl := hflat_le i
    change ((spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) * size (spec.fibers i)) +
      size (destChartUndo (spec.fibers i), spec.zeroQuery i) + 1 ≤
      2 * (((spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5) *
        size (spec.fibers i) + size (spec.zeroQuery i) + 2) + 1)
    rw [show size (destChartUndo (spec.fibers i), spec.zeroQuery i) =
        size (destChartUndo (spec.fibers i)) + size (spec.zeroQuery i) + 1 by simp]
    have hshift : (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5) *
        size (spec.fibers i) =
        (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) *
          size (spec.fibers i) + size (spec.fibers i) := by
      rw [show spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5 =
          (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) + 1 by omega,
        Nat.add_mul, Nat.one_mul]
    have hsf : size (spec.fibers i) ≤
        (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) *
          size (spec.fibers i) := by
      calc size (spec.fibers i) = 1 * size (spec.fibers i) := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [hshift]
    omega
  · intro i
    have hfl := hflat_le i
    change max ((spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) * size (spec.fibers i) +
      size (spec.zeroQuery i))
      (size (destChartUndo (spec.fibers i), spec.zeroQuery i)) + 1 ≤
      3 * (((spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5) *
        size (spec.fibers i) + size (spec.zeroQuery i) + 2) + 1)
    rw [show size (destChartUndo (spec.fibers i), spec.zeroQuery i) =
        size (destChartUndo (spec.fibers i)) + size (spec.zeroQuery i) + 1 by simp]
    have hshift : (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5) *
        size (spec.fibers i) =
        (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) *
          size (spec.fibers i) + size (spec.fibers i) := by
      rw [show spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 5 =
          (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) + 1 by omega,
        Nat.add_mul, Nat.one_mul]
    have hsf : size (spec.fibers i) ≤
        (spec.shapeBound i ^ degree * (degree.factorial * 2 ^ degree) + 4) *
          size (spec.fibers i) := by
      calc size (spec.fibers i) = 1 * size (spec.fibers i) := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [hshift]
    omega

/-- Concrete `destChartRestore : FrameStage` matching `WideStageData.destChartRestore`
and outputting `AdaptivePacketNative.payload (mainRestored ...)`. -/
def buildDestChartRestore {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n}
    (spec : DestChartSpec cutoff parameter fragment fragmentFits) :
    FrameStage (WidePacket cutoff)
      (fun i => send (spec.fibers i, spec.zeroQuery i))
      (fun i => AdaptivePacketNative.payload
        (mainRestored parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fragmentFits i))) :=
  FrameStage.ofBoundedTask (Classical.choose_spec (destChartRestore_task spec))

theorem buildDestChartRestore_calls {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n}
    (spec : DestChartSpec cutoff parameter fragment fragmentFits) :
    (buildDestChartRestore spec).calls = fun _ => [] := rfl

/-- Bridge from `buildDestChartRestore`'s output back to the `OuterReserves.Slots`
stripe identity in `interchangeSlotView_main`. -/
theorem destChartRestore_output_eq_slotStripe {cutoff : ℕ} (parameter : ℕ)
    (fragment : WidePacket cutoff → ℕ)
    (fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n)
    (i : WidePacket cutoff) :
    let m := interchangeArity parameter i.1.n
    let a := stageReserve parameter i.1.n
    let f := slotWidth i.1.n (fragment i) a m
    let s := slotSlice parameter i.1 (fragment i) a (fragmentFits i)
    let view := AdaptiveInterchangeSlotRows.slotRows s.child a m f rfl
    let native (k : AdaptivePacketSlice.PacketAddress s.child) := send ((s.child.bits k).map bitTally)
    Strip.stripe (Loom.arrays (Equiv.refl (OuterReserves.Slots a m)) (Adic.line 2 f)
      s.child.P s.child.G s.child.B)
      (native ∘ view.cast ∘ InterchangeSpectralFibre.swapMain (OuterReserves.main a m)) =
      AdaptivePacketNative.payload (mainRestored parameter i.1 (fragment i) a (fragmentFits i)) :=
  (interchangeSlotView_main parameter i.1 (fragment i) (stageReserve parameter i.1.n)
    (fragmentFits i)).2.1

/-! ## 6. Explicit `AdaptiveStepLedger`-compatible local cost bounds -/

/-- If `shapeBound i` is polynomial in `2 + stageArity parameter i.1.n` and the
delivered fiber/zero-query banks have size `O(volume i.1)`, then the local work,
cells, and stack of `buildDestChartRestore` satisfy an `AdaptiveStepLedger`-compatible
polynomial-in-`m` bound (and `≤ ordinary * volume p * exp((1/24) * packetLogWidth p)`). -/
theorem buildDestChartRestore_cost_bound {cutoff parameter : ℕ}
    {fragment : WidePacket cutoff → ℕ}
    {fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n}
    (spec : DestChartSpec cutoff parameter fragment fragmentFits)
    (shapeDeg shapeConst bankConst : ℕ)
    (hShape : ∀ i, spec.shapeBound i ≤ shapeConst * (2 + stageArity parameter i.1.n) ^ shapeDeg)
    (hBank : ∀ i, size (spec.fibers i) + size (spec.zeroQuery i) ≤
      bankConst * AdaptivePacketDirect.volume i.1) :
    ∃ (D K : ℕ), ∀ i : WidePacket cutoff,
      let st := buildDestChartRestore spec
      max (st.work i) (max (st.cells i) (st.stack i)) ≤
        K * AdaptivePacketDirect.volume i.1 * (2 + stageArity parameter i.1.n) ^ D := by
  let h := destChartRestore_task spec
  let deg := Classical.choose h
  have htask := Classical.choose_spec h
  let C := Classical.choose (Classical.choose_spec htask)
  refine ⟨shapeDeg * deg, C * ((shapeConst ^ deg * (deg.factorial * 2 ^ deg) + 5) * bankConst + bankConst + 3) + 1, fun i => ?_⟩
  have hst : buildDestChartRestore spec = FrameStage.ofBoundedTask htask := rfl
  have hw : (buildDestChartRestore spec).work i =
      C * (((spec.shapeBound i ^ deg * (deg.factorial * 2 ^ deg) + 5) *
        size (spec.fibers i) + size (spec.zeroQuery i) + 2) + 1) := rfl
  have hc : (buildDestChartRestore spec).cells i =
      C * (((spec.shapeBound i ^ deg * (deg.factorial * 2 ^ deg) + 5) *
        size (spec.fibers i) + size (spec.zeroQuery i) + 2) + 1) := rfl
  have hs : (buildDestChartRestore spec).stack i =
      C * (((spec.shapeBound i ^ deg * (deg.factorial * 2 ^ deg) + 5) *
        size (spec.fibers i) + size (spec.zeroQuery i) + 2) + 1) := rfl
  dsimp only
  rw [hw, hc, hs, max_self, max_self]
  let m := stageArity parameter i.1.n
  let V := AdaptivePacketDirect.volume i.1
  have hV : 1 ≤ V := packetVolume_pos i.1
  have hpow : 1 ≤ (2 + m) ^ (shapeDeg * deg) := Nat.one_le_pow _ _ (by omega)
  have hsh : spec.shapeBound i ^ deg ≤ shapeConst ^ deg * (2 + m) ^ (shapeDeg * deg) := by
    calc
      spec.shapeBound i ^ deg ≤ (shapeConst * (2 + m) ^ shapeDeg) ^ deg :=
        Nat.pow_le_pow_left (hShape i) deg
      _ = shapeConst ^ deg * ((2 + m) ^ shapeDeg) ^ deg := Nat.mul_pow ..
      _ = shapeConst ^ deg * (2 + m) ^ (shapeDeg * deg) := by rw [← pow_mul]
  have hfib : size (spec.fibers i) ≤ bankConst * V :=
    (Nat.le_add_right _ _).trans (hBank i)
  have hzq : size (spec.zeroQuery i) ≤ bankConst * V :=
    (Nat.le_add_left _ _).trans (hBank i)
  have hcoef : spec.shapeBound i ^ deg * (deg.factorial * 2 ^ deg) + 5 ≤
      (shapeConst ^ deg * (deg.factorial * 2 ^ deg) + 5) * (2 + m) ^ (shapeDeg * deg) := by
    have h1 := Nat.mul_le_mul_right (deg.factorial * 2 ^ deg) hsh
    have h2 : 5 ≤ 5 * (2 + m) ^ (shapeDeg * deg) := Nat.le_mul_of_pos_right 5 (by omega)
    nlinarith
  have hterm1 : (spec.shapeBound i ^ deg * (deg.factorial * 2 ^ deg) + 5) * size (spec.fibers i) ≤
      (shapeConst ^ deg * (deg.factorial * 2 ^ deg) + 5) * bankConst * V * (2 + m) ^ (shapeDeg * deg) := by
    have := Nat.mul_le_mul hcoef hfib
    nlinarith
  have hterm2 : size (spec.zeroQuery i) ≤ bankConst * V * (2 + m) ^ (shapeDeg * deg) := by
    exact hzq.trans (Nat.le_mul_of_pos_right _ (by omega))
  have hterm3 : 3 ≤ 3 * V * (2 + m) ^ (shapeDeg * deg) := by
    nlinarith
  have hinner : ((spec.shapeBound i ^ deg * (deg.factorial * 2 ^ deg) + 5) *
      size (spec.fibers i) + size (spec.zeroQuery i) + 2) + 1 ≤
      ((shapeConst ^ deg * (deg.factorial * 2 ^ deg) + 5) * bankConst + bankConst + 3) *
        V * (2 + m) ^ (shapeDeg * deg) := by
    nlinarith
  have hmul := Nat.mul_le_mul_left C hinner
  nlinarith

/-- Combined Stage 4 + Stage 5 (`pivotStage.seq destChartRestore`) with explicit
call list equal to `pivotSpec.uses`, contraction `q.n * m ≤ p.n`, and exact
output `AdaptivePacketNative.payload (mainRestored ...)`. -/
def buildPivotAndRestore {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n}
    (pivotSpec : PivotBatchSpec cutoff parameter fragment hFrag)
    (destSpec : DestChartSpec cutoff parameter fragment fragmentFits)
    (hConnect : ∀ i, pivotSpec.afterPivotDelivery i = send (destSpec.fibers i, destSpec.zeroQuery i)) :
    FrameStage (WidePacket cutoff)
      (fun i => .fork ((stageRegime cutoff parameter fragment hFrag).header i) (pivotSpec.source i))
      (fun i => AdaptivePacketNative.payload
        (mainRestored parameter i.1 (fragment i) (stageReserve parameter i.1.n) (fragmentFits i))) :=
  FrameStage.seq (FrameStage.castOutput hConnect (buildPivotStage pivotSpec))
    (buildDestChartRestore destSpec)

theorem buildPivotAndRestore_calls {cutoff parameter : ℕ} {fragment : WidePacket cutoff → ℕ}
    {hFrag : Staff.Realizes (descRegime cutoff) fragment}
    {fragmentFits : ∀ i : WidePacket cutoff, fragment i ≤ i.1.n}
    (pivotSpec : PivotBatchSpec cutoff parameter fragment hFrag)
    (destSpec : DestChartSpec cutoff parameter fragment fragmentFits)
    (hConnect : ∀ i, pivotSpec.afterPivotDelivery i = send (destSpec.fibers i, destSpec.zeroQuery i)) :
    (buildPivotAndRestore pivotSpec destSpec hConnect).calls = pivotSpec.uses := by
  funext i
  simp [buildPivotAndRestore, FrameStage.seq, FrameStage.castOutput,
    buildPivotStage_calls, buildDestChartRestore_calls]

end

#print axioms packet_description_pow_le_volume
#print axioms prepareHeader
#print axioms stageHeaderCost_le_volume
#print axioms stageParamsCoreSize_le_exp_twentyfourth
#print axioms pivotReductionCert
#print axioms oddFraction_chartResidue_spec
#print axioms buildPivotStage_volume_cost
#print axioms buildPivotStage_calls_contract
#print axioms buildPivotStage_calls_smaller
#print axioms destChartRestore_task
#print axioms buildDestChartRestore_cost_bound
#print axioms buildPivotAndRestore_calls

end AdaptiveTape.InterchangePivotHeader
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
