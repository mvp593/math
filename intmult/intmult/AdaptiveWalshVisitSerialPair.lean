/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitConversion
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! Two adjacent complete conversions, `checkPX` then `checkX`, on two banks
carried below one cloned parent header.

The input is a single fork of the two header-plus-bank packets
`send (Header.wire (A p.k) p.s, p.words xCPX)` and the same header with
`xCX`.  The first conversion runs on the first field while the second
packet sits underneath it on register 0; its result is moved to register 1,
the second conversion runs on the exposed second packet (the decks shown
to `cmd0` differ only by `pile_comm`), the first result is moved back on
top of the second result, and the two results are packed into one fork.
The child-work hypothesis is on the appended actual job list
`p.jobs progCPX (p.serialChecks .checkPX) xCPX ++
p.jobs progCX (p.serialChecks .checkX) xCX`, i.e. exactly the two adjacent
blocks in the `checkPX`-then-`checkX` order of `Parent.trace`. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical Filter AdaptiveWalshVisitOverhead
open AdaptiveWalshVisitSpace
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
noncomputable section

/-- The pair of banks reached by the two adjacent serial conversions:
`checkPX` on `xCPX` (with `progCPX`), then `checkX` on `xCX` (with
`progCX`), each as the `advance` fold of its own program. -/
def serialPairOut (p : Parent) (progCPX progCX : p.Programs)
    (xCPX xCX : p.Bank) : p.Bank × p.Bank :=
  ((p.serialChecks .checkPX).foldl (p.advance progCPX) xCPX,
    (p.serialChecks .checkX).foldl (p.advance progCX) xCX)

/-- Two complete adjacent conversions under one cloned header. -/
theorem serialPair_conversion : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → p.s.w = componentBits p.k →
    2^(p.k/2) ≤ count (A p.k) p.s → count (A p.k) p.s ≤ 2^(2*p.k) →
    ∀ (progCPX progCX : p.Programs) (xCPX xCX : p.Bank) (body : Cmd) (env : Env)
      (time : Job → ℕ) (S : ℕ),
    let qs := p.jobs progCPX (p.serialChecks .checkPX) xCPX ++
      p.jobs progCX (p.serialChecks .checkX) xCX
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (.fork (send (Header.wire (A p.k) p.s, p.words xCPX))
        (send (Header.wire (A p.k) p.s, p.words xCX))) r)
      (pile 0 (.fork (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2))) r)
      (K*(p.trace.length+1)*p.volume + (qs.map time).sum)
      (b + (S + K*p.volume)) (S + K*p.volume) := by
  obtain ⟨cmd0, K0, hconv⟩ := conversion
  refine ⟨splitRoot 0 (fun _ => .pass)
      ((((cmd0.join (Code.move 0 1 2)).join cmd0).join
        (Code.move 1 0 2)).join (Code.pack 0)), 2*K0+1000, ?_⟩
  filter_upwards [hconv, eventually_poly_compactBound_le_pow_half 1 1] with k hk hpoly
  intro p hpk hw hlo hhi progCPX progCX xCPX xCX body env time S qs child r b hr
  subst k
  have hcnt : count (A p.k) p.s ≤ 2 ^ (2 * p.k) := hhi
  have hv : 1 ≤ p.volume := volume_pos p
  have hqs : qs = p.jobs progCPX (p.serialChecks .checkPX) xCPX ++
      p.jobs progCX (p.serialChecks .checkX) xCX := rfl
  -- The cloned header wire fits in one volume (eventually).
  have hwireVol : size (Header.wire (A p.k) p.s) ≤ p.volume := by
    have h := Header.scale_le_of_count (A_ge_two p.k) p.s hcnt
    simp only [Header.scale] at h
    rw [hw] at h
    have hcb : componentBits p.k = 96 * p.k + 4 := rfl
    rw [hcb] at h
    have h116 : 1176 * p.k + 69 ≤ compactBound p.k := by
      unfold compactBound; omega
    have hpoly1 : compactBound p.k + 1 ≤ 2 ^ (p.k / 2) := by simpa using hpoly
    have hvol2 : 2 ^ (p.k / 2) ≤ p.volume := by
      have hmul := Nat.le_mul_of_pos_right (count (A p.k) p.s)
        (show 0 < 384 * p.k + 24 by omega)
      unfold Parent.volume; omega
    omega
  -- Sizes of the packets and of the converted banks.
  have inPXcount : (send (Header.wire (A p.k) p.s, p.words xCPX)).count ≤ 3 * p.volume := by
    have hb := p.words_le xCPX
    have e : (send (Header.wire (A p.k) p.s, p.words xCPX)).count =
        size (Header.wire (A p.k) p.s) + size (p.words xCPX) + 1 := size_prod _
    omega
  have inCXcount : (send (Header.wire (A p.k) p.s, p.words xCX)).count ≤ 3 * p.volume := by
    have hb := p.words_le xCX
    have e : (send (Header.wire (A p.k) p.s, p.words xCX)).count =
        size (Header.wire (A p.k) p.s) + size (p.words xCX) + 1 := size_prod _
    omega
  have outPXcount : (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count ≤
      p.volume + 1 := by
    have hb := p.words_le (serialPairOut p progCPX progCX xCPX xCX).1
    have e : (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count =
        size (p.words (serialPairOut p progCPX progCX xCPX xCX).1) := rfl
    omega
  have outCXcount : (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)).count ≤
      p.volume + 1 := by
    have hb := p.words_le (serialPairOut p progCPX progCX xCPX xCX).2
    have e : (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)).count =
        size (p.words (serialPairOut p progCPX progCX xCPX xCX).2) := rfl
    omega
  have h42PX : 42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count ≤
      84 * p.volume := by
    calc 42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count
        ≤ 42 * (p.volume + 1) := Nat.mul_le_mul_left 42 outPXcount
      _ ≤ 84 * p.volume := by omega
  -- Two exposed packets on register 0 fit below the target cap.
  have pile2 : ∀ (x y : Tree), x.count ≤ p.volume + 1 → y.count ≤ p.volume + 1 →
      DeckCap (b + (p.volume + 1) + (p.volume + 1) + 1) (pile 0 (.fork x y) r) := by
    intro x y hx hy
    have h1 := (hr.pile 0 y).pile 0 x
    have h2 := h1.coverFork
    refine h2.mono ?_
    omega
  have pile2in : DeckCap (b + (S + (2*K0+1000) * p.volume))
      (pile 0 (.fork (send (Header.wire (A p.k) p.s, p.words xCPX))
        (send (Header.wire (A p.k) p.s, p.words xCX))) r) := by
    have h1 : DeckCap (b + (send (Header.wire (A p.k) p.s, p.words xCX)).count +
        (send (Header.wire (A p.k) p.s, p.words xCPX)).count + 1)
        (pile 0 (.fork (send (Header.wire (A p.k) p.s, p.words xCPX))
          (send (Header.wire (A p.k) p.s, p.words xCX))) r) :=
      ((hr.pile 0 _).pile 0 _).coverFork
    refine h1.mono ?_
    have h2 : (2*K0+1000) * p.volume ≥ 7 * p.volume :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  -- Child permits on the two adjacent blocks.
  have childPX : ∀ j ∈ p.jobs progCPX (p.serialChecks .checkPX) xCPX,
      ∀ r b, DeckCap b r → BoundedFits (body :: env) body
        (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S :=
    fun j hj => child j (by rw [hqs]; exact List.mem_append_left _ hj)
  have childCX : ∀ j ∈ p.jobs progCX (p.serialChecks .checkX) xCX,
      ∀ r b, DeckCap b r → BoundedFits (body :: env) body
        (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S :=
    fun j hj => child j (by rw [hqs]; exact List.mem_append_right _ hj)
  -- The two complete conversions, with the other packet parked below.
  have convPX0 := hk p rfl hw hlo hhi .checkPX progCPX xCPX body env time S childPX
    (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r) (b + 3 * p.volume)
    ((hr.pile 0 _).mono (by omega))
  have convCX0 := hk p rfl hw hlo hhi .checkX progCX xCX body env time S childCX
    (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)) r) (b + 3 * p.volume)
    ((hr.pile 1 _).mono (by omega))
  simp only [show (p.serialChecks .checkPX).foldl (p.advance progCPX) xCPX =
      (serialPairOut p progCPX progCX xCPX xCX).1 from rfl] at convPX0
  simp only [show (p.serialChecks .checkX).foldl (p.advance progCX) xCX =
      (serialPairOut p progCPX progCX xCPX xCX).2 from rfl] at convCX0
  obtain ⟨nPX, hnPX, runPX⟩ := convPX0
  obtain ⟨nCX, hnCX, runCX⟩ := convCX0
  have finPX : DeckCap (b + 3 * p.volume + (S + K0 * p.volume))
      (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r)) :=
    fun j => runPX.finish j
  have finCX : DeckCap (b + 3 * p.volume + (S + K0 * p.volume))
      (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)) r)) := by
    rw [← pile_comm 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)) r 1
      (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
      (show (0:ℕ) ≠ 1 by decide)]
    exact fun j => runCX.finish j
  -- Numeric comparisons between intermediate and target bounds.
  have hcapConv : b + 3 * p.volume + (S + K0 * p.volume) ≤
      b + (S + (2*K0+1000) * p.volume) := by
    have h1 : K0 * p.volume ≤ (2*K0+1000) * p.volume :=
      Nat.mul_le_mul_right _ (by omega)
    have e : (2*K0+1000) * p.volume = K0 * p.volume + (K0+1000) * p.volume := by ring
    have h3 : (K0+1000) * p.volume ≥ 3 * p.volume := Nat.mul_le_mul_right _ (by omega)
    omega
  have hroomMove : ∀ c : ℕ, c ≤ p.volume + 1 →
      b + 3 * p.volume + (S + K0 * p.volume) + 42 * c ≤
        b + (S + (2*K0+1000) * p.volume) := by
    intro c hc
    have h1 : 42 * c ≤ 84 * p.volume := by
      calc 42 * c ≤ 42 * (p.volume + 1) := Nat.mul_le_mul_left 42 hc
        _ ≤ 84 * p.volume := by omega
    have e : (K0 + 87) * p.volume = K0 * p.volume + 87 * p.volume := by ring
    have h2 : (K0 + 87) * p.volume ≤ (2*K0+1000) * p.volume :=
      Nat.mul_le_mul_right _ (by omega)
    have e2 : (2*K0+1000) * p.volume = (K0+87) * p.volume +
        (K0+913) * p.volume := by ring
    have h4 : (K0+87) * p.volume ≥ K0 * p.volume + 87 * p.volume := by rw [e]
    omega
  have hdepth : ∀ n m : ℕ, n < m → S + n * p.volume + 1 ≤ S + m * p.volume := by
    intro n m hnm
    have h1 : n * p.volume ≤ m * p.volume := Nat.mul_le_mul_right _ hnm.le
    have h2 : m * p.volume ≥ n * p.volume + p.volume := by
      calc n * p.volume + p.volume = (n + 1) * p.volume := by ring
        _ ≤ m * p.volume := Nat.mul_le_mul_right _ (by omega)
    omega
  -- First conversion, raised cap and graded depth.
  have convPX : BoundedFits (body :: env) cmd0
      (pile 0 (send (Header.wire (A p.k) p.s, p.words xCPX))
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r))
      (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r))
      (K0 * ((p.serialChecks .checkPX).length+1) * p.volume +
        ((p.jobs progCPX (p.serialChecks .checkPX) xCPX).map time).sum)
      (b + (S + (2*K0+1000) * p.volume)) (S + (K0+100) * p.volume) :=
    BoundedFits.mono (⟨nPX, hnPX, runPX⟩ :
      BoundedFits (body :: env) cmd0
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCPX))
          (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
          (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r))
        _ (b + 3 * p.volume + (S + K0 * p.volume)) (S + K0 * p.volume))
      le_rfl hcapConv
      (by
        have e : (K0+100) * p.volume = K0 * p.volume + 100 * p.volume := by ring
        omega)
  -- Move the first result to register 1.
  have move1 : BoundedFits (body :: env) (Code.move 0 1 2)
      (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r))
      (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r))
      (42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count)
      (b + (S + (2*K0+1000) * p.volume)) (S + (K0+200) * p.volume) :=
    BoundedFits.move (by decide) (by decide) _ _ _ finPX (hroomMove _ outPXcount)
      (by calc 42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count
            ≤ 84 * p.volume := h42PX
          _ ≤ (K0+200) * p.volume := Nat.mul_le_mul_right _ (by omega)
          _ ≤ S + (K0+200) * p.volume := Nat.le_add_left ..)
  rw [← pile_comm 0 (send (Header.wire (A p.k) p.s, p.words xCX)) r 1
    (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
    (show (0:ℕ) ≠ 1 by decide)] at move1
  -- Second conversion, raised cap and graded depth.
  have convCX : BoundedFits (body :: env) cmd0
      (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX))
        (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)) r))
      (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)) r))
      (K0 * ((p.serialChecks .checkX).length+1) * p.volume +
        ((p.jobs progCX (p.serialChecks .checkX) xCX).map time).sum)
      (b + (S + (2*K0+1000) * p.volume)) (S + (K0+300) * p.volume) := by
    have h : BoundedFits (body :: env) cmd0
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX))
          (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)) r))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2))
          (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)) r))
        _ (b + (S + (2*K0+1000) * p.volume)) (S + (K0+300) * p.volume) :=
      BoundedFits.mono (⟨nCX, hnCX, runCX⟩ :
      BoundedFits (body :: env) cmd0
        (pile 0 (send (Header.wire (A p.k) p.s, p.words xCX))
          (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)) r))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2))
          (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)) r))
        _ (b + 3 * p.volume + (S + K0 * p.volume)) (S + K0 * p.volume))
      le_rfl hcapConv (by
        have e : (K0+300) * p.volume = K0 * p.volume + 300 * p.volume := by ring
        omega)
    rw [pile_comm 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)) r 1
      (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
      (show (0:ℕ) ≠ 1 by decide)] at h
    exact h
  -- Move the first result back on top of the second.
  have move2 : BoundedFits (body :: env) (Code.move 1 0 2)
      (pile 1 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)) r))
      (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)) r))
      (42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count)
      (b + (S + (2*K0+1000) * p.volume)) (S + (K0+400) * p.volume) :=
    BoundedFits.move (by decide) (by decide) _ _ _ finCX (hroomMove _ outPXcount)
      (by calc 42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count
            ≤ 84 * p.volume := h42PX
          _ ≤ (K0+400) * p.volume := Nat.mul_le_mul_right _ (by omega)
          _ ≤ S + (K0+400) * p.volume := Nat.le_add_left ..)
  -- Pack the two results into one fork.
  have pack2 : BoundedFits (body :: env) (Code.pack 0)
      (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (pile 0 (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2)) r))
      (pile 0 (.fork (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
        (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2))) r)
      1 (b + (S + (2*K0+1000) * p.volume)) (S + (K0+500) * p.volume) :=
    BoundedFits.pack _ _ r 0 (body :: env) (depth := S + (K0+500) * p.volume)
      (((pile2 _ _ outPXcount outCXcount).mono (by
        have h2 : (2*K0+1000) * p.volume ≥ 7 * p.volume :=
          Nat.mul_le_mul_right _ (by omega)
        omega)) :
        DeckCap (b + (S + (2*K0+1000) * p.volume))
          (pile 0 (.fork (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1))
            (send (p.words (serialPairOut p progCPX progCX xCPX xCX).2))) r))
  -- Join the five segments, then split the initial fork.
  have joined := ((((convPX.join move1 (hdepth _ _ (by omega))).join convCX
    (hdepth _ _ (by omega))).join move2 (hdepth _ _ (by omega))).join pack2
    (hdepth _ _ (by omega)))
  have hposdepth : 1 ≤ S + (K0+500) * p.volume := by
    have e : (K0+500) * p.volume ≥ 500 * p.volume :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  have paired := BoundedFits.pair (c := fun _ => .pass) joined pile2in hposdepth
  -- Time: two conversion bounds, two moves, joins and the pair split.
  have hsum : (qs.map time).sum =
      ((p.jobs progCPX (p.serialChecks .checkPX) xCPX).map time).sum +
      ((p.jobs progCX (p.serialChecks .checkX) xCX).map time).sum := by
    rw [hqs, List.map_append, List.sum_append]
  have hlenPX := p.serial_length_le .checkPX
  have hlenCX := p.serial_length_le .checkX
  have htimePX : K0 * ((p.serialChecks .checkPX).length+1) * p.volume ≤
      K0 * (p.trace.length+1) * p.volume :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K0 (by omega))
  have htimeCX : K0 * ((p.serialChecks .checkX).length+1) * p.volume ≤
      K0 * (p.trace.length+1) * p.volume :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left K0 (by omega))
  have hbig : (2*K0) * (p.trace.length+1) * p.volume + 1000 * p.volume ≤
      (2*K0+1000) * (p.trace.length+1) * p.volume := by
    have e : (2*K0+1000) * (p.trace.length+1) * p.volume =
        (2*K0) * (p.trace.length+1) * p.volume + 1000 * p.volume +
          1000 * p.trace.length * p.volume := by ring
    omega
  refine paired.mono ?_ le_rfl ?_
  · have e1 : (2*K0+1000) * (p.trace.length+1) * p.volume =
        2 * (K0 * (p.trace.length+1) * p.volume) + 1000 * (p.trace.length+1) * p.volume := by ring
    have e3 : (2 * K0 * (p.trace.length+1)) * p.volume =
        2 * ((K0 * (p.trace.length+1)) * p.volume) := by ring
    have e4 : ((p.jobs progCPX (p.serialChecks .checkPX) xCPX).map time).sum +
        ((p.jobs progCX (p.serialChecks .checkX) xCX).map time).sum = (qs.map time).sum := hsum.symm
    have e5 : K0 * ((p.serialChecks .checkPX).length+1) * p.volume +
        K0 * ((p.serialChecks .checkX).length+1) * p.volume ≤
        2 * (K0 * (p.trace.length+1) * p.volume) := by
      have h1 := Nat.add_le_add htimePX htimeCX
      omega
    have e11 : 1000 * (p.trace.length+1) * p.volume ≥ 168 * p.volume + 20 := by
      have h1 : 1000 * (p.trace.length+1) * p.volume =
          1000 * p.volume + (1000 * p.trace.length) * p.volume := by ring
      have h2 : 1000 * p.volume ≥ 168 * p.volume + 20 := by
        have h3 : 832 * p.volume ≥ 20 := by omega
        have h4 : 1000 * p.volume = 168 * p.volume + 832 * p.volume := by ring
        omega
      omega
    have h2 : 42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count +
        42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count ≤
        168 * p.volume := by
      calc 42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count +
            42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count
          = 2 * (42 * (send (p.words (serialPairOut p progCPX progCX xCPX xCX).1)).count) := by ring
        _ ≤ 2 * (84 * p.volume) := Nat.mul_le_mul_left 2 h42PX
        _ = 168 * p.volume := by ring
    have e9 : (2*K0+1000) * (p.trace.length+1) * p.volume =
        2 * (K0 * (p.trace.length+1) * p.volume) + 1000 * (p.trace.length+1) * p.volume := by ring
    omega
  · have e : (2*K0+1000) * p.volume = (K0+500) * p.volume +
        (K0+500) * p.volume := by ring
    omega

#print axioms serialPair_conversion
end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
