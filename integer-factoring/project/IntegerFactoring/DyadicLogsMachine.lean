/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicRoundingMachine
import IntegerFactoring.DyadicLogs
import ToTuring.Lib.Nat2
import ToTuring.Lib.Int
import ToTuring.Lib.Unary

namespace IntegerFactoring

open Groundwork

private abbrev OddLogState := Nat × Nat × Nat

private theorem oddLogCountdownStep_polyT :
    PolyT (fun p : Nat × Nat × OddLogState => oddLogCountdownStep p.1 p.2.1 p.2.2) := by
  have input := PolyT.id' (α := Nat × Nat × OddLogState)
  have a := PolyT.fst input
  have b := PolyT.fst (PolyT.snd input)
  have state := PolyT.snd (PolyT.snd input)
  have j := PolyT.sub (PolyT.fst state) (PolyT.const 1)
  have odd := PolyT.add (PolyT.mul (PolyT.const 2) j) (PolyT.const 1)
  have numerator := PolyT.fst (PolyT.snd state)
  have denominator := PolyT.snd (PolyT.snd state)
  have left := PolyT.mul (PolyT.mul b b) denominator
  have right := PolyT.mul (PolyT.mul odd (PolyT.mul a a)) numerator
  have nextDen := PolyT.mul (PolyT.mul odd (PolyT.mul b b)) denominator
  exact (PolyT.prodMk j (PolyT.prodMk (PolyT.add left right) nextDen)).congr
    (fun p => by simp only [oddLogCountdownStep, oddLogStep, Nat.pow_two])

private abbrev OddLogInput := Nat × Nat × List Bool

private def oddLogPairBits (L : Nat) : Nat := (L + 2 + L * 2 + 1) * L

private theorem oddLogPairBits_pb : PB oddLogPairBits :=
  (((PB.id'.add (PB.const 2)).add (PB.id'.mul (PB.const 2))).add (PB.const 1)).mul PB.id'

private theorem oddLogFoldPrefix_len (p : OddLogInput) (k : Nat) :
    len ((p.2.2.take k).foldl (fun s _ => oddLogCountdownStep p.1 p.2.1 s)
      (p.2.2.length, (0, 1))) ≤ 3 * len p + 6 * oddLogPairBits (len p) + 16 := by
  let L := len p
  let taken := p.2.2.take k
  let j := p.2.2.length - taken.length
  have ht : taken.length ≤ p.2.2.length := List.length_take_le' _ _
  have hj : j + taken.length = p.2.2.length := by dsimp only [j]; omega
  rw [← hj, oddLogHorner_foldl]
  have hP : len p.1 ≤ L ∧ len p.2.1 ≤ L ∧ len p.2.2 ≤ L := by
    change len p.1 ≤ len p ∧ len p.2.1 ≤ len p ∧ len p.2.2 ≤ len p
    rw [show len p = len p.1 + (len p.2.1 + len p.2.2 + 2) + 2 by
      exact (len_pair p.1 p.2).trans (by rw [len_pair p.2.1 p.2.2])]
    omega
  have hbits (n : ℕ) (hn : len n ≤ L) : n ≤ 2 ^ L := by
    have hw : n.size ≤ L := by rw [len_nat] at hn; omega
    exact (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide) hw)
  have hm : p.2.2.length ≤ L := (length_le_len _).trans hP.2.2
  have hodd : 2 * (j + taken.length) + 1 ≤ 2 ^ (L + 2) := by
    rw [hj, pow_succ, pow_succ]
    have hb : L < 2 ^ L := Nat.lt_two_pow_self
    omega
  have hbound := oddLogHorner_bitBound p.1 p.2.1 taken.length j L (L + 2)
    (hbits _ hP.1) (hbits _ hP.2.1) hodd
  let q := oddLogHorner p.1 p.2.1 taken.length j
  have hexp : (L + 2 + L * 2 + 1) * taken.length ≤ oddLogPairBits L := Nat.mul_le_mul_left _ (ht.trans hm)
  have hsize (z : ℕ) (hz : z ≤ 2 ^ ((L + 2 + L * 2 + 1) * taken.length)) : z.size ≤ oddLogPairBits L + 1 := by
    apply Nat.size_le.mpr
    have hz' := hz.trans (Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) hexp)
    rw [pow_succ]
    have hp : 0 < 2 ^ oddLogPairBits L := Nat.two_pow_pos _
    omega
  have hn := hsize q.1 hbound.1
  have hd := hsize q.2 hbound.2
  have hjle : j ≤ L := (Nat.sub_le _ _).trans hm
  have hlength : j.size ≤ L := (Nat.size_le_size hjle).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  change len (j, q) ≤ 3 * L + 6 * oddLogPairBits L + 16
  rw [len_pair j q, len_pair q.1 q.2, len_nat j, len_nat q.1, len_nat q.2]
  omega

private abbrev OddLogTick := OddLogInput × OddLogState × Bool

private theorem oddLogTick_polyT : PolyT (fun q : OddLogTick => oddLogCountdownStep q.1.1 q.1.2.1 q.2.1) :=
  let input := PolyT.id' (α := OddLogTick)
  let context := PolyT.fst input
  (PolyT.comp oddLogCountdownStep_polyT (PolyT.prodMk (PolyT.fst context)
    (PolyT.prodMk (PolyT.fst (PolyT.snd context)) (PolyT.fst (PolyT.snd input))))).congr (fun _ => rfl)

private def oddLogFold (p : OddLogInput) : OddLogState :=
  p.2.2.foldl (fun s _ => oddLogCountdownStep p.1 p.2.1 s) (p.2.2.length, (0, 1))

private theorem oddLogSeed_polyT : PolyT (fun p : OddLogInput => (p.2.2.length, ((0 : Nat), (1 : Nat)))) :=
  PolyT.prodMk (PolyT.length (PolyT.snd (PolyT.snd (PolyT.id' (α := OddLogInput))))) (PolyT.const (0, 1))

private theorem oddLogFold_polyT : PolyT oddLogFold :=
  (PolyT.foldl (l := fun p : OddLogInput => p.2.2) (g := fun p s _ => oddLogCountdownStep p.1 p.2.1 s)
    (PolyT.snd (PolyT.snd (PolyT.id' (α := OddLogInput)))) oddLogSeed_polyT oddLogTick_polyT
    ⟨_, (((PB.const 3).mul PB.id').add ((PB.const 6).mul oddLogPairBits_pb)).add (PB.const 16),
      oddLogFoldPrefix_len⟩).congr (fun _ => rfl)

/-- Evaluate the odd series with one reverse Horner step per unary slot. -/
theorem oddLogHorner_polyT : PolyT (fun p : OddLogInput => oddLogHorner p.1 p.2.1 p.2.2.length 0) :=
  (PolyT.snd oddLogFold_polyT).congr (fun p => by
    simpa only [oddLogFold, Nat.zero_add] using congrArg Prod.snd (oddLogHorner_foldl p.1 p.2.1 0 p.2.2))

private theorem mantissaHorner_polyT :
    PolyT (fun p : OddLogInput => oddLogHorner (p.1 - p.2.1) (p.1 + p.2.1) p.2.2.length 0) := by
  have input := PolyT.id' (α := OddLogInput)
  have numerator := PolyT.fst input
  have denominator := PolyT.fst (PolyT.snd input)
  exact (PolyT.comp (f := fun q : OddLogInput => oddLogHorner q.1 q.2.1 q.2.2.length 0) oddLogHorner_polyT
    (PolyT.prodMk (PolyT.sub numerator denominator) (PolyT.prodMk (PolyT.add numerator denominator)
      (PolyT.snd (PolyT.snd input))))).congr (fun _ => rfl)

theorem logMantissa_polyT : PolyT (fun p : OddLogInput => logMantissa p.1 p.2.1 p.2.2.length) := by
  have input := PolyT.id' (α := OddLogInput)
  have numerator := PolyT.fst input
  have denominator := PolyT.fst (PolyT.snd input)
  have a := PolyT.sub numerator denominator
  have b := PolyT.add numerator denominator
  exact (PolyT.prodMk (PolyT.mul (PolyT.mul (PolyT.const 2) a) (PolyT.fst mantissaHorner_polyT))
    (PolyT.mul b (PolyT.snd mantissaHorner_polyT))).congr (fun _ => rfl)

private theorem two_pow_log2_polyT : PolyT (fun n : ℕ => 2 ^ n.log2) := by
  apply PolyT.two_pow
  refine Unary.of_le (Unary.of_length (PolyT.bits PolyT.id')) (PolyT.log2' PolyT.id') ?_
  intro n
  rw [Nat.size_eq_bits_len]
  by_cases h : n = 0
  · subst n; decide
  · exact ((Nat.log2_lt h).mpr (Nat.lt_size_self n)).le

private def normalizedMantissa (p : Nat × List Bool) : Nat × Nat :=
  logMantissa p.1 (2 ^ p.1.log2) p.2.length

private theorem normalizedMantissa_polyT : PolyT normalizedMantissa := by
  have input := PolyT.id' (α := Nat × List Bool)
  have number := PolyT.fst input
  have denom := PolyT.comp (f := fun n : Nat => 2 ^ n.log2) two_pow_log2_polyT number
  exact (PolyT.comp (f := fun p : OddLogInput => logMantissa p.1 p.2.1 p.2.2.length)
    logMantissa_polyT (PolyT.prodMk number (PolyT.prodMk denom (PolyT.snd input)))).congr (fun _ => rfl)

private abbrev LogRatioParts := Int × (Nat × Nat) × (Nat × Nat) × (Nat × Nat)

private def logRatioParts (p : OddLogInput) : LogRatioParts :=
  (Int.ofNat p.1.log2 - Int.ofNat p.2.1.log2, normalizedMantissa (p.1, p.2.2),
    normalizedMantissa (p.2.1, p.2.2), logMantissa 2 1 p.2.2.length)

private theorem logRatioParts_polyT : PolyT logRatioParts := by
  have input := PolyT.id' (α := OddLogInput)
  have numerator := PolyT.fst input
  have denominator := PolyT.fst (PolyT.snd input)
  have slots := PolyT.snd (PolyT.snd input)
  have exponent := PolyT.subZ (PolyT.natCast (PolyT.log2' numerator)) (PolyT.natCast (PolyT.log2' denominator))
  have n := PolyT.comp normalizedMantissa_polyT (PolyT.prodMk numerator slots)
  have d := PolyT.comp normalizedMantissa_polyT (PolyT.prodMk denominator slots)
  have two := PolyT.comp (f := fun q : OddLogInput => logMantissa q.1 q.2.1 q.2.2.length) logMantissa_polyT
    (PolyT.prodMk (PolyT.const 2) (PolyT.prodMk (PolyT.const 1) slots))
  exact PolyT.prodMk exponent (PolyT.prodMk n (PolyT.prodMk d two))

private def combineLogRatio (p : LogRatioParts) : Int × Nat :=
  let (k, n, d, two) := p
  (k * Int.ofNat (two.1 * n.2 * d.2) + Int.ofNat (n.1 * two.2 * d.2) -
    Int.ofNat (d.1 * two.2 * n.2), two.2 * n.2 * d.2)

private theorem combineLogRatio_polyT : PolyT combineLogRatio := by
  have input := PolyT.id' (α := LogRatioParts)
  have n := PolyT.fst (PolyT.snd input)
  have d := PolyT.fst (PolyT.snd (PolyT.snd input))
  have two := PolyT.snd (PolyT.snd (PolyT.snd input))
  have mul3 {a b c : LogRatioParts → Nat} (ha : PolyT a) (hb : PolyT b) (hc : PolyT c) :=
    PolyT.mul (PolyT.mul ha hb) hc
  have scaled := PolyT.natCast (mul3 (PolyT.fst two) (PolyT.snd n) (PolyT.snd d))
  have left := PolyT.natCast (mul3 (PolyT.fst n) (PolyT.snd two) (PolyT.snd d))
  have right := PolyT.natCast (mul3 (PolyT.fst d) (PolyT.snd two) (PolyT.snd n))
  exact (PolyT.prodMk (PolyT.subZ (PolyT.addZ (PolyT.mulZ (PolyT.fst input) scaled) left) right)
    (mul3 (PolyT.snd two) (PolyT.snd n) (PolyT.snd d))).congr (fun p => by
      rcases p with ⟨k, n, d, two⟩
      rfl)

theorem logRatio_polyT : PolyT (fun p : OddLogInput => logRatio p.1 p.2.1 p.2.2.length) :=
  (PolyT.comp combineLogRatio_polyT logRatioParts_polyT).congr (fun _ => rfl)

private abbrev LogObservationInput := Nat × Nat × List Bool × List Bool

private theorem logObservationArgs_polyT : PolyT (fun p : LogObservationInput =>
    ((logRatio p.1 p.2.1 p.2.2.1.length).1, (logRatio p.1 p.2.1 p.2.2.1.length).2, p.2.2.2)) := by
  have input := PolyT.id' (α := LogObservationInput)
  have slots := PolyT.snd (PolyT.snd input)
  have ratio := PolyT.comp (f := fun p : OddLogInput => logRatio p.1 p.2.1 p.2.2.length) logRatio_polyT
    (PolyT.prodMk (PolyT.fst input) (PolyT.prodMk (PolyT.fst (PolyT.snd input)) (PolyT.fst slots)))
  exact PolyT.prodMk (PolyT.fst ratio) (PolyT.prodMk (PolyT.snd ratio) (PolyT.snd slots))

theorem dyadicLogObservation_polyT :
    PolyT (fun p : LogObservationInput => dyadicLogObservation p.1 p.2.1 p.2.2.1.length p.2.2.2.length) :=
  (PolyT.comp (f := fun p : Int × Nat × List Bool => roundDyadic p.1 p.2.1 p.2.2.length)
    roundDyadic_polyT logObservationArgs_polyT).congr (fun _ => rfl)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
