/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateConstruction
import IntegerFactoring.ModularArithmeticMachine
import IntegerFactoring.PolynomialValuesMachine
import IntegerFactoring.DyadicRoundingMachine
import ToTuring.Lib.Int
import ToTuring.Lib.List2

namespace IntegerFactoring

open Groundwork

private theorem bezoutStep_polyT : PolyT bezoutStep := by
  have input := PolyT.id' (α := BezoutState)
  have number := PolyT.fst input
  have previous := PolyT.fst (PolyT.snd input)
  have current := PolyT.snd (PolyT.snd input)
  have divisor := PolyT.snd number
  have quotient := PolyT.natCast (PolyT.div (PolyT.fst number) divisor)
  have hl := PolyT.subZ (PolyT.fst previous) (PolyT.mulZ quotient (PolyT.fst current))
  have hr := PolyT.subZ (PolyT.snd previous) (PolyT.mulZ quotient (PolyT.snd current))
  have advance := PolyT.prodMk (PolyT.comp euclidStep_polyT number)
    (PolyT.prodMk current (PolyT.prodMk hl hr))
  exact PolyT.ite' (PolyT.decide_eq divisor (PolyT.const 0)) input advance

private abbrev BezoutInput := Nat × Nat × List Bool

private def bezoutBits (L : Nat) : Nat := (L + 1) * (2 * L)

private theorem bezoutBits_pb : PB bezoutBits :=
  (PB.id'.add (PB.const 1)).mul ((PB.const 2).mul PB.id')

private theorem bezoutPrefix_len (p : BezoutInput) (k : Nat) :
    len (bezoutFold (p.2.2.take k) ((p.1, p.2.1), (1, 0), (0, 1))) ≤
      6 * len p + 12 * bezoutBits (len p) + 52 := by
  let L := len p
  let slots := p.2.2.take k
  let seed : BezoutState := ((p.1, p.2.1), (1, 0), (0, 1))
  let out := bezoutFold slots seed
  have hin : len p.1 ≤ L ∧ len p.2.1 ≤ L ∧ len p.2.2 ≤ L := by
    change len p.1 ≤ len p ∧ len p.2.1 ≤ len p ∧ len p.2.2 ≤ len p
    rw [show len p = len p.1 + (len p.2.1 + len p.2.2 + 2) + 2 by
      exact (len_pair p.1 p.2).trans (by rw [len_pair p.2.1 p.2.2])]
    omega
  have hpow (a : Nat) (ha : len a ≤ L) : a ≤ 2 ^ L := by
    rw [len_nat] at ha
    exact (Nat.lt_size_self a).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hzero : (0 : Int).natAbs ≤ 1 := by decide
  have hone : (1 : Int).natAbs ≤ 1 := by decide
  have hs : BezoutBound (2 ^ L) 1 seed :=
    ⟨hpow _ hin.1, hpow _ hin.2.1, hone, hzero, hzero, hone⟩
  have hcount : slots.length ≤ L := (List.length_take_le' _ _).trans ((length_le_len _).trans hin.2.2)
  have hB : ((2 ^ L + 1) ^ (2 * slots.length)) * 1 ≤ 2 ^ bezoutBits L := by
    have hbase : 2 ^ L + 1 ≤ 2 ^ (L + 1) := by
      rw [Nat.pow_succ]
      have hpos := Nat.two_pow_pos L
      omega
    rw [Nat.mul_one, bezoutBits, Nat.pow_mul 2 (L + 1) (2 * L)]
    exact (Nat.pow_le_pow_left hbase _).trans
      (Nat.pow_le_pow_right (Nat.two_pow_pos _) (Nat.mul_le_mul_left 2 hcount))
  have hr (a : Nat) (ha : a ≤ 2 ^ L) : len a ≤ 3 * L + 5 := by
    have hs := Nat.size_le_size ha
    rw [Nat.size_pow] at hs
    rw [len_nat]
    omega
  have hc (a : Int) (ha : a.natAbs ≤ ((2 ^ L + 1) ^ (2 * slots.length)) * 1) :
      len a ≤ 3 * bezoutBits L + 8 := by
    have hs := Nat.size_le_size (ha.trans hB)
    rw [Nat.size_pow] at hs
    rw [len_int]
    omega
  obtain ⟨ha, hb, h₀, h₁, h₂, h₃⟩ := bezoutFold_bound slots hs
  have e₀ := hr out.1.1 ha
  have e₁ := hr out.1.2 hb
  have e₂ := hc out.2.1.1 h₀
  have e₃ := hc out.2.1.2 h₁
  have e₄ := hc out.2.2.1 h₂
  have e₅ := hc out.2.2.2 h₃
  change len ((out.1.1, out.1.2), (out.2.1.1, out.2.1.2), (out.2.2.1, out.2.2.2)) ≤
    6 * L + 12 * bezoutBits L + 52
  simp only [len_pair]
  omega

private theorem bezoutSeed_polyT :
    PolyT (fun p : BezoutInput => (((p.1, p.2.1), (1, 0), (0, 1)) : BezoutState)) :=
  let hp := PolyT.id' (α := BezoutInput)
  PolyT.prodMk (PolyT.prodMk (PolyT.fst hp) (PolyT.fst (PolyT.snd hp))) (PolyT.const ((1, 0), (0, 1)))

private abbrev BezoutTick := BezoutInput × BezoutState × Bool

private theorem bezoutRound_polyT : PolyT (fun q : BezoutTick => bezoutStep (bezoutStep q.2.1)) :=
  let state := PolyT.fst (PolyT.snd (PolyT.id' (α := BezoutTick)))
  (PolyT.comp bezoutStep_polyT (PolyT.comp bezoutStep_polyT state)).congr (fun _ => rfl)

private theorem bezoutFold_polyT :
    PolyT (fun p : BezoutInput => bezoutFold p.2.2 ((p.1, p.2.1), (1, 0), (0, 1))) :=
  (PolyT.foldl (l := fun p : BezoutInput => p.2.2) (g := fun _ state _ => bezoutStep (bezoutStep state))
    (PolyT.snd (PolyT.snd (PolyT.id' (α := BezoutInput)))) bezoutSeed_polyT bezoutRound_polyT
    ⟨_, ((((PB.const 6).mul PB.id').add ((PB.const 12).mul bezoutBits_pb)).add (PB.const 52)),
      bezoutPrefix_len⟩).congr (fun _ => rfl)

/-- Polynomial-time extended Euclid with the same unary schedule used by
the correctness proof. -/
theorem binaryBezout_polyT : PolyT (fun p : BezoutInput => binaryBezout p.1 p.2.1 p.2.2) :=
  (PolyT.fst (PolyT.snd bezoutFold_polyT)).congr (fun _ => rfl)

private abbrev CorrectionInput := Nat × Nat × Nat × List Int

private theorem len_int_list_bound (xs : List Int) (B : Nat) (h : ∀ x ∈ xs, len x ≤ B) :
    len xs ≤ xs.length * (B + 2) + 2 := by
  induction xs with
  | nil => simp [len_nil]
  | cons x xs ih =>
    have hx := h x (List.mem_cons.mpr (Or.inl rfl))
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    rw [len_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem correctLowPrefix_len (p : CorrectionInput) (k : Nat) :
    len (((p.2.2.2.take k).foldl (correctLowStep p.1 p.2.1) (p.2.2.1, []))) ≤
      len p + len p * (6 * len p + 13) + 4 := by
  let L := len p
  let pre := p.2.2.2.take k
  let out := pre.foldl (correctLowStep p.1 p.2.1) (p.2.2.1, [])
  have hin : len p.2.1 ≤ L ∧ len p.2.2.1 ≤ L ∧ len p.2.2.2 ≤ L := by
    change len p.2.1 ≤ len p ∧ len p.2.2.1 ≤ len p ∧ len p.2.2.2 ≤ len p
    rw [show len p = len p.1 + (len p.2.1 + (len p.2.2.1 + len p.2.2.2 + 2) + 2) + 2 by
      exact (len_pair p.1 p.2).trans (by rw [len_pair p.2.1 p.2.2, len_pair p.2.2.1 p.2.2.2])]
    omega
  have powLen (a : Nat) (ha : len a ≤ L) : a ≤ 2 ^ L := by
    rw [len_nat] at ha
    exact (Nat.lt_size_self a).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hlen : pre.length ≤ L := (List.length_take_le' _ _).trans ((length_le_len _).trans hin.2.2)
  have hbase : 2 ^ L ≤ 2 ^ (L + L) := Nat.pow_le_pow_right (by decide) (by omega)
  have hbig : 2 ^ L + p.2.1 * 2 ^ L ≤ 2 ^ (L + L + 1) := by
    rw [Nat.pow_succ, Nat.mul_two]
    have hp := Nat.mul_le_mul_right (2 ^ L) (powLen _ hin.1)
    rw [← Nat.pow_add] at hp
    exact Nat.add_le_add hbase hp
  have hcoeff (a : Int) (ha : a ∈ pre) : a.natAbs ≤ 2 ^ L := by
    have hlen := (len_le_of_mem (List.mem_of_mem_take ha)).trans hin.2.2
    rw [len_int] at hlen
    exact (Nat.lt_size_self a.natAbs).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hrev : out.2 = (correctLowCoefficients p.1 p.2.1 p.2.2.1 pre).reverse := by
    simpa only [List.append_nil] using correctLowStep_foldl p.1 p.2.1 p.2.2.1 pre []
  have hwidth (a : Int) (ha : a ∈ out.2) : len a ≤ 6 * L + 11 := by
    rw [hrev, List.mem_reverse] at ha
    have hb := correctLowCoefficients_height p.1 p.2.1 p.2.2.1 (2 ^ L) (2 ^ L) pre
      (powLen _ hin.2.1) hcoeff a ha
    have hs := Nat.size_le_size (hb.trans hbig)
    rw [Nat.size_pow] at hs
    rw [len_int]
    omega
  have hs := len_int_list_bound out.2 (6 * L + 11) hwidth
  rw [show 6 * L + 11 + 2 = 6 * L + 13 by omega] at hs
  have hn : out.2.length ≤ L := by
    rw [hrev, List.length_reverse, correctLowCoefficients_length]
    exact hlen
  have hm := Nat.mul_le_mul_right (6 * L + 13) hn
  have ht : len out.1 ≤ L :=
    (len_nat_mono (correctLowStep_foldl_remainder_le p.1 p.2.1 p.2.2.1 pre [])).trans hin.2.1
  change len out ≤ L + L * (6 * L + 13) + 4
  rw [show len out = len out.1 + len out.2 + 2 from len_pair out.1 out.2]
  omega

theorem correctLowCoefficients_polyT : PolyT (fun p : CorrectionInput =>
    correctLowCoefficients p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let Q := CorrectionInput × (Nat × List Int) × Int
  have hq := PolyT.id' (α := Q)
  have args := PolyT.fst hq
  have base := PolyT.fst args
  have modulus := PolyT.fst (PolyT.snd args)
  have state := PolyT.fst (PolyT.snd hq)
  have coeff := PolyT.snd (PolyT.snd hq)
  have hstep : PolyT (fun q : Q => correctLowStep q.1.1 q.1.2.1 q.2.1 q.2.2) :=
    PolyT.prodMk (PolyT.div (PolyT.fst state) base)
      (PolyT.cons' (PolyT.subZ coeff (PolyT.mulZ (PolyT.natCast modulus)
        (PolyT.natCast (PolyT.mod (PolyT.fst state) base)))) (PolyT.snd state))
  have hp := PolyT.id' (α := CorrectionInput)
  have hrest := PolyT.snd (PolyT.snd hp)
  have hfold := PolyT.foldl (l := fun p : CorrectionInput => p.2.2.2)
    (a := fun p => (p.2.2.1, ([] : List Int))) (g := fun p => correctLowStep p.1 p.2.1)
    (PolyT.snd hrest) (PolyT.prodMk (PolyT.fst hrest) (PolyT.const [])) hstep
    ⟨_, ((PB.id'.add (PB.id'.mul (((PB.const 6).mul PB.id').add (PB.const 13)))).add (PB.const 4)),
      correctLowPrefix_len⟩
  exact (PolyT.reverse (PolyT.snd hfold)).congr (fun p => by simp [correctLowStep_foldl])

private abbrev PolynomialCorrectionInput := Nat × Nat × Nat × Nat × List Bool × List Int

private def correctionLeading (p : PolynomialCorrectionInput) : List Int := [Int.ofNat p.2.2.2.1]

private theorem correctionLeading_polyT : PolyT correctionLeading :=
  let input := PolyT.id' (α := PolynomialCorrectionInput)
  let leading := PolyT.fst (PolyT.snd (PolyT.snd (PolyT.snd input)))
  PolyT.cons' (PolyT.natCast leading) (PolyT.const [])

private def correctionValue (p : PolynomialCorrectionInput) : Int :=
  polynomialValue (Int.ofNat p.2.1) (p.2.2.2.2.2 ++ correctionLeading p)

private theorem correctionValue_polyT : PolyT correctionValue := by
  have input := PolyT.id' (α := PolynomialCorrectionInput)
  have base := PolyT.fst (PolyT.snd input)
  have low := PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd input))))
  exact (PolyT.comp polynomialValue_polyT
    (PolyT.prodMk (PolyT.natCast base) (PolyT.append low correctionLeading_polyT))).congr (fun _ => rfl)

private def correctionRemainder (p : PolynomialCorrectionInput) : Nat :=
  (((binaryBezout p.2.2.1 p.1 p.2.2.2.2.1).1 * correctionValue p) % Int.ofNat p.1).toNat

private theorem correctionRemainder_polyT : PolyT correctionRemainder := by
  have input := PolyT.id' (α := PolynomialCorrectionInput)
  have modulus := PolyT.fst input
  have data := PolyT.snd (PolyT.snd input)
  have slots := PolyT.fst (PolyT.snd (PolyT.snd data))
  have coefficient := PolyT.fst (PolyT.comp binaryBezout_polyT
    (PolyT.prodMk (PolyT.fst data) (PolyT.prodMk modulus slots)))
  exact (PolyT.comp signedRemainderToNat_polyT (PolyT.prodMk
    (PolyT.mulZ coefficient correctionValue_polyT) modulus)).congr (fun _ => rfl)

private theorem correctionInput_polyT : PolyT (fun p : PolynomialCorrectionInput =>
    (p.2.1, p.2.2.1, correctionRemainder p, p.2.2.2.2.2)) := by
  have input := PolyT.id' (α := PolynomialCorrectionInput)
  have data := PolyT.snd (PolyT.snd input)
  have low := PolyT.snd (PolyT.snd (PolyT.snd data))
  exact PolyT.prodMk (PolyT.fst (PolyT.snd input))
    (PolyT.prodMk (PolyT.fst data) (PolyT.prodMk correctionRemainder_polyT low))

theorem correctedCandidatePolynomial_polyT : PolyT (fun p : PolynomialCorrectionInput =>
    correctedCandidatePolynomial p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) :=
  (PolyT.append (PolyT.comp correctLowCoefficients_polyT correctionInput_polyT)
    correctionLeading_polyT).congr (fun _ => rfl)

private abbrev PerturbInput := Nat × Nat × Nat × Nat × List Int

theorem perturbCandidatePolynomial_polyT : PolyT (fun p : PerturbInput =>
    perturbCandidatePolynomial p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let update := fun p : PerturbInput =>
    let xs := p.2.2.2.2
    let a := xs[0]?.getD 0
    let b := xs[1]?.getD 0
    let c := xs[2]?.getD 0
    let step : Int := p.1
    let base : Int := p.2.1
    let u : Int := p.2.2.1
    let v : Int := p.2.2.2.1
    if 3 ≤ xs.length then
      (a - step * base * u) :: (b + step * (u - base * v)) :: (c + step * v) :: xs.drop 3
    else xs
  have h : PolyT update := by unfold update; fun_prop
  exact h.congr (fun p => by
    obtain ⟨step, base, u, v, xs⟩ := p
    rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩ <;>
      simp [update, perturbCandidatePolynomial])

private abbrev CandidatePairInput := Nat × Nat × Nat × Nat × List Bool × List Int × List Int × Perturbation

theorem correctedCandidatePair_polyT : PolyT (fun p : CandidatePairInput =>
    correctedCandidatePair p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
      p.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2) := by
  let P := CandidatePairInput
  have input := PolyT.id' (α := P)
  have remainder := PolyT.snd input
  have base := PolyT.fst remainder
  have data := PolyT.snd remainder
  have step := PolyT.fst data
  have leading := PolyT.fst (PolyT.snd data)
  have inputs := PolyT.snd (PolyT.snd data)
  have slots := PolyT.fst inputs
  have left := PolyT.fst (PolyT.snd inputs)
  have right := PolyT.fst (PolyT.snd (PolyT.snd inputs))
  have perturbation := PolyT.snd (PolyT.snd (PolyT.snd inputs))
  have correct {low : P → List Int} (h : PolyT low) :=
    PolyT.comp correctedCandidatePolynomial_polyT
      (PolyT.prodMk (PolyT.fst input) (PolyT.prodMk base (PolyT.prodMk step
        (PolyT.prodMk leading (PolyT.prodMk slots h)))))
  have perturb {uv : P → Nat × Nat} {coeffs : P → List Int} (huv : PolyT uv) (hc : PolyT coeffs) :=
    PolyT.comp perturbCandidatePolynomial_polyT (PolyT.prodMk step (PolyT.prodMk base
      (PolyT.prodMk (PolyT.fst huv) (PolyT.prodMk (PolyT.snd huv) hc))))
  exact (PolyT.prodMk (perturb (PolyT.fst perturbation) (correct left))
    (perturb (PolyT.snd perturbation) (correct right))).congr (fun _ => rfl)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
