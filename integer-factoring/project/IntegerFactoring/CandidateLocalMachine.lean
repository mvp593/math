/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.CandidateLocalCoefficients
import IntegerFactoring.CandidateEnumerationMachine
import IntegerFactoring.FactoringParametersMachine
import IntegerFactoring.PreliminaryCoefficientsMachine
import IntegerFactoring.PresieveMachine

namespace IntegerFactoring

open Groundwork

set_option maxHeartbeats 8000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

private theorem binaryCoefficient_polyT : PolyT (fun p : Nat × Nat => binaryCoefficient p.1 p.2) :=
  testBitToNat_polyT

attribute [local irreducible] binaryCoefficient cappedRange

private theorem binaryProductCoefficient_polyT :
    PolyT (fun p : Nat × Nat × List Unit => binaryProductCoefficient p.1 p.2.1 p.2.2.length) := by
  let P := Nat × Nat × List Unit
  let g (p : P) (j acc : Nat) :=
    binaryCoefficient p.1 j * binaryCoefficient p.2.1 (p.2.2.length - j) + acc
  have hr : PolyT (fun p : P => List.range (p.2.2.length + 1)) :=
    PolyT.range ((Unary.of_length (by fun_prop)).add (Unary.const 1))
  have hg : PolyT (fun q : P × Nat × Nat => g q.1 q.2.1 q.2.2) := by
    have hleft : PolyT (fun q : P × Nat × Nat => binaryCoefficient q.1.1 q.2.1) :=
      PolyT.comp (f := fun p : Nat × Nat => binaryCoefficient p.1 p.2) binaryCoefficient_polyT
        (show PolyT (fun q : P × Nat × Nat => (q.1.1, q.2.1)) by dsimp only [P]; fun_prop)
    have hright : PolyT (fun q : P × Nat × Nat =>
        binaryCoefficient q.1.2.1 (q.1.2.2.length - q.2.1)) :=
      PolyT.comp (f := fun p : Nat × Nat => binaryCoefficient p.1 p.2) binaryCoefficient_polyT
        (show PolyT (fun q : P × Nat × Nat => (q.1.2.1, q.1.2.2.length - q.2.1)) by
          dsimp only [P]; fun_prop)
    exact PolyT.add (PolyT.mul hleft hright) (by fun_prop)
  have hf : PolyT (fun p : P => (List.range (p.2.2.length + 1)).foldr (g p) 0) := by
    refine PolyT.foldr_add (g := g) hr (PolyT.const 0) hg ⟨_, PB.const 3, ?_⟩
    intro p acc j _
    have hbit (x i : Nat) : binaryCoefficient x i ≤ 1 := by
      simpa only [binaryCoefficient] using Bool.toNat_le (x.testBit i)
    have hstep : g p j acc ≤ acc + 1 := by
      have hprod := Nat.mul_le_mul (hbit p.1 j) (hbit p.2.1 (p.2.2.length - j))
      unfold g
      omega
    have hlen := len_nat_mono hstep
    simp only [len_nat] at hlen ⊢
    have hs : (acc + 1).size ≤ acc.size + 1 := by
      apply Nat.size_le.mpr
      rw [Nat.pow_succ, Nat.mul_two]
      have h := Nat.lt_size_self acc
      have hp := Nat.two_pow_pos acc.size
      omega
    omega
  exact PolyT.mod hf (PolyT.const 2)

attribute [local irreducible] binaryProductCoefficient

private def cappedBinaryFactorCandidates (fuel degree : List Unit) : List (Nat × Nat × Nat) :=
  (List.range' 1 (degree.length - 1)).flatMap fun k =>
    (cartesian (cappedRange fuel (2 ^ (degree.take k).length))
      (cappedRange fuel (2 ^ (degree.length - k)))).map fun p => (k, p.1, p.2)

private theorem cappedBinaryFactorCandidates_eq {fuel degree : List Unit}
    (hf : 2 ^ degree.length ≤ fuel.length) :
    cappedBinaryFactorCandidates fuel degree = binaryFactorCandidates degree.length := by
  unfold cappedBinaryFactorCandidates binaryFactorCandidates
  apply List.flatMap_congr
  intro k hk
  have hd : k ≤ degree.length := by have := (List.mem_range'_1.mp hk).2; omega
  have hdk : degree.length - k ≤ degree.length := Nat.sub_le ..
  have hleft := (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hd).trans hf
  have hright := (Nat.pow_le_pow_right (by decide : 0 < (2 : Nat)) hdk).trans hf
  simp only [List.length_take, Nat.min_eq_left hd, cappedRange_eq hleft, cappedRange_eq hright]

private theorem cappedBinaryFactorCandidates_polyT :
    PolyT (fun p : List Unit × List Unit => cappedBinaryFactorCandidates p.1 p.2) := by
  let P := List Unit × List Unit
  let Q := P × Nat
  have hd : Unary (fun p : P => p.2.length) := Unary.of_length (by fun_prop)
  have hsplit : Unary (fun p : P => p.2.length - 1) :=
    Unary.of_le hd (PolyT.sub hd.poly (PolyT.const 1)) (fun _ => Nat.sub_le ..)
  have hks : PolyT (fun p : P => List.range' 1 (p.2.length - 1)) :=
    (PolyT.comp rangeOne_polyT hsplit).congr (fun _ => by simp)
  have hq := PolyT.id' (α := Q)
  have hctx := PolyT.fst hq
  have hfuel := PolyT.fst hctx
  have hdegree := PolyT.snd hctx
  have hindex := PolyT.snd hq
  have hdeg : Unary (fun q : Q => q.1.2.length) := Unary.of_length hdegree
  have hfirst : PolyT (fun q : Q => 2 ^ (q.1.2.take q.2).length) :=
    PolyT.two_pow (Unary.of_length (PolyT.take hindex hdegree))
  have hlast : PolyT (fun q : Q => 2 ^ (q.1.2.length - q.2)) :=
    PolyT.two_pow (Unary.of_le hdeg (PolyT.sub hdeg.poly hindex) (fun _ => Nat.sub_le ..))
  have hu : PolyT (fun q : Q => cappedRange q.1.1 (2 ^ (q.1.2.take q.2).length)) :=
    PolyT.comp (f := fun p : List Unit × Nat => cappedRange p.1 p.2) cappedRange_polyT (PolyT.prodMk hfuel hfirst)
  have hv : PolyT (fun q : Q => cappedRange q.1.1 (2 ^ (q.1.2.length - q.2))) :=
    PolyT.comp (f := fun p : List Unit × Nat => cappedRange p.1 p.2) cappedRange_polyT (PolyT.prodMk hfuel hlast)
  exact PolyT.flatMap (PolyT.map (by fun_prop) (cartesian_polyT hu hv)) hks

private def factorMatchesOnSlots (degree : List Unit) (mask : Nat) (p : Nat × Nat × Nat) : Bool :=
  let left := 2 ^ (degree.take p.1).length + p.2.1
  let right := 2 ^ (degree.length - p.1) + p.2.2
  (List.range degree.length).all fun i =>
    binaryProductCoefficient left right (degree.take i).length == binaryCoefficient mask i

private theorem factorMatchesOnSlots_eq (degree : List Unit) (mask : Nat) (p : Nat × Nat × Nat)
    (hp : p.1 ≤ degree.length) :
    factorMatchesOnSlots degree mask p = binaryFactorMatches degree.length mask p := by
  apply Bool.eq_iff_iff.mpr
  unfold factorMatchesOnSlots binaryFactorMatches
  simp only [List.all_eq_true, List.length_take, Nat.min_eq_left hp]
  constructor <;> intro h i hi <;>
    simpa only [Nat.min_eq_left (List.mem_range.mp hi).le] using h i hi

private theorem factorMatchesOnSlots_polyT :
    PolyT (fun p : List Unit × Nat × Nat × Nat × Nat => factorMatchesOnSlots p.1 p.2.1 p.2.2) := by
  let P := List Unit × Nat × Nat × Nat × Nat
  let L (p : P) := 2 ^ (p.1.take p.2.2.1).length + p.2.2.2.1
  let R (p : P) := 2 ^ (p.1.length - p.2.2.1) + p.2.2.2.2
  have hd : Unary (fun p : P => p.1.length) := Unary.of_length (by fun_prop)
  have hl : PolyT L := PolyT.add (PolyT.two_pow (Unary.of_length (by fun_prop))) (by fun_prop)
  have hr : PolyT R := PolyT.add
    (PolyT.two_pow (Unary.of_le hd (PolyT.sub hd.poly (by fun_prop)) (fun _ => Nat.sub_le ..))) (by fun_prop)
  have hproduct : PolyT (fun q : P × Nat => binaryProductCoefficient (L q.1) (R q.1) (q.1.1.take q.2).length) :=
    have hq := PolyT.id' (α := P × Nat)
    have ctx := PolyT.fst hq
    have hargs : PolyT (fun q : P × Nat => (L q.1, R q.1, q.1.1.take q.2)) :=
      PolyT.prodMk (PolyT.comp hl ctx) (PolyT.prodMk (PolyT.comp hr ctx)
        (PolyT.take (PolyT.snd hq) (PolyT.fst ctx)))
    PolyT.comp binaryProductCoefficient_polyT hargs
  have hbit : PolyT (fun q : P × Nat => binaryCoefficient q.1.2.1 q.2) :=
    PolyT.comp (f := fun p : Nat × Nat => binaryCoefficient p.1 p.2) binaryCoefficient_polyT
      (show PolyT (fun q : P × Nat => (q.1.2.1, q.2)) by dsimp only [P]; fun_prop)
  have hcmp : PolyT (fun q : P × Nat =>
      binaryProductCoefficient (L q.1) (R q.1) (q.1.1.take q.2).length == binaryCoefficient q.1.2.1 q.2) :=
    PolyT.beq' hproduct hbit
  exact PolyT.all hcmp (PolyT.range hd)

/-- Search the same ordered binary masks and factor pairs, taking their
ranges from the supplied unary budget. -/
def candidateBinaryMaskWithFuel (fuel degree : List Unit) : Option Nat :=
  let factors := cappedBinaryFactorCandidates fuel degree
  (cappedRange fuel (2 ^ degree.length)).find? fun mask => !(factors.any (factorMatchesOnSlots degree mask))

theorem candidateBinaryMaskWithFuel_eq {fuel degree : List Unit} (hf : 2 ^ degree.length ≤ fuel.length) :
    candidateBinaryMaskWithFuel fuel degree = candidateBinaryMask degree.length := by
  simp only [candidateBinaryMaskWithFuel, candidateBinaryMask, cappedRange_eq hf, cappedBinaryFactorCandidates_eq hf]
  apply List.find?_congr rfl
  intro mask _
  apply congrArg Bool.not
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true]
  constructor <;> rintro ⟨⟨k, a, b⟩, hmem, h⟩
  · exact ⟨_, hmem, (factorMatchesOnSlots_eq degree mask (k, a, b)
      (binaryFactorCandidates_mem.mp hmem).2.1.le) ▸ h⟩
  · exact ⟨_, hmem, (factorMatchesOnSlots_eq degree mask (k, a, b)
      (binaryFactorCandidates_mem.mp hmem).2.1.le).symm ▸ h⟩

theorem candidateBinaryMaskWithFuel_polyT :
    PolyT (fun p : List Unit × List Unit => candidateBinaryMaskWithFuel p.1 p.2) := by
  let P := List Unit × List Unit
  have input := PolyT.id' (α := P)
  have hpow : PolyT (fun p : P => 2 ^ p.2.length) := PolyT.two_pow (Unary.of_length (by fun_prop))
  have hmasks : PolyT (fun p : P => cappedRange p.1 (2 ^ p.2.length)) :=
    PolyT.comp (f := fun p : List Unit × Nat => cappedRange p.1 p.2) cappedRange_polyT (PolyT.prodMk (PolyT.fst input) hpow)
  let Q := (P × Nat) × (Nat × Nat × Nat)
  have tick := PolyT.id' (α := Q)
  have ctx := PolyT.fst tick
  have args : PolyT (fun p : Q => (p.1.1.2, p.1.2, p.2)) :=
    PolyT.prodMk (PolyT.snd (PolyT.fst ctx)) (PolyT.prodMk (PolyT.snd ctx) (PolyT.snd tick))
  have hpred : PolyT (fun p : (P × Nat) × (Nat × Nat × Nat) =>
      factorMatchesOnSlots p.1.1.2 p.1.2 p.2) :=
    PolyT.comp factorMatchesOnSlots_polyT args
  have htest : PolyT (fun p : P × Nat =>
      (cappedBinaryFactorCandidates p.1.1 p.1.2).any (factorMatchesOnSlots p.1.2 p.2)) :=
    PolyT.any hpred (PolyT.comp
      (f := fun p : List Unit × List Unit => cappedBinaryFactorCandidates p.1 p.2)
      cappedBinaryFactorCandidates_polyT (PolyT.fst (PolyT.id' (α := P × Nat))))
  exact PolyT.find? (PolyT.not' htest) hmasks

private def candidateShiftImageWithFuel (fuel degree : List Unit) (target : Nat) : List Nat :=
  (cappedRange fuel target).map fun a =>
    ((Int.ofNat (a ^ degree.length % target) - Int.ofNat a) % Int.ofNat target).toNat

private theorem candidateShiftImageWithFuel_polyT :
    PolyT (fun p : List Unit × List Unit × Nat => candidateShiftImageWithFuel p.1 p.2.1 p.2.2) := by
  let P := List Unit × List Unit × Nat
  let Q := P × Nat
  have hp := PolyT.id' (α := P)
  have htarget := PolyT.snd (PolyT.snd hp)
  have rangeArgs : PolyT (fun p : P => (p.1, p.2.2)) :=
    PolyT.prodMk (PolyT.fst hp) htarget
  have hr : PolyT (fun p : P => cappedRange p.1 p.2.2) :=
    PolyT.comp (f := fun p : List Unit × Nat => cappedRange p.1 p.2) cappedRange_polyT rangeArgs
  have hq := PolyT.id' (α := Q)
  have ha := PolyT.snd hq
  have ht := PolyT.comp htarget (PolyT.fst hq)
  have hdegree := Unary.of_length (PolyT.fst (PolyT.snd (PolyT.fst hq)))
  have hpow : PolyT (fun q : Q => q.2 ^ q.1.2.1.length) :=
    PolyT.pow_unary ha hdegree
  have hargs : PolyT (fun q : Q =>
      (Int.ofNat (q.2 ^ q.1.2.1.length % q.1.2.2) - Int.ofNat q.2, q.1.2.2)) :=
    PolyT.prodMk (PolyT.subZ (PolyT.natCast (PolyT.mod hpow ht)) (PolyT.natCast ha)) ht
  have hstep : PolyT (fun q : Q => ((Int.ofNat (q.2 ^ q.1.2.1.length % q.1.2.2) -
      Int.ofNat q.2) % Int.ofNat q.1.2.2).toNat) :=
    PolyT.comp (f := fun p : Int × Nat => (p.1 % Int.ofNat p.2).toNat) signedRemainderToNat_polyT hargs
  exact PolyT.map (f := fun (p : P) a =>
    ((Int.ofNat (a ^ p.2.1.length % p.2.2) - Int.ofNat a) % Int.ofNat p.2.2).toNat) hstep hr

private def candidateMissingShiftWithFuel (fuel degree : List Unit) (target : Nat) : Option Nat :=
  let values := candidateShiftImageWithFuel fuel degree target
  (cappedRange fuel target).find? fun c => !values.contains c

private theorem candidateMissingShiftWithFuel_polyT :
    PolyT (fun p : List Unit × List Unit × Nat => candidateMissingShiftWithFuel p.1 p.2.1 p.2.2) := by
  let P := List Unit × List Unit × Nat
  have input := PolyT.id' (α := P)
  have hr : PolyT (fun p : P => cappedRange p.1 p.2.2) :=
    PolyT.comp (f := fun p : List Unit × Nat => cappedRange p.1 p.2) cappedRange_polyT
      (PolyT.prodMk (PolyT.fst input) (PolyT.snd (PolyT.snd input)))
  have hvalues : PolyT (fun q : P × Nat => candidateShiftImageWithFuel q.1.1 q.1.2.1 q.1.2.2) :=
    PolyT.comp candidateShiftImageWithFuel_polyT (by fun_prop)
  have tick := PolyT.id' (α := (P × Nat) × Nat)
  have hcmp : PolyT (fun q : (P × Nat) × Nat => q.1.2 == q.2) :=
    PolyT.beq' (PolyT.snd (PolyT.fst tick)) (PolyT.snd tick)
  have hhas := (PolyT.any (f := fun (q : P × Nat) e => q.2 == e) hcmp hvalues).congr
    (fun _ => List.contains_eq_any_beq.symm)
  exact PolyT.find? (PolyT.not' hhas) hr

private def candidateLocalRootsWithFuel (fuel degree : List Unit) (target base : Nat) : List Nat :=
  ((cappedRange fuel target).filter (fun j => j != base % target)).take degree.length

private theorem candidateLocalRootsWithFuel_polyT :
    PolyT (fun p : List Unit × List Unit × Nat × Nat =>
      candidateLocalRootsWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := List Unit × List Unit × Nat × Nat
  have input := PolyT.id' (α := P)
  have hr : PolyT (fun p : P => cappedRange p.1 p.2.2.1) :=
    PolyT.comp (f := fun p : List Unit × Nat => cappedRange p.1 p.2) cappedRange_polyT
      (PolyT.prodMk (PolyT.fst input) (PolyT.fst (PolyT.snd (PolyT.snd input))))
  have tick := PolyT.id' (α := P × Nat)
  have tail := PolyT.snd (PolyT.snd (PolyT.fst tick))
  have htest : PolyT (fun p : P × Nat => p.2 != p.1.2.2.2 % p.1.2.2.1) :=
    PolyT.not' (PolyT.beq' (PolyT.snd tick) (PolyT.mod (PolyT.snd tail) (PolyT.fst tail)))
  exact PolyT.take (by fun_prop) (PolyT.filter htest hr)

private theorem candidateShiftCoefficients_polyT :
    PolyT (fun p : List Unit × Nat × Nat => candidateShiftCoefficients p.1.length p.2.1 p.2.2) := by
  let P := List Unit × Nat × Nat
  let Q := P × Nat
  have hr : PolyT (fun p : P => List.range (p.1.length + 1)) :=
    PolyT.range ((Unary.of_length (by fun_prop)).add (Unary.const 1))
  let coefficient (q : Q) : Int :=
    if q.2 = q.1.1.length then Int.ofNat q.1.2.1
    else if q.2 = 0 then -Int.ofNat q.1.2.1 * Int.ofNat q.1.2.2
    else if q.2 = 1 then -Int.ofNat q.1.2.1 else 0
  have hq := PolyT.id' (α := Q)
  have hi := PolyT.snd hq
  have hd := PolyT.length (PolyT.fst (PolyT.fst hq))
  have hdata := PolyT.snd (PolyT.fst hq)
  have hl := PolyT.natCast (PolyT.fst hdata)
  have hc : PolyT coefficient :=
    PolyT.ite' (PolyT.decide_eq hi hd) hl
      (PolyT.ite' (PolyT.decide_eq hi (PolyT.const 0))
        (PolyT.mulZ (PolyT.negZ hl) (PolyT.natCast (PolyT.snd hdata)))
        (PolyT.ite' (PolyT.decide_eq hi (PolyT.const 1)) (PolyT.negZ hl) (PolyT.const 0)))
  exact (PolyT.map (f := fun (p : P) j => coefficient (p, j)) hc hr).congr (fun _ => rfl)

private def candidateLocalPolynomialsWithFuel (fuel degree : List Unit) (target base leading : Nat) :
    Option (List Int × List Int) :=
  (candidateMissingShiftWithFuel fuel degree target).map fun shift =>
    let left := (linearProduct 1 ((candidateLocalRootsWithFuel fuel degree target base).map Int.ofNat)).map
      (Int.ofNat leading * ·)
    (left, candidateShiftCoefficients degree.length leading shift)

private theorem candidateLocalPolynomialsWithFuel_eq {fuel degree : List Unit} {target base leading : Nat}
    (hf : target ≤ fuel.length) :
    candidateLocalPolynomialsWithFuel fuel degree target base leading =
      candidateLocalPolynomials degree.length target base leading := by
  simp only [candidateLocalPolynomialsWithFuel, candidateLocalRootsWithFuel, candidateMissingShiftWithFuel,
    candidateShiftImageWithFuel, candidateLocalPolynomials, candidateLocalRoots, candidateMissingShift,
    candidateShiftImage, cappedRange_eq hf]

private theorem candidateLocalPolynomialsWithFuel_polyT :
    PolyT (fun p : List Unit × List Unit × Nat × Nat × Nat =>
      candidateLocalPolynomialsWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := List Unit × List Unit × Nat × Nat × Nat
  let Q := P × Nat
  let roots (p : P) := candidateLocalRootsWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2.1
  have input := PolyT.id' (α := P)
  have hroots : PolyT roots := PolyT.comp candidateLocalRootsWithFuel_polyT
    (PolyT.prodMk (PolyT.fst input) (PolyT.prodMk (PolyT.fst (PolyT.snd input))
      (PolyT.prodMk (PolyT.fst (PolyT.snd (PolyT.snd input)))
        (PolyT.fst (PolyT.snd (PolyT.snd (PolyT.snd input)))))))
  have hi : PolyT (fun p : P => (roots p).map Int.ofNat) :=
    PolyT.map (f := fun (_ : P) (n : Nat) => Int.ofNat n)
      (PolyT.natCast (PolyT.snd (PolyT.id' (α := P × Nat)))) hroots
  have hp : PolyT (fun p : P => linearProduct 1 ((roots p).map Int.ofNat)) :=
    PolyT.comp (f := fun p : Int × List Int => linearProduct p.1 p.2)
      linearProduct_polyT (PolyT.prodMk (PolyT.const 1) hi)
  have hterm : PolyT (fun q : P × Int => Int.ofNat q.1.2.2.2.2 * q.2) := by
    have hq := PolyT.id' (α := P × Int)
    have hleading := PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.fst hq))))
    exact PolyT.mulZ (PolyT.natCast hleading) (PolyT.snd hq)
  have hleft : PolyT (fun p : P => (linearProduct 1 ((roots p).map Int.ofNat)).map (Int.ofNat p.2.2.2.2 * ·)) :=
    PolyT.map (f := fun (p : P) x => Int.ofNat p.2.2.2.2 * x) hterm hp
  have tick := PolyT.id' (α := Q)
  have ctx := PolyT.fst tick
  have hright : PolyT (fun q : Q => candidateShiftCoefficients q.1.2.1.length q.1.2.2.2.2 q.2) :=
    PolyT.comp candidateShiftCoefficients_polyT
      (PolyT.prodMk (PolyT.fst (PolyT.snd ctx))
        (PolyT.prodMk (PolyT.snd (PolyT.snd (PolyT.snd (PolyT.snd ctx)))) (PolyT.snd tick)))
  let combine (p : P) (shift : Nat) :=
    ((linearProduct 1 ((roots p).map Int.ofNat)).map (Int.ofNat p.2.2.2.2 * ·),
      candidateShiftCoefficients p.2.1.length p.2.2.2.2 shift)
  have hres : PolyT (fun q : P × Nat => combine q.1 q.2) := by
    exact (PolyT.prodMk (PolyT.comp hleft (PolyT.fst PolyT.id')) hright).congr (fun _ => rfl)
  have hsearch : PolyT (fun p : P => candidateMissingShiftWithFuel p.1 p.2.1 p.2.2.1) :=
    PolyT.comp (f := fun x : List Unit × List Unit × Nat =>
      candidateMissingShiftWithFuel x.1 x.2.1 x.2.2)
      (g := fun p : P => (p.1, p.2.1, p.2.2.1))
      candidateMissingShiftWithFuel_polyT (by fun_prop)
  exact (PolyT.optionMap (f := combine) hres hsearch).congr (fun _ => rfl)

/-- Find the local residues with capped scans, then apply the original
CRT rounding, correction, and perturbation. -/
def factoringCandidateFieldsWithFuel (fuel : List Unit) (n target : Nat) (p : Perturbation) :
    Option (List Int × List Int) := do
  let bits := factoringLog n
  let d := factoringDegree bits
  let degree := List.replicate d ()
  let base := factoringRootBase n
  let leading := factoringLeadingCoefficient n
  let mask ← candidateBinaryMaskWithFuel fuel degree
  let (left, right) ← candidateLocalPolynomialsWithFuel fuel degree target base leading
  return candidatePolynomialsFromResidues n base d (factoringWidth bits) (factoringPrimorial d)
    target leading mask (factoringCandidateSlots n target) left right p

theorem factoringCandidateFieldsWithFuel_eq {fuel : List Unit} {n target : Nat} {p : Perturbation}
    (hmask : 2 ^ factoringDegree (factoringLog n) ≤ fuel.length) (htarget : target ≤ fuel.length) :
    factoringCandidateFieldsWithFuel fuel n target p = factoringCandidateFields n target p := by
  let degree := List.replicate (factoringDegree (factoringLog n)) ()
  have hmask' : 2 ^ degree.length ≤ fuel.length := by simpa only [degree, List.length_replicate] using hmask
  have hbits : candidateBinaryMaskWithFuel fuel degree = candidateBinaryMask (factoringDegree (factoringLog n)) := by
    simpa only [degree, List.length_replicate] using candidateBinaryMaskWithFuel_eq hmask'
  have hlocal : candidateLocalPolynomialsWithFuel fuel degree target (factoringRootBase n)
      (factoringLeadingCoefficient n) = candidateLocalPolynomials (factoringDegree (factoringLog n))
        target (factoringRootBase n) (factoringLeadingCoefficient n) := by
    simpa only [degree, List.length_replicate] using
      candidateLocalPolynomialsWithFuel_eq (degree := degree) htarget
  dsimp only [degree] at hbits hlocal
  simp only [factoringCandidateFieldsWithFuel, factoringCandidateFields, constructCandidatePolynomials, hbits, hlocal]

private theorem candidateInputSlots_polyT :
    PolyT (fun p : List Unit × Nat × Nat × Perturbation => factoringCandidateSlots p.2.1 p.2.2.1) :=
  PolyT.comp (f := fun x : Nat × Nat => factoringCandidateSlots x.1 x.2)
    (g := fun p : List Unit × Nat × Nat × Perturbation => (p.2.1, p.2.2.1))
    factoringCandidateSlots_polyT (by fun_prop)

attribute [local irreducible] candidateBinaryMaskWithFuel candidateLocalPolynomialsWithFuel candidatePolynomialsFromResidues factoringCandidateSlots factoringRootBase factoringLeadingCoefficient factoringWidth factoringPrimorial

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 8000000 in
theorem factoringCandidateFieldsWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat × Perturbation =>
      factoringCandidateFieldsWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := List Unit × Nat × Nat × Perturbation
  let Q := P × Nat
  let degree (p : P) := List.replicate (factoringDegree (factoringLog p.2.1)) ()
  let base (p : P) := factoringRootBase p.2.1
  let leading (p : P) := factoringLeadingCoefficient p.2.1
  let width (p : P) := factoringWidth (factoringLog p.2.1)
  let primorial (p : P) := factoringPrimorial (factoringDegree (factoringLog p.2.1))
  let slots (p : P) := factoringCandidateSlots p.2.1 p.2.2.1
  have input := PolyT.id' (α := P)
  have fuel := PolyT.fst input
  have number := PolyT.fst (PolyT.snd input)
  have target := PolyT.fst (PolyT.snd (PolyT.snd input))
  have hdegree : PolyT degree := factoringInputDegree_unary.comp number
  have hbase : PolyT base := PolyT.comp factoringRootBase_polyT number
  have hleading : PolyT leading := PolyT.comp factoringLeadingCoefficient_polyT number
  have hwidth : PolyT width := PolyT.comp (f := fun n : Nat => factoringWidth (factoringLog n))
    factoringInputWidth_polyT number
  have hprimorial : PolyT primorial := PolyT.comp
    (f := fun n : Nat => factoringPrimorial (factoringDegree (factoringLog n))) factoringInputPrimorial_polyT number
  have hslots : PolyT slots := candidateInputSlots_polyT
  have hm : PolyT (fun p : P => candidateBinaryMaskWithFuel p.1 (degree p)) :=
    PolyT.comp candidateBinaryMaskWithFuel_polyT (PolyT.prodMk fuel hdegree)
  have localArgs : PolyT (fun p : P => (p.1, degree p, p.2.2.1, base p, leading p)) :=
    PolyT.prodMk fuel (PolyT.prodMk hdegree (PolyT.prodMk target (PolyT.prodMk hbase hleading)))
  have localPolynomials : PolyT (fun p : P =>
      candidateLocalPolynomialsWithFuel p.1 (degree p) p.2.2.1 (base p) (leading p)) :=
    PolyT.comp (f := fun x : List Unit × List Unit × Nat × Nat × Nat =>
      candidateLocalPolynomialsWithFuel x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
      (g := fun p : P => (p.1, degree p, p.2.2.1, base p, leading p))
      candidateLocalPolynomialsWithFuel_polyT localArgs
  have hlocal : PolyT (fun q : Q =>
      candidateLocalPolynomialsWithFuel q.1.1 (degree q.1) q.1.2.2.1 (base q.1) (leading q.1)) :=
    PolyT.comp (f := fun p : P =>
      candidateLocalPolynomialsWithFuel p.1 (degree p) p.2.2.1 (base p) (leading p))
      (g := fun q : Q => q.1) localPolynomials (PolyT.fst (PolyT.id' (α := Q)))
  let R := Q × (List Int × List Int)
  have args := PolyT.id' (α := R)
  have context := PolyT.fst (PolyT.fst args)
  have mask := PolyT.snd (PolyT.fst args)
  have polys := PolyT.snd args
  have perturbation := PolyT.snd (PolyT.snd (PolyT.snd context))
  have parameters := PolyT.prodMk (PolyT.comp number context) (PolyT.prodMk (PolyT.comp hbase context)
    (PolyT.prodMk (PolyT.comp hdegree context) (PolyT.prodMk (PolyT.comp hwidth context)
      (PolyT.prodMk (PolyT.comp hprimorial context) (PolyT.prodMk (PolyT.comp target context)
        (PolyT.prodMk (PolyT.comp hleading context) mask))))))
  have hpair :=
    PolyT.comp (g := fun r : R => ((r.1.1.2.1, base r.1.1, degree r.1.1, width r.1.1, primorial r.1.1, r.1.1.2.2.1, leading r.1.1, r.1.2), slots r.1.1, r.2.1, r.2.2, r.1.1.2.2.2))
      (f := fun p =>
      candidatePolynomialsFromResidues p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2.1
        p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1 p.1.2.2.2.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) candidatePolynomialsFromResidues_polyT (PolyT.prodMk parameters (PolyT.prodMk
      (PolyT.comp hslots context) (PolyT.prodMk (PolyT.fst polys) (PolyT.prodMk (PolyT.snd polys) perturbation))))
  have hrest := PolyT.optionMap (f := fun (q : Q) (polys : List Int × List Int) =>
    candidatePolynomialsFromResidues q.1.2.1 (base q.1) (degree q.1).length (width q.1) (primorial q.1)
      q.1.2.2.1 (leading q.1) q.2 (slots q.1) polys.1 polys.2 q.1.2.2.2) hpair hlocal
  refine (PolyT.optionBind (f := fun (p : P) (mask : Nat) =>
    (candidateLocalPolynomialsWithFuel p.1 (degree p) p.2.2.1 (base p) (leading p)).map
      (fun polys => candidatePolynomialsFromResidues p.2.1 (base p) (degree p).length
        (width p) (primorial p) p.2.2.1 (leading p) mask (slots p) polys.1 polys.2 p.2.2.2))
    hrest hm).congr ?_
  intro p
  unfold factoringCandidateFieldsWithFuel
  dsimp only [degree, base, leading, width, primorial, slots, List.length_replicate]
  change (candidateBinaryMaskWithFuel p.1 (degree p)).bind _ = _
  generalize candidateBinaryMaskWithFuel p.1 (degree p) = mask
  cases mask with
  | none => rfl
  | some m =>
    generalize candidateLocalPolynomialsWithFuel p.1 (degree p) p.2.2.1 (base p) (leading p) = polys
    rcases polys with _ | ⟨left, right⟩ <;> simp only [List.length_replicate] <;> rfl

/-- Preserve the proper-GCD shortcut before constructing either field. -/
def factoringCandidateFieldsOrDivisorWithFuel (fuel : List Unit) (n target : Nat) (p : Perturbation) :
    Option (Sum Nat (List Int × List Int)) :=
  (properGcd n (factoringCRTModulus n target)).elim
    ((factoringCandidateFieldsWithFuel fuel n target p).map Sum.inr) (fun d => some (.inl d))

theorem factoringCandidateFieldsOrDivisorWithFuel_eq {fuel : List Unit} {n target : Nat} {p : Perturbation}
    (hmask : 2 ^ factoringDegree (factoringLog n) ≤ fuel.length) (htarget : target ≤ fuel.length) :
    factoringCandidateFieldsOrDivisorWithFuel fuel n target p = factoringCandidateFieldsOrDivisor n target p := by
  unfold factoringCandidateFieldsOrDivisorWithFuel factoringCandidateFieldsOrDivisor
  rw [factoringCandidateFieldsWithFuel_eq hmask htarget]
  cases properGcd n (factoringCRTModulus n target) <;> rfl

theorem factoringCandidateFieldsOrDivisorWithFuel_polyT :
    PolyT (fun p : List Unit × Nat × Nat × Perturbation =>
      factoringCandidateFieldsOrDivisorWithFuel p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := List Unit × Nat × Nat × Perturbation
  have input := PolyT.id' (α := P)
  have number := PolyT.fst (PolyT.snd input)
  have target := PolyT.fst (PolyT.snd (PolyT.snd input))
  have hroot : PolyT (fun p : P => factoringPrimorial (factoringDegree (factoringLog p.2.1))) :=
    PolyT.comp (f := fun n : Nat => factoringPrimorial (factoringDegree (factoringLog n)))
      factoringInputPrimorial_polyT number
  have hmod : PolyT (fun p : P => factoringCRTModulus p.2.1 p.2.2.1) :=
    PolyT.mul hroot target
  have hgcd : PolyT (fun p : P => properGcd p.2.1 (factoringCRTModulus p.2.1 p.2.2.1)) :=
    PolyT.comp properGcd_polyT (PolyT.prodMk number hmod)
  have construct := PolyT.optionMap (f := fun (_ : P) (data : List Int × List Int) => (Sum.inr data :
      Sum Nat (List Int × List Int))) (PolyT.inr' (PolyT.snd PolyT.id')) factoringCandidateFieldsWithFuel_polyT
  exact PolyT.optionElim (f := fun (_ : P) d => some (.inl d)) hgcd construct
    (PolyT.some' (PolyT.inl' (PolyT.snd PolyT.id')))

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
