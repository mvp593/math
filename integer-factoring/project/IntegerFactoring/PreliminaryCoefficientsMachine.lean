/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PreliminaryCoefficients
import IntegerFactoring.CandidateConstructionMachine
import IntegerFactoring.FactoringScheduleMachine

namespace IntegerFactoring

open Groundwork

private theorem multiplyLinear_zip (scale root prev : Int) (coeffs : List Int) :
    multiplyLinear scale root prev coeffs =
      ((prev :: coeffs).zip (coeffs ++ [0])).map (fun p => scale * p.1 - root * p.2) := by
  induction coeffs generalizing prev with
  | nil => simp [multiplyLinear]
  | cons a rest ih =>
    simp only [multiplyLinear, List.cons_append, List.zip_cons_cons, List.map_cons, ih]

private theorem multiplyLinear_polyT :
    PolyT (fun p : Int × Int × Int × List Int => multiplyLinear p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := Int × Int × Int × List Int
  have hzip : PolyT (fun p : P => (p.2.2.1 :: p.2.2.2).zip (p.2.2.2 ++ [0])) :=
    PolyT.zip (by fun_prop) (by fun_prop)
  have hmap : PolyT (fun p : P × (Int × Int) => p.1.1 * p.2.1 - p.1.2.1 * p.2.2) := by
    dsimp only [P]
    fun_prop
  exact (PolyT.map hmap hzip).congr (fun p => (multiplyLinear_zip ..).symm)

private theorem lenCoeffList (coeffs : List Int) (b : Nat) (h : ∀ c ∈ coeffs, c.natAbs ≤ 2 ^ b) :
    len coeffs ≤ coeffs.length * (3 * b + 10) + 2 := by
  induction coeffs with
  | nil => simp [len_nil]
  | cons c rest ih =>
    have hc := Nat.size_le_size (h c List.mem_cons_self)
    rw [Nat.size_pow] at hc
    have hr := ih (fun a ha => h a (List.mem_cons_of_mem _ ha))
    rw [len_cons, len_int, List.length_cons, Nat.succ_mul rest.length (3 * b + 10)]
    omega

private theorem linearProductPrefix_len (p : Int × List Int) (i : Nat) :
    len (linearProduct p.1 (p.2.take i)) ≤ (len p + 1) * (3 * ((len p + 1) * len p) + 10) + 2 := by
  let L := len p
  let roots := p.2.take i
  have hp₁ : len p.1 ≤ L := by dsimp [L]; rw [len_pair]; omega
  have hp₂ : len p.2 ≤ L := by dsimp [L]; rw [len_pair]; omega
  have hn : roots.length ≤ L := (List.length_take_le' _ _).trans ((length_le_len _).trans hp₂)
  have habs (a : Int) (ha : len a ≤ L) : a.natAbs ≤ 2 ^ L := by
    rw [len_int] at ha
    exact (Nat.lt_size_self a.natAbs).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨hlen, hb⟩ := linearProduct_bounds p.1 roots (2 ^ L) (habs _ hp₁) (fun r hr =>
    habs r ((len_le_of_mem (List.mem_of_mem_take hr)).trans hp₂))
  have hpow : (2 * 2 ^ L) ^ roots.length ≤ 2 ^ ((L + 1) * L) := by
    rw [show 2 * 2 ^ L = 2 ^ (L + 1) by rw [Nat.pow_succ'], ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hn)
  have hcount : (linearProduct p.1 roots).length ≤ L + 1 := by
    rw [hlen]
    exact Nat.add_le_add_right hn 1
  calc
    _ ≤ (linearProduct p.1 roots).length * (3 * ((L + 1) * L) + 10) + 2 :=
      lenCoeffList _ _ (fun c hc => (hb c hc).trans hpow)
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_right _ hcount) 2

/-- Build the target polynomial by a fold whose coefficient widths grow
only linearly in the number of multiplied factors. -/
theorem linearProduct_polyT : PolyT (fun p : Int × List Int => linearProduct p.1 p.2) := by
  unfold linearProduct
  have hs : PolyT (fun p : (Int × List Int) × List Int × Int => multiplyLinear p.1.1 p.2.2 0 p.2.1) :=
    PolyT.comp multiplyLinear_polyT (show PolyT (fun p : (Int × List Int) × List Int × Int =>
      (p.1.1, p.2.2, (0 : Int), p.2.1)) by fun_prop)
  have hL := PB.id'.add (PB.const 1)
  refine PolyT.foldl (l := fun p : Int × List Int => p.2) (a := fun _ => [1])
    (g := fun p xs root => multiplyLinear p.1 root 0 xs) (by fun_prop) (PolyT.const [1]) hs ?_
  exact ⟨_, (hL.mul (((PB.const 3).mul (hL.mul PB.id')).add (PB.const 10))).add (PB.const 2),
    linearProductPrefix_len⟩

private theorem template_polyT :
    PolyT (fun p : List Unit × Nat × Bool => targetTemplateNumerators p.1.length p.2.1 p.2.2) := by
  let P := List Unit × Nat × Bool
  let Q := P × Nat
  have h := PolyT.id' (α := P)
  have hdegree := Unary.of_length (PolyT.fst h)
  have hidx : PolyT (fun p : P => List.range p.1.length) := PolyT.range hdegree
  have hq := PolyT.id' (α := Q)
  have hside := PolyT.snd (PolyT.snd (PolyT.fst hq))
  have hoffset := PolyT.cond' hside (PolyT.const 2) (PolyT.const 1)
  have hcoordinate := PolyT.add (PolyT.mul (PolyT.const 2) (PolyT.snd hq)) hoffset
  have hwidth := PolyT.fst (PolyT.snd (PolyT.fst hq))
  have hroot : PolyT (fun q : Q => Int.ofNat (q.1.2.1 * (2 * q.2 + if q.1.2.2 then 2 else 1))) :=
    (PolyT.natCast (PolyT.mul hwidth hcoordinate)).congr (fun q => by cases q.1.2.2 <;> rfl)
  have hroots := PolyT.map (f := fun (p : P) j => Int.ofNat (p.2.1 * (2 * j + if p.2.2 then 2 else 1)))
    hroot hidx
  have hargs : PolyT (fun p : P =>
      (Int.ofNat (4 * p.1.length),
        (List.range p.1.length).map fun j => Int.ofNat (p.2.1 * (2 * j + if p.2.2 then 2 else 1)))) :=
    PolyT.prodMk (PolyT.natCast (PolyT.mul (PolyT.const 4) hdegree.poly)) hroots
  exact (PolyT.comp linearProduct_polyT hargs).congr (fun _ => rfl)

private theorem nearestResidue_polyT :
    PolyT (fun p : Nat × Nat × Int × Nat => nearestResidue p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := Nat × Nat × Int × Nat
  have hp := PolyT.id' (α := P)
  have hstep := PolyT.fst hp
  have hres := PolyT.natCast (PolyT.fst (PolyT.snd hp))
  have hnum := PolyT.fst (PolyT.snd (PolyT.snd hp))
  have hden := PolyT.snd (PolyT.snd (PolyT.snd hp))
  have ha : PolyT (fun p : P =>
      (2 * (p.2.2.1 - Int.ofNat p.2.1 * Int.ofNat p.2.2.2) + Int.ofNat (p.1 * p.2.2.2),
        2 * p.1 * p.2.2.2)) :=
    PolyT.prodMk
      (PolyT.addZ (PolyT.mulZ (PolyT.const 2) (PolyT.subZ hnum (PolyT.mulZ hres (PolyT.natCast hden))))
        (PolyT.natCast (PolyT.mul hstep hden)))
      (PolyT.mul (PolyT.mul (PolyT.const 2) hstep) hden)
  have hq := PolyT.comp floorDivNat_polyT ha
  exact (PolyT.addZ hres (PolyT.mulZ (PolyT.natCast hstep) hq)).congr (fun _ => rfl)

private theorem binaryBezoutFirst_polyT :
    PolyT (fun p : Nat × Nat × List Bool => (binaryBezout p.1 p.2.1 p.2.2).1) :=
  PolyT.fst binaryBezout_polyT

private def candidateResidueCorrection (p : Int × Nat × Nat × Nat) : Nat :=
  ((p.1 * (Int.ofNat p.2.1 - Int.ofNat p.2.2.1)) % Int.ofNat p.2.2.2).toNat

set_option maxHeartbeats 8000000 in
private theorem candidateResidueCorrection_polyT : PolyT candidateResidueCorrection := by
  let P := Int × Nat × Nat × Nat
  have h := PolyT.id' (α := P)
  have coefficient := PolyT.fst h
  have rest := PolyT.snd h
  have target := PolyT.fst rest
  have residue := PolyT.fst (PolyT.snd rest)
  have modulus := PolyT.snd (PolyT.snd rest)
  have args : PolyT (fun p : P => (p.1 * (Int.ofNat p.2.1 - Int.ofNat p.2.2.1), p.2.2.2)) :=
    PolyT.prodMk (PolyT.mulZ coefficient (PolyT.subZ (PolyT.natCast target) (PolyT.natCast residue))) modulus
  exact PolyT.comp (f := fun p : Int × Nat => (p.1 % Int.ofNat p.2).toNat)
    signedRemainderToNat_polyT args

attribute [local irreducible] binaryBezout

set_option maxHeartbeats 8000000 in
private theorem combineCandidateResidues_polyT :
    PolyT (fun p : Nat × Nat × Nat × Nat × List Bool =>
      combineCandidateResidues p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := Nat × Nat × Nat × Nat × List Bool
  have hp := PolyT.id' (α := P)
  have hn := PolyT.fst hp
  have hm := PolyT.fst (PolyT.snd hp)
  have ht := PolyT.snd (PolyT.snd (PolyT.snd hp))
  have hb := PolyT.fst ht
  have ha : PolyT (fun p : P => p.2.2.1 % p.1) :=
    PolyT.mod (PolyT.fst (PolyT.snd (PolyT.snd hp))) hn
  have hbezout : PolyT (fun p : P => (p.1, p.2.1, p.2.2.2.2)) :=
    PolyT.prodMk hn (PolyT.prodMk hm (PolyT.snd ht))
  have hu : PolyT (fun p : P => (binaryBezout p.1 p.2.1 p.2.2.2.2).1) :=
    PolyT.comp (f := fun p : Nat × Nat × List Bool => (binaryBezout p.1 p.2.1 p.2.2).1)
      binaryBezoutFirst_polyT hbezout
  have hargs : PolyT (fun p : P =>
      ((binaryBezout p.1 p.2.1 p.2.2.2.2).1, p.2.2.2.1, p.2.2.1 % p.1, p.2.1)) :=
    PolyT.prodMk hu (PolyT.prodMk hb (PolyT.prodMk ha hm))
  have hcorrection : PolyT (fun p : P => candidateResidueCorrection
      ((binaryBezout p.1 p.2.1 p.2.2.2.2).1, p.2.2.2.1, p.2.2.1 % p.1, p.2.1)) :=
    PolyT.comp candidateResidueCorrection_polyT hargs
  exact (PolyT.add ha (PolyT.mul hn hcorrection)).congr (fun _ => rfl)

attribute [local irreducible] combineCandidateResidues

theorem testBitToNat_polyT :
    PolyT (fun p : Nat × Nat => (p.1.testBit p.2).toNat) := by
  have hb : PolyT (fun p : Nat × Nat => p.1.testBit p.2) := PolyT.testBit (by fun_prop) (by fun_prop)
  exact (PolyT.cond' hb (PolyT.const 1) (PolyT.const 0)).congr
    (fun p => by cases p.1.testBit p.2 <;> rfl)

set_option maxHeartbeats 1000000 in
private theorem preliminaryCoefficient_polyT :
    PolyT (fun p : (Nat × Nat × Nat × Nat) × List Bool × Int × Int × Nat =>
      preliminaryCandidateCoefficient p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2 p.2.1
        p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := (Nat × Nat × Nat × Nat) × List Bool × Int × Int × Nat
  let a (p : P) :=
    combineCandidateResidues 2 (p.1.1 / 2) (p.1.2.2.1.testBit p.1.2.2.2).toNat
      (if p.1.2.2.2 = 0 then 1 else 0) p.2.1
  have hp := PolyT.id' (α := P)
  have hparams := PolyT.fst hp
  have hprimorial := PolyT.fst hparams
  have htarget := PolyT.fst (PolyT.snd hparams)
  have hslots := PolyT.fst (PolyT.snd hp)
  have hindex := PolyT.snd (PolyT.snd (PolyT.snd hparams))
  have hmask := PolyT.fst (PolyT.snd (PolyT.snd hparams))
  have hmaskArgs : PolyT (fun p : P => (p.1.2.2.1, p.1.2.2.2)) := PolyT.prodMk hmask hindex
  have hbit := PolyT.comp testBitToNat_polyT hmaskArgs
  have hzero := PolyT.ite' (PolyT.decide_eq hindex (PolyT.const 0)) (PolyT.const 1) (PolyT.const 0)
  have hargs : PolyT (fun p : P =>
      (2, p.1.1 / 2, (p.1.2.2.1.testBit p.1.2.2.2).toNat, if p.1.2.2.2 = 0 then 1 else 0, p.2.1)) :=
    PolyT.prodMk (PolyT.const 2) (PolyT.prodMk (PolyT.div hprimorial (PolyT.const 2))
      (PolyT.prodMk hbit (PolyT.prodMk hzero hslots)))
  have ha : PolyT a := PolyT.comp combineCandidateResidues_polyT hargs
  have hdesired := PolyT.fst (PolyT.snd (PolyT.snd hp))
  have hbArgs : PolyT (fun p : P => (p.2.2.1, p.1.2.1)) := PolyT.prodMk hdesired htarget
  have hb := PolyT.comp signedRemainderToNat_polyT hbArgs
  have hresArgs : PolyT (fun p : P => (p.1.1, p.1.2.1, a p, (p.2.2.1 % Int.ofNat p.1.2.1).toNat, p.2.1)) :=
    PolyT.prodMk hprimorial (PolyT.prodMk htarget (PolyT.prodMk ha (PolyT.prodMk hb hslots)))
  have hres := PolyT.comp combineCandidateResidues_polyT hresArgs
  have hnearest := PolyT.prodMk (PolyT.mul hprimorial htarget)
    (PolyT.prodMk hres (PolyT.snd (PolyT.snd (PolyT.snd hp))))
  exact (PolyT.comp nearestResidue_polyT hnearest).congr (fun _ => rfl)

attribute [local irreducible] preliminaryCandidateCoefficient

private abbrev PreliminaryInput :=
  (List Unit × Nat × Nat × Nat × Nat × Nat) × Bool × List Bool × List Int

private theorem preliminaryCoefficients_polyT :
    PolyT (fun p : PreliminaryInput =>
      preliminaryCandidateCoefficients p.1.1.length p.1.2.1 p.1.2.2.1 p.1.2.2.2.1
        p.1.2.2.2.2.1 p.1.2.2.2.2.2 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := PreliminaryInput
  let d (p : P) := p.1.1.length
  let num (p : P) := targetTemplateNumerators (d p) p.1.2.1 p.2.1
  let den (p : P) := (4 * d p) ^ d p
  let Q := P × Nat
  have hp := PolyT.id' (α := P)
  have hdata := PolyT.fst hp
  have hdegree := PolyT.fst hdata
  have hwidth := PolyT.fst (PolyT.snd hdata)
  have hside := PolyT.fst (PolyT.snd hp)
  have hd : Unary d := Unary.of_length hdegree
  have htemplateArgs : PolyT (fun p : P => (p.1.1, p.1.2.1, p.2.1)) :=
    PolyT.prodMk hdegree (PolyT.prodMk hwidth hside)
  have ht : PolyT num := PolyT.comp template_polyT htemplateArgs
  have hden : PolyT den := PolyT.pow_unary (PolyT.mul (PolyT.const 4) hd.poly) hd
  have hq := PolyT.id' (α := Q)
  have hctx := PolyT.fst hq
  have hj := PolyT.snd hq
  have hpar := PolyT.snd (PolyT.snd (PolyT.fst hctx))
  have hprimorial := PolyT.fst hpar
  have htarget := PolyT.fst (PolyT.snd hpar)
  have hleading := PolyT.fst (PolyT.snd (PolyT.snd hpar))
  have hmask := PolyT.snd (PolyT.snd (PolyT.snd hpar))
  have hlocal := PolyT.snd (PolyT.snd (PolyT.snd hctx))
  have hdesired := PolyT.optionGetD (PolyT.getElem? hlocal hj) (PolyT.const (0 : Int))
  have hcoef := PolyT.optionGetD (PolyT.getElem? (PolyT.comp ht hctx) hj) (PolyT.const (0 : Int))
  have hstepArgs : PolyT (fun q : Q =>
      ((q.1.1.2.2.1, q.1.1.2.2.2.1, q.1.1.2.2.2.2.2, q.2), q.1.2.2.1,
        q.1.2.2.2[q.2]?.getD 0, Int.ofNat q.1.1.2.2.2.2.1 * (num q.1)[q.2]?.getD 0, den q.1)) :=
    PolyT.prodMk (PolyT.prodMk hprimorial (PolyT.prodMk htarget (PolyT.prodMk hmask hj)))
      (PolyT.prodMk (PolyT.fst (PolyT.snd (PolyT.snd hctx)))
        (PolyT.prodMk hdesired (PolyT.prodMk (PolyT.mulZ (PolyT.natCast hleading) hcoef) (PolyT.comp hden hctx))))
  have hstep := PolyT.comp preliminaryCoefficient_polyT hstepArgs
  exact (PolyT.map hstep (PolyT.range hd)).congr (fun _ => rfl)

attribute [local irreducible] preliminaryCandidateCoefficients

private abbrev ResiduePairInput :=
  (Nat × Nat × List Unit × Nat × Nat × Nat × Nat × Nat) × List Bool × List Int × List Int × Perturbation

set_option maxHeartbeats 1000000 in
theorem candidatePolynomialsFromResidues_polyT :
    PolyT (fun p : ResiduePairInput =>
      candidatePolynomialsFromResidues p.1.1 p.1.2.1 p.1.2.2.1.length p.1.2.2.2.1
        p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1 p.1.2.2.2.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  let P := ResiduePairInput
  let args (p : P) := p.1.2.2
  let low (p : P) (side : Bool) (localCoeffs : List Int) :=
    preliminaryCandidateCoefficients p.1.2.2.1.length p.1.2.2.2.1
      p.1.2.2.2.2.1 p.1.2.2.2.2.2.1 p.1.2.2.2.2.2.2.1 p.1.2.2.2.2.2.2.2 side p.2.1 localCoeffs
  have hp := PolyT.id' (α := P)
  have hdata := PolyT.fst hp
  have htail := PolyT.snd hp
  have hargs : PolyT args := PolyT.snd (PolyT.snd hdata)
  have hslots := PolyT.fst htail
  have hleft := PolyT.fst (PolyT.snd htail)
  have hright := PolyT.fst (PolyT.snd (PolyT.snd htail))
  have hlArgs : PolyT (fun p : P => (args p, false, p.2.1, p.2.2.1)) :=
    PolyT.prodMk hargs (PolyT.prodMk (PolyT.const false) (PolyT.prodMk hslots hleft))
  have hrArgs : PolyT (fun p : P => (args p, true, p.2.1, p.2.2.2.1)) :=
    PolyT.prodMk hargs (PolyT.prodMk (PolyT.const true) (PolyT.prodMk hslots hright))
  have hl : PolyT (fun p : P => low p false p.2.2.1) := PolyT.comp preliminaryCoefficients_polyT hlArgs
  have hr : PolyT (fun p : P => low p true p.2.2.2.1) := PolyT.comp preliminaryCoefficients_polyT hrArgs
  have hcorrection := PolyT.snd (PolyT.snd hargs)
  have hstep := PolyT.mul (PolyT.fst hcorrection) (PolyT.fst (PolyT.snd hcorrection))
  have hleading := PolyT.fst (PolyT.snd (PolyT.snd hcorrection))
  have hperturb := PolyT.snd (PolyT.snd (PolyT.snd htail))
  have hfinal := PolyT.prodMk (PolyT.fst hdata) (PolyT.prodMk (PolyT.fst (PolyT.snd hdata))
    (PolyT.prodMk hstep (PolyT.prodMk hleading (PolyT.prodMk hslots (PolyT.prodMk hl (PolyT.prodMk hr hperturb))))))
  exact (PolyT.comp correctedCandidatePair_polyT hfinal).congr (fun _ => rfl)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
