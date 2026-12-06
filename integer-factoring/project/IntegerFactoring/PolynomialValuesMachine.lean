/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.PolynomialValues
import ToTuring.Lib.Int

namespace IntegerFactoring

open Groundwork

private theorem abs_le_pow_encoded (z : ℤ) : z.natAbs ≤ 2 ^ len z := by
  have hs : z.natAbs.size ≤ len z := by rw [len_int]; omega
  exact (Nat.lt_size_self z.natAbs).le.trans (Nat.pow_le_pow_right (by decide) hs)

theorem polynomialValueDerivative_polyT :
    PolyT (fun p : ℤ × List ℤ => polynomialValueDerivative p.1 p.2) := by
  unfold polynomialValueDerivative
  let P := ℤ × List ℤ
  let Q := P × Int × (Int × Int)
  have hq := PolyT.id' (α := Q)
  have x := PolyT.fst (PolyT.fst hq)
  have a := PolyT.fst (PolyT.snd hq)
  have value := PolyT.fst (PolyT.snd (PolyT.snd hq))
  have derivative := PolyT.snd (PolyT.snd (PolyT.snd hq))
  have hstep : PolyT (fun q : Q => valueDerivativeStep q.1.1 q.2.1 q.2.2) :=
    PolyT.prodMk (PolyT.addZ a (PolyT.mulZ x value)) (PolyT.addZ value (PolyT.mulZ x derivative))
  refine PolyT.foldr (l := fun p : P => p.2) (a := fun _ => ((0, 0) : ℤ × ℤ))
    (g := fun p a s => valueDerivativeStep p.1 a s) (PolyT.snd PolyT.id') (PolyT.const (0, 0)) hstep ?_
  refine ⟨fun b => 6 * ((b + 2) * b + 1) + 12,
      ((PB.const 6).mul (((PB.id'.add (PB.const 2)).mul PB.id').add (PB.const 1))).add
        (PB.const 12), ?_⟩
  intro p k
  have hp : len p.1 ≤ len p ∧ len p.2 ≤ len p := by
    rw [show len p = len p.1 + len p.2 + 2 from len_pair p.1 p.2]
    omega
  have hbits (z : ℤ) (hz : len z ≤ len p) : z.natAbs ≤ 2 ^ len p :=
    (abs_le_pow_encoded z).trans (Nat.pow_le_pow_right (by decide) hz)
  have hcoeff (z : ℤ) (hz : z ∈ p.2.drop k) : z.natAbs ≤ 2 ^ len p :=
    hbits z ((len_le_of_mem (List.mem_of_mem_drop hz)).trans hp.2)
  have hlength : (p.2.drop k).length ≤ len p := by
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans ((length_le_len p.2).trans hp.2)
  let result := polynomialValueDerivative p.1 (p.2.drop k)
  have hb := polynomialValueDerivative_bitBound p.1 (p.2.drop k) (len p) (len p)
    (hbits p.1 hp.1) hcoeff hlength
  have hv := Nat.size_le.mpr hb.1
  have hd := Nat.size_le.mpr hb.2
  change len (result.1, result.2) ≤ 6 * ((len p + 2) * len p + 1) + 12
  rw [len_pair result.1 result.2, len_int result.1, len_int result.2]
  change result.1.natAbs.size ≤ _ at hv
  change result.2.natAbs.size ≤ _ at hd
  omega

theorem polynomialValue_polyT : PolyT (fun p : Int × List Int => polynomialValue p.1 p.2) :=
  (PolyT.fst polynomialValueDerivative_polyT).congr (fun p => polynomialValueDerivative_value p.1 p.2)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
