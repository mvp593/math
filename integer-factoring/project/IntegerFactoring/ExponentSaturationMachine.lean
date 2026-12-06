/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.LcmMachine
import IntegerFactoring.ExponentSplitter
import ToTuring.Lib.Unary

namespace IntegerFactoring

open Groundwork

/-- The unary word supplies the index cap. Each listed integer fits in that cap. -/
def saturationIndices (cap : List Unit) : List ℕ :=
  (List.range cap.length).map (· + 1)

theorem mem_saturationIndices {cap : List Unit} {j : ℕ} (hj : 1 ≤ j) (hcap : j ≤ cap.length) :
    j ∈ saturationIndices cap := by
  apply List.mem_map.mpr
  refine ⟨j - 1, List.mem_range.mpr (by omega), by omega⟩

theorem saturationIndices_ne_zero {cap : List Unit} {j : ℕ} (hj : j ∈ saturationIndices cap) :
    j ≠ 0 := by
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hj
  omega

theorem saturationIndices_polyT : PolyT saturationIndices := by
  unfold saturationIndices
  exact PolyT.map (f := fun (_ : List Unit) j => j + 1)
    (PolyT.add (PolyT.snd PolyT.id') (PolyT.const 1)) (PolyT.range (Unary.of_length PolyT.id'))

theorem verifyOrder_polyT : PolyT (fun p : ℕ × ℕ × ℕ => verifyOrder p.1 p.2) := by
  unfold verifyOrder
  have exponent := PolyT.snd (PolyT.snd (PolyT.id' (α := Nat × Nat × Nat)))
  exact PolyT.decide_and (PolyT.decide_ne exponent (PolyT.const 0))
    (PolyT.decide_eq modularPower_polyT (PolyT.const 1))

def verifiedOrders (n : ℕ) (records : List (ℕ × ℕ)) : List ℕ :=
  (records.filter (verifyOrder n)).map Prod.snd

theorem verifiedOrders_mem_of_record {n : ℕ} {q : ℕ × ℕ} {records : List (ℕ × ℕ)}
    (hq : q ∈ records) (hverified : verifyOrder n q = true) :
    q.2 ∈ verifiedOrders n records :=
  List.mem_map.mpr ⟨q, List.mem_filter.mpr ⟨hq, hverified⟩, rfl⟩

theorem verifiedOrders_ne_zero {n e : ℕ} {records : List (ℕ × ℕ)}
    (he : e ∈ verifiedOrders n records) : e ≠ 0 := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp he
  have hc := (List.mem_filter.mp hq).2
  exact (of_decide_eq_true hc).1

theorem verifiedOrders_polyT : PolyT (fun p : ℕ × List (ℕ × ℕ) => verifiedOrders p.1 p.2) := by
  let P := Nat × List (Nat × Nat)
  let S := P × (Nat × Nat)
  have tick := PolyT.id' (α := S)
  have hverify : PolyT (fun q : S => verifyOrder q.1.1 q.2) :=
    PolyT.comp verifyOrder_polyT (PolyT.prodMk (PolyT.fst (PolyT.fst tick)) (PolyT.snd tick))
  have records := PolyT.snd (PolyT.id' (α := P))
  exact PolyT.map (f := fun (_ : P) (q : Nat × Nat) => q.2) (PolyT.snd (PolyT.snd tick))
    (PolyT.filter (f := fun (p : P) q => verifyOrder p.1 q) hverify records)

def verifiedSaturatedExponent (n : ℕ) (records : List (ℕ × ℕ)) (cap : List Unit) : ℕ :=
  saturateExponent (verifiedOrders n records) (saturationIndices cap)

theorem verifiedSaturatedExponent_ne_zero (n : ℕ) (records : List (ℕ × ℕ)) (cap : List Unit) :
    verifiedSaturatedExponent n records cap ≠ 0 :=
  saturateExponent_ne_zero _ _ (fun _ => verifiedOrders_ne_zero) (fun _ => saturationIndices_ne_zero)

theorem verifiedSaturatedExponent_annihilates {n : ℕ} {q : ℕ × ℕ} {records : List (ℕ × ℕ)}
    (cap : List Unit) (hn : 1 < n) (hq : q ∈ records) (hverified : verifyOrder n q = true) :
    q.1 ^ verifiedSaturatedExponent n records cap % n = 1 := by
  exact saturateExponent_annihilates _ hn (verifiedOrders_mem_of_record hq hverified)
    (verifyOrder_pow (by omega) hverified)

private theorem foldLcmFrom_polyT (seed : Nat) : PolyT (foldLcm seed) :=
  (PolyT.comp (f := fun p : Nat × List Nat => foldLcm p.1 p.2)
    foldLcm_polyT (PolyT.prodMk (PolyT.const seed) PolyT.id')).congr (fun _ => rfl)

private abbrev SaturationInput := Nat × List (Nat × Nat) × List Unit

private theorem orderLcm_polyT : PolyT (fun p : SaturationInput => foldLcm 2 (verifiedOrders p.1 p.2.1)) := by
  have input := PolyT.id' (α := SaturationInput)
  have orders := PolyT.comp verifiedOrders_polyT (PolyT.prodMk (PolyT.fst input) (PolyT.fst (PolyT.snd input)))
  exact (PolyT.comp (f := foldLcm 2) (foldLcmFrom_polyT 2) orders).congr (fun _ => rfl)

private theorem indexLcm_polyT : PolyT (fun p : SaturationInput => foldLcm 1 (saturationIndices p.2.2)) := by
  have input := PolyT.id' (α := SaturationInput)
  have indices := PolyT.comp saturationIndices_polyT (PolyT.snd (PolyT.snd input))
  exact (PolyT.comp (f := foldLcm 1) (foldLcmFrom_polyT 1) indices).congr (fun _ => rfl)

theorem verifiedSaturatedExponent_polyT :
    PolyT (fun p : SaturationInput => verifiedSaturatedExponent p.1 p.2.1 p.2.2) :=
  (PolyT.mul orderLcm_polyT indexLcm_polyT).congr (fun _ => rfl)

/-- The arithmetic backend called when candidate search returns order evidence. -/
def splitFromVerifiedOrders (n : ℕ) (records : List (ℕ × ℕ))
    (cap : List Unit) (bases : List ℕ) : Option ℕ :=
  splitFromExponent n (verifiedSaturatedExponent n records cap) bases

theorem splitFromVerifiedOrders_sound {n d : ℕ} {records : List (ℕ × ℕ)}
    {cap : List Unit} {bases : List ℕ}
    (h : splitFromVerifiedOrders n records cap bases = some d) :
    2 ≤ d ∧ d < n ∧ d ∣ n :=
  splitFromExponent_sound h

theorem splitFromVerifiedOrders_polyT :
    PolyT (fun p : ℕ × List (ℕ × ℕ) × List Unit × List ℕ =>
      splitFromVerifiedOrders p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  have input := PolyT.id' (α := Nat × List (Nat × Nat) × List Unit × List Nat)
  have number := PolyT.fst input
  have records := PolyT.fst (PolyT.snd input)
  have lengths := PolyT.snd (PolyT.snd input)
  have exponent := PolyT.comp verifiedSaturatedExponent_polyT
    (PolyT.prodMk number (PolyT.prodMk records (PolyT.fst lengths)))
  exact (PolyT.comp (f := fun p : Nat × Nat × List Nat => splitFromExponent p.1 p.2.1 p.2.2)
    splitFromExponent_polyT (PolyT.prodMk number (PolyT.prodMk exponent (PolyT.snd lengths)))).congr (fun _ => rfl)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
