/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicRoundingMachine
import IntegerFactoring.HelmertProjection
import IntegerFactoring.RelationArithmeticMachine
import ToTuring.Lib.Unary

namespace IntegerFactoring

open Groundwork

private theorem helmertBisectStep_polyT :
    PolyT (fun p : Nat × Nat × (Nat × Nat) => helmertBisectStep p.1 p.2.1 p.2.2) := by
  unfold helmertBisectStep helmertSquare
  fun_prop

private abbrev HelmertWeightInput := Nat × List Bool

private def helmertScale (p : HelmertWeightInput) : Nat := 2 ^ p.2.length

private def helmertSlots (p : HelmertWeightInput) : List Bool := true :: p.2

private theorem helmertPrefix_len (p : HelmertWeightInput) (i : Nat) :
    len (((helmertSlots p).take i).foldl
      (fun q _ => helmertBisectStep p.1 (helmertScale p * helmertScale p) q) (0, helmertScale p + 1)) ≤
      6 * len p + 20 := by
  rw [helmertBisect_foldl]
  let q := helmertBisect p.1 (helmertScale p * helmertScale p) ((helmertSlots p).take i).length
    (0, helmertScale p + 1)
  have hb := helmertBisect_magnitude p.1 (helmertScale p * helmertScale p) ((helmertSlots p).take i).length
    (0, helmertScale p + 1) (helmertScale p + 1) (Nat.zero_le _) (Nat.le_refl _)
  have hsize (n : Nat) (hn : n ≤ helmertScale p + 1) : n.size ≤ p.2.length + 2 := by
    apply Nat.size_le.mpr
    rw [Nat.pow_add]
    have hp := Nat.two_pow_pos p.2.length
    unfold helmertScale at hn
    omega
  have hl : p.2.length ≤ len p := by
    rw [len_pair p.1 p.2]
    have := length_le_len p.2
    omega
  have h₁ := hsize q.1 hb.1
  have h₂ := hsize q.2 hb.2
  change len (q.1, q.2) ≤ 6 * len p + 20
  rw [len_pair q.1 q.2, len_nat q.1, len_nat q.2]
  omega

private theorem helmertWeight_from_slots (p : HelmertWeightInput) :
    ((helmertSlots p).foldl
      (fun q _ => helmertBisectStep p.1 (helmertScale p * helmertScale p) q) (0, helmertScale p + 1)).1 =
      helmertWeight p.1 p.2.length := by
  rw [helmertBisect_foldl] <;> rfl

private theorem helmertScale_polyT : PolyT helmertScale :=
  PolyT.two_pow (Unary.of_length (PolyT.snd (PolyT.id' (α := HelmertWeightInput))))

private theorem helmertSlots_polyT : PolyT helmertSlots :=
  PolyT.cons' (PolyT.const true) (PolyT.snd (PolyT.id' (α := HelmertWeightInput)))

private theorem helmertSeed_polyT :
    PolyT (fun p : HelmertWeightInput => ((0 : Nat), helmertScale p + 1)) :=
  PolyT.prodMk (PolyT.const 0) (PolyT.add helmertScale_polyT (PolyT.const 1))

private abbrev HelmertTickInput := HelmertWeightInput × (Nat × Nat) × Bool

private def helmertTickArgs (q : HelmertTickInput) : Nat × Nat × (Nat × Nat) :=
  (q.1.1, helmertScale q.1 * helmertScale q.1, q.2.1)

private theorem helmertTickArgs_polyT : PolyT helmertTickArgs := by
  have hq := PolyT.id' (α := HelmertTickInput)
  have hctx := PolyT.fst hq
  have hscale := PolyT.comp helmertScale_polyT hctx
  exact PolyT.prodMk (PolyT.fst hctx) (PolyT.prodMk (PolyT.mul hscale hscale) (PolyT.fst (PolyT.snd hq)))

set_option maxHeartbeats 800000 in
private theorem helmertTick_polyT :
    PolyT (fun q : HelmertTickInput =>
      helmertBisectStep q.1.1 (helmertScale q.1 * helmertScale q.1) q.2.1) :=
  (PolyT.comp (f := fun p : Nat × Nat × (Nat × Nat) => helmertBisectStep p.1 p.2.1 p.2.2)
    helmertBisectStep_polyT helmertTickArgs_polyT).congr (fun _ => rfl)

private theorem helmertFold_polyT :
    PolyT (fun p : HelmertWeightInput => (helmertSlots p).foldl
      (fun q _ => helmertBisectStep p.1 (helmertScale p * helmertScale p) q) (0, helmertScale p + 1)) :=
  PolyT.foldl (l := helmertSlots) (a := fun p => (0, helmertScale p + 1))
    (g := fun p q _ => helmertBisectStep p.1 (helmertScale p * helmertScale p) q)
    helmertSlots_polyT helmertSeed_polyT helmertTick_polyT
    ⟨_, ((PB.const 6).mul PB.id').add (PB.const 20), helmertPrefix_len⟩

theorem helmertWeight_polyT :
    PolyT (fun p : HelmertWeightInput => helmertWeight p.1 p.2.length) :=
  (PolyT.fst helmertFold_polyT).congr helmertWeight_from_slots

set_option maxHeartbeats 1000000 in
theorem helmertWeightsFrom_polyT :
    PolyT (fun p : Nat × List Bool × List Unit => helmertWeightsFrom p.1 p.2.1.length p.2.2.length) := by
  let P := Nat × List Bool × List Unit
  let Q := P × Nat
  have hq := PolyT.id' (α := Q)
  have hbase : PolyT (fun q : Q => q.1.1) := PolyT.fst (PolyT.fst hq)
  have hbits : PolyT (fun q : Q => q.1.2.1) := PolyT.fst (PolyT.snd (PolyT.fst hq))
  have hi : PolyT (fun q : Q => (q.1.1 + q.2, q.1.2.1)) :=
    PolyT.prodMk (PolyT.add hbase (PolyT.snd hq)) hbits
  have hweight : PolyT (fun q : Q => helmertWeight (q.1.1 + q.2) q.1.2.1.length) :=
    PolyT.comp helmertWeight_polyT hi
  have ht : PolyT (fun p : P => p.2.2) := PolyT.snd (PolyT.snd PolyT.id')
  have hindices : PolyT (fun p : P => List.range p.2.2.length) :=
    PolyT.range (Unary.of_length ht)
  have hf : PolyT (fun p : P =>
      (List.range p.2.2.length).map (fun j => helmertWeight (p.1 + j) p.2.1.length)) :=
    PolyT.map (f := fun (p : P) j => helmertWeight (p.1 + j) p.2.1.length) hweight hindices
  apply hf.congr
  intro p
  apply List.ext_getElem?
  intro j
  by_cases hj : j < p.2.2.length
  · rw [helmertWeightsFrom_getElem? _ _ _ _ hj, List.getElem?_map, List.getElem?_range hj] <;> rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hj),
      List.getElem?_eq_none (by simpa only [helmertWeightsFrom_length] using Nat.le_of_not_lt hj)]

private theorem helmertContrasts_eq_map (xs : List Int) :
    helmertContrasts xs = (List.range (xs.length - 1)).map (fun j =>
      (xs.take (j + 1)).sum - Int.ofNat (j + 1) * xs[j + 1]?.getD 0) := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j + 1 < xs.length
  · have hi : j < xs.length - 1 := by omega
    simp only [helmertContrasts_getElem? _ _ hj, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, List.getElem?_eq_getElem hj, Option.getD_some]
  · have hi : xs.length - 1 ≤ j := by omega
    rw [List.getElem?_eq_none (by simpa only [helmertContrasts_length] using hi),
      List.getElem?_eq_none (by simpa using hi)]

private theorem helmertContrasts_polyT : PolyT helmertContrasts := by
  have hl : Unary (fun xs : List Int => xs.length) := Unary.of_length PolyT.id'
  have hn : Unary (fun xs : List Int => xs.length - 1) :=
    Unary.of_le hl (PolyT.sub hl.poly (PolyT.const 1)) (fun _ => Nat.sub_le ..)
  have hp := PolyT.id' (α := List Int × Nat)
  have hx := PolyT.fst hp
  have hj := PolyT.add (PolyT.snd hp) (PolyT.const 1)
  have hs := PolyT.comp intListSum_polyT (PolyT.take hj hx)
  have hv := PolyT.optionGetD (PolyT.getElem? hx hj) (PolyT.const (0 : Int))
  have h := PolyT.map (f := fun (xs : List Int) j =>
    (xs.take (j + 1)).sum - Int.ofNat (j + 1) * xs[j + 1]?.getD 0)
    (PolyT.subZ hs (PolyT.mulZ (PolyT.natCast hj) hv)) (PolyT.range hn)
  exact h.congr (fun xs => (helmertContrasts_eq_map xs).symm)

private abbrev HelmertProjectionInput := List Nat × List Int × List Bool

private theorem helmertProjectEntry_polyT :
    PolyT (fun q : HelmertProjectionInput × Int × Nat =>
      helmertProjectEntry q.2.1 q.2.2 q.1.2.2.length) := by
  let Q := HelmertProjectionInput × Int × Nat
  have hq := PolyT.id' (α := Q)
  have hbits : PolyT (fun q : Q => q.1.2.2) := PolyT.snd (PolyT.snd (PolyT.fst hq))
  have hscale : PolyT (fun q : Q => 2 ^ q.1.2.2.length) :=
    PolyT.two_pow (Unary.of_length hbits)
  have hvalue : PolyT (fun q : Q => q.2.1 * Int.ofNat q.2.2) :=
    PolyT.mulZ (PolyT.fst (PolyT.snd hq)) (PolyT.natCast (PolyT.snd (PolyT.snd hq)))
  have hargs : PolyT (fun q : Q => (q.2.1 * Int.ofNat q.2.2, 2 ^ q.1.2.2.length, ([] : List Bool))) :=
    PolyT.prodMk hvalue (PolyT.prodMk hscale (PolyT.const []))
  exact (PolyT.comp roundDyadic_polyT hargs).congr (fun _ => rfl)

theorem projectHelmert_polyT :
    PolyT (fun p : List Nat × List Int × List Bool => projectHelmert p.1 p.2.1 p.2.2.length) := by
  let P := HelmertProjectionInput
  have hid := PolyT.id' (α := P)
  have hl : PolyT (fun p : P => helmertContrasts p.2.1) :=
    PolyT.comp helmertContrasts_polyT (PolyT.fst (PolyT.snd hid))
  have hz : PolyT (fun p : P => (helmertContrasts p.2.1).zip p.1) :=
    PolyT.zip hl (PolyT.fst hid)
  have hm := PolyT.map (f := fun (p : P) (q : Int × Nat) => helmertProjectEntry q.1 q.2 p.2.2.length)
    helmertProjectEntry_polyT hz
  apply hm.congr
  intro p
  unfold projectHelmert
  generalize helmertContrasts p.2.1 = cs
  generalize p.1 = ws
  induction cs generalizing ws with
  | nil => rfl
  | cons c cs ih =>
    cases ws with
    | nil => rfl
    | cons w ws => simp only [List.zip_cons_cons, List.map_cons, List.zipWith_cons_cons, ih]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
