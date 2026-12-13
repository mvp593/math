/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedHeaderProducer
import AdaptiveWalshRectangleSchedule
import AdaptiveWalshEmittedSweep

/-! # Tape-bounded parameter setup and coefficient word generators

Provides:
1. Explicit domination lemmas bounding all Walsh rectangle geometry counts by
   `walshWireScale k = walshBatchWidth k + k`.
2. A tape-bounded parameter setup producing `(walshChargedHeaderAt k, tally (walshRectangleWordWidth (walshHalfLabels k)))`
   from `tally k` in polynomial time and space in `walshWireScale k + 1`.
3. Choice-free `Poly` tape algorithms generating the exact `HermiteFraction`
   coefficient tables `walshChargedCoefficientWord` and `walshFreeCoefficientWord`.
-/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.LinearAlgebra.FiniteFourier
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Staff
open private walshPackFraction from AdaptiveWalshRectangleCoefficientWords
open private clog2_realizes sqrt_realizes max_realizes from AdaptiveWalshEmittedSweep

/-! ## Section 1: Scale and parameter domination bounds -/

/-- Common polynomial scale for all Walsh rectangle wire producers. -/
def walshWireScale (k : ℕ) : ℕ :=
  walshBatchWidth k + k

/-- The unary `(L, (b, t))` charged header at address width `k`. -/
def walshChargedHeaderAt (k : ℕ) : WalshChargedHeader :=
  (tally (2 * walshHalfLabels k),
    (tally (walshAlphabetExponent k), tally (walshHalfLabels k)))

/-- The unary `(L, (b, t))` header paired with the unary coefficient word width. -/
def walshWireParamsAt (k : ℕ) : WalshChargedHeader × Tally :=
  (walshChargedHeaderAt k, tally (walshRectangleWordWidth (walshHalfLabels k)))

theorem walshChargedCount_le_batch (k : ℕ) :
    2 ^ (2 * walshHalfLabels k) * (2 ^ walshAlphabetExponent k) ^ walshHalfLabels k ≤
      walshBatchWidth k := by
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  have hb2 : 2 ≤ b := Nat.le_add_right _ _
  have hbase : 2 ^ 2 ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb2
  have hpow : 2 ^ (2 * m) ≤ (2 ^ b) ^ m := by
    simpa only [← pow_mul] using Nat.pow_le_pow_left hbase m
  have h1 : 2 ^ (2 * m) * (2 ^ b) ^ m ≤ (2 ^ b) ^ (2 * m) := by
    calc
      2 ^ (2 * m) * (2 ^ b) ^ m ≤ (2 ^ b) ^ m * (2 ^ b) ^ m := Nat.mul_le_mul_right _ hpow
      _ = (2 ^ b) ^ (2 * m) := by rw [← pow_add]; congr 1; omega
  have hpos : 0 < walshShiftCount k := by unfold walshShiftCount; positivity
  exact h1.trans (Nat.le_mul_of_pos_left _ hpos)

theorem walshFreeCount_le_batch (k : ℕ) :
    (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) *
      (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) ≤ walshBatchWidth k := by
  let e := walshQueryExponent k
  let m := walshHalfLabels k
  let b := walshAlphabetExponent k
  have he : 1 ≤ e := Nat.two_pow_pos _
  have hm : 1 ≤ m ∧ m ≤ e := ⟨le_max_left _ _, (walshHalfLabels_bounds k).1⟩
  have hb : b ≤ e + 4 := by
    have h := (walshLabelAlphabet_bounds k).2
    change 2 * m * b ≤ 6 * m + 2 * (e + 1) at h
    by_contra hnot
    have hbe : e + 5 ≤ b := by omega
    have hprod := Nat.mul_le_mul_left m hbe
    nlinarith [h, hprod, hm.1, he]
  have hbpow : 1 + b ≤ 2 ^ (e + 2) := by
    have hs : ∀ z, 1 ≤ z → z + 5 ≤ 2 ^ (z + 2) := by
      intro z
      induction z with
      | zero => intro hz; omega
      | succ z ih =>
        intro hz
        by_cases hz0 : z = 0
        · subst z; norm_num
        · have hp := ih (by omega); rw [pow_succ]; omega
    have := hs e he
    omega
  have shiftEq : walshShiftCount k = 2 ^ (6 * (e + 1) ^ 2) := by
    dsimp [walshShiftCount, walshShiftMoment, walshShiftDegree, e]
    rw [walshQueryCount_clog, ← pow_mul]
    congr 1; ring
  have hfactor : (1 + b) ^ (2 * m) ≤ walshShiftCount k := by
    rw [shiftEq]
    calc
      (1 + b) ^ (2 * m) ≤ (2 ^ (e + 2)) ^ (2 * e) :=
        (Nat.pow_le_pow_left hbpow _).trans
          (Nat.pow_le_pow_right (by positivity : 0 < 2 ^ (e + 2)) (Nat.mul_le_mul_left 2 hm.2))
      _ = 2 ^ ((e + 2) * (2 * e)) := by rw [← pow_mul]
      _ ≤ 2 ^ (6 * (e + 1) ^ 2) := by
        apply Nat.pow_le_pow_right (by decide)
        nlinarith
  calc
    (2 ^ b) ^ (2 * m) * (1 + b) ^ (2 * m) ≤ (2 ^ b) ^ (2 * m) * walshShiftCount k :=
      Nat.mul_le_mul_left _ hfactor
    _ = walshBatchWidth k := by rw [walshBatchWidth, Nat.mul_comm]

theorem walshTwoPowTwoHalfLabels_le_batch (k : ℕ) :
    2 ^ (2 * walshHalfLabels k) ≤ walshBatchWidth k :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans (walshChargedCount_le_batch k)

theorem walshChargedAssignCount_le_batch (k : ℕ) :
    (2 ^ walshAlphabetExponent k) ^ walshHalfLabels k ≤ walshBatchWidth k :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans (walshChargedCount_le_batch k)

theorem walshLabelCount_le_batch (k : ℕ) :
    (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) ≤ walshBatchWidth k :=
  (Nat.le_mul_of_pos_right _ (by positivity)).trans (walshFreeCount_le_batch k)

theorem walshCutCount_le_batch (k : ℕ) :
    (1 + walshAlphabetExponent k) ^ (2 * walshHalfLabels k) ≤ walshBatchWidth k :=
  (Nat.le_mul_of_pos_left _ (by positivity)).trans (walshFreeCount_le_batch k)

theorem walshTwoHalfLabels_le_batch (k : ℕ) :
    2 * walshHalfLabels k ≤ walshBatchWidth k :=
  (Nat.lt_two_pow_self (n := 2 * walshHalfLabels k)).le.trans (walshTwoPowTwoHalfLabels_le_batch k)

theorem walshHalfLabels_le_batch (k : ℕ) :
    walshHalfLabels k ≤ walshBatchWidth k := by
  have := walshTwoHalfLabels_le_batch k
  omega

theorem walshAlphabetExponent_le_batch (k : ℕ) :
    walshAlphabetExponent k ≤ walshBatchWidth k := by
  have h1 : walshAlphabetExponent k ≤ 2 ^ walshAlphabetExponent k :=
    (Nat.lt_two_pow_self (n := walshAlphabetExponent k)).le
  have hm : 1 ≤ 2 * walshHalfLabels k := by
    have : 1 ≤ walshHalfLabels k := le_max_left _ _
    omega
  have h2 : 2 ^ walshAlphabetExponent k ≤ (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) := by
    calc
      2 ^ walshAlphabetExponent k = (2 ^ walshAlphabetExponent k) ^ 1 := (pow_one _).symm
      _ ≤ (2 ^ walshAlphabetExponent k) ^ (2 * walshHalfLabels k) :=
        Nat.pow_le_pow_right (Nat.two_pow_pos _) hm
  exact h1.trans (h2.trans (walshLabelCount_le_batch k))

theorem walshWordWidth_le_batch (k : ℕ) :
    walshRectangleWordWidth (walshHalfLabels k) ≤ walshBatchWidth k := by
  let m := walshHalfLabels k
  let q := walshQueryCount k
  have hclog : Nat.clog 2 (4 * m + 1) ≤ 4 * m + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := 4 * m + 1)).le
  have hWidth : walshRectangleWordWidth m ≤ 16 * (m + 1) ^ 2 := by
    have h := Nat.mul_le_mul_right m hclog
    unfold walshRectangleWordWidth
    nlinarith only [h]
  have hm : m + 1 ≤ q := by
    have h₁ := (walshHalfLabels_bounds k).1
    have h₂ := Nat.lt_two_pow_self (n := walshQueryExponent k)
    dsimp only [m, q, walshQueryCount]
    omega
  have hq : 2 ≤ q := by
    have h := Nat.two_pow_pos (walshQueryExponent k)
    dsimp only [q, walshQueryCount]
    omega
  have hCoeff : 16 * (m + 1) ^ 2 ≤ q ^ 6 := by
    have hq4 : 16 ≤ q ^ 4 := Nat.pow_le_pow_left hq 4
    simpa only [← pow_add] using Nat.mul_le_mul hq4 (Nat.pow_le_pow_left hm 2)
  have hshift : (2 : ℕ) ^ walshShiftMoment k ≤ walshShiftCount k := by
    have hdegree : 1 ≤ walshShiftDegree k :=
      Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < q)
    unfold walshShiftCount
    apply Nat.pow_le_pow_left
    change 2 ^ 1 ≤ 2 ^ walshShiftDegree k
    exact Nat.pow_le_pow_right (by decide) hdegree
  have hbatch : walshShiftCount k ≤ walshBatchWidth k := by
    unfold walshBatchWidth
    exact Nat.le_mul_of_pos_right _ (by positivity)
  exact hWidth.trans (hCoeff.trans ((walshQueryCount_pow_six_le k).trans (hshift.trans hbatch)))

/-! ## Section 2: Parameter setup from `tally k` in `walshWireScale` -/

open private clog2_realizes sqrt_realizes max_realizes from AdaptiveWalshEmittedSweep

private def walshWireRegime : Regime ℕ where
  scale := walshWireScale
  header k := send (tally k)
  gauge := by
    refine ⟨1, 4, fun k => ?_⟩
    change size (tally k) ≤ 4 * (walshBatchWidth k + k + 1) ^ 1
    simp only [size_tally, tally_length, pow_one]
    omega

/-- Compute the unary charged header `(2m, (b, m))` and coefficient word width
from `tally k` in polynomial time in `walshBatchWidth k + k + 1`. -/
theorem walshWireParamsSetup_task :
    Task.BT walshWireScale (fun k => send (tally k)) (fun k => send (walshWireParamsAt k)) := by
  let r := walshWireRegime
  have hk : Realizes r id := Regime.self
  have hbatchDom : Dom r.scale walshBatchWidth :=
    (Dom.base _).mono (fun k => by dsimp [r, walshWireRegime, walshWireScale]; omega)
  have hqDom : Dom r.scale walshQueryCount := by
    refine hbatchDom.mono (fun k => ?_)
    have h1 : walshQueryCount k ≤ walshShiftCount k := by
      have hq : walshQueryCount k ≤ 2 ^ walshShiftDegree k := Nat.le_pow_clog (by decide) _
      have hmom : 1 ≤ walshShiftMoment k := by have := walshShiftMoment_pos k; omega
      calc
        walshQueryCount k ≤ (2 ^ walshShiftDegree k) ^ 1 := by simpa using hq
        _ ≤ (2 ^ walshShiftDegree k) ^ walshShiftMoment k :=
          Nat.pow_le_pow_right (Nat.two_pow_pos _) hmom
    unfold walshBatchWidth
    exact h1.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have he : Realizes r walshQueryExponent := by
    have c1 := clog2_realizes ((Realizes.fix 2).plus hk)
    have c2 := clog2_realizes c1
    have exp := ((Realizes.fix 2).times c2).dividing (Realizes.fix 5)
    have fig := (Figure.natural 2).repeated exp
    exact fig.pay (hqDom.mono (fun k => by
      change walshQueryExponent k ≤ walshQueryCount k
      unfold walshQueryCount
      exact (Nat.lt_two_pow_self (n := walshQueryExponent k)).le.trans (Nat.le_add_left ..)))
  have hq : Realizes r walshQueryCount := by
    have p2 := ((Figure.natural 2).repeated he).pay (hqDom.mono (fun k => by
      unfold walshQueryCount; omega))
    exact (Realizes.fix 1).plus p2
  have hm : Realizes r walshHalfLabels := by
    have denom := clog2_realizes ((Realizes.fix 2).plus he)
    exact max_realizes (Realizes.fix 1) (sqrt_realizes (he.dividing denom))
  have h2m : Realizes r (fun k => 2 * walshHalfLabels k) := (Realizes.fix 2).times hm
  have hb : Realizes r walshAlphabetExponent := by
    have num := (clog2_realizes hq).plus (hm.minused (Realizes.fix 1))
    exact (Realizes.fix 2).plus (num.dividing hm)
  have hwidth : Realizes r (fun k => walshRectangleWordWidth (walshHalfLabels k)) := by
    have h4m1 := ((Realizes.fix 4).times hm).plus (Realizes.fix 1)
    exact ((clog2_realizes h4m1).times hm).plus (Realizes.fix 1)
  have out : r.Has walshWireParamsAt := (h2m.pair (hb.pair hm)).pair hwidth
  exact out

/-! ## Section 3: Exact `Poly` coefficient word generators -/

private theorem list_size_append {X : Type} [Codec X] (a b : List X) :
    size (a ++ b) = size a + size b - 1 := by
  induction a with
  | nil =>
    have hb := size_pos b
    simp [show size ([] : List X) = 1 from rfl]
  | cons x a ih =>
    have ha := size_pos a
    have hb := size_pos b
    rw [List.cons_append, size_cons, size_cons, ih]
    omega

private theorem resize_eq_phrase {w : Tally} {x : Word} (hx : Bits.value x < 2 ^ w.length) :
    resize (w, x) = Bits.phrase w.length (Bits.value x) := by
  have hsz : resize (w, x) = Bits.sized w.length x := by
    simp [resize, Bits.sized, cutLists, fill]
  rw [hsz]
  apply Bits.word_inject
  · rw [Bits.sized_length, Bits.phrase_length]
  · rw [Bits.value_phrase hx, Bits.sized_low, Nat.mod_eq_of_lt hx]

private theorem resize_length_eq (w : Tally) (x : Word) :
    (resize (w, x)).length = w.length := by
  rw [show resize (w, x) = Bits.sized w.length x by simp [resize, Bits.sized, cutLists, fill],
    Bits.sized_length]

private def gridPlusOne (a : Grid.S) : Grid.S :=
  Grid.plus (a, (false, [true]))

private def tallyToGrid (t : Tally) : Grid.S :=
  t.foldl (fun a _ => gridPlusOne a) (false, [])

private theorem gridPlusOne_value (a : Grid.S) :
    Grid.whole (gridPlusOne a) = Grid.whole a + 1 := by
  unfold gridPlusOne
  rw [Grid.plus_v]
  simp [Grid.whole, Grid.tag]

private theorem gridPlusOne_width (a : Grid.S) :
    (gridPlusOne a).2.length ≤ a.2.length + 2 := by
  unfold gridPlusOne Grid.plus
  by_cases h : a.1 = false
  · simp [h, Grid.takePlus, Bits.add_length]
  · cases e : Grid.borrow (a, (false, [true])) <;>
      simp [h, Grid.minusMax, e, Grid.takeSub, Bits.sub_length] <;> omega

private theorem tallyToGrid_spec (t : Tally) (a : Grid.S) :
    Grid.whole (t.foldl (fun x _ => gridPlusOne x) a) = Grid.whole a + t.length ∧
      (t.foldl (fun x _ => gridPlusOne x) a).2.length ≤ a.2.length + 2 * t.length := by
  induction t generalizing a with
  | nil => simp
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons]
    obtain ⟨hv, hw⟩ := ih (gridPlusOne a)
    have h1 := gridPlusOne_value a
    have h2 := gridPlusOne_width a
    exact ⟨by omega, by omega⟩

theorem tallyToGrid_value (t : Tally) :
    Grid.whole (tallyToGrid t) = t.length := by
  have h := (tallyToGrid_spec t (false, [])).1
  simpa [tallyToGrid, Grid.whole, Grid.tag] using h

private theorem tallyToGrid_poly : Poly tallyToGrid := by
  have step : Poly (fun p : Grid.S × Unit => gridPlusOne p.1) := by
    have prep : Easy (fun p : Grid.S × Unit => (p.1, (false, [true]))) := by fun_prop
    exact prep.poly.compose Grid.easy_plus.poly
  have fold := Poly.fold_left step 8 1 (by
    intro s qs hp
    have hqlen : qs.length ≤ size qs := by
      have := size_tally qs; omega
    have hlist : size qs ≤ size s.1 := by
      obtain ⟨tail, htail⟩ := hp
      rw [← htail]
      have := size_append_right qs tail
      have := size_pos tail
      omega
    have hw := (tallyToGrid_spec qs s.2).2
    have hsz : size (qs.foldl (fun x _ => gridPlusOne x) s.2) =
        2 * (qs.foldl (fun x _ => gridPlusOne x) s.2).2.length + 3 := by
      rw [Grid.sign_area]
    have hs2 : size s.2 = 2 * s.2.2.length + 3 := by
      rw [Grid.sign_area]
    have hs := size_prod s
    rw [hsz, pow_one]
    omega)
  have init : Easy (fun t : Tally => (t, ((false, []) : Grid.S))) := by fun_prop
  exact init.poly.compose fold

private def gridResize (p : Tally × Grid.S) : Grid.S :=
  let mag := resize (p.1, p.2.2)
  let sign := bif lt_ ([], mag) then p.2.1 else false
  (sign, mag)

private theorem gridResize_poly : Poly gridResize := by
  have mag : Poly (fun p : Tally × Grid.S => resize (p.1, p.2.2)) :=
    (Easy.fst.pair (Easy.snd.compose Easy.snd)).poly.compose (easy_resize Easy.identity).poly
  have ltPoly : Poly (fun q : Word × Word => lt_ q) := by fun_prop
  have nz : Poly (fun p : Tally × Grid.S => lt_ ([], resize (p.1, p.2.2))) :=
    ((Easy.const ([] : Word)).poly.pair mag).compose ltPoly
  have sign : Poly (fun p : Tally × Grid.S => bif lt_ ([], resize (p.1, p.2.2)) then p.2.1 else false) :=
    Poly.choose nz (Easy.snd.compose Easy.fst).poly (Easy.const false).poly
  exact sign.pair mag

private theorem gridResize_length (w : Tally) (s : Grid.S) :
    (gridResize (w, s)).2.length = w.length :=
  resize_length_eq w s.2

private theorem gridResize_spec {w : Tally} {s : Grid.S}
    (hs : (Grid.whole s).natAbs < 2 ^ w.length) :
    gridResize (w, s) = (decide (Grid.whole s < 0), Bits.phrase w.length (Grid.whole s).natAbs) ∧
      Grid.whole (gridResize (w, s)) = Grid.whole s := by
  rcases s with ⟨sgn, mag⟩
  have hmag : Bits.value mag = (Grid.whole (sgn, mag)).natAbs := by
    cases sgn <;> simp [Grid.whole, Grid.tag]
  have hlt : Bits.value mag < 2 ^ w.length := hmag ▸ hs
  have hres : resize (w, mag) = Bits.phrase w.length (Grid.whole (sgn, mag)).natAbs := by
    rw [resize_eq_phrase hlt, hmag]
  have hval : Bits.value (resize (w, mag)) = (Grid.whole (sgn, mag)).natAbs := by
    rw [hres, Bits.value_phrase hs]
  have hnz : lt_ ([], resize (w, mag)) = decide (0 < (Grid.whole (sgn, mag)).natAbs) := by
    rw [lt_r, hval]
    simp
  have hsign : (bif lt_ ([], resize (w, mag)) then sgn else false) =
      decide (Grid.whole (sgn, mag) < 0) := by
    rw [hnz]
    cases sgn
    · simp [Grid.whole, Grid.tag]
    · by_cases hv : Bits.value mag = 0
      · simp [Grid.whole, Grid.tag, hv]
      · have hp : 0 < Bits.value mag := Nat.pos_of_ne_zero hv
        simp [Grid.whole, Grid.tag, hp]
  have heq : gridResize (w, (sgn, mag)) =
      (decide (Grid.whole (sgn, mag) < 0), Bits.phrase w.length (Grid.whole (sgn, mag)).natAbs) := by
    unfold gridResize
    exact Prod.ext hsign hres
  refine ⟨heq, ?_⟩
  rw [heq]
  change Grid.tag (decide (Grid.whole (sgn, mag) < 0)) *
    (Bits.value (Bits.phrase w.length (Grid.whole (sgn, mag)).natAbs) : ℤ) = Grid.whole (sgn, mag)
  rw [Bits.value_phrase hs, Int.natCast_natAbs]
  by_cases hneg : Grid.whole (sgn, mag) < 0
  · simp [Grid.tag, hneg, abs_of_neg hneg]
  · simp [Grid.tag, hneg, abs_of_nonneg (le_of_not_gt hneg)]

/-- Produce `[tally 0, tally 1, ..., tally (n - 1)]` from `tally n`. -/
private def tallyRange (t : Tally) : List Tally :=
  (t.foldl (fun acc _ => (acc.1 ++ [acc.2], () :: acc.2)) ([], [])).1

private theorem tallyRange_fold (t : Tally) (xs : List Tally) (cur : Tally) :
    t.foldl (fun acc _ => (acc.1 ++ [acc.2], () :: acc.2)) (xs, cur) =
      (xs ++ (List.range t.length).map (fun i => tally (cur.length + i)),
        tally (cur.length + t.length)) := by
  induction t generalizing xs cur with
  | nil =>
    simp only [List.foldl_nil, List.length_nil, List.range_zero, List.map_nil, List.append_nil,
      Nat.add_zero]
    congr 1
    exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩
  | cons _ t ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hcur : (() :: cur).length = cur.length + 1 := by simp
    rw [ih (xs ++ [cur]) (() :: cur), hcur]
    have h1 : cur.length + 1 + t.length = cur.length + (t.length + 1) := by omega
    rw [h1]
    congr 1
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.append_assoc, List.cons_append,
      List.nil_append]
    congr 1
    simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]
    unfold tally
    exact List.eq_replicate_iff.mpr ⟨rfl, fun _ _ => rfl⟩

theorem tallyRange_eq (t : Tally) :
    tallyRange t = (List.range t.length).map tally := by
  unfold tallyRange
  rw [tallyRange_fold]
  simp

private theorem tallyRange_poly : Poly tallyRange := by
  have step : Easy (fun p : (List Tally × Tally) × Unit =>
      (p.1.1 ++ [p.1.2], () :: p.1.2)) := by fun_prop
  have fold := Poly.fold_left step.poly 8 2 (by
    intro s qs hp
    have hlist : size qs ≤ size s.1 := by
      obtain ⟨tail, htail⟩ := hp
      rw [← htail]
      have := size_append_right qs tail
      have := size_pos tail
      omega
    have hqlen : qs.length ≤ size qs := by have := size_tally qs; omega
    rw [tallyRange_fold]
    have hmap : size ((List.range qs.length).map (fun i => tally (s.2.2.length + i))) ≤
        qs.length * (2 * (s.2.2.length + qs.length) + 2) + 1 := by
      have haux : ∀ (n a : ℕ),
          size ((List.range n).map (fun i => tally (a + i))) ≤ n * (2 * (a + n) + 2) + 1 := by
        intro n
        induction n with
        | zero => intro a; simp
        | succ n ih =>
          intro a
          rw [List.range_succ, List.map_append, List.map_singleton]
          have h1 := list_size_append ((List.range n).map (fun i => tally (a + i))) [tally (a + n)]
          have h2 : size [tally (a + n)] = 2 * (a + n) + 3 := by
            simp only [size_cons, size_tally, tally_length, show size ([] : List Tally) = 1 from rfl]
          have h3 := ih a
          simp only [Nat.succ_mul, Nat.mul_add, Nat.mul_succ] at h3 ⊢
          omega
      exact haux qs.length s.2.2.length
    have hs := size_prod s
    have hs2 := size_prod s.2
    have hcur : s.2.2.length ≤ size s.2.2 := by have := size_tally s.2.2; omega
    have happ := list_size_append s.2.1 ((List.range qs.length).map (fun i => tally (s.2.2.length + i)))
    have hsum : s.2.2.length + qs.length ≤ size s := by omega
    have hprod : qs.length * (2 * (s.2.2.length + qs.length) + 2) ≤
        size s * (2 * size s + 2) := Nat.mul_le_mul (by omega) (by omega)
    rw [size_prod, size_tally, tally_length]
    dsimp only
    rw [happ]
    have hlinear : size s.2.1 + size (List.map (fun i => tally (s.2.2.length + i))
        (List.range qs.length)) - 1 + (2 * (s.2.2.length + qs.length) + 1) + 1 ≤
        size s * (2 * size s + 2) + 3 * size s + 3 := by omega
    exact hlinear.trans (by nlinarith))
  have init : Easy (fun t : Tally => (t, (([] : List Tally), ([] : Tally)))) := by fun_prop
  exact (init.poly.compose fold).compose Easy.fst.poly

/-! ### Denominator word generator -/

private def denomStep (p : (Tally × Word) × Tally) : Tally × Word :=
  let width := p.1.1
  let acc := p.1.2
  let factor := (tallyToGrid (() :: () :: p.2 ++ p.2)).2
  (width, resize (width, Carry.times0 (acc, factor)))

private theorem denomStep_poly : Poly denomStep := by
  have w : Easy (fun p : (Tally × Word) × Tally => p.1.1) := by fun_prop
  have acc : Easy (fun p : (Tally × Word) × Tally => p.1.2) := by fun_prop
  have twoS : Easy (fun p : (Tally × Word) × Tally => () :: () :: p.2 ++ p.2) := by fun_prop
  have factor : Poly (fun p : (Tally × Word) × Tally => (tallyToGrid (() :: () :: p.2 ++ p.2)).2) :=
    (twoS.poly.compose tallyToGrid_poly).compose Easy.snd.poly
  have prod : Poly (fun p : (Tally × Word) × Tally =>
      Carry.times0 (p.1.2, (tallyToGrid (() :: () :: p.2 ++ p.2)).2)) :=
    (acc.poly.pair factor).compose Carry.polyTime
  have resized := (w.poly.pair prod).compose (easy_resize Easy.identity).poly
  exact w.poly.pair resized

/-- Compute `Bits.phrase width.length (walshRectangleDenominator m.length)` on tape. -/
def walshDenominatorWire (p : Tally × Tally) : Word :=
  ((tallyRange p.1).foldl (fun acc s => denomStep (acc, s)) (p.2, resize (p.2, [true]))).2

private theorem walshDenominatorWire_fold (n : ℕ) (w : Tally)
    (hw : ∀ s ≤ n, walshRectangleDenominator s < 2 ^ w.length) :
    ((List.range n).map tally).foldl (fun acc s => denomStep (acc, s)) (w, resize (w, [true])) =
      (w, Bits.phrase w.length (walshRectangleDenominator n)) := by
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldl_nil, walshRectangleDenominator]
    congr 1
    have h1 : Bits.value [true] < 2 ^ w.length := by
      have h0 := hw 0 le_rfl
      simpa [walshRectangleDenominator] using h0
    simpa [Bits.value] using resize_eq_phrase (w := w) (x := [true]) h1
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih (fun s hs => hw s (Nat.le_succ_of_le hs))]
    unfold denomStep
    dsimp only
    congr 1
    have hfVal : Bits.value (tallyToGrid (() :: () :: tally n ++ tally n)).2 = 2 * (n + 1) := by
      have hg := tallyToGrid_value (() :: () :: tally n ++ tally n)
      have hlen : (() :: () :: tally n ++ tally n).length = 2 * (n + 1) := by simp; omega
      rw [hlen] at hg
      rcases hg' : tallyToGrid (() :: () :: tally n ++ tally n) with ⟨sgn, mag⟩
      rw [hg'] at hg
      cases sgn
      · simp [Grid.whole, Grid.tag] at hg
        exact_mod_cast hg
      · simp [Grid.whole, Grid.tag] at hg
        omega
    have hprev : Bits.value (Bits.phrase w.length (walshRectangleDenominator n)) =
        walshRectangleDenominator n :=
      Bits.value_phrase (hw n (Nat.le_succ n))
    have hmul : Bits.value (Carry.times0 (Bits.phrase w.length (walshRectangleDenominator n),
        (tallyToGrid (() :: () :: tally n ++ tally n)).2)) = walshRectangleDenominator (n + 1) := by
      rw [Carry.tm_value, hprev, hfVal, walshRectangleDenominator]
    rw [resize_eq_phrase (hmul ▸ hw (n + 1) le_rfl), hmul]

theorem walshDenominatorWire_eq (m width : Tally)
    (hw : ∀ s ≤ m.length, walshRectangleDenominator s < 2 ^ width.length) :
    walshDenominatorWire (m, width) = Bits.phrase width.length (walshRectangleDenominator m.length) := by
  unfold walshDenominatorWire
  rw [tallyRange_eq, walshDenominatorWire_fold m.length width hw]

theorem walshDenominatorWire_poly : Poly walshDenominatorWire := by
  have fold := Poly.fold_left denomStep_poly 8 1 (by
    intro s qs _
    have hw : ∀ (l : List Tally) (acc : Tally × Word),
        (l.foldl (fun a x => denomStep (a, x)) acc).1 = acc.1 ∧
          (l.foldl (fun a x => denomStep (a, x)) acc).2.length =
            if l = [] then acc.2.length else acc.1.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x l ih =>
        intro acc
        simp only [List.foldl_cons, List.cons_ne_nil, ↓reduceIte]
        have h := ih (denomStep (acc, x))
        refine ⟨h.1, ?_⟩
        rw [h.2]
        by_cases hl : l = []
        · simp [hl, denomStep, resize_length_eq]
        · simp [hl, denomStep]
    obtain ⟨h1, h2⟩ := hw qs s.2
    rw [size_prod, h1, size_word, h2]
    have hs := size_prod s
    have hs2 := size_prod s.2
    have hacc : size s.2.2 = 2 * s.2.2.length + 1 := size_word s.2.2
    have hwlen : size s.2.1 = 2 * s.2.1.length + 1 := size_tally s.2.1
    split_ifs <;> rw [pow_one] <;> omega)
  have rng : Poly (fun p : Tally × Tally => tallyRange p.1) :=
    Easy.fst.poly.compose tallyRange_poly
  have init : Poly (fun p : Tally × Tally => (p.2, resize (p.2, [true]))) :=
    Easy.snd.poly.pair ((Easy.snd.pair (Easy.const [true])).poly.compose (easy_resize Easy.identity).poly)
  exact ((rng.pair init).compose fold).compose Easy.snd.poly

/-! ### Free distance numerator and coefficient word generator -/

private def gridNeg (s : Grid.S) : Grid.S := (!s.1, s.2)

private theorem gridNeg_easy : Easy gridNeg := by
  unfold gridNeg
  have neg : Easy (fun b : Bool => !b) := Easy.finite (fun b => !b)
  exact (Easy.fst.compose neg).pair Easy.snd

private theorem gridNeg_value (s : Grid.S) : Grid.whole (gridNeg s) = -Grid.whole s := by
  rcases s with ⟨b, w⟩
  cases b <;> simp [gridNeg, Grid.whole, Grid.tag]

private def distNumStep (p : ((Tally × Grid.S) × Grid.S) × Tally) : (Tally × Grid.S) × Grid.S :=
  let width := p.1.1.1
  let dNeg := p.1.1.2
  let acc := p.1.2
  let twoS := tallyToGrid (() :: () :: p.2 ++ p.2)
  let factor := Grid.plus (twoS, dNeg)
  ((width, dNeg), gridResize (width, hermiteSignedMul (acc, factor)))

private theorem distNumStep_poly : Poly distNumStep := by
  have w : Easy (fun p : ((Tally × Grid.S) × Grid.S) × Tally => p.1.1.1) := by fun_prop
  have dNeg : Easy (fun p : ((Tally × Grid.S) × Grid.S) × Tally => p.1.1.2) := by fun_prop
  have acc : Easy (fun p : ((Tally × Grid.S) × Grid.S) × Tally => p.1.2) := by fun_prop
  have twoSIn : Easy (fun p : ((Tally × Grid.S) × Grid.S) × Tally => () :: () :: p.2 ++ p.2) := by
    fun_prop
  have twoS := twoSIn.poly.compose tallyToGrid_poly
  have factor := (twoS.pair dNeg.poly).compose Grid.easy_plus.poly
  have mul := (acc.poly.pair factor).compose hermiteSignedMul_poly
  have res := (w.poly.pair mul).compose gridResize_poly
  exact (w.poly.pair dNeg.poly).pair res

/-- Compute `walshFreeCoefficientWord m.length d.length` on tape from `((m, width), d)`. -/
def walshFreeCoeffWordWire (p : (Tally × Tally) × Tally) : HermiteFraction :=
  let m := p.1.1
  let width := p.1.2
  let dNeg := gridNeg (tallyToGrid p.2)
  let num := ((tallyRange m).foldl (fun acc s => distNumStep (acc, s))
    ((width, dNeg), gridResize (width, (false, [true])))).2
  (gridResize (width, gridNeg num), walshDenominatorWire (m, width))

private theorem walshFreeDistNum_fold (n d : ℕ) (w : Tally)
    (hw : ∀ s ≤ n, (walshDistanceNumerator d s).natAbs < 2 ^ w.length) :
    let dNeg := gridNeg (tallyToGrid (tally d))
    let out := ((List.range n).map tally).foldl (fun acc s => distNumStep (acc, s))
      ((w, dNeg), gridResize (w, (false, [true])))
    out.1 = (w, dNeg) ∧ Grid.whole out.2 = walshDistanceNumerator d n := by
  intro dNeg
  induction n with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldl_nil, walshDistanceNumerator]
    refine ⟨trivial, ?_⟩
    have h1 : (Grid.whole (false, [true])).natAbs < 2 ^ w.length := by
      have h0 := hw 0 le_rfl
      simpa [walshDistanceNumerator, Grid.whole, Grid.tag] using h0
    have hspec := (gridResize_spec h1).2
    simpa [Grid.whole, Grid.tag] using hspec
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    obtain ⟨h1, h2⟩ := ih (fun s hs => hw s (Nat.le_succ_of_le hs))
    set prev := ((List.range n).map tally).foldl (fun acc s => distNumStep (acc, s))
      ((w, dNeg), gridResize (w, (false, [true])))
    have hprev : prev = ((w, dNeg), prev.2) := Prod.ext h1 rfl
    rw [hprev]
    unfold distNumStep
    dsimp only
    refine ⟨rfl, ?_⟩
    have hdVal : Grid.whole dNeg = -(d : ℤ) := by
      rw [gridNeg_value, tallyToGrid_value, tally_length]
    have h2s : Grid.whole (tallyToGrid (() :: () :: tally n ++ tally n)) = 2 * (n + 1 : ℤ) := by
      rw [tallyToGrid_value]
      simp; ring
    have hmulVal : Grid.whole (hermiteSignedMul (prev.2,
        Grid.plus (tallyToGrid (() :: () :: tally n ++ tally n), dNeg))) =
        walshDistanceNumerator d (n + 1) := by
      rw [hermiteSignedMul_value, Grid.plus_v, h2, h2s, hdVal, walshDistanceNumerator]
      ring
    have hlt : (Grid.whole (hermiteSignedMul (prev.2,
        Grid.plus (tallyToGrid (() :: () :: tally n ++ tally n), dNeg)))).natAbs < 2 ^ w.length := by
      rw [hmulVal]
      exact hw (n + 1) le_rfl
    rw [(gridResize_spec hlt).2, hmulVal]

theorem walshFreeCoeffWordWire_eq (m d : ℕ) (hd : d ≤ 2 * m) :
    walshFreeCoeffWordWire ((tally m, tally (walshRectangleWordWidth m)), tally d) =
      walshFreeCoefficientWord m d := by
  let w := tally (walshRectangleWordWidth m)
  have hbound (s : ℕ) (hs : s ≤ m) : (4 * m + 1) ^ s < 2 ^ w.length := by
    have h1 : (4 * m + 1) ^ s ≤ (4 * m + 1) ^ m := Nat.pow_le_pow_right (by omega) hs
    have h2 : (4 * m + 1) ^ m < 2 ^ walshRectangleWordWidth m := by
      have hc := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (4 * m + 1)) m
      rw [← pow_mul] at hc
      exact hc.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    simpa [w, tally_length] using h1.trans_lt h2
  have hdist (s : ℕ) (hs : s ≤ m) : (walshDistanceNumerator d s).natAbs < 2 ^ w.length := by
    have hle : (walshDistanceNumerator d s).natAbs ≤ (4 * m + 1) ^ s := by
      induction s with
      | zero => simp [walshDistanceNumerator]
      | succ s ih =>
        rw [walshDistanceNumerator, Int.natAbs_mul, pow_succ]
        exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hs)) (by omega)
    exact hle.trans_lt (hbound s hs)
  have hden (s : ℕ) (hs : s ≤ m) : walshRectangleDenominator s < 2 ^ w.length := by
    have hle : walshRectangleDenominator s ≤ (4 * m + 1) ^ s := by
      induction s with
      | zero => simp [walshRectangleDenominator]
      | succ s ih =>
        rw [walshRectangleDenominator, pow_succ]
        exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hs)) (by omega)
    exact hle.trans_lt (hbound s hs)
  unfold walshFreeCoeffWordWire
  dsimp only
  rw [tallyRange_eq, tally_length]
  have hfold := (walshFreeDistNum_fold m d w hdist).2
  have hneg : Grid.whole (gridNeg (((List.range m).map tally).foldl
      (fun acc t => distNumStep (acc, t)) ((w, gridNeg (tallyToGrid (tally d))),
        gridResize (w, (false, [true])))).2) = -walshDistanceNumerator d m := by
    rw [gridNeg_value, hfold]
  have gridPack (s : Grid.S) (h : Grid.whole s = -walshDistanceNumerator d m) := by
    have hlt : (Grid.whole s).natAbs < 2 ^ w.length := by
      rw [h, Int.natAbs_neg]
      exact hdist m le_rfl
    exact (gridResize_spec hlt).1
  have hnum := gridPack _ hneg
  rw [hneg] at hnum
  have hdenEq := walshDenominatorWire_eq (tally m) w (by simpa [tally_length] using hden)
  simp only [tally_length] at hdenEq hnum
  unfold walshFreeCoefficientWord walshPackFraction
  apply Prod.ext
  · simpa only [w, tally_length] using hnum
  · simpa only [w, tally_length] using hdenEq

theorem walshFreeCoeffWordWire_poly : Poly walshFreeCoeffWordWire := by
  have fold := Poly.fold_left distNumStep_poly 8 1 (by
    intro s qs _
    have hkeep : ∀ (l : List Tally) (acc : (Tally × Grid.S) × Grid.S),
        (l.foldl (fun a x => distNumStep (a, x)) acc).1 = acc.1 ∧
          (l.foldl (fun a x => distNumStep (a, x)) acc).2.2.length =
            if l = [] then acc.2.2.length else acc.1.1.length := by
      intro l
      induction l with
      | nil => intro acc; simp
      | cons x l ih =>
        intro acc
        simp only [List.foldl_cons, List.cons_ne_nil, ↓reduceIte]
        have h := ih (distNumStep (acc, x))
        refine ⟨h.1, ?_⟩
        rw [h.2]
        by_cases hl : l = []
        · simp [hl, distNumStep, gridResize_length]
        · simp [hl, distNumStep]
    obtain ⟨h1, h2⟩ := hkeep qs s.2
    rw [size_prod, h1, Grid.sign_area]
    unfold Grid.dept
    rw [h2]
    have hs := size_prod s
    have hs2 := size_prod s.2
    have hs21 := size_prod s.2.1
    have hacc : size s.2.2 = 2 * s.2.2.2.length + 3 := by rw [Grid.sign_area]
    have hwlen : size s.2.1.1 = 2 * s.2.1.1.length + 1 := size_tally s.2.1.1
    split_ifs <;> rw [pow_one] <;> omega)
  have rng : Poly (fun p : (Tally × Tally) × Tally => tallyRange p.1.1) :=
    (Easy.fst.compose Easy.fst).poly.compose tallyRange_poly
  have dNeg : Poly (fun p : (Tally × Tally) × Tally => gridNeg (tallyToGrid p.2)) :=
    (Easy.snd.poly.compose tallyToGrid_poly).compose gridNeg_easy.poly
  have initNum : Poly (fun p : (Tally × Tally) × Tally => gridResize (p.1.2, (false, [true]))) :=
    ((Easy.fst.compose Easy.snd).poly.pair (Easy.const ((false, [true]) : Grid.S)).poly).compose
      gridResize_poly
  have w : Easy (fun p : (Tally × Tally) × Tally => p.1.2) := by fun_prop
  have num := ((rng.pair ((w.poly.pair dNeg).pair initNum)).compose fold).compose Easy.snd.poly
  have negNum := (w.poly.pair (num.compose gridNeg_easy.poly)).compose gridResize_poly
  have den := (Easy.fst (X := Tally × Tally) (Y := Tally)).poly.compose walshDenominatorWire_poly
  exact negNum.pair den

/-! ### Charged numerator table and coefficient word table generator -/

private def gridZero : Grid.S := (false, [])

private def listGetGrid (p : Tally × List Grid.S) : Grid.S :=
  match (cutLists p).2 with
  | [] => gridZero
  | x :: _ => x

private theorem listGetGrid_eq (j : Tally) (xs : List Grid.S) :
    listGetGrid (j, xs) = xs.getD j.length gridZero := by
  unfold listGetGrid
  rw [cutLists]
  dsimp only
  rw [List.getD_eq_getElem?_getD]
  induction xs generalizing j with
  | nil => simp
  | cons x xs ih =>
    cases j with
    | nil => simp
    | cons _ j => simpa using ih j

private theorem listGetGrid_easy : Easy listGetGrid := by
  have cut := easy_cut (Easy.identity (X := Tally × List Grid.S))
  have pick : Easy (fun p : List Grid.S × List Grid.S =>
      Iter.pick gridZero (p.2, ([] : Tally))) := by
    have prep : Easy (fun p : List Grid.S × List Grid.S => (p.2, ([] : Tally))) := by
      fun_prop
    exact prep.compose (Iter.facile gridZero)
  have heq : (fun p : Tally × List Grid.S =>
      Iter.pick gridZero ((cutLists p).2, ([] : Tally))) = listGetGrid := by
    funext p
    unfold listGetGrid
    cases (cutLists p).2 <;> rfl
  rw [← heq]
  exact cut.compose pick

/-- Compute entry `j` of the next charged-numerator row at step `s`. -/
private def chargedNumEntry (p : (((Tally × Tally) × Tally) × List Grid.S) × Tally) : Grid.S :=
  let m := p.1.1.1.1
  let width := p.1.1.1.2
  let s := p.1.1.2
  let row := p.1.2
  let j := p.2
  let twoS := tallyToGrid (() :: () :: s ++ s)
  let neg2m := gridNeg (tallyToGrid (m ++ m))
  let jGrid := tallyToGrid j
  let a := Grid.plus (Grid.plus (twoS, neg2m), jGrid)
  let rj := listGetGrid (j, row)
  let rjm1 := match j with
    | [] => gridZero
    | _ :: jp => listGetGrid (jp, row)
  let term1 := hermiteSignedMul (a, rj)
  let term2 := hermiteSignedMul (jGrid, rjm1)
  gridResize (width, Grid.plus (term1, term2))

private abbrev ChargedNumArg := (((Tally × Tally) × Tally) × List Grid.S) × Tally

private theorem chargedNumEntry_poly : Poly chargedNumEntry := by
  let P := ChargedNumArg
  have hm : Easy (fun p : P => p.1.1.1.1) := by fun_prop
  have hw : Easy (fun p : P => p.1.1.1.2) := by fun_prop
  have hs : Easy (fun p : P => p.1.1.2) := by fun_prop
  have hrow : Easy (fun p : P => p.1.2) := by fun_prop
  have hj : Easy (fun p : ChargedNumArg => p.2) := Easy.snd
  have twoS : Poly (fun p : P => tallyToGrid (() :: () :: p.1.1.2 ++ p.1.1.2)) :=
    (show Easy (fun p : P => () :: () :: p.1.1.2 ++ p.1.1.2) by fun_prop).poly.compose
      tallyToGrid_poly
  have neg2m : Poly (fun p : P => gridNeg (tallyToGrid (p.1.1.1.1 ++ p.1.1.1.1))) :=
    ((show Easy (fun p : P => p.1.1.1.1 ++ p.1.1.1.1) by fun_prop).poly.compose
      tallyToGrid_poly).compose gridNeg_easy.poly
  have jGrid : Poly (fun p : P => tallyToGrid p.2) := hj.poly.compose tallyToGrid_poly
  have a : Poly (fun p : P => Grid.plus (Grid.plus (tallyToGrid (() :: () :: p.1.1.2 ++ p.1.1.2),
      gridNeg (tallyToGrid (p.1.1.1.1 ++ p.1.1.1.1))), tallyToGrid p.2)) :=
    (((twoS.pair neg2m).compose Grid.easy_plus.poly).pair jGrid).compose Grid.easy_plus.poly
  have rj : Poly (fun p : P => listGetGrid (p.2, p.1.2)) :=
    (hj.pair hrow).poly.compose listGetGrid_easy.poly
  have jp : Easy (fun p : P => (cutLists ([()], p.2)).2) :=
    (easy_cut ((Easy.const ([()] : Tally)).pair hj)).compose Easy.snd
  have jNonEmpty : Easy (fun p : P => !(cutLists ([], p.2)).2.isEmpty) := by
    have pick : Easy (fun p : P => Iter.pick false (p.2.map (fun _ => true), ([] : Tally))) := by
      have prep : Easy (fun p : P => (p.2.map (fun _ => true), ([] : Tally))) := by fun_prop
      exact prep.compose (Iter.facile false)
    have heq : (fun p : P => Iter.pick false (p.2.map (fun _ => true), ([] : Tally))) =
        (fun p : P => !(cutLists ([], p.2)).2.isEmpty) := by
      funext p; cases p.2 <;> rfl
    rw [← heq]; exact pick
  have rjm1_fn : Poly (fun p : P =>
      bif !(cutLists ([], p.2)).2.isEmpty then listGetGrid ((cutLists ([()], p.2)).2, p.1.2)
      else gridZero) :=
    Poly.choose jNonEmpty.poly ((jp.pair hrow).poly.compose listGetGrid_easy.poly)
      (Easy.const gridZero).poly
  have rjm1 : Poly (fun p : P => match p.2 with | [] => gridZero | _ :: jp => listGetGrid (jp, p.1.2)) := by
    have heq : (fun p : P => bif !(cutLists ([], p.2)).2.isEmpty then
        listGetGrid ((cutLists ([()], p.2)).2, p.1.2) else gridZero) =
      (fun p : P => match p.2 with | [] => gridZero | _ :: jp => listGetGrid (jp, p.1.2)) := by
      funext p
      cases p.2 <;> rfl
    rw [← heq]
    exact rjm1_fn
  have t1 := (a.pair rj).compose hermiteSignedMul_poly
  have t2 := (jGrid.pair rjm1).compose hermiteSignedMul_poly
  have sum := (t1.pair t2).compose Grid.easy_plus.poly
  exact (hw.poly.pair sum).compose gridResize_poly

private def chargedNumStep (p : ((Tally × Tally) × List Grid.S) × Tally) :
    (Tally × Tally) × List Grid.S :=
  let mw := p.1.1
  let row := p.1.2
  let s := p.2
  let js := tallyRange (() :: () :: s)
  (mw, polyPush chargedNumEntry (((mw, s), row), js))

private theorem chargedNumStep_poly : Poly chargedNumStep := by
  have mw : Easy (fun p : ((Tally × Tally) × List Grid.S) × Tally => p.1.1) := by fun_prop
  have ctx : Easy (fun p : ((Tally × Tally) × List Grid.S) × Tally => ((p.1.1, p.2), p.1.2)) := by
    fun_prop
  have js : Poly (fun p : ((Tally × Tally) × List Grid.S) × Tally => tallyRange (() :: () :: p.2)) :=
    (show Easy (fun p : ((Tally × Tally) × List Grid.S) × Tally => () :: () :: p.2) by fun_prop).poly.compose
      tallyRange_poly
  have push := Poly.push (((([] : Tally), ([] : Tally)), ([] : Tally)), ([] : List Grid.S))
    ([] : Tally) chargedNumEntry_poly
  exact mw.poly.pair ((ctx.poly.pair js).compose push)

/-- Compute the exact `HermiteFraction` table `List.ofFn (walshChargedCoefficientWord m.length)`
on tape from `(m, width)`. -/
def walshChargedCoeffTableWire (p : Tally × Tally) : List HermiteFraction :=
  let m := p.1
  let width := p.2
  let numRow := ((tallyRange m).foldl (fun acc s => chargedNumStep (acc, s))
    ((m, width), [gridResize (width, (false, [true]))])).2
  let den := walshDenominatorWire (m, width)
  polyPush (fun q : Word × Grid.S => (q.2, q.1)) (den, numRow)

private theorem walshChargedNumRow_fold (m s : ℕ) (w : Tally) (hs : s ≤ m)
    (hw : ∀ t ≤ s, ∀ j, ((walshRectangleNumerators (2 * m) t).getD j 0).natAbs < 2 ^ w.length) :
    let out := ((List.range s).map tally).foldl (fun acc t => chargedNumStep (acc, t))
      ((tally m, w), [gridResize (w, (false, [true]))])
    out.1 = (tally m, w) ∧
      out.2.length = s + 1 ∧
      ∀ j : Fin (s + 1),
        out.2.getD j.val gridZero =
          (decide ((walshRectangleNumerators (2 * m) s).getD j.val 0 < 0),
            Bits.phrase w.length ((walshRectangleNumerators (2 * m) s).getD j.val 0).natAbs) ∧
        Grid.whole (out.2.getD j.val gridZero) = (walshRectangleNumerators (2 * m) s).getD j.val 0 := by
  induction s with
  | zero =>
    simp only [List.range_zero, List.map_nil, List.foldl_nil, List.length_singleton]
    refine ⟨trivial, trivial, ?_⟩
    intro j
    have hj0 : j.val = 0 := by omega
    have h1 : (Grid.whole (false, [true])).natAbs < 2 ^ w.length := by
      have h0 := hw 0 le_rfl 0
      simpa [Grid.whole, Grid.tag, walshRectangleNumerators] using h0
    have hspec := gridResize_spec h1
    simp only [hj0, List.getD_cons_zero, walshRectangleNumerators]
    simpa [Grid.whole, Grid.tag] using hspec
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.foldl_append, List.foldl_cons,
      List.foldl_nil]
    obtain ⟨h1, hlen, hprev⟩ := ih (Nat.le_of_succ_le hs) (fun t ht => hw t (Nat.le_succ_of_le ht))
    set prev := ((List.range s).map tally).foldl (fun acc t => chargedNumStep (acc, t))
      ((tally m, w), [gridResize (w, (false, [true]))])
    have hprevEq : prev = ((tally m, w), prev.2) := Prod.ext h1 rfl
    rw [hprevEq]
    unfold chargedNumStep
    dsimp only
    have hjs : tallyRange (() :: () :: tally s) = (List.range (s + 2)).map tally := by
      rw [tallyRange_eq]; simp
    rw [hjs]
    have hlenNext : (polyPush chargedNumEntry ((((tally m, w), tally s), prev.2),
        (List.range (s + 2)).map tally)).length = s + 2 := by
      simp [polyPush]
    refine ⟨rfl, hlenNext, ?_⟩
    intro j
    have hgetPrev (i : ℕ) :
        Grid.whole (prev.2.getD i gridZero) = (walshRectangleNumerators (2 * m) s).getD i 0 := by
      by_cases hi : i < s + 1
      · exact (hprev ⟨i, hi⟩).2
      · have h1' : prev.2.getD i gridZero = gridZero := by
          simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : prev.2.length ≤ i)]
        have h2' : (walshRectangleNumerators (2 * m) s).getD i 0 = 0 := by
          have hi' : (walshRectangleNumerators (2 * m) s).length ≤ i := by
            rw [walshRectangleNumerators_length]; omega
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi', Option.getD_none]
        rw [h1', h2']
        rfl
    have helem : (polyPush chargedNumEntry ((((tally m, w), tally s), prev.2),
        (List.range (s + 2)).map tally)).getD j.val gridZero =
        chargedNumEntry ((((tally m, w), tally s), prev.2), tally j.val) := by
      simp [polyPush, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range j.isLt]
    rw [helem]
    unfold chargedNumEntry
    dsimp only
    have htwoS : Grid.whole (tallyToGrid (() :: () :: tally s ++ tally s)) = 2 * (s + 1 : ℤ) := by
      rw [tallyToGrid_value]; simp; ring
    have hneg2m : Grid.whole (gridNeg (tallyToGrid (tally m ++ tally m))) = -((2 * m : ℕ) : ℤ) := by
      rw [gridNeg_value, tallyToGrid_value]; simp; ring
    have hjVal : Grid.whole (tallyToGrid (tally j.val)) = (j.val : ℤ) := by
      rw [tallyToGrid_value, tally_length]
    have hrj : Grid.whole (listGetGrid (tally j.val, prev.2)) =
        (walshRectangleNumerators (2 * m) s).getD j.val 0 := by
      rw [listGetGrid_eq, tally_length, hgetPrev]
    have hrjm1 : Grid.whole (match tally j.val with
        | [] => gridZero
        | _ :: jp => listGetGrid (jp, prev.2)) =
        if j.val = 0 then 0 else (walshRectangleNumerators (2 * m) s).getD (j.val - 1) 0 := by
      cases hjv : j.val with
      | zero => simp [tally, gridZero, Grid.whole, Grid.tag]
      | succ k =>
        simp only [tally, List.replicate_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [listGetGrid_eq]
        have hlenk : (List.replicate k ()).length = k := List.length_replicate
        rw [hlenk, hgetPrev]
    have hsumVal :
        Grid.whole (Grid.plus
          (hermiteSignedMul (Grid.plus (Grid.plus (tallyToGrid (() :: () :: tally s ++ tally s),
            gridNeg (tallyToGrid (tally m ++ tally m))), tallyToGrid (tally j.val)),
            listGetGrid (tally j.val, prev.2)),
          hermiteSignedMul (tallyToGrid (tally j.val),
            match tally j.val with | [] => gridZero | _ :: jp => listGetGrid (jp, prev.2)))) =
        (walshRectangleNumerators (2 * m) (s + 1)).getD j.val 0 := by
      rw [Grid.plus_v, hermiteSignedMul_value, hermiteSignedMul_value, Grid.plus_v, Grid.plus_v,
        htwoS, hneg2m, hjVal, hrj, hrjm1]
      conv_rhs => rw [walshRectangleNumerators, List.getD_eq_getElem?_getD, List.getElem?_ofFn,
        dite_eq_left j.isLt, Option.getD_some]
      by_cases hj0 : j.val = 0
      · simp [hj0, sub_eq_add_neg]
      · simp [hj0, sub_eq_add_neg]
    have packed (v : Grid.S)
        (hv : Grid.whole v = (walshRectangleNumerators (2 * m) (s + 1)).getD j.val 0) := by
      have hlt : (Grid.whole v).natAbs < 2 ^ w.length := by
        rw [hv]
        exact hw (s + 1) le_rfl j.val
      have hspec := gridResize_spec hlt
      rw [hv] at hspec
      exact hspec
    exact packed _ hsumVal

theorem walshChargedCoeffTableWire_eq (m : ℕ) :
    walshChargedCoeffTableWire (tally m, tally (walshRectangleWordWidth m)) =
      List.ofFn (walshChargedCoefficientWord m) := by
  let w := tally (walshRectangleWordWidth m)
  have hbound (t : ℕ) (ht : t ≤ m) : (4 * m + 1) ^ t < 2 ^ w.length := by
    have h1 : (4 * m + 1) ^ t ≤ (4 * m + 1) ^ m := Nat.pow_le_pow_right (by omega) ht
    have h2 : (4 * m + 1) ^ m < 2 ^ walshRectangleWordWidth m := by
      have hc := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) (4 * m + 1)) m
      rw [← pow_mul] at hc
      exact hc.trans_lt (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    simpa [w, tally_length] using h1.trans_lt h2
  have hnum (t : ℕ) (ht : t ≤ m) (j : ℕ) :
      ((walshRectangleNumerators (2 * m) t).getD j 0).natAbs < 2 ^ w.length := by
    have hle : ((walshRectangleNumerators (2 * m) t).getD j 0).natAbs ≤ (4 * m + 1) ^ t := by
      induction t generalizing j with
      | zero => cases j <;> simp [walshRectangleNumerators]
      | succ t ih =>
        by_cases hj : j < t + 2
        · rw [walshRectangleNumerators, List.getD_eq_getElem?_getD,
            List.getElem?_ofFn, dite_eq_left hj, Option.getD_some]
          let a : ℤ := 2 * (t + 1 : ℤ) - ((2 * m : ℕ) : ℤ) + j
          let row := walshRectangleNumerators (2 * m) t
          change (a * row.getD j 0 + (j : ℤ) * row.getD (j - 1) 0).natAbs ≤ _
          have ha : a.natAbs ≤ 2 * m := by dsimp only [a]; omega
          have hprev (i : ℕ) : (row.getD i 0).natAbs ≤ (4 * m + 1) ^ t :=
            ih (Nat.le_of_succ_le ht) i
          calc
            _ ≤ (a * row.getD j 0).natAbs + ((j : ℤ) * row.getD (j - 1) 0).natAbs :=
              Int.natAbs_add_le ..
            _ ≤ (2 * m + j) * (4 * m + 1) ^ t := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.add_mul]
              exact Nat.add_le_add (Nat.mul_le_mul ha (hprev j))
                (Nat.mul_le_mul_left j (hprev (j - 1)))
            _ ≤ (4 * m + 1) ^ t.succ := by
              rw [pow_succ, Nat.mul_comm ((4 * m + 1) ^ t)]
              exact Nat.mul_le_mul_right _ (by omega)
        · rw [List.getD_eq_getElem?_getD,
            List.getElem?_eq_none (by simp only [walshRectangleNumerators_length]; omega)]
          exact Nat.zero_le _
    exact hle.trans_lt (hbound t ht)
  have hden (s : ℕ) (hs : s ≤ m) : walshRectangleDenominator s < 2 ^ w.length := by
    have hle : walshRectangleDenominator s ≤ (4 * m + 1) ^ s := by
      induction s with
      | zero => simp [walshRectangleDenominator]
      | succ s ih =>
        rw [walshRectangleDenominator, pow_succ]
        exact Nat.mul_le_mul (ih (Nat.le_of_succ_le hs)) (by omega)
    exact hle.trans_lt (hbound s hs)
  unfold walshChargedCoeffTableWire
  dsimp only
  rw [tallyRange_eq, tally_length]
  obtain ⟨_, hlen, hentry⟩ := walshChargedNumRow_fold m m w le_rfl hnum
  have hdenEq := walshDenominatorWire_eq (tally m) w (by simpa [tally_length] using hden)
  dsimp only [w] at hlen hentry hdenEq
  simp only [tally_length] at hdenEq
  apply List.ext_getElem
  · simp [polyPush, hlen]
  · intro j hj1 hj2
    simp only [polyPush, List.getElem_map, List.getElem_ofFn]
    have hj' : j < m + 1 := by simpa [polyPush, hlen] using hj1
    let row := (((List.range m).map tally).foldl (fun acc s => chargedNumStep (acc, s))
        ((tally m, w), [gridResize (w, (false, [true]))])).2
    have hjrow : j < row.length := by simpa only [row, w, hlen] using hj'
    have hget : row[j]'hjrow = row.getD j gridZero := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjrow, Option.getD_some]
    dsimp only [row, w] at hget
    rw [hget]
    have h1 := (hentry ⟨j, hj'⟩).1
    simp only [tally_length] at h1
    unfold walshChargedCoefficientWord walshPackFraction
    apply Prod.ext
    · exact h1
    · exact hdenEq

private theorem gridList_size_bound (xs : List Grid.S) (w : ℕ)
    (h : ∀ x ∈ xs, x.2.length = w) :
    size xs = (2 * w + 4) * xs.length + 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [size_cons, Grid.sign_area]
    unfold Grid.dept
    rw [h x (by simp), ih (fun y hy => h y (List.mem_cons_of_mem _ hy)), List.length_cons,
      Nat.mul_succ]
    omega

theorem walshChargedCoeffTableWire_poly : Poly walshChargedCoeffTableWire := by
  have fold := Poly.fold_left chargedNumStep_poly 12 2 (by
    intro s qs hp
    have hlist : size qs ≤ size s.1 := by
      obtain ⟨tail, htail⟩ := hp
      rw [← htail]
      have := size_append_right qs tail
      have := size_pos tail
      omega
    have hstepBound : ∀ (l : List Tally) (acc : (Tally × Tally) × List Grid.S),
        let res := l.foldl (fun a t => chargedNumStep (a, t)) acc
        res.1 = acc.1 ∧
          (l = [] → res.2 = acc.2) ∧
          (l ≠ [] → (∀ x ∈ res.2, x.2.length = acc.1.2.length) ∧
            res.2.length ≤ size l + 2) := by
      intro l
      induction l using List.reverseRecOn with
      | nil => intro acc; simp
      | append_singleton l t ihl =>
        intro acc
        rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
        have hprev1 := (ihl acc).1
        unfold chargedNumStep
        dsimp only
        refine ⟨hprev1, fun h => by simp at h, ?_⟩
        intro _
        constructor
        · intro x hx
          simp only [polyPush, List.mem_map] at hx
          obtain ⟨j, _, rfl⟩ := hx
          change (gridResize (_, _)).2.length = _
          rw [gridResize_length]
          exact congrArg (fun p : Tally × Tally => p.2.length) hprev1
        · simp only [polyPush, List.length_map, tallyRange_eq, List.length_range, List.length_cons]
          have ht : size t ≤ size (l ++ [t]) := by
            have := list_size_append l [t]
            have := size_cons t []
            have := size_pos l
            omega
          have htlen : t.length ≤ size t := by have := size_tally t; omega
          omega
    obtain ⟨h1, hnil, hcons⟩ := hstepBound qs s.2
    rw [size_prod, h1]
    have hs := size_prod s
    have hs2 := size_prod s.2
    have hs21 := size_prod s.2.1
    have hwlen : s.2.1.2.length ≤ size s.2.1.2 := by have := size_tally s.2.1.2; omega
    by_cases hq : qs = []
    · rw [hnil hq]; nlinarith
    · obtain ⟨hlenw, hlenq⟩ := hcons hq
      rw [gridList_size_bound _ _ hlenw]
      nlinarith)
  have rng : Poly (fun p : Tally × Tally => tallyRange p.1) :=
    Easy.fst.poly.compose tallyRange_poly
  have initRow : Poly (fun p : Tally × Tally => [gridResize (p.2, (false, [true]))]) :=
    (((Easy.snd.poly.pair (Easy.const ((false, [true]) : Grid.S)).poly).compose
      gridResize_poly).pair (Easy.const ([] : List Grid.S)).poly).compose Easy.cons.poly
  have numRow := ((rng.pair (Easy.identity.poly.pair initRow)).compose fold).compose Easy.snd.poly
  have pairOp : Easy (fun q : Word × Grid.S => (q.2, q.1)) := by fun_prop
  have push := Poly.push ([] : Word) gridZero pairOp.poly
  exact (walshDenominatorWire_poly.pair numRow).compose push

#print axioms walshWireParamsSetup_task
#print axioms walshDenominatorWire_eq
#print axioms walshDenominatorWire_poly
#print axioms walshFreeCoeffWordWire_eq
#print axioms walshFreeCoeffWordWire_poly
#print axioms walshChargedCoeffTableWire_eq
#print axioms walshChargedCoeffTableWire_poly

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
