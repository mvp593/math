/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import OAI.Computability.NearSquareRoot.InterchangeRectangles

/-!
# Poly tester for `LetterRectangles.Incident`, all `k` vary

Input `(side, (tally key.1.val, List.ofFn key.2.1, key.2.2), List.ofFn x)`.
Checks, as `Poly` components: the index bound (`Iter.small`, negated),
the prefix bits (a `Carry.trek` fold popping the head of the remaining
list via `cutLists` by one and comparing with `Iter.leader`-style head),
and the oriented bit at the tally index (`Code.Iter.pick`), exactly
mirroring `keyAt`.  Chapters 03/04: tally index plus `trek` discipline.
No hardcoded `m`/`p`; `k`, `side`, `key`, `x` all vary.  No downstream imports.
-/

namespace AdaptiveTape.StrokeMinor.LetterTest

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Carry
open OAI.Computability.NearSquareRoot

/-- Bool equality as a finite-state map. -/
def pairEqB (p : Bool × Bool) : Bool := decide (p.1 = p.2)

theorem pairEqB_poly : Poly pairEqB := (Easy.finite pairEqB).poly

theorem pairEqB_iff {a b : Bool} : pairEqB (a, b) = true ↔ a = b := by simp [pairEqB]

/-! ## Prefix fold -/

/-- State `(remaining x, accumulated)`, input next prefix bit: pop head. -/
def prefStep (q : Unit × (List Bool × Bool) × Bool) : List Bool × Bool :=
  ((cutLists (([()] : Tally), q.2.1.1)).2,
   q.2.1.2 && decide (q.2.2 = ((cutLists (([()] : Tally), q.2.1.1)).1.headD false)))

theorem prefStep_poly : Poly prefStep := by
  have hrest : Poly (fun q : Unit × (List Bool × Bool) × Bool =>
      ((cutLists (([()] : Tally), q.2.1.1)).2)) := by
    have h : Easy (fun q : Unit × (List Bool × Bool) × Bool =>
        (([()] : Tally), q.2.1.1)) := by fun_prop
    exact (easy_cut h).sndCompose.poly
  have hhead : Poly (fun q : Unit × (List Bool × Bool) × Bool =>
      ((cutLists (([()] : Tally), q.2.1.1)).1.headD false)) := by
    have h : Easy (fun q : Unit × (List Bool × Bool) × Bool =>
        (([()] : Tally), q.2.1.1)) := by fun_prop
    have hcut : Poly (fun q : Unit × (List Bool × Bool) × Bool =>
        ((cutLists (([()] : Tally), q.2.1.1)).1)) := (easy_cut h).fstCompose.poly
    exact hcut.compose (Iter.leader false).poly
  have hacc : Poly (fun q : Unit × (List Bool × Bool) × Bool => q.2.1.2) := by fun_prop
  have hbit : Poly (fun q : Unit × (List Bool × Bool) × Bool => q.2.2) := by fun_prop
  have hcmp : Poly (fun q : Unit × (List Bool × Bool) × Bool =>
      decide (q.2.2 = ((cutLists (([()] : Tally), q.2.1.1)).1.headD false))) :=
    (hbit.pair hhead).compose pairEqB_poly
  have hand : Poly (fun q : Unit × (List Bool × Bool) × Bool =>
      (q.2.1.2 && decide (q.2.2 = ((cutLists (([()] : Tally), q.2.1.1)).1.headD false)))) :=
    (hacc.pair hcmp).compose
      (Easy.finite (X := Bool × Bool) (fun p : Bool × Bool => p.1 && p.2)).poly
  have heq : prefStep = fun q : Unit × (List Bool × Bool) × Bool =>
      (((cutLists (([()] : Tally), q.2.1.1)).2),
       q.2.1.2 && decide (q.2.2 = ((cutLists (([()] : Tally), q.2.1.1)).1.headD false))) := rfl
  rw [heq]
  exact hrest.pair hand

theorem prefStep_size (p : Unit) (x : List Bool × Bool) (y : Bool) :
    size (prefStep (p, x, y)) ≤ size x + 1 * (size p + size y) := by
  obtain ⟨rem, acc⟩ := x
  cases rem with
  | nil => cases acc <;> cases y <;> simp [prefStep, cutLists, size_prod]
  | cons a rem =>
    cases acc <;> cases y <;> cases a <;>
      simp [prefStep, cutLists, size_prod, size_cons] <;> omega

/-- Exact fold: compare prefix bits against successive remaining `x` bits. -/
theorem trek_prefStep (pref rem : List Bool) (acc : Bool)
    (h : pref.length ≤ rem.length) :
    trek prefStep (pref, (), (rem, acc)) =
      (rem.drop pref.length,
       acc && (pref.zip rem).all (fun pr => decide (pr.1 = pr.2))) := by
  induction pref generalizing rem acc with
  | nil => simp [trek]
  | cons b pref ih =>
    cases rem with
    | nil => simp at h
    | cons a rem =>
      have h' : pref.length ≤ rem.length := by
        simp only [List.length_cons] at h; omega
      have hstep : prefStep ((), (a :: rem, acc), b) = (rem, acc && decide (b = a)) := by
        simp [prefStep, cutLists]
      change trek prefStep (pref, (), (rem, acc && decide (b = a))) = _
      rw [hstep] at *
      rw [ih rem _ h']
      simp only [List.drop_cons, List.length_cons, List.zip_cons_cons, List.all_cons]
      cases acc <;> cases b <;> cases a <;> simp [Bool.and_assoc]

/-- The prefix test as a `Poly` map on `((idx, pre, ob), xl)`. -/
def prefAll (q : (Tally × List Bool × Bool) × List Bool) : Bool :=
  (trek prefStep (q.1.2.1, (), (q.2, true))).2

theorem prefAll_poly : Poly prefAll := by
  have hprep : Poly (fun q : (Tally × List Bool × Bool) × List Bool =>
      ((q.1.2.1, (), (q.2, true)) : List Bool × Unit × (List Bool × Bool))) := by
    have h : Easy (fun q : (Tally × List Bool × Bool) × List Bool =>
        ((q.1.2.1, (), (q.2, true)) : List Bool × Unit × (List Bool × Bool))) := by
      fun_prop
    exact h.poly
  have htrek : Poly (trek prefStep) :=
    polyTrek prefStep prefStep_poly 1 prefStep_size
  exact (hprep.compose htrek).sndCompose

theorem prefAll_iff (pre xl : List Bool) (h : pre.length ≤ xl.length) :
    prefAll ((tally pre.length, pre, false), xl) = true ↔
      ∀ pr ∈ pre.zip xl, pr.1 = pr.2 := by
  unfold prefAll
  rw [trek_prefStep pre xl true h]
  simp [List.all_eq_true]

/-! ## Bound and bit components on the full input -/

abbrev FullIn := Bool × (Tally × List Bool × Bool) × List Bool

/-- Index bound: `¬ (|xl| < idx)`. -/
def boundOK (q : FullIn) : Bool := !Iter.small (q.2.2, q.2.1.1)

theorem boundOK_poly : Poly boundOK := by
  have hproj : Poly (fun q : FullIn => ((q.2.2, q.2.1.1) : List Bool × Tally)) := by
    have h : Easy (fun q : FullIn => ((q.2.2, q.2.1.1) : List Bool × Tally)) := by fun_prop
    exact h.poly
  have hsmall : Poly (fun q : FullIn => Iter.small (q.2.2, q.2.1.1)) :=
    hproj.compose Iter.small_easy.poly
  exact hsmall.compose (Easy.finite (X := Bool) (fun b : Bool => !b)).poly

/-- The bit of `xl` at the tally index, oriented exactly as `keyAt`. -/
def expectedBit (q : FullIn) : Bool :=
  bif q.1 then !(Iter.pick false (q.2.2, q.2.1.1)) else Iter.pick false (q.2.2, q.2.1.1)

theorem expectedBit_poly : Poly expectedBit := by
  have hproj : Poly (fun q : FullIn => ((q.2.2, q.2.1.1) : List Bool × Tally)) := by
    have h : Easy (fun q : FullIn => ((q.2.2, q.2.1.1) : List Bool × Tally)) := by fun_prop
    exact h.poly
  have hpick : Poly (fun q : FullIn => Iter.pick false (q.2.2, q.2.1.1)) :=
    hproj.compose (Iter.facile false).poly
  have hnot : Poly (fun q : FullIn => !(Iter.pick false (q.2.2, q.2.1.1))) :=
    hpick.compose (Easy.finite (X := Bool) (fun b : Bool => !b)).poly
  have hside : Poly (fun q : FullIn => q.1) := by fun_prop
  exact hside.choose hnot hpick

/-- The full tester. -/
def letterTest (q : FullIn) : Bool :=
  boundOK q && prefAll (q.2.1, q.2.2) && pairEqB (expectedBit q, q.2.1.2.2)

theorem letterTest_poly : Poly letterTest := by
  have hpref : Poly (fun q : FullIn => prefAll (q.2.1, q.2.2)) := by
    have h : Easy (fun q : FullIn => ((q.2.1, q.2.2) : (Tally × List Bool × Bool) × List Bool)) := by
      fun_prop
    exact h.poly.compose prefAll_poly
  have hbit : Poly (fun q : FullIn => pairEqB (expectedBit q, q.2.1.2.2)) := by
    have hpair : Poly (fun q : FullIn => ((expectedBit q, q.2.1.2.2) : Bool × Bool)) := by
      have h2 : Poly (fun q : FullIn => q.2.1.2.2) := by fun_prop
      exact expectedBit_poly.pair h2
    exact hpair.compose pairEqB_poly
  exact (boundOK_poly.pair (hpref.pair hbit)).compose
    (Easy.finite (X := Bool × Bool × Bool) (fun t : Bool × Bool × Bool => t.1 && t.2.1 && t.2.2)).poly

/-! ## Correctness for every `k` -/

/-- Zipped `ofFn` data: every zipped pair matches iff the functions agree
at every index of the shorter domain. -/
theorem zip_ofFn_forall {n m : ℕ} (f : Fin n → Bool) (g : Fin m → Bool)
    (h : n ≤ m) :
    (∀ pr ∈ (List.ofFn f).zip (List.ofFn g), pr.1 = pr.2) ↔
      ∀ j : Fin n, f j = g ⟨j.val, lt_of_lt_of_le j.isLt h⟩ := by
  constructor
  · intro hall j
    have hj : j.val < ((List.ofFn f).zip (List.ofFn g)).length := by
      simp [List.length_zip, List.length_ofFn]; omega
    have hmem : ((List.ofFn f).zip (List.ofFn g))[j.val]'hj ∈
        (List.ofFn f).zip (List.ofFn g) := List.getElem_mem _
    have hget := hall _ hmem
    simp only [List.getElem_zip, List.getElem_ofFn] at hget
    exact hget
  · intro hall pr hpr
    obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hpr
    rw [← hget]
    simp only [List.getElem_zip, List.getElem_ofFn]
    have hidxn : idx < n := by
      simp only [List.length_zip, List.length_ofFn] at hidx; omega
    exact hall ⟨idx, hidxn⟩

theorem letterTest_iff {k : ℕ} (side : Bool) (key : LetterRectangles.Key k)
    (x : LetterRectangles.Letter k) :
    letterTest (side, (tally key.1.val, List.ofFn key.2.1, key.2.2), List.ofFn x) = true ↔
      LetterRectangles.Incident side key x := by
  obtain ⟨i, pre, ob⟩ := key
  have hlen : (List.ofFn pre).length ≤ (List.ofFn x).length := by
    simp only [List.length_ofFn]; exact i.isLt.le
  have hbound : boundOK (side, (tally i.val, List.ofFn pre, ob), List.ofFn x) = true ↔
      i.val ≤ k := by
    simp [boundOK, Iter.small]
  have hpref : prefAll (((tally i.val, List.ofFn pre, ob)), List.ofFn x) = true ↔
      ∀ j : Fin i.val, pre j = x ⟨j.val, lt_trans j.isLt i.isLt⟩ := by
    have h1 := prefAll_iff (List.ofFn pre) (List.ofFn x) hlen
    have h1' : prefAll (((tally i.val, List.ofFn pre, ob)), List.ofFn x) = true ↔
        ∀ pr ∈ (List.ofFn pre).zip (List.ofFn x), pr.1 = pr.2 := by
      have hlen_eq : (List.ofFn pre).length = i.val := List.length_ofFn
      simp only [prefAll] at h1 ⊢
      exact h1
    exact h1'.trans (zip_ofFn_forall pre x i.isLt.le)
  have hbit : pairEqB (expectedBit (side, (tally i.val, List.ofFn pre, ob), List.ofFn x), ob) = true ↔
      (if side then !(x i) else x i) = ob := by
    have hpick : Iter.pick false (List.ofFn x, tally i.val) = x i := Iter.entry x i false
    simp only [pairEqB_iff, expectedBit, hpick]
    cases side <;> simp
  unfold letterTest
  rw [Bool.and_eq_true, Bool.and_eq_true, hbound, hpref, hbit]
  unfold LetterRectangles.Incident LetterRectangles.keyAt
  constructor
  · rintro ⟨⟨-, hpre_all⟩, hbit_eq⟩
    have hpre : pre = fun j : Fin i.val => x ⟨j.val, lt_trans j.isLt i.isLt⟩ :=
      funext hpre_all
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and]
    exact ⟨hpre, hbit_eq.symm⟩
  · intro hinc
    simp only [Sigma.mk.inj_iff, heq_eq_eq, Prod.mk.injEq, true_and] at hinc
    exact ⟨⟨i.isLt.le, fun j => congrFun hinc.1 j⟩, hinc.2.symm⟩

#print axioms letterTest_poly
#print axioms letterTest_iff

end AdaptiveTape.StrokeMinor.LetterTest
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
