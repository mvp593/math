/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CriticalLineZerosStatement
import Submission.Zeta23.Statement.SeamClosed
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order
import Mathlib.Data.Complex.BigOperators
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Set.Card
import Mathlib.Tactic
import Submission.Zeta23.Final
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Submission.Zeta23.Poisson.PaperFT
import Submission.Zeta23.FromPNTPlus.Fourier
import Mathlib.Topology.ContinuousMap.Weierstrass
import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Submission.Zeta23.FromPNTPlus.ZetaBounds
import Mathlib.NumberTheory.DirichletCharacter.GaussSum
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.DirichletCharacter.Bounds
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.Real.Sqrt
import Submission.Zeta23.Hypotheses
import Submission.Zeta23.Defs.Counting
import Submission.Zeta23.ZetaReflect
import Submission.Zeta23.RvM.ZetaGrowth
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.Analysis.Analytic.Order
import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.Analysis.Complex.ReImTopology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.MellinTransform
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.NumberTheory.ZetaValues
import Mathlib
import Submission.Zeta23.FromPNTPlus.ZetaConj
import Submission.Zeta23.FromPNTPlus.StrongPNTPrefix
import Submission.Zeta23.FromPNTPlus.ResidueCalcOnRectangles
import Submission.GRH.Main
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Module
import Lean

-- === PORT COMPAT (4.35 -> 4.33.0-rc2 API drift, added during titan20 port; see PORT_NOTES.md) ===
-- `Measurable.of_eval` was defined in the unpacked 71338 Part1; upstream titan20 packed text
-- references it and `QuasiMeasurePreserving` unqualified (4.35 Mathlib had them at root / opened).
-- In 4.33 Mathlib: `MeasureTheory.Measure.QuasiMeasurePreserving`; `Measurable.of_eval` does not exist.
open MeasureTheory in
theorem Measurable.of_eval {ι α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {f : ι → α → β} (h : ∀ i, Measurable (f i)) : Measurable (fun a i => f i a) :=
  measurable_pi_iff.mpr h
-- 4.35 names renamed in 4.33 (Finset.prod_le_one₀ -> Finset.prod_le_one with same hypotheses;
-- Finsupp.mapDomain_apply_of_injective -> Finsupp.mapDomain_apply). Provide aliases so packed
-- text (checksums unchanged) elaborates without editing compressed payload.
theorem Finset.prod_le_one₀ {ι R : Type*} [CommMonoidWithZero R] [Preorder R] [ZeroLEOneClass R] [PosMulMono R]
    {s : Finset ι} {f : ι → R} (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 :=
  Finset.prod_le_one h0 h1
theorem Finsupp.mapDomain_apply_of_injective {α β M : Type*} [AddCommMonoid M]
    {f : α → β} (hf : Function.Injective f) (x : α →₀ M) (a : α) :
    Finsupp.mapDomain f x (f a) = x a :=
  Finsupp.mapDomain_apply hf x a
abbrev QuasiMeasurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] (f : α → β)
    (μa : MeasureTheory.Measure α := by volume_tac) (μb : MeasureTheory.Measure β := by volume_tac) : Prop :=
  MeasureTheory.Measure.QuasiMeasurePreserving f μa μb
-- === END PORT COMPAT ===
section Src_Distinct67_WPF_Checker
namespace Distinct67.WPF
def wF : Nat := 78
def offF : Nat := 8589934592
def OZ : Nat := 75557863725914323419136
def OV : Nat := Nat.shiftLeft 1 1200
def wB : Nat := 840
def w2loc : Nat := 928
structure UTerm where
  neg : Bool
  A : Nat
  C : Nat
structure Group where
  lo : Nat
  u : List UTerm
  rows : List Nat
inductive Kind
  | mom
  | loc
structure Block where
  cls : Nat
  kind : Kind
  mu : Nat
  n : Nat
  sF : Nat
  du : Nat
  k : Nat
  groups : List Group
  rest : List Group
def revStep (w : Nat) (p : Nat × Nat) : Nat × Nat :=
  (Nat.shiftRight p.1 w, Nat.add (Nat.shiftLeft p.2 w) (Nat.mod p.1 (Nat.shiftLeft 1 w)))
noncomputable def rev (w n x : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat × Nat) (x, 0) (fun _ p => revStep w p) n).2
noncomputable def ones (w n : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun _ s => Nat.add 1 (Nat.shiftLeft s w)) n
structure BConst where
  n : Nat
  SH : Nat
  MW : Nat
  C1 : Nat
  ON : Nat
noncomputable def bconst (n : Nat) : BConst :=
  ⟨n, Nat.mul wF (Nat.sub n 1), Nat.shiftLeft 1 wF, Nat.add (Nat.mul n (Nat.mul offF offF)) OZ, ones wF n⟩
structure PRow where
  A : Nat
  B : Nat
  dsO : Nat
  pw : List Nat
def zoff (bc : BConst) (A dsO B dsO' : Nat) : Nat :=
  Nat.sub (Nat.add (Nat.mod (Nat.shiftRight (Nat.mul A B) bc.SH) bc.MW) bc.C1) (Nat.add dsO dsO')
noncomputable def prepRow (bc : BConst) (A : Nat) (pw : List Nat) : PRow :=
  ⟨A, rev wF bc.n A, Nat.mul offF (Nat.mod (Nat.shiftRight (Nat.mul A bc.ON) bc.SH) bc.MW), pw⟩
noncomputable def prepRows (bc : BConst) (rows : List Nat) : List (List Nat) → List PRow :=
  List.rec (motive := fun _ => List (List Nat) → List PRow) (fun _ => [])
    (fun A _ ih pws => List.rec (motive := fun _ => List PRow) [] (fun pw pws' _ => prepRow bc A pw :: ih pws') pws)
    rows
structure PGroup where
  lo : Nat
  u : List UTerm
  rows : List PRow
noncomputable def prepGroups (bc : BConst) (PW : List (List Nat)) (gs : List Group) : List PGroup :=
  List.rec (motive := fun _ => List PGroup) [] (fun g _ ih => ⟨g.lo, g.u, prepRows bc g.rows (PW.drop g.lo)⟩ :: ih) gs
abbrev Item := Nat × Nat
def PM : Nat := 1766847064778384329583297500742918515827483896875618958121606201292619776 + 11400714819323198485
def pc (a c : Nat) : Nat := cond (Nat.ble a c) (Nat.add c (Nat.mul a PM)) (Nat.add a (Nat.mul c PM))
noncomputable def merge (xs : List Item) : List Item → List Item :=
  List.rec (motive := fun _ => List Item → List Item) (fun ys => ys)
    (fun x xs' ih ys => List.rec (motive := fun _ => List Item) (x :: xs')
      (fun y ys' ih2 => cond (Nat.ble x.1 y.1)
        (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) OV) :: ih ys') (x :: ih (y :: ys')))
        (y :: ih2)) ys) xs
noncomputable def mergePairs (ls : List (List Item)) : List (List Item) :=
  (List.rec (motive := fun _ => Option (List Item) → List (List Item))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun l _ ih o => Option.rec (ih (some l)) (fun a => merge a l :: ih none) o) ls) none
noncomputable def sortR (k : Nat) : List (List Item) → List (List Item) :=
  Nat.rec (motive := fun _ => List (List Item) → List (List Item)) (fun ls => ls)
    (fun _ ih ls => ih (mergePairs ls)) k
noncomputable def singles (l : List Item) : List (List Item) :=
  List.rec (motive := fun _ => List (List Item)) [] (fun x _ ih => [x] :: ih) l
noncomputable def flat (ls : List (List Item)) : List Item :=
  List.rec (motive := fun _ => List Item) [] (fun l _ ih => l ++ ih) ls
noncomputable def dropZero (l : List Item) : List Item :=
  List.rec (motive := fun _ => List Item) [] (fun x _ ih => cond (Nat.beq x.2 OV) ih (x :: ih)) l
noncomputable def msort (l : List Item) : List Item := dropZero (flat (sortR 20 (singles l)))
def itm (mk t : Nat) (a b : UTerm) : Item :=
  (pc (Nat.add a.A b.C) (Nat.add a.C b.A),
    cond (Bool.xor a.neg b.neg) (Nat.sub (Nat.add OV (Nat.mul mk OZ)) (Nat.mul mk t))
      (Nat.sub (Nat.add OV (Nat.mul mk t)) (Nat.mul mk OZ)))
def momItems (mk t : Nat) (uX uY : List UTerm) (tail : List Item) : List Item :=
  List.casesOn (motive := fun _ => List Item) uX tail (fun a ux =>
    List.casesOn (motive := fun _ => List Item) uY tail (fun b uy =>
      itm mk t a b :: List.casesOn (motive := fun _ => List Item) uy
        (List.casesOn (motive := fun _ => List Item) ux tail (fun a2 _ => itm mk t a2 b :: tail))
        (fun b2 _ => itm mk t a b2 :: List.casesOn (motive := fun _ => List Item) ux tail
          (fun a2 _ => itm mk t a2 b :: itm mk t a2 b2 :: tail))))
noncomputable def momRest (bc : BConst) (mk2 : Nat) (u : List UTerm) (r : PRow) (Ys : List PGroup)
    (tail : List Item) : List Item :=
  List.rec (motive := fun _ => List Item) tail
    (fun Y _ ih => List.rec (motive := fun _ => List Item) ih
      (fun s _ ih2 => momItems mk2 (zoff bc r.A r.dsO s.B s.dsO) u Y.u ih2) Y.rows) Ys
noncomputable def momGroups (bc : BConst) (k : Nat) (Xs : List PGroup) : List Item :=
  List.rec (motive := fun _ => List Item) []
    (fun X Ys ih => List.rec (motive := fun _ => List Item) ih
      (fun r _ ih2 => momItems k (zoff bc r.A r.dsO r.B r.dsO) X.u X.u
        (momRest bc (Nat.mul 2 k) X.u r Ys ih2)) X.rows) Xs
noncomputable def momCross (bc : BConst) (k : Nat) (Xs Ys : List PGroup) : List Item :=
  List.rec (motive := fun _ => List Item) []
    (fun X _ ih => List.rec (motive := fun _ => List Item) ih
      (fun r _ ih2 => momRest bc (Nat.mul 2 k) X.u r Ys ih2) X.rows) Xs
noncomputable def momOut (blk : Block) : List Item :=
  let bc := bconst blk.n
  let C := prepGroups bc [[0]] blk.groups
  let R := prepGroups bc [[0]] blk.rest
  dropZero (merge (momGroups bc blk.k C) (msort (momCross bc blk.k C R ++ momGroups bc blk.k R)))
def lget {α : Type} (d : α) : List α → Nat → α
  | [], _ => d
  | a :: _, 0 => a
  | _ :: l, k + 1 => lget d l k
def negL : List Int → List Int
  | [] => []
  | a :: l => Int.neg a :: negL l
def wslots (DL : Nat) (wid : List Nat) (Lint : List (List (List Int))) (mu a b : Nat) : List Int :=
  let la := lget [] (lget [] Lint a) b
  let lb := lget [] (lget [] Lint b) a
  let ka := lget 0 wid a
  let kb := lget 0 wid b
  Int.sub (Int.sub (Int.sub (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul 20 (Nat.min ka kb))) 400))
      (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul mu (Nat.mul ka kb))) 400))) (lget 0 la 0)) (lget 0 lb 0) ::
    (negL (la.drop 1) ++ negL (lb.drop 1))
def packS : List Int → Nat
  | [] => 0
  | v :: l => Nat.add (Int.toNat (Int.add v (Int.ofNat (Nat.shiftLeft 1 wB)))) (Nat.shiftLeft (packS l) w2loc)
def slotsOK : List Int → Bool
  | [] => true
  | v :: l => Nat.blt (Int.natAbs v) (Nat.shiftLeft 1 wB) && slotsOK l
def range16 : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19]
def pwTable (DL : Nat) (wid : List Nat) (Lint : List (List (List Int))) (mu : Nat) : List (List Nat) :=
  range16.map fun a => range16.map fun b => packS (wslots DL wid Lint mu a b)
def pwOK (DL : Nat) (wid : List Nat) (Lint : List (List (List Int))) (mu : Nat) : Bool :=
  range16.all fun a => range16.all fun b => slotsOK (wslots DL wid Lint mu a b)
def locSlots (Gs : List Nat) : List (Nat × Nat) :=
  (0, 0) :: (Gs.map (fun G => (Nat.pow 257 G, 0)) ++ Gs.map (fun G => (0, Nat.pow 257 G)))
structure Acc where
  a : Nat
  s : Nat
  p : Nat
  c : Nat
def Acc.add (x y : Acc) : Acc := ⟨Nat.add x.a y.a, Nat.add x.s y.s, Nat.add x.p y.p, Nat.add x.c y.c⟩
noncomputable def accRow (bc : BConst) (r : PRow) (rows : List PRow) : List Nat → Acc :=
  List.rec (motive := fun _ => List Nat → Acc) (fun _ => ⟨0, 0, 0, 0⟩)
    (fun s _ ih pws => List.rec (motive := fun _ => Acc) ⟨0, 0, 0, 0⟩
      (fun pw pws' _ => let t := zoff bc r.A r.dsO s.B s.dsO
        Acc.add ⟨Nat.mul t pw, t, pw, 1⟩ (ih pws')) pws) rows
noncomputable def accXY (bc : BConst) (X Y : PGroup) : Acc :=
  List.rec (motive := fun _ => Acc) ⟨0, 0, 0, 0⟩
    (fun r _ ih => Acc.add (accRow bc r Y.rows (r.pw.drop Y.lo)) ih) X.rows
noncomputable def locItems (mk : Nat) (HA HC : Nat) (acc : Acc) (slots : List (Nat × Nat)) (tail : List Item) :
    List Item :=
  (List.rec (motive := fun _ => Nat → Nat → List Item) (fun _ _ => tail)
    (fun g _ ih a p =>
      let v := Nat.sub (Nat.add (Nat.mod a (Nat.shiftLeft 1 w2loc))
          (Nat.add (Nat.mul (Nat.mul OZ (Nat.shiftLeft 1 wB)) acc.c) OV))
        (Nat.add (Nat.mul (Nat.shiftLeft 1 wB) acc.s) (Nat.mul OZ (Nat.mod p (Nat.shiftLeft 1 w2loc))))
      cond (Nat.beq v OV) (ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
        ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV)) ::
          ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))) slots) acc.a acc.p
noncomputable def uA (u : List UTerm) : Nat := List.casesOn (motive := fun _ => Nat) u 0 (fun t _ => t.A)
noncomputable def uC (u : List UTerm) : Nat := List.casesOn (motive := fun _ => Nat) u 0 (fun t _ => t.C)
noncomputable def locGroups (bc : BConst) (k : Nat) (slots : List (Nat × Nat)) (Xs : List PGroup) : List Item :=
  List.rec (motive := fun _ => List Item) []
    (fun X Ys ih => locItems k (Nat.add (uA X.u) (uC X.u)) (Nat.add (uC X.u) (uA X.u)) (accXY bc X X) slots
      (List.rec (motive := fun _ => List Item) ih
        (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u)) (Nat.add (uC X.u) (uA Y.u))
          (accXY bc X Y) slots ih2) Ys)) Xs
noncomputable def locOut (DL : Nat) (wid : List Nat) (Lint : List (List (List Int))) (Gs : List Nat) (blk : Block) :
    List Item :=
  let bc := bconst blk.n
  msort (locGroups bc blk.k (locSlots Gs) (prepGroups bc (pwTable DL wid Lint blk.mu) blk.groups))
def wslotsDiff (DL : Nat) (wid : List Nat) (a b : Nat) : List Int :=
  let ka := lget 0 wid a
  let kb := lget 0 wid b
  [Int.neg (Int.ofNat (Nat.div (Nat.mul DL (Nat.mul ka kb)) 400))]
def pwTableDiff (DL : Nat) (wid : List Nat) : List (List Nat) :=
  range16.map fun a => range16.map fun b => packS (wslotsDiff DL wid a b)
def pwOKDiff (DL : Nat) (wid : List Nat) : Bool :=
  range16.all fun a => range16.all fun b => slotsOK (wslotsDiff DL wid a b)
noncomputable def locOutDiff (DL : Nat) (wid : List Nat) (blk : Block) : List Item :=
  let bc := bconst blk.n
  msort (locGroups bc blk.k [(0, 0)] (prepGroups bc (pwTableDiff DL wid) blk.groups))
end Distinct67.WPF
namespace Distinct67.WPF
noncomputable def eqL (xs : List Item) : List Item → Bool :=
  List.rec (motive := fun _ => List Item → Bool) (fun ys => List.casesOn (motive := fun _ => Bool) ys true (fun _ _ => false))
    (fun x _ ih ys => List.casesOn (motive := fun _ => Bool) ys false
      (fun y ys' => Nat.beq x.1 y.1 && Nat.beq x.2 y.2 && ih ys')) xs
theorem eqL_eq : ∀ (xs ys : List Item), eqL xs ys = true → xs = ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [eqL] at h
  | _ :: _, [], h => by simp [eqL] at h
  | x :: xs, y :: ys, h => by
    simp only [eqL, Bool.and_eq_true] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have := eqL_eq xs ys h3
    have hx : x = y := Prod.ext (Nat.eq_of_beq_eq_true h1) (Nat.eq_of_beq_eq_true h2)
    rw [hx, this]
end Distinct67.WPF
end Src_Distinct67_WPF_Checker
section Src_Distinct67_WPF_Final
namespace Distinct67.WPF
structure Coord where
  code : Nat
  m : Nat
  e : Nat
  orow : List (Int × Nat)
structure NormE where
  code : Nat
  kind : Nat
  m : Nat
  e : Nat
  pn : Int
  qn : Nat
  ia : Nat
  ib : Nat
structure Split where
  code : Nat
  k1 : Nat
  i1 : Nat
  k2 : Nat
  i2 : Nat
structure CPE where
  code : Nat
  ma : Nat
  ea : Nat
  mb : Nat
  eb : Nat
  on : Int
  ot : Nat
  k0 : Int
  k1 : Int
  k2 : Int
def EB : Nat := 104
def KB : Nat := 52
inductive BT (α : Type)
  | leaf (a : α)
  | node (l r : BT α)
noncomputable def pairUp {α : Type} (l : List (BT α)) : List (BT α) :=
  (List.rec (motive := fun _ => Option (BT α) → List (BT α))
    (fun o => Option.rec [] (fun a => [a]) o)
    (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) l) none
noncomputable def mkBT {α : Type} (d : Nat) (dflt : α) (l : List α) : BT α :=
  ((Nat.rec (motive := fun _ => List (BT α))
    ((l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf)
    (fun _ ls => pairUp ls) d).head?).getD (BT.leaf dflt)
noncomputable def btGet {α : Type} (dflt : α) (t : BT α) (d i : Nat) : α :=
  (Nat.rec (motive := fun _ => BT α → α) (fun t => BT.rec (motive := fun _ => α) (fun a => a) (fun _ _ _ _ => dflt) t)
    (fun k ih t => BT.rec (motive := fun _ => α) (fun a => a)
      (fun l r _ _ => cond (Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0) (ih l) (ih r)) t) d) t
noncomputable def len16 (code : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun l _ ih x => Nat.add (Nat.mul (Nat.mod x 257) l) (ih (Nat.div x 257)))
    [10, 10, 10, 10, 10, 10, 10, 10, 1, 2, 3, 4, 5, 6, 7, 8, 9, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 20]) code
noncomputable def corr (T : Nat) (lam : Int × Nat) (c : Nat) (b bq : Nat) (sig cb : Int × Nat) : Int :=
  let base : Int := cond (Nat.beq b 0)
    (Int.sub (cond (Nat.beq c 0) (Int.ofNat T) (cond (Nat.beq c 1) (Int.ofNat (Nat.div T 2)) 0))
      (Int.mul (Int.mul (Int.ofNat (Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 1)))) lam.1) (Int.subNatNat 1 c)))
    0
  let qv : Int := cond (Nat.beq b bq)
    (Int.mul (Int.ofNat (Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 sig.2)))) (Int.mul lam.1 sig.1)) 0
  Int.add (Int.add base qv) (Int.mul (Int.ofNat (Nat.div T (Nat.shiftLeft 1 (Nat.add lam.2 cb.2)))) (Int.mul lam.1 cb.1))
noncomputable def corrOK (T : Nat) (lam : List (Int × Nat)) (sig : Int × Nat) (cq : List (Int × Nat)) : Bool :=
  Nat.beq (Nat.mod T 2) 0 &&
  lam.all fun l => Nat.beq (Nat.mod T (Nat.shiftLeft 1 (Nat.add l.2 1))) 0 &&
    Nat.beq (Nat.mod T (Nat.shiftLeft 1 (Nat.add l.2 sig.2))) 0 &&
    cq.all fun c => Nat.beq (Nat.mod T (Nat.shiftLeft 1 (Nat.add l.2 c.2))) 0
noncomputable def corrRow (T : Nat) (lam : List (Int × Nat)) (bq : Nat) (sig : Int × Nat) (cq : List (Int × Nat)) :
    List (Int × Int × Int) :=
  (List.rec (motive := fun _ => Nat → List (Int × Int × Int)) (fun _ => [])
    (fun cb _ ih b => (corr T (lam.getD 0 (0, 0)) 0 b bq sig cb, corr T (lam.getD 1 (0, 0)) 1 b bq sig cb,
      corr T (lam.getD 2 (0, 0)) 2 b bq sig cb) :: ih (Nat.add b 1)) cq) 0
noncomputable def cpRow (x : Coord) (ks : List (Int × Int × Int)) (ys : List Coord) (os : List (Int × Nat))
    (tail : List CPE) : List CPE :=
  (List.rec (motive := fun _ => List (Int × Nat) → List (Int × Int × Int) → List CPE) (fun _ _ => tail)
    (fun y _ ih os ks => List.rec (motive := fun _ => List CPE) tail
      (fun o os' _ => List.rec (motive := fun _ => List CPE)
        (⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: ih os' [])
        (fun k ks' _ => ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: ih os' ks') ks) os) ys) os ks
noncomputable def cpList (cs : List Coord) (ks : List (Int × Int × Int)) : List CPE :=
  (List.rec (motive := fun _ => List (Int × Int × Int) → List CPE) (fun _ => [])
    (fun x ys ih ks => cpRow x ks (x :: ys) x.orow (ih [])) cs) ks
structure Ev where
  code : Nat
  cp : Bool
  ma : Nat
  ea : Nat
  mb : Nat
  eb : Nat
  on : Int
  ot : Nat
  k0 : Int
  k1 : Int
  k2 : Int
  x0 : Nat
  x1 : Nat
  x2 : Nat
  y0 : Nat
  y1 : Nat
  y2 : Nat
  sp : Bool
  g1c : Nat
  g1m : Nat
  g1e : Nat
  g2c : Nat
  g2m : Nat
  g2e : Nat
def addO (a b : Nat) : Nat := Nat.sub (Nat.add a b) OV
def Ev.comb (e f : Ev) : Ev :=
  ⟨e.code, e.cp || f.cp, cond e.cp e.ma f.ma, cond e.cp e.ea f.ea, cond e.cp e.mb f.mb, cond e.cp e.eb f.eb,
    cond e.cp e.on f.on, cond e.cp e.ot f.ot, cond e.cp e.k0 f.k0, cond e.cp e.k1 f.k1, cond e.cp e.k2 f.k2,
    addO e.x0 f.x0, addO e.x1 f.x1, addO e.x2 f.x2, addO e.y0 f.y0, addO e.y1 f.y1, addO e.y2 f.y2,
    e.sp || f.sp, cond e.sp e.g1c f.g1c, cond e.sp e.g1m f.g1m, cond e.sp e.g1e f.g1e, cond e.sp e.g2c f.g2c,
    cond e.sp e.g2m f.g2m, cond e.sp e.g2e f.g2e⟩
def evCP (c : CPE) : Ev :=
  ⟨c.code, true, c.ma, c.ea, c.mb, c.eb, c.on, c.ot, c.k0, c.k1, c.k2, OV, OV, OV, OV, OV, OV, false, 0, 0, 0, 0, 0, 0⟩
noncomputable def sideOf (ct : BT Coord) (nt : BT NormE) (k i : Nat) : Nat × Nat × Nat :=
  cond (Nat.beq k 0) (0, 4503599627370497, 52)
    (cond (Nat.beq k 1) (let c := btGet ⟨0, 1, 0, []⟩ ct 10 i; (c.code, c.m, c.e))
      (let n := btGet ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ nt 10 i; (n.code, n.m, n.e)))
noncomputable def evSplit (ct : BT Coord) (nt : BT NormE) (p : Split) : Ev :=
  let g1 := sideOf ct nt p.k1 p.i1
  let g2 := sideOf ct nt p.k2 p.i2
  ⟨p.code, false, 0, 0, 0, 0, 0, 0, 0, 0, 0, OV, OV, OV, OV, OV, OV, true, g1.1, g1.2.1, g1.2.2, g2.1, g2.2.1, g2.2.2⟩
noncomputable def mergeEv (xs : List Ev) : List Ev → List Ev :=
  List.rec (motive := fun _ => List Ev → List Ev) (fun ys => ys)
    (fun x xs' ih ys => List.rec (motive := fun _ => List Ev) (x :: xs')
      (fun y ys' ih2 => cond (Nat.ble x.code y.code)
        (cond (Nat.beq x.code y.code) (Ev.comb x y :: ih ys') (x :: ih (y :: ys')))
        (y :: ih2)) ys) xs
def Ev.pure (e : Ev) : Bool :=
  Nat.beq e.y0 OV && Nat.beq e.y1 OV && Nat.beq e.y2 OV && Nat.beq (Int.natAbs e.k0) 0 &&
    Nat.beq (Int.natAbs e.k1) 0 && Nat.beq (Int.natAbs e.k2) 0
noncomputable def alignV (U : List Ev) (l : List Item) : List Nat :=
  (List.rec (motive := fun _ => List Item → List Nat) (fun _ => [])
    (fun u _ ih l => List.casesOn (motive := fun _ => List Nat) l (OV :: ih [])
      (fun x l' => cond (Nat.beq x.1 u.code) (x.2 :: ih l') (OV :: ih (x :: l')))) U) l
noncomputable def alignOK (U : List Ev) (l : List Item) : Bool :=
  (List.rec (motive := fun _ => List Item → Bool) (fun l => l.isEmpty)
    (fun u _ ih l => List.casesOn (motive := fun _ => Bool) l true
      (fun x l' => cond (Nat.beq x.1 u.code) (ih l') (Nat.blt u.code x.1 && ih (x :: l')))) U) l
noncomputable def fill (U : List Ev) : List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Ev :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat → List Nat → List Nat → List Nat → List Ev)
    (fun _ _ _ _ _ _ => [])
    (fun u _ ih a b c d e f =>
      List.casesOn (motive := fun _ => List Ev) a [] fun a1 a' =>
      List.casesOn (motive := fun _ => List Ev) b [] fun b1 b' =>
      List.casesOn (motive := fun _ => List Ev) c [] fun c1 c' =>
      List.casesOn (motive := fun _ => List Ev) d [] fun d1 d' =>
      List.casesOn (motive := fun _ => List Ev) e [] fun e1 e' =>
      List.casesOn (motive := fun _ => List Ev) f [] fun f1 f' =>
      ⟨u.code, u.cp, u.ma, u.ea, u.mb, u.eb, u.on, u.ot, u.k0, u.k1, u.k2, a1, b1, c1, d1, e1, f1, u.sp, u.g1c, u.g1m,
        u.g1e, u.g2c, u.g2m, u.g2e⟩ :: ih a' b' c' d' e' f') U
def vval (cl q : Nat) (k : Int) (x y : Nat) : Int :=
  Int.sub k (Int.mul (Int.ofNat cl) (Int.add (Int.subNatNat y OV) (Int.mul (Int.ofNat q) (Int.subNatNat x OV))))
def mval (x : Nat) : Int := Int.subNatNat x OV
def Ev.bnd (e : Ev) : Nat :=
  cond e.cp (Nat.mul (Nat.mul e.ma e.mb) (Nat.shiftLeft 1 (Nat.sub EB (Nat.add e.ea e.eb))))
    (Nat.mul (Nat.mul e.g1m e.g2m) (Nat.shiftLeft 1 (Nat.sub EB (Nat.add e.g1e e.g2e))))
def absSum (cp : Bool) (v0 v1 v2 : Int) : Nat :=
  cond cp (Nat.add (Int.natAbs (Int.sub v0 v2)) (Int.natAbs (Int.sub v1 v2)))
    (Nat.add (Nat.add (Int.natAbs v0) (Int.natAbs v1)) (Int.natAbs v2))
def OVB : Nat := Nat.shiftLeft 1 2400
def evC (cl q cmo cme : Nat) (e : Ev) : Item × Nat × Nat :=
  cond e.pure
    (cond e.cp (Nat.add e.ot cme, Int.toNat (Int.add (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat cmo)) e.on) (Int.ofNat OVB)))
        (0, OVB),
      0, Nat.mul (absSum e.cp (mval e.x0) (mval e.x1) (mval e.x2)) e.bnd)
    (cond e.cp (e.ot, Int.toNat (Int.add (Int.mul (vval cl q e.k2 e.x2 e.y2) e.on) (Int.ofNat OVB))) (0, OVB),
     Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1) (vval cl q e.k2 e.x2 e.y2)) e.bnd, 0)
noncomputable def mergeO (O : Nat) (xs : List Item) : List Item → List Item :=
  List.rec (motive := fun _ => List Item → List Item) (fun ys => ys)
    (fun x xs' ih ys => List.rec (motive := fun _ => List Item) (x :: xs')
      (fun y ys' ih2 => cond (Nat.ble x.1 y.1)
        (cond (Nat.beq x.1 y.1) ((x.1, Nat.sub (Nat.add x.2 y.2) O) :: ih ys') (x :: ih (y :: ys')))
        (y :: ih2)) ys) xs
noncomputable def msortO (O : Nat) (l : List Item) : List Item :=
  let pairs : List (List Item) → List (List Item) := fun ls =>
    (List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeO O a l :: ih none) o) ls) none
  flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => pairs ls) 20)
def v2n (m : Nat) : Nat := Nat.log2 (Nat.land m (Nat.xor m (Nat.sub m 1)))
def mask96 : Nat := Nat.sub (Nat.shiftLeft 1 96) 1
def mask64 : Nat := (nat_lit 18446744073709551615)
def OV96 : Nat := Nat.shiftLeft 1 1104
def OV64 : Nat := Nat.shiftLeft 1 1136
def subOVS (y : Nat) : Int × Nat :=
  cond (Nat.beq y OV) (0, 0)
    (cond (Nat.beq (Nat.land y mask96) 0)
      (Int.subNatNat (Nat.shiftRight y 96) OV96, 96)
      (cond (Nat.beq (Nat.land y mask64) 0)
        (Int.subNatNat (Nat.shiftRight y 64) OV64, 64)
        (Int.subNatNat y OV, 0)))
def strip64N (n : Nat) : Nat × Nat :=
  cond (Nat.beq n 0) (0, 0)
    (cond (Nat.beq (Nat.land n mask64) 0)
      (let n1 := Nat.shiftRight n 64
       cond (Nat.beq (Nat.land n1 mask64) 0) (Nat.shiftRight n1 64, 128) (n1, 64))
      (n, 0))
def strip64I (z : Int) : Int × Nat :=
  Int.casesOn (motive := fun _ => Int × Nat) z
    (fun n => let p := strip64N n; (Int.ofNat p.1, p.2))
    (fun n => let p := strip64N (Nat.add n 1); (Int.negOfNat p.1, p.2))
def shlI (z : Int) (d : Nat) : Int :=
  Int.casesOn (motive := fun _ => Int) z
    (fun n => Int.ofNat (Nat.shiftLeft n d))
    (fun n => Int.negOfNat (Nat.shiftLeft (Nat.add n 1) d))
def addS (a b : Int × Nat) : Int × Nat :=
  cond (Nat.beq (Int.natAbs a.1) 0) b
    (cond (Nat.beq (Int.natAbs b.1) 0) a
      (cond (Nat.ble a.2 b.2)
        (Int.add a.1 (shlI b.1 (Nat.sub b.2 a.2)), a.2)
        (Int.add (shlI a.1 (Nat.sub a.2 b.2)) b.1, b.2)))
def subS (a b : Int × Nat) : Int × Nat := addS a (Int.neg b.1, b.2)
def uvalS (qo qe x y : Nat) : Int × Nat :=
  let py := subOVS y
  let px := cond (Nat.beq x OV) (0, 0) (Int.mul (Int.ofNat qo) (Int.subNatNat x OV), qe)
  addS py px
def noK (e : Ev) : Bool :=
  Nat.beq (Int.natAbs e.k0) 0 && Nat.beq (Int.natAbs e.k1) 0 && Nat.beq (Int.natAbs e.k2) 0
noncomputable def mergeAdd (xs : List Item) : List Item → List Item :=
  List.rec (motive := fun _ => List Item → List Item) (fun ys => ys)
    (fun x xs' ih ys => List.rec (motive := fun _ => List Item) (x :: xs')
      (fun y ys' ih2 => cond (Nat.ble x.1 y.1)
        (cond (Nat.beq x.1 y.1) ((x.1, Nat.add x.2 y.2) :: ih ys') (x :: ih (y :: ys')))
        (y :: ih2)) ys) xs
noncomputable def msortAdd (l : List Item) : List Item :=
  let pairs : List (List Item) → List (List Item) := fun ls =>
    (List.rec (motive := fun _ => Option (List Item) → List (List Item))
      (fun o => Option.rec [] (fun a => [a]) o)
      (fun l _ ih o => Option.rec (ih (some l)) (fun a => mergeAdd a l :: ih none) o) ls) none
  flat (Nat.rec (motive := fun _ => List (List Item)) (singles l) (fun _ ls => pairs ls) 20)
noncomputable def bpItemsFast (cl q clo cle qo qe cmo cme : Nat) (evs : List Ev) : List Item :=
  List.rec (motive := fun _ => List Item) []
    (fun e _ ih =>
      cond (e.cp && !Nat.beq (Int.natAbs e.on) 0)
        (cond e.pure
          (cond (Nat.beq e.x2 OV) ih
            ((Nat.add e.ot cme, Int.toNat (Int.add (Int.mul (Int.mul (Int.subNatNat OV e.x2) (Int.ofNat cmo)) e.on) (Int.ofNat OVB))) :: ih))
          (cond (noK e)
            (let us := uvalS qo qe e.x2 e.y2
             let un := strip64I us.1
             cond (Nat.beq (Int.natAbs un.1) 0) ih
               (let m := Int.mul (Int.neg (Int.mul (Int.ofNat clo) un.1)) e.on
                (Nat.add (Nat.add e.ot cle) (Nat.add us.2 un.2), Int.toNat (Int.add m (Int.ofNat OVB))) :: ih))
            (let vn := strip64I (vval cl q e.k2 e.x2 e.y2)
             cond (Nat.beq (Int.natAbs vn.1) 0) ih
               ((Nat.add e.ot vn.2, Int.toNat (Int.add (Int.mul vn.1 e.on) (Int.ofNat OVB))) :: ih))))
        ih) evs
noncomputable def eiLocFast (qo qe : Nat) (evs : List Ev) : List Item :=
  List.rec (motive := fun _ => List Item) []
    (fun e _ ih =>
      cond e.pure ih
        (cond (noK e)
          (let b := e.bnd
           let u0 := uvalS qo qe e.x0 e.y0
           let u1 := uvalS qo qe e.x1 e.y1
           let u2 := uvalS qo qe e.x2 e.y2
           cond e.cp
             (let d0 := subS u0 u2; let n0 := strip64N (Int.natAbs d0.1)
              let d1 := subS u1 u2; let n1 := strip64N (Int.natAbs d1.1)
              let t1 := cond (Nat.beq n1.1 0) ih ((Nat.add d1.2 n1.2, Nat.mul n1.1 b) :: ih)
              cond (Nat.beq n0.1 0) t1 ((Nat.add d0.2 n0.2, Nat.mul n0.1 b) :: t1))
             (let n0 := strip64N (Int.natAbs u0.1)
              let n1 := strip64N (Int.natAbs u1.1)
              let n2 := strip64N (Int.natAbs u2.1)
              let t2 := cond (Nat.beq n2.1 0) ih ((Nat.add u2.2 n2.2, Nat.mul n2.1 b) :: ih)
              let t1 := cond (Nat.beq n1.1 0) t2 ((Nat.add u1.2 n1.2, Nat.mul n1.1 b) :: t2)
              cond (Nat.beq n0.1 0) t1 ((Nat.add u0.2 n0.2, Nat.mul n0.1 b) :: t1)))
          ih)) evs
noncomputable def eiPureFast (evs : List Ev) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun e _ ih => cond e.pure (Nat.mul (absSum e.cp (mval e.x0) (mval e.x1) (mval e.x2)) e.bnd :: ih) ih) evs
noncomputable def eiKFast (cl q : Nat) (evs : List Ev) : List Nat :=
  List.rec (motive := fun _ => List Nat) []
    (fun e _ ih =>
      cond e.pure ih
        (cond (noK e) ih
          (Nat.mul (absSum e.cp (vval cl q e.k0 e.x0 e.y0) (vval cl q e.k1 e.x1 e.y1) (vval cl q e.k2 e.x2 e.y2)) e.bnd :: ih))) evs
def evOK (e : Ev) : Bool :=
  cond e.cp (Nat.ble (Nat.add e.ea e.eb) EB)
    (e.sp && Nat.beq (Nat.add (Nat.div e.code PM) (Nat.mod e.code PM)) (Nat.add e.g1c e.g2c) &&
      Nat.ble (Nat.add e.g1e e.g2e) EB)
noncomputable def pairSum {α : Type} (add : α → α → α) (l : List α) : List α :=
  (List.rec (motive := fun _ => Option α → List α) (fun o => Option.rec [] (fun a => [a]) o)
    (fun t _ ih o => Option.rec (ih (some t)) (fun a => add a t :: ih none) o) l) none
noncomputable def bsum {α : Type} (z : α) (add : α → α → α) (l : List α) : α :=
  ((Nat.rec (motive := fun _ => List α) l (fun _ ls => pairSum add ls) 24).head?).getD z
noncomputable def sortedStrict (l : List Item) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun x _ ih lo => Nat.ble lo x.1 && ih (Nat.add x.1 1)) l) 0
noncomputable def coordsOK (QO : Nat) (cs : List Coord) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun c _ ih lo => decide ((0 : Int) ≤ (c.orow.headD (0, 0)).1) &&
      Nat.ble (Nat.shiftLeft (Int.toNat (c.orow.headD (0, 0)).1) (Nat.add (c.orow.headD (0, 0)).2 (Nat.mul 2 c.e)))
        (Nat.mul (Nat.mul c.m c.m) QO) &&
      Nat.ble c.e 52 && Nat.ble (len16 c.code) 20 && Nat.ble lo c.code && ih (Nat.add c.code 1)) cs) 0
noncomputable def normsOK (QO : Nat) (ct : BT Coord) (ns : List NormE) : Bool :=
  List.rec (motive := fun _ => Bool) true
    (fun n _ ih => Nat.ble n.e 52 && Nat.ble (len16 n.code) 20 &&
      cond (Nat.beq n.kind 2)
        (decide ((0 : Int) ≤ n.pn) && Nat.ble (Nat.mul (Int.toNat n.pn) (Nat.shiftLeft 1 (Nat.mul 2 n.e))) (Nat.mul (Nat.mul n.m n.m) n.qn))
        (let a := btGet ⟨0, 1, 0, []⟩ ct 10 n.ia
         let b := btGet ⟨0, 1, 0, []⟩ ct 10 n.ib
         Nat.beq n.kind 4 && Nat.beq (Nat.mul 2 n.code) (Nat.add a.code b.code) &&
         Nat.ble (len16 a.code) 20 && Nat.ble (len16 b.code) 20 &&
         Nat.ble (Nat.shiftLeft (Nat.mul (Int.toNat (a.orow.headD (0, 0)).1) (Int.toNat (b.orow.headD (0, 0)).1))
             (Nat.add (Nat.add (a.orow.headD (0, 0)).2 (b.orow.headD (0, 0)).2) (Nat.mul 4 n.e)))
           (Nat.mul (Nat.mul (Nat.mul n.m n.m) (Nat.mul n.m n.m)) (Nat.mul QO QO))) && ih) ns
noncomputable def dotI (u v : List Int) : Int :=
  (List.rec (motive := fun _ => List Int → Int) (fun _ => 0)
    (fun x _ ih v => List.casesOn (motive := fun _ => Int) v 0 (fun y r => Int.add (Int.mul x y) (ih r))) u) v
def WG : Nat := 400
noncomputable def spread (n B : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat × Nat) (B, 0)
    (fun _ p => (Nat.shiftRight p.1 wF, Nat.add (Nat.shiftLeft p.2 WG) (Nat.mod p.1 (Nat.shiftLeft 1 wF)))) n).2
noncomputable def gPack (Ss : List Nat) (li : List Int) : Nat × Nat × Int :=
  (List.rec (motive := fun _ => List Int → Nat × Nat × Int) (fun _ => (0, 0, 0))
    (fun S _ ih li => List.casesOn (motive := fun _ => Nat × Nat × Int) li (0, 0, 0) (fun c li' =>
      let r := ih li'
      Int.casesOn (motive := fun _ => Nat × Nat × Int) c
        (fun m => (Nat.add (Nat.mul m S) r.1, r.2.1, Int.add (Int.ofNat m) r.2.2))
        (fun m => (r.1, Nat.add (Nat.mul (Nat.add m 1) S) r.2.1, Int.add (Int.negSucc m) r.2.2)))) Ss) li
noncomputable def gInts (n : Nat) (g : Nat × Nat × Int) : List Int :=
  (Nat.rec (motive := fun _ => Nat → Nat → List Int) (fun _ _ => [])
    (fun _ ih P M => Int.sub (Int.subNatNat (Nat.mod P (Nat.shiftLeft 1 WG)) (Nat.mod M (Nat.shiftLeft 1 WG)))
        (Int.mul (Int.ofNat offF) g.2.2) :: ih (Nat.shiftRight P WG) (Nat.shiftRight M WG)) n) g.1 g.2.1
noncomputable def trN2 (n : Nat) (rows : List Nat) (LN DN : List (List Int)) : Int :=
  let Ss := rows.map fun A => spread n (rev wF n A)
  let G := LN.map fun li => gInts n (gPack Ss li)
  dotI (DN.flatten) ((G.map fun gi => G.map fun gj => dotI gi gj).flatten)
noncomputable def dinvOK (QDD QD : Nat) (DDN DN : List (List Int)) : Bool :=
  [0, 1, 2, 3, 4, 5].all fun i => [0, 1, 2, 3, 4, 5].all fun j =>
    decide (dotI (DDN.getD i []) (DN.map fun r => r.getD j 0) = cond (Nat.beq i j) (Int.ofNat (Nat.mul QDD QD)) 0)
structure Cert where
  blocks : List Block
  DL : Nat
  wid : List Nat
  Lint : List (List (List Int))
  Gs : List Nat
  Smom : Nat
  Sloc : Nat
  S : Nat
  QO : Nat
  coords : List Coord
  QL : Nat
  LN : List (List Int)
  QDD : Nat
  DDN : List (List Int)
  QD : Nat
  DN : List (List Int)
  lam : List (Int × Nat)
  sig : Int × Nat
  bq : Nat
  cq : List (Int × Nat)
  norms : List NormE
  splits : List Split
  y1m : List Nat
noncomputable def blockOut (ce : Cert) (blk : Block) : List Item :=
  Kind.rec (motive := fun _ => List Item) (momOut blk) (locOut ce.DL ce.wid ce.Lint ce.Gs blk) blk.kind
noncomputable def rowOK (n : Nat) (A : Nat) : Bool :=
  Nat.blt A (Nat.shiftLeft 1 (Nat.mul wF n)) &&
    Nat.beq (Nat.land A (Nat.mul (ones wF n) (Nat.sub (Nat.shiftLeft 1 wF) (Nat.shiftLeft 1 34)))) 0
noncomputable def blockOK (ce : Cert) (blk : Block) : Bool :=
  (blk.groups ++ blk.rest).all (fun g => g.rows.all (rowOK blk.n) &&
    Kind.rec (motive := fun _ => Bool)
      (Nat.beq g.rows.length 1 && Nat.ble 1 g.u.length && Nat.ble g.u.length 2)
      (Nat.beq g.u.length 1 && Nat.ble (Nat.add g.lo g.rows.length) 20) blk.kind) &&
  Nat.ble 1 blk.n &&
  Kind.rec (motive := fun _ => Bool) true
    (blk.rest.isEmpty && pwOK ce.DL ce.wid ce.Lint blk.mu) blk.kind
noncomputable def classList (c : Nat) (l : Bool) (bs : List Block) (outs : List (List Item)) : List Item :=
  (List.rec (motive := fun _ => List (List Item) → List Item) (fun _ => [])
    (fun b _ ih outs => List.casesOn (motive := fun _ => List Item) outs []
      (fun o os => cond (Nat.beq b.cls c && (Kind.rec (motive := fun _ => Bool) (!l) l b.kind))
        (merge o (ih os)) (ih os))) bs) outs
abbrev finalIneq (D1 T QO : Nat) (tr BP : Int) (EI : Nat) : Bool :=
  decide (Int.mul 857507252917251 (Int.ofNat (Nat.mul (Nat.mul D1 T) (Nat.shiftLeft QO EB))) ≤
    Int.mul 1000000000000000 (Int.sub (Int.add (Int.mul tr (Int.ofNat (Nat.mul T (Nat.shiftLeft QO EB))))
        (Int.mul BP (Int.ofNat (Nat.shiftLeft D1 EB))))
      (Int.ofNat (Nat.mul EI (Nat.mul D1 QO)))))
noncomputable def checkWith (ce : Cert) (outs : List (List Item)) : Bool :=
  let T := Nat.shiftLeft ce.S KB
  let cl := Nat.div T ce.Sloc
  let cle := v2n cl
  let clo := Nat.shiftRight cl cle
  let q := Nat.div ce.Sloc ce.Smom
  let qe := v2n q
  let qo := Nat.shiftRight q qe
  let cm := Nat.mul cl q
  let cme := v2n cm
  let cmo := Nat.shiftRight cm cme
  let ct := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
  let nt := mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
  let cps := cpList ce.coords (corrRow T ce.lam ce.bq ce.sig ce.cq)
  let U := mergeEv (cps.map evCP) (ce.splits.map (evSplit ct nt))
  let x0 := classList 0 false ce.blocks outs
  let x1 := classList 1 false ce.blocks outs
  let x2 := classList 2 false ce.blocks outs
  let y0 := classList 0 true ce.blocks outs
  let y1 := classList 1 true ce.blocks outs
  let y2 := classList 2 true ce.blocks outs
  let evs := fill U (alignV U x0) (alignV U x1) (alignV U x2) (alignV U y0) (alignV U y1) (alignV U y2)
  let bpList := bpItemsFast cl q clo cle qo qe cmo cme evs
  let BP := bsum 0 Int.add ((msortO OVB bpList).map fun x =>
    Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1)))
  let eiP := bsum 0 Nat.add (eiPureFast evs)
  let eiK := bsum 0 Nat.add (eiKFast cl q evs)
  let eiL := bsum 0 Nat.add ((msortAdd (eiLocFast qo qe evs)).map fun x => Nat.shiftLeft x.2 x.1)
  let EI := Nat.add eiK (Nat.add (Nat.mul eiL cl) (Nat.mul eiP cm))
  let D1 := Nat.mul (Nat.mul ce.QD (Nat.mul ce.QL ce.QL)) (Nat.shiftLeft 1 64)
  let tr := trN2 ce.coords.length ce.y1m ce.LN ce.DN
  U.all evOK && sortedStrict (ce.splits.map fun p => (p.code, 0)) && alignOK U x0 && alignOK U x1 && alignOK U x2 &&
  alignOK U y0 && alignOK U y1 && alignOK U y2 && sortedStrict (U.map fun e => (e.code, 0)) &&
  sortedStrict x0 && sortedStrict x1 && sortedStrict x2 && sortedStrict y0 && sortedStrict y1 && sortedStrict y2 &&
  ce.blocks.all (blockOK ce) && Nat.beq ce.blocks.length outs.length &&
  Nat.beq (Nat.mod ce.S ce.Smom) 0 && Nat.beq (Nat.mod ce.S ce.Sloc) 0 && Nat.beq (Nat.mod ce.Sloc ce.Smom) 0 &&
  Nat.beq (Nat.mod T ce.Sloc) 0 && Nat.ble 1 cm &&
  (Nat.beq (Nat.shiftLeft cmo cme) cm && Nat.beq (Nat.shiftLeft clo cle) cl && Nat.beq (Nat.shiftLeft qo qe) q &&
   bpList.all (fun it => Nat.ble (Int.natAbs (Int.subNatNat it.2 OVB)) (Nat.shiftLeft 1 2376))) &&
  coordsOK ce.QO ce.coords && normsOK ce.QO ct ce.norms && dinvOK ce.QDD ce.QD ce.DDN ce.DN &&
  corrOK T ce.lam ce.sig ce.cq && Nat.beq ce.cq.length ce.coords.length && Nat.beq ce.lam.length 3 &&
  finalIneq D1 T ce.QO tr BP EI
noncomputable def checkStatic (ce : Cert) (bpLit : Int) (eiLit : Nat) : Bool :=
  let T := Nat.shiftLeft ce.S KB
  let cl := Nat.div T ce.Sloc
  let q := Nat.div ce.Sloc ce.Smom
  let cm := Nat.mul cl q
  let ct := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
  let D1 := Nat.mul (Nat.mul ce.QD (Nat.mul ce.QL ce.QL)) (Nat.shiftLeft 1 64)
  let tr := trN2 ce.coords.length ce.y1m ce.LN ce.DN
  sortedStrict (ce.splits.map fun p => (p.code, 0)) &&
  ce.blocks.all (blockOK ce) &&
  Nat.beq (Nat.mod ce.S ce.Smom) 0 && Nat.beq (Nat.mod ce.S ce.Sloc) 0 && Nat.beq (Nat.mod ce.Sloc ce.Smom) 0 &&
  Nat.beq (Nat.mod T ce.Sloc) 0 && Nat.ble 1 cm &&
  coordsOK ce.QO ce.coords && normsOK ce.QO ct ce.norms && dinvOK ce.QDD ce.QD ce.DDN ce.DN &&
  corrOK T ce.lam ce.sig ce.cq && Nat.beq ce.cq.length ce.coords.length && Nat.beq ce.lam.length 3 &&
  finalIneq D1 T ce.QO tr bpLit eiLit
def ieqI (a b : Int) : Bool :=
  Int.casesOn (motive := fun _ => Bool) a
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun n => Nat.beq m n) (fun _ => false))
    (fun m => Int.casesOn (motive := fun _ => Bool) b (fun _ => false) (fun n => Nat.beq m n))
theorem ieqI_eq : ∀ a b : Int, ieqI a b = true → a = b
  | Int.ofNat m, Int.ofNat n, h => congrArg Int.ofNat (Nat.eq_of_beq_eq_true h)
  | Int.ofNat _, Int.negSucc _, h => nomatch h
  | Int.negSucc _, Int.ofNat _, h => nomatch h
  | Int.negSucc m, Int.negSucc n, h => congrArg Int.negSucc (Nat.eq_of_beq_eq_true h)
noncomputable def checkBP (ce : Cert) (outs : List (List Item)) (bpLit : Int) : Bool :=
  let T := Nat.shiftLeft ce.S KB
  let cl := Nat.div T ce.Sloc
  let cle := v2n cl
  let clo := Nat.shiftRight cl cle
  let q := Nat.div ce.Sloc ce.Smom
  let qe := v2n q
  let qo := Nat.shiftRight q qe
  let cm := Nat.mul cl q
  let cme := v2n cm
  let cmo := Nat.shiftRight cm cme
  let ct := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
  let nt := mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
  let cps := cpList ce.coords (corrRow T ce.lam ce.bq ce.sig ce.cq)
  let U := mergeEv (cps.map evCP) (ce.splits.map (evSplit ct nt))
  let x0 := classList 0 false ce.blocks outs
  let x1 := classList 1 false ce.blocks outs
  let x2 := classList 2 false ce.blocks outs
  let y0 := classList 0 true ce.blocks outs
  let y1 := classList 1 true ce.blocks outs
  let y2 := classList 2 true ce.blocks outs
  let evs := fill U (alignV U x0) (alignV U x1) (alignV U x2) (alignV U y0) (alignV U y1) (alignV U y2)
  let bpList := bpItemsFast cl q clo cle qo qe cmo cme evs
  let BP := bsum 0 Int.add ((msortO OVB bpList).map fun x =>
    Int.mul (Int.subNatNat x.2 OVB) (Int.ofNat (Nat.shiftLeft 1 x.1)))
  U.all evOK && alignOK U x0 && alignOK U x1 && alignOK U x2 &&
  alignOK U y0 && alignOK U y1 && alignOK U y2 && sortedStrict (U.map fun e => (e.code, 0)) &&
  sortedStrict x0 && sortedStrict x1 && sortedStrict x2 && sortedStrict y0 && sortedStrict y1 && sortedStrict y2 &&
  Nat.beq ce.blocks.length outs.length &&
  (Nat.beq (Nat.shiftLeft cmo cme) cm && Nat.beq (Nat.shiftLeft clo cle) cl && Nat.beq (Nat.shiftLeft qo qe) q &&
   bpList.all (fun it => Nat.ble (Int.natAbs (Int.subNatNat it.2 OVB)) (Nat.shiftLeft 1 2376))) &&
  ieqI BP bpLit
noncomputable def checkEI (ce : Cert) (outs : List (List Item)) (eiLit : Nat) : Bool :=
  let T := Nat.shiftLeft ce.S KB
  let cl := Nat.div T ce.Sloc
  let q := Nat.div ce.Sloc ce.Smom
  let qe := v2n q
  let qo := Nat.shiftRight q qe
  let cm := Nat.mul cl q
  let ct := mkBT 10 ⟨0, 1, 0, []⟩ ce.coords
  let nt := mkBT 10 ⟨0, 0, 1, 0, 0, 1, 0, 0⟩ ce.norms
  let cps := cpList ce.coords (corrRow T ce.lam ce.bq ce.sig ce.cq)
  let U := mergeEv (cps.map evCP) (ce.splits.map (evSplit ct nt))
  let x0 := classList 0 false ce.blocks outs
  let x1 := classList 1 false ce.blocks outs
  let x2 := classList 2 false ce.blocks outs
  let y0 := classList 0 true ce.blocks outs
  let y1 := classList 1 true ce.blocks outs
  let y2 := classList 2 true ce.blocks outs
  let evs := fill U (alignV U x0) (alignV U x1) (alignV U x2) (alignV U y0) (alignV U y1) (alignV U y2)
  let eiP := bsum 0 Nat.add (eiPureFast evs)
  let eiK := bsum 0 Nat.add (eiKFast cl q evs)
  let eiL := bsum 0 Nat.add ((msortAdd (eiLocFast qo qe evs)).map fun x => Nat.shiftLeft x.2 x.1)
  let EI := Nat.add eiK (Nat.add (Nat.mul eiL cl) (Nat.mul eiP cm))
  Nat.beq EI eiLit
theorem checkWith_of_parts (ce : Cert) (outs : List (List Item)) (bpLit : Int) (eiLit : Nat)
    (hs : checkStatic ce bpLit eiLit = true)
    (hbp : checkBP ce outs bpLit = true)
    (hei : checkEI ce outs eiLit = true) :
    checkWith ce outs = true := by
  unfold checkStatic at hs
  unfold checkBP at hbp
  unfold checkEI at hei
  unfold checkWith
  simp only [Bool.and_eq_true] at hs hbp ⊢
  rcases hs with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨s1, s2⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩, sfin⟩
  rcases hbp with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, d10⟩, d11⟩, d12⟩, d13⟩, d14⟩, d15⟩, d16⟩, hbp_eq⟩
  have hbp' := ieqI_eq _ _ hbp_eq
  have hei' := Nat.eq_of_beq_eq_true hei
  rw [← hbp', ← hei'] at sfin
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨d1, s1⟩, d2⟩, d3⟩, d4⟩, d5⟩, d6⟩, d7⟩, d8⟩, d9⟩, d10⟩, d11⟩, d12⟩, d13⟩, d14⟩, s2⟩, d15⟩, s3⟩, s4⟩, s5⟩, s6⟩, s7⟩, d16⟩, s8⟩, s9⟩, s10⟩, s11⟩, s12⟩, s13⟩, sfin⟩
theorem checkStatic_blocks (ce : Cert) (bpLit : Int) (eiLit : Nat) (h : checkStatic ce bpLit eiLit = true) :
    ce.blocks.all (blockOK ce) = true := by
  unfold checkStatic at h
  simp only [Bool.and_eq_true] at h
  exact h.1.1.1.1.1.1.1.1.1.1.1.1.2
noncomputable def dropZeroO (O : Nat) (l : List Item) : List Item :=
  List.rec (motive := fun _ => List Item) [] (fun x _ ih => cond (Nat.beq x.2 O) ih (x :: ih)) l
noncomputable def split96 (l : List Item) : List Item × List Item :=
  List.rec (motive := fun _ => List Item × List Item) ([], [])
    (fun x _ ih =>
      cond (Nat.beq (Nat.land x.2 mask96) 0)
        (ih.1, (x.1, Nat.shiftRight x.2 96) :: ih.2)
        (x :: ih.1, ih.2)) l
noncomputable def eqMerge96 (lo : List Item) : List Item → List Item → Bool :=
  List.rec (motive := fun _ => List Item → List Item → Bool)
    (fun hi lit =>
      (List.rec (motive := fun _ => List Item → Bool)
        (fun lit => List.casesOn (motive := fun _ => Bool) lit true (fun _ _ => false))
        (fun y _ ih lit =>
          cond (Nat.beq y.2 OV96) (ih lit)
            (List.casesOn (motive := fun _ => Bool) lit false
              (fun z lit' => Nat.beq y.1 z.1 && Nat.beq (Nat.land z.2 mask96) 0 &&
                Nat.beq y.2 (Nat.shiftRight z.2 96) && ih lit'))) hi) lit)
    (fun x _ ihx hi lit =>
      (List.rec (motive := fun _ => List Item → Bool)
        (fun lit =>
          cond (Nat.beq x.2 OV) (ihx [] lit)
            (List.casesOn (motive := fun _ => Bool) lit false
              (fun z lit' => Nat.beq x.1 z.1 && Nat.beq x.2 z.2 && ihx [] lit')))
        (fun y hi' ihy lit =>
          cond (Nat.ble x.1 y.1)
            (cond (Nat.beq x.1 y.1)
              (let v := Nat.sub (Nat.add x.2 (Nat.shiftLeft y.2 96)) OV
               cond (Nat.beq v OV) (ihx hi' lit)
                 (List.casesOn (motive := fun _ => Bool) lit false
                   (fun z lit' => Nat.beq x.1 z.1 && Nat.beq v z.2 && ihx hi' lit')))
              (cond (Nat.beq x.2 OV) (ihx (y :: hi') lit)
                (List.casesOn (motive := fun _ => Bool) lit false
                  (fun z lit' => Nat.beq x.1 z.1 && Nat.beq x.2 z.2 && ihx (y :: hi') lit'))))
            (cond (Nat.beq y.2 OV96) (ihy lit)
              (List.casesOn (motive := fun _ => Bool) lit false
                (fun z lit' => Nat.beq y.1 z.1 && Nat.beq (Nat.land z.2 mask96) 0 &&
                  Nat.beq y.2 (Nat.shiftRight z.2 96) && ihy lit')))) hi) lit) lo
noncomputable def locOutS96Eq (DL : Nat) (wid : List Nat) (Lint : List (List (List Int))) (Gs : List Nat)
    (blk : Block) (lit : List Item) : Bool :=
  let bc := bconst blk.n
  let sp := split96 (locGroups bc blk.k (locSlots Gs) (prepGroups bc (pwTable DL wid Lint blk.mu) blk.groups))
  eqMerge96 (msort sp.1) (dropZeroO OV96 (msortO OV96 sp.2)) lit
noncomputable def check (ce : Cert) : Bool := checkWith ce (ce.blocks.map (blockOut ce))
end Distinct67.WPF
end Src_Distinct67_WPF_Final
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
