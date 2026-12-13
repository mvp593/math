/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolvePass
import OAI.Computability.IntegerMultiplication.Staff.Nat
import OAI.Computability.IntegerMultiplication.Carry.Shrink
import Mathlib.FieldTheory.PrimitiveElement

/-! # Actual odd-extension node enumeration and projection

The tape extracts radix-p digits by repeated division of the row ordinal,
low digit first. The node table is not advice. The choice of a power basis
for reading the generated words belongs only to the proof, not the tape. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open NativeLiveFieldStep Module
set_option maxHeartbeats 1300000

def divide (q : Tally × Tally) := (Staff.quot (q.2,q.1)).1
def divPow (q : Tally × Tally × Tally) :=
  ((fun x => divide (q.2.1,x))^[q.1.length]) q.2.2

def digitWord (q : (Tally × Tally) × Tally) : Word :=
  Carry.born (Staff.quot (divPow (q.2,q.1),q.1.1)).2.length

def nodeWord (q : (Tally × Tally) × Tally) : E := tab digitWord ((q.1.1,q.2),q.1.2)

def nodes (q : (Tally × Tally) × Tally) : Row := tab nodeWord q

@[fun_prop] theorem divide_poly : Poly divide := Easy.exchange.poly.compose Staff.stable_q.fstCompose

theorem divide_tally (p a : ℕ) : divide (tally p,tally a) = tally (a/p) :=
  congrArg Prod.fst (Staff.quot_r a p)

@[fun_prop] theorem divPow_poly : Poly divPow := by
  refine Poly.bounder divide divide_poly 0 ?_
  intro x y
  rw [← recover_tally x,← recover_tally y,divide_tally]
  simp only [size_tally,tally_length,zero_mul,zero_add]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)) _

theorem divPow_tally (p a i : ℕ) : divPow (tally i,tally p,tally a) = tally (a/p^i) := by
  simp only [divPow,tally_length]
  induction i with
  | zero => simp
  | succ i ih => rw [Function.iterate_succ_apply',ih,divide_tally,Nat.div_div_eq_div_mul,pow_succ]

@[fun_prop] theorem digitWord_poly : Poly digitWord :=
  ((show Poly (fun q : (Tally × Tally) × Tally => (divPow (q.2,q.1),q.1.1)) by fun_prop).compose
    Staff.stable_q.sndCompose).compose Carry.easy_chart.poly

@[fun_prop] theorem nodeWord_poly : Poly nodeWord :=
  (show Poly (fun q : (Tally × Tally) × Tally => ((q.1.1,q.2),q.1.2)) by fun_prop).compose
    (tab_poly digitWord_poly)

@[fun_prop] theorem nodes_poly : Poly nodes := tab_poly nodeWord_poly

theorem nodes_bounded : ∃ C e : ℕ,
    let budget (x : (Tally × Tally) × Tally) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (nodes x)) :=
  poly_bounded_local nodes_poly

def digits (p n a : ℕ) : E := List.ofFn (fun i : Fin n => Carry.born (a/p^i.val % p))

theorem digitWord_eq (p a i : ℕ) : digitWord ((tally p,tally a),tally i) = Carry.born (a/p^i % p) := by
  rw [digitWord,divPow_tally,Staff.quot_r]; simp [Staff.box]

@[simp] theorem nodeWord_eq (p n a : ℕ) : nodeWord ((tally p,tally n),tally a) = digits p n a := by
  simp only [nodeWord,tab_tally,digitWord_eq,digits]

theorem nodes_eq (p n r : ℕ) : nodes ((tally p,tally n),tally r) =
    List.ofFn (fun i : Fin r => digits p n i.val) := by simp [nodes]

/-- Return the first (constant) coefficient, reducing to a fixed-width word. -/
def constantWord (q : Header × E) : Word := fpMod (q.1.1,Iter.pick [] (q.2,[]))

def projectRow (q : Header × Row) : List Word := polyPush constantWord q

def projectPair (q : Header × Checks) := (projectRow (q.1,q.2.1),projectRow (q.1,q.2.2))

@[fun_prop] theorem constantWord_poly : Poly constantWord :=
  (show Poly (fun q : Header × E => (q.1.1,Iter.pick ([] : Word) (q.2,([] : Tally)))) from
    (show Poly (fun q : Header × E => q.1.1) by fun_prop).pair
      ((show Poly (fun q : Header × E => (q.2,([] : Tally))) by fun_prop).compose
        (Iter.facile _).poly)).compose fpMod_poly
@[fun_prop] theorem projectRow_poly : Poly projectRow := Poly.push default [] constantWord_poly
@[fun_prop] theorem projectPair_poly : Poly projectPair := by unfold projectPair; fun_prop

noncomputable section
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]

/-- A power-basis readout of an actual header. -/
structure Presentation (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [Algebra (ZMod p) K] where
  d : Header
  α : K
  valid : Valid d p α
  basis : Basis (Fin (width d)) (ZMod p) K
  powers : ∀ i, basis i = α ^ i.val

/-- This equality does not require irreducibility, only a power basis. -/
theorem read_eq_basis (d : Header) (α : K) {n : ℕ} (hn : width d = n)
    (B : Basis (Fin n) (ZMod p) K) (hB : ∀ i, B i = α ^ i.val) (x : E) :
    read d α x = B.equivFun.symm (fun i => (value (x[i.val]?.getD []) : ZMod p)) := by
  rw [read,hn,Basis.equivFun_symm_apply,← Fin.sum_univ_eq_sum_range]
  simp only [hB,Algebra.smul_def,map_natCast]

namespace Presentation
variable (P : Presentation p K)

def zeroIndex : Fin (width P.d) := ⟨0,P.valid.pos⟩

def encode (x : K) : E := List.ofFn (fun i => Carry.born (P.basis.coord i x).val)

theorem coord_read (x : E) (i : Fin (width P.d)) :
    P.basis.coord i (read P.d P.α x) = (value (x[i.val]?.getD []) : ZMod p) := by
  rw [read_eq_basis _ _ rfl P.basis P.powers,Basis.coord_equivFun_symm]

@[simp] theorem read_encode (x : K) : read P.d P.α (P.encode x) = x := by
  apply P.basis.equivFun.injective
  funext i
  change P.basis.coord i _ = P.basis.coord i _
  have hi : i.val < (P.encode x).length := by simp [encode]
  rw [P.coord_read,List.getElem?_eq_getElem hi,Option.getD_some]
  simp [encode,Carry.birthValue]

/-- All rows are generated by one counter, not `equivFinOfCardEq`. -/
def point {r : ℕ} (i : Fin r) : K := read P.d P.α (digits p (width P.d) i.val)

theorem point_coord {r : ℕ} (i : Fin r) (j : Fin (width P.d)) :
    P.basis.coord j (P.point i) = ((i.val / p^j.val % p : ℕ) : ZMod p) := by
  have hj : j.val < (digits p (width P.d) i.val).length := by simp [digits]
  rw [point, P.coord_read,List.getElem?_eq_getElem hj,Option.getD_some]
  simp [digits,Carry.birthValue]

theorem point_injective {r : ℕ} (hr : r ≤ p ^ width P.d) :
    Function.Injective (P.point (r := r)) := by
  intro a b hab
  have h : (finFunctionFinEquiv (m := p) (n := width P.d)).symm (a.castLE hr) =
      finFunctionFinEquiv.symm (b.castLE hr) := by
    funext i; apply Fin.ext
    change a.val / p^i.val % p = b.val / p^i.val % p
    have he := congrArg (P.basis.coord i) hab
    rw [P.point_coord,P.point_coord] at he
    simpa [ZMod.val_natCast] using congrArg ZMod.val he
  exact Fin.ext (congrArg (fun i : Fin (p ^ width P.d) => i.val) (finFunctionFinEquiv.symm.injective h))

/-- Linear return projection: take the constant coefficient and re-embed. -/
def π : K →+ K :=
  (algebraMap (ZMod p) K).toAddMonoidHom.comp (P.basis.coord P.zeroIndex).toAddMonoidHom

theorem π_mul (c : ZMod p) (x : K) :
    P.π (algebraMap (ZMod p) K c * x) = algebraMap (ZMod p) K c * P.π x := by
  change algebraMap (ZMod p) K (P.basis.coord P.zeroIndex _) = _
  rw [← Algebra.smul_def,map_smul,smul_eq_mul,map_mul]; rfl

@[simp] theorem π_one : P.π 1 = 1 := by
  have h : P.basis P.zeroIndex = 1 := by rw [P.powers]; simp [zeroIndex]
  change algebraMap (ZMod p) K (P.basis.coord P.zeroIndex 1) = 1
  rw [← congrArg (P.basis.coord P.zeroIndex) h]
  simp [Basis.coord_apply]

@[simp] theorem π_base (c : ZMod p) :
    P.π (algebraMap (ZMod p) K c) = algebraMap (ZMod p) K c := by
  simpa using P.π_mul c 1

theorem constantWord_read (x : E) :
    algebraMap (ZMod p) K (value (constantWord (P.d,x)) : ZMod p) = P.π (read P.d P.α x) := by
  have hp : 0 < value P.d.1 := P.valid.modulus.symm ▸ P.valid.prime
  change _ = algebraMap (ZMod p) K (P.basis.coord P.zeroIndex (read P.d P.α x))
  rw [P.coord_read,constantWord,fpMod_value _ _ hp,P.valid.modulus,ZMod.natCast_mod]
  cases x <;> simp [zeroIndex,Iter.pick,List.headD_eq_head?_getD]
end Presentation
end

#print axioms nodes_bounded
#print axioms Presentation.point_injective
#print axioms Presentation.read_encode
#print axioms Presentation.π_mul
#print axioms Presentation.constantWord_read
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
