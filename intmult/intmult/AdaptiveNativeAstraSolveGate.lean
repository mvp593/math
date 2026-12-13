/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolvePass
import SpectralSwap

/-! # Local routing gate for a pair of check rows

One input is the resident record and one is the record obtained by a
physical query. The two comparison bits are low and high, respectively;
neither is true at fixed points. Inverse division is done only on moving
pairs. Repeated application never increases the record cap. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open NativeLiveFieldStep
set_option maxHeartbeats 1200000

abbrev Gate := Header × Bool × Bool × Bool

def halve (q : (Header × Bool) × E) : E :=
  bif q.1.2 then timesE (q.1.1,q.2,invE (q.1.1,twoE)) else q.2

def gateCell (q : (Gate × Row × Row) × Tally) : E :=
  let d := q.1.1.1
  let b := q.1.1.2
  let x := entry (q.1.2.1,q.2)
  let y := entry (q.1.2.2,q.2)
  bif b.2.1 then halve ((d,b.1),plusE (d,x,y))
  else bif b.2.2 then halve ((d,b.1),minusE (d,y,x)) else clean (d,x)

def gateRow (q : (Gate × Tally) × Row × Row) : Row :=
  tab gateCell ((q.1.1,q.2),q.1.2)

abbrev GateInput := (Gate × Tally) × Checks × Checks

def gate (q : GateInput) : Checks :=
  (gateRow (q.1,q.2.1.1,q.2.2.1),gateRow (q.1,q.2.1.2,q.2.2.2))

@[fun_prop] theorem halve_poly : Poly halve := by unfold halve; fun_prop
@[fun_prop] theorem gateCell_poly : Poly gateCell := by unfold gateCell; dsimp only; fun_prop
@[fun_prop] theorem gateRow_poly : Poly gateRow :=
  (show Poly (fun q : (Gate × Tally) × Row × Row => ((q.1.1,q.2),q.1.2)) by fun_prop).compose
    (tab_poly gateCell_poly)
@[fun_prop] theorem gate_poly : Poly gate := by unfold gate; fun_prop

theorem gate_bounded : ∃ C e : ℕ,
    let budget (x : GateInput) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (gate x)) :=
  poly_bounded_local gate_poly

theorem gateRow_cap (g : Gate) (s : Tally) (x y : Row) :
    size (gateRow ((g,s),x,y)) ≤ s.length * (cap g.1 + 1) + 1 := by
  refine tab_size gateCell (g,x,y) s (cap g.1) ?_
  intro k
  have hh (b : Bool) (z : E) (hz : size z ≤ cap g.1) :
      size (halve ((g.1,b),z)) ≤ cap g.1 := by
    cases b
    · exact hz
    · exact timesE_cap _ _ _
  dsimp only [gateCell]
  cases g.2.2.1
  · cases g.2.2.2
    · exact clean_cap _ _
    · exact hh _ _ (mac_cap _ _ _ _ _)
  · exact hh _ _ (mac_cap _ _ _ _ _)

theorem gate_cap (g : Gate) (s : Tally) (x y : Checks) :
    size (gate ((g,s),x,y)) ≤ 2 * (s.length * (cap g.1+1) + 1) + 1 := by
  simp only [gate,size_prod]
  have ha := gateRow_cap g s x.1 y.1
  have hb := gateRow_cap g s x.2 y.2
  omega

variable {S : ℕ}

def headers (d : Header) (b : Bool) (Q : Fin S → Fin S) (i : Fin S) : Gate :=
  (d,b,decide (i < Q i),decide (Q i < i))

def route (d : Header) (s : ℕ) (b : Bool) (Q : Fin S → Fin S) (a : Fin S → Checks) :
    Fin S → Checks := fun i => gate ((headers d b Q i,tally s),a i,a (Q i))

def inward (d : Header) (s : ℕ) : List (Fin S → Fin S) → (Fin S → Checks) → Fin S → Checks
  | [], a => a
  | Q :: qs, a => route d s false Q (inward d s qs a)

def outward (d : Header) (s : ℕ) : List (Fin S → Fin S) → (Fin S → Checks) → Fin S → Checks
  | [], a => a
  | Q :: qs, a => outward d s qs (route d s true Q a)

theorem route_cap (d : Header) (s : ℕ) (b : Bool) (Q : Fin S → Fin S) (a : Fin S → Checks)
    (i : Fin S) : size (route d s b Q a i) ≤ 2 * (s * (cap d+1) + 1) + 1 := by
  simpa only [route,headers,tally,List.length_replicate] using
    gate_cap (headers d b Q i) (tally s) (a i) (a (Q i))

noncomputable section
namespace Valid
variable {K : Type} [Field K] [Finite K] {p : ℕ} [CharP K p] {d : Header} {α : K}
    (h : Valid d p α) (h2 : (2 : K) ≠ 0) {s : ℕ}
include h h2

theorem read_gateRow (Q : Fin S → Fin S) (a : Fin S → Row) (t : Fin s) (b : Bool) (i : Fin S) :
    vec d α s (gateRow ((headers d b Q i,tally s),a i,a (Q i))) t =
      (bif b then swapSpectrumInverse Q (fun k => vec d α s (a k) t) i
       else swapSpectrum Q (fun k => vec d α s (a k) t) i) := by
  have ht : read d α twoE = 2 := by rw [twoE,h.read_const]; norm_num [value]
  have hn : read d α twoE ≠ 0 := ht ▸ h2
  cases b <;> by_cases hl : i < Q i <;> by_cases hh : Q i < i <;>
    simp [vec,gateRow,gateCell,headers,halve,hl,hh,swapSpectrum,swapSpectrumInverse,
      h.read_clean,h.read_plus,h.read_minus,h.read_times,h.read_inv h.card _ hn,ht,div_eq_mul_inv]

theorem read_route (Q : Fin S → Fin S) (a : Fin S → Checks) (t : Fin s) (b : Bool) (i : Fin S) :
    let f := fun k => pairVec d α s (a k)
    let op := bif b then swapSpectrumInverse (K := K) Q else swapSpectrum Q
    let y := pairVec d α s (route d s b Q a i)
    (y.1 t,y.2 t) = (op (fun k => (f k).1 t) i, op (fun k => (f k).2 t) i) := by
  cases b <;> exact Prod.ext (h.read_gateRow h2 Q (fun k => (a k).1) t _ i)
    (h.read_gateRow h2 Q (fun k => (a k).2) t _ i)

theorem read_inward (qs : List (Fin S → Fin S)) (a : Fin S → Checks) (t : Fin s) (i : Fin S) :
    let f := fun k => pairVec d α s (a k)
    let op := simultaneousSwapSpectrum (K := K) qs
    let y := pairVec d α s (inward d s qs a i)
    (y.1 t,y.2 t) = (op (fun k => (f k).1 t) i, op (fun k => (f k).2 t) i) := by
  induction qs generalizing i with
  | nil => rfl
  | cons Q qs ih =>
    dsimp only [inward,simultaneousSwapSpectrum]
    rw [h.read_route h2 Q _ t false i]
    simp only [Bool.cond_false,fun k => (Prod.mk.inj (ih k)).1,fun k => (Prod.mk.inj (ih k)).2]

theorem read_outward (qs : List (Fin S → Fin S)) (a : Fin S → Checks) (t : Fin s) (i : Fin S) :
    let f := fun k => pairVec d α s (a k)
    let op := simultaneousSwapSpectrumInverse (K := K) qs
    let y := pairVec d α s (outward d s qs a i)
    (y.1 t,y.2 t) = (op (fun k => (f k).1 t) i, op (fun k => (f k).2 t) i) := by
  induction qs generalizing a with
  | nil => rfl
  | cons Q qs ih =>
    dsimp only [outward,simultaneousSwapSpectrumInverse]
    rw [ih]
    have hr := fun k => h.read_route h2 Q a t true k
    simp only [Bool.cond_true,fun k => (Prod.mk.inj (hr k)).1,fun k => (Prod.mk.inj (hr k)).2]
end Valid
end

#print axioms gate_bounded
#print axioms route_cap
#print axioms Valid.read_inward
#print axioms Valid.read_outward
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
