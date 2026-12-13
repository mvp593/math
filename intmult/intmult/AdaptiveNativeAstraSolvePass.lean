/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveMatrix
import AdaptiveNativeRepairSpectrum

/-! # Exact finite-field two-solve pass on encoded spectral data

The fixed task consumes the field presentation, nodes, check count, ordered
bad indices, predictor and sign, and the two check banks. It builds the
restricted inverse on the tape, uses it first on the residual checks, then
transposed after the predictor diagonal, and returns `a, sign*a`. The
separate `direct` task includes checks and lifts at one spectral address. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier NativeLiveFieldStep Matrix NativeLabelWire.Repair.Data
set_option maxHeartbeats 1500000

abbrev ResidualArgs := (Header × E × Checks) × Tally

def residualCell (q : ResidualArgs) : E :=
  let d := q.1.1
  let z := q.1.2.1
  let a := q.1.2.2
  minusE (d,entry (a.1,q.2),timesE (d,z,entry (a.2,q.2)))

def residual (q : ResidualArgs) := tab residualCell q

abbrev DiagArgs := (Header × E × Row × Row) × Tally

def twoE : E := [[false,true]]

def diagCell (q : DiagArgs) : E :=
  let d := q.1.1
  let z := q.1.2.1
  let y := entry (q.1.2.2.1,q.2)
  let a := entry (q.1.2.2.2,q.2)
  let neg := minusE (d,[],plusE (d,y,timesE (d,twoE,z)))
  timesE (d,timesE (d,neg,invE (d,twoE)),a)

def diag (q : DiagArgs) := tab diagCell q

def scale (q : ((Header × E) × Row)) :=
  polyPush (fun q : (Header × E) × E => timesE (q.1.1,q.1.2,q.2)) q

@[fun_prop] theorem residualCell_poly : Poly residualCell := by unfold residualCell; dsimp only; fun_prop
@[fun_prop] theorem residual_poly : Poly residual := tab_poly residualCell_poly
@[fun_prop] theorem diagCell_poly : Poly diagCell := by unfold diagCell; dsimp only; fun_prop
@[fun_prop] theorem diag_poly : Poly diag := tab_poly diagCell_poly
@[fun_prop] theorem scale_poly : Poly scale := by
  unfold scale; apply Poly.push default default; fun_prop

/-- The restricted two-solve kernel, with `nodes`, `pred` already gathered. -/
abbrev CoreArgs := (Header × Row × Row × E × Tally) × Checks

def core (q : CoreArgs) : Checks :=
  let d := q.1.1
  let nodes := q.1.2.1
  let pred := q.1.2.2.1
  let z := q.1.2.2.2.1
  let s := q.1.2.2.2.2
  let j := ruler nodes
  let L := inverseGrid (d,nodes)
  let h := residual ((d,z,q.2),s)
  let r := applyGrid ((d,L,h,s),j)
  let b := diag ((d,z,pred,r),j)
  let a := applyGrid ((d,flipGrid ((L,j),s),b,j),s)
  (a,scale ((d,z),a))

abbrev Meta := CheckArgs × List Tally × Row × E
abbrev Input := Meta × Checks

def solve (q : Input) : Checks :=
  let c := q.1.1
  let bad := q.1.2.1
  let pred := q.1.2.2.1
  let z := q.1.2.2.2
  core ((c.1,gather (c.2.1,bad),gather (pred,bad),z,c.2.2),q.2)

def direct (q : Input) : Checks :=
  liftPair (q.1.1,solve (q.1,checks (q.1.1,q.2)))

@[fun_prop] theorem core_poly : Poly core := by unfold core; dsimp only; fun_prop
@[fun_prop] theorem solve_poly : Poly solve := by unfold solve; dsimp only; fun_prop
@[fun_prop] theorem direct_poly : Poly direct := by unfold direct; fun_prop

theorem solve_bounded : ∃ C e : ℕ,
    let budget (x : Input) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (solve x)) :=
  poly_bounded_local solve_poly

theorem direct_bounded : ∃ C e : ℕ,
    let budget (x : Input) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (direct x)) :=
  poly_bounded_local direct_poly

def metadata {r j : ℕ} (d : Header) (node pred : Fin r → E) (z : E)
    (bad : Fin j ↪ Fin r) (s : ℕ) : Meta :=
  ((d,List.ofFn node,tally s),List.ofFn (fun i => tally (bad i).val),List.ofFn pred,z)

noncomputable section
variable {K : Type} [Field K] [Finite K] {p : ℕ} [CharP K p]
variable {d : Header} {α : K} {r j s : ℕ}

namespace Valid
variable (h : Valid d p α)
include h

omit [Finite K] in
theorem read_residual (z : E) (a : Checks) (n : ℕ) :
    vec d α n (residual ((d,z,a),tally n)) =
      (pairVec d α n a).1 - read d α z • (pairVec d α n a).2 := by
  funext i; simp [residual,vec,pairVec,residualCell,h.read_minus,h.read_times]

theorem read_diag (h2 : (2 : K) ≠ 0) (z : E) (pred : Fin j → E) (r : Row) :
    vec d α j (diag ((d,z,List.ofFn pred,r),tally j)) =
      (fun i => -(read d α (pred i) + 2 * read d α z) / 2) * vec d α j r := by
  have ht : read d α twoE = 2 := by
    rw [twoE,h.read_const]; norm_num [value]
  have hn : read d α twoE ≠ 0 := ht ▸ h2
  funext i
  simp only [diag,vec,tab_tally,entry_ofFn,diagCell,h.read_times,h.read_minus,h.read_plus,
    h.read_inv h.card _ hn,read_zero,ht,zero_sub,div_eq_mul_inv,Pi.mul_apply]

omit [Finite K] in
theorem read_scale (z : E) (a : Row) (n : ℕ) :
    vec d α n (scale ((d,z),a)) = read d α z • vec d α n a := by
  funext i
  simp only [vec,entry,Iter.pick,List.headD_eq_head?_getD,List.head?_drop,tally_length,scale,
    polyPush,List.getElem?_map,Pi.smul_apply,smul_eq_mul]
  cases a[i.val]? <;> simp [h.read_times]

theorem read_core (h2 : (2 : K) ≠ 0) (node pred : Fin j → E) (z : E)
    (hn : Function.Injective (read d α ∘ node)) (hjs : j ≤ s) (a : Checks) :
    let L := lagrangeCheckDecode (read d α ∘ node) hjs
    let c := pairVec d α s a
    let r := L *ᵥ (c.1 - read d α z • c.2)
    let b := (fun i => -(read d α (pred i) + 2 * read d α z) / 2) * r
    let t := Lᵀ *ᵥ b
    pairVec d α s (core ((d,List.ofFn node,List.ofFn pred,z,tally s),a)) =
      (t,read d α z • t) := by
  simp only [core,pairVec,ruler_ofFn,h.read_scale,h.read_apply,read_flip,h.read_inverse node hn hjs,
    h.read_diag h2,h.read_residual]

/-- Agreement with the existing solvePass, with no empty-bad-set or
zero-residual premise. Both output banks are read in full. -/
theorem read_solve (h2 : (2 : K) ≠ 0) (node pred : Fin r → E) (z : E)
    (hn : Function.Injective (read d α ∘ node)) (bad : Fin j ↪ Fin r) (hjs : j ≤ s)
    (a : Checks) :
    pairVec d α s (solve (metadata d node pred z bad s,a)) =
      solvePass (read d α ∘ node) (read d α ∘ pred) (read d α z) bad hjs (pairVec d α s a) := by
  simp only [solve,metadata,gather_eq,solvePass_eq_binaryHermiteCorrection]
  exact h.read_core h2 (node ∘ bad) (pred ∘ bad) z (hn.comp bad.injective) hjs a

/-- The whole per-spectral-address check, solve, and lift task. -/
theorem read_direct (h2 : (2 : K) ≠ 0) (node pred : Fin r → E) (z : E)
    (hn : Function.Injective (read d α ∘ node)) (bad : Fin j ↪ Fin r) (hjs : j ≤ s)
    (a : Checks) :
    let H := repairCheck (read d α ∘ node) s
    let c := (H *ᵥ (pairVec d α r a).1,H *ᵥ (pairVec d α r a).2)
    let t := solvePass (read d α ∘ node) (read d α ∘ pred) (read d α z) bad hjs c
    pairVec d α r (direct (metadata d node pred z bad s,a)) = (Hᵀ *ᵥ t.1,Hᵀ *ᵥ t.2) := by
  intro H c t
  change pairVec d α r (liftPair ((d,List.ofFn node,tally s),
    solve (metadata d node pred z bad s,checks ((d,List.ofFn node,tally s),a)))) = _
  rw [h.read_lift node s,h.read_solve h2 node pred z hn bad hjs,h.read_checks node s]

/-- Plug an encoded spectral slice into the two-solve task. Its four encoded
input vectors are exactly the row nodes, predictor, PX and X, plus one sign. -/
theorem read_slice (h2 : (2 : K) ≠ 0) (v : Slice K r) (node pred : Fin r → E) (z : E)
    (a : Checks) (hn : read d α ∘ node = v.nodes) (hy : read d α ∘ pred = v.pred)
    (hz : read d α z = v.sign) (ha : pairVec d α r a = (v.pred * v.x,v.x)) :
    pairVec d α r (direct (metadata d node pred z v.bad v.s,a)) = (v.z,v.fz) := by
  have hi : Function.Injective (read d α ∘ node) := hn.symm ▸ v.distinct
  rw [h.read_direct h2 node pred z hi v.bad v.room,hn,hy,hz,ha]
  rfl
end Valid
end

#print axioms solve_bounded
#print axioms direct_bounded
#print axioms Valid.read_solve
#print axioms Valid.read_slice
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
