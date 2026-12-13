/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI
import AdaptiveNativePathMask
import AdaptiveNativePathSem

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativeFieldZmod

noncomputable section

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- Transport of `decodedFactors` along an equality of shapes: if two
attached legal-factor lists at (possibly different) shapes have the same
underlying plain factors, their decoded pair lists agree after casting
along the shape equality.  Proof by `subst`, reducing to
`decodedFactors_eq_of_map_val_eq`. -/
theorem decodedFactors_cast {i i' : Shape} (h : i = i')
    {fs : List {f : Factor // legal i f}} {gs : List {f : Factor // legal i' f}}
    (hmap : fs.map Subtype.val = gs.map Subtype.val) :
    cast (congrArg (fun i => List (Pair i.b (ZMod M))) h)
        (decodedFactors (M := M) fs)
      = decodedFactors (M := M) gs := by
  subst h
  exact decodedFactors_eq_of_map_val_eq hmap

/-- Transport of `matrixPairs` along an equality of digit radices. -/
theorem matrixPairs_cast {bb bb' : ℕ} (h : bb = bb')
    (cb : Fin bb → Fin bb → ZMod M) :
    cast (congrArg (fun n => List (Pair n (ZMod M))) h)
        (AdaptiveNativeClockWrap.matrixPairs cb)
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j hh => cb (Fin.cast h.symm j) (Fin.cast h.symm hh)) := by
  subst h
  rfl

/-- The diagonal-mask shape attached to the legal diagonal control agrees
with `diagShape`. -/
theorem shape_diagLegal {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (hsel : Fin b) :
    shape (diagLegal hP hb hS hvol hle hsteps hw hsel)
      = diagShape l P b S hb hS := by
  simp [shape, diagShape, diagControl]

/-- **The decoded diagonal-mask pairs of `diagControl`.**  Over any prime
`ZMod M`, the decoded factor pairs of the diagonal control at `hsel` are
exactly the full enumeration `matrixPairs` of the controlled diagonal
coefficients at the shape's own digit radix: the coefficient at input
digit `j` and output digit `h` is `1` on the selected diagonal entry
`h = j`, `j.val = hsel.val`, and `0` elsewhere.  Derived from
`decodedFactors` of the mask word matrix (`decodedFactors_diagMask`),
transported along the shape identification `shape hc = diagShape`. -/
theorem decodedOf_diagControl {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (hsel : Fin b) :
    decodedOf (M := M) (diagControl P hb hS hw hsel)
        (diagLegal hP hb hS hvol hle hsteps hw hsel)
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin (shape (diagLegal hP hb hS hvol hle hsteps hw hsel)).b =>
            if hh = j then (if j.val = hsel.val then (1 : ZMod M) else 0) else 0) := by
  set hc := diagLegal hP hb hS hvol hle hsteps hw hsel with hc_def
  have hshape : shape hc = diagShape l P b S hb hS := shape_diagLegal hP hb hS hvol hle hsteps hw hsel
  have hb' : (shape hc).b = b := congrArg Shape.b hshape
  -- The underlying plain factor lists of the two attached lists agree.
  have hmap : (legalFactors (diagControl P hb hS hw hsel) hc).map Subtype.val
      = (AdaptiveTape.NativePairLoop.legalFactors (i := diagShape l P b S hb hS)
          (maskWord hsel) (maskWordBound hsel hw)).map Subtype.val := by
    rw [legalFactors_map_val]
    rfl
  -- Cast of the decoded control pairs is the decoded mask pairs.
  have key : cast (congrArg (fun i => List (Pair i.b (ZMod M))) hshape)
        (decodedOf (M := M) (diagControl P hb hS hw hsel) hc)
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin b => if hh = j then (if j = hsel then (1 : ZMod M) else 0) else 0) := by
    have hcast := decodedFactors_cast (M := M) hshape hmap
    have hdec := (AdaptiveTape.NativePairLoop.decodedFactors_diagMask (M := M)
      (i := diagShape l P b S hb hS) hsel hw).1
    exact hcast.trans hdec
  -- Cast of the shape-indexed matrix pairs is the same matrix pairs over `Fin b`.
  have key2 : cast (congrArg (fun n => List (Pair n (ZMod M))) hb')
        (AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin (shape hc).b =>
            if hh = j then (if j.val = hsel.val then (1 : ZMod M) else 0) else 0))
      = AdaptiveNativeClockWrap.matrixPairs
          (fun j hh : Fin b => if hh = j then (if j = hsel then (1 : ZMod M) else 0) else 0) := by
    rw [matrixPairs_cast]
    congr 1
    all_goals first
      | exact hb'
      | (funext j hh; simp [Fin.ext_iff])
  -- Cancel the cast.
  have hinj : cast (congrArg (fun n => List (Pair n (ZMod M))) hb')
        (decodedOf (M := M) (diagControl P hb hS hw hsel) hc)
      = cast (congrArg (fun n => List (Pair n (ZMod M))) hb')
          (AdaptiveNativeClockWrap.matrixPairs
            (fun j hh : Fin (shape hc).b =>
              if hh = j then (if j.val = hsel.val then (1 : ZMod M) else 0) else 0)) :=
    key.trans key2.symm
  have hcancel := congrArg
    (cast (congrArg (fun n => List (Pair n (ZMod M))) hb'.symm)) hinj
  simpa using hcancel

/-- **Pointwise mask form of the diagonal operator.**  Over `ZMod M`
(`M` prime), for every word coordinate `t` and every flat input vector
`y : Fin l.n → ZMod M`, the operator of the diagonal control `diagControl`
at `hsel` at flat index `j` is `y j` when the digit of `j`,
`(j.val / S) % b`, equals `hsel.val`, and `0` otherwise.

Derived from `decodedFactors` (via `decodedOf_diagControl`) and `toFlat`:
no buffer/`Full` input is used; the operator is evaluated on the arbitrary
flat vector `y` directly. -/
theorem operator_diagControl_apply {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (hsel : Fin b) (t : ℕ) (y : Fin l.n → ZMod M) (j : Fin l.n) :
    operator (M := M) (diagControl P hb hS hw hsel)
        (diagLegal hP hb hS hvol hle hsteps hw hsel) t y j
      = if j.val / S % b = hsel.val then y j else 0 := by
  set hc := diagLegal hP hb hS hvol hle hsteps hw hsel with hc_def
  have hshape : shape hc = diagShape l P b S hb hS := shape_diagLegal hP hb hS hvol hle hsteps hw hsel
  have hb' : (shape hc).b = b := congrArg Shape.b hshape
  have hS' : (shape hc).S = S := congrArg Shape.S hshape
  obtain ⟨⟨⟨p, h⟩, r⟩, hj⟩ := idx_surjective (Fin.cast (shape_volume hc).symm j)
  have hdec := decodedOf_diagControl (M := M) hP hb hS hvol hle hsteps hw hsel
  have hjval : j.val = (p.val * (shape hc).b + h.val) * (shape hc).S + r.val := by
    have hv := congrArg Fin.val hj
    rw [idx_val] at hv
    simpa using hv.symm
  have hcastj : Fin.cast (shape_volume hc) (idx p h r) = j := by
    apply Fin.ext
    show (idx p h r).val = j.val
    rw [idx_val]
    exact hjval.symm
  have hdigit : j.val / S % b = h.val := by
    have hlt_h : h.val < b := by simpa [hb'] using h.isLt
    have hlt_r : r.val < S := by simpa [hS'] using r.isLt
    have hSS : (shape hc).S = S := hS'
    have hbb : (shape hc).b = b := hb'
    have h1 : ((p.val * (shape hc).b + h.val) * (shape hc).S + r.val) / (shape hc).S
        = p.val * (shape hc).b + h.val := by
      have e : ((p.val * (shape hc).b + h.val) * (shape hc).S + r.val)
          = r.val + (shape hc).S * (p.val * (shape hc).b + h.val) := by ring
      rw [e, Nat.add_mul_div_left _ _ (shape hc).pos, Nat.div_eq_of_lt r.isLt, zero_add]
    have hdigit' : j.val / (shape hc).S % (shape hc).b = h.val := by
      rw [hjval, h1]
      have e2 : (p.val * (shape hc).b + h.val) % (shape hc).b = h.val := by
        have ee : p.val * (shape hc).b + h.val = h.val + (shape hc).b * p.val := by ring
        rw [ee, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h.isLt]
      exact e2
    -- Transport the pure numeric identity along `(shape hc).S = S` and
    -- `(shape hc).b = b` by congruences on `/` and `%`.
    have htr1 : j.val / S = j.val / (shape hc).S := by rw [hS']
    have htr2 : j.val / S % b = j.val / (shape hc).S % (shape hc).b := by
      rw [htr1, hb']
    rw [htr2]
    exact hdigit'
  unfold operator
  rw [← hj, toFlat_idx, hdec]
  rw [AdaptiveNativeClockWrap.runPairs_diagPairs_zero]
  show (if h.val = hsel.val then (1 : ZMod M) else 0)
      * (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
          y (Fin.cast (shape_volume hc) q)) p h r)
    = if j.val / S % b = hsel.val then y j else 0
  have hof : ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
        y (Fin.cast (shape_volume hc) q)) p h r = y j := by
    simp [ofFlat, hcastj]
  rw [hof, hdigit]
  by_cases hh : h.val = hsel.val <;> simp [hh]

/-- Specialization of `operator_diagControl_apply` to the prime modulus
`M = value l.p`. -/
theorem operator_diagControl_apply_value {P b S : ℕ} (hP : 0 < P) (hb : 0 < b) (hS : 0 < S)
    (hvol : P * b * S = l.n) (hle : b ≤ l.b) (hsteps : b ^ 2 ≤ l.steps)
    (hw : 1 ≤ l.w) (hsel : Fin b) (t : ℕ) (y : Fin l.n → ZMod (value l.p)) (j : Fin l.n)
    [Fact (value l.p).Prime] :
    operator (M := value l.p) (diagControl P hb hS hw hsel)
        (diagLegal hP hb hS hvol hle hsteps hw hsel) t y j
      = if j.val / S % b = hsel.val then y j else 0 :=
  operator_diagControl_apply hP hb hS hvol hle hsteps hw hsel t y j

#print axioms decodedOf_diagControl
#print axioms operator_diagControl_apply
#print axioms operator_diagControl_apply_value

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
