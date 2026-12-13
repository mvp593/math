/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintWire
import AdaptiveNativePriceCount

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

/-- The normal signed window applied to the actual physical shift rows. -/
def initial (m : ℕ) : ℤ := ((m/2 : ℕ) : ℤ) - 2*((Nat.sqrt (m*(6*Nat.clog 2 m))+1 : ℕ) : ℤ)

/-- A reached pair of stage and query, with arbitrary live data. -/
structure Call where
  a : Slice
  start : a.start = initial a.m
  prime : a.p ≤ 2 + a.m
  width : a.k ≤ largeR a.m ^ 2
  stage : Fin a.tree.stageLen
  query : Fin (a.m+1)
  x : Buffer
  full : Full a.limits x

def binary (n : ℕ) : Word := phrase (Nat.clog 2 n + 1) n

theorem readBinary (n : ℕ) : value (binary n) = n :=
  value_phrase ((Nat.le_pow_clog (by decide : 1 < 2) n).trans_lt
    (pow_lt_pow_right₀ (by decide : 1 < (2 : ℕ)) (Nat.lt_succ_self _)))

variable {I X Y : Type} [Codec X] [Codec Y] {D : I → ℕ}

theorem domTally {n : I → ℕ} (h : Dom D n) : Dom D (fun i => size (tally (n i))) := by
  simp only [size_tally,tally_length]; exact ((Dom.const _ 2).mul h).add (Dom.const _ 1)

theorem domWord {x : I → Word} (h : Dom D (fun i => (x i).length)) :
    Dom D (fun i => size (x i)) := by
  simp only [size_word]; exact ((Dom.const _ 2).mul h).add (Dom.const _ 1)

theorem domPair {x : I → X} {y : I → Y} (hx : Dom D (fun i => size (x i)))
    (hy : Dom D (fun i => size (y i))) : Dom D (fun i => size (x i,y i)) :=
  (hx.add hy).add (Dom.const _ 1)

def rowCost (p g : ℕ) := 2*g + 1 + tabCost (g*g) (tabCost (g*g) (2*(p+1)+1)) + 1

theorem phaseRowSize {p b g : ℕ} (hp : p.Prime) (hb : 0 < b) (hg : b ≤ g) :
    size (phaseRow hp hb) ≤ rowCost p g := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : NeZero b := ⟨hb.ne'⟩
  let d := phaseRadixAt p b
  let A : Fin b → Fin d → Fin d → ZMod p :=
    fun i => phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val
  let W := phaseOnlyWordMatrix (phaseWords A)
  have hd : d ≤ g := ((phaseRadixAt_spec hp) b hb).2.trans hg
  have hsize : b*d ≤ g*g := Nat.mul_le_mul hg hd
  have hmax : ∀ i j, size (W i j) ≤ 2*(p+1)+1 := by
    intro i j
    have hh : (W i j).length ≤ Nat.clog 2 p + 1 :=
      phaseOnlyWordMatrix_length_le _ (phaseWords_length_le A) i j
    have := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := p)).le
    rw [size_word]; omega
  have he : size (List.ofFn (fun i => List.ofFn (W i))) ≤
      tabCost (b*d) (tabCost (b*d) (2*(p+1)+1)) :=
    sizeTab _ (fun i => sizeTab _ (hmax i))
  change size (tally d,List.ofFn (fun i => List.ofFn (W i))) ≤ _
  rw [size_prod,size_tally,tally_length,rowCost]
  apply Nat.add_le_add (Nat.add_le_add (by omega) (he.trans ?_)) le_rfl
  unfold tabCost; gcongr

theorem domAtlas {g p : I → ℕ} (hp : ∀ i, (p i).Prime) (dp : Dom D p) (dg : Dom D g) :
    Dom D (fun i => size (atlas (hp i) (g i))) := by
  have dw := ((Dom.const D 2).mul (dp.add (Dom.const _ 1))).add (Dom.const _ 1)
  have db := dg.mul dg
  have dr : Dom D (fun i => rowCost (p i) (g i)) :=
    ((((Dom.const _ 2).mul dg).add (Dom.const _ 1)).add (domTab db (domTab db dw))).add
      (Dom.const _ 1)
  exact (domTab dg dr).mono (fun i => sizeTab _ (fun j => phaseRowSize _ _ j.isLt))

namespace Call
variable (c : Call)

def family := c.a.family c.stage.val c.query.val c.x c.full

def R := largeR c.a.m

def n := c.a.limits.n

def scale := c.R + Nat.clog 2 (c.n+2)

/-- No m, window, formula, tile address or path is supplied. The shift
row length determines m. Only the two outer spectators are binary. -/
def header := ((row c.a.β,tally c.a.p), (binary c.a.P,binary c.a.S),
  (tally c.stage.val,tally c.query.val),atlas c.a.prime (largeG c.a.m))

theorem Rdom : Dom scale R := (Dom.base _).mono (fun _ => Nat.le_add_right ..)

theorem mdom : Dom scale (fun c => c.a.m) := Rdom.mono (fun c => NativePrice.le_largeR c.a.arity)

theorem pdom : Dom scale (fun c => c.a.p) := ((Dom.const _ 2).add mdom).mono prime

theorem gdom : Dom scale (fun c => largeG c.a.m) :=
  (mdom.pow 10).mono (fun c => largeG_le_pow_ten c.a.arity)

theorem stageDom : Dom scale (fun c => c.stage.val) := by
  refine gdom.mono (fun c => c.stage.isLt.le.trans ?_)
  rw [Formula.stageLen_eq_grade_of_valid c.a.tree c.a.layout.valid]
  exact (large_predictor_bounds c.a.arity c.a.β c.a.start).2.1

theorem queryDom : Dom scale (fun c => c.query.val) := mdom.mono (fun c => Nat.le_of_lt_succ c.query.isLt)

theorem sideDom {x : Call → ℕ} (h : ∀ c, x c ≤ c.n) : Dom scale (fun c => size (binary (x c))) := by
  apply domWord
  simp only [binary,phrase_length]
  exact ((Dom.base scale).add (Dom.const _ 1)).mono (fun c => Nat.add_le_add
    ((Nat.clog_mono_right 2 ((h c).trans (Nat.le_add_right ..))).trans (Nat.le_add_left ..)) le_rfl)

theorem sides : c.a.P ≤ c.n ∧ c.a.S ≤ c.n := by
  have h := capacity_pos c.a.m
  exact ⟨(Nat.le_mul_of_pos_right _ h).trans (Nat.le_mul_of_pos_right _ c.a.post),
    Nat.le_mul_of_pos_left _ (Nat.mul_pos c.a.pre h)⟩

theorem headerDom : Dom scale (fun c => size c.header) := by
  have hr : Dom scale (fun c => size (row c.a.β)) := by
    apply domWord; simpa only [row,List.length_ofFn] using mdom
  exact domPair (domPair hr (domTally pdom)) (domPair
    (domPair (sideDom (fun c => c.sides.1)) (sideDom (fun c => c.sides.2)))
    (domPair (domPair (domTally stageDom) (domTally queryDom))
      (domAtlas (fun c => c.a.prime) pdom gdom)))

def regime : Regime Call := ⟨scale,fun c => send c.header,headerDom⟩

#print axioms regime
end Call
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
