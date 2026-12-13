/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveSigns
import AdaptiveNativeGoodSlice

/-! # Scanning an ordered native shift table into the solve ABI

`stamp` tags exceptional *row ordinals*, retaining repetitions of a shift
word. The predictor and sign are recomputed with the same window as the
exceptional-set scan. `Rows` describes the relationship to a spectral
slice without fixing the choice of distinct odd-field nodes. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier NativeLiveFieldStep NativeLabelWire.Repair.Data NativeGood
open private querySign querySign_eq_prod from AdaptiveWalshHermite
set_option maxHeartbeats 1600000

abbrev FlagCtx := Tally × Word × List Word

def emitBad (p : FlagCtx × Tally) : List Tally :=
  bif walshTapeExceptional (p.1.1,p.1.2.1,Iter.pick [] (p.1.2.2,p.2)) then [p.2] else []

def badRows (p : FlagCtx) := (tab emitBad (p,ruler p.2.2)).flatten

def predictions (p : (Header × Tally × Word) × List Word) := polyPush predictE p

abbrev StampArgs := (Header × Row) × Word × List Word

def stamp (p : StampArgs) : Meta :=
  let d := p.1.1
  let w := p.2.1
  let m := ruler w
  let t := threshold m
  let l := p.2.2
  let s := checkCount (ruler l,m)
  ((d,p.1.2,s),badRows (t,w,l),predictions ((d,t,w),l),signE (d,w))

@[fun_prop] theorem emitBad_poly : Poly emitBad := by
  have hget := ((show Easy (fun p : FlagCtx × Tally => (p.1.2.2,p.2)) by fun_prop).compose
    (Iter.facile [])).poly
  have h := ((show Poly (fun p : FlagCtx × Tally => p.1.1) by fun_prop).pair
    ((show Poly (fun p : FlagCtx × Tally => p.1.2.1) by fun_prop).pair hget)).compose
      walshTapeExceptional_poly
  exact Poly.choose h (by fun_prop) (Easy.const []).poly
@[fun_prop] theorem badRows_poly : Poly badRows :=
  ((show Poly (fun p : FlagCtx => (p,ruler p.2.2)) by fun_prop).compose
    (tab_poly emitBad_poly)).compose Easy.flatten.poly
@[fun_prop] theorem predictions_poly : Poly predictions := Poly.push default [] predictE_poly
@[fun_prop] theorem stamp_poly : Poly stamp := by unfold stamp; dsimp only; fun_prop

variable {m r : ℕ}

def flagged (σ β : Fin m → ZMod 2) : Bool :=
  decide (4 * radius m < (2 * (shiftedCount σ β : ℤ) - m).natAbs)

def words (β : Fin r → Fin m → ZMod 2) := List.ofFn (fun i => signs (β i))

theorem badRows_eq (σ : Fin m → ZMod 2) (β : Fin r → Fin m → ZMod 2) :
    badRows (tally (4*radius m),signs σ,words β) =
      ((List.finRange r).filter (fun i => flagged σ (β i))).map (fun i => tally i.val) := by
  let c := (tally (4*radius m),signs σ,words β)
  have he (i : Fin r) : emitBad (c,tally i.val) =
      (bif flagged σ (β i) then [tally i.val] else []) := by
    simp only [c,emitBad,words,Iter.entry,flagged,signs,walshTapeExceptional_correct]
  have hl (l : List (Fin r)) :
      (l.map (fun i => emitBad (c,tally i.val))).flatten =
      (l.filter (fun i => flagged σ (β i))).map (fun i => tally i.val) := by
    induction l with
    | nil => rfl
    | cons i l ih => cases h : flagged σ (β i) <;> simp [he i,h,ih]
  have hr : ruler (words β) = tally r := ruler_ofFn _
  rw [badRows,hr,tab_tally,List.ofFn_eq_map]; exact hl _

noncomputable section
variable {K : Type} [Field K]

structure Rows (σ : Fin m → ZMod 2) (l : List Word) (v : Slice K r) where
  β : Fin r → Fin m → ZMod 2
  ordered : l = words β
  count : v.s = r/m^3
  pred : ∀ i, (predictorInt σ (β i) : K) = v.pred i
  sign : (querySign σ : K) = v.sign
  bad : List.ofFn (fun i => v.bad i) = (List.finRange r).filter (fun i => flagged σ (β i))

theorem sorted_bad {F : Type} {v : ℕ} (e : (Fin v → F) ≃ Fin r) (S : Finset (Fin v → F))
    (f : Fin r → Bool) (h : ∀ i, f i = true ↔ e.symm i ∈ S) :
    List.ofFn (fun i => badEmbedding e S i) = (List.finRange r).filter f := by
  rw [List.ofFn_eq_map]
  change (List.finRange S.card).map ((rowSet e S).orderEmbOfFin (rowSet_card e S)) = _
  rw [Finset.listMap_orderEmbOfFin_finRange]
  apply (rowSet e S).sortedLT_sort.eq_of_mem_iff
    ((List.sortedLT_finRange r).pairwise.sublist List.filter_sublist).sortedLT
  intro i; simp [mem_rowSet_iff,h]

def compactRows {F : Type} [Field F] [Fintype F] (hm : 2 ≤ m)
    (hζ : IsPrimitiveRoot (-1 : K) 2) (digit : F ≃ Fin (2 ^ Nat.clog 2 m))
    (project : F →+ ZMod 2) (hp : Function.Surjective project)
    (node : Fin m → F) (hn : Function.Injective node) (σ : Fin m → ZMod 2)
    (points : Fin (rows m) → K) (hd : Function.Injective points) (x : Fin (rows m) → K) :
    let e := rowOrderEquiv (v := 6 * Nat.clog 2 m) digit
    let β := fun i => predictorShift project node (e.symm i)
    Rows σ (words β) (compactSlice hm hζ digit project hp node hn σ points hd x) := by
  intro e β
  let S := compactExceptionalShifts (v := 6 * Nat.clog 2 m) project node σ (radius m)
  refine ⟨β,rfl,rfl,fun i => rfl,querySign_eq_prod hζ σ,?_⟩
  exact sorted_bad e S _ (fun i => by simp [flagged,β,S,compactExceptionalShifts])

namespace Rows
variable {p : ℕ} [CharP K p] {d : Header} {α : K} {v : Slice K r} {σ : Fin m → ZMod 2}
  {l : List Word} (w : Rows σ l v)

include w in
theorem length : l.length = r := by rw [w.ordered,words,List.length_ofFn]

def predWords (w : Rows σ l v) (d : Header) (i : Fin r) :=
  predictE ((d,tally (4*radius m),signs σ),signs (w.β i))

theorem read_pred (h : Present d p α) : read d α ∘ w.predWords d = v.pred := by
  funext i; exact (h.read_predictE σ (w.β i)).trans (w.pred i)

include w in
theorem read_sign (h : Present d p α) : read d α (signE (d,signs σ)) = v.sign := by
  obtain ⟨hv,he⟩ := walshTapeQuerySign_correct σ
  exact (h.read_integralE _ _ hv he).trans w.sign

theorem stamp_eq (d : Header) (node : Fin r → E) :
    stamp ((d,List.ofFn node),signs σ,l) =
      metadata d node (w.predWords d) (signE (d,signs σ)) v.bad v.s := by
  have hr : ruler l = tally r := by rw [w.ordered,words,ruler_ofFn]
  have hm : ruler (signs σ) = tally m := ruler_ofFn _
  simp only [stamp,hm,hr,threshold_eq,checkCount_eq,← w.count,metadata]
  simp only [w.ordered,badRows_eq,← w.bad,List.map_ofFn]
  simp only [predictions,polyPush,words,List.map_ofFn]; rfl
end Rows
end

#print axioms stamp_poly
#print axioms badRows_eq
#print axioms compactRows
#print axioms Rows.stamp_eq
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
