/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveField
import AdaptiveNativeSolvePass
import Mathlib.Data.List.InsertIdx

/-! # Growing the restricted inverse by linear factors

An inverse row has `j` live coefficients. The column accessor returns zero
past the end, which implements the projection to the top `j` checks. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open NativeLiveFieldStep Matrix
open private lagrangeFactor from AdaptiveHermiteSolve
set_option maxHeartbeats 1300000

section Tab
variable {A B : Type}

def tab (f : A × Tally → B) (p : A × Tally) : List B :=
  polyPush f (p.1, Iter.lineup p.2)

theorem tab_poly [Codec A] [Codec B] [Inhabited A] {f : A × Tally → B}
    (h : Poly f) : Poly (tab f) :=
  (show Poly (fun p : A × Tally => (p.1,Iter.lineup p.2)) by fun_prop).compose
    (Poly.push default [] h)

@[simp] theorem tab_tally (f : A × Tally → B) (a : A) (n : ℕ) :
    tab f (a,tally n) = List.ofFn (fun i : Fin n => f (a,tally i.val)) := by
  simp only [tab,polyPush,Iter.lined,List.map_ofFn,Function.comp_def]

@[simp] theorem ruler_ofFn {n : ℕ} (f : Fin n → A) : ruler (List.ofFn f) = tally n := by
  unfold ruler; rw [List.map_const,List.length_ofFn]; rfl

@[fun_prop] theorem ruler_poly [Codec A] : Poly (ruler (X := A)) :=
  (Easy.ruler Easy.identity).poly

theorem tab_size [Codec B] (f : A × Tally → B) (a : A) (t : Tally) (b : ℕ)
    (h : ∀ k, size (f (a,k)) ≤ b) : size (tab f (a,t)) ≤ t.length*(b+1)+1 := by
  have ht : (tab f (a,t)).length = t.length := by simp [tab,polyPush]
  refine (size_list_le _ b ?_).trans (by rw [ht])
  intro i hi
  obtain ⟨k,_,he⟩ := List.mem_map.mp (show (tab f (a,t))[i] ∈ (Iter.lineup t).map (fun y => f (a,y)) from List.getElem_mem hi)
  rw [← he]; exact h _
end Tab

abbrev Row := List E
abbrev Grid := List Row

def entry (p : Row × Tally) := Iter.pick ([] : E) p
@[fun_prop] theorem entry_poly : Poly entry := (Iter.facile _).poly
@[simp] theorem entry_ofFn {n : ℕ} (f : Fin n → E) (i : Fin n) :
    entry (List.ofFn f,tally i.val) = f i := Iter.entry f i _

def peers (p : Row × Tally) : Row :=
  (cutLists (p.2,p.1)).1 ++ (cutLists (() :: p.2,p.1)).2

@[fun_prop] theorem peers_poly : Poly peers := by
  have l := easy_cut (show Easy (fun p : Row × Tally => (p.2,p.1)) by fun_prop)
  have r := easy_cut (show Easy (fun p : Row × Tally => (() :: p.2,p.1)) by fun_prop)
  exact l.fstCompose.poly.app r.sndCompose.poly

theorem peers_eq {n : ℕ} (f : Fin n → E) (i : Fin n) :
    peers (List.ofFn f,tally i.val) = ((List.finRange n).filter (fun h => h != i)).map f := by
  have hp : i.val < (List.finRange n).length := by simp
  have hi : (List.finRange n)[i.val] = i := by simp
  rw [show peers (List.ofFn f,tally i.val) = (List.ofFn f).eraseIdx i.val by
    simp [peers,cutLists,List.eraseIdx_eq_take_drop_succ], List.ofFn_eq_map,
    List.eraseIdx_map, ← (List.nodup_finRange n).erase_getElem i.val hp, hi,
    (List.nodup_finRange n).erase_eq_filter]

abbrev FactorHeader := Header × E × Tally
abbrev FactorArgs := FactorHeader × Row × E

/-- One coordinate of `(T-y)/(x-y)` times the current row. -/
def factorCell (p : FactorArgs × Tally) : E :=
  let d := p.1.1.1
  let x := p.1.1.2.1
  let a := p.1.2.1
  let y := p.1.2.2
  let r := invE (d, minusE (d,x,y))
  let prev := entry ([] :: a,p.2)
  let cur := entry (a,p.2)
  minusE (d,timesE (d,prev,r),timesE (d,timesE (d,cur,y),r))

def factor (p : FactorArgs) : Row := tab factorCell (p,p.1.2.2)

def seed : Row := [[[true]]]

def basis (p : (Header × Row) × Tally) : Row :=
  scan factor (((p.1.1,entry (p.1.2,p.2),ruler p.1.2),seed),peers (p.1.2,p.2))

@[fun_prop] theorem factorCell_poly : Poly factorCell := by
  unfold factorCell; dsimp only; fun_prop

@[fun_prop] theorem factor_poly : Poly factor :=
  (show Poly (fun p : FactorArgs => (p,p.1.2.2)) by fun_prop).compose (tab_poly factorCell_poly)

theorem factor_size (u : FactorHeader) (a : Row) (y : E) :
    size (factor (u,a,y)) ≤ 4*(size u+1)^3 := by
  have hc : cap u.1 ≤ 2*(size u+1)^2 := cap_mono (by simp only [size_prod]; omega)
  have ht : u.2.2.length ≤ size u + 1 := by
    have := duration u.2.2; simp only [size_prod]; omega
  have hf (k : Tally) : size (factorCell ((u,a,y),k)) ≤ cap u.1 := by
    unfold factorCell minusE; dsimp only; exact mac_cap _ _ _ _ _
  have hsize := tab_size factorCell (u,a,y) u.2.2 _ hf
  refine hsize.trans ?_
  have hm := Nat.mul_le_mul ht (Nat.add_le_add_right hc 1)
  nlinarith [Nat.zero_le (size u ^ 3), Nat.zero_le (size u ^ 2)]

@[fun_prop] theorem basis_poly : Poly basis :=
  (show Poly (fun p : (Header × Row) × Tally =>
    (((p.1.1,entry (p.1.2,p.2),ruler p.1.2),seed),peers (p.1.2,p.2))) by fun_prop).compose
    (scan_poly factor_poly 4 3 factor_size)

noncomputable section
variable {K : Type} [Field K] {p : ℕ} {d : Header} {α : K} {j s : ℕ}

/-- Only the field presentation is needed to interpret the tape. The inverse
ruler has length |K|-2; the field cardinal appears nowhere else. -/
structure Valid (d : Header) (p : ℕ) (α : K) : Prop extends Present d p α where
  card : Nat.card K = d.2.2.length + 2

def RowRep (d : Header) (α : K) (a : Row) (v : Vector K j) : Prop :=
  a.length ≤ j ∧ ∀ i : Fin j, read d α (entry (a,tally i.val)) = v[i.val]

namespace Valid
variable [Finite K] [CharP K p] (h : Valid d p α)
include h

private theorem factor_rep (x y : E) (a : Row) (v : Vector K j)
    (hn : read d α x ≠ read d α y) (ha : RowRep d α a v) :
    RowRep d α (factor ((d,x,tally j),a,y))
      (lagrangeFactor (read d α x) (read d α y) v) := by
  rw [factor,tab_tally]
  refine ⟨by simp,fun t => ?_⟩
  have hp : read d α (entry ([] :: a,tally t.val)) =
      if ht : 0 < t.val then v[t.val-1]'(by omega) else 0 := by
    by_cases ht : 0 < t.val
    · rw [dite_eq_left ht]
      have he : entry ([] :: a,tally t.val) = entry (a,tally (t.val-1)) := by
        rw [show t.val = t.val - 1 + 1 by omega,tally_succ,Nat.add_sub_cancel]; rfl
      rw [he]; exact ha.2 ⟨t.val-1,by omega⟩
    · have hz : t.val = 0 := by omega
      simp [hz,entry,Iter.pick,tally]
  have hn' : read d α (minusE (d,x,y)) ≠ 0 := by
    rw [h.read_minus]; exact sub_ne_zero.mpr hn
  rw [entry_ofFn]
  simp only [factorCell,h.read_minus,h.read_times,h.read_inv h.card _ hn',hp,ha.2,
    lagrangeFactor,Vector.getElem_ofFn]

private theorem basis_fold_rep (node : Fin j → E) (i : Fin j)
    (hn : Function.Injective (read d α ∘ node)) (l : List (Fin j))
    (hl : ∀ b ∈ l, b ≠ i) (a : Row) (v : Vector K j) (ha : RowRep d α a v) :
    RowRep d α (scan factor (((d,node i,tally j),a),l.map node))
      (l.foldl (fun b k => lagrangeFactor (read d α (node i)) (read d α (node k)) b) v) := by
  induction l generalizing a v with
  | nil => exact ha
  | cons b l ih =>
    have hbi : i ≠ b := (hl b (by simp)).symm
    have h' : read d α (node i) ≠ read d α (node b) := fun he => hbi (hn he)
    exact ih (fun k hk => hl k (by simp [hk])) _ _ (h.factor_rep (node i) (node b) a v h' ha)

theorem basis_rep (node : Fin j → E) (i : Fin j)
    (hn : Function.Injective (read d α ∘ node)) :
    RowRep d α (basis ((d,List.ofFn node),tally i.val))
      (lagrangeCoefficients (read d α ∘ node) i) := by
  rw [basis,entry_ofFn,peers_eq,ruler_ofFn, lagrangeCoefficients]
  refine h.basis_fold_rep node i hn _ (by simp) _ _ ?_
  refine ⟨by change 1 ≤ j; have := i.isLt; omega,fun t => ?_⟩
  rw [Vector.getElem_ofFn]
  by_cases ht : t.val = 0
  · rw [ht,ite_eq_left rfl]; exact h.read_one
  · have he : entry (seed,tally t.val) = [] := by
      simp only [entry,Iter.pick,tally_length]
      rw [List.drop_eq_nil_of_le (by simp [seed]; omega)]; rfl
    rw [he,read_zero,ite_eq_right ht]

/-- This is equality to an entry of the same restricted inverse used by
`solvePass`, also when the column is in the discarded tail. -/
theorem read_basis (node : Fin j → E) (i : Fin j)
    (hn : Function.Injective (read d α ∘ node)) (hjs : j ≤ s) (t : Fin s) :
    read d α (entry (basis ((d,List.ofFn node),tally i.val),tally t.val)) =
      lagrangeCheckDecode (read d α ∘ node) hjs i t := by
  have hrow := h.basis_rep node i hn
  change _ = ∑ b : Fin j, (lagrangeCoefficients (read d α ∘ node) i)[b.val] *
    (if b.castLE hjs = t then 1 else 0)
  by_cases ht : t.val < j
  · rw [Finset.sum_eq_single (⟨t.val,ht⟩ : Fin j)]
    · simpa [Fin.ext_iff] using hrow.2 ⟨t.val,ht⟩
    · intro b _ hb
      have hne : b.castLE hjs ≠ t := fun he => hb (Fin.ext (congrArg (fun k : Fin s => k.val) he))
      simp [hne]
    · simp
  · have hl := hrow.1.trans (Nat.le_of_not_lt ht)
    simp only [entry,Iter.pick,tally_length,List.drop_eq_nil_of_le hl,List.headD_nil,read_zero]
    symm; apply Finset.sum_eq_zero; intro b _
    have hne : b.castLE hjs ≠ t := by
      intro he; have hv : b.val = t.val := congrArg Fin.val he; omega
    simp [hne]
end Valid
end

#print axioms basis_poly
#print axioms Valid.read_basis
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
