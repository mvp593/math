/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveSound

/-! # Generating the entire finite-field header and node table

The sole input is the pair of tallies `(p,R)`. The first loop computes the
least exponent `n` with `p^n ≥ R` and the cardinality `q=p^n`. The second
enumerates every degree-n relation, filters with `test`, and keeps the
first successful header. The choice of interpretation is proof-side only.
`mint_bounded` applies to all inputs, including malformed tallies. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open NativeLiveFieldStep Module
set_option maxHeartbeats 1600000

abbrev TT := Tally × Tally

def product (q : TT) := (q.1.map (fun _ => q.2)).flatten
@[fun_prop] theorem product_poly : Poly product := (Packed.chamber (X := Tally)).compose Easy.flatten.poly

theorem product_eq (a b : ℕ) : product (tally a,tally b) = tally (a*b) := by
  rw [← recover_tally (product _)]; congr 1
  simp [product,List.length_flatten,List.map_const']

def clip (q : TT) := (cutLists q).1
@[fun_prop] theorem clip_poly : Poly clip := (easy_cut Easy.identity).fstCompose.poly

def grow (q : (Tally × Tally × Tally) × TT) : TT :=
  bif Iter.small (q.2.2,q.1.2.1)
  then (() :: q.2.1,clip (q.1.2.2,product (q.2.2,q.1.1))) else q.2

@[fun_prop] theorem grow_poly : Poly grow := by
  have hh : Poly (fun q : (Tally × Tally × Tally) × TT => Iter.small (q.2.2,q.1.2.1)) :=
    ((show Easy (fun q : (Tally × Tally × Tally) × TT => (q.2.2,q.1.2.1)) by fun_prop).compose
      Iter.small_easy).poly
  exact Poly.choose hh (by fun_prop) Easy.snd.poly

def dimensions (q : TT) : TT :=
  (fun a => grow ((q.1,q.2,product q),a))^[q.2.length] ([],[()])

@[fun_prop] theorem dimensions_poly : Poly dimensions := by
  have b := Poly.bounder grow grow_poly 3 (by
    rintro ⟨a,b,c⟩ ⟨n,m⟩
    unfold grow; dsimp only
    cases Iter.small (m,b) <;>
      simp only [Bool.cond_true,Bool.cond_false,size_prod,size_tally,clip,cutLists,
        List.length_cons,List.length_take] <;> omega)
  exact (show Poly (fun q : TT => (q.2,(q.1,q.2,product q),([] : Tally),([()] : Tally))) by
    fun_prop).compose b

theorem dimensions_eq {p : ℕ} (hp : 1 < p) (r : ℕ) :
    dimensions (tally p,tally r) = (tally (Nat.clog p r),tally (p^Nat.clog p r)) := by
  let n := Nat.clog p r
  let g (a : TT) := grow ((tally p,tally r,tally (p*r)),a)
  have h (i : ℕ) : g^[i] ([],[()]) = (tally (min i n),tally (p^min i n)) := by
    induction i with
    | zero => simp [tally]
    | succ i ih =>
      rw [Function.iterate_succ_apply',ih]
      by_cases hi : i < n
      · have hlt : p^i < r := lt_of_not_ge fun he => hi.not_ge (Nat.clog_le_of_le_pow he)
        have hle : p^i*p ≤ p*r := by rw [mul_comm p r]; exact Nat.mul_le_mul_right _ hlt.le
        rw [min_eq_left hi.le,min_eq_left hi]
        simp only [g,grow,Iter.small,tally_length,hlt,decide_true,Bool.cond_true,clip,cutLists,
          product_eq,List.take_of_length_le (show (tally (p^i*p)).length ≤ p*r by simpa),
          pow_succ,tally_succ]
      · have hle : n ≤ i := by omega
        have hnot : ¬ p^n < r := Nat.not_lt.mpr (Nat.le_pow_clog hp r)
        rw [min_eq_right hle,min_eq_right (hle.trans (Nat.le_succ _))]
        simp only [g,grow,Iter.small,tally_length,hnot,decide_false,Bool.cond_false]
  have hn : n ≤ r := Nat.clog_le_of_le_pow (Nat.lt_pow_self hp).le
  simpa only [dimensions,product_eq,tally_length,min_eq_right hn,g,n] using h r

abbrev Search := Tally × Tally × Row

def build (q : Search × E) : Header :=
  (Carry.born q.1.1.length,q.2,(cutLists (tally 2,q.1.2.1)).2)

def emit (q : Search × E) : List Header :=
  bif test (build q,q.1.2.2,q.1.2.1) then [build q] else []

def successful (q : Search) : List Header := (polyPush emit (q,q.2.2)).flatten

def search (q : Tally × TT) : Header :=
  (successful (q.1,q.2.2,nodes ((q.1,q.2.1),q.2.2))).headD default

def mint (q : TT) : Header × Row :=
  (search (q.1,dimensions q), nodes ((q.1,(dimensions q).1),q.2))

@[fun_prop] theorem build_poly : Poly build := by
  have src : Easy (fun q : Search × E => q.1.1) := by fun_prop
  have rem := easy_cut (show Easy (fun q : Search × E => (tally 2,q.1.2.1)) by fun_prop)
  exact ((src.compose Carry.easy_chart).pair (Easy.snd.pair rem.sndCompose)).poly

@[fun_prop] theorem emit_poly : Poly emit := by unfold emit; fun_prop
@[fun_prop] theorem successful_poly : Poly successful :=
  ((show Poly (fun q : Search => (q,q.2.2)) by fun_prop).compose
    (Poly.push default [] emit_poly)).compose Easy.flatten.poly
@[fun_prop] theorem search_poly : Poly search :=
  (show Poly (fun q : Tally × TT => successful (q.1,q.2.2,nodes ((q.1,q.2.1),q.2.2))) by
    fun_prop).compose (Iter.leader default).poly
@[fun_prop] theorem mint_poly : Poly mint := by unfold mint; fun_prop

theorem mint_bounded : ∃ C e : ℕ,
    let budget (x : TT) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (mint x)) :=
  poly_bounded_local mint_poly

noncomputable section
variable {p n r : ℕ} [Fact p.Prime]

def allArgs (p n : ℕ) : Search := (tally p,tally (p^n),List.ofFn (tuples p n))

@[simp] theorem build_eq (p n i : ℕ) :
    build (allArgs p n,digits p n i) = candidate p n i := by
  simp [build,allArgs,candidate,cutLists,tally,List.drop_replicate]

theorem successful_iff (p n : ℕ) (d : Header) :
    d ∈ successful (allArgs p n) ↔ ∃ i : Fin (p^n), d = candidate p n i.val ∧ Accepts p n d := by
  simp only [successful,polyPush,List.mem_flatten,List.mem_map]
  constructor
  · rintro ⟨l,⟨x,hx,rfl⟩,hd⟩
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
    unfold tuples at hd
    rw [emit,build_eq] at hd
    dsimp only [allArgs] at hd
    cases h : test (candidate p n i.val,List.ofFn (tuples p n),tally (p^n))
    · simp [h] at hd
    · simp only [h,Bool.cond_true,List.mem_singleton] at hd; subst d; exact ⟨i,rfl,h⟩
  · rintro ⟨i,rfl,h⟩
    refine ⟨_,⟨tuples p n i,List.mem_ofFn.mpr ⟨i,rfl⟩,rfl⟩,?_⟩
    rw [emit,tuples,build_eq]
    change _ ∈ (bif test (candidate p n i.val,List.ofFn (tuples p n),tally (p^n)) then _ else _)
    rw [show test _ = true from h]; simp

/-- For every eligible odd extension, this *same* tape returns a usable
field presentation and canonical ascending node words. -/
theorem search_correct (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p] [Finite K]
    (hn : 0 < n) (hc : Nat.card K = p^n) (hf : finrank (ZMod p) K = n) :
    ∃ P : Presentation p K, search (tally p,tally n,tally (p^n)) = P.d ∧ width P.d = n := by
  obtain ⟨i,hi⟩ := accepted_exists K hn hc hf
  have hm := (successful_iff p n (candidate p n i.val)).mpr ⟨i,rfl,hi⟩
  have hhead : (successful (allArgs p n)).headD default ∈ successful (allArgs p n) := by
    cases hs : successful (allArgs p n) with
    | nil => rw [hs] at hm; contradiction
    | cons => simp
  obtain ⟨j,hj,ht⟩ := (successful_iff _ _ _).mp hhead
  rw [hj] at ht
  obtain ⟨P,hP⟩ := accepted_sound K hn hc hf ht
  refine ⟨P,?_,by rw [hP,candidate_width]⟩
  rw [search,nodes_eq]; exact hj.trans hP.symm

theorem mint_correct (K : Type) [Field K] [Algebra (ZMod p) K] [CharP K p] [Finite K]
    (hr : 2 ≤ r) (hc : Nat.card K = p^Nat.clog p r) (hf : finrank (ZMod p) K = Nat.clog p r) :
    ∃ P : Presentation p K, width P.d = Nat.clog p r ∧
      mint (tally p,tally r) = (P.d,List.ofFn (fun i : Fin r => digits p (width P.d) i.val)) ∧
      Function.Injective (P.point (r := r)) := by
  have hp := (Fact.out : p.Prime).one_lt
  obtain ⟨P,he,hw⟩ := search_correct K (Nat.clog_pos hp hr) hc hf
  refine ⟨P,hw,?_,P.point_injective (by rw [hw]; exact Nat.le_pow_clog hp r)⟩
  rw [mint,dimensions_eq hp,he,hw,nodes_eq]
end

#print axioms dimensions_eq
#print axioms mint_bounded
#print axioms mint_correct
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
