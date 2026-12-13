/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeFieldZmod
import OAI.Computability.IntegerMultiplication.Code.Iter
import Mathlib.FieldTheory.Finite.Basic

/-! # Odd extension arithmetic for the native check solver

A scalar is a little-endian list of coefficient words. The data on the tape
are a prime word, the coefficients of the reduction of X^ell (the negative
lower coefficients of a monic modulus), and an inverse iteration ruler.
No field-operation table, pivot choice or inverse matrix is supplied. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open NativeLiveFieldStep NativeFieldZmod
set_option maxHeartbeats 1200000

abbrev E := List Word
abbrev Header := Word × E × Tally

def width (d : Header) := d.2.1.length

def zeros (d : Header) : E := d.2.1.map (fun _ => [])

def clean (p : Header × E) : E := liveFieldStep (p.1.1,[true],zeros p.1,p.2)

def mac (p : Header × Word × E × E × E) : E :=
  liveFieldCombine (p.1.1,p.2.1,clean (p.1,p.2.2.1),p.2.2.2)

def plusE (p : Header × E × E) : E := mac (p.1,[true],p.2.1,p.2.2,[])
def minusE (p : Header × E × E) : E := mac (p.1,[],p.2.1,[],p.2.2)

def high (p : Header × E) : Word :=
  Iter.pick [] (p.2,(ruler p.1.2.1).tail)

def shift (p : Header × E) : E :=
  mac (p.1,high p,[] :: p.2,p.1.2.1,[])

@[fun_prop] theorem zeros_poly : Poly zeros :=
  (show Poly (fun d : Header => d.2.1) by fun_prop).compose
    (Poly.maps (fun _ : Word => ([] : Word)) (Easy.const _).poly)

@[fun_prop] theorem clean_poly : Poly clean :=
  (show Poly (fun p : Header × E => (p.1.1,([true] : Word),zeros p.1,p.2)) by fun_prop).compose
    liveFieldStep_poly

@[fun_prop] theorem mac_poly : Poly mac :=
  (show Poly (fun p : Header × Word × E × E × E =>
    (p.1.1,p.2.1,clean (p.1,p.2.2.1),p.2.2.2)) by fun_prop).compose liveFieldCombine_poly

@[fun_prop] theorem plusE_poly : Poly plusE := by unfold plusE; fun_prop
@[fun_prop] theorem minusE_poly : Poly minusE := by unfold minusE; fun_prop

@[fun_prop] theorem high_poly : Poly high := by
  have t : Easy (fun x : Tally => x.tail) := by
    simpa [cutLists] using (easy_cut (show Easy (fun x : Tally => (tally 1,x)) by fun_prop)).sndCompose
  have b : Easy (fun p : Header × E => (p.2,(ruler p.1.2.1).tail)) :=
    Easy.snd.pair ((Easy.ruler (by fun_prop)).compose t)
  exact (b.compose (Iter.facile [])).poly

@[fun_prop] theorem shift_poly : Poly shift := by unfold shift; fun_prop

theorem size_list_le {A : Type} [Codec A] (xs : List A) (b : ℕ)
    (h : ∀ i (hi : i < xs.length), size xs[i] ≤ b) :
    size xs ≤ xs.length * (b+1) + 1 := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have ha : size a ≤ b := h 0 (by simp)
    have ht := ih (fun i hi => h (i+1) (by simpa using hi))
    rw [size_cons,List.length_cons,Nat.add_mul]; omega

def cap (d : Header) := width d * (2*d.1.length + 2) + 1

theorem cap_bound (d : Header) : cap d ≤ 2*(size d+1)^2 := by
  unfold cap width
  have hl := duration d.2.1
  have hp : 2*d.1.length + 2 ≤ size d := by
    rw [size_prod,size_word]; omega
  have hw : d.2.1.length ≤ size d := by rw [size_prod,size_prod]; omega
  nlinarith [Nat.mul_le_mul hw hp]

theorem size_cap (d : Header) (xs : E) (hl : xs.length = width d)
    (h : ∀ i (hi : i < xs.length), xs[i].length = d.1.length) : size xs ≤ cap d := by
  have b := size_list_le xs (2*d.1.length+1) (fun i hi => by rw [size_word,h i hi])
  rw [hl] at b
  exact b

theorem clean_length (d : Header) (x : E) : (clean (d,x)).length = width d := by
  rw [clean,(liveFieldStep_length _).1]; simp [zeros,width]

theorem clean_cap (d : Header) (x : E) : size (clean (d,x)) ≤ cap d :=
  size_cap d _ (clean_length d x) (liveFieldStep_length (d.1,[true],zeros d,x)).2

theorem mac_length (d : Header) (c : Word) (a b r : E) :
    (mac (d,c,a,b,r)).length = width d :=
  (liveFieldCombine_length (d.1,c,clean (d,a),b,r)).1.trans (clean_length d a)

theorem mac_cap (d : Header) (c : Word) (a b r : E) :
    size (mac (d,c,a,b,r)) ≤ cap d :=
  size_cap d _ (mac_length d c a b r) (liveFieldCombine_length (d.1,c,clean (d,a),b,r)).2

/-! Correctness takes only the relation at the chosen root, not a table of its
products. Inputs of any shape are interpreted by truncating or zero-padding. -/

noncomputable section
variable {K : Type} [Field K] {p : ℕ}

def read (d : Header) (α : K) (x : E) : K :=
  ∑ i ∈ Finset.range (width d), (value (x[i]?.getD []) : K) * α^i

structure Present (d : Header) (p : ℕ) (α : K) : Prop where
  prime : 0 < p
  modulus : value d.1 = p
  pos : 0 < width d
  root : read d α d.2.1 = α ^ width d

variable {d : Header} {α : K}

@[simp] theorem read_zero (d : Header) (α : K) : read d α [] = 0 := by simp [read]

namespace Present
variable [CharP K p] (h : Present d p α)
include h

omit [CharP K p] in
theorem read_const (a : Word) : read d α [a] = (value a : K) := by
  unfold read
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  rw [hn,Finset.sum_range_succ']; simp

omit [CharP K p] in
theorem read_one : read d α [[true]] = 1 := by rw [h.read_const]; norm_num [value]

omit [CharP K p] in
private theorem coord_clean (x : E) (i : ℕ) (hi : i < width d) :
    wordValZ p ((clean (d,x))[i]?.getD []) = wordValZ p (x[i]?.getD []) := by
  have hl : i < (clean (d,x)).length := by rw [clean_length]; exact hi
  rw [List.getElem?_eq_getElem hl,Option.getD_some]
  refine (liveFieldStep_zmod_pad h.prime h.modulus [true] (zeros d) x i hl).trans ?_
  simp [zeros, wordValZ, value]

theorem read_clean (x : E) : read d α (clean (d,x)) = read d α x := by
  apply Finset.sum_congr rfl; intro i hi
  have hr := congrArg (ZMod.castHom (dvd_refl p) K) (h.coord_clean x i (Finset.mem_range.mp hi))
  simp only [wordValZ,map_natCast] at hr
  rw [hr]

theorem read_mac (c : Word) (a b r : E) : read d α (mac (d,c,a,b,r)) =
    read d α a + (value c : K) * read d α b - read d α r := by
  simp only [read, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl; intro i hi
  have ht := Finset.mem_range.mp hi
  have hl : i < (mac (d,c,a,b,r)).length := by rw [mac_length]; exact ht
  rw [List.getElem?_eq_getElem hl, Option.getD_some]
  have hc := liveFieldCombine_zmod_pad h.prime h.modulus c (clean (d,a)) b r i hl
  rw [h.coord_clean a i ht] at hc
  have hr := congrArg (ZMod.castHom (dvd_refl p) K) hc
  simp only [wordValZ,map_sub,map_add,map_mul,map_natCast] at hr
  refine (congrArg (fun t => t * α^i) hr).trans ?_
  ring

theorem read_plus (a b : E) : read d α (plusE (d,a,b)) = read d α a + read d α b := by
  simp [plusE,h.read_mac,value]

theorem read_minus (a b : E) : read d α (minusE (d,a,b)) = read d α a - read d α b := by
  simp [minusE,h.read_mac,value]

theorem read_shift (x : E) : read d α (shift (d,x)) = read d α x * α := by
  rw [shift, h.read_mac, h.root, read_zero, sub_zero]
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h.pos.ne'
  have hh : high (d,x) = x[n]?.getD [] := by
    unfold width at hn
    simp only [high, Iter.pick, List.headD_eq_head?_getD, List.head?_drop,
      List.length_tail,ruler_length,hn,Nat.succ_sub_one]
  rw [hh,read,read,hn,Finset.sum_range_succ',Finset.sum_range_succ (n := n)]
  simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some, value_nil,
    Nat.cast_zero, zero_mul, add_zero, pow_succ, add_mul, Finset.sum_mul, mul_assoc]
end Present
end

#print axioms shift_poly
#print axioms Present.read_mac
#print axioms Present.read_shift
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
