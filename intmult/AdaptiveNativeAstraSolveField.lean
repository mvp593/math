/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveWord

/-! # Horner product and repeated powering on odd extension words

`scan` is an ordinary list fold with a read-only header. Its bound holds on
malformed as well as canonical input. Powering by the unary cardinality
minus two is polynomial in `p * R`, not in the clock product. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open NativeLiveFieldStep
set_option maxHeartbeats 1200000

section Scan
variable {H A X : Type} [Codec H] [Codec A] [Codec X]

def scan (f : H × A × X → A) (p : (H × A) × List X) : A :=
  p.2.foldl (fun a x => f (p.1.1,a,x)) p.1.2

omit [Codec H] [Codec A] [Codec X] in
private theorem scan_keep (f : H × A × X → A) (h : H) (a : A) (xs : List X) :
    xs.foldl (fun s x => (s.1,f (s.1,s.2,x))) (h,a) = (h,scan f ((h,a),xs)) := by
  unfold scan; induction xs generalizing a with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons,ih,List.foldl_cons]

omit [Codec H] [Codec X] in
theorem scan_bound {f : H × A × X → A} (h : H) (a : A) (xs : List X) (b : ℕ)
    (ha : size a ≤ b) (hf : ∀ a x, size (f (h,a,x)) ≤ b) :
    size (scan f ((h,a),xs)) ≤ b := by
  induction xs generalizing a with
  | nil => exact ha
  | cons x xs ih => exact ih _ (hf a x)

theorem scan_poly {f : H × A × X → A} (hf : Poly f) (C k : ℕ)
    (hb : ∀ (h : H) a x, size (f (h,a,x)) ≤ C*(size h+1)^k) : Poly (scan f) := by
  let step (p : (H × A) × X) := (p.1.1,f (p.1.1,p.1.2,p.2))
  have hs : Poly step := by
    exact (show Poly (fun p : (H × A) × X => p.1.1) by fun_prop).pair
      ((show Poly (fun p : (H × A) × X => (p.1.1,p.1.2,p.2)) by fun_prop).compose hf)
  have fold := Poly.fold_left hs (C+1) (k+1) (by
    rintro ⟨xs,h,a⟩ l _
    dsimp only [step]
    rw [scan_keep,size_prod]
    let n := size (xs,h,a)+1
    have ha : size a ≤ n := by unfold n; simp only [size_prod]; omega
    have hh : size h+1 ≤ n := by unfold n; simp only [size_prod]; omega
    have hn : 1 ≤ n := by omega
    have hpow : n ≤ n^(k+1) := Nat.le_self_pow (by omega) _
    have hhpow : (size h+1)^k ≤ n^(k+1) := (Nat.pow_le_pow_left hh k).trans
      (Nat.pow_le_pow_right hn (by omega))
    have hl := scan_bound (f := f) h a l (size a + C*(size h+1)^k)
      (Nat.le_add_right _ _) (fun a x => (hb h a x).trans (Nat.le_add_left _ _))
    have htotal : size h + size a + 1 ≤ n := by unfold n; simp only [size_prod]; omega
    rw [Nat.add_mul,one_mul]
    have := Nat.mul_le_mul_left C hhpow
    dsimp only [n] at *; omega)
  have task := Easy.exchange.poly.compose fold.sndCompose
  have he : (fun p : (H × A) × List X =>
      (p.2.foldl (fun s x => step (s,x)) p.1).2) = scan f := by
    funext ⟨⟨h,a⟩,xs⟩; exact congrArg Prod.snd (scan_keep f h a xs)
  rw [← he]; exact task
end Scan

def horner (p : (Header × E) × E × Word) : E :=
  mac (p.1.1,p.2.2,shift (p.1.1,p.2.1),p.1.2,[])

def timesE (p : Header × E × E) : E :=
  scan horner (((p.1,p.2.1),clean (p.1,[])),(clean (p.1,p.2.2)).reverse)

@[fun_prop] theorem horner_poly : Poly horner := by unfold horner; fun_prop

theorem horner_cap (d : Header) (x a : E) (w : Word) : size (horner ((d,x),a,w)) ≤ cap d :=
  mac_cap d w (shift (d,a)) x []

theorem cap_mono {d : Header} {n : ℕ} (h : size d ≤ n) : cap d ≤ 2*(n+1)^2 :=
  (cap_bound d).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))

@[fun_prop] theorem timesE_poly : Poly timesE := by
  have hs := scan_poly horner_poly 2 2 (by
    rintro ⟨d,x⟩ a w; exact (horner_cap d x a w).trans (cap_mono (by simp only [size_prod]; omega)))
  exact (show Poly (fun p : Header × E × E =>
    (((p.1,p.2.1),clean (p.1,[])),(clean (p.1,p.2.2)).reverse)) by fun_prop).compose hs

theorem timesE_cap (d : Header) (x y : E) : size (timesE (d,x,y)) ≤ cap d :=
  scan_bound (f := horner) (d,x) _ _ _ (clean_cap d []) (horner_cap d x)

def powStep (p : (Header × E) × E × Unit) : E := timesE (p.1.1,p.2.1,p.1.2)

def powE (p : Header × E × Tally) : E :=
  scan powStep (((p.1,p.2.1),clean (p.1,[[true]])),p.2.2)

def invE (p : Header × E) : E := powE (p.1,p.2,p.1.2.2)

def sumE (p : Header × List E) : E := scan plusE ((p.1,clean (p.1,[])),p.2)

@[fun_prop] theorem powE_poly : Poly powE := by
  have h : Poly powStep := by unfold powStep; fun_prop
  have hs := scan_poly h 2 2 (by
    rintro ⟨d,x⟩ a _; exact (timesE_cap d a x).trans (cap_mono (by simp only [size_prod]; omega)))
  exact (show Poly (fun p : Header × E × Tally =>
    (((p.1,p.2.1),clean (p.1,[[true]])),p.2.2)) by fun_prop).compose hs

@[fun_prop] theorem invE_poly : Poly invE := by unfold invE; fun_prop

@[fun_prop] theorem sumE_poly : Poly sumE := by
  have hs := scan_poly plusE_poly 2 2 (fun d a x => (mac_cap d [true] a x []).trans (cap_bound d))
  exact (show Poly (fun p : Header × List E => ((p.1,clean (p.1,[])),p.2)) by fun_prop).compose hs

theorem powE_cap (d : Header) (x : E) (t : Tally) : size (powE (d,x,t)) ≤ cap d :=
  scan_bound (f := powStep) (d,x) _ _ _ (clean_cap d [[true]]) (fun a _ => timesE_cap d a x)

theorem invE_bounded : ∃ C e : ℕ,
    let budget (x : Header × E) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (invE x)) :=
  poly_bounded_local invE_poly

noncomputable section
namespace Present
variable {K : Type} [Field K] {p : ℕ} [CharP K p] {d : Header} {α : K} (h : Present d p α)
include h

private theorem read_horner (x : E) (l : E) :
    read d α (scan horner (((d,x),clean (d,[])),l.reverse)) =
      read d α x * ∑ i ∈ Finset.range l.length, (value (l[i]?.getD []) : K) * α^i := by
  induction l with
  | nil => simp [scan,h.read_clean]
  | cons c l ih =>
    simp only [scan,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] at ih ⊢
    rw [horner,h.read_mac,h.read_shift,ih,read_zero,List.length_cons,Finset.sum_range_succ']
    simp only [List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,pow_zero,
      pow_succ,← mul_assoc,← Finset.sum_mul]
    ring

theorem read_times (a b : E) : read d α (timesE (d,a,b)) = read d α a * read d α b := by
  rw [timesE,h.read_horner,clean_length]
  exact congrArg (read d α a * ·) (h.read_clean b)

private theorem read_powStep (x a : E) (t : Tally) :
    read d α (scan powStep (((d,x),a),t)) = read d α a * read d α x ^ t.length := by
  induction t generalizing a with
  | nil => simp [scan]
  | cons u t ih =>
    change read d α (scan powStep (((d,x),timesE (d,a,x)),t)) = _
    rw [ih,h.read_times,List.length_cons,pow_succ]; ring

theorem read_pow (x : E) (t : Tally) : read d α (powE (d,x,t)) = read d α x ^ t.length := by
  rw [powE,h.read_powStep,h.read_clean,h.read_one,one_mul]

theorem read_inv [Finite K] (hc : Nat.card K = d.2.2.length + 2)
    (x : E) (hx : read d α x ≠ 0) : read d α (invE (d,x)) = (read d α x)⁻¹ := by
  let _ := Fintype.ofFinite K
  rw [invE,h.read_pow]
  apply eq_inv_of_mul_eq_one_left
  rw [← pow_succ,show d.2.2.length+1 = Fintype.card K - 1 by rw [Nat.card_eq_fintype_card] at hc; omega]
  exact FiniteField.pow_card_sub_one_eq_one _ hx

private theorem read_addScan (a : E) (l : List E) :
    read d α (scan plusE ((d,a),l)) = read d α a + (l.map (read d α)).sum := by
  induction l generalizing a with
  | nil => simp [scan]
  | cons x l ih =>
    change read d α (scan plusE ((d,plusE (d,a,x)),l)) = _
    rw [ih,h.read_plus,List.map_cons,List.sum_cons,add_assoc]

theorem read_sum (l : List E) : read d α (sumE (d,l)) = (l.map (read d α)).sum := by
  rw [sumE,h.read_addScan,h.read_clean,read_zero,zero_add]

theorem read_sumFin {n : ℕ} (f : Fin n → E) :
    read d α (sumE (d,List.ofFn f)) = ∑ i, read d α (f i) := by
  rw [h.read_sum,List.map_ofFn,List.sum_ofFn]; rfl
end Present
end

#print axioms timesE_poly
#print axioms invE_bounded
#print axioms Present.read_times
#print axioms Present.read_inv
#print axioms Present.read_sumFin
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
