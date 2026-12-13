/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteSolve
import OAI.Computability.IntegerMultiplication.Grid.Signs
import OAI.Computability.IntegerMultiplication.Carry.Accum
import OAI.Computability.NearSquareRoot.BoundedProgram

/-! Signed binary fractions and the bounded dot product used by the two
matrix passes in Hermite correction. Denominators are kept positive;
cross multiplication implements addition without normalizing fractions. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space

def hermiteSignedMul (p : Grid.S × Grid.S) : Grid.S :=
  (p.1.1 ^^ p.2.1, Carry.times0 (p.1.2,p.2.2))

theorem hermiteSignedMul_poly : Poly hermiteSignedMul := by
  have signs : Easy (fun p : Grid.S × Grid.S => (p.1.1,p.2.1)) := by fun_prop
  have magnitudes : Easy (fun p : Grid.S × Grid.S => (p.1.2,p.2.2)) := by fun_prop
  exact (signs.compose (Easy.finite (fun p : Bool × Bool => p.1 ^^ p.2))).poly.pair
    (magnitudes.poly.compose Carry.polyTime)

theorem hermiteSignedMul_value (a b : Grid.S) :
    Grid.whole (hermiteSignedMul (a,b)) = Grid.whole a * Grid.whole b := by
  rcases a with ⟨u,x⟩
  rcases b with ⟨v,y⟩
  cases u <;> cases v <;> simp [hermiteSignedMul, Grid.whole, Grid.tag, Carry.tm_value]

private theorem hermiteSignedMul_width (a b : Grid.S) :
    (hermiteSignedMul (a,b)).2.length = a.2.length + b.2.length :=
  Carry.tm_length a.2 b.2

private theorem hermiteSignedAdd_width (a b : Grid.S) :
    (Grid.plus (a,b)).2.length ≤ a.2.length + b.2.length + 1 := by
  by_cases h : a.1 = b.1
  · simp [Grid.plus, h, Grid.takePlus, Bits.add_length]
  · cases e : Grid.borrow (a,b) <;>
      simp [Grid.plus, h, Grid.minusMax, e, Grid.takeSub, Bits.sub_length, Nat.add_comm]

abbrev HermiteFraction := Grid.S × Word

def hermiteFractionValue (q : HermiteFraction) : ℚ :=
  (Grid.whole q.1 : ℚ) / (Bits.value q.2 : ℚ)

def hermiteFractionValid (q : HermiteFraction) : Prop := 0 < Bits.value q.2

def hermiteFractionMul (p : HermiteFraction × HermiteFraction) : HermiteFraction :=
  (hermiteSignedMul (p.1.1,p.2.1), Carry.times0 (p.1.2,p.2.2))

def hermiteFractionAdd (p : HermiteFraction × HermiteFraction) : HermiteFraction :=
  let a := hermiteSignedMul (p.1.1,(false,p.2.2))
  let b := hermiteSignedMul (p.2.1,(false,p.1.2))
  (Grid.plus (a,b), Carry.times0 (p.1.2,p.2.2))

theorem hermiteFractionMul_poly : Poly hermiteFractionMul := by
  have nums : Easy (fun p : HermiteFraction × HermiteFraction => (p.1.1,p.2.1)) :=
    by fun_prop
  have dens : Easy (fun p : HermiteFraction × HermiteFraction => (p.1.2,p.2.2)) :=
    by fun_prop
  exact (nums.poly.compose hermiteSignedMul_poly).pair (dens.poly.compose Carry.polyTime)

theorem hermiteFractionAdd_poly : Poly hermiteFractionAdd := by
  have left : Easy (fun p : HermiteFraction × HermiteFraction => (p.1.1,(false,p.2.2))) :=
    by fun_prop
  have right : Easy (fun p : HermiteFraction × HermiteFraction => (p.2.1,(false,p.1.2))) :=
    by fun_prop
  have dens : Easy (fun p : HermiteFraction × HermiteFraction => (p.1.2,p.2.2)) :=
    by fun_prop
  exact ((left.poly.compose hermiteSignedMul_poly).pair
    (right.poly.compose hermiteSignedMul_poly)).compose Grid.easy_plus.poly |>.pair
    (dens.poly.compose Carry.polyTime)

theorem hermiteFractionMul_valid (a b : HermiteFraction)
    (ha : hermiteFractionValid a) (hb : hermiteFractionValid b) :
    hermiteFractionValid (hermiteFractionMul (a,b)) := by
  simpa [hermiteFractionValid, hermiteFractionMul, Carry.tm_value] using Nat.mul_pos ha hb

theorem hermiteFractionAdd_valid (a b : HermiteFraction)
    (ha : hermiteFractionValid a) (hb : hermiteFractionValid b) :
    hermiteFractionValid (hermiteFractionAdd (a,b)) := by
  simpa [hermiteFractionValid, hermiteFractionAdd, Carry.tm_value] using Nat.mul_pos ha hb

theorem hermiteFractionMul_value (a b : HermiteFraction) :
    hermiteFractionValue (hermiteFractionMul (a,b)) =
      hermiteFractionValue a * hermiteFractionValue b := by
  simp only [hermiteFractionValue, hermiteFractionMul, hermiteSignedMul_value, Carry.tm_value,
    Int.cast_mul, Nat.cast_mul]
  rw [div_mul_div_comm]

private theorem hermiteUnsigned_value (w : Word) :
    Grid.whole (false,w) = (Bits.value w : ℤ) := by simp [Grid.whole, Grid.tag]

theorem hermiteFractionAdd_value (a b : HermiteFraction)
    (ha : hermiteFractionValid a) (hb : hermiteFractionValid b) :
    hermiteFractionValue (hermiteFractionAdd (a,b)) =
      hermiteFractionValue a + hermiteFractionValue b := by
  have ha' : (Bits.value a.2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt ha)
  have hb' : (Bits.value b.2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hb)
  simp only [hermiteFractionValue, hermiteFractionAdd, Grid.plus_v, hermiteSignedMul_value,
    hermiteUnsigned_value, Int.cast_add, Int.cast_mul, Int.cast_natCast, Carry.tm_value,
    Nat.cast_mul]
  field_simp

private theorem hermiteFraction_size (a : HermiteFraction) :
    size a = 2 * a.1.2.length + 2 * a.2.length + 5 := by
  rw [size_prod, Grid.sign_area, size_word]
  unfold Grid.dept
  omega

private theorem hermiteFractionAdd_den (a b : HermiteFraction) :
    (hermiteFractionAdd (a,b)).2.length = a.2.length + b.2.length :=
  Carry.tm_length a.2 b.2

private theorem hermiteFractionAdd_num (a b : HermiteFraction) :
    (hermiteFractionAdd (a,b)).1.2.length ≤ a.1.2.length + a.2.length + size b := by
  unfold hermiteFractionAdd
  have h := hermiteSignedAdd_width
    (hermiteSignedMul (a.1,(false,b.2))) (hermiteSignedMul (b.1,(false,a.2)))
  rw [hermiteSignedMul_width, hermiteSignedMul_width] at h
  rw [hermiteFraction_size]
  dsimp only at h ⊢
  omega

def hermiteFractionZero : HermiteFraction := ((false,[]),[true])

private theorem hermiteFractionFold_widths (qs : List HermiteFraction) (a : HermiteFraction)
    (cap : ℕ) (hcap : a.2.length + size qs ≤ cap) :
    let acc := qs.foldl (fun x q => hermiteFractionAdd (x,q)) a
    acc.2.length ≤ cap ∧ acc.1.2.length ≤ a.1.2.length + qs.length * cap + size qs := by
  induction qs generalizing a with
  | nil =>
      simp only [List.foldl_nil, List.length_nil, zero_mul, add_zero]
      omega
  | cons q qs ih =>
      have hadd := hermiteFractionAdd_num a q
      have hden := hermiteFractionAdd_den a q
      have hsize := hermiteFraction_size q
      rw [size_cons] at hcap
      have tail := ih (hermiteFractionAdd (a,q)) (by omega)
      simp only [List.foldl_cons, List.length_cons, size_cons, Nat.succ_mul]
      exact ⟨tail.1, by dsimp only at tail; omega⟩

private theorem hermiteFractionFold_poly :
    Poly (fun s : List HermiteFraction × HermiteFraction =>
      s.1.foldl (fun a q => hermiteFractionAdd (a,q)) s.2) := by
  have fold := Poly.fold_left hermiteFractionAdd_poly 10 2 (by
    intro s qs hp
    have hlist : size qs ≤ size s.1 := by
      obtain ⟨tail, htail⟩ := hp
      rw [← htail]
      have := size_append_right qs tail
      have := size_pos tail
      omega
    have hlength : qs.length ≤ size qs := by have := costSum_le_length_size qs; omega
    have hprod := size_prod s
    have hinit := hermiteFraction_size s.2
    let cap := size s + 1
    have hcap : s.2.2.length + size qs ≤ cap := by change _ ≤ size s + 1; omega
    have hlenCap : qs.length ≤ cap := by change _ ≤ size s + 1; omega
    have hmul := Nat.mul_le_mul_right cap hlenCap
    have hacc := hermiteFractionFold_widths qs s.2 cap hcap
    rw [hermiteFraction_size]
    change _ ≤ 10 * cap ^ 2
    have hpos : 1 ≤ cap := by change _ ≤ size s + 1; omega
    have hsquare : cap ≤ cap * cap := Nat.le_mul_of_pos_left cap hpos
    have hnum : s.2.1.2.length + size qs ≤ cap := by change _ ≤ size s + 1; omega
    simp only [pow_two]
    obtain ⟨hden, hwidth⟩ := hacc
    omega)
  exact fold

private theorem hermiteFractionFold_correct (qs : List HermiteFraction) (a : HermiteFraction)
    (ha : hermiteFractionValid a) (hq : ∀ q ∈ qs, hermiteFractionValid q) :
    let acc := qs.foldl (fun x q => hermiteFractionAdd (x,q)) a
    hermiteFractionValid acc ∧ hermiteFractionValue acc =
      hermiteFractionValue a + (qs.map hermiteFractionValue).sum := by
  induction qs generalizing a with
  | nil => simp [ha]
  | cons q qs ih =>
      have hq' := hq q (by simp)
      have tail := ih (hermiteFractionAdd (a,q)) (hermiteFractionAdd_valid a q ha hq')
        (fun x hx => hq x (List.mem_cons_of_mem _ hx))
      simpa [hermiteFractionAdd_value a q ha hq', add_assoc] using tail

/-- Multiply each encoded pair and accumulate its contribution on tape. -/
def hermiteFractionDot (pairs : List (HermiteFraction × HermiteFraction)) : HermiteFraction :=
  (pairs.map hermiteFractionMul).foldl (fun a q => hermiteFractionAdd (a,q)) hermiteFractionZero

theorem hermiteFractionDot_poly : Poly hermiteFractionDot := by
  exact ((Poly.maps hermiteFractionMul hermiteFractionMul_poly).pair (Easy.const hermiteFractionZero).poly).compose
    hermiteFractionFold_poly

theorem hermiteFractionDot_correct (pairs : List (HermiteFraction × HermiteFraction))
    (h : ∀ p ∈ pairs, hermiteFractionValid p.1 ∧ hermiteFractionValid p.2) :
    hermiteFractionValid (hermiteFractionDot pairs) ∧
      hermiteFractionValue (hermiteFractionDot pairs) =
        (pairs.map (fun p => hermiteFractionValue p.1 * hermiteFractionValue p.2)).sum := by
  have hzero : hermiteFractionValid hermiteFractionZero := by change 0 < 1; decide
  have vzero : hermiteFractionValue hermiteFractionZero = 0 := by
    simp [hermiteFractionValue, hermiteFractionZero, hermiteUnsigned_value]
  have hmapped : ∀ q ∈ pairs.map hermiteFractionMul, hermiteFractionValid q := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hq
    exact hermiteFractionMul_valid p.1 p.2 (h p hp).1 (h p hp).2
  have term : hermiteFractionValue ∘ hermiteFractionMul =
      (fun p => hermiteFractionValue p.1 * hermiteFractionValue p.2) := by
    ext p : 1
    exact hermiteFractionMul_value p.1 p.2
  simpa only [hermiteFractionDot, vzero, zero_add, List.map_map, term] using
    hermiteFractionFold_correct (pairs.map hermiteFractionMul) hermiteFractionZero hzero hmapped

theorem hermiteFractionDot_bounded :
    ∃ C e : ℕ,
      let budget (p : List (HermiteFraction × HermiteFraction)) := C * (size p + 1) ^ e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (hermiteFractionDot p)) := by
  obtain ⟨_, ⟨e, C, bound⟩, task⟩ := hermiteFractionDot_poly
  exact ⟨C, e, BoundedTask.of_time (task.mono bound)⟩

#print axioms hermiteFractionDot_correct
#print axioms hermiteFractionDot_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
