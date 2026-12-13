/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveHermiteTapeArithmetic

/-! Executable signed Horner evaluation over encoded grid coefficients. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space
open private hermiteSignedMul_width hermiteSignedAdd_width from AdaptiveHermiteTapeArithmetic

def walshSignedHornerStep (node acc coefficient : Grid.S) : Grid.S :=
  Grid.plus (hermiteSignedMul (acc, node), coefficient)

def walshSignedHorner (coefficients : List Grid.S) (node : Grid.S) : Grid.S :=
  coefficients.foldl (fun acc c => walshSignedHornerStep node acc c) (false, [])

def walshSignedPolynomial : List Grid.S → Grid.S → ℤ
  | [], _ => 0
  | c :: cs, node => Grid.whole c + Grid.whole node * walshSignedPolynomial cs node

theorem walshSignedHornerStep_value (node acc coefficient : Grid.S) :
    Grid.whole (walshSignedHornerStep node acc coefficient) =
      Grid.whole acc * Grid.whole node + Grid.whole coefficient := by
  simp [walshSignedHornerStep, Grid.plus_v, hermiteSignedMul_value]

theorem walshSignedHorner_value (coefficients : List Grid.S) (node : Grid.S) :
    Grid.whole (walshSignedHorner coefficients node) =
      walshSignedPolynomial coefficients.reverse node := by
  induction coefficients using List.reverseRecOn with
  | nil => simp [walshSignedHorner, walshSignedPolynomial, Grid.whole, Grid.tag, Bits.value]
  | append_singleton cs c ih =>
      simp only [walshSignedHorner, List.foldl_append, List.foldl_cons, List.foldl_nil,
        walshSignedHornerStep_value, List.reverse_append, List.reverse_cons, List.reverse_nil,
        List.nil_append, List.cons_append, walshSignedPolynomial]
      rw [← walshSignedHorner, ih]
      ring

theorem walshSignedHornerStep_width (node acc coefficient : Grid.S) :
    (walshSignedHornerStep node acc coefficient).2.length ≤
      acc.2.length + node.2.length + coefficient.2.length + 1 := by
  unfold walshSignedHornerStep
  rw [← hermiteSignedMul_width acc node]
  exact hermiteSignedAdd_width _ _

theorem walshSignedHornerFold_width (cs : List Grid.S) (node acc : Grid.S) :
    ((cs.foldl (fun a c => walshSignedHornerStep node a c) acc).2.length) ≤
      acc.2.length + cs.length * (node.2.length+1) + (cs.map fun c => c.2.length).sum := by
  induction cs generalizing acc with
  | nil => simp
  | cons c cs ih =>
      simp only [List.foldl_cons, List.length_cons, List.map_cons, List.sum_cons, Nat.succ_mul]
      have hh := ih (walshSignedHornerStep node acc c)
      have hs := walshSignedHornerStep_width node acc c
      omega

#print axioms walshSignedHornerFold_width
#print axioms walshSignedHornerStep_width
#print axioms walshSignedHorner_value

/-- The Horner scan carries its evaluation node alongside the accumulator. -/
def walshSignedHornerScan (s : Grid.S × Grid.S × List Grid.S) : Grid.S × Grid.S :=
  s.2.2.foldl (fun p c => (p.1, walshSignedHornerStep p.1 p.2 c)) (s.1, (false, []))

def walshSignedHornerScanStep (x : (Grid.S × Grid.S) × Grid.S) : Grid.S × Grid.S :=
  (x.1.1, walshSignedHornerStep x.1.1 x.1.2 x.2)

theorem walshSignedHornerScanStep_poly : Poly walshSignedHornerScanStep := by
  have args : Poly (fun x : (Grid.S × Grid.S) × Grid.S =>
      (hermiteSignedMul (x.1.2, x.1.1), x.2)) := by
    exact ((by fun_prop : Poly (fun x : (Grid.S × Grid.S) × Grid.S =>
      (x.1.2, x.1.1))).compose hermiteSignedMul_poly).pair (by fun_prop)
  have value : Poly (fun x : (Grid.S × Grid.S) × Grid.S =>
      Grid.plus (hermiteSignedMul (x.1.2, x.1.1), x.2)) := args.compose Grid.easy_plus.poly
  exact (by fun_prop : Poly (fun x : (Grid.S × Grid.S) × Grid.S => x.1.1)).pair value


theorem walshSignedHornerScan_fold (cs : List Grid.S) (node acc : Grid.S) :
    cs.foldl (fun p c => walshSignedHornerScanStep (p,c)) (node,acc) =
      (node, cs.foldl (fun a c => walshSignedHornerStep node a c) acc) := by
  induction cs generalizing acc with
  | nil => rfl
  | cons c cs ih => exact ih (walshSignedHornerStep node acc c)

private theorem signedSize (s : Grid.S) : size s = 2 * s.2.length + 3 := Grid.sign_area s

theorem walshSignedHornerScanFold_poly : Poly (fun s : List Grid.S × (Grid.S × Grid.S) =>
    s.1.foldl (fun p c => walshSignedHornerScanStep (p,c)) s.2) := by
  refine Poly.fold_left walshSignedHornerScanStep_poly 20 2 (fun s cs hp => ?_)
  obtain ⟨tail, ht⟩ := hp
  have hsum : (cs.map (fun c : Grid.S => c.2.length)).sum ≤ size s.1 := by
    have hh : (cs.map (fun c : Grid.S => c.2.length)).sum ≤ (cs.map size).sum := by
      apply List.sum_le_sum
      intro c hc
      rw [signedSize]; omega
    have hc : (cs.map size).sum ≤ (s.1.map size).sum := by
      rw [← ht, List.map_append, List.sum_append]; omega
    have ht' : (s.1.map size).sum ≤ size s.1 := by
      rw [← costSum]; have := costSum_le_length_size (l := s.1); omega
    exact hh.trans (hc.trans ht')
  have hlen : cs.length ≤ size s.1 := by
    rw [← ht]
    have hh := costSum_le_length_size (l := cs ++ tail)
    rw [List.length_append] at hh
    omega
  have hs := walshSignedHornerFold_width cs s.2.1 s.2.2
  rw [walshSignedHornerScan_fold, size_prod, signedSize, signedSize]
  let cap := size s + 1
  have hsz : size s = size s.1 + (size s.2.1 + size s.2.2 + 1) + 1 := rfl
  rw [signedSize, signedSize] at hsz
  have hcap : cap = size s.1 + (2*s.2.1.2.length+3 + (2*s.2.2.2.length+3) + 1) + 2 := by
    change size s + 1 = _
    omega
  have hn : s.2.1.2.length + 1 ≤ cap := by omega
  have hl : cs.length ≤ cap := by omega
  have hm := Nat.mul_le_mul hl hn
  have hc : cap ≤ cap * cap := Nat.le_mul_of_pos_left cap (by omega)
  change 2*s.2.1.2.length+3 + (2*(cs.foldl (fun a c => walshSignedHornerStep s.2.1 a c) s.2.2).2.length+3) + 1 ≤ 20 * cap ^ 2
  rw [pow_two]
  omega

theorem walshSignedHorner_poly : Poly (fun s : List Grid.S × Grid.S => walshSignedHorner s.1 s.2) := by
  have prepare : Easy (fun s : List Grid.S × Grid.S => (s.1,(s.2, ((false, []) : Grid.S)))) := by fun_prop
  have hh := (prepare.poly.compose walshSignedHornerScanFold_poly).sndCompose
  have he : (fun s : List Grid.S × Grid.S =>
      (s.1.foldl (fun p c => walshSignedHornerScanStep (p,c)) (s.2, (false,[]))).2) =
      (fun s => walshSignedHorner s.1 s.2) := by
    funext s
    rw [walshSignedHornerScan_fold]
    rfl
  rw [← he]
  exact hh

theorem walshSignedHorner_bounded :
    ∃ C e : ℕ,
      let budget (p : List Grid.S × Grid.S) := C * (size p + 1)^e
      BoundedTask budget (fun p => size p + budget p) (fun p => send p)
        (fun p => send (walshSignedHorner p.1 p.2)) := by
  obtain ⟨_, ⟨e,C,bound⟩,task⟩ := walshSignedHorner_poly
  exact ⟨C,e,BoundedTask.of_time (task.mono bound)⟩

#print axioms walshSignedHorner_bounded
#print axioms walshSignedHornerScanStep_poly
#print axioms walshSignedHorner_poly

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
