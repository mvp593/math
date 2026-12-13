/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexFee
import AdaptiveWalshFlexQueue

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode Space
open WalshGeneratedPhysical VisitSplice AstraWeighted
open private arity_pos from AdaptiveWalshGeneratedPhysicalProjection
noncomputable section
set_option maxHeartbeats 480000

def evalOf {n : ℕ} (hn : 0 < n) (h : ℕ) (q : Form n) : Eval :=
  ⟨n-1,h,cast (congrArg Form (Nat.sub_add_cancel hn).symm) q⟩

theorem eval_input {n : ℕ} (hn : 0 < n) (h : ℕ) (q : Form n) :
    (evalOf hn h q).input = formKey h q := by cases n with | zero => omega | succ => rfl

theorem eval_bits {n : ℕ} (hn : 0 < n) (h : ℕ) (q : Form n) :
    (evalOf hn h q).bits = n*(2*h) := by cases n with | zero => omega | succ => rfl

theorem eval_value {n h : ℕ} (hn : 0 < n) (q : Form n) (z : Addr n h) :
    let e := Nat.sub_add_cancel hn
    let w := Equiv.cast (congrArg (fun a => Addr a h) e.symm) z
    (evalOf hn h q).sign (KernelScaleLayout.rank w).val = formAt q z := by
  cases n with
  | zero => omega
  | succ a =>
    change formAt q (KernelScaleLayout.address a h (KernelScaleLayout.rank z).val) = _
    rw [KernelScaleLayout.address_rank]

abbrev Forms (k : ℕ) := Fin (labelWidth k) → Form (A k)
def Quadratic {k : ℕ} (s : Chart k) (q : Forms k) := ∀ v y,
  (s v).phase y = dotProduct y ((q (label k v)).mulVec y)

def formKeys (P : Parent) (q : Forms P.k) := List.ofFn fun j => formKey (H P.k P.s) (q j)

def bitRows (P : Parent) (s : Chart P.k) := List.ofFn fun j : Fin (labelWidth P.k) =>
  List.ofFn fun n => decide ((s ((label P.k).symm j)).sign ((active P.k P.s).symm n) ≠ 1)

private theorem eval_table {P : Parent} {s : Chart P.k} {q : Forms P.k} (hq : Quadratic s q) :
    (List.ofFn fun j => (evalOf (arity_pos P.k) (H P.k P.s) (q j)).table) = bitRows P s := by
  unfold bitRows
  apply congrArg List.ofFn
  funext j
  obtain ⟨v,rfl⟩ := (label P.k).surjective j
  apply List.ext_getElem
  · simp only [Eval.table,List.length_ofFn,eval_bits]
  intro n h₁ h₂
  have hn : n < 2^(A P.k*(2*H P.k P.s)) := by simpa only [List.length_ofFn] using h₂
  obtain ⟨z,ez⟩ := (active P.k P.s).surjective ⟨n,hn⟩
  simp only [Eval.table,List.getElem_ofFn,Equiv.symm_apply_apply]
  have ev := eval_value (arity_pos P.k) (q (label P.k v)) z
  change (evalOf _ _ _).sign (active P.k P.s z).val = _ at ev
  rw [ez] at ev
  have inv := (active P.k P.s).symm_apply_apply z
  rw [ez] at inv
  rw [ev,inv,formAt,Signed.sign,show (s v).phase = _ from funext (hq v)]

theorem allForms {I : Type} (P : I → Parent) (good : ∀ i, Route.Good (P i) (P i).k)
    (s : (i : I) → Chart (P i).k) (q : (i : I) → Forms (P i).k) (hq : ∀ i, Quadratic (s i) (q i)) :
    Task (fun i => (P i).volume) (fun i => send (formKeys (P i) (q i)))
      (fun i => send (bitRows (P i) (s i))) := by
  obtain ⟨C,d,run⟩ := phaseTable
  obtain ⟨K,hK⟩ := charge_linear C d
  let h i := H (P i).k (P i).s
  let a i := A (P i).k
  let n i := labelWidth (P i).k
  let E (i : I) (j : Fin (n i)) := evalOf (arity_pos (P i).k) (h i) (q i j)
  let t i := 2^(a i*(2*h i)) * (charge C d (a i)*(2*h i+1))
  have fee i j : (E i j).fee C d + size (E i j).input + 1 ≤ charge C d (a i)*(2*h i+1) := by
    have z := charge_covers C d (E i j)
    simpa only [E,evalOf,Nat.sub_add_cancel (arity_pos _)] using z
  have step := (run.on (fun z : (i : I) × Fin (n i) => E z.1 z.2)).mono
    (b' := fun z => t z.1) (fun z => by
      simp only [E,eval_bits]; apply Nat.mul_le_mul_left
      exact le_trans ((Nat.le_add_right ..).trans (Nat.le_succ _)) (fee z.1 z.2))
  have body := batchRows (n:=n) (fun i j => (E i j).input) (fun i j => (E i j).table) step
  have sz i : size (List.ofFn fun j => (E i j).input) ≤ n i*(t i+1)+1 := by
    apply PhysicalWalshBank.size_rows_le
    intro j
    exact le_trans (show size (E i j).input ≤ charge C d (a i)*(2*h i+1) by have := fee i j; omega)
      (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _))
  have out i : (List.ofFn fun j => (E i j).table) = bitRows (P i) (s i) := eval_table (hq i)
  have inp i : (List.ofFn fun j => (E i j).input) = formKeys (P i) (q i) := by
    simp only [E,eval_input,formKeys,h]; rfl
  simp only [out,inp] at body
  apply body.bound (3*K+2)
  intro i
  have cap : n i * t i ≤ K*(P i).volume := hK _ (good i).high
  have hpos : 0 < t i := by unfold t charge; positivity
  have := Nat.le_mul_of_pos_right (n i) hpos
  have size := sz i
  rw [inp,Nat.mul_succ] at size
  rw [Nat.add_mul,Nat.mul_succ,Nat.mul_assoc]; omega

#print axioms allForms
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
