/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedMiddle

/-! The actual conversion invoice pays shift-count full sweeps, including
all the transposes. No charge to the larger predictor invoice. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict
open AstraPredict.Route (Pipe Light Good Runs request row_light request_light wire_light)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {I : Type} {p : Parent}

def quota (k : ℕ) := labelWidth k * walshRepairChecks k * A k

theorem quota_length (p : Parent) (src : CoreSource) : (p.serialChecks src).length = quota p.k := by
  simp [Parent.serialChecks,List.length_flatMap,Parent.axes,List.map_const',serial,quota,List.product,Function.comp_def]

theorem forward_length (d : Programs p) (a : Route.Path p) : (d.forward a).length = 2*quota p.k := by
  rw [Programs.forward,pairJobs,List.length_append,jobs_length,jobs_length,quota_length,quota_length,two_mul]

theorem backward_length (d : Programs p) (a : Route.Path p) : (d.backward a).length = 2*quota p.k := by
  rw [Programs.backward,serialJobs,List.length_append,jobs_length,jobs_length,quota_length,quota_length,two_mul]

theorem checks_pos (k : ℕ) : 1 ≤ walshRepairChecks k := by
  have hq : 0 < walshQueryCount k := by unfold walshQueryCount; positivity
  have h : walshQueryCount k ≤ 2^walshShiftDegree k := Nat.le_pow_clog (by decide) _
  have m := two_le_shiftDegree k
  exact Nat.div_pos ((Nat.pow_le_pow_left h 3).trans
      (Nat.pow_le_pow_right (by positivity) (by unfold walshShiftMoment; omega))) (Nat.pow_pos hq)

theorem check_supply (k : ℕ) : walshShiftCount k ≤ quota k := by
  let Q := walshQueryCount k
  let R := walshShiftCount k
  let c := walshRepairChecks k
  have hq : 0 < Q := by unfold Q walshQueryCount; positivity
  have hb : Q^2 ≤ labelWidth k := by
    have e := (walshLabelAlphabet_bounds k).1
    unfold labelWidth; rw [Nat.mul_comm 2, pow_mul]
    exact Nat.pow_le_pow_left ((Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)).trans e) _
  have ha : 2*Q ≤ A k := by rw [A_eq_walshArity]; unfold walshArity; exact Nat.mul_le_mul_left 2 (Nat.le_add_right ..)
  have hc : 1 ≤ c := checks_pos k
  have hr : R < (c+1)*Q^3 := (Nat.div_lt_iff_lt_mul (Nat.pow_pos hq)).mp (Nat.lt_succ_self _)
  calc
    _ ≤ (c+1)*Q^3 := hr.le
    _ ≤ (2*c)*Q^3 := Nat.mul_le_mul_right _ (by omega)
    _ = Q^2*c*(2*Q) := by ring
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_right _ hb) ha

def allowance (p : Parent) := (2*quota p.k+1)*p.volume

theorem route_limit (p : Parent) : routePrice p ≤ allowance p := by
  apply Nat.mul_le_mul_right; have := check_supply p.k; omega

theorem allowance_pos (p : Parent) : 1 ≤ allowance p :=
  Nat.mul_pos (Nat.succ_pos _) (vol_dims p).2.1

theorem volume_allowance (p : Parent) : p.volume ≤ allowance p :=
  Nat.le_mul_of_pos_left _ (Nat.succ_pos _)

/-- Exactly the residual non-routing costs of `prepare` + `extract`.
`work` uses the actual serial invoice; arena of either pass uses *one*
bank to constant factors. -/
structure FitsBill (b : Bill) (C : ℕ) (u v : p.Bank) : Prop where
  rowTime : (b.form.budget p).1 ≤ C * allowance p
  rowSpace : (b.form.budget p).2 ≤ C * p.volume
  signAndAnswers : b.solve.active.budget p + size (results u v) ≤ C*p.volume
  solver : sites p * (charge b.solve.real u v + charge b.solve.imag u v) ≤ C*allowance p
  privateSpace : charge b.solve.real u v + charge b.solve.imag u v ≤ C*p.volume

theorem FitsBill.normalize {b : Bill} {u v : p.Bank} {C : ℕ} (h : FitsBill b C u v) :
    b.clock u v ≤ (b.first*(C+2)+b.last*(2*C+2)+12)*allowance p ∧
    b.arena u v ≤ (b.first*(C+2)+b.last*(2*C+2)+5)*p.volume := by
  obtain ⟨t,s,l,w,q⟩ := h
  have a := allowance_pos p
  have r := route_limit p
  have v₁ := volume_allowance p
  have v₂ := (vol_dims p).2.1
  have v₃ := Nat.mul_le_mul_left C v₁
  have g : (costs b.solve u v).1+1 ≤ (2*C+2)*allowance p := by
    rw [routePrice,Nat.add_mul,Nat.one_mul] at r; simp only [costs,Nat.add_mul,Nat.mul_assoc 2 C]; omega
  have f : (costs b.solve u v).2+1 ≤ (2*C+2)*p.volume := by
    simp only [costs,Nat.add_mul,Nat.mul_assoc 2 C]; omega
  have x : routePrice p+(b.form.budget p).1+1 ≤ (C+2)*allowance p := by rw [Nat.add_mul]; omega
  have y : p.volume+(b.form.budget p).2+1 ≤ (C+2)*p.volume := by rw [Nat.add_mul]; omega
  constructor
  · have ht := Nat.add_le_add (Nat.mul_le_mul_left b.first x) (Nat.mul_le_mul_left b.last g)
    rw [Bill.clock,Nat.add_mul,Nat.add_mul, Nat.mul_assoc b.first,Nat.mul_assoc b.last]; omega
  · have hs := (max_le (Nat.le_add_right _ _) (Nat.le_add_left _ _)).trans
      (Nat.add_le_add (Nat.mul_le_mul_left b.first y) (Nat.mul_le_mul_left b.last f))
    rw [Bill.arena,Nat.add_mul,Nat.add_mul,Nat.mul_assoc b.first,Nat.mul_assoc b.last]; omega

#print axioms check_supply
#print axioms route_limit
#print axioms FitsBill.normalize
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
