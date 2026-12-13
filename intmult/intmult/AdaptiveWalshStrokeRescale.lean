/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraLiftingScale
import OAI.Computability.IntegerMultiplication.Carry.Shrink
import OAI.Computability.IntegerMultiplication.Grid.Faith

/-! Two linear scans around the inverse recursion. Compute the scale from
one record itself; no depth-dependent extra bits and no coefficient tape. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot FixedPoint
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
noncomputable section
set_option maxHeartbeats 520000

def bisect (t : Tally) := (Carry.half t).1

theorem bisect_easy : Easy bisect := by unfold bisect; fun_prop

def amount (p : Dusk.Pair) :=
  let t := ruler p.1
  bisect (bisect (bisect (bisect (bisect (t ++ t ++ t)))))

theorem amount_easy : Easy amount := by
  have h := bisect_easy
  unfold amount; fun_prop

variable {k : ℕ}

theorem amount_mark (x : Record k) : amount (Dusk.mark x) = tally (9*k) := by
  simp only [amount,bisect,Carry.half_v,tally_length,List.length_append,ruler,List.length_map]
  have e : (Dusk.mark x).1.length = 96*k+5 := by simp [Dusk.mark,componentBits]
  rw [e]; congr 1; omega

def boost (x : Record k) := walshGrainMulAdd (exactFraction ((2:ℚ)^(9*k))) x 0

def trim (x : Record k) := Grid.wrapMap (componentBits k) (Grid.divA (9*k) (Grid.aspect x))

def upWord (p : Dusk.Pair) := Lift.scale (amount p,p)

def downWord (p : Dusk.Pair) := Grid.spell (Grid.fit (ruler p.1,Grid.rest (amount p,Grid.disp p)))

theorem up_easy : Easy upWord := by
  have h := Lift.scale_easy; have a := amount_easy
  unfold upWord; fun_prop

theorem down_easy : Easy downWord := by
  have a := amount_easy
  unfold downWord; fun_prop

theorem up_mark (x : Record k) : upWord (Dusk.mark x) = Dusk.mark (boost x) := by
  have hw : 2^(9*k) < (2:ℕ)^(9*k+1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  have e : hermiteFractionValue (Lift.compact (9*k+1) (2^(9*k))) = (2:ℚ)^(9*k) := by
    rw [Lift.compact_value hw]; push_cast; rfl
  rw [upWord,amount_mark,Lift.scale_mark,AstraPredict.Mac.substitute (Lift.compact_valid _ _) e]; rfl

theorem division_fits {w : ℕ} (x : Dusk.Grain w) (n : ℕ) :
    Grid.focus w (Grid.divA n (Grid.aspect x)) := by
  have aux (a : ℤ) (h : |a| < (2:ℤ)^w) : |Grid.slash n a| < (2:ℤ)^w := by
    have e := (Grid.slash_limit n a).trans (div_le_self (abs_nonneg _) (one_le_pow₀ (by norm_num)))
    have t : |Grid.slash n a| ≤ |a| := by exact_mod_cast e
    exact t.trans_lt h
  exact ⟨aux _ (Grid.aspect_f x).1,aux _ (Grid.aspect_f x).2⟩

theorem down_mark (x : Record k) : downWord (Dusk.mark x) = Dusk.mark (trim x) := by
  have e : ruler (Dusk.mark x).1 = tally (componentBits k + 1) := by simp [Dusk.mark,ruler,tally]
  rw [downWord,amount_mark,e,Grid.spellG _ (Grid.fit_r _ _)]
  have fit : Grid.focus (componentBits k + 1)
      (Grid.content (Grid.rest (tally (9*k),Grid.disp (Dusk.mark x)))) := by
    rw [Grid.rest_r,Grid.pullG]
    have h := division_fits x (9*k)
    have le : (2:ℤ)^componentBits k ≤ 2^(componentBits k+1) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact ⟨h.1.trans_le le,h.2.trans_le le⟩
  rw [Grid.fit_small _ _ fit,Grid.rest_r,Grid.pullG]; rfl

theorem trim_error (x : Record k) :
    ‖value k (trim x) - value k x / (2:ℂ)^(9*k)‖ ≤ 1/(2:ℝ)^(70*k) := by
  unfold FixedPoint.value Grid.meaning trim
  rw [Grid.recovers _ (division_fits x _),div_right_comm (Grid.toC (Grid.aspect x)),← sub_div,norm_div,
    norm_pow,Complex.norm_ofNat]
  refine (div_le_div_of_nonneg_right (Grid.embedded _ _) (by positivity)).trans ?_
  rw [fractionBits,pow_succ]; exact le_of_eq (by field_simp)

#print axioms up_mark
#print axioms down_mark
#print axioms trim_error
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
