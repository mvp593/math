/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSiteList
import AdaptiveNativeSiteLoc
import AdaptiveNativeSiteLegal
import AdaptiveNativeSiteWord
import AdaptiveNativeSitePhase
import AdaptiveNativeSiteEq
import AdaptiveNativeGatePhase

namespace AdaptiveTape.NativeSite
open NativeLarge NativePairLoop.Path
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

variable {p : ℕ} [Fact p.Prime] {f : Formula} {l : Limits}

def span (p : ℕ) (ts : List (ℕ × ℕ)) :=
  (ts.map fun t => t.2 * phaseRadixAt p t.2 * t.2).prod

/-- A clock spectator can precede the active axes, and a whole packet of
payload columns can follow them. Neither participates in the site scan. -/
structure Layout (p : ℕ) (f : Formula) (l : Limits) where
  pre : ℕ
  post : ℕ
  valid : f.valid
  positive : 0 < l.n
  count : pre * largeRadixProd (phaseRadixAt p) f * post = l.n
  small : f.grade * f.grade ≤ l.b
  steps : l.b ^ 2 ≤ l.steps
  width : Nat.clog 2 p + 1 ≤ l.w

namespace Layout
variable (D : Layout p f l)

theorem bound (D : Layout p f l) : 1 ≤ l.b :=
  (Nat.mul_pos (Formula.grade_pos f) (Formula.grade_pos f)).trans_le D.small

theorem step (D : Layout p f l) : 1 ≤ l.steps := (Nat.pow_pos D.bound).trans_le D.steps

theorem word (D : Layout p f l) : 1 ≤ l.w := (Nat.succ_pos _).trans_le D.width

def buildAt {id b : ℕ} {u v : List (ℕ × ℕ)}
    (h : tiles f = u ++ (id,b) :: v) : (Bool → Site l) × Block l := by
  have hp : p.Prime := Fact.out
  have hm : (id,b) ∈ tiles f := by rw [h]; simp
  have hb : 0 < b := (tiles_snd_pos_le_grade D.valid hm).1
  have hg : b ≤ f.grade := (tiles_snd_pos_le_grade D.valid hm).2
  let d := phaseRadixAt p b
  have hd : 0 < d := phaseRadixAt_pos hp hb
  have hs : b * d ≤ l.b := (Nat.mul_le_mul hg (((phaseRadixAt_spec hp) b hb).2.trans hg)).trans D.small
  have ht := (Nat.pow_le_pow_left hs 2).trans D.steps
  let P := D.pre * span p u
  let S := span p v * D.post
  have hc : P * (b * d * b) * S = l.n := by
    have he := D.count
    rw [← tiles_prod_eq_largeRadixProd,h,List.map_append,List.prod_append,List.map_cons,List.prod_cons] at he
    unfold P S span d
    simpa only [Nat.mul_assoc] using he
  have hn := D.positive
  rw [← hc] at hn
  have hP : 0 < P := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right hn)
  have hS : 0 < S := Nat.pos_of_mul_pos_left hn
  let A : Fin b → Fin d → Fin d → ZMod p :=
    fun i => phaseMatrix (p := p) (strippedRadix_pos hp hb) i.val
  exact ⟨fun right => if right then rightSite hP hb hd hS hc hs ht else leftSite hP hb hd hS hc hs ht,
    phaseBlock hP hb hd hS hc hs ht (phaseWords A)
      (fun i j k => (phaseWords_length_le A i j k).trans D.width)⟩

def atId (id : ℕ) : (Bool → Site l) × Block l :=
  match h : splitAtId (tiles f) id with
  | none => ⟨fun _ => idSite D.positive D.bound D.step D.word,
      idBlock D.positive D.bound D.step D.word⟩
  | some (_,_,_) => D.buildAt (splitAtId_some_spec h).1

def compiler : Compiler l where
  hn := D.positive
  hb := D.bound
  hs := D.step
  hw := D.word
  site := fun id => (D.atId id).1
  block := fun id => (D.atId id).2
  coeff := fun _ z => zmodWord (z : ZMod p)
  short := fun _ z => (zmodWord_length_le (z : ZMod p)).trans D.width

#print axioms buildAt
#print axioms compiler
end Layout
end
end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
