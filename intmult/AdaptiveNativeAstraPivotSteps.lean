/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotLayer

/-! The list below is not a table of arbitrary correct outputs: for a
sequence, the second layer's column data is the actual `walk` result
of the first, including its routes. The price identity holds before
specializing the stage dimensions or packet ordinals. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.NearSquareRoot.Interchange StageScript
noncomputable section
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 512
variable {p d n K : ℕ} [Fact p.Prime] {M A B : Type}

def layers (step : M → Fin n → Fin n) : {A B : Type} → (s : Program M (Vec p d) A B) →
    Books K s → (A → Fin n → Vec p d) → List Layer
  | A,B,@Program.table _ _ _ _ _ fb F,book,Y => [⟨p,inferInstance,d,n,K,A,B,fb,F,book,Y⟩]
  | _,_,@Program.route _ _ _ _ _ _ _ _,_,_ => []
  | _,_,.seq s t,book,Y => layers step s book.1 Y ++ layers step t book.2 (walk step s book.1 Y)

def passes : {A B : Type} → Program M (Vec p d) A B → ℕ
  | _,_,@Program.table _ _ _ _ _ _ _ => 1
  | _,_,@Program.route _ _ _ _ _ _ _ _ => 0
  | _,_,.seq s t => passes s + passes t

def registers : {A B : Type} → Program M (Vec p d) A B → ℕ
  | _,B,@Program.table _ _ _ _ _ fb _ => @Fintype.card B fb
  | _,_,@Program.route _ _ _ _ _ _ _ _ => 0
  | _,_,.seq s t => registers s + registers t

variable (step : M → Fin n → Fin n) (s : Program M (Vec p d) A B)
    (book : Books K s) (Y : A → Fin n → Vec p d)

theorem count : (layers step s book Y).length = passes s := by
  induction s with
  | table => rfl
  | route => rfl
  | seq s t is it => rw [layers,passes,List.length_append,is,it]

theorem ledger (e : ℕ) : ((layers step s book Y).map (fun u => u.total e)).sum =
    registers s*d*((K+1)*((n+1)*(1+Rows.width p+2)^e)) + passes s := by
  induction s with
  | table => rw [layers,List.map_singleton,List.sum_singleton]; rfl
  | route => simp only [layers,registers,passes,List.map_nil,List.sum_nil,zero_mul,add_zero]
  | seq s t is it =>
    rw [layers,passes,registers,List.map_append,List.sum_append,is,it]; ring

variable {k m : ℕ}

theorem five (a : Vec p d →+ Vec p d) (b : Fin m → Vec p d →+ Vec p d) : passes (plan p k a b) = 5 := rfl
end
#print axioms count
#print axioms ledger
#print axioms five
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
