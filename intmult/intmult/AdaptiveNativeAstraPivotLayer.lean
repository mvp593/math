/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotWalk
import AdaptiveNativeAstraPivotStack

/-! All clock outputs at all registers of a single arithmetic layer
are computed together, by one command, at linear spectator-volume cost. -/
namespace AdaptiveTape.AstraPivot.Recipe
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot.Space Rows
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

structure Layer where
  p : ℕ
  hp : Fact p.Prime
  d : ℕ
  n : ℕ
  K : ℕ
  A : Type
  B : Type
  fb : Fintype B
  F : (A → Vec p d) → B → Vec p d
  book : Book K p d F
  X : A → Fin n → Vec p d

namespace Layer
variable (u : Layer)
instance : Fact u.p.Prime := u.hp
instance : Fintype u.B := u.fb

abbrev Key := u.B × Fin u.d

def order : List u.Key := Finset.univ.toList

def job (k : u.Key) : Request :=
  ⟨u.p,u.hp,u.d,u.n,u.K,u.A,u.B,u.F,u.book,u.X,k.1,k.2⟩

def jobs := u.order.map u.job

def input := send (u.jobs.map Request.source)

def output := send (u.order.map (fun k => encode (p := u.p) (n := u.n)
  (fun t => tableRun u.book u.X k.1 t k.2)))

theorem result : send (u.jobs.map Request.answer) = u.output := by
  unfold jobs output; rw [List.map_map]
  refine congrArg send (List.map_congr_left (fun k _ => congrArg (encode (p := u.p) (n := u.n)) ?_))
  funext t; exact (congrFun (tableRun_eq u.book u.X k.1 t) k.2).symm

def price (e : ℕ) := (u.K+1)*((u.n+1)*(1+Rows.width u.p+2)^e)

def total (e : ℕ) := Fintype.card u.B*u.d*u.price e + 1

theorem charge (e : ℕ) : Request.bill e u.jobs ≤ u.total e := by
  have he (l : List u.Key) : costSum (fun j : Request => j.work.meter e) (l.map u.job) ≤
      l.length*u.price e := by
    induction l with
    | nil => simp [costSum]
    | cons k l ih =>
      have hk : (u.job k).work.meter e ≤ u.price e := Nat.mul_le_mul_right _
        (Nat.succ_le_succ (u.book.limit k.1 k.2))
      rw [List.length_cons,Nat.succ_mul,add_comm]
      exact Nat.add_le_add hk ih
  exact Nat.add_le_add_right (by simpa only [order,Finset.length_toList,Finset.card_univ,
    Fintype.card_prod,Fintype.card_fin,Key,jobs] using he u.order) 1

theorem task : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun u : Layer => u.total d) (fun u => u.total d)
    input output := by
  obtain ⟨e,he,h⟩ := Request.batch
  refine ⟨e,he,((h.on jobs).mono (fun u => u.charge e) (fun u => u.charge e)).conform
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) result⟩
end Layer
end
#print axioms Layer.charge
#print axioms Layer.task
end AdaptiveTape.AstraPivot.Recipe
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
