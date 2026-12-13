/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotOps

/-! Data-independent row recipes. A recipe names registers and fixed
field scalars only. In particular no pointwise value, intermediate sum,
or output can be used as a seed. All full-length data inputs are views
of the prescribed input register bank. -/
namespace AdaptiveTape.AstraPivot
open OAI.Computability.IntegerMultiplication.Code
open Rows OAI.Computability.NearSquareRoot.Space
noncomputable section
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 512

abbrev Vec (p d : ℕ) := Fin d → ZMod p

structure Recipe (p d : ℕ) (A : Type) where
  r : ℕ
  src : Fin r → A × Fin d
  coeff : Fin r → ZMod p

namespace Recipe
variable {p d n : ℕ} {A B : Type}

def eval (q : Recipe p d A) (X : A → Vec p d) := ∑ j, q.coeff j * X (q.src j).1 (q.src j).2

def row [Fact p.Prime] (q : Recipe p d A) (X : A → Fin n → Vec p d) : Row :=
  ⟨p,Fact.out,n,q.r,q.coeff,fun j t => X (q.src j).1 t (q.src j).2,0,0⟩

theorem row_eq [Fact p.Prime] (q : Recipe p d A) (X : A → Fin n → Vec p d) (t : Fin n) :
    (q.row X).result t = q.eval (fun a => X a t) := by
  change ((0 : Data p n) + ∑ i, (q.coeff i • (fun t => X (q.src i).1 t (q.src i).2) - (0 : Data p n))) t = _
  simp [eval,Finset.sum_apply]

structure Book (K p d : ℕ) {A B : Type} (F : (A → Vec p d) → B → Vec p d) where
  job : B → Fin d → Recipe p d A
  limit : ∀ b i, (job b i).r ≤ K
  law : ∀ b i X, (job b i).eval X = F X b i

def Can (K : ℕ) (F : (A → Vec p d) → B → Vec p d) : Prop := Nonempty (Book K p d F)

def Line (K : ℕ) (g : (A → Vec p d) → ZMod p) : Prop :=
  ∃ q : Recipe p d A, q.r ≤ K ∧ ∀ X, q.eval X = g X

variable {K : ℕ}

theorem can {F : (A → Vec p d) → B → Vec p d}
    (h : ∀ b i, Line K (fun X => F X b i)) : Can K F := by
  unfold Line at h; choose q hq using h
  exact ⟨⟨q,fun b i => (hq b i).1,fun b i => (hq b i).2⟩⟩

theorem line {g : (A → Vec p d) → ZMod p} {T : Type} [Fintype T] (src : T → A × Fin d)
    (c : T → ZMod p) (h : Fintype.card T ≤ K)
    (he : ∀ X, (∑ j, c j * X (src j).1 (src j).2) = g X) : Line K g := by
  let e := (Fintype.equivFin T).symm
  exact ⟨⟨_,src ∘ e,c ∘ e⟩,h,fun X => (Equiv.sum_comp e
    (fun j => c j * X (src j).1 (src j).2)).trans (he X)⟩

theorem pass (a : A) (i : Fin d) (h : 1 ≤ K) : Line (p := p) K (fun X => X a i) :=
  line (fun _ : Unit => (a,i)) (fun _ => 1) (by simpa) (by simp)

structure Request where
  p : ℕ
  hp : Fact p.Prime
  d : ℕ
  n : ℕ
  K : ℕ
  A : Type
  B : Type
  F : (A → Vec p d) → B → Vec p d
  book : Book K p d F
  X : A → Fin n → Vec p d
  b : B
  i : Fin d

namespace Request
variable (s : Request)
instance : Fact s.p.Prime := s.hp

def work := (s.book.job s.b s.i).row s.X

def target : Data s.p s.n := fun t => s.F (fun a => s.X a t) s.b s.i

theorem exact_result : encode s.work.result = encode s.target := by
  exact congrArg (encode (p := s.p) (n := s.n)) (funext fun t =>
    (row_eq (s.book.job s.b s.i) s.X t).trans (s.book.law s.b s.i _))

theorem uniform : ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun s : Request => s.work.meter d)
    (fun s => s.work.meter d) (fun s => send s.work.wire) (fun s => send (encode s.target)) := by
  obtain ⟨d,hd,t⟩ := Row.task
  exact ⟨d,hd,(t.on work).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun s => congrArg send s.exact_result)⟩
end Request
end Recipe
end
#print axioms Recipe.Request.uniform
#print axioms Recipe.line
end AdaptiveTape.AstraPivot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
