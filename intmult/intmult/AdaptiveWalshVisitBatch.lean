/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitInvoke

/-! Thread each actual rounded response into the next role. The batch
saves only instructions, not future inputs or a table of live rows. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint InterchangeBatch
open WalshGeneratedPhysical LevelRecursion

noncomputable section
structure Parent where
  k : ℕ
  s : Shape
  hl : 0 < s.level
  hd : W k ^ s.level ∣ s.pref

namespace Parent
variable (p : Parent)
abbrev Bank := Fin (count (A p.k) p.s) → Record p.k
def site (v : CoreVisit p.k) : Site := ⟨p.k,p.s,p.hl,p.hd,v⟩
abbrev Plans := (v : CoreVisit p.k) → WalshTrajectorySegment (p.site v).N
abbrev Programs := (v : CoreVisit p.k) → ChildAction p.k (p.site v).N

def actions (plans : p.Plans) : p.Programs := fun v => .segment (plans v)

def job (prog : p.Programs) (v : CoreVisit p.k) (x : p.Bank) : Job :=
  ⟨p.site v,x,prog v⟩

def advance (prog : p.Programs) (x : p.Bank) (v : CoreVisit p.k) : p.Bank :=
  (prog v).lift (p.site v).emb x

def jobs (prog : p.Programs) : List (CoreVisit p.k) → p.Bank → List Job
  | [], _ => []
  | v::vs, x => p.job prog v x :: jobs prog vs (p.advance prog x v)

def words (x : p.Bank) := List.ofFn (Dusk.mark ∘ x)
def ins (v : CoreVisit p.k) :=
  let q := p.site v
  let s := visitShape p.s v
  ((decide (0 < s.level),Header.wire (A p.k) s),q.key)

theorem jobs_chain (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    Chain (send ∘ Job.row) (send ∘ Job.next) (send (p.words x)) (p.jobs prog vs x)
      (send (p.words (vs.foldl (p.advance prog) x))) := by
  induction vs generalizing x with
  | nil => exact .nil _
  | cons v vs ih => exact .cons (p.job prog v x) (ih (p.advance prog x v))

theorem jobs_headers (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    headers (send ∘ Job.instruction) (p.jobs prog vs x) = send (vs.map p.ins) := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih =>
    rw [jobs,headers,Task.forest_cons,← headers,ih,List.map_cons,send_cons]; rfl

theorem jobs_visits (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    (p.jobs prog vs x).map Job.p = vs.map p.site := by
  induction vs generalizing x with
  | nil => rfl
  | cons v vs ih => simp only [jobs,List.map_cons,ih]; rfl

def volume := count (A p.k) p.s * (384*p.k+24) + 1

theorem words_le (x : p.Bank) : size (p.words x) ≤ p.volume :=
  PhysicalWalshBank.size_rows_le (Dusk.mark ∘ x) (384*p.k+23) (fun _ => (record_size _ _).le)

theorem jobs_row_le (prog : p.Programs) (vs : List (CoreVisit p.k)) (x : p.Bank) :
    ∀ j ∈ p.jobs prog vs x, size j.row ≤ p.volume := by
  induction vs generalizing x with
  | nil => simp [jobs]
  | cons v vs ih =>
    rw [jobs]; intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact p.words_le x
    · exact ih _ j hj

end Parent

def peak (f : Job → ℕ) (qs : List Job) := (qs.map f).foldr max 0
private theorem le_peak (f : Job → ℕ) (qs : List Job) (j : Job) (hj : j ∈ qs) : f j ≤ peak f qs := by
  induction qs with
  | nil => contradiction
  | cons q qs ih =>
    change f j ≤ max (f q) (peak f qs)
    rcases List.mem_cons.mp hj with rfl | hj
    · exact le_max_left ..
    · exact le_max_of_le_right (ih hj)

def overhead (d C K : ℕ) (j : Job) := K*(j.work d C+1)
def dataPeak (d C K : ℕ) (space : Job → ℕ) (j : Job) :=
  max (overhead d C K j) (size j.side + space j + 1)
def stackPeak (d C K : ℕ) (space : Job → ℕ) (j : Job) :=
  max (overhead d C K j) (space j + 2)

/-- One literal batch, with no uniformity assumption on the child cost. -/
theorem run_visits : ∃ d C K : ℕ, ∃ cmd : Cmd, ∀ (p : Parent) (prog : p.Programs)
    (vs : List (CoreVisit p.k)) (x : p.Bank) (body : Cmd) (env : Env) (time space : Job → ℕ),
    let qs := p.jobs prog vs x
    let H := size (vs.map p.ins)
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+space j) (space j)) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (vs.map p.ins,p.words x)) r)
      (pile 0 (send (p.words (vs.foldl (p.advance prog) x))) r)
      ((qs.map (fun j => overhead d C K j + time j)).sum + 110*(H+1))
      (b + dataSpace p.volume H (peak (dataPeak d C K space) qs))
      (returnSpace H (peak (stackPeak d C K space) qs)) := by
  obtain ⟨d,C,K,invoke,h⟩ := Job.invoke
  refine ⟨d,C,K,batch invoke,?_⟩
  intro p prog vs x body env time space qs H child r b hr
  have sub (j : Job) (hj : j ∈ qs) (deck base) (hd : DeckCap base deck) :=
    (h j (loop invoke) body env (time j) (space j) (child j hj) deck base hd).mono le_rfl
      (Nat.add_le_add_left (le_peak (dataPeak d C K space) qs j hj) base)
      (le_peak (stackPeak d C K space) qs j hj)
  have run := run_batch (send ∘ Job.instruction) (send ∘ Job.row) (send ∘ Job.next)
    (fun j => overhead d C K j + time j) invoke (body :: env) p.volume
    (peak (dataPeak d C K space) qs) (peak (stackPeak d C K space) qs)
    (p.jobs_chain prog vs x) (p.jobs_row_le prog vs x) (p.words_le _) sub r b hr
  rw [p.jobs_headers] at run
  exact run

#print axioms run_visits
#print axioms Parent.jobs_visits
end
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
