/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraWeightedRun
import AdaptiveWalshAstraPredictPath

/-! Compilation into the actual grouped `Route.Pipe`. The time here is
charged against the two serial check lists, NOT the whole `p.trace`.
`Port.Permit` is needed only on their live rounded operands. -/
namespace AdaptiveTape.SharedExecution.AstraWeighted
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot PhysicalWalshNode Space FixedPoint
open VisitSplice WalshGeneratedPhysical Filter AstraPredict
open AstraPredict.Route (Pipe Light Good Runs request row_light request_light wire_light)
noncomputable section
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {I : Type} (P : I → Parent)

theorem serial_pipe (src : CoreSource) (g : (i : I) → (P i).Programs) (x : (i : I) → (P i).Bank) :
    Pipe P (fun i => single (x i)) (fun i => (P i).words (converted (g i) src (x i)))
      (fun i => (P i).jobs (g i) ((P i).serialChecks src) (x i)) := by
  obtain ⟨cmd,K,h⟩ := Parent.conversion
  refine ⟨cmd,K,?_⟩
  filter_upwards [h] with k run i hi body env time S child r b hr
  have go := run (P i) hi.eq hi.width hi.low hi.high src (g i) (x i) body env (time ∘ reached) S child r b hr
  rw [jobs_length]; exact go

abbrev Duo := PacketIn × PacketIn
abbrev Twins := Marks × Marks
abbrev Prepared := Duo × Header.Wire
variable {p : Parent}

abbrev duo (u v : p.Bank) : Duo := (single u,single v)
abbrev twins (u v : p.Bank) : Twins := (p.words u,p.words v)
abbrev packTwo (u v : p.Bank) : Prepared := (duo u v,wire p)

def serialJobs (a b : CoreSource) (g h : p.Programs) (u v : p.Bank) :=
  p.jobs g (p.serialChecks a) u ++ p.jobs h (p.serialChecks b) v

theorem duo_pipe (a b : CoreSource) (g h : (i : I) → (P i).Programs) (u v : (i : I) → (P i).Bank) :
    Pipe P (fun i => duo (u i) (v i))
      (fun i => twins (converted (g i) a (u i)) (converted (h i) b (v i)))
      (fun i => serialJobs a b (g i) (h i) (u i) (v i)) := by
  have lv : Light P (fun i => single (v i)) := request_light P v
  have lu := row_light P (fun i => converted (g i) a (u i))
  have lw := row_light P (fun i => converted (h i) b (v i))
  have first := ((serial_pipe P a g u).keep lv).after (Route.Pipe.easy (lu.pair lv) Easy.exchange)
  have last := ((serial_pipe P b h v).keep lu).after (Route.Pipe.easy (lw.pair lu) Easy.exchange)
  exact first.join last

theorem dual_pipe (a b : CoreSource) (g h : (i : I) → (P i).Programs) (u v : (i : I) → (P i).Bank) :
    Pipe P (fun i => packTwo (u i) (v i))
      (fun i => post (converted (g i) a (u i)) (converted (h i) b (v i)))
      (fun i => serialJobs a b (g i) (h i) (u i) (v i)) :=
  (duo_pipe P a b g h u v).keep (wire_light P)

/-- A purely local stage paid against the number of check jobs. `budget`
is a list of jobs only to measure its length: no permit, jump, or child
clock is available to the stage. -/
def Local {X Y : Type} [Codec X] [Codec Y] (P : I → Parent)
    (x : I → X) (y : I → Y) (budget : I → List Job) :=
  ∃ cmd : Cmd, ∃ B : ℕ, ∀ᶠ k : ℕ in atTop, ∀ i, Good (P i) k → ∀ env,
    Executes env cmd (send (x i)) (send (y i))
      (B*((budget i).length+1)*(P i).volume) (B*(P i).volume)

variable {P} {X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
    {x : I → X} {y : I → Y} {z : I → Z} {qs : I → List Job}

theorem Local.before (h : Local P x y qs) (f : Pipe P y z qs) : Pipe P x z qs := by
  obtain ⟨a,C,pre⟩ := h
  obtain ⟨b,D,go⟩ := f
  refine ⟨a.join b,C+D+2,?_⟩
  filter_upwards [pre,go] with k u v i hi body env time S child
  have c : Executes (body :: env) b (send (y i)) (send (z i))
      (D*((qs i).length+1)*(P i).volume + ((qs i).map (time ∘ reached)).sum)
      (S+D*(P i).volume) := v i hi body env time S child
  have hv := AdaptiveWalshVisitSpace.volume_pos (P i)
  refine ((u i hi _).seq c).mono ?_ ?_
  · ring_nf; omega
  · simp only [Nat.add_mul]; omega

theorem Local.after (h : Local P y z qs) (f : Pipe P x y qs) : Pipe P x z qs := by
  obtain ⟨a,C,pre⟩ := f
  obtain ⟨b,D,go⟩ := h
  refine ⟨a.join b,C+D+2,?_⟩
  filter_upwards [pre,go] with k u v i hi body env time S child
  have c : Executes (body :: env) a (send (x i)) (send (y i))
      (C*((qs i).length+1)*(P i).volume + ((qs i).map (time ∘ reached)).sum)
      (S+C*(P i).volume) := u i hi body env time S child
  have hv := AdaptiveWalshVisitSpace.volume_pos (P i)
  refine (c.seq (v i hi _)).mono ?_ ?_
  · ring_nf; omega
  · simp only [Nat.add_mul]; omega

theorem Local.seq (h : Local P x y qs) (f : Local P y z qs) : Local P x z qs := by
  obtain ⟨a,C,pre⟩ := h; obtain ⟨b,D,go⟩ := f
  refine ⟨a.join b,C+D+2,?_⟩
  filter_upwards [pre,go] with k u v i hi env
  have hv := AdaptiveWalshVisitSpace.volume_pos (P i)
  refine ((u i hi env).seq (v i hi env)).mono ?_ ?_
  · ring_nf; omega
  · simp only [Nat.add_mul]; omega

#print axioms dual_pipe
#print axioms Local.before
#print axioms Local.after
#print axioms Local.seq
end
end AdaptiveTape.SharedExecution.AstraWeighted
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
