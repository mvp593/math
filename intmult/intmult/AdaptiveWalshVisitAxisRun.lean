/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitTag

/-! A single nonterminal conversion block, including generation of the
ordered instruction forest and the actual open recursive execution. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeBatch FixedPoint
open WalshGeneratedPhysical
noncomputable section

abbrev AxisInput := (i : AxisRequest) × i.1.Bank

private theorem setup : ∃ d C : ℕ,
    let T (i : AxisInput) := C * (size (i.1.1.seed i.1.2.2)+1)^d
    BoundedTask T (fun i => T i + i.1.1.volume)
      (fun i => send (i.1.1.seed i.1.2.2,i.1.1.words i.2))
      (fun i => send ((i.1.1.axes i.1.2.1 i.1.2.2).map i.1.1.ins,i.1.1.words i.2)) := by
  obtain ⟨d,C,h⟩ := axisHeaders
  exact ⟨d,C,((h.on (fun i : AxisInput => i.1)).left (fun i => send (i.1.1.words i.2))).mono
    (fun _ => le_rfl) (fun i => Nat.add_le_add_left (i.1.1.words_le i.2) _)⟩

/-- The child hypothesis is only on actually reached operands, not arbitrary
banks. No caller-supplied axis forest, precomputed child wires or duplicates
of the parent row. -/
theorem runAxisBlock : ∃ d₀ C₀ K₀ d C K : ℕ, ∃ cmd : Cmd,
    ∀ (p : Parent) (src : CoreSource) (role : Fin (W p.k)) (prog : p.Programs) (x : p.Bank)
      (body : Cmd) (env : Env) (time space : Job → ℕ),
    let vs := p.axes src role
    let qs := p.jobs prog vs x
    let H := size (vs.map p.ins)
    let mint := C₀ * (size (p.seed role)+1)^d₀
    let pre := K₀ * (mint + p.volume + 1)
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b + space j) (space j)) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (p.seed role,p.words x)) r)
      (pile 0 (send (p.words (vs.foldl (p.advance prog) x))) r)
      (K₀*(mint+1) + ((qs.map (fun j => overhead d C K j + time j)).sum + 110*(H+1)) + 2)
      (b + max pre (dataSpace p.volume H (peak (dataPeak d C K space) qs)))
      (max (pre+1) (returnSpace H (peak (stackPeak d C K space) qs))) := by
  obtain ⟨d₀,C₀,init,K₀,hinit⟩ := setup
  obtain ⟨d,C,K,step,hstep⟩ := run_visits
  refine ⟨d₀,C₀,K₀,d,C,K,init.join step,?_⟩
  intro p src role prog x body env time space vs qs H mint pre child r b hr
  let a := dataSpace p.volume H (peak (dataPeak d C K space) qs)
  let z := returnSpace H (peak (stackPeak d C K space) qs)
  have start := hinit (⟨⟨p,src,role⟩,x⟩ : AxisInput) (body :: env) r b hr
  have run := hstep p prog vs x body env time space child r b hr
  exact (start.mono le_rfl (Nat.add_le_add_left (le_max_left pre a) b) le_rfl).join
    (run.mono le_rfl (Nat.add_le_add_left (le_max_right pre a) b) (le_max_right (pre+1) z))
    (le_max_left (pre+1) z)

/-- Exact chronological request tags of this command at any check degree. -/
theorem check_axis_trace (p : Parent) (src : CoreSource) (w : WalshFilmLabel p.k)
    (l : Fin (walshRepairChecks p.k)) (prog : p.Programs) (x : p.Bank) :
    let r := role w (l.castLE (Nat.div_le_self ..))
    (p.jobs prog (p.axes src r) x).map (fun j => (j.p.visit.2.1.val,j.p.visit.2.2.val)) =
      (List.finRange (A p.k)).map (fun a => (a.val, (label p.k w).val * walshShiftCount p.k + l.val)) := by
  intro r
  let f (s : Site) := (s.visit.2.1.val,s.visit.2.2.val)
  change List.map (f ∘ Job.p) _ = _
  rw [← List.map_map,p.jobs_visits]
  simp only [axes,List.map_map,Function.comp_def,f,site,r,role_val]
  rfl

#print axioms runAxisBlock
#print axioms check_axis_trace
end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
