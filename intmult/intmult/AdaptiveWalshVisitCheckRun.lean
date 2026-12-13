/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitCheckHeaders
import AdaptiveWalshVisitSerial

/-! Convert every check lane from compact geometry and a single reached bank.
The child obligations use the generated order; the rounded endpoint is
identified with the scheduled order, without permuting any axis steps. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space InterchangeBatch PhysicalWalshNode
open WalshGeneratedPhysical
open private degree from AdaptiveWalshScheduledChecks
noncomputable section

abbrev Factors := Tally × Tally × Header.Wire × Tally × Tally × Tally

def factors (p : Parent) : Factors :=
  (tally (A p.k),tally (W p.k),Header.wire (A p.k) p.s,roleInput p.k)

private def expandFactors (x : Factors) : CheckInput :=
  (x.1,x.2.1,x.2.2.1,emitRoles x.2.2.2)

private theorem expandFactors_poly : Poly expandFactors := by
  have e : Poly (fun x : Factors => x.2.2.2) := by fun_prop
  exact Easy.fst.poly.pair ((Easy.snd.poly.compose Easy.fst.poly).pair
    ((Easy.snd.poly.compose (Easy.snd.poly.compose Easy.fst.poly)).pair (e.compose emitRoles_poly)))

private def request (i : Parent × CoreSource) : CheckRequest :=
  ⟨i.1,i.2,(serial i.1.k).map (fun a => role a.1 (degree a.2))⟩

private theorem request_eq (i : Parent × CoreSource) :
    expandFactors i.1.factors = checkInputOf (request i) := by
  simp only [expandFactors,factors,emitRoles_eq,checkInputOf,request,List.map_map]; rfl

private theorem instructions_eq (i : Parent × CoreSource) :
    checkIns (request i) = (i.1.serialChecks i.2).map i.1.ins := by
  rw [serialChecks,List.map_flatMap]
  simp only [checkIns,axisReq,request,List.map_map,List.flatMap_def]
  rfl

theorem serialHeaders : ∃ d C : ℕ,
    let T (i : Parent × CoreSource) := C*(size i.1.factors+1)^d
    BoundedTask T T (fun i => send i.1.factors)
      (fun i => send ((i.1.serialChecks i.2).map i.1.ins)) := by
  let src (i : Parent × CoreSource) := i.1.factors
  have prep : Task.BT (size ∘ src) (send ∘ src) (fun i => send (checkInputOf (request i))) := by
    have h := expandFactors_poly.on (q := src) (Dom.base _)
    have e : (fun i => send (expandFactors (src i))) = (fun i => send (checkInputOf (request i))) :=
      funext (fun i => congrArg send (request_eq i))
    rw [e] at h
    exact h
  obtain ⟨d,C,h⟩ := checkHeaders_gen
  have gen : Task.BT (fun i => size (checkInputOf (request i)))
      (fun i => send (checkInputOf (request i))) (fun i => send (checkIns (request i))) :=
    ⟨_,⟨d,C,fun _ => le_rfl⟩,(h.on request).forget⟩
  obtain ⟨t,ht,r⟩ := prep.compose (gen.mono (prep.length (Dom.base _)))
  obtain ⟨d',C',b⟩ := (Dom.base (size ∘ src)).add ht
  have a := (BoundedTask.of_time r).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun i => congrArg send (instructions_eq i))
  exact ⟨d',C',a.mono (fun i => (Nat.le_add_left ..).trans (b i)) b⟩

private abbrev Live := (i : Parent × CoreSource) × i.1.Bank

private theorem prepare : ∃ d C : ℕ,
    let T (i : Live) := C * (size i.1.1.factors+1)^d
    BoundedTask T (fun i => T i + i.1.1.volume)
      (fun i => send (i.1.1.factors,i.1.1.words i.2))
      (fun i => send ((i.1.1.serialChecks i.1.2).map i.1.1.ins,i.1.1.words i.2)) := by
  obtain ⟨d,C,h⟩ := serialHeaders
  exact ⟨d,C,((h.on (fun i : Live => i.1)).left (fun i => send (i.1.1.words i.2))).mono
    (fun _ => le_rfl) (fun i => Nat.add_le_add_left (i.1.1.words_le i.2) _)⟩

theorem runChecks : ∃ d₀ C₀ K₀ d C K : ℕ, ∃ cmd : Cmd,
    ∀ (p : Parent) (src : CoreSource) (prog : p.Programs) (x : p.Bank)
      (body : Cmd) (env : Env) (time space : Job → ℕ),
    let vs := p.serialChecks src
    let qs := p.jobs prog vs x
    let H := size (vs.map p.ins)
    let mint := C₀ * (size p.factors+1)^d₀
    let pre := K₀ * (mint + p.volume + 1)
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b + space j) (space j)) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (p.factors,p.words x)) r)
      (pile 0 (send (p.words ((checkBlock src p.k).foldl (p.advance prog) x))) r)
      (K₀*(mint+1) + ((qs.map (fun j => overhead d C K j + time j)).sum + 110*(H+1)) + 2)
      (b + max pre (dataSpace p.volume H (peak (dataPeak d C K space) qs)))
      (max (pre+1) (returnSpace H (peak (stackPeak d C K space) qs))) := by
  obtain ⟨d₀,C₀,init,K₀,hinit⟩ := prepare
  obtain ⟨d,C,K,step,hstep⟩ := run_visits
  refine ⟨d₀,C₀,K₀,d,C,K,init.join step,?_⟩
  intro p src prog x body env time space vs qs H mint pre child r b hr
  let a := dataSpace p.volume H (peak (dataPeak d C K space) qs)
  let z := returnSpace H (peak (stackPeak d C K space) qs)
  have start := hinit (⟨(p,src),x⟩ : Live) (body :: env) r b hr
  have run := hstep p prog vs x body env time space child r b hr
  rw [← p.serialChecks_rounded prog src x]
  exact (start.mono le_rfl (Nat.add_le_add_left (le_max_left pre a) b) le_rfl).join
    (run.mono le_rfl (Nat.add_le_add_left (le_max_right pre a) b) (le_max_right (pre+1) z))
    (le_max_left (pre+1) z)

#print axioms serialHeaders
#print axioms runChecks
end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
