/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshAstraPredictPort
import AdaptiveWalshVisitLocalBudget

/-! A uniform stage, indexed by an arbitrary runtime block pin. It does not
assume the entire predictor is one consecutive list of child visits.
It can be called on one spine, common pass or side of a rectangle to
allow interleaved ordinary computation before and after. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Port
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open OAI.Computability.IntegerMultiplication Code Strip
open WalshGeneratedPhysical VisitSplice LevelRecursion Filter
open AdaptiveWalshVisitOverhead AdaptiveWalshVisitSpace AdaptiveWalshVisitLocalBudget
noncomputable section
set_option maxHeartbeats 1200000

private theorem absorb {v n m t u a : ℕ} (pos : 1 ≤ v) (hm : m ≤ v)
    (hb : u ≤ n*((6*a+330)*(4*v))+220) :
    t*(m+1) + u + 2 ≤ (3*t + 24*a + 1600)*(n+1)*v := by
  have h := Nat.mul_le_mul_left t (show m+1 ≤ 2*v by omega)
  have e := Nat.mul_le_mul_right (t*v) (show 1 ≤ n+1 by omega)
  ring_nf at h hb e ⊢
  omega

variable {I X : Type} [Codec X]

abbrev Live (par : I → Parent) := (i : I) × (par i).Bank

theorem stage (par : I → Parent) (pin : I → X) (vis : (i : I) → List (CoreVisit (par i).k))
    (len : ∀ i, (vis i).length ≤ (par i).trace.length)
    (headers : ∃ d C : ℕ,
      let t (i : I) := C * ((par i).k + 1)^d
      BoundedTask t t (fun i => send (pin i))
        (fun i => send ((vis i).map (par i).ins))) :
    ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (i : I), let p := par i
    p.k = k → p.s.w = componentBits p.k →
    2^(p.k/2) ≤ count (A p.k) p.s → count (A p.k) p.s ≤ 2^(2*p.k) →
    ∀ (prog : p.Programs) (x : p.Bank) (body : Cmd) (env : Env)
      (time : Job → ℕ) (S : ℕ),
    let vs := vis i
    let qs := p.jobs prog vs x
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (pin i,p.words x)) r)
      (pile 0 (send (p.words (vs.foldl (p.advance prog) x))) r)
      (K*(vs.length+1)*p.volume + (qs.map time).sum)
      (b + (S + K*p.volume)) (S + K*p.volume) := by
  obtain ⟨d₀,C₀,init⟩ := headers
  let T (i : Live par) := C₀*((par i.1).k+1)^d₀
  have a : BoundedTask T (fun i => T i + (par i.1).volume)
      (fun i => send (pin i.1,(par i.1).words i.2))
      (fun i => send ((vis i.1).map (par i.1).ins,(par i.1).words i.2)) :=
    ((init.on (fun i : Live par => i.1)).left (fun i => send ((par i.1).words i.2))).mono
      (fun _ => le_rfl) (fun i => Nat.add_le_add_left ((par i.1).words_le i.2) _)
  obtain ⟨pre,L,start⟩ := a
  obtain ⟨d,C,B,step,exec⟩ := run_visits
  let K := 3*L+24*B+1600
  refine ⟨pre.join step,K,?_⟩
  filter_upwards [eventually_local_budget d C,eventually_poly_compactBound_le_pow_half C₀ d₀]
    with k budget fund i p hk hw hlo hhi prog x body env time S vs qs child r b hr
  subst k
  obtain ⟨price,head⟩ := budget p rfl hw hlo hhi vs (len i)
  let m := C₀*(p.k+1)^d₀
  have vm : m ≤ p.volume := by
    have h : m ≤ count (A p.k) p.s := by
      apply le_trans _ (fund.trans hlo)
      apply Nat.mul_le_mul_left
      exact Nat.pow_le_pow_left (by unfold compactBound; omega) _
    exact h.trans ((Nat.le_mul_of_pos_right _ (show 0 < 384*p.k+24 by omega)).trans (Nat.le_succ _))
  have hv := volume_pos p
  have hpre : L*(m+p.volume+1)+1 ≤ S+K*p.volume := by
    have h := Nat.mul_le_mul_left L (show m+p.volume+1 ≤ 3*p.volume by omega)
    unfold K; ring_nf at h ⊢; omega
  have hpost : S+spaceCoeff B*p.volume ≤ S+K*p.volume :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold spaceCoeff K; omega)) _
  have a := start (⟨i,x⟩ : Live par) (body :: env) r b hr
  have z := exec p prog vs x body env time (fun _ => S) child r b hr
  have data := (dataSpace_le (K := B) p prog vs x (fun _ => S) S hw hhi price head
    (fun _ _ => le_rfl)).trans hpost
  have ret := (returnSpace_le (K := B) p prog vs x (fun _ => S) S hw hhi price head
    (fun _ _ => le_rfl)).trans hpost
  have joined := (a.mono le_rfl (Nat.add_le_add_left (Nat.le_of_succ_le hpre) b) le_rfl).join
    (z.mono le_rfl (Nat.add_le_add_left data b) ret) hpre
  refine joined.mono ?_ le_rfl le_rfl
  change L*(m+1) + ((qs.map (fun j => overhead d C B j + time j)).sum + 110*(size (vs.map p.ins)+1)) + 2 ≤ _
  have hb := overhead_plus_header_le (d := d) (C := C) (K := B) p prog vs x hw hhi
  have hc := absorb (t := L) hv vm (hb.trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left vs.length (Nat.mul_le_mul_left (6*B+330) price)) 220))
  rw [List.sum_map_add]
  change L*(m+1) + (((qs.map (fun j => overhead d C B j)).sum + (qs.map time).sum) +
    110*(size (vs.map p.ins)+1)) + 2 ≤ _
  unfold K qs
  omega

#print axioms stage
end
end AdaptiveTape.SharedExecution.AstraPredict.Port
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
