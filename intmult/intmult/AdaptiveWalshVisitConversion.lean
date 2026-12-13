/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitLocalBudget
import AdaptiveWalshVisitWireMint
import AdaptiveWalshVisitSegment

/-! One uniform command for an entire conversion at any nonterminal shape.
Only the physical wire and the reached bank are inputs. The trajectory
uses the exact child programs and the time sums only actual occurrences. -/
namespace AdaptiveTape.SharedExecution.VisitSplice.Parent
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical Filter AdaptiveWalshVisitOverhead AdaptiveWalshVisitSpace
open AdaptiveWalshVisitLocalBudget
noncomputable section

private abbrev LiveWire := (i : MintIdx × CoreSource) × i.1.val.Bank
private theorem startWire : ∃ d C : ℕ,
    let T (i : LiveWire) := C*(compactBound i.1.1.val.k+1)^d
    BoundedTask T (fun i => T i + i.1.1.val.volume)
      (fun i => send (Header.wire (A i.1.1.val.k) i.1.1.val.s,i.1.1.val.words i.2))
      (fun i => send ((i.1.1.val.serialChecks i.1.2).map i.1.1.val.ins,i.1.1.val.words i.2)) := by
  obtain ⟨d,C,h⟩ := wireMint_serialInstructions
  exact ⟨d,C,((h.on (fun i : LiveWire => i.1)).left (fun i => send (i.1.1.val.words i.2))).mono
    (fun _ => le_rfl) (fun i => Nat.add_le_add_left (i.1.1.val.words_le i.2) _)⟩

theorem serial_length_le (p : Parent) (src : CoreSource) : (p.serialChecks src).length ≤ p.trace.length := by
  have eq (a : CoreSource) : (p.serialChecks a).length = (serial p.k).length * A p.k := by
    simp [serialChecks,List.length_flatMap,axes,List.map_const']
  simp only [eq,trace,List.length_append]; omega

private theorem absorb {v n m t u a : ℕ} (pos : 1 ≤ v) (hm : m ≤ v)
    (hb : u ≤ n*((6*a+330)*(4*v))+220) :
    t*(m+1) + u + 2 ≤ (3*t + 24*a + 1600)*(n+1)*v := by
  have h := Nat.mul_le_mul_left t (show m+1 ≤ 2*v by omega)
  have e := Nat.mul_le_mul_right (t*v) (show 1 ≤ n+1 by omega)
  ring_nf at h hb e ⊢
  omega

/-- `S` is the maximum available child arena. It enters exactly once in
both peak bounds. There is no program table or list of instructions on input. -/
theorem conversion : ∃ cmd : Cmd, ∃ K : ℕ, ∀ᶠ k : ℕ in atTop,
    ∀ (p : Parent), p.k = k → p.s.w = componentBits p.k →
    2^(p.k/2) ≤ count (A p.k) p.s → count (A p.k) p.s ≤ 2^(2*p.k) →
    ∀ (src : CoreSource) (prog : p.Programs) (x : p.Bank) (body : Cmd) (env : Env)
      (time : Job → ℕ) (S : ℕ),
    let vs := p.serialChecks src
    let qs := p.jobs prog vs x
    (∀ j ∈ qs, ∀ r b, DeckCap b r → BoundedFits (body :: env) body
      (pile 0 j.query r) (pile 0 j.reply r) (time j) (b+S) S) →
    ∀ r b, DeckCap b r → BoundedFits (body :: env) cmd
      (pile 0 (send (Header.wire (A p.k) p.s,p.words x)) r)
      (pile 0 (send (p.words (vs.foldl (p.advance prog) x))) r)
      (K*(vs.length+1)*p.volume + (qs.map time).sum)
      (b + (S + K*p.volume)) (S + K*p.volume) := by
  obtain ⟨d₀,C₀,pre,L,start⟩ := startWire
  obtain ⟨d,C,B,step,exec⟩ := run_visits
  let K := 3*L+24*B+1600
  refine ⟨pre.join step,K,?_⟩
  filter_upwards [eventually_local_budget d C,eventually_poly_compactBound_le_pow_half C₀ d₀]
    with k budget fund p hk hw hlo hhi src prog x body env time S vs qs child r b hr
  subst k
  obtain ⟨price,head⟩ := budget p rfl hw hlo hhi vs (p.serial_length_le src)
  let m := C₀*(compactBound p.k+1)^d₀
  have vm : m ≤ p.volume := by
    have h : m ≤ count (A p.k) p.s := fund.trans hlo
    exact h.trans ((Nat.le_mul_of_pos_right _ (show 0 < 384*p.k+24 by omega)).trans (Nat.le_succ _))
  have hv := volume_pos p
  have hpre : L*(m+p.volume+1)+1 ≤ S+K*p.volume := by
    have h := Nat.mul_le_mul_left L (show m+p.volume+1 ≤ 3*p.volume by omega)
    unfold K; ring_nf at h ⊢; omega
  have hpost : S+spaceCoeff B*p.volume ≤ S+K*p.volume :=
    Nat.add_le_add_left (Nat.mul_le_mul_right _ (by unfold spaceCoeff K; omega)) _
  have a := start (⟨(⟨p,hw,hhi⟩,src),x⟩ : LiveWire) (body :: env) r b hr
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

#print axioms conversion
end
end AdaptiveTape.SharedExecution.VisitSplice.Parent
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
