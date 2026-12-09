/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.WidthRectangleSetup

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Word ceiling of the physical width-only preparation -/
namespace AdaptiveDFT.WidthRectangleSetupCap
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset Filter
open WidthSetupArithmetic
open LinearMiddleWidthPlanRAM (m b L f W t d volume)
open WidthRectangleCacheRAM (alpha colorBits)
open WidthSetupCacheBounds (base sizes physical)
noncomputable section
set_option maxHeartbeats 2000000

private theorem digits (k : ℕ) (hf : 0 < f k) :
    let n := L k*alpha k+1
    let V := volume k
    let N := base k
    Linear N V (2^n) 0 ∧ Linear N V (2^(n+1)) 0 ∧
      Linear N V (2^(n+1)*2^(n+1)) 0 ∧ Linear N V (2^(m k+n+1)) 0 ∧
      Linear N V (ChargedFrameDirectoryRAM.base (L k) (alpha k) (m k)) 0 ∧
      Linear N V (2^(L k*alpha k+2)) 0 := by
  intro n V N
  let H := m k+n
  have hm := WidthRectangleCacheRAM.queries_pos k
  have hH : H=m k+d k-1 := by dsimp only [H,n]; rw [WidthRectangleCacheRAM.dim]; omega
  have hV : V=2^(f k*(2*H)) := by rw [hH]; rfl
  have hG : 2*H ≤ f k*(2*H) := Nat.le_mul_of_pos_left _ hf
  have powBound (a : ℕ) (h : a ≤ 2*H) : Linear N V (2^a) 0 := by
    unfold Linear
    rw [pow_zero,one_mul,hV]
    exact Nat.pow_le_pow_right (by decide) (h.trans hG)
  have hsq : 2^(n+1)*2^(n+1)=2^((n+1)+(n+1)) := (pow_add ..).symm
  rw [hsq]
  dsimp only [ChargedFrameDirectoryRAM.base]
  refine ⟨powBound _ ?_,powBound _ ?_,powBound _ ?_,powBound _ ?_,powBound _ ?_,powBound _ ?_⟩ <;>
    dsimp only [H,n] <;> omega

private theorem charged (k : ℕ) (hf : 0 < f k) :
    Linear (base k) (volume k) (ChargedPlanBankRAM.cap (L k) (alpha k) (m k) (f k)) 400 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,_,hmask,_,_,_,hqW,_,_,_,_,_⟩ := sizes k 0 (Nat.zero_le _)
  obtain ⟨hc,hc',hcore,haux,hlift,hr,hr'⟩ := physical k hf
  obtain ⟨hD,hD',hSq,hMH,hBase,hDim⟩ := digits k hf
  simp only [ChargedPlanBankRAM.cap,LinearChargedDescriptorsRAM.cap,ChargedPreparedPlanRAM.prepareCap,
    Tape.len_tab,ChargedFrameDirectoryRAM.Cap,ChargedFrameWordsRAM.cap,ChargedFrameBanksRAM.CoreCap,
    LinearAuxiliaryEndpointRAM.Cap,ChargedFrameMasksRAM.Cap,ChargedFrameMasksRAM.d,
    AdaptiveLabelFrames.Preparation.wordBound,ChargedPreparedPlanRAM.half,pow_one]
  setup_poly

private theorem free_row (k s : ℕ) (hf : 0 < f k) (hs : s ≤ L k) :
    Linear (base k) (volume k) (FreePlanBankRAM.rowCap (L k) (alpha k) (colorBits k) (m k) (f k) s) 500 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,hs',hmask,hcomb,hpow,hq,hqW,hcoset,hkey,hother,hout,htu⟩ := sizes k s hs
  obtain ⟨hc,hc',hcore,haux,hlift,hr,hr'⟩ := physical k hf
  obtain ⟨hD,hD',hSq,hMH,hBase,hDim⟩ := digits k hf
  have he := WidthRectangleCacheRAM.alphabet k
  have hLabel : (2^(colorBits k+1))^(L k) ≤ base k := he ▸ hqW
  have hKey : (2^(colorBits k+1))^s ≤ base k := he ▸ hkey
  simp only [FreePlanBankRAM.rowCap,LinearFreeChartSetupRAM.fullCap,LinearFreeMembersRAM.cap,
    LinearFreeChartSetupRAM.cap,LinearFreeChartSetupRAM.geometryCap,LinearFreeCosetWordsRAM.cap,LinearCosetDifferenceRAM.Cap,
    LinearFreeEndpointBanksRAM.fullCap,LinearAuxiliaryChartCompilerRAM.CompleteCap,LinearAuxiliaryChartCompilerRAM.Cap,
    LinearAuxiliaryNativeRAM.Cap,LinearAuxiliaryCanonicalRAM.ReadCap,LinearAuxiliaryEndpointRAM.Cap,
    LinearFreeEndpointBanksRAM.Endpoint.routeCap,AdaptiveLabelFrames.Preparation.wordBound,
    LinearAuxiliaryNativeRAM.width,FreeRectangleCacheRAM.emitCap]
  setup_poly

private theorem layer (k s : ℕ) (hs : s ≤ L k) :
    Small (base k) (LinearFreeDescriptorsRAM.layerCap (L k) (colorBits k) s) 250 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,hs',hmask,hcomb,hpow,hq,hqW,hcoset,hkey,hother,hout,htu⟩ := sizes k s hs
  have hd := WidthSetupCacheBounds.descriptor k s hs
  have hround : Small (base k) (AdaptiveLinearCondition.roundBudget (colorBits k+1) s) 8 := by
    unfold AdaptiveLinearCondition.roundBudget
    setup_poly
  have hEnvelope : Small (base k) (LinearCoverPlanRAM.sizeEnvelope s (colorBits k+1)) 30 := by
    unfold LinearCoverPlanRAM.sizeEnvelope
    setup_poly
  have hplan : Small (base k) (LinearCoverPlanRAM.peak s (colorBits k+1)) 65 :=
    (LinearCoverPlanRAM.polynomial_budget s (colorBits k+1)).2.trans (show Small _ _ 65 by setup_poly)
  simp only [LinearFreeDescriptorsRAM.layerCap,LinearCoverLiveSpectrumRAM.allCap,LinearCoverLiveSpectrumRAM.Cap,
    LinearCosetDifferenceRAM.Cap,LinearCoverSpectrumRAM.setupCap,LinearFreeDescriptorsRAM.cap,LinearFreeDescriptorsRAM.fixedBits]
  setup_poly

private theorem cache_cap (k : ℕ) (hf : 0 < f k) :
    Linear (base k) (volume k) (WidthRectangleCacheRAM.cap k) 2200 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,_,hmask,_,_,hq,hqW,_,_,_,_,_⟩ := sizes k 0 (Nat.zero_le _)
  have hbits := (RectangleOrdinaryLedger.cover_setup_budget k 0 (Nat.zero_le _)).1
  change 0 < b k at hbits
  have hb' : b k ≤ colorBits k+1 := by unfold colorBits; omega
  have hbb : b k ≤ base k := hb'.trans ((Nat.lt_two_pow_self (n:=colorBits k+1)).le.trans hq)
  have hqq : LinearMiddleWidthPlanRAM.q k ≤ base k := by
    change 2^(b k) ≤ base k
    exact (Nat.pow_le_pow_right (by decide) hb').trans hq
  have hC := charged k hf
  let T := LinearFreeDescriptorsRAM.oddCount (L k)
  have hT : Small (base k) T 3 := by dsimp only [T,LinearFreeDescriptorsRAM.oddCount]; setup_poly
  have hLayer : Small (base k) (∑ i ∈ range T, LinearFreeDescriptorsRAM.layerCap (L k) (colorBits k) (2*i+1)) (3+250) := by
    apply small_sum hT
    exact fun i hi => layer k _ (by dsimp only [T,LinearFreeDescriptorsRAM.oddCount] at hi; omega)
  let g s := FreePlanBankRAM.rowCap (L k) (alpha k) (colorBits k) (m k) (f k) s+
    FreePlanBankRAM.rowCount (L k) (colorBits k) s
  have hSum : Linear (base k) (volume k) (∑ i ∈ range T,g (2*i+1)) (3+530) := by
    apply linear_sum hT
    intro i hi
    have hs : 2*i+1 ≤ L k := by dsimp only [T,LinearFreeDescriptorsRAM.oddCount] at hi; omega
    have hr := free_row k (2*i+1) hf hs
    have hd := WidthSetupCacheBounds.descriptor k (2*i+1) hs
    dsimp only [g,FreePlanBankRAM.rowCount]
    rw [LinearFreeDescriptorsRAM.layer_len]
    setup_poly
  have htotal : Small (base k) (LinearFreeDescriptorsRAM.totalCap (L k) (colorBits k)) 280 := by
    unfold LinearFreeDescriptorsRAM.totalCap
    setup_poly
  have hfree : Linear (base k) (volume k) (FreePlanBankRAM.cap (L k) (alpha k) (colorBits k) (m k) (f k)) 850 := by
    change Linear _ _ (LinearFreeDescriptorsRAM.totalCap (L k) (colorBits k)+L k+10+∑ i ∈ range T,g (2*i+1)) 850
    setup_poly
  unfold WidthRectangleCacheRAM.cap
  rw [WidthRectangleCacheRAM.dim]
  setup_poly

private theorem local_cap (k i j : ℕ) (hf : 0 < f k) :
    Small (base k) (WidthRectanglePlansRAM.localCap k i j) 300 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,_,hmask,_,_,_,hqW,_,_,_,_,_⟩ := sizes k 0 (Nat.zero_le _)
  let P := WidthRectangleOrdinary.fragments k i j
  let F := WidthRectangleCacheRAM.free k
  have h := WidthRectangleSetup.plan_size k i j hf
  change Small (base k) ((PreparedBoundaryAssemblyRAM.records P).len+P.len) 40 at h
  have hR : Small (base k) (PreparedBoundaryAssemblyRAM.records P).len 40 := (Nat.le_add_right ..).trans h
  have hP : Small (base k) P.len 40 := (Nat.le_add_left ..).trans h
  have hlen : P.len=ChargedPlanFragmentsRAM.count (L k) (alpha k)+FreePlanFragmentsRAM.count F := by
    change (ChargedPlanFragmentsRAM.output _ _ _ _ _ _ _ _).len+(FreePlanFragmentsRAM.output F _ _ _).len=_
    rw [ChargedPlanFragmentsRAM.output_len,FreePlanFragmentsRAM.output_len]
  have hC : Small (base k) (ChargedPlanFragmentsRAM.count (L k) (alpha k)) 40 :=
    (Nat.le_add_right ..).trans (hlen ▸ hP)
  have hF : Small (base k) (FreePlanFragmentsRAM.count F) 40 :=
    (Nat.le_add_left ..).trans (hlen ▸ hP)
  have hFL : Small (base k) F.len 3 := by change Small _ ((L k+1)/2) 3; setup_poly
  change Small _ (max (ChargedPlanFragmentsRAM.cap (L k) (alpha k) (m k) (f k))
    (max (FreePlanFragmentsRAM.cap F (m k)) (GradeBoundaryPlanRAM.assemblyCap (W k) P))) _
  simp only [ChargedPlanFragmentsRAM.cap,ChargedPreparedPlanRAM.emitCap,ChargedPreparedPlanRAM.half,
    FreePlanFragmentsRAM.cap,GradeBoundaryPlanRAM.assemblyCap]
  setup_poly

theorem plan_cap (k : ℕ) (hf : 0 < f k) :
    WidthRectanglePlansRAM.cap k ≤ (base k)^2700*volume k+2^(LinearMiddleTraversalSetupRAM.bits k) := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,_,hmask,_,_,_,hqW,_,_,_,_,_⟩ := sizes k 0 (Nat.zero_le _)
  have hc := cache_cap k hf
  have hT : t k ≤ base k := by have := LinearMiddleWidthPlanRAM.twice_t k; omega
  have ht : Small (base k) (t k+1) 3 := by setup_poly
  have hB : Small (base k) (WidthRectanglePlansRAM.boundaries k (WidthRectanglePlansRAM.localCap k)) (3+(3+300)) := by
    apply small_sum ht
    intro i _
    apply small_sum ht
    intro j _
    split
    · exact local_cap k i j hf
    · exact Nat.zero_le _
  have h : Linear (base k) (volume k) (WidthRectangleCacheRAM.cap k+
      WidthRectanglePlansRAM.boundaries k (WidthRectanglePlansRAM.localCap k)+W k+volume k+m k+6*(t k+1)+40) 2700 := by setup_poly
  unfold WidthRectanglePlansRAM.cap
  unfold WidthSetupArithmetic.Linear at h
  omega

def cap (k : ℕ) := max (LinearMiddleTraversalSetupRAM.cap k) (WidthRectanglePlansRAM.cap k)
def degree := max LinearMiddleWidthPlanRAM.wordDegree 3

set_option exponentiation.threshold 2700 in
theorem eventually_cap : ∀ᶠ k : ℕ in atTop, cap k ≤ (2^k+2)^degree := by
  filter_upwards [eventually_ge_atTop 10800,WidthSetupAbsorption.polynomial_volume (20*2700)] with k hk hV
  have hf := ((LinearMiddleWidthPlanRAM.active_iff k).mp (LinearMiddleWidthPlanRAM.active_large hk)).2
  have h0 := plan_cap k hf
  have hB := WidthSetupCacheBounds.base_bound k (by omega)
  have h := (Nat.mul_le_mul_right (volume k) (Nat.pow_le_pow_left hB 2700))
  rw [←pow_mul] at h
  have h' := h.trans hV
  have hbits := LinearMiddleTraversalSetupRAM.grade_bits_fit (k:=k) (by omega)
  have hb := Nat.pow_le_pow_right (by decide : 0<2) (show LinearMiddleTraversalSetupRAM.bits k ≤ k by omega)
  have hw := LinearMiddleTraversalSetupRAM.words_linear hk
  let N := 2^k
  have hN : 4 ≤ N := by exact Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (show 2 ≤ k by omega)
  have hs : 14*N+25 ≤ (N+2)^3 := by nlinarith only [Nat.mul_le_mul_left N hN, Nat.mul_le_mul_left (N*N) hN,hN]
  have hd : (N+2)^3 ≤ (N+2)^degree := Nat.pow_le_pow_right (by omega) (le_max_right ..)
  have hword : (N+2)^LinearMiddleWidthPlanRAM.wordDegree ≤ (N+2)^degree := Nat.pow_le_pow_right (by omega) (le_max_left ..)
  apply max_le
  · apply max_le hword
    exact hw.trans (hs.trans hd)
  · apply le_trans _ (hs.trans hd)
    change _ ≤ 14*(2^k)+25
    omega

/-- Execute the closed width planner with both asymptotic resource limits and the exact emitted table. -/
theorem eventually_prepare :
    ∀ᶠ k : ℕ in atTop, (run WidthRectanglePlansRAM.prepare k).OK
      (LinearMiddleTraversalSetupRAM.header k,WidthRectanglePlansRAM.plans k,LinearMiddleTraversalSetupRAM.params k)
      (20000*2^k) ((2^k+2)^degree) := by
  filter_upwards [WidthRectangleSetup.prepare_linear,eventually_cap] with k hw hc
  exact (WidthRectanglePlansRAM.prepare_ok k).mono hw hc

end
end AdaptiveDFT.WidthRectangleSetupCap
#print axioms AdaptiveDFT.WidthRectangleSetupCap.eventually_prepare
#print axioms AdaptiveDFT.WidthRectangleSetupCap.eventually_cap
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
