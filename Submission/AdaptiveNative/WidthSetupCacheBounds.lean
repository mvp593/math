/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.AdaptiveNative.WidthSetupArithmetic
import Submission.AdaptiveNative.WidthSetupAbsorption

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Size and work bounds for rectangle caches generated from the scheduled width -/
namespace AdaptiveDFT.WidthSetupCacheBounds
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open WidthSetupArithmetic
open LinearMiddleWidthPlanRAM (m b L f W t d volume)
open WidthRectangleCacheRAM (alpha colorBits)
noncomputable section
set_option maxHeartbeats 1800000

def base (k : ℕ) := 10000+k+W k+m k

theorem base_bound (k : ℕ) (hk : 10000 ≤ k) : base k ≤ (k+2)^20 := by
  let N := k+2
  have hN : 2 ≤ N := by omega
  have hC : 10000 ≤ N := by omega
  have hm := AdaptiveWalshRecurrence.linearQueryCount_le k
  change m k ≤ k+3 at hm
  have hK : k ≤ N := by omega
  have hm' : Small N (m k) 2 := by unfold WidthSetupArithmetic.Small; dsimp only [N]; nlinarith
  have hW := AdaptiveWalshRecurrence.linearLabelCount_le (m k) (by have : 3 ≤ m k := le_max_left _ _; omega)
  change (2^b k)^(L k) ≤ 8*(m k)^3 at hW
  rw [←pow_mul,Nat.mul_comm] at hW
  change W k ≤ 8*(m k)^3 at hW
  have hw' : Small N (W k) 7 := hW.trans (show Small N (8*(m k)^3) 7 by setup_poly)
  change Small N (10000+k+W k+m k) 20
  setup_poly

structure Sizes (k s : ℕ) : Prop where
  two : 2 ≤ base k
  big : 10000 ≤ base k
  vol : 0 < volume k
  labels : W k ≤ base k
  queries : m k ≤ base k
  columns : f k ≤ base k
  coords : L k ≤ base k
  letters : alpha k ≤ base k
  wordBits : colorBits k ≤ base k
  size : s ≤ base k
  masks : 2^L k ≤ base k
  subsets : (L k).choose s ≤ base k
  submasks : 2^s ≤ base k
  alphabet : 2^(colorBits k+1) ≤ base k
  labelPow : (alpha k+2)^(L k) ≤ base k
  freePow : 2^(s*colorBits k) ≤ base k
  fixedPow : (alpha k+2)^s ≤ base k
  otherPow : (alpha k+2)^(L k-s) ≤ base k
  outside : LinearFreeDescriptorsRAM.outside (L k) (colorBits k) s ≤ base k
  tupleCount : (2^(colorBits k+1)-1)^s ≤ base k

theorem sizes (k s : ℕ) (hs : s ≤ L k) : Sizes k s := by
  let z := colorBits k
  let q := alpha k+2
  let N := base k
  have hW : W k ≤ N := by dsimp only [N,base]; omega
  have hm : m k ≤ N := by dsimp only [N,base]; omega
  have hq : q=2^(z+1) := WidthRectangleCacheRAM.alphabet k
  have hL : 2 ≤ L k := le_max_left _ _
  have hq2 : 2 ≤ q := by dsimp [q]; omega
  have hqW : q^(L k)=W k := WidthRectangleCacheRAM.labels k
  have hM : 2^(L k) ≤ N := ((Nat.pow_le_pow_left hq2 _).trans hqW.le).trans hW
  have hL' := (Nat.lt_two_pow_self (n:=L k)).le.trans hM
  have hqN : q ≤ N := by
    have ht := Nat.pow_le_pow_right (show 0<q by omega) (show 1≤L k by omega)
    rw [pow_one] at ht; exact ht.trans (hqW.le.trans hW)
  have hz : z ≤ N := by have hp := Nat.lt_two_pow_self (n:=z+1); omega
  have hsub : q^s ≤ N := (Nat.pow_le_pow_right (by omega) hs).trans (hqW.le.trans hW)
  have hoth : q^(L k-s) ≤ N := (Nat.pow_le_pow_right (by omega) (Nat.sub_le ..)).trans (hqW.le.trans hW)
  have hfree : 2^(s*z) ≤ N := by
    rw [Nat.mul_comm,pow_mul]
    apply (Nat.pow_le_pow_left (show 2^z ≤ q from ?_) s).trans hsub
    rw [hq]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have hf : f k ≤ k := (Nat.div_le_self ..).trans (Nat.sub_le ..)
  refine ⟨by dsimp only [base]; omega,by dsimp only [base]; omega,Nat.two_pow_pos _,hW,hm,
    hf.trans (by dsimp only [base]; omega),hL',(show alpha k≤q by dsimp [q]; omega).trans hqN,
    hz,hs.trans hL',hM,(Nat.choose_le_two_pow ..).trans hM,
    (Nat.pow_le_pow_right (by decide) hs).trans hM,hq ▸ hqN,hqW.le.trans hW,hfree,hsub,hoth,?_,?_⟩
  · change 2^((z+1)*(L k-s)) ≤ N
    rw [pow_mul,←hq]; exact hoth
  · rw [←hq]; exact (Nat.pow_le_pow_left (Nat.sub_le ..) s).trans hsub

private theorem rawVolume (k : ℕ) :
    let a := alpha k
    let n := L k*a+1
    let H := m k+n
    let raw := 2^H*2^H
    raw^(f k)=volume k ∧ ChargedFrameDirectoryRAM.volume (L k) a (m k)=raw ∧
    LinearAuxiliaryEndpointRAM.V (m k) n=raw ∧
    LinearFreeEndpointBanksRAM.Endpoint.volume (m k) n=raw ∧
    LinearAuxiliaryEndpointRAM.V 0 (ChargedFrameMasksRAM.d (L k) a) ≤ raw := by
  intro a n H raw
  have hH : H=m k+d k-1 := by dsimp only [H,n,a]; rw [WidthRectangleCacheRAM.dim]; omega
  have hP : raw=2^(2*H) := by dsimp [raw]; rw [←pow_add,two_mul]
  have hm := WidthRectangleCacheRAM.queries_pos k
  refine ⟨?_,?_,?_,rfl,?_⟩
  · rw [hP,←pow_mul,hH,Nat.mul_comm]; rfl
  · have hh : L k*a+1+m k=H := by dsimp only [H,n]; omega
    simp only [ChargedFrameDirectoryRAM.volume,ChargedFrameDirectoryRAM.base,hh,raw]
  · simp only [LinearAuxiliaryEndpointRAM.V,←pow_add,H,raw]
  · have h : ChargedFrameMasksRAM.d (L k) a ≤ H := by dsimp [ChargedFrameMasksRAM.d,H,n]; omega
    simp only [LinearAuxiliaryEndpointRAM.V,pow_zero,one_mul,raw]
    exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) h) (Nat.pow_le_pow_right (by decide) h)

structure Physical (k : ℕ) : Prop where
  charged : Linear (base k) (volume k) (ChargedFrameDirectoryRAM.volume (L k) (alpha k) (m k)) 0
  chargedLift : Linear (base k) (volume k) ((ChargedFrameDirectoryRAM.volume (L k) (alpha k) (m k))^f k) 0
  core : Linear (base k) (volume k) (LinearAuxiliaryEndpointRAM.V 0 (ChargedFrameMasksRAM.d (L k) (alpha k))) 0
  aux : Linear (base k) (volume k) (LinearAuxiliaryEndpointRAM.V (m k) (LinearAuxiliaryNativeRAM.width (L k) (alpha k))) 0
  auxLift : Linear (base k) (volume k) ((LinearAuxiliaryEndpointRAM.V (m k) (LinearAuxiliaryNativeRAM.width (L k) (alpha k)))^f k) 0
  route : Linear (base k) (volume k) (LinearFreeEndpointBanksRAM.Endpoint.volume (m k) (LinearAuxiliaryNativeRAM.width (L k) (alpha k))) 0
  routeLift : Linear (base k) (volume k) ((LinearFreeEndpointBanksRAM.Endpoint.volume (m k) (LinearAuxiliaryNativeRAM.width (L k) (alpha k)))^f k) 0

theorem physical (k : ℕ) (hf : 0 < f k) : Physical k := by
  obtain ⟨hl,hc,ha,hr,hcore⟩ := rawVolume k
  let raw := 2^(m k+(L k*alpha k+1))*2^(m k+(L k*alpha k+1))
  have hp : 0 < raw := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have h : raw ≤ volume k := (show raw≤raw^(f k) by simpa only [pow_one] using Nat.pow_le_pow_right hp (show 1≤f k from hf)).trans hl.le
  constructor <;> unfold Linear <;> rw [pow_zero,one_mul]
  · exact hc.le.trans h
  · rw [hc,hl]
  · exact hcore.trans h
  · exact ha.le.trans h
  · rw [ha,hl]
  · exact hr.le.trans h
  · rw [hr,hl]

theorem charged_piece (k s : ℕ) (hf : 0 < f k) (hs : s ≤ L k) :
    Linear (base k) (volume k)
      (ChargedPlanBankRAM.pieceCost (L k) (alpha k) (m k) (f k) ((alpha k+2)^(L k-s))) 100 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,hs',hmask,hcomb,hpow,hq,hqW,hcoset,hkey,hother,hout,htu⟩ := sizes k s hs
  obtain ⟨hc,hc',hcore,haux,hlift,hroute,hrlift⟩ := physical k hf
  simp only [ChargedPlanBankRAM.pieceCost,ChargedPreparedPlanRAM.prepareWork,Tape.len_tab,ChargedFrameDirectoryRAM.Work,
    ChargedFrameDirectoryRAM.PerQuery,ChargedFrameBanksRAM.CoreWork,ChargedFrameMasksRAM.Work,
    LinearAuxiliaryEndpointRAM.Work,ChargedFrameMasksRAM.d,pow_one]
  setup_poly

theorem free_row (k s : ℕ) (hf : 0 < f k) (hs : s ≤ L k) :
    Linear (base k) (volume k) (FreePlanBankRAM.rowWork (L k) (alpha k) (colorBits k) (m k) (f k) s) 600 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,hs',hmask,hcomb,hpow,hq,hqW,hcoset,hkey,hother,hout,htu⟩ := sizes k s hs
  obtain ⟨hc,hc',hcore,haux,hlift,hroute,hrlift⟩ := physical k hf
  simp only [FreePlanBankRAM.rowWork,LinearFreeChartSetupRAM.fullWork,LinearFreeMembersRAM.work,LinearFreeMembersRAM.sideWork,
    LinearFreeMembersRAM.rowWork,LinearFreeCosetWordsRAM.work,LinearCosetDifferenceRAM.Work,LinearFreeChartSetupRAM.work,
    LinearFreeChartSetupRAM.geometryWork,LinearFreeEndpointBanksRAM.fullWork,LinearFreeEndpointBanksRAM.bankWork,
    LinearFreeEndpointBanksRAM.configWork,LinearAuxiliaryChartCompilerRAM.CompleteWork,LinearAuxiliaryChartCompilerRAM.Work,
    LinearAuxiliaryNativeRAM.Work,LinearAuxiliaryNativeRAM.CellWork,LinearAuxiliaryCanonicalRAM.ReadWork,
    LinearAuxiliaryEndpointRAM.Work,LinearFreeEndpointBanksRAM.Endpoint.routeWork,LinearAuxiliaryNativeRAM.width,FreeRectangleCacheRAM.emitWork]
  setup_poly

theorem descriptor (k s : ℕ) (hs : s ≤ L k) :
    Small (base k) (LinearFreeDescriptorsRAM.descriptorCount (L k) (colorBits k) s) 12 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,hs',hmask,hcomb,hpow,hq,hqW,hcoset,hkey,hother,hout,htu⟩ := sizes k s hs
  have hround : Small (base k) (AdaptiveLinearCondition.roundBudget (colorBits k+1) s) 8 := by
    unfold AdaptiveLinearCondition.roundBudget
    setup_poly
  have hl : Small (base k) (LinearFreeDescriptorsRAM.live s (colorBits k)) 8 :=
    (LinearFreeDescriptorsRAM.live_le ..).trans hround
  unfold LinearFreeDescriptorsRAM.descriptorCount
  setup_poly

theorem free_layer (k s : ℕ) (hs : s ≤ L k) :
    Small (base k) (LinearFreeDescriptorsRAM.layerWork (L k) (colorBits k) s) 400 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,hs',hmask,hcomb,hpow,hq,hqW,hcoset,hkey,hother,hout,htu⟩ := sizes k s hs
  have hC := descriptor k s hs
  have hround : Small (base k) (AdaptiveLinearCondition.roundBudget (colorBits k+1) s) 8 := by
    unfold AdaptiveLinearCondition.roundBudget
    setup_poly
  have hEnvelope : Small (base k) (LinearCoverPlanRAM.sizeEnvelope s (colorBits k+1)) 30 := by
    unfold LinearCoverPlanRAM.sizeEnvelope
    setup_poly
  have hplan : Small (base k) (LinearCoverPlanRAM.work s (colorBits k+1)) 185 :=
    (LinearCoverPlanRAM.polynomial_budget s (colorBits k+1)).1.trans (show Small _ _ 185 by setup_poly)
  simp only [LinearFreeDescriptorsRAM.layerWork,LinearCoverLiveSpectrumRAM.allWork,LinearCoverLiveSpectrumRAM.Work,
    LinearCosetDifferenceRAM.Work,LinearCoverSpectrumRAM.setupWork,LinearFreeDescriptorsRAM.work,LinearFreeDescriptorsRAM.fixedBits]
  setup_poly

private theorem small_tuple (k : ℕ) (g : ℕ → ℕ) (D : ℕ)
    (h : ∀ s ≤ L k, Small (base k) (g s) D) :
    Small (base k) (∑ u ∈ range (LinearFreeDescriptorsRAM.oddCount (L k)),g (2*u+1)) (3+D) := by
  have H := sizes k 0 (Nat.zero_le _)
  have h2 := H.two
  have hN := H.big
  have hL := H.coords
  apply small_sum (p:=3) (q:=D)
  · unfold LinearFreeDescriptorsRAM.oddCount
    setup_poly
  · intro u hu
    apply h
    dsimp only [LinearFreeDescriptorsRAM.oddCount] at hu
    omega

theorem coverWork (k : ℕ) :
    Small (base k) (LinearFreeDescriptorsRAM.totalWork (L k) (colorBits k)) 450 := by
  have H := sizes k 0 (Nat.zero_le _)
  have h2 := H.two
  have hN := H.big
  have hL := H.coords
  have hp := H.masks
  have hh := small_tuple k _ _ (free_layer k)
  unfold LinearFreeDescriptorsRAM.totalWork
  simp only [LinearFreeDescriptorsRAM.oddCount] at hh ⊢
  setup_poly

theorem free_cache (k : ℕ) (hf : 0 < f k) :
    Linear (base k) (volume k) (FreePlanBankRAM.work (L k) (alpha k) (colorBits k) (m k) (f k)) 1300 := by
  have H := sizes k 0 (Nat.zero_le _)
  have h2 := H.two
  have hN := H.big
  have hV := H.vol
  have hL := H.coords
  have hh := coverWork k
  let T := LinearFreeDescriptorsRAM.oddCount (L k)
  let g s := (FreePlanBankRAM.rowCount (L k) (colorBits k) s+1)*
    (FreePlanBankRAM.rowWork (L k) (alpha k) (colorBits k) (m k) (f k) s+5)
  have hT : Small (base k) T 3 := by dsimp only [T,LinearFreeDescriptorsRAM.oddCount]; setup_poly
  have hsum : Linear (base k) (volume k) (∑ u ∈ range T,g (2*u+1)) (3+650) := by
    apply linear_sum hT
    intro u hu
    have hs : 2*u+1 ≤ L k := by dsimp only [T,LinearFreeDescriptorsRAM.oddCount] at hu; omega
    have hd := descriptor k (2*u+1) hs
    have hr := free_row k (2*u+1) hf hs
    dsimp only [g,FreePlanBankRAM.rowCount]
    rw [LinearFreeDescriptorsRAM.layer_len]
    setup_poly
  change Linear _ _ (LinearFreeDescriptorsRAM.totalWork (L k) (colorBits k)+100*(L k+1)+100+
    ∑ u ∈ range T,g (2*u+1)) 1300
  setup_poly

theorem charged_cache (k : ℕ) (hf : 0 < f k) :
    Linear (base k) (volume k) (ChargedPlanBankRAM.cost (L k) (alpha k) (m k) (f k)) 300 := by
  obtain ⟨h2,hN,hV,hW,hm,hf',hL,ha,hb,_,hmask,_,_,_,hqW,_,_,_,_,_⟩ := sizes k 0 (Nat.zero_le _)
  have hDesc : Small (base k) (LinearChargedDescriptorsRAM.work (alpha k+2) (L k)) 20 :=
    (LinearChargedDescriptorsRAM.work_le _ _ (by omega)).trans (show Small _ _ 20 by setup_poly)
  let N := L k/2+1
  let g s := (LinearChargedDescriptorsRAM.total (alpha k+2) (L k) s+1)*
    (ChargedPlanBankRAM.pieceCost (L k) (alpha k) (m k) (f k) ((alpha k+2)^(L k-s))+5)
  have hT : Small (base k) N 3 := by dsimp only [N]; setup_poly
  have hsum : Linear (base k) (volume k) (∑ s ∈ range N,g s) (3+120) := by
    apply linear_sum hT
    intro s hs
    have hsize : s ≤ L k := by dsimp only [N] at hs; omega
    have H := sizes k s hsize
    have hkey := H.fixedPow
    have hcomb := H.subsets
    have hh := charged_piece k s hf hsize
    dsimp only [g,LinearChargedDescriptorsRAM.total]
    setup_poly
  change Linear _ _ (400*(L k+2)^3+LinearChargedDescriptorsRAM.work (alpha k+2) (L k)+150*(L k+2)+
    20*((L k*alpha k+2)*f k+1)+(∑ s ∈ range N,g s)+150) 300
  setup_poly

theorem cache_work (k : ℕ) (hf : 0 < f k) :
    Linear (base k) (volume k) (WidthRectangleCacheRAM.work k) 1900 := by
  have H := sizes k 0 (Nat.zero_le _)
  have h2 := H.two
  have hN := H.big
  have hV := H.vol
  have hL := H.coords
  have ha := H.letters
  have hf' := H.columns
  have hc := charged_cache k hf
  have hh := free_cache k hf
  unfold WidthRectangleCacheRAM.work
  rw [WidthRectangleCacheRAM.dim]
  setup_poly

end
end AdaptiveDFT.WidthSetupCacheBounds
#print axioms AdaptiveDFT.WidthSetupCacheBounds.cache_work
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
