/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.OptRegions
import Submission.Astra.RadWeight
import Submission.Astra.TriWeight
import Submission.Astra.PairJoint
import Submission.Astra.TriGrowth
namespace Astra.Rad
open Band
open Filter Finset Set OAI.InternalCatalan CatalanMeasure.Parametric
open CatalanMeasure.GenD CatalanMeasure.GenD.D58 CatalanMeasure.GenD.Signed
  CatalanMeasure.GenD.Analytic CatalanMeasure.GenD.Signed.RouteI TerminalC
  IntervalNodesData Measure270 T4Instance
noncomputable section

variable {N p m : ℕ}

def rho : ℝ := 58*Tri.tunedCost + Tri.price .med

def factorCost (N : ℕ) (w : ℝ) (y : Fin m → ℝ) :=
  ∏ j, (N:ℝ) * Real.exp ((w + δc (realCoordinateInv (y j))) * N)

theorem cost_eq (N : ℕ) (y : Fin m → ℝ) (u v : ℝ) :
    factorCost N u y = Real.exp ((u-v)*N*m) * factorCost N v y := by
  have he (j : Fin m) : (N:ℝ) * Real.exp ((u+δc (realCoordinateInv (y j)))*N) =
      Real.exp ((u-v)*N) * ((N:ℝ) * Real.exp ((v+δc (realCoordinateInv (y j)))*N)) := by
    rw [mul_left_comm,← Real.exp_add]; congr 2
    ring
  unfold factorCost
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,mul_comm (m:ℝ)]

theorem transfer (b : Band) (hN : 1000 ≤ N) (h : p+m=P.n N) (hp : 40*N ≤ p) (u v : ℝ)
    (hpay : (u-v)*(N:ℝ)*m ≤ (p*(q b*p)-(p:ℝ))/10)
    (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ)
    (hx : ∀ i, x i ∈ Ioo (-1:ℝ) 1) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (hy : ∀ j, y j ∈ Ioo (-1:ℝ) 1)
    (hx0 : ∀ i, x i ≠ 0) (hxi : Function.Injective x) (hsi : Function.Injective s)
    (hsmall : q b*p ≤ ∑ i, Cubic.G (s i)) :
    phys s ^ m * (markedSheetFree P N h x y s * factorCost N u y) ≤
    phys (Cubic.f ∘ s) ^ m * (markedSheetFree P N h x y (Cubic.f ∘ s) * factorCost N v y) := by
  have hc := growth_bonus dc58.admissible hN rfl rfl b hp h (u-v) hpay x s hx hs hx0 hxi hsi hsmall
  have hcost : 0 ≤ factorCost N v y := prod_nonneg fun _ _ => by positivity
  have ha : phys s ≤ phys (Cubic.f ∘ s) := by
    apply prod_le_prod₀
    · intro i _; have := (hs i).1; positivity
    · intro i _; exact add_le_add_right (mul_le_mul_of_nonneg_left (Cubic.inc (hs i)) (by norm_num)) _
  have hr := prod_nonneg (s:=univ) (fun j _ => paramRowNodeWeight_nonneg P N (hy j))
  have hfree : markedSheetFree P N h x y s * Real.exp ((u-v)*N*m) ≤
      markedSheetFree P N h x y (Cubic.f ∘ s) := by
    unfold markedSheetFree
    dsimp only
    rw [div_mul_eq_mul_div, mul_assoc _ (paramPinPrincipal _ _ _ _)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hc (mul_nonneg (abs_nonneg _) hr))
      (prod_nonneg fun _ _ => abs_nonneg _)
  have hf : 0 ≤ markedSheetFree P N h x y (Cubic.f ∘ s) := by
    unfold markedSheetFree
    exact div_nonneg (mul_nonneg (mul_nonneg (abs_nonneg _) hr)
      (paramPinPrincipal_nonneg P N x _ hx (fun i => Cubic.mem (hs i)))) (prod_nonneg fun _ _ => abs_nonneg _)
  rw [cost_eq N y u v, ← mul_assoc (markedSheetFree _ _ _ _ _ _) (Real.exp _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfree hcost)
    (pow_nonneg (phys_nn hs) m)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (phys_nn hs) ha m) (mul_nonneg hf hcost))

set_option maxHeartbeats 1800000 in
theorem point (ev : Column.Evidence) : Point P nodes Gd (T296+16781998/100000000000) rho := by
  have h1 : FreeFirstBoundZ P Gd (3/4) δc (T296+16781998/100000000000) (58*costC-157/100) := by
    rw [T296_tQ]
    have he : 58*costC-157/100 = (P.n0 : ℝ)*((c2Q : ℝ)+Far.midSigma) := by
      change _ = (58:ℝ)*_
      norm_num [costC,sigmaC,c2Q,Far.midSigma]
    rw [he]; exact Far.firstSheet_mid
  have h3 : FreeLargeBoundZ P Gd (3/4) δc (T296+16781998/100000000000) (58*costC-157/100) alpha296 := by
    rw [T296_tQ]
    have he : 58*costC-157/100 = (P.n0 : ℝ)*((c2Q : ℝ)+Far.midSigma) := by
      change _ = (58:ℝ)*_
      norm_num [costC,sigmaC,c2Q,Far.midSigma]
    rw [he]; exact Far.largeSheet_mid
  have he : 58*costC-265/100 = (P.n0 : ℝ)*((c2Q : ℝ)+Far.sig) := by
    change _ = (58:ℝ)*_
    norm_num [costC,sigmaC,c2Q,Far.sig]
  have h4 : Far.First P Gd (3/4) δc (T296+16781998/100000000000) (58*costC-265/100) := by
    rw [T296_tQ,he]; exact Far.firstSheet
  have h5 : FreeLargeBoundZ P Gd (3/4) δc (T296+16781998/100000000000) (58*costC-265/100) (1/5) := by
    rw [T296_tQ,he]; exact Far.largeSheet
  refine of_three_regions P dc58.admissible δc nodes Gd (_root_.CatalanMeasure.Signed.NodeSub nodes)
    (fun _ _ _ a ha h => ⟨a,ha,h⟩) h1 (Tri.unshifted ev _) (fun i => Tri.sheet ev (some i)) h3 h4 h5 ?_
  filter_upwards [weights near,weights bridge,weights middle,unit_weights,eventually_all.mpr Tri.weights,PairBasis.joint_pair,eventually_ge_atTop (1000:ℕ)]
    with N hn hb hd hw hmoment hpair hbig p m hpm x y s a hx hx0 hy hy0 hs hxi hsi hcoord
  have hN : 0 < N := by omega
  let Z := fun w => phys s ^ m * (markedSheetFree P N hpm x y s * factorCost N w y)
  have hunit : |joint hpm (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel
        (nodesW P nodes N a) (realCoordinateInv ∘ x) s| ≤ Z psi := by
    refine joint_le dc58.admissible hN hpm _ x y s hx hx0 hy hy0 hs
      (Q := fun j => (N:ℝ)*Real.exp ((psi+δc (realCoordinateInv (y j)))*N))
      (fun _ => 1) (fun _ => one_pos) (by simp) ?_
    intro j i; rw [hcoord,one_mul]; exact hw p m hpm s hs a j i
  let J0 := |joint hpm (paramPinRowFun P N) (originalPolyAtoms P N y) (allG P N) paramPinKernel
        (nodesW P nodes N a) (realCoordinateInv ∘ x) s|
  have hband (b : Band) (hp : 40*N ≤ p) (hav : ∑ i, Cubic.G (s i) ≤ q b*p) : J0 ≤ Z (price b) := by
    refine joint_le dc58.admissible hN hpm _ x y s hx hx0 hy hy0 hs
      (Q := fun j => (N:ℝ)*Real.exp ((price b+δc (realCoordinateInv (y j)))*N)) wt wt_pos wt_prod ?_
    intro j i; rw [hcoord]
    cases b
    · exact hn p m hpm hp s hs hav a j i
    · exact hb p m hpm hp s hs hav a j i
    · exact hd p m hpm hp s hs hav a j i
  have hnew (ι : Tri.Mode) (hm : m ≤ 6*N) (hav : Tri.threshold ι * p ≤ ∑ i, Tri.F (s i)) : J0 ≤ Z (Tri.price ι) := by
    refine joint_le dc58.admissible hN hpm _ x y s hx hx0 hy hy0 hs
      (Q := fun j => (N:ℝ)*Real.exp ((Tri.price ι+δc (realCoordinateInv (y j)))*N))
      Tri.wt Tri.wt_pos Tri.wt_prod ?_
    intro j i; rw [hcoord]
    exact hmoment ι p m hpm hm s hs hav a j i
  have budget : costC ≤ Tri.tunedCost := by norm_num [costC,sigmaC,Tri.tunedCost]
  have hfar : 58*costC-265/100 ≤ rho-farCharge := by norm_num [rho,costC,sigmaC,Tri.tunedCost,farCharge,Tri.price,Tri.rate] <;> linarith
  have hnear : 58*Tri.tunedCost-58/100 ≤ rho-price near := by norm_num [rho,price,rate,Tri.price,Tri.rate]; linarith
  have hmed : 58*Tri.tunedCost-11/100 ≤ rho-Tri.price .low := by norm_num [rho,Tri.price,Tri.rate]; linarith
  have hmid : 58*costC-157/100 ≤ rho-middleCharge := by norm_num [rho,costC,sigmaC,Tri.tunedCost,middleCharge,Tri.price,Tri.rate] <;> linarith
  have hbridge : 58*costC-157/100 ≤ rho-price bridge := by norm_num [rho,costC,sigmaC,Tri.tunedCost,price,rate,Tri.price,Tri.rate] <;> linarith
  have hn' : 58*Tri.tunedCost ≤ rho-Tri.price .med := by unfold rho; linarith
  have hmL : (m:ℝ) ≤ alpha296 * P.n N ↔ (m:ℝ) ≤ 5916/1000*N := by
    change (m:ℝ) ≤ 51/500*((58*N:ℕ):ℝ) ↔ _
    push_cast; constructor <;> intro h <;> linarith
  have hpq : p+m=58*N := hpm
  have hlarge (h : (5916/1000:ℝ)*N ≤ m) (u : ℝ) (hu : PairBasis.fee*m+286/100*N ≤ u*m) : J0 ≤ Z u := by
    have h2 : 2*N < m := by exact_mod_cast (by linarith [show (0:ℝ)<N by positivity] : 2*(N:ℝ)<m)
    exact hpair p m hpm h2 x y s a hx hx0 hy hy0 hs hcoord u hu
  by_cases ht : (m:ℝ) ≤ 11/50 * P.n N
  · have ht' : (m:ℝ) ≤ 87/5*N := by
      change (m:ℝ) ≤ 11/50*((58*N:ℕ):ℝ) at ht
      push_cast at ht; linarith [Nat.cast_nonneg (α:=ℝ) N]
    have hm13 : m ≤ 13*N := by
      change (m:ℝ) ≤ 11/50*((58*N:ℕ):ℝ) at ht
      push_cast at ht
      exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (m:ℝ) ≤ 13*N)
    have hp40 : 40*N ≤ p := by omega
    have hl := transfer (N:=N) (p:=p) (m:=m)
    by_cases hm : (m:ℝ) ≤ alpha296 * P.n N
    · have hm6 : m ≤ 6*N := by
        exact_mod_cast (by linarith [hmL.mp hm,Nat.cast_nonneg (α:=ℝ) N] : (m:ℝ) ≤ 6*N)
      have hp : 52*N ≤ p := by omega
      rcases le_total (∑ i, Cubic.G (s i)) (q near*p) with hsmall|hbigG
      · rcases le_total (∑ i, Tri.F (s i)) (Tri.threshold .low * p) with hgood|hhigh
        · refine ⟨price near,s,hs,hsi,fun _ => by linarith,fun _ => Or.inr ⟨.low,Or.inr hgood,?_⟩,
            fun _ _ => by linarith,by linarith,hband near hp40 hsmall⟩
          norm_num [Tri.saving]; linarith
        rcases le_total (∑ i, Tri.F (s i)) (Tri.threshold .med * p) with hgood|hhigh'
        · refine ⟨Tri.price .low,s,hs,hsi,fun _ => by linarith,fun _ => Or.inr ⟨.med,Or.inr hgood,?_⟩,
            fun _ _ => by linarith,by linarith,hnew .low hm6 hhigh⟩
          norm_num [Tri.saving]; linarith
        exact ⟨Tri.price .med,s,hs,hsi,fun _ => by linarith,fun _ => Or.inl hn',
          fun _ _ => by linarith,by linarith,hnew .med hm6 hhigh'⟩
      let r : ℝ := if 57*N ≤ p then 58/100 else 0
      have hpay (b : Band) (hp' : 2*k b*N ≤ p) : (gain b+r)*(N:ℝ)*m ≤ (p*(q b*p)-(p:ℝ))/10 := by
        unfold r; split
        · exact pay_tiny b hbig (by assumption) hpm
        · rw [add_zero]; exact pay b hbig hp' hpm ht'
      have hr : 0 ≤ r := by unfold r; split <;> norm_num
      refine ⟨price near-r,Cubic.f ∘ s,fun i => Cubic.mem (hs i),Cubic.inj hs hsi,
        fun _ => by linarith,?_,fun _ _ => by linarith,by linarith,?_⟩
      · intro _
        by_cases htiny : 57*N ≤ p
        · left; rw [show r = 58/100 by simp [r,htiny]]; linarith
        · have hmn : (N:ℝ) ≤ m := by exact_mod_cast (by omega : N ≤ m)
          refine Or.inr ⟨.low,Or.inl (by linarith [Nat.cast_nonneg (α:=ℝ) N]),?_⟩
          norm_num [Tri.saving]; linarith
      rcases le_total (∑ i, Cubic.G (s i)) (q bridge*p) with hlow|hhigh
      · exact (hband bridge hp40 hlow).trans (hl near hbig hpm hp40 _ _ (by
          rw [show price bridge - (price near-r) = gain near+r by norm_num [price,rate,gain]; ring]
          exact hpay near hp) x y s hx hs hy hx0 hxi hsi hbigG)
      · exact hunit.trans (hl bridge hbig hpm hp40 _ _ (by
          rw [show psi - (price near-r) = gain bridge+r by norm_num [price,rate,gain,psi]; ring]
          exact hpay bridge hp) x y s hx hs hy hx0 hxi hsi hhigh)
    · rcases le_total (∑ i, Cubic.G (s i)) (q bridge*p) with hlow|hhigh
      · exact ⟨price bridge,s,hs,hsi,fun _ => hbridge,fun h => (hm h).elim,fun _ _ => hbridge,
          by linarith,hband bridge hp40 hlow⟩
      have hm' := (lt_of_not_ge (mt hmL.mpr hm)).le
      have hc : J0 ≤ Z (pairCharge N m) := by
        refine hlarge hm' _ ?_
        unfold PairBasis.fee pairCharge
        split
        · linarith only [hm',Nat.cast_nonneg (α:=ℝ) N]
        · rename_i ht
          have hn11 : 11*(N:ℝ) ≤ m := by exact_mod_cast (by omega : 11*N ≤ m)
          linarith only [hn11,Nat.cast_nonneg (α:=ℝ) N]
      exact ⟨middleCharge,Cubic.f ∘ s,fun i => Cubic.mem (hs i),Cubic.inj hs hsi,
        fun _ => hmid,fun h => (hm h).elim,fun _ _ => hmid,by linarith,
        hc.trans (hl bridge hbig hpm hp40 _ _ (pay_pair hbig (by omega) hm13) x y s hx hs hy hx0 hxi hsi hhigh)⟩
  · have hn0 : ¬ (m:ℝ) ≤ alpha296 * P.n N := by
      unfold alpha296; linarith [Nat.cast_nonneg (α:=ℝ) (P.n N)]
    refine ⟨farCharge,s,hs,hsi,fun h => (ht h).elim,fun h => (hn0 h).elim,fun _ h => (ht h).elim,hfar,
      hlarge (lt_of_not_ge (mt hmL.mpr hn0)).le _ ?_⟩
    change ¬(m:ℝ) ≤ 11/50*((58*N:ℕ):ℝ) at ht
    push_cast at ht
    unfold PairBasis.fee farCharge
    linarith only [ht,Nat.cast_nonneg (α:=ℝ) N]
end
end Astra.Rad
#print axioms Astra.Rad.point
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
