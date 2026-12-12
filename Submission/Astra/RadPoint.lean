/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.Regions
import Submission.Astra.RadWeight
namespace Astra.Rad
open Band
open Filter Finset Set OAI.InternalCatalan CatalanMeasure.Parametric
open CatalanMeasure.GenD CatalanMeasure.GenD.D58 CatalanMeasure.GenD.Signed
  CatalanMeasure.GenD.Analytic CatalanMeasure.GenD.Signed.RouteI TerminalC
  IntervalNodesData Measure270 T4Instance
noncomputable section

variable {N p m : ℕ}

def rho : ℝ := 58*costC + price near

def factorCost (N : ℕ) (w : ℝ) (y : Fin m → ℝ) :=
  ∏ j, (N:ℝ) * Real.exp ((w + δc (realCoordinateInv (y j))) * N)

def old : Band → ℝ | near => price bridge | _ => psi
def updated : Band → ℝ | middle => price middle | _ => price near

theorem cost_eq (N : ℕ) (y : Fin m → ℝ) (b : Band) :
    factorCost N (old b) y = Real.exp (gain b*N*m) * factorCost N (updated b) y := by
  have he (j : Fin m) : (N:ℝ) * Real.exp ((old b+δc (realCoordinateInv (y j)))*N) =
      Real.exp (gain b*N) * ((N:ℝ) * Real.exp ((updated b+δc (realCoordinateInv (y j)))*N)) := by
    rw [mul_left_comm,← Real.exp_add]; congr 2
    cases b <;> norm_num [old,updated,psi,price,gain,rate] <;> ring
  unfold factorCost
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,mul_comm (m:ℝ)]

theorem transfer (b : Band) (hN : 1000 ≤ N) (h : p+m=P.n N) (hp : 2*k b*N ≤ p) (hm : (m:ℝ) ≤ 87/5*N)
    (x : Fin p → ℝ) (y : Fin m → ℝ) (s : Fin p → ℝ)
    (hx : ∀ i, x i ∈ Ioo (-1:ℝ) 1) (hs : ∀ i, s i ∈ Ioo (0:ℝ) 1)
    (hy : ∀ j, y j ∈ Ioo (-1:ℝ) 1)
    (hx0 : ∀ i, x i ≠ 0) (hxi : Function.Injective x) (hsi : Function.Injective s)
    (hsmall : q b*p ≤ ∑ i, Cubic.G (s i)) :
    phys s ^ m * (markedSheetFree P N h x y s * factorCost N (old b) y) ≤
    phys (Cubic.f ∘ s) ^ m * (markedSheetFree P N h x y (Cubic.f ∘ s) * factorCost N (updated b) y) := by
  have hc := growth dc58.admissible hN rfl rfl b hp h hm x s hx hs hx0 hxi hsi hsmall
  have hcost : 0 ≤ factorCost N (updated b) y := prod_nonneg fun _ _ => by positivity
  have ha : phys s ≤ phys (Cubic.f ∘ s) := by
    apply prod_le_prod₀
    · intro i _; have := (hs i).1; positivity
    · intro i _; exact add_le_add_right (mul_le_mul_of_nonneg_left (Cubic.inc (hs i)) (by norm_num)) _
  have hr := prod_nonneg (s:=univ) (fun j _ => paramRowNodeWeight_nonneg P N (hy j))
  have hfree : markedSheetFree P N h x y s * Real.exp (gain b*N*m) ≤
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
  rw [cost_eq, ← mul_assoc (markedSheetFree _ _ _ _ _ _) (Real.exp _)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfree hcost)
    (pow_nonneg (phys_nn hs) m)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (phys_nn hs) ha m) (mul_nonneg hf hcost))

theorem point : Point P nodes Gd T296 rho := by
  have h1 : FreeFirstBoundZ P Gd (3/4) δc T296 (58*costC-5/4) := by
    rw [T296_tQ]
    have he : 58*costC-5/4 = (P.n0 : ℝ)*((c2Q : ℝ)+unitSigma) := by
      change _ = (58:ℝ)*_
      norm_num [costC,sigmaC,c2Q,unitSigma_eq]
    rw [he]; exact firstSheet_unit
  have h3 : FreeLargeBoundZ P Gd (3/4) δc T296 (58*costC-5/4) alpha296 := by
    rw [T296_tQ]
    have he : 58*costC-5/4 = (P.n0 : ℝ)*((c2Q : ℝ)+unitSigma) := by
      change _ = (58:ℝ)*_
      norm_num [costC,sigmaC,c2Q,unitSigma_eq]
    rw [he]; exact largeSheet_unit
  have he : 58*costC-327/100 = (P.n0 : ℝ)*((c2Q : ℝ)+Far.sig) := by
    change _ = (58:ℝ)*_
    norm_num [costC,sigmaC,c2Q,Far.sig]
  have h4 : Far.First P Gd (3/4) δc T296 (58*costC-327/100) := by
    rw [T296_tQ,he]; exact Far.firstSheet
  have h5 : FreeLargeBoundZ P Gd (3/4) δc T296 (58*costC-327/100) (3/10) := by
    rw [T296_tQ,he]; exact Far.largeSheet
  refine of_three_regions P dc58.admissible δc nodes Gd (_root_.CatalanMeasure.Signed.NodeSub nodes)
    (fun _ _ _ a ha h => ⟨a,ha,h⟩) h1 (nearData.sheet _) h3 h4 h5 ?_
  filter_upwards [weights near,weights bridge,weights middle,unit_weights,eventually_ge_atTop (1000:ℕ)]
    with N hn hb hd hw hbig p m hpm x y s a hx hx0 hy hy0 hs hxi hsi hcoord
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
  have hband (b : Band) (hp : 2*k b*N ≤ p) (hav : ∑ i, Cubic.G (s i) ≤ q b*p) : J0 ≤ Z (price b) := by
    refine joint_le dc58.admissible hN hpm _ x y s hx hx0 hy hy0 hs
      (Q := fun j => (N:ℝ)*Real.exp ((price b+δc (realCoordinateInv (y j)))*N)) wt wt_pos wt_prod ?_
    intro j i; rw [hcoord]
    cases b
    · exact hn p m hpm hp s hs hav a j i
    · exact hb p m hpm hp s hs hav a j i
    · exact hd p m hpm hp s hs hav a j i
  have hfar : 58*costC-327/100 ≤ rho-psi := by norm_num [rho,psi,price,rate]; linarith
  have hnear : 58*costC ≤ rho-price near := by unfold rho; linarith
  have hmid : 58*costC-5/4 ≤ rho-price middle := by norm_num [rho,price,rate]; linarith
  have hf : 58*costC-327/100 ≤ rho-price middle := by linarith
  have hf' : 58*costC-327/100 ≤ rho-price near := by linarith
  have hf1 : 58*costC-5/4 ≤ rho-price near := by linarith
  by_cases ht : (m:ℝ) ≤ 3/10 * P.n N
  · have ht' : (m:ℝ) ≤ 87/5*N := by
      change (m:ℝ) ≤ 3/10*((58*N:ℕ):ℝ) at ht
      push_cast at ht; linarith
    have hl := transfer (N:=N) (p:=p) (m:=m)
    have hm' : m ≤ 18*N := by exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (m:ℝ) ≤ 18*N)
    by_cases hm : (m:ℝ) ≤ alpha296 * P.n N
    · have hm6 : m ≤ 6*N := by
        change (m:ℝ) ≤ 51/500*((58*N:ℕ):ℝ) at hm
        push_cast at hm
        exact_mod_cast (by linarith [Nat.cast_nonneg (α:=ℝ) N] : (m:ℝ) ≤ 6*N)
      have hp : 52*N ≤ p := by change p+m=58*N at hpm; omega
      rcases le_total (∑ i, Cubic.G (s i)) (q near*p) with hsmall|hlarge
      · exact ⟨price near,s,hs,hsi,fun _ => hf1, fun _ => hnear,fun _ _ => hf1,hf', hband near hp hsmall⟩
      refine ⟨price near,Cubic.f ∘ s,fun i => Cubic.mem (hs i),Cubic.inj hs hsi,
        fun _ => hf1,fun _ => hnear,fun _ _ => hf1,hf',?_⟩
      rcases le_total (∑ i, Cubic.G (s i)) (q bridge*p) with hlow|hhigh
      · exact (hband bridge hp hlow).trans (hl near hbig hpm hp ht' x y s hx hs hy hx0 hxi hsi hlarge)
      · exact hunit.trans (hl bridge hbig hpm hp ht' x y s hx hs hy hx0 hxi hsi hhigh)
    · have hp : 40*N ≤ p := by change p+m=58*N at hpm; omega
      rcases le_total (∑ i, Cubic.G (s i)) (q middle*p) with hlow|hhigh
      · exact ⟨price middle,s,hs,hsi,fun _ => hmid,fun h => (hm h).elim,fun _ _ => hmid,hf,hband middle hp hlow⟩
      · exact ⟨price middle,Cubic.f ∘ s,fun i => Cubic.mem (hs i),Cubic.inj hs hsi,
          fun _ => hmid,fun h => (hm h).elim,fun _ _ => hmid,hf,
          hunit.trans (hl middle hbig hpm hp ht' x y s hx hs hy hx0 hxi hsi hhigh)⟩
  · have hn0 : ¬ (m:ℝ) ≤ alpha296 * P.n N := by
      unfold alpha296; linarith [Nat.cast_nonneg (α:=ℝ) (P.n N)]
    exact ⟨psi,s,hs,hsi,fun h => (ht h).elim,fun h => (hn0 h).elim,fun _ h => (ht h).elim,hfar,hunit⟩
end
end Astra.Rad
#print axioms Astra.Rad.point
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
