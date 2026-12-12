/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.Core

namespace Astra.Chord
open Set CatalanMeasure.GenD.Signed.RouteI OrdHf RowCert CompactHf
set_option maxHeartbeats 1400000

/-- Cheap test with no new logarithms. If necessary, pay for precisely one new node. -/
def spanOK (g : ℚ → ℚ) (E T : ℚ) (a b : ℚ × ℚ) : Bool :=
  decide (max (a.2 + g a.1) (b.2 + g b.1) + E / b.1 ^ 2 * (a.1 - b.1)^2 / 8 ≤ T)

def mid (g : ℚ → ℚ) (E T : ℚ) (a b : ℚ × ℚ) : ℚ × ℚ :=
  let u := (a.1 + b.1)/2
  (u,T - E / b.1 ^ 2 * (u-b.1)^2 / 8 - g u)

def splitOK (C : Cov) (g : ℚ → ℚ) (E T : ℚ) (a b : ℚ × ℚ) : Bool :=
  let m := mid g E T a b
  spanOK g E T a m && spanOK g E T m b && C.nodeOK m

def walk (C : Cov) (g : ℚ → ℚ) (E T : ℚ) : ℚ × ℚ → List (ℚ × ℚ) → Bool
  | a, [] => decide (a.2 + g a.1 ≤ T)
  | a, b :: u => decide (a.1 ≤ 1) &&
    (spanOK g E T a b || splitOK C g E T a b) && walk C g E T b u

noncomputable section
/-- Charge all curvature of the logarithm against the fitted Chebyshev polynomial,
rather than taking two independent bounds. -/
def Smooth (C : Cov) (G : ℝ → ℝ) := ∀ {b a : ℝ}, 0 < b → b < a → a ≤ 1 →
    CE (fun x => -(C.s : ℝ) * Real.log (1+x^2) + -rawQ C.Cl 0 ((C.α:ℝ)*x+C.β) + G x) b a 0

theorem segment (C : Cov) {E T : ℚ} (hs : 0 ≤ C.s)
    (hB : ∀ B ∈ C.Bs, 0 < B.rho ∧ 0 ≤ B.M ∧ Real.log B.rho ≤ B.sg)
    (hE : sumE C.W C.Bs ≤ E) (G : ℝ → ℝ) (g : ℚ → ℚ)
    (hg : ∀ u : ℚ, G u = g u) (hG : Smooth C G) {a b : ℚ × ℚ}
    (hb0 : 0 < b.1) (hba : b.1 < a.1) (ha1 : a.1 ≤ 1)
    (hsep : ∀ B ∈ C.Bs, B.rho ≤ b.1 ∨ a.1 ≤ B.rho)
    (hna : C.nodeOK a = true) (hnb : C.nodeOK b = true)
    (hmax : spanOK g E T a b = true) (x : ℝ) (hx : x ∈ Icc (b.1 : ℝ) a.1) : C.Phi x + G x ≤ T := by
  have hb : (0 : ℝ) < b.1 := by exact_mod_cast hb0
  have hab : (b.1 : ℝ) < a.1 := by exact_mod_cast hba
  have h1 := CE_sum C.W hb hab C.Bs fun B hBm => by
    obtain ⟨p1,p2,_⟩ := hB B hBm
    refine ⟨by exact_mod_cast p1,by exact_mod_cast p2,?_⟩
    rcases hsep B hBm with q | q
    · left; exact_mod_cast q
    · right; exact_mod_cast q
  have he : CE (fun x => C.Phi x + G x) b.1 a.1 ((E:ℝ)/b.1^2 * ((a.1:ℝ)-b.1)^2/8) := by
    refine (((h1.add hab (hG hb hab (by exact_mod_cast ha1))).congr hab.le (g := fun x => C.Phi x + G x)
      (fun _ _ => by unfold Cov.Phi; ring))).mono ?_
    rw [add_zero]; gcongr
  have hv (n : ℚ × ℚ) (hm : C.nodeOK n = true) (hp : 0 < n.1) :
      C.Phi n.1 + G n.1 ≤ (n.2 : ℝ) + g n.1 := by
    rw [hg]; exact add_le_add_left (C.node_le hp hm hs hB) _
  have hfin := CE.le_max hab he (hv b hnb hb0) (hv a hna (hb0.trans hba)) x hx
  refine hfin.trans ?_
  simp only [spanOK,decide_eq_true_eq] at hmax
  exact_mod_cast hmax

theorem cover (C : Cov) {E K T : ℚ} (hs : 0 ≤ C.s)
    (hB : ∀ B ∈ C.Bs, 0 < B.rho ∧ 0 ≤ B.M ∧ Real.log B.rho ≤ B.sg)
    (hE : sumE C.W C.Bs ≤ E) (G : ℝ → ℝ) (g : ℚ → ℚ)
    (hg : ∀ u : ℚ, G u = g u) (hG : Smooth C G) :
    ∀ (t : List (ℚ × ℚ)) (n : ℚ × ℚ), 0 < n.1 → C.chain E K T n t = true →
      (∀ m ∈ n :: t, C.nodeOK m = true) → walk C g E T n t = true →
      ∀ x ∈ Icc ((bot n t : ℚ) : ℝ) n.1, C.Phi x + G x ≤ T
  | [], n, h0, _, hn, hw => by
    intro x hx
    rw [show x = (n.1:ℝ) from le_antisymm hx.2 hx.1, hg]
    have h2 : (n.2 : ℝ) + (g n.1 : ℝ) ≤ T := by
      have hh : n.2 + g n.1 ≤ T := by simpa [walk] using hw
      exact_mod_cast hh
    exact (add_le_add_left (C.node_le h0 (hn n (by simp)) hs hB) _).trans h2
  | b :: t, a, h0, hc, hn, hw => by
    simp only [Cov.chain, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hc
    obtain ⟨⟨⟨⟨⟨⟨hb0,hba⟩,_⟩,_⟩,hsep⟩,_⟩,hrest⟩ := hc
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at hw
    obtain ⟨⟨ha1,hmax⟩,ht⟩ := hw
    have ih := cover C hs hB hE G g hg hG t b hb0 hrest (fun m hm => hn m (List.mem_cons_of_mem _ hm)) ht
    intro x hx
    rcases le_or_gt (b.1 : ℝ) x with hxb | hxb
    · have hna := hn a (by simp)
      have hnb := hn b (by simp)
      simp only [Bool.or_eq_true] at hmax
      rcases hmax with hpass | hsplit
      · exact segment C hs hB hE G g hg hG hb0 hba ha1 hsep hna hnb hpass x ⟨hxb,hx.2⟩
      let m := mid g E T a b
      simp only [splitOK,Bool.and_eq_true] at hsplit
      obtain ⟨⟨hup,hlo⟩,hmid⟩ := hsplit
      have hm : b.1 < m.1 ∧ m.1 < a.1 := by
        change b.1 < (a.1+b.1)/2 ∧ (a.1+b.1)/2 < a.1
        constructor <;> linarith
      rcases le_total (m.1:ℝ) x with hl|hl
      · exact segment C hs hB hE G g hg hG (hb0.trans hm.1) hm.2 ha1
          (fun B h => (hsep B h).imp_left (fun e => e.trans hm.1.le)) hna hmid hup x ⟨hl,hx.2⟩
      · exact segment C hs hB hE G g hg hG hb0 hm.1 (hm.2.le.trans ha1)
          (fun B h => (hsep B h).imp_right (fun e => hm.2.le.trans e)) hmid hnb hlo x ⟨hxb,hl⟩
    · exact ih x ⟨hx.1,hxb.le⟩

theorem piece (C : Cov) {P : List (ℕ × ℚ)} {E K T : ℚ} {n : ℚ × ℚ} {ns : List (ℚ × ℚ)}
    {b a : ℚ} (hs : 0 ≤ C.s) (hB : ∀ B ∈ C.Bs, 0 < B.rho ∧ 0 ≤ B.M ∧ Real.log B.rho ≤ B.sg)
    (G : ℝ → ℝ) (g : ℚ → ℚ) (hg : ∀ u : ℚ, G u = g u) (hG : Smooth C G)
    (h : pieceEnd C P E K T n ns b a = true) (hw : walk (Cov.cut C P) g E T n ns = true) :
    ∀ x ∈ Icc (b : ℝ) a, C.Phi x + G x ≤ 0 := by
  simp only [pieceEnd, pieceChk, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,hb⟩,hE⟩,hc⟩,hn⟩,hy⟩,hτ⟩,rfl⟩,rfl⟩ := h
  intro x hx
  have hB' : ∀ B ∈ (Cov.cut C P).Bs, 0 < B.rho ∧ 0 ≤ B.M ∧ Real.log B.rho ≤ B.sg := by
    intro B hm
    obtain ⟨B0,m,e1,e2,e3⟩ := cutL_mem P C.Bs B hm
    rw [e1,e2,e3]; exact hB B0 m
  have c1 := cover (Cov.cut C P) (E := E) hs hB' (by rw [sumEQ_cast]; exact_mod_cast hE)
    G g hg hG ns n h0 hc (fun m hm => List.all_eq_true.1 hn m hm) hw x hx
  have c2 := sumF_cut C.W hb hx P C.Bs (fun B hm => (hB B hm).1) hy
  have c3 : (T : ℝ) + ((tauQ C.W P C.Bs : ℚ) : ℝ) ≤ 0 := by exact_mod_cast hτ
  unfold Cov.Phi at c1 ⊢
  simp only [Cov.cut] at c1
  linarith

#print axioms piece
end
end Astra.Chord
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
