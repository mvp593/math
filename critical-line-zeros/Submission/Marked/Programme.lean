/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Inputs
import Submission.Marked.Checker
set_option maxHeartbeats 4000000
section Src_Distinct67_Programme
open MeasureTheory Filter Complex
open scoped BigOperators Real ComplexOrder Matrix
noncomputable section
namespace Distinct67
abbrev FPoly (nF : ℕ) := MvPolynomial (Fin nF ⊕ Fin nF) ℚ
abbrev Key (nF : ℕ) := Fin nF →₀ ℕ
namespace FPoly
variable {nF : ℕ}
def conj (p : FPoly nF) : FPoly nF := MvPolynomial.rename Sum.swap p
def re (p : FPoly nF) : FPoly nF := (1 / 2 : ℚ) • (p + conj p)
def holo (q : MvPolynomial (Fin nF) ℚ) : FPoly nF := MvPolynomial.rename Sum.inl q
def pairOf (m : (Fin nF ⊕ Fin nF) →₀ ℕ) : Sym2 (Key nF) :=
  s((Finsupp.sumFinsuppEquivProdFinsupp m).1, (Finsupp.sumFinsuppEquivProdFinsupp m).2)
def expand (ι : Sym2 (Key nF) → ℝ) (p : FPoly nF) : ℝ :=
  ∑ m ∈ p.support, ((p.coeff m : ℚ) : ℝ) * ι (pairOf m)
end FPoly
structure Programme where
  nL : ℕ
  L : Fin nL → Letter
  nF : ℕ
  factor : Fin nF → MvPolynomial (Fin nL) ℚ
  flen : Fin nF → ℚ
  ν : ℕ
  W : Fin ν → Window
  cval : Fin ν → ℚ
  Qexp : Fin ν → Fin ν → MvPolynomial (Fin nF) ℚ
  N : ℕ
  key : Fin N → Key nF
  K : ℕ
  detSpec : Fin K → MarkedMixed.DetectorSpec
  nu : Fin 3 → ℕ
  u : (c : Fin 3) → Fin (nu c) → FPoly nF
  nlb : Fin 3 → ℕ
  nl : (c : Fin 3) → Fin (nlb c) → ℕ
  locRow : (c : Fin 3) → (b : Fin (nlb c)) → Fin (nl c b) → Fin ν × FPoly nF
namespace Programme
variable (fp : Programme)
def factorPoly (i : Fin fp.nF) : MvPolynomial (Fin fp.nL) ℝ := MvPolynomial.map (algebraMap ℚ ℝ) (fp.factor i)
def factorVal (ψ T : ℝ) (s : ℂ) (i : Fin fp.nF) : ℂ := lpEval fp.L ψ T s (fp.factorPoly i)
def fEval (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) : ℂ :=
  MvPolynomial.aeval (Sum.elim (fp.factorVal ψ T s) (fun i => star (fp.factorVal ψ T s i))) p
def keyKern (G : Key fp.nF) : Kern := G.prod fun i k => lpKern fp.L (fp.factorPoly i) ^ k
def keyPoly (G : Key fp.nF) : MvPolynomial (Fin fp.nL) ℝ := G.prod fun i k => fp.factorPoly i ^ k
theorem keyKern_eq (G : Key fp.nF) : fp.keyKern G = lpKern fp.L (fp.keyPoly G) := by
  unfold keyKern keyPoly lpKern
  rw [map_finsuppProd]
  simp only [map_pow]
def keyLen (G : Key fp.nF) : ℝ := ∑ i, (G i : ℝ) * (fp.flen i : ℝ)
def msq (G : Key fp.nF) : ℝ := pairing (fp.keyKern G) (fp.keyKern G)
def Oval (a b : Fin fp.N) : ℝ := pairing (fp.keyKern (fp.key a)) (fp.keyKern (fp.key b))
def Lmat : Matrix (Fin fp.K) (Fin fp.N) ℝ :=
  Matrix.of fun i a => MarkedMixed.DeltaSpec (fp.detSpec i) (1 / 2) 1 (fp.keyKern (fp.key a))
def Dmat : Matrix (Fin fp.K) (Fin fp.K) ℝ :=
  Matrix.of fun i l => MarkedGram.Q_spec_real (fp.detSpec i) (fp.detSpec l) (1 / 2)
def Mtap : Matrix (Fin fp.N) (Fin fp.N) ℝ := fp.Lmatᵀ * fp.Dmat⁻¹ * fp.Lmat
def uEntry (c : Fin 3) (i l : Fin (fp.nu c)) : FPoly fp.nF := FPoly.re (fp.u c i * FPoly.conj (fp.u c l))
def locEntry (c : Fin 3) (b : Fin (fp.nlb c)) (p q : Fin (fp.nl c b)) : FPoly fp.nF :=
  FPoly.re ((-FPoly.holo (fp.Qexp (fp.locRow c b p).1 (fp.locRow c b q).1) -
      FPoly.conj (FPoly.holo (fp.Qexp (fp.locRow c b q).1 (fp.locRow c b p).1)) -
      MvPolynomial.C ((classMu c : ℚ) * fp.cval (fp.locRow c b p).1 * fp.cval (fp.locRow c b q).1)) *
    (fp.locRow c b p).2 * FPoly.conj (fp.locRow c b q).2)
def objective (ι : Fin 3 → Sym2 (Key fp.nF) → ℝ) : ℝ := ∑ c, classA c * ι c (s((0 : Key fp.nF), 0))
def blockSum (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (ι : Fin 3 → Sym2 (Key fp.nF) → ℝ) : ℝ :=
  (∑ a, ∑ b, Z0 a b * (ι 0 (s(fp.key a, fp.key b)) - fp.Mtap a b)) +
    (∑ c, ∑ i, ∑ l, Zu c i l * FPoly.expand (ι c) (fp.uEntry c i l)) +
    ∑ c, ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (ι c) (fp.locEntry c b p q)
def SideOK (G : Key fp.nF) (n : ℝ) : Prop :=
  0 ≤ n ∧ fp.keyLen G ≤ 1 ∧
    (fp.msq G ≤ n ∨ ∃ F F' : Key fp.nF, G = F + F' ∧ fp.keyLen F ≤ 1 / 2 ∧ fp.keyLen F' ≤ 1 / 2 ∧
      fp.msq (F + F) * fp.msq (F' + F') ≤ n ^ 2)
def BoundOK (t : Sym2 (Key fp.nF)) (B : ℝ) : Prop :=
  0 ≤ B ∧ ∃ (A C G₁ G₂ : Key fp.nF) (n₁ n₂ : ℝ),
    t = s(A, C) ∧ A + C = G₁ + G₂ ∧ fp.SideOK G₁ n₁ ∧ fp.SideOK G₂ n₂ ∧ n₁ * n₂ ≤ B ^ 2
structure WellFormed : Prop where
  letters : ∀ i, (fp.L i).Regular
  flen_nonneg : ∀ i, 0 ≤ fp.flen i
  factorLen : ∀ i, lpLenLE fp.L (fp.factorPoly i) (fp.flen i)
  keyLen : ∀ a, fp.keyLen (fp.key a) ≤ 1
  locLen : ∀ c b p, ∃ q₁ q₂ : MvPolynomial (Fin fp.nF) ℚ,
    (∀ m₁ ∈ q₁.support, ∀ m₂ ∈ q₂.support, fp.keyLen (m₁ + m₂) ≤ 1) ∧
    (fp.locRow c b p).2 = FPoly.holo q₁ * FPoly.conj (FPoly.holo q₂)
  cval : ∀ j, ((fp.cval j : ℚ) : ℂ) = cvec fp.W j
  Qexp : ∀ c b p q, ∀ ψ : ℝ, 0 < ψ → ψ < 1 → ∀ T : ℝ, 1 < T → ∀ s : ℂ,
    Qwin fp.W ψ T (fp.locRow c b p).1 (fp.locRow c b q).1 s =
      fp.fEval ψ T s (FPoly.holo (fp.Qexp (fp.locRow c b p).1 (fp.locRow c b q).1))
  detValid : ∀ i, MarkedGram.specValid (fp.detSpec i)
  dmat_unit : IsUnit fp.Dmat.det
def Verified (κ : ℝ) : Prop :=
  ∃ (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (β : ℝ) (s : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
    (B : Fin 3 → Sym2 (Key fp.nF) → ℝ),
    Z0.PosSemidef ∧ (∀ c, (Zu c).PosSemidef) ∧ (∀ c b, (H c b).PosSemidef) ∧
    (∀ ι : Fin 3 → Sym2 (Key fp.nF) → ℝ,
      fp.objective ι - fp.blockSum Z0 Zu H ι =
        β + (∑ a, ∑ b, if a ≤ b then s a b * ((∑ c, ι c (s(fp.key a, fp.key b))) - fp.Oval a b) else 0) +
          ∑ c, (kap c).sum fun t k => k * ι c t) ∧
    (∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) ∧
    κ ≤ β - ∑ c, (kap c).sum fun t k => |k| * B c t
end Programme
namespace Programme
variable (fp : Programme)
def keyVal (ψ T : ℝ) (s : ℂ) (G : Key fp.nF) : ℂ := ∏ i, fp.factorVal ψ T s i ^ G i
theorem lpEval_keyPoly (ψ T : ℝ) (s : ℂ) (G : Key fp.nF) :
    lpEval fp.L ψ T s (fp.keyPoly G) = fp.keyVal ψ T s G := by
  unfold keyPoly keyVal factorVal lpEval
  rw [map_finsuppProd]
  simp only [map_pow]
  exact Finsupp.prod_fintype _ _ fun i => pow_zero _
theorem keyVal_add (ψ T : ℝ) (s : ℂ) (G G' : Key fp.nF) :
    fp.keyVal ψ T s (G + G') = fp.keyVal ψ T s G * fp.keyVal ψ T s G' := by
  unfold keyVal
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Finsupp.add_apply, pow_add]
theorem keyVal_zero (ψ T : ℝ) (s : ℂ) : fp.keyVal ψ T s 0 = 1 := by simp [keyVal]
theorem keyPoly_add (G G' : Key fp.nF) : fp.keyPoly (G + G') = fp.keyPoly G * fp.keyPoly G' := by
  unfold keyPoly
  exact Finsupp.prod_add_index' (fun i => pow_zero _) fun i a b => pow_add _ a b
def pairVal (ψ T : ℝ) (s : ℂ) : Sym2 (Key fp.nF) → ℝ :=
  Sym2.lift ⟨fun A C => (fp.keyVal ψ T s A * star (fp.keyVal ψ T s C)).re, fun A C => by
    dsimp only; rw [re_mul_star, re_mul_star]; ring⟩
theorem pairVal_mk (ψ T : ℝ) (s : ℂ) (A C : Key fp.nF) :
    fp.pairVal ψ T s s(A, C) = (fp.keyVal ψ T s A * star (fp.keyVal ψ T s C)).re := rfl
theorem pairVal_zero (ψ T : ℝ) (s : ℂ) : fp.pairVal ψ T s s((0 : Key fp.nF), 0) = 1 := by
  simp [pairVal_mk, keyVal_zero]
def fvars (ψ T : ℝ) (s : ℂ) : Fin fp.nF ⊕ Fin fp.nF → ℂ :=
  Sum.elim (fp.factorVal ψ T s) (fun i => star (fp.factorVal ψ T s i))
theorem fEval_eq (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s p = MvPolynomial.aeval (fp.fvars ψ T s) p := rfl
theorem aeval_star_comp {σ : Type*} (F : σ → ℂ) (p : MvPolynomial σ ℚ) :
    MvPolynomial.aeval (fun x => star (F x)) p = star (MvPolynomial.aeval F p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    rw [eq_ratCast, Complex.star_def, map_ratCast]
  | add p q hp hq => simp only [map_add, hp, hq, star_add]
  | mul_X p i hp => simp only [map_mul, MvPolynomial.aeval_X, hp, star_mul']
theorem fEval_conj (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s (FPoly.conj p) = star (fp.fEval ψ T s p) := by
  rw [fEval_eq, fEval_eq, FPoly.conj, MvPolynomial.aeval_rename, ← aeval_star_comp]
  have : fp.fvars ψ T s ∘ Sum.swap = fun x => star (fp.fvars ψ T s x) := by
    funext x; cases x <;> simp [fvars]
  rw [this]
theorem fEval_holo (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin fp.nF) ℚ) :
    fp.fEval ψ T s (FPoly.holo q) = MvPolynomial.aeval (fp.factorVal ψ T s) q := by
  rw [fEval_eq, FPoly.holo, MvPolynomial.aeval_rename]
  rfl
theorem fEval_re (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    fp.fEval ψ T s (FPoly.re p) = ((fp.fEval ψ T s p).re : ℂ) := by
  rw [FPoly.re, fEval_eq, map_smul, map_add, ← fEval_eq, ← fEval_eq, fEval_conj]
  rw [Rat.smul_def, Complex.star_def, Complex.add_conj]
  push_cast
  ring
theorem expand_pairVal (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) :
    FPoly.expand (fp.pairVal ψ T s) p = (fp.fEval ψ T s p).re := by
  conv_rhs => rw [fEval_eq, p.as_sum, map_sum, Complex.re_sum]
  unfold FPoly.expand
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.aeval_monomial, Finsupp.prod_fintype _ _ fun x => pow_zero _, Fintype.prod_sum_type]
  rw [FPoly.pairOf, pairVal_mk]
  have h1 : fp.keyVal ψ T s (Finsupp.sumFinsuppEquivProdFinsupp m).1 =
      ∏ i, fp.fvars ψ T s (Sum.inl i) ^ m (Sum.inl i) := by
    unfold keyVal; rfl
  have h2 : star (fp.keyVal ψ T s (Finsupp.sumFinsuppEquivProdFinsupp m).2) =
      ∏ i, fp.fvars ψ T s (Sum.inr i) ^ m (Sum.inr i) := by
    unfold keyVal
    rw [star_prod]
    simp only [star_pow]
    rfl
  rw [h1, h2, eq_ratCast, ← Complex.ofReal_ratCast, Complex.re_ofReal_mul]
theorem keyLen_add (G G' : Key fp.nF) : fp.keyLen (G + G') = fp.keyLen G + fp.keyLen G' := by
  simp [keyLen, add_mul, Finset.sum_add_distrib]
theorem keyLen_nonneg (hfp : fp.WellFormed) (G : Key fp.nF) : 0 ≤ fp.keyLen G :=
  Finset.sum_nonneg fun i _ => mul_nonneg (Nat.cast_nonneg _) (by exact_mod_cast hfp.flen_nonneg i)
theorem keyPoly_len (hfp : fp.WellFormed) (G : Key fp.nF) : lpLenLE fp.L (fp.keyPoly G) (fp.keyLen G) := by
  classical
  have h := lpLenLE.finsuppProd fp.L G (a := fun i => (fp.flen i : ℝ))
    (fun i => by exact_mod_cast hfp.flen_nonneg i) hfp.factorLen
  have he : (G.sum fun i k => (k : ℝ) * (fp.flen i : ℝ)) = fp.keyLen G := by
    unfold keyLen
    rw [Finsupp.sum_fintype _ _ (fun i => by simp)]
  rw [he] at h
  exact h
def qPoly (q : MvPolynomial (Fin fp.nF) ℚ) : MvPolynomial (Fin fp.nL) ℝ :=
  MvPolynomial.aeval fp.factorPoly q
theorem lpEval_qPoly (ψ T : ℝ) (s : ℂ) (q : MvPolynomial (Fin fp.nF) ℚ) :
    lpEval fp.L ψ T s (fp.qPoly q) = MvPolynomial.aeval (fp.factorVal ψ T s) q := by
  have := MvPolynomial.comp_aeval (R := ℚ) (f := fp.factorPoly)
    ((MvPolynomial.aeval (fun i => (fp.L i).eval ψ T s)).restrictScalars ℚ)
  exact DFunLike.congr_fun this q
theorem qPoly_mul_len (hfp : fp.WellFormed) (q₁ q₂ : MvPolynomial (Fin fp.nF) ℚ)
    (hq : ∀ m₁ ∈ q₁.support, ∀ m₂ ∈ q₂.support, fp.keyLen (m₁ + m₂) ≤ 1) :
    lpLenLE fp.L (fp.qPoly q₁ * fp.qPoly q₂) 1 := by
  have hexp : fp.qPoly q₁ * fp.qPoly q₂ =
      ∑ m₁ ∈ q₁.support, ∑ m₂ ∈ q₂.support,
        (((q₁.coeff m₁ * q₂.coeff m₂ : ℚ) : ℝ)) • fp.keyPoly (m₁ + m₂) := by
    unfold qPoly
    conv_lhs => rw [q₁.as_sum, q₂.as_sum, map_sum, map_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_apply,
      MvPolynomial.algebraMap_apply, MvPolynomial.C_mul', MvPolynomial.C_mul',
      smul_mul_smul_comm]
    change (((q₁.coeff m₁ : ℚ) : ℝ) * ((q₂.coeff m₂ : ℚ) : ℝ)) • (fp.keyPoly m₁ * fp.keyPoly m₂) = _
    rw [← fp.keyPoly_add m₁ m₂, ← Rat.cast_mul]
  rw [hexp]
  refine lpLenLE.sum' fp.L _ fun m₁ hm₁ => lpLenLE.sum' fp.L _ fun m₂ hm₂ => ?_
  refine lpLenLE.smul fp.L _ ?_
  exact (fp.keyPoly_len hfp (m₁ + m₂)).mono fp.L (hq m₁ hm₁ m₂ hm₂)
end Programme
theorem fourth_moment (I : Inputs) {nL : ℕ} (L : Fin nL → Letter) (hL : ∀ i, (L i).Regular)
    (p q : MvPolynomial (Fin nL) ℝ) (hp : lpLenLE L p (1 / 2)) (hq : lpLenLE L q (1 / 2)) :
    pairing (lpKern L (p * q)) (lpKern L (p * q)) ≤
      Real.sqrt (pairing (lpKern L (p * p)) (lpKern L (p * p)) *
        pairing (lpKern L (q * q)) (lpKern L (q * q))) :=
  fourth_moment' L I hL p q hp hq
namespace Programme
variable (fp : Programme)
theorem msq_nonneg (I : Inputs) (hfp : fp.WellFormed) {G : Key fp.nF} (hG : fp.keyLen G ≤ 1) :
    0 ≤ fp.msq G := by
  unfold msq
  rw [keyKern_eq]
  exact pairing_self_nonneg fp.L I hfp.letters _ ((fp.keyPoly_len hfp G).mono fp.L hG)
theorem SideOK.msq_le (I : Inputs) (hfp : fp.WellFormed) {G : Key fp.nF} {n : ℝ} (h : fp.SideOK G n) :
    0 ≤ fp.msq G ∧ fp.msq G ≤ n := by
  obtain ⟨hn, hlen, h | ⟨F, F', rfl, hF, hF', hle⟩⟩ := h
  · exact ⟨fp.msq_nonneg I hfp hlen, h⟩
  · refine ⟨fp.msq_nonneg I hfp hlen, ?_⟩
    have h4 := fourth_moment I fp.L hfp.letters (fp.keyPoly F) (fp.keyPoly F')
      ((fp.keyPoly_len hfp F).mono fp.L hF) ((fp.keyPoly_len hfp F').mono fp.L hF')
    have e1 : fp.msq (F + F') = pairing (lpKern fp.L (fp.keyPoly F * fp.keyPoly F'))
        (lpKern fp.L (fp.keyPoly F * fp.keyPoly F')) := by
      unfold msq; rw [keyKern_eq, keyPoly_add]
    have e2 : ∀ G : Key fp.nF, fp.msq (G + G) = pairing (lpKern fp.L (fp.keyPoly G * fp.keyPoly G))
        (lpKern fp.L (fp.keyPoly G * fp.keyPoly G)) := by
      intro G; unfold msq; rw [keyKern_eq, keyPoly_add]
    rw [e1]
    refine h4.trans ?_
    rw [← e2, ← e2]
    calc Real.sqrt (fp.msq (F + F) * fp.msq (F' + F')) ≤ Real.sqrt (n ^ 2) := Real.sqrt_le_sqrt hle
      _ = n := Real.sqrt_sq hn
theorem exists_split {t : Sym2 (Key fp.nF)} {b : ℝ} (h : fp.BoundOK t b) :
    ∃ q : Key fp.nF × Key fp.nF × Key fp.nF × Key fp.nF, ∃ n₁ n₂ : ℝ,
      t = s(q.1 + q.2.2.1, q.2.1 + q.2.2.2) ∧ fp.SideOK (q.1 + q.2.1) n₁ ∧
        fp.SideOK (q.2.2.1 + q.2.2.2) n₂ ∧ n₁ * n₂ ≤ b ^ 2 := by
  obtain ⟨-, A, C, G₁, G₂, n₁, n₂, ht, hsum, h1, h2, hn⟩ := h
  have hi : ∀ i, A i + C i = G₁ i + G₂ i := fun i => by
    have := congrArg (fun f : Key fp.nF => f i) hsum
    simpa using this
  refine ⟨(A ⊓ G₁, G₁ - A ⊓ G₁, A - A ⊓ G₁, C - (G₁ - A ⊓ G₁)), n₁, n₂, ?_, ?_, ?_, hn⟩
  · rw [ht]
    congr 1
    · ext i; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]; omega
    · ext i
      have := hi i
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
      omega
  · have e : A ⊓ G₁ + (G₁ - A ⊓ G₁) = G₁ := by
      ext i; simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]; omega
    simpa only [e] using h1
  · have e : A - A ⊓ G₁ + (C - (G₁ - A ⊓ G₁)) = G₂ := by
      ext i
      have := hi i
      simp only [Finsupp.add_apply, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.inf_apply]
      omega
    simpa only [e] using h2
open Classical in
def splitOf (t : Sym2 (Key fp.nF)) (b : ℝ) : Key fp.nF × Key fp.nF × Key fp.nF × Key fp.nF :=
  if h : fp.BoundOK t b then Classical.choose (fp.exists_split h) else (0, 0, 0, 0)
theorem splitOf_spec {t : Sym2 (Key fp.nF)} {b : ℝ} (h : fp.BoundOK t b) :
    ∃ n₁ n₂ : ℝ, t = s((fp.splitOf t b).1 + (fp.splitOf t b).2.2.1, (fp.splitOf t b).2.1 + (fp.splitOf t b).2.2.2) ∧
      fp.SideOK ((fp.splitOf t b).1 + (fp.splitOf t b).2.1) n₁ ∧
        fp.SideOK ((fp.splitOf t b).2.2.1 + (fp.splitOf t b).2.2.2) n₂ ∧ n₁ * n₂ ≤ b ^ 2 := by
  have hs : fp.splitOf t b = Classical.choose (fp.exists_split h) := by
    unfold splitOf; rw [dif_pos h]
  rw [hs]
  exact Classical.choose_spec (fp.exists_split h)
open Classical in
def locOf (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b)) :
    MvPolynomial (Fin fp.nF) ℚ × MvPolynomial (Fin fp.nF) ℚ :=
  if h : ∃ q₁ q₂ : MvPolynomial (Fin fp.nF) ℚ,
      (∀ m₁ ∈ q₁.support, ∀ m₂ ∈ q₂.support, fp.keyLen (m₁ + m₂) ≤ 1) ∧
      (fp.locRow c b p).2 = FPoly.holo q₁ * FPoly.conj (FPoly.holo q₂) then
    (Classical.choose h, Classical.choose (Classical.choose_spec h))
  else (0, 0)
theorem locOf_spec (hfp : fp.WellFormed) (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b)) :
    (∀ m₁ ∈ (fp.locOf c b p).1.support, ∀ m₂ ∈ (fp.locOf c b p).2.support, fp.keyLen (m₁ + m₂) ≤ 1) ∧
      (fp.locRow c b p).2 = FPoly.holo (fp.locOf c b p).1 * FPoly.conj (FPoly.holo (fp.locOf c b p).2) := by
  classical
  have h := hfp.locLen c b p
  have hs : fp.locOf c b p = (Classical.choose h, Classical.choose (Classical.choose_spec h)) := by
    unfold locOf; rw [dif_pos h]
  rw [hs]
  exact Classical.choose_spec (Classical.choose_spec h)
def SF : Finset ((_ : Fin fp.N × Fin fp.N) × ((Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ))) :=
  (Finset.univ.filter fun ab : Fin fp.N × Fin fp.N => ab.1 ≤ ab.2).sigma fun ab =>
    (fp.keyPoly (fp.key ab.1)).support ×ˢ (fp.keyPoly (fp.key ab.2)).support
def SFcoef (sc : Fin fp.N → Fin fp.N → ℝ)
    (x : (_ : Fin fp.N × Fin fp.N) × ((Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ))) : ℝ :=
  -(sc x.1.1 x.1.2) * (fp.keyPoly (fp.key x.1.1)).coeff x.2.1 *
    (fp.keyPoly (fp.key x.1.2)).coeff x.2.2
def sFfun (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) : Fin (fp.SF.card + 1) → ℝ :=
  Fin.cons cF fun k => fp.SFcoef sc (fp.SF.equivFin.symm k).1
def MFfun : Fin (fp.SF.card + 1) → (Fin fp.nL →₀ ℕ) × (Fin fp.nL →₀ ℕ) :=
  Fin.cons ((0 : Fin fp.nL →₀ ℕ), (0 : Fin fp.nL →₀ ℕ)) fun k => (fp.SF.equivFin.symm k).1.2
def xLoc (c : Fin 3) (i : Fin (∑ b, fp.nl c b)) : LocM fp.nL :=
  ⟨fp.qPoly (fp.locOf c (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2).1,
   fp.qPoly (fp.locOf c (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2).2⟩
def tOf (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (c : Fin 3) (k : Fin (kap c).support.card) :
    Sym2 (Key fp.nF) := ((kap c).support.equivFin.symm k).1
def Uof (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) (c : Fin 3)
    (k : Fin (kap c).support.card) : SPoly fp.nL :=
  SPoly.ofProd (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1)
    (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1)
def Vof (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ) (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) (c : Fin 3)
    (k : Fin (kap c).support.card) : SPoly fp.nL :=
  SPoly.ofProd (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2)
    (fp.keyPoly (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1)
def toDual (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
    (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
    (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
    (B : Fin 3 → Sym2 (Key fp.nF) → ℝ) : DualData where
  nL := fp.nL
  L := fp.L
  ν := fp.ν
  W := fp.W
  K := fp.K
  detSpec := fp.detSpec
  N := fp.N
  v a := fp.keyPoly (fp.key a)
  Z0 := Z0
  nu := fp.nu
  u c i := fun ψ T s => fp.fEval ψ T s (fp.u c i)
  Zu := Zu
  nx c := ∑ b, fp.nl c b
  x := fp.xLoc
  H c := blockMat (fun b p => (fp.locRow c b p).1) (H c)
  nF := fp.SF.card + 1
  sF := fp.sFfun cF sc
  MF := fp.MFfun
  nR c := (kap c).support.card
  e c k := -(kap c (fp.tOf kap c k))
  U := fp.Uof kap B
  V := fp.Vof kap B
end Programme
namespace Programme
variable (fp : Programme)
theorem FPoly_expand_zero (p : FPoly fp.nF) : FPoly.expand (fun _ => (0 : ℝ)) p = 0 := by
  simp [FPoly.expand]
theorem fEval_mul (ψ T : ℝ) (s : ℂ) (p q : FPoly fp.nF) :
    fp.fEval ψ T s (p * q) = fp.fEval ψ T s p * fp.fEval ψ T s q := by
  simp only [fEval_eq, map_mul]
theorem fEval_sub (ψ T : ℝ) (s : ℂ) (p q : FPoly fp.nF) :
    fp.fEval ψ T s (p - q) = fp.fEval ψ T s p - fp.fEval ψ T s q := by
  simp only [fEval_eq, map_sub]
theorem fEval_neg (ψ T : ℝ) (s : ℂ) (p : FPoly fp.nF) : fp.fEval ψ T s (-p) = -fp.fEval ψ T s p := by
  simp only [fEval_eq, map_neg]
theorem fEval_C (ψ T : ℝ) (s : ℂ) (r : ℚ) : fp.fEval ψ T s (MvPolynomial.C r) = (r : ℂ) := by
  rw [fEval_eq, MvPolynomial.aeval_C, eq_ratCast]
theorem xLoc_eval (hfp : fp.WellFormed) (c : Fin 3) (b : Fin (fp.nlb c)) (p : Fin (fp.nl c b))
    (ψ T : ℝ) (s : ℂ) :
    (fp.xLoc c (finSigmaFinEquiv ⟨b, p⟩)).eval fp.L ψ T s = fp.fEval ψ T s (fp.locRow c b p).2 := by
  unfold xLoc LocM.eval
  rw [Equiv.symm_apply_apply]
  have hs := (fp.locOf_spec hfp c b p).2
  rw [hs, fEval_mul, fEval_conj, fEval_holo, fEval_holo, lpEval_qPoly, lpEval_qPoly]
section Dual
variable (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
  (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
  (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
  (B : Fin 3 → Sym2 (Key fp.nF) → ℝ)
theorem toDual_wellFormed (hfp : fp.WellFormed) (hZ0 : Z0.PosSemidef) (hZu : ∀ c, (Zu c).PosSemidef)
    (hH : ∀ c b, (H c b).PosSemidef) (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) :
    (fp.toDual Z0 Zu H cF sc kap B).WellFormed where
  letters := hfp.letters
  detValid := hfp.detValid
  DMat_half_unit := hfp.dmat_unit
  vlen a := (fp.keyPoly_len hfp _).mono fp.L (hfp.keyLen a)
  Flen i := by
    show monoLen fp.L (fp.MFfun i).1 ≤ 1 ∧ monoLen fp.L (fp.MFfun i).2 ≤ 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [MFfun, monoLen_zero]
    · simp only [MFfun, Fin.cons_succ]
      have hx := (fp.SF.equivFin.symm k).2
      simp only [SF, Finset.mem_sigma, Finset.mem_filter, Finset.mem_product] at hx
      exact ⟨((fp.keyPoly_len hfp _) _ hx.2.1).trans (hfp.keyLen _),
        ((fp.keyPoly_len hfp _) _ hx.2.2).trans (hfp.keyLen _)⟩
  Ushort c k := by
    show (fp.Uof kap B c k).Short fp.L
    obtain ⟨n₁, n₂, -, h1, -, -⟩ := fp.splitOf_spec (hB c _ ((kap c).support.equivFin.symm k).2)
    refine SPoly.ofProd_short fp.L (fp.keyPoly_len hfp _) (fp.keyPoly_len hfp _) ?_
    rw [← keyLen_add]
    exact h1.2.1
  Vshort c k := by
    show (fp.Vof kap B c k).Short fp.L
    obtain ⟨n₁, n₂, -, -, h2, -⟩ := fp.splitOf_spec (hB c _ ((kap c).support.equivFin.symm k).2)
    refine SPoly.ofProd_short fp.L (fp.keyPoly_len hfp _) (fp.keyPoly_len hfp _) ?_
    rw [← keyLen_add, add_comm]
    exact h2.2.1
  xlen c i := fp.qPoly_mul_len hfp _ _ (fp.locOf_spec hfp _ _ _).1
  Z0psd := hZ0
  Zupsd := hZu
  Hpsd c := blockMat_posSemidef _ (hH c)
theorem toDual_S0 (ψ T : ℝ) (s : ℂ) :
    (fp.toDual Z0 Zu H cF sc kap B).S0 ψ T s = ∑ a, ∑ b, Z0 a b * fp.pairVal ψ T s s(fp.key a, fp.key b) := by
  show ∑ a : Fin fp.N, ∑ b : Fin fp.N, Z0 a b *
    (star (lpEval fp.L ψ T s (fp.keyPoly (fp.key a))) * lpEval fp.L ψ T s (fp.keyPoly (fp.key b))).re = _
  simp only [lpEval_keyPoly, pairVal_mk, re_star_mul_comm]
theorem uEntry_expand (ψ T : ℝ) (s : ℂ) (c : Fin 3) (i l : Fin (fp.nu c)) :
    FPoly.expand (fp.pairVal ψ T s) (fp.uEntry c i l) =
      (star (fp.fEval ψ T s (fp.u c i)) * fp.fEval ψ T s (fp.u c l)).re := by
  rw [expand_pairVal, uEntry, fEval_re, Complex.ofReal_re, fEval_mul, fEval_conj, re_star_mul_comm]
theorem locEntry_expand (hfp : fp.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ} (hT : 1 < T) (s : ℂ)
    (c : Fin 3) (b : Fin (fp.nlb c)) (p q : Fin (fp.nl c b)) :
    FPoly.expand (fp.pairVal ψ T s) (fp.locEntry c b p q) =
      ((-Qwin fp.W ψ T (fp.locRow c b p).1 (fp.locRow c b q).1 s -
          star (Qwin fp.W ψ T (fp.locRow c b q).1 (fp.locRow c b p).1 s) -
          (classMu c : ℂ) * (cvec fp.W (fp.locRow c b p).1 * star (cvec fp.W (fp.locRow c b q).1))) *
        fp.fEval ψ T s (fp.locRow c b p).2 * star (fp.fEval ψ T s (fp.locRow c b q).2)).re := by
  rw [expand_pairVal, locEntry, fEval_re, Complex.ofReal_re]
  rw [fEval_mul, fEval_mul, fEval_sub, fEval_sub, fEval_neg, fEval_conj, fEval_conj, fEval_C,
    ← hfp.Qexp c b p q ψ hψ hψ1 T hT s, ← hfp.Qexp c b q p ψ hψ hψ1 T hT s, ← hfp.cval, ← hfp.cval]
  have hst : star ((fp.cval (fp.locRow c b q).1 : ℚ) : ℂ) = ((fp.cval (fp.locRow c b q).1 : ℚ) : ℂ) := by
    rw [Complex.star_def, map_ratCast]
  rw [hst]
  push_cast
  ring_nf
theorem toDual_Sc (hfp : fp.WellFormed) {ψ : ℝ} (hψ : 0 < ψ) (hψ1 : ψ < 1) {T : ℝ} (hT : 1 < T) (s : ℂ)
    (c : Fin 3) :
    (fp.toDual Z0 Zu H cF sc kap B).Sc c ψ T s =
      (∑ i, ∑ l, Zu c i l * FPoly.expand (fp.pairVal ψ T s) (fp.uEntry c i l)) +
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand (fp.pairVal ψ T s) (fp.locEntry c b p q) := by
  show (∑ i : Fin (fp.nu c), ∑ l : Fin (fp.nu c), Zu c i l *
      (star (fp.fEval ψ T s (fp.u c i)) * fp.fEval ψ T s (fp.u c l)).re) +
    (∑ P : Fin fp.ν × Fin (∑ b, fp.nl c b), ∑ Q : Fin fp.ν × Fin (∑ b, fp.nl c b),
      blockMat (fun b p => (fp.locRow c b p).1) (H c) P Q *
        ((-Qwin fp.W ψ T P.1 Q.1 s - star (Qwin fp.W ψ T Q.1 P.1 s) -
            (classMu c : ℂ) * (cvec fp.W P.1 * star (cvec fp.W Q.1))) *
          (fp.xLoc c P.2).eval fp.L ψ T s * star ((fp.xLoc c Q.2).eval fp.L ψ T s)).re) = _
  congr 1
  · simp only [uEntry_expand]
  · rw [blockMat_sum]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [fp.locEntry_expand hfp hψ hψ1 hT, fp.xLoc_eval hfp, fp.xLoc_eval hfp]
theorem toDual_Fval (ψ T : ℝ) (s : ℂ) :
    (fp.toDual Z0 Zu H cF sc kap B).Fval ψ T s =
      cF - ∑ a, ∑ b, if a ≤ b then sc a b * fp.pairVal ψ T s s(fp.key a, fp.key b) else 0 := by
  show ∑ i : Fin (fp.SF.card + 1), fp.sFfun cF sc i *
    (SPoly.wordEval fp.L ψ T s (fp.MFfun i).1 * star (SPoly.wordEval fp.L ψ T s (fp.MFfun i).2)).re = _
  rw [Fin.sum_univ_succ]
  simp only [sFfun, MFfun, Fin.cons_zero, Fin.cons_succ, SPoly.wordEval, monoWord_zero, Word.eval_zero, star_one,
    mul_one, Complex.one_re]
  rw [sum_equivFin fp.SF (fun x => fp.SFcoef sc x *
    ((monoWord fp.L x.2.1).eval ψ T s * star ((monoWord fp.L x.2.2).eval ψ T s)).re)]
  rw [SF, Finset.sum_sigma, Finset.sum_filter, sub_eq_add_neg, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [Finset.sum_product, pairVal_mk, ← lpEval_keyPoly, ← lpEval_keyPoly, re_lpEval_mul_star,
      Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [SFcoef]
    ring
  · simp
theorem toDual_sigma_one (hfp : fp.WellFormed) :
    (fp.toDual Z0 Zu H cF sc kap B).sigma 1 =
      cF - ∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0 := by
  show ∑ i : Fin (fp.SF.card + 1), fp.sFfun cF sc i *
    pairing ((monoWord fp.L (fp.MFfun i).1).kern.dilate 1) ((monoWord fp.L (fp.MFfun i).2).kern.dilate 1) = _
  rw [Fin.sum_univ_succ]
  simp only [sFfun, MFfun, Fin.cons_zero, Fin.cons_succ, monoWord_zero, Word.kern_zero, Kern.dilate_one,
    pairing_one_one, mul_one]
  rw [sum_equivFin fp.SF (fun x => fp.SFcoef sc x *
    pairing ((monoWord fp.L x.2.1).kern) ((monoWord fp.L x.2.2).kern))]
  rw [SF, Finset.sum_sigma, Finset.sum_filter, sub_eq_add_neg, Fintype.sum_prod_type, ← Finset.sum_neg_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hab
  · rw [Finset.sum_product, Oval, keyKern_eq, keyKern_eq]
    have := pairing_lpKern_dilate fp.L hfp.letters one_pos (fp.keyPoly (fp.key a)) (fp.keyPoly (fp.key b))
    simp only [Kern.dilate_one] at this
    rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m' _ => ?_
    simp only [SFcoef]
    ring
  · simp
end Dual
end Programme
namespace Programme
variable (fp : Programme)
section Dual2
variable (Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ) (Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ)
  (H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ)
  (cF : ℝ) (sc : Fin fp.N → Fin fp.N → ℝ) (kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ)
  (B : Fin 3 → Sym2 (Key fp.nF) → ℝ)
theorem toDual_Rval (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) (ψ T : ℝ) (s : ℂ) (c : Fin 3) :
    (fp.toDual Z0 Zu H cF sc kap B).Rval c ψ T s = -((kap c).sum fun t k => k * fp.pairVal ψ T s t) := by
  show ∑ k : Fin (kap c).support.card, -(kap c (fp.tOf kap c k)) *
    ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re = _
  have hterm : ∀ k : Fin (kap c).support.card,
      ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re =
        fp.pairVal ψ T s (fp.tOf kap c k) := by
    intro k
    obtain ⟨n₁, n₂, ht, -, -, -⟩ := fp.splitOf_spec (t := fp.tOf kap c k) (b := B c (fp.tOf kap c k))
      (hB c _ ((kap c).support.equivFin.symm k).2)
    have e : ((fp.Uof kap B c k).eval fp.L ψ T s * star ((fp.Vof kap B c k).eval fp.L ψ T s)).re =
        fp.pairVal ψ T s s((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1 +
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1,
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1 +
          (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2) := by
      unfold Uof Vof
      rw [SPoly.ofProd_eval, SPoly.ofProd_eval]
      simp only [lpEval_keyPoly]
      rw [pairVal_mk, keyVal_add, keyVal_add]
      congr 1
      simp only [star_mul', star_star]
      ring
    rw [e, ← ht]
  simp only [hterm]
  rw [Finsupp.sum, ← Finset.sum_neg_distrib, ← sum_equivFin (kap c).support (fun t => -(kap c t * fp.pairVal ψ T s t))]
  refine Finset.sum_congr rfl fun k _ => ?_
  unfold tOf
  ring
theorem toDual_epsR_le (I : Inputs) (hfp : fp.WellFormed)
    (hB : ∀ c, ∀ t ∈ (kap c).support, fp.BoundOK t (B c t)) :
    (fp.toDual Z0 Zu H cF sc kap B).epsR 1 ≤ ∑ c, (kap c).sum fun t k => |k| * B c t := by
  show ∑ c, ∑ k : Fin (kap c).support.card, |-(kap c (fp.tOf kap c k))| *
    Real.sqrt ((fp.Uof kap B c k).meanSq fp.L 1 * (fp.Vof kap B c k).meanSq fp.L 1) ≤ _
  refine Finset.sum_le_sum fun c _ => ?_
  rw [Finsupp.sum, ← sum_equivFin (kap c).support (fun t => |kap c t| * B c t)]
  refine Finset.sum_le_sum fun k _ => ?_
  have hb := hB c _ ((kap c).support.equivFin.symm k).2
  obtain ⟨n₁, n₂, -, h1, h2, hn⟩ := fp.splitOf_spec hb
  rw [abs_neg]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have hU : (fp.Uof kap B c k).meanSq fp.L 1 = fp.msq ((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).1 +
      (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.1) := by
    unfold Uof
    rw [SPoly.ofProd_meanSq_one fp.L hfp.letters, msq, keyKern_eq, keyPoly_add]
  have hV : (fp.Vof kap B c k).meanSq fp.L 1 = fp.msq ((fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.1 +
      (fp.splitOf (fp.tOf kap c k) (B c (fp.tOf kap c k))).2.2.2) := by
    unfold Vof
    rw [SPoly.ofProd_meanSq_one fp.L hfp.letters, msq, keyKern_eq, keyPoly_add, mul_comm]
  unfold tOf at hU hV
  rw [hU, hV]
  obtain ⟨g1, g1'⟩ := h1.msq_le fp I hfp
  obtain ⟨g2, g2'⟩ := h2.msq_le fp I hfp
  have hB0 : 0 ≤ B c ((kap c).support.equivFin.symm k).1 := hb.1
  calc Real.sqrt (_ * _) ≤ Real.sqrt (n₁ * n₂) :=
        Real.sqrt_le_sqrt (mul_le_mul g1' g2' g2 (g1.trans g1'))
    _ ≤ Real.sqrt (B c ((kap c).support.equivFin.symm k).1 ^ 2) := Real.sqrt_le_sqrt hn
    _ = _ := Real.sqrt_sq hB0
theorem toDual_trace (hZ0 : Z0.PosSemidef) :
    Matrix.trace ((fp.toDual Z0 Zu H cF sc kap B).Z0 * (((fp.toDual Z0 Zu H cF sc kap B).DeltaMat (1 / 2) 1)ᵀ *
      ((fp.toDual Z0 Zu H cF sc kap B).DMat (1 / 2))⁻¹ * (fp.toDual Z0 Zu H cF sc kap B).DeltaMat (1 / 2) 1)) =
      ∑ a, ∑ b, Z0 a b * fp.Mtap a b := by
  have hL : (Matrix.of fun i a => MarkedMixed.DeltaSpec (fp.detSpec i) (1 / 2) 1
        (lpKern fp.L (fp.keyPoly (fp.key a)))) =
      fp.Lmat := by
    ext i a; simp [Lmat, keyKern_eq]
  show Matrix.trace (Z0 * ((Matrix.of fun i a => MarkedMixed.DeltaSpec (fp.detSpec i) (1 / 2) 1
    (lpKern fp.L (fp.keyPoly (fp.key a))))ᵀ * fp.Dmat⁻¹ *
      Matrix.of fun i a => MarkedMixed.DeltaSpec (fp.detSpec i) (1 / 2) 1
        (lpKern fp.L (fp.keyPoly (fp.key a))))) = _
  rw [hL]
  have hsym : ∀ a b, Z0 b a = Z0 a b := fun a b => by
    have := hZ0.isHermitian.apply a b
    simpa only [star_trivial] using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  change ∑ a, ∑ b, Z0 a b * fp.Mtap b a = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [hsym]
end Dual2
theorem verified_class {Z0 : Matrix (Fin fp.N) (Fin fp.N) ℝ}
    {Zu : (c : Fin 3) → Matrix (Fin (fp.nu c)) (Fin (fp.nu c)) ℝ}
    {H : (c : Fin 3) → (b : Fin (fp.nlb c)) → Matrix (Fin (fp.nl c b)) (Fin (fp.nl c b)) ℝ}
    {β : ℝ} {sc : Fin fp.N → Fin fp.N → ℝ} {kap : Fin 3 → Sym2 (Key fp.nF) →₀ ℝ}
    (hid : ∀ ι : Fin 3 → Sym2 (Key fp.nF) → ℝ,
      fp.objective ι - fp.blockSum Z0 Zu H ι =
        β + (∑ a, ∑ b, if a ≤ b then sc a b * ((∑ c, ι c (s(fp.key a, fp.key b))) - fp.Oval a b) else 0) +
          ∑ c, (kap c).sum fun t k => k * ι c t)
    (val : Sym2 (Key fp.nF) → ℝ) (c : Fin 3) :
    classA c * val s((0 : Key fp.nF), 0) -
        ((if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) - ∑ a, ∑ b, Z0 a b * fp.Mtap a b +
          (∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l)) +
          ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q)) =
      β + (∑ a, ∑ b, if a ≤ b then sc a b * val s(fp.key a, fp.key b) else 0) -
        (∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0) + (kap c).sum fun t k => k * val t := by
  classical
  have h := hid fun c' t => if c' = c then val t else 0
  have hobj : fp.objective (fun c' t => if c' = c then val t else 0) = classA c * val s((0 : Key fp.nF), 0) := by
    unfold objective
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hblock : fp.blockSum Z0 Zu H (fun c' t => if c' = c then val t else 0) =
      (if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) - ∑ a, ∑ b, Z0 a b * fp.Mtap a b +
        (∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l)) +
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q) := by
    unfold blockSum
    have h1 : ∑ a, ∑ b, Z0 a b * ((if (0 : Fin 3) = c then val s(fp.key a, fp.key b) else 0) - fp.Mtap a b) =
        (if c = 0 then ∑ a, ∑ b, Z0 a b * val s(fp.key a, fp.key b) else 0) -
          ∑ a, ∑ b, Z0 a b * fp.Mtap a b := by
      by_cases hc : c = 0
      · subst hc
        simp only [if_true, mul_sub, Finset.sum_sub_distrib]
      · have : ¬ (0 : Fin 3) = c := fun h => hc h.symm
        simp only [this, hc, if_false, zero_sub, mul_neg, Finset.sum_neg_distrib]
    have h2 : ∑ c', ∑ i, ∑ l, Zu c' i l * FPoly.expand (fun t => if c' = c then val t else 0) (fp.uEntry c' i l) =
        ∑ i, ∑ l, Zu c i l * FPoly.expand val (fp.uEntry c i l) := by
      rw [Fintype.sum_eq_single c]
      · simp only [if_true]
      · intro c' hc'
        simp only [hc', if_false, FPoly_expand_zero, mul_zero, Finset.sum_const_zero]
    have h3 : ∑ c', ∑ b, ∑ p, ∑ q, H c' b p q *
        FPoly.expand (fun t => if c' = c then val t else 0) (fp.locEntry c' b p q) =
        ∑ b, ∑ p, ∑ q, H c b p q * FPoly.expand val (fp.locEntry c b p q) := by
      rw [Fintype.sum_eq_single c]
      · simp only [if_true]
      · intro c' hc'
        simp only [hc', if_false, FPoly_expand_zero, mul_zero, Finset.sum_const_zero]
    rw [h1, h2, h3]
  have hsumc : ∀ a b, (∑ c' : Fin 3, (fun c' t => if c' = c then val t else 0) c' (s(fp.key a, fp.key b))) =
      val s(fp.key a, fp.key b) := by
    intro a b
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  have hkap : (∑ c', (kap c').sum fun t k => k * (fun c' t => if c' = c then val t else 0) c' t) =
      (kap c).sum fun t k => k * val t := by
    rw [Fintype.sum_eq_single c]
    · simp only [if_true]
    · intro c' hc'
      simp [hc', Finsupp.sum]
  rw [hobj, hblock, hkap] at h
  simp only [hsumc] at h
  rw [h]
  have hsplit : (∑ a, ∑ b, if a ≤ b then sc a b * (val s(fp.key a, fp.key b) - fp.Oval a b) else 0) =
      (∑ a, ∑ b, if a ≤ b then sc a b * val s(fp.key a, fp.key b) else 0) -
        ∑ a, ∑ b, if a ≤ b then sc a b * fp.Oval a b else 0 := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs <;> ring
  rw [hsplit]
  ring
end Programme
theorem verification_lemma (I : InputsM) (fp : Programme) (hfp : fp.WellFormed) {κ : ℝ} (h : fp.Verified κ) :
    DistinctBound κ := by
  obtain ⟨Z0, Zu, H, β, sc, kap, B, hZ0, hZu, hH, hid, hB, hκ⟩ := h
  set cF : ℝ := (∑ a, ∑ b, Z0 a b * fp.Mtap a b) - β +
    ∑ a, ∑ b, (if a ≤ b then sc a b * fp.Oval a b else 0) with hcF
  set D := fp.toDual Z0 Zu H cF sc kap B with hDdef
  have hWF : D.WellFormed := fp.toDual_wellFormed Z0 Zu H cF sc kap B hfp hZ0 hZu hH hB
  have hId : D.Identities := by
    intro ψ hψ hψ1 T hT z
    have hc := fun c => fp.verified_class hid (fp.pairVal ψ T z) c
    have hS0 := fp.toDual_S0 Z0 Zu H cF sc kap B ψ T z
    have hSc := fun c => fp.toDual_Sc Z0 Zu H cF sc kap B hfp hψ hψ1 hT z c
    have hF := fp.toDual_Fval Z0 Zu H cF sc kap B ψ T z
    have hR := fun c => fp.toDual_Rval Z0 Zu H cF sc kap B hB ψ T z c
    have hv0 := fp.pairVal_zero ψ T z
    have h0 := hc 0
    have h1 := hc 1
    have h2 := hc 2
    simp only [hv0, mul_one, if_true, show ((1 : Fin 3) = 0) = False from eq_false (by intro h; exact Nat.noConfusion (congrArg Fin.val h : (1 : ℕ) = 0)),
      show ((2 : Fin 3) = 0) = False from eq_false (by intro h; exact Nat.noConfusion (congrArg Fin.val h : (2 : ℕ) = 0)), if_false] at h0 h1 h2
    simp only [classA] at h0 h1 h2
    rw [hS0, hSc 0, hSc 1, hSc 2, hF, hR 0, hR 1, hR 2]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hb : κ ≤ D.bound := by
    have htr := fp.toDual_trace Z0 Zu H cF sc kap B hZ0
    have hsig := fp.toDual_sigma_one Z0 Zu H cF sc kap B hfp
    have heps := fp.toDual_epsR_le Z0 Zu H cF sc kap B I.toInputs hfp hB
    show κ ≤ D.bfun (1 / 2) 1
    unfold DualData.bfun
    rw [htr, hsig]
    simp only [inv_one, sub_self, zero_mul]
    linarith
  exact (cor63 I D hWF hId).mono hb
end Distinct67
end
end Src_Distinct67_Programme
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
