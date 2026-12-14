/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Programme
import Submission.Marked.Event
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_ProgDef
open MvPolynomial
noncomputable section
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
structure Base where
  nL : ℕ
  L : Fin nL → Letter
  factor : Fin 28 → MvPolynomial (Fin nL) ℚ
  W : Fin 21 → Window
def monoK (A C : K24) : FPoly 28 := monomial (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) 1
def tsg (t : UTerm) : ℤ := cond t.neg (-1) 1
def termP (t : UTerm) : FPoly 28 := ((tsg t : ℤ) : ℚ) • monoK (kd t.A) (kd t.C)
def uP (u : List UTerm) : FPoly 28 := (u.map termP).sum
def locP (u : List UTerm) : FPoly 28 := monoK (kd (uA u)) (kd (uC u))
def isMom (b : Block) : Bool := Kind.rec (motive := fun _ => Bool) true false b.kind
def isLoc (b : Block) : Bool := Kind.rec (motive := fun _ => Bool) false true b.kind
structure URow where
  bi : ℕ
  k : ℕ
  n : ℕ
  r : MRow
def uRows (ce : Cert) (c : ℕ) : List URow :=
  (ce.blocks.zipIdx.drop 1).flatMap fun bi =>
    if bi.1.cls = c ∧ isMom bi.1 = true then (bi.1.groups ++ bi.1.rest).map fun g => ⟨bi.2, bi.1.k, bi.1.n, mrow g⟩
    else []
structure LRow where
  w : ℕ
  u : List UTerm
  A : ℕ
def rowsFrom (lo : ℕ) (u : List UTerm) : List ℕ → List LRow
  | [] => []
  | A :: l => ⟨lo, u, A⟩ :: rowsFrom (lo + 1) u l
def lRows (blk : Block) : List LRow := blk.groups.flatMap fun g => rowsFrom g.lo g.u g.rows
def locB (ce : Cert) (c : ℕ) : List Block := ce.blocks.filter fun b => b.cls = c ∧ isLoc b = true
def winOf (w : ℕ) : Fin 21 := ⟨(1 + w) % 21, Nat.mod_lt _ (by norm_num)⟩
def nlC (ce : Cert) (c : ℕ) : Fin ((locB ce c).length + 1) → ℕ :=
  Fin.cons 1 fun b => (lRows (locB ce c)[b]).length
def locRowC (ce : Cert) (c : ℕ) : (b : Fin ((locB ce c).length + 1)) → Fin (nlC ce c b) → Fin 21 × FPoly 28 :=
  Fin.cases (motive := fun b => Fin (nlC ce c b) → Fin 21 × FPoly 28) (fun _ => (0, 1))
    fun b p => (winOf ((lRows (locB ce c)[b]).get p).w, locP ((lRows (locB ce c)[b]).get p).u)
def dy (x : ℤ × ℕ) : ℚ := (x.1 : ℚ) / 2 ^ x.2
def cvalC (ce : Cert) (j : Fin 21) : ℚ := Fin.cases 1 (fun a : Fin 20 => (lget 0 ce.wid a : ℚ) / 20) j
def fac (G : ℕ) : Fin 28 := ⟨G % 28, Nat.mod_lt _ (by norm_num)⟩
def qab (ce : Cert) (a b : ℕ) : MvPolynomial (Fin 28) ℚ :=
  C (((lget 0 (lget [] (lget [] ce.Lint a) b) 0 : ℤ) : ℚ) / ce.DL - (min (lget 0 ce.wid a) (lget 0 ce.wid b) : ℚ) / 40) +
    ((ce.Gs.zipIdx).map fun gi =>
      C (((lget 0 (lget [] (lget [] ce.Lint a) b) (gi.2 + 1) : ℤ) : ℚ) / ce.DL) * X (fac gi.1)).sum
def q00 (ce : Cert) : MvPolynomial (Fin 28) ℚ :=
  C (-1) + C (dy ce.sig) * monomial (kd (lget ⟨0, 1, 0, []⟩ ce.coords ce.bq).code) 1 +
    ((ce.coords.zip ce.cq).map fun x => C (dy x.2) * monomial (kd x.1.code) 1).sum
def qexpC (ce : Cert) (j k : Fin 21) : MvPolynomial (Fin 28) ℚ :=
  if j = 0 ∧ k = 0 then q00 ce else if j ≠ 0 ∧ k ≠ 0 then qab ce (j - 1) (k - 1) else 0
def toProgramme (bd : Base) (ce : Cert) : Programme where
  nL := bd.nL
  L := bd.L
  nF := 28
  factor := bd.factor
  flen i := (flen16 i : ℚ) / 20
  ν := 21
  W := bd.W
  cval := cvalC ce
  Qexp := qexpC ce
  N := ce.coords.length
  key a := kd (ce.coords.get a).code
  K := 15
  detSpec := MarkedGram.basis15Spec
  nu c := (uRows ce c).length
  u c i := uP ((uRows ce c).get i).r.1
  nlb c := (locB ce c).length + 1
  nl c := nlC ce c
  locRow c := locRowC ce c
structure MomentHyp (bd : Base) (ce : Cert) : Prop where
  oval : ∀ a b : Fin ce.coords.length, a ≤ b →
    (toProgramme bd ce).Oval a b = ((lget (0, 0) (ce.coords.get a).orow (b - a)).1 : ℝ) *
      2 ^ (lget (0, 0) (ce.coords.get a).orow (b - a)).2 / ce.QO
  lmat : ∀ (i : Fin 15) (a : Fin ce.coords.length),
    (toProgramme bd ce).Lmat i a = ((lget 0 (lget [] ce.LN i) a : ℤ) : ℝ) / ce.QL
  dmat : ∀ i l : Fin 15, (toProgramme bd ce).Dmat i l = ((lget 0 (lget [] ce.DDN i) l : ℤ) : ℝ) / ce.QDD
  msq : ∀ nm ∈ ce.norms, nm.kind = 2 → (toProgramme bd ce).msq (kd nm.code) = (nm.pn : ℝ) / nm.qn
def dfltBlock : Block := ⟨0, Kind.mom, 0, 0, 0, 0, 0, [], []⟩
def dB : ℕ := 15
structure StructOK (ce : Cert) : Prop where
  z0 : ce.blocks ≠ [] ∧ (ce.blocks.headD dfltBlock).cls = 0 ∧ isMom (ce.blocks.headD dfltBlock) = true ∧
    (ce.blocks.headD dfltBlock).rest = [] ∧ (ce.blocks.headD dfltBlock).n = ce.coords.length ∧
    ce.Smom = (ce.blocks.headD dfltBlock).k * 2 ^ 64 ∧
    (ce.blocks.headD dfltBlock).groups.map (fun g => (g.lo, g.u.map (fun t => (t.neg, t.A, t.C)), g.rows)) =
      (ce.coords.zip ce.y1m).map (fun x => ((0 : ℕ), [(false, x.1.code, (0 : ℕ))], [x.2])) ∧
    ce.y1m.length = ce.coords.length
  mom : ∀ b ∈ ce.blocks, isMom b = true → 1 ≤ b.n ∧ b.n ≤ 1000 ∧ (∀ g ∈ b.groups ++ b.rest, g.lo = 0) ∧
    ((b.groups ++ b.rest).length + 1) ^ 2 * (8 * b.k * (b.n * 2 ^ 66)) ≤ OV
  loc : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.n ∧ b.n ≤ 1000 ∧ (lRows b).length ≤ 2 ^ 10 ∧ b.k ≤ 2 ^ 10 ∧
    (b.groups.length + 1) ^ 2 * 2 ^ 1000 ≤ OV
  codes : (∀ b ∈ ce.blocks, ∀ g ∈ b.groups ++ b.rest, ∀ t ∈ g.u, Small dB t.A ∧ Small dB t.C) ∧
    (∀ x ∈ ce.coords, Small dB x.code) ∧ (∀ nm ∈ ce.norms, Small dB nm.code) ∧ (∀ G ∈ ce.Gs, G < 28)
  first : (ce.coords.headD ⟨1, 0, 0, []⟩).code = 0
  orow : OrowOK ce.coords = true
  win : ce.DL % 400 = 0 ∧ 0 < ce.DL ∧ ce.wid.length = 20 ∧ (∀ w ∈ ce.wid, w ≤ 20) ∧ ce.Lint.length = 20 ∧
    (∀ r ∈ ce.Lint, r.length = 20 ∧ ∀ l ∈ r, l.length = ce.Gs.length + 1)
  lam : ∀ x ∈ ce.lam, 0 ≤ x.1
  dims : ce.LN.length = 15 ∧ (∀ r ∈ ce.LN, r.length = ce.coords.length) ∧ ce.DN.length = 15 ∧ (∀ r ∈ ce.DN, r.length = 15) ∧
    ce.DDN.length = 15 ∧ (∀ r ∈ ce.DDN, r.length = 15) ∧ 0 < ce.QO ∧ 0 < ce.QL ∧ 0 < ce.QD ∧ 0 < ce.QDD ∧
    0 < ce.Smom ∧ 0 < ce.Sloc
  even : ∀ nm ∈ ce.norms, nm.kind ≠ 2 →
    (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ia).orow ≠ [] ∧
    (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ib).orow ≠ [] ∧
    (∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ia).code i) ∧
      (∀ i : Fin 28, 2 ∣ kd (btGet ⟨0, 1, 0, []⟩ (mkBT 10 ⟨0, 1, 0, []⟩ ce.coords) 10 nm.ib).code i)
  lnb : ∀ r ∈ ce.LN, ∀ x ∈ r, x.natAbs < 2 ^ 380
  locK : ∀ b ∈ ce.blocks, isLoc b = true → 1 ≤ b.k
  mu : ∀ b ∈ ce.blocks, isLoc b = true → b.mu = b.cls + 1
  bq : ce.bq < ce.coords.length
  tot : (ce.blocks.map fun b => ((b.groups ++ b.rest).length + 1) ^ 2 *
    (8 * b.k * (b.n * 2 ^ 66) + (2 * ce.Gs.length + 1) * 2 ^ 937)).sum ≤ OV
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_ProgDef
section Src_Distinct67_MarkedPF_ProgExpand
open MvPolynomial
noncomputable section
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
variable (ι : Sym2 K24 → ℝ)
theorem expand_eq_of_subset (p : FPoly 28) (S : Finset ((Fin 28 ⊕ Fin 28) →₀ ℕ)) (h : p.support ⊆ S) :
    FPoly.expand ι p = ∑ m ∈ S, ((p.coeff m : ℚ) : ℝ) * ι (FPoly.pairOf m) := by
  unfold FPoly.expand
  refine Finset.sum_subset h fun m _ hm => ?_
  rw [notMem_support_iff.mp hm]; simp
theorem expand_add (p q : FPoly 28) : FPoly.expand ι (p + q) = FPoly.expand ι p + FPoly.expand ι q := by
  classical
  rw [expand_eq_of_subset ι (p + q) _ support_add, expand_eq_of_subset ι p (p.support ∪ q.support)
    Finset.subset_union_left, expand_eq_of_subset ι q (p.support ∪ q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [MvPolynomial.coeff_add]; push_cast; ring
theorem expand_zero : FPoly.expand ι (0 : FPoly 28) = 0 := by simp [FPoly.expand]
theorem expand_monomial (m : (Fin 28 ⊕ Fin 28) →₀ ℕ) (c : ℚ) :
    FPoly.expand ι (monomial m c) = (c : ℝ) * ι (FPoly.pairOf m) := by
  classical
  rw [expand_eq_of_subset ι _ {m} support_monomial_subset, Finset.sum_singleton, coeff_monomial, if_pos rfl]
theorem expand_smul (r : ℚ) (p : FPoly 28) : FPoly.expand ι (r • p) = (r : ℝ) * FPoly.expand ι p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [smul_monomial, expand_monomial, expand_monomial, smul_eq_mul]; push_cast; ring
  | add p q hp hq => rw [smul_add, expand_add, expand_add, hp, hq]; ring
theorem expand_sum {α : Type*} (l : List α) (F : α → FPoly 28) :
    FPoly.expand ι (l.map F).sum = (l.map fun a => FPoly.expand ι (F a)).sum := by
  induction l with
  | nil => simp [expand_zero]
  | cons a l ih => simp [expand_add, ih]
theorem swap_inj : Function.Injective (Sum.swap : Fin 28 ⊕ Fin 28 → Fin 28 ⊕ Fin 28) :=
  Sum.swap_leftInverse.injective
theorem pairOf_swap (m : (Fin 28 ⊕ Fin 28) →₀ ℕ) :
    FPoly.pairOf (m.mapDomain Sum.swap) = FPoly.pairOf m := by
  unfold FPoly.pairOf
  rw [Sym2.eq_swap]
  congr 1
  · ext i
    simp only [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]
    rw [show (Sum.inr i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inl i) from rfl,
      Finsupp.mapDomain_apply_of_injective swap_inj]
  · ext i
    simp only [Finsupp.sumFinsuppEquivProdFinsupp_apply, Finsupp.comapDomain_apply]
    rw [show (Sum.inl i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inr i) from rfl,
      Finsupp.mapDomain_apply_of_injective swap_inj]
theorem expand_conj (p : FPoly 28) : FPoly.expand ι (FPoly.conj p) = FPoly.expand ι p := by
  induction p using MvPolynomial.induction_on' with
  | monomial m c => rw [FPoly.conj, rename_monomial, expand_monomial, expand_monomial, pairOf_swap]
  | add p q hp hq =>
    rw [show FPoly.conj (p + q) = FPoly.conj p + FPoly.conj q from map_add _ _ _, expand_add, expand_add, hp, hq]
theorem expand_re (p : FPoly 28) : FPoly.expand ι (FPoly.re p) = FPoly.expand ι p := by
  rw [FPoly.re, expand_smul, expand_add, expand_conj]; push_cast; ring
theorem pairOf_monoK (A C : K24) :
    FPoly.pairOf (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) = s(A, C) := by
  unfold FPoly.pairOf; rw [Equiv.apply_symm_apply]
theorem expand_monoK (A C : K24) : FPoly.expand ι (monoK A C) = ι s(A, C) := by
  rw [monoK, expand_monomial, pairOf_monoK]; simp
theorem monoK_mul (A C A' C' : K24) : monoK A C * monoK A' C' = monoK (A + A') (C + C') := by
  unfold monoK
  rw [monomial_mul, one_mul]
  congr 1
  ext x
  rcases x with i | i <;>
    simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
theorem conj_monoK (A C : K24) : FPoly.conj (monoK A C) = monoK C A := by
  unfold FPoly.conj monoK
  rw [rename_monomial]
  have e : Finsupp.mapDomain Sum.swap (Finsupp.sumFinsuppEquivProdFinsupp.symm (A, C)) =
      Finsupp.sumFinsuppEquivProdFinsupp.symm (C, A) := by
    refine Finsupp.ext fun x => ?_
    rcases x with i | i
    · rw [show (Sum.inl i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inr i) from rfl,
        Finsupp.mapDomain_apply_of_injective swap_inj]
      simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
    · rw [show (Sum.inr i : Fin 28 ⊕ Fin 28) = Sum.swap (Sum.inl i) from rfl,
        Finsupp.mapDomain_apply_of_injective swap_inj]
      simp [Finsupp.sumFinsuppEquivProdFinsupp_symm_inl, Finsupp.sumFinsuppEquivProdFinsupp_symm_inr]
  rw [e]
theorem conj_smul (r : ℚ) (p : FPoly 28) : FPoly.conj (r • p) = r • FPoly.conj p := by
  unfold FPoly.conj; exact map_smul _ _ _
theorem conj_sum {α : Type*} (l : List α) (F : α → FPoly 28) :
    FPoly.conj (l.map F).sum = (l.map fun a => FPoly.conj (F a)).sum := by
  unfold FPoly.conj; rw [map_list_sum, List.map_map]; rfl
theorem tsg_mul (a b : UTerm) : tsg a * tsg b = sgn a b := by
  unfold tsg sgn
  rcases Bool.eq_false_or_eq_true a.neg with h | h <;> rcases Bool.eq_false_or_eq_true b.neg with h' | h' <;>
    simp [h, h']
theorem uP_mul_conj (u u' : List UTerm) :
    uP u * FPoly.conj (uP u') = (u.map fun a => (u'.map fun b =>
      ((sgn a b : ℤ) : ℚ) • monoK (kd a.A + kd b.C) (kd a.C + kd b.A)).sum).sum := by
  unfold uP
  rw [conj_sum, ← List.sum_map_mul_right]
  congr 1
  refine List.map_congr_left fun a _ => ?_
  rw [← List.sum_map_mul_left]
  congr 1
  refine List.map_congr_left fun b _ => ?_
  unfold termP
  rw [conj_smul, conj_monoK, smul_mul_smul_comm, monoK_mul, ← tsg_mul]
  push_cast
  rfl
theorem dp_tcode {a b : UTerm} (ha : Small dB a.A ∧ Small dB a.C) (hb : Small dB b.A ∧ Small dB b.C) :
    dp (tcode a b) = s(kd a.A + kd b.C, kd a.C + kd b.A) := by
  obtain ⟨h1, h1'⟩ := kd_add ha.1 hb.2 (by norm_num [dB])
  obtain ⟨h2, h2'⟩ := kd_add ha.2 hb.1 (by norm_num [dB])
  unfold tcode
  rw [dp_pc h1'.lt_PM h2'.lt_PM, h1, h2]
theorem expand_uEntry (u u' : List UTerm) (hu : ∀ t ∈ u, Small dB t.A ∧ Small dB t.C)
    (hu' : ∀ t ∈ u', Small dB t.A ∧ Small dB t.C) :
    FPoly.expand ι (FPoly.re (uP u * FPoly.conj (uP u'))) = Ent (fun n => ι (dp n)) u u' := by
  rw [expand_re, uP_mul_conj, expand_sum, Ent]
  congr 1
  refine List.map_congr_left fun a ha => ?_
  rw [expand_sum]
  congr 1
  refine List.map_congr_left fun b hb => ?_
  rw [expand_smul, expand_monoK, dp_tcode (hu a ha) (hu' b hb)]
  push_cast
  rfl
end Distinct67.MarkedPF
end
end Src_Distinct67_MarkedPF_ProgExpand
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
