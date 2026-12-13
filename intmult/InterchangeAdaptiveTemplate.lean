/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import InterchangeAdaptiveFamily
import OAI.Computability.NearSquareRoot.InterchangeTemplateSelect
import OAI.Computability.NearSquareRoot.InterchangeConfiguredBank
import OAI.Computability.NearSquareRoot.InterchangeROMRepairPRMatrix
import OAI.Computability.NearSquareRoot.InterchangeROMRepairCompiler
import OAI.Computability.SpaceSimulation.Evaluation.Field
import AdaptiveSharperLedger

/-! Effective selection of the exact adaptive-arity finite ROM template. -/

namespace OAI
namespace Computability
namespace NearSquareRoot

namespace Interchange.Template.Data

open Interchange InterchangeROMRepair Interchange.TemplateGeometry
  FlatAtlas MinorROM NumericMinor Interchange.StageKernel InterchangeROMRepair.Raw
  IntegerMultiplication.Port

/-- Encode a pinned stage witness into the finite ROM data consumed by the
existing effective stage compiler. The recorded arity is exactly `m`. -/
theorem exists_valid_from_stage {j threshold p k m b : ℕ} [Fact p.Prime]
    (hp : 2 < p) (hb : b.Prime) (hthreshold : threshold < b)
    (atlas : RectangleAtlas (nodeRectangles p k) (hammingReserve p k))
    (frame : RectangleAtlas.Frame atlas m b)
    (hm : 2 ≤ m)
    (hbank : bankWidth p k m < b)
    (budget : ((↑(TemplateCost.calls m (hammingReserve p k)
      (Fintype.card (HammingLabels p k)) (hammingLabelMatrix p (2^k)).rank
      (labelIncidence p k (Fact.out : p.Prime).pos) *
      BatchRows.groups b (bankWidth p k m)) : ℝ) / b +
      2 * hammingReserve p k) < (m : ℝ) ^ Generator.targetExponent j) :
    ∃ x : Data, x.Valid j threshold ∧ x.m = m ∧ x.p = p := by
  classical
  cases p with
  | zero => omega
  | succ p =>
  letI : Fact (p+1).Prime := inferInstance
  have odd : 2 < p + 1 := by omega
  let L := HammingLabels (p+1) k
  let B := HammingRectangleKey (p+1) k (Fact.out : (p+1).Prime).pos
  let n := Fintype.card L
  let t := Fintype.card B
  let e := Fintype.equivFin L
  let d := Fintype.equivFin B
  let r := nodeRectangles (p+1) k
  let ord := TemplateGeometry.rect e d r
  let bits := TemplateGeometry.maskBits ord
  let a := hammingReserve (p+1) k
  let h := (hammingLabelMatrix (p+1) (2^k)).rank
  let inc := labelIncidence (p+1) k (Fact.out : (p+1).Prime).pos
  have hlabels : Fintype.card L = ((2^k)^(2*(p+1)-1))^(2*(p+1)-1) := by
    simp [L, HammingLabels, Fintype.card_fun, Fintype.card_fin]
  have hlabels' : Fintype.card (HammingLabels (p+1) k) =
      ((2^k)^(2*(p+1)-1))^(2*(p+1)-1) := hlabels
  have repr : FlatAtlas.Represents bits ord := TemplateGeometry.represents_maskBits ord
  have native : TemplateMasks.MaskRepresents bits ord := fun s v w => (repr s v w).symm
  have deg (s : Bool) (u : Fin n) : TemplateMasks.degree bits n t s u ≤ inc :=
    (TemplateMasks.degree_eq bits ord native s u).trans_le
      (TemplateGeometry.card_hamming_incident e d s u)
  obtain ⟨ws, validW, _⟩ := AddressROM.complete hb.one_lt frame
  have vord := TemplateGeometry.valid_catalog e d r ws validW
  obtain ⟨charts, vcharts, _, _⟩ := FlatAtlas.exists_table_of_catalog repr hb.one_lt _ vord
  obtain ⟨c, hc⟩ := MinorROM.complete (hammingLabelMatrix (p+1) (2^k))
  have hmtrx : rectangleMatrix (K:=ZMod (p+1)) r = hammingLabelMatrix (p+1) (2^k) :=
    rectangleMatrix_hammingRectangle _ _
  have hnum : MinorROM.valid (Raw.interpret p n n (TemplateMasks.matrix bits n t))
      (TemplateGeometry.minor e c) = true := by
    rw [TemplateMasks.matrix_eq p n t bits ord native]
    exact TemplateGeometry.valid_rect_minor e d r c (hmtrx.symm ▸ hc)
  obtain ⟨rs, cs, mid, hr, hc', check⟩ := NumericMinor.exists_encoding _ _ hnum
  have hrows : 2 ≤ m := hm
  obtain ⟨tape, htape⟩ := Raw.exists_valid (Fact.out : (p+1).Prime) odd hrows
  have pos : 0 < n := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨fun _ _ => ⟨0, by positivity⟩⟩
  let x : Data := (([p+1, b, m, a, n, t, h, inc], bits), charts, rs, cs, mid, tape)
  have hbank' : x.width < b := by
    change TemplateCost.width m n < b
    rw [TemplateCost.width_eq]
    simpa [bankWidth, a, n, L, hammingReserve] using hbank
  have cost_bound : ((↑(x.calls * BatchRows.groups x.b x.width) : ℝ) / x.b +
      2 * x.a) < (m : ℝ) ^ Generator.targetExponent j := by
    rw [hlabels'] at budget
    simpa [Data.calls, Data.header, Data.b, Data.a, Data.width, x,
      TemplateCost.width_eq, bankWidth, a, n, h, inc, hlabels] using budget
  refine ⟨x, ?_, rfl, ?_⟩
  have fields : x.p.Prime ∧ 2 < x.p ∧ x.b.Prime ∧ threshold < x.b ∧ x.width < x.b ∧
      2 ≤ x.m ∧ 0 < x.labels ∧ x.row.length = x.rank ∧ x.col.length = x.rank := by
    change (p+1).Prime ∧ 2 < p+1 ∧ b.Prime ∧ threshold < b ∧ x.width < b ∧
      2 ≤ x.m ∧ 0 < x.labels ∧ x.row.length = x.rank ∧ x.col.length = x.rank
    simp only [x, Data.header, Data.width, Data.m, Data.labels, Data.row,
      Data.col, Data.rank, Data.p, Data.b]
    exact ⟨Fact.out, hp, hb, hthreshold, hbank', hrows, pos, hr, hc'⟩
  have degree : x.degreeChecks := by
    dsimp [Data.degreeChecks, x, Data.mask, Data.labels, Data.rectangles, Data.inc]
    exact ⟨fun v hv => deg false ⟨v, hv⟩, fun v hv => deg true ⟨v, hv⟩⟩
  have minor : NumericMinor.laws x.modulusIndex x.labels x.rank x.labelMatrix
      (Raw.read x.rank x.middle) x.row x.col := check
  have chart : FlatAtlas.valid x.b x.a x.m x.labels x.rectangles x.mask x.chart = true := by
    simpa [Data.header, Data.b, Data.a, Data.m, Data.labels, Data.rectangles,
      Data.mask, Data.chart, x, a, n, t, bits] using vcharts
  have repair : Raw.Valid x.modulusIndex (Raw.rowCount x.m) (Raw.checkCount x.m) x.m
      (Sizes.pencilOrder x.m) (Raw.halfCode x.modulusIndex) x.repair := by
    simpa [Data.header, Data.modulusIndex, Data.m, Data.repair, Data.p, x] using htape
  have accepted : TemplateCost.accept j x.m x.a x.b x.width x.calls = true := by
    exact (TemplateCost.accept_iff j x.m x.a x.b x.width x.calls hb.pos).2 cost_bound
  · exact ⟨fields, degree, minor, chart, repair, accepted⟩
  · simp [x, Data.p, Data.header]

end Interchange.Template.Data

namespace AdaptiveTape

open Asymptotics Filter NearSquareRoot.Interchange NearSquareRoot.Interchange.StageKernel
  Interchange.Template.Data OAI.LinearAlgebra.FiniteFourier
  IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Loom
  IntegerMultiplication.Strip IntegerMultiplication.Adic
  NearSquareRoot.InterchangeAddress NearSquareRoot.InterchangeSpace

/-- Deterministic bounded prime selection for an integer scale. It is the
`Scan.pick` search from the pinned field evaluator, so it examines only the
Bertrand interval rather than searching an unbounded ROM enumeration. -/
def adaptivePrimeAtScale (s : ℕ) : ℕ :=
  Fifths.Scan.pick (Fifths.Modulus.accepted (s-1))
    (Fifths.Modulus.rangeSize (s-1))

theorem adaptivePrimeAtScale_spec {s : ℕ} (hs : 1 ≤ s) :
    s < adaptivePrimeAtScale s ∧ adaptivePrimeAtScale s ≤ 2*s ∧
      (adaptivePrimeAtScale s).Prime := by
  have hfound := Fifths.Modulus.found (s-1)
  have hacc := (Bool.and_eq_true _ _).mp hfound.2
  have hl : s < adaptivePrimeAtScale s := by
    simpa [adaptivePrimeAtScale, Fifths.Modulus.accepted,
      Nat.sub_add_cancel hs] using hacc.1
  have hu : adaptivePrimeAtScale s < Fifths.Modulus.rangeSize (s-1) := by
    simpa [adaptivePrimeAtScale] using hfound.1
  have hp : (adaptivePrimeAtScale s).Prime := by
    simpa [adaptivePrimeAtScale] using
      (Fifths.Modulus.isPrime_iff _).mp hacc.2
  constructor
  · exact hl
  constructor
  · dsimp [Fifths.Modulus.rangeSize] at hu ⊢
    omega
  · exact hp

private def adaptiveScaleFloorRoot (n : ℕ) : ℕ :=
  Nat.findGreatest (fun s => s^3 ≤ n) (n+1)

private theorem adaptiveScaleFloorRoot_le_bound (n : ℕ) :
    adaptiveScaleFloorRoot n ≤ n+1 := Nat.findGreatest_le _

private theorem adaptiveScaleFloorRoot_spec (n : ℕ) :
    adaptiveScaleFloorRoot n ^ 3 ≤ n := by
  unfold adaptiveScaleFloorRoot
  exact Nat.findGreatest_spec (m:=0) (P:=fun s : ℕ => s^3 ≤ n) (n:=n+1)
    (by omega) (by omega)

private theorem adaptiveScaleFloorRoot_le_self (n : ℕ) :
    adaptiveScaleFloorRoot n ≤ n := by
  have hb := adaptiveScaleFloorRoot_le_bound n
  by_contra! hn
  have heq : adaptiveScaleFloorRoot n = n+1 := by omega
  have hp : (n+1)^3 ≤ adaptiveScaleFloorRoot n^3 :=
    Nat.pow_le_pow_left (by omega) 3
  have hp2 : n+1 ≤ (n+1)^3 := by
    calc
      n+1 = (n+1)*1 := by omega
      _ ≤ (n+1)*(n+1)^2 := Nat.mul_le_mul_left _ (by
        have hz : 0 < (n+1)^2 := by positivity
        omega)
      _ = (n+1)^3 := by ring
  have hspec := adaptiveScaleFloorRoot_spec n
  rw [heq] at hp hspec
  omega

/-- Least integer cube root, found by a bounded search through `n+1`.
Unlike an unbounded `Nat.find`, this is a deterministic finite search over a
decidable predicate. Its input is the integer approximation to `t/log(2+t)`. -/
@[irreducible] def adaptiveScaleRoot (n : ℕ) : ℕ :=
  let f := adaptiveScaleFloorRoot n
  if f^3 = n then f else f+1

theorem adaptiveScaleRoot_bounds (n : ℕ) :
    n ≤ adaptiveScaleRoot n ^ 3 ∧ adaptiveScaleRoot n ≤ n+1 := by
  let f := adaptiveScaleFloorRoot n
  have hf : f^3 ≤ n := by simpa [f] using adaptiveScaleFloorRoot_spec n
  have hfb : f ≤ n+1 := by simpa [f] using adaptiveScaleFloorRoot_le_bound n
  have hfn : f ≤ n := by simpa [f] using adaptiveScaleFloorRoot_le_self n
  by_cases heq : f^3 = n
  · constructor
    · simp [adaptiveScaleRoot, f, heq]
    · simpa [adaptiveScaleRoot, f, heq] using hfn.trans (Nat.le_succ n)
  · have hstrict : f^3 < n := by omega
    have hnextBound : f+1 ≤ n+1 := by omega
    have hnext : ¬ (f+1)^3 ≤ n := by
      intro hh
      have hmax : f+1 ≤ Nat.findGreatest (fun s : ℕ => s^3 ≤ n) (n+1) :=
        Nat.le_findGreatest (P:=fun s : ℕ => s^3 ≤ n) hnextBound hh
      have hle : f+1 ≤ f := by simpa [f, adaptiveScaleFloorRoot] using hmax
      omega
    have hgt : n < (f+1)^3 := by omega
    constructor
    · simpa [adaptiveScaleRoot, f, heq] using hgt.le
    · simpa [adaptiveScaleRoot, f, heq] using hnextBound

/-- Minimality of the executable cube-root search also bounds its predecessor,
which yields the sharp `s^3 ≤ 8n` scale needed by the quantitative prime
schedule. -/
theorem adaptiveScaleRoot_predecessor {n : ℕ} (hn : 0 < n) :
    (adaptiveScaleRoot n - 1)^3 < n := by
  let f := adaptiveScaleFloorRoot n
  have hf : f^3 ≤ n := by simpa [f] using adaptiveScaleFloorRoot_spec n
  by_cases heq : f^3 = n
  · have hpos : 0 < f := by
      by_contra h
      have hz : f=0 := by omega
      rw [hz] at heq
      simp at heq
      omega
    have hlt : f-1 < f := Nat.sub_lt hpos (by omega)
    have hp := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
    simpa [adaptiveScaleRoot, f, heq] using hp
  · have hs : f^3 < n := by omega
    simpa [adaptiveScaleRoot, f, heq] using hs

theorem adaptiveScaleRoot_cube_upper (n : ℕ) :
    adaptiveScaleRoot n ^ 3 ≤ 8*n := by
  let s := adaptiveScaleRoot n
  by_cases hn : n = 0
  · subst n
    have hs : s = 0 := by
      simp [s, adaptiveScaleRoot, adaptiveScaleFloorRoot]
    simp [s, hs]
  · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hpred := adaptiveScaleRoot_predecessor hnpos
    by_cases hs2 : 2 ≤ s
    · have hlower : s ≤ 2*(s-1) := by omega
      calc
        s^3 ≤ (2*(s-1))^3 := Nat.pow_le_pow_left hlower 3
        _ = 8*(s-1)^3 := by ring
        _ ≤ 8*n := Nat.mul_le_mul_left 8 hpred.le
    · have hsle : s ≤ 1 := by omega
      have hsmall : s^3 ≤ 1 := by
        calc
          s^3 ≤ 1^3 := Nat.pow_le_pow_left hsle 3
          _ = 1 := by norm_num
      exact hsmall.trans (by omega)

/-- Integer arity scale for width `w`: take a cube root of the log-width
divided by its secondary logarithm, then use the pinned bounded top-down
prime scan in that scale band. -/
def adaptivePrimeForWidth (w : ℕ) : ℕ :=
  adaptivePrimeAtScale (max 3 (adaptiveScaleRoot
    (Nat.log 2 (2+w) / Nat.log 2 (2+Nat.log 2 (2+w)))))

theorem adaptivePrimeForWidth_spec (w : ℕ) :
    let s := max 3 (adaptiveScaleRoot
      (Nat.log 2 (2+w) / Nat.log 2 (2+Nat.log 2 (2+w))))
    s < adaptivePrimeForWidth w ∧ adaptivePrimeForWidth w ≤ 2*s ∧
      (adaptivePrimeForWidth w).Prime := by
  dsimp only [adaptivePrimeForWidth]
  let s := max 3 (adaptiveScaleRoot
    (Nat.log 2 (2+w) / Nat.log 2 (2+Nat.log 2 (2+w))))
  have hs : 1 ≤ s := by dsimp [s]; omega
  simpa [s] using adaptivePrimeAtScale_spec hs

/-- Select the Hamming-field prime from the arity of this frame, rather than
from its ambient record width. The Section 3 radix exponent is driven by
`log m`; this choice balances its `log(m)/p` and `p^2 log p` charges. -/
def adaptivePrimeForArity (m : ℕ) : ℕ := adaptivePrimeForWidth m

theorem adaptivePrimeForArity_spec (m : ℕ) :
    let t := Nat.log 2 (2+m)
    let s := max 3 (adaptiveScaleRoot (t / Nat.log 2 (2+t)))
    s < adaptivePrimeForArity m ∧ adaptivePrimeForArity m ≤ 2*s ∧
      (adaptivePrimeForArity m).Prime := by
  simpa [adaptivePrimeForArity] using adaptivePrimeForWidth_spec m

/-- The selected prime is cubic-root scale in the binary logarithm of the
arity. This is the integer estimate that controls the dominant `p² log p`
term in the normalized native ledger. -/
theorem adaptivePrimeForArity_cube_bound (m : ℕ) :
    let t := Nat.log 2 (2+m)
    adaptivePrimeForArity m ^ 3 ≤
      216 + 64 * (t / Nat.log 2 (2+t)) := by
  let t := Nat.log 2 (2+m)
  let n := t / Nat.log 2 (2+t)
  let s := max 3 (adaptiveScaleRoot n)
  have hs3 : s^3 ≤ 27 + 8*n := by
    by_cases hr : adaptiveScaleRoot n ≤ 3
    · rw [show s = 3 by simp [s, hr]]
      norm_num
    · have hr' : 3 ≤ adaptiveScaleRoot n := by omega
      rw [show s = adaptiveScaleRoot n by simp [s, hr']]
      have hc := adaptiveScaleRoot_cube_upper n
      omega
  have hp : adaptivePrimeForArity m ≤ 2*s := by
    simpa [t, s, n] using (adaptivePrimeForArity_spec m).2.1
  calc
    adaptivePrimeForArity m ^ 3 ≤ (2*s)^3 := Nat.pow_le_pow_left hp 3
    _ = 8*s^3 := by ring
    _ ≤ 8*(27+8*n) := Nat.mul_le_mul_left 8 hs3
    _ = 216 + 64 * (t / Nat.log 2 (2+t)) := by
      simp [n]
      ring

/-- The selected prime is at least the cube-root scale as well: this
two-sided arity estimate is the exact balancing input for `t/p` versus
`p² log p`. -/
theorem adaptivePrimeForArity_cube_lower (m : ℕ) :
    let t := Nat.log 2 (2+m)
    t / Nat.log 2 (2+t) ≤ adaptivePrimeForArity m ^ 3 := by
  let t := Nat.log 2 (2+m)
  let n := t / Nat.log 2 (2+t)
  let s := max 3 (adaptiveScaleRoot n)
  have hs : s ≤ adaptivePrimeForArity m := by
    simpa [t, n, s] using (adaptivePrimeForArity_spec m).1.le
  have hn : n ≤ s^3 := by
    dsimp [s, n]
    exact (adaptiveScaleRoot_bounds _).1.trans
      (Nat.pow_le_pow_left (le_max_right 3 _) 3)
  calc
    n ≤ s^3 := hn
    _ ≤ adaptivePrimeForArity m ^ 3 := Nat.pow_le_pow_left hs 3

/-- A coarse linear upper bound for the selected prime in terms of the
arity bit length. The sharper cube estimate remains available above. -/
theorem adaptivePrimeForArity_le_four_log {m : ℕ} (hm : 2 ≤ m) :
    adaptivePrimeForArity m ≤ 4 * Nat.log 2 (2+m) := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  have ht : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hL : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
  have hcube := adaptivePrimeForArity_cube_bound m
  dsimp [t] at hcube
  have hcube' : adaptivePrimeForArity m^3 ≤ 216+64*t := by
    calc
      _ ≤ 216+64*(t/L) := by exact hcube
      _ ≤ 216+64*t := by
        apply Nat.add_le_add_left
        exact Nat.mul_le_mul_left 64 (Nat.div_le_self _ _)
  have htsq : 4 ≤ t^2 := by nlinarith [ht]
  have ht3 : 4*t ≤ t^3 := by
    calc
      4*t ≤ t^2*t := Nat.mul_le_mul_right t htsq
      _ = t^3 := by ring
  have hbig : 216+64*t ≤ (4*t)^3 := by
    have hlin : 216+64*t ≤ 256*t := by omega
    calc
      216+64*t ≤ 256*t := hlin
      _ = 64*(4*t) := by ring
      _ ≤ 64*t^3 := Nat.mul_le_mul_left 64 ht3
      _ = (4*t)^3 := by ring
  by_contra hnot
  have hlt : 4*t < adaptivePrimeForArity m := by omega
  have hpowlt := Nat.pow_lt_pow_left hlt (by decide : 3 ≠ 0)
  omega

/-- The prime-size logarithm is controlled by the secondary arity logarithm;
this is used when bounding the rank-saving charge in the radix exponent. -/
theorem adaptivePrimeForArity_clog_two_mul {m : ℕ} (hm : 2 ≤ m) :
    Nat.clog 2 (2*adaptivePrimeForArity m) ≤
      Nat.log 2 (2+Nat.log 2 (2+m)) + 5 := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  have ht : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hp := adaptivePrimeForArity_le_four_log hm
  have hbase : 2+t ≤ 2^(L+1) := by
    dsimp [L]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2+t)).le
  have harg : 2*adaptivePrimeForArity m ≤ 16*(2+t) := by
    calc
      2*adaptivePrimeForArity m ≤ 2*(4*t) := by
        simpa [t] using Nat.mul_le_mul_left 2 hp
      _ = 8*t := by ring
      _ ≤ 16*(2+t) := by omega
  have hpow : 16*(2+t) ≤ 2^(L+5) := by
    calc
      16*(2+t) ≤ 16*2^(L+1) := Nat.mul_le_mul_left 16 hbase
      _ = 2^(L+5) := by
        rw [show 16 = 2^4 by norm_num, ← pow_add]
        congr 1
        omega
  exact (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (harg.trans hpow)

private theorem natLog_le_clogTwo {n : ℕ} (hn : 0 < n) :
    Nat.log 2 n ≤ Nat.clog 2 n := by
  have hl := Nat.pow_log_le_self 2 hn.ne'
  have hc := Nat.le_pow_clog (by decide : 1 < 2) n
  have hp : 2^(Nat.log 2 n) ≤ 2^(Nat.clog 2 n) := hl.trans hc
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp

private theorem natLog_two_add_le_self {t : ℕ} (ht : 2 ≤ t) :
    Nat.log 2 (2+t) ≤ t := by
  have hp : 2+t ≤ 2^t := by
    induction t, ht using Nat.le_induction with
    | base => norm_num
    | succ t ht ih =>
      calc
        2+(t+1) ≤ 2*(2+t) := by omega
        _ ≤ 2*2^t := Nat.mul_le_mul_left 2 ih
        _ = 2^(t+1) := by rw [pow_succ]; ring
  calc
    Nat.log 2 (2+t) ≤ Nat.log 2 (2^t) :=
      Nat.log_mono_right (b:=2) hp
    _ = t := by simp

/-- The floor in the selected cube-root scale loses at most one logarithmic
unit, so the arity bit length is at most twice `p³` times its secondary log. -/
theorem adaptivePrimeForArity_cube_secondary_lower {m : ℕ} (hm : 2 ≤ m) :
    Nat.log 2 (2+m) ≤
      2*(adaptivePrimeForArity m)^3 *
        Nat.log 2 (2+Nat.log 2 (2+m)) := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  have ht : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hL : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
  have hLpos : 0 < L := by omega
  have hcube := adaptivePrimeForArity_cube_lower m
  have hq : t/L ≤ (adaptivePrimeForArity m)^3 := by
    simpa [t,L] using hcube
  have hdiv : L*(t/L) + t%L = t := Nat.div_add_mod t L
  have hrem : t%L < L := Nat.mod_lt _ hLpos
  have hp3pos : 0 < (adaptivePrimeForArity m)^3 :=
    Nat.pow_pos (adaptivePrimeForArity_spec m).2.2.pos
  have hqadd : t/L+1 ≤ 2*(adaptivePrimeForArity m)^3 := by omega
  calc
    t = L*(t/L)+t%L := hdiv.symm
    _ = t/L*L+t%L := by ring
    _ ≤ t/L*L+L := Nat.add_le_add_left hrem.le _
    _ = (t/L+1)*L := by ring
    _ ≤ 2*(adaptivePrimeForArity m)^3*L := Nat.mul_le_mul_right L hqadd

/-- The full coefficient in the pinned Hamming rank-saving inequality. -/
def adaptiveRankSavingConstant (p : ℕ) : ℕ :=
  (1 + (2*p-1)^(p-1))^(p^2)

/-- A coarse but explicit bit-length bound on the oversampling constant.  It
is the quantitative input needed when converting the adaptive radix window
to logarithmic call bounds; in particular it prevents hiding a p-dependent
rank constant inside O(1). -/
theorem adaptiveRankSavingConstant_le_pow2 (p : ℕ) [Fact p.Prime] :
    adaptiveRankSavingConstant p ≤
      2 ^ (p^2 * (1 + (p-1) * (Nat.log 2 (2*p) + 1))) := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hx : 2*p-1 ≤ 2*p := Nat.sub_le _ _
  have hpow : 2*p < 2 ^ (Nat.log 2 (2*p) + 1) := by
    simpa [Nat.succ_eq_add_one, pow_succ] using
      (Nat.lt_pow_succ_log_self (b:=2) Nat.one_lt_two (2*p))
  have hx' : 2*p-1 ≤ 2 ^ (Nat.log 2 (2*p) + 1) := hx.trans hpow.le
  have hpow' := Nat.pow_le_pow_left hx' (p-1)
  have hbase : 1 + (2*p-1)^(p-1) ≤
      2 ^ (1 + (p-1) * (Nat.log 2 (2*p) + 1)) := by
    have hnonzero : 0 < (2*p-1)^(p-1) := by
      apply Nat.pow_pos
      omega
    calc
      1 + (2*p-1)^(p-1) ≤ 2 * (2*p-1)^(p-1) := by omega
      _ ≤ 2 * (2 ^ (Nat.log 2 (2*p) + 1))^(p-1) :=
        Nat.mul_le_mul_left 2 hpow'
      _ = 2 ^ (1 + (p-1) * (Nat.log 2 (2*p) + 1)) := by
        calc
          2 * (2 ^ (Nat.log 2 (2*p) + 1))^(p-1) =
              2^1 * 2^((Nat.log 2 (2*p) + 1)*(p-1)) := by
                rw [← pow_mul]
                norm_num
          _ = 2 ^ (1 + (p-1) * (Nat.log 2 (2*p) + 1)) := by
            rw [← pow_add]
            congr 1
            ring
  calc
    adaptiveRankSavingConstant p =
        (1 + (2*p-1)^(p-1))^(p^2) := rfl
    _ ≤ (2 ^ (1 + (p-1) * (Nat.log 2 (2*p) + 1)))^(p^2) :=
      Nat.pow_le_pow_left hbase (p^2)
    _ = 2 ^ (p^2 * (1 + (p-1) * (Nat.log 2 (2*p) + 1))) := by
      rw [pow_mul]
      ring

/-- The dyadic oversampling changes the input logarithm by at most the
explicit p-dependent rank constant. This is the key bridge from the radix
window to the (pk+p^2\log k) call envelope. -/
theorem adaptive_rank_mass_log_bound {p m : ℕ} [Fact p.Prime] :
    Nat.log 2 (m * adaptiveRankSavingConstant p) ≤
      Nat.log 2 m + 1 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1)) := by
  let A := Nat.log 2 m + 1
  let B := p^2 * (1 + (p-1) * (Nat.log 2 (2*p) + 1))
  have hm : m ≤ 2^A := by
    dsimp [A]
    exact (Nat.lt_pow_succ_log_self (b:=2) Nat.one_lt_two m).le
  have hc : adaptiveRankSavingConstant p ≤ 2^B := by
    exact adaptiveRankSavingConstant_le_pow2 p
  have hprod : m * adaptiveRankSavingConstant p ≤ 2^(A+B) := by
    calc
      m * adaptiveRankSavingConstant p ≤ 2^A * 2^B := Nat.mul_le_mul hm hc
      _ = 2^(A+B) := by rw [← pow_add]
  have hlog := Nat.log_mono_right (b:=2) hprod
  calc
    Nat.log 2 (m * adaptiveRankSavingConstant p) ≤ Nat.log 2 (2^(A+B)) := hlog
    _ = A+B := by rw [Nat.log_pow]; norm_num
    _ = Nat.log 2 m + 1 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1)) := by rfl

/-- Explicit dyadic exponent: the selected q is the least dyadic scale whose
`p^2`-th power absorbs both the current arity and the complete rank-saving
constant. -/
def adaptiveLabelRadixExponent (p m : ℕ) : ℕ :=
  labelRadixExponent (m * adaptiveRankSavingConstant p) (p^2)

/-- The three integer parameters of one adaptive native frame. All data
fields are computable: the prime comes from the pinned bounded `Scan.pick`
Bertrand search, and the final field is the least dyadic exponent for the
oversampled label mass. -/
structure AdaptiveNativeSchedule (parameter width : ℕ) where
  arity : ℕ
  arity_eq : arity = _root_.AdaptiveTape.interchangeArity parameter width
  prime : ℕ
  prime_eq : prime = adaptivePrimeForArity arity
  prime_cert : prime.Prime
  radixExponent : ℕ
  radixExponent_eq : radixExponent = adaptiveLabelRadixExponent prime arity

/-- Executable selector for the local arity, Hamming prime, and radix. -/
def adaptiveNativeSchedule (parameter width : ℕ) : AdaptiveNativeSchedule parameter width := by
  let m := _root_.AdaptiveTape.interchangeArity parameter width
  let p := adaptivePrimeForArity m
  refine ⟨m, rfl, p, rfl, ?_, adaptiveLabelRadixExponent p m, rfl⟩
  exact (adaptivePrimeForArity_spec m).2.2

/-- Proof-free data projection of the local schedule.  Keeping the executable
triple separate makes its computation independent of the proof field in
`AdaptiveNativeSchedule`. -/
def adaptiveNativeScheduleData (parameter width : ℕ) : ℕ × ℕ × ℕ :=
  let m := _root_.AdaptiveTape.interchangeArity parameter width
  let p := adaptivePrimeForArity m
  (m, p, adaptiveLabelRadixExponent p m)

theorem adaptiveNativeScheduleData_eq (parameter width : ℕ) :
    adaptiveNativeScheduleData parameter width =
      ((adaptiveNativeSchedule parameter width).arity,
        (adaptiveNativeSchedule parameter width).prime,
        (adaptiveNativeSchedule parameter width).radixExponent) := rfl

theorem adaptiveNativeSchedule_arity (parameter width : ℕ) :
    (adaptiveNativeSchedule parameter width).arity =
      _root_.AdaptiveTape.interchangeArity parameter width :=
  (adaptiveNativeSchedule parameter width).arity_eq

theorem adaptiveNativeSchedule_prime (parameter width : ℕ) :
    (adaptiveNativeSchedule parameter width).prime.Prime :=
  (adaptiveNativeSchedule parameter width).prime_cert

theorem adaptiveNativeSchedule_radix (parameter width : ℕ) :
    (adaptiveNativeSchedule parameter width).radixExponent =
      adaptiveLabelRadixExponent
        (adaptiveNativeSchedule parameter width).prime
        (adaptiveNativeSchedule parameter width).arity :=
  (adaptiveNativeSchedule parameter width).radixExponent_eq

/-- The chosen dyadic alphabet absorbs the arity and the entire pinned
rank-saving constant, while remaining within one radix decade. -/
theorem adaptive_radix_power_window {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    let q := 2 ^ adaptiveLabelRadixExponent p m
    m * adaptiveRankSavingConstant p ≤ q^(p^2) ∧
      q^(p^2) < 2^(p^2) * (m * adaptiveRankSavingConstant p) := by
  dsimp only
  let c := adaptiveRankSavingConstant p
  let d := p^2
  let e := labelRadixExponent (m*c) d
  let q := 2^e
  have hc : 0 < c := by dsimp [c, adaptiveRankSavingConstant]; positivity
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : 0 < d := by dsimp [d]; positivity
  have hmc : 2 ≤ m*c := by nlinarith
  have h := labelRadixExponent_spec hmc hd
  simpa [c,d,e,q,adaptiveRankSavingConstant] using ⟨h.1,h.2.1⟩

/-- The selected exponent is bounded directly by the bit length of the
oversampled label mass. This is the useful upper side of the dyadic schedule;
the other side is `adaptive_radix_power_window`. -/
theorem adaptive_radix_exponent_le_log {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    adaptiveLabelRadixExponent p m ≤
      Nat.log 2 (m * adaptiveRankSavingConstant p) / p^2 + 1 := by
  let M := m * adaptiveRankSavingConstant p
  have hM : 2 ≤ M := by
    calc
      2 ≤ m := hm
      _ ≤ M := by
        dsimp [M]
        exact Nat.le_mul_of_pos_right m (by
          dsimp [adaptiveRankSavingConstant]
          positivity)
  have hlog : Nat.log 2 (M-1) ≤ Nat.log 2 M := by
    simpa only [Nat.log2_eq_log_two] using
      (Nat.log_mono_right (b:=2) (by omega : M-1 ≤ M))
  have hdiv : Nat.log 2 (M-1) / p^2 ≤ Nat.log 2 M / p^2 :=
    Nat.div_le_div_right hlog
  simpa [adaptiveLabelRadixExponent, labelRadixExponent, M,
    Nat.log2_eq_log_two] using Nat.add_le_add_right hdiv 1

/-- The actual schedule's dyadic exponent is bounded by the arity bits plus
the explicit p-dependent oversampling charge. -/
theorem adaptive_radix_exponent_le_selector {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) :
    adaptiveLabelRadixExponent p m ≤
      (Nat.log 2 m + 1 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1))) / p^2 + 1 := by
  have hk := adaptive_radix_exponent_le_log (p:=p) (m:=m) hm
  have hmass := adaptive_rank_mass_log_bound (p:=p) (m:=m)
  exact hk.trans (Nat.add_le_add_right
    (Nat.div_le_div_right hmass) 1)

/-- Multiplying the radix bound by its `p²` denominator removes the quotient
rounding loss. -/
theorem adaptive_radix_square_exponent_bound {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) :
    p^2 * adaptiveLabelRadixExponent p m ≤
      Nat.log 2 (m * adaptiveRankSavingConstant p) + p^2 := by
  have hk := adaptive_radix_exponent_le_log (p:=p) (m:=m) hm
  have hmul := Nat.mul_le_mul_left (p^2) hk
  calc
    _ ≤ p^2 * (Nat.log 2 (m * adaptiveRankSavingConstant p) / p^2 + 1) := hmul
    _ = (Nat.log 2 (m * adaptiveRankSavingConstant p) / p^2) * p^2 + p^2 := by ring
    _ ≤ Nat.log 2 (m * adaptiveRankSavingConstant p) + p^2 := by
      exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _

/-- Multiplication by p cancels one factor of the radix denominator. This
is the dominant q-power term in the logarithm of the Section 3 call factor. -/
theorem adaptive_radix_pk_bound {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    p * adaptiveLabelRadixExponent p m ≤
      (Nat.log 2 m + 1 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1)) + p^2) / p := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hradix := adaptive_radix_square_exponent_bound (p:=p) (m:=m) hm
  have hmass := adaptive_rank_mass_log_bound (p:=p) (m:=m)
  have hupper : p^2 * adaptiveLabelRadixExponent p m ≤
      Nat.log 2 m + 1 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1)) + p^2 := by
    exact hradix.trans (Nat.add_le_add_right hmass _)
  apply (Nat.le_div_iff_mul_le hp).2
  calc
    (p * adaptiveLabelRadixExponent p m) * p =
        p^2 * adaptiveLabelRadixExponent p m := by ring
    _ ≤ Nat.log 2 m + 1 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1)) + p^2 := hupper

/-- A coarser exponent estimate, useful for the incidence polynomial: k is
at most the input bit length plus the full explicit rank-saving bit charge. -/
theorem adaptive_radix_exponent_coarse {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) :
    adaptiveLabelRadixExponent p m ≤
      Nat.log 2 m + 2 + p^2 * (1 + (p-1) * (Nat.log 2 (2*p) + 1)) := by
  have hk := adaptive_radix_exponent_le_log (p:=p) (m:=m) hm
  have hmass := adaptive_rank_mass_log_bound (p:=p) (m:=m)
  have hdiv : Nat.log 2 (m * adaptiveRankSavingConstant p) / p^2 ≤
      Nat.log 2 (m * adaptiveRankSavingConstant p) := Nat.div_le_self _ _
  calc
    adaptiveLabelRadixExponent p m ≤
        Nat.log 2 (m * adaptiveRankSavingConstant p) / p^2 + 1 := hk
    _ ≤ Nat.log 2 (m * adaptiveRankSavingConstant p) + 1 :=
      Nat.add_le_add_right hdiv 1
    _ ≤ Nat.log 2 m + 1 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1)) + 1 :=
      Nat.add_le_add_right hmass 1
    _ = Nat.log 2 m + 2 + p^2 *
        (1 + (p-1) * (Nat.log 2 (2*p) + 1)) := by omega

/-- The selected Hamming radix exponent stays linear in the arity bit length.
This coarse bound is used only to replace the incidence logarithm by the
secondary logarithm. -/
theorem adaptiveNativeRadixExponent_le_two_thousand_log {m : ℕ}
    (hm : 2 ≤ m) :
    adaptiveLabelRadixExponent (adaptivePrimeForArity m) m ≤
      2000*Nat.log 2 (2+m) := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  let p := adaptivePrimeForArity m
  have ht : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hL : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
  have hLle : L ≤ t+2 := by
    dsimp [L]
    calc
      Nat.log 2 (2+t) ≤ 2^(Nat.log 2 (2+t)) :=
        Nat.le_of_lt (Nat.lt_two_pow_self (n := Nat.log 2 (2+t)))
      _ ≤ 2+t := Nat.pow_log_le_self 2 (by omega : 2+t ≠ 0)
      _ = t+2 := by omega
  have hp3 := adaptivePrimeForArity_cube_bound m
  have hp3' : p^3 ≤ 216+64*(t/L) := by simpa [p,t,L] using hp3
  have hpc := adaptivePrimeForArity_clog_two_mul hm
  have hpc' : Nat.clog 2 (2*p) ≤ L+5 := by simpa [p,t,L] using hpc
  have hpFact : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  letI : Fact p.Prime := hpFact
  have hlogp : Nat.log 2 (2*p) ≤ L+5 :=
    natLog_le_clogTwo (by
      have hpge := hpFact.out.two_le
      omega) |>.trans hpc'
  have hk := adaptive_radix_exponent_coarse (p:=p) (m:=m) hm
  have hfactor : 1+(p-1)*(Nat.log 2 (2*p)+1) ≤ p*(L+8) := by
    have hu : Nat.log 2 (2*p)+1 ≤ L+7 := by omega
    calc
      1+(p-1)*(Nat.log 2 (2*p)+1) ≤ 1+(p-1)*(L+7) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (p-1) hu) 1
      _ ≤ 1+p*(L+7) := Nat.add_le_add_left
        (Nat.mul_le_mul_right (L+7) (Nat.sub_le p 1)) 1
      _ ≤ p*(L+8) := by nlinarith [hpFact.out.two_le]
  have hcharge : p^2*(1+(p-1)*(Nat.log 2 (2*p)+1)) ≤ p^3*(L+8) := by
    calc
      _ ≤ p^2*(p*(L+8)) := Nat.mul_le_mul_left (p^2) hfactor
      _ = p^3*(L+8) := by ring
  have hLdiv : t/L ≤ t := Nat.div_le_self _ _
  have htot : p^3*(L+8) ≤ 216*L+1728+576*t := by
    calc
      _ ≤ (216+64*(t/L))*(L+8) := Nat.mul_le_mul_right _ hp3'
      _ = 216*L+1728+64*(t/L)*(L+8) := by ring
      _ ≤ 216*L+1728+64*(9*t) := by
        have hquot : t/L*(L+8) ≤ 9*t := by
          have hterm : t/L*L ≤ t := Nat.div_mul_le_self _ _
          have hterm' : t/L*8 ≤ 8*t := by
            calc
              t/L*8 = 8*(t/L) := by ring
              _ ≤ 8*t := Nat.mul_le_mul_left 8 hLdiv
          calc
            t/L*(L+8) = t/L*L + t/L*8 := by ring
            _ ≤ t+8*t := Nat.add_le_add hterm hterm'
            _ ≤ 9*t := by omega
        nlinarith [hquot]
      _ = 216*L+1728+576*t := by ring
  have hlinear' : 216*L+1728+512*t ≤ 1997*t := by omega
  have hlogm : Nat.log 2 m ≤ t := by
    dsimp [t]
    exact Nat.log_mono_right (b:=2) (by omega : m ≤ 2+m)
  calc
    adaptiveLabelRadixExponent p m ≤
        Nat.log 2 m + 2 + p^2*(1+(p-1)*(Nat.log 2 (2*p)+1)) := hk
    _ ≤ t+2+p^3*(L+8) := by
      exact Nat.add_le_add (Nat.add_le_add_right hlogm 2) hcharge
    _ ≤ t+2+(216*L+1728+576*t) := Nat.add_le_add_left htot _
    _ ≤ 2000*t := by
      have := Nat.add_le_add_left hlinear' (t+2)
      omega

/-- The selected dyadic exponent's incidence logarithm is bounded by the
secondary arity logarithm, with a fixed additive rounding margin. -/
theorem adaptiveNativeRadixIncidenceLog_le_secondary {m : ℕ}
    (hm : 2 ≤ m) :
    Nat.clog 2 (adaptiveLabelRadixExponent (adaptivePrimeForArity m) m+1) ≤
      Nat.log 2 (2+Nat.log 2 (2+m)) + 12 := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  have ht : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hk := adaptiveNativeRadixExponent_le_two_thousand_log hm
  have hk' : adaptiveLabelRadixExponent (adaptivePrimeForArity m) m ≤ 2000*t :=
    by simpa [t] using hk
  have hsize : adaptiveLabelRadixExponent (adaptivePrimeForArity m) m + 1 ≤
      2048*t := by omega
  have hpow : 2048*t ≤ 2^(L+12) := by
    have htPow : t ≤ 2^(L+1) := by
      dsimp [L]
      calc
        t ≤ 2+t := by omega
        _ ≤ 2^(Nat.log 2 (2+t)+1) :=
          (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (2+t)).le
    calc
      2048*t ≤ 2048*2^(L+1) := Nat.mul_le_mul_left 2048 htPow
      _ = 2^(L+12) := by
        rw [show 2048 = 2^11 by norm_num, ← pow_add]
        congr 1
        omega
  have hlog : Nat.clog 2 (adaptiveLabelRadixExponent
      (adaptivePrimeForArity m) m+1) ≤ L+12 :=
    (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2 (hsize.trans hpow)
  simpa [L,t] using hlog

/-- The actual radix call invoice has mixed term `p*k` bounded by the
selected arity scale divided by p, plus `p²` times the secondary log. -/
theorem adaptivePrimeForArity_pk_le_secondary_charge {m : ℕ}
    (hm : 2 ≤ m) :
    adaptivePrimeForArity m *
      adaptiveLabelRadixExponent (adaptivePrimeForArity m) m ≤
      Nat.log 2 (2+m) / adaptivePrimeForArity m + 2 +
        (adaptivePrimeForArity m)^2 *
          (Nat.log 2 (2+Nat.log 2 (2+m))+8) +
        adaptivePrimeForArity m := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  let p := adaptivePrimeForArity m
  let A := 1+(p-1)*(Nat.log 2 (2*p)+1)
  let B := t/p+2+p^2*(L+8)+p
  have hp : 2 ≤ p := by
    have h := adaptivePrimeForArity_spec m
    dsimp [p]
    omega
  have ht0 : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hpPrime : (p).Prime := (adaptivePrimeForArity_spec m).2.2
  letI : Fact p.Prime := ⟨hpPrime⟩
  have hlogp : Nat.log 2 (2*p) ≤ L+5 := by
    have h := adaptivePrimeForArity_clog_two_mul hm
    have h' : Nat.clog 2 (2*p) ≤ L+5 := by simpa [p,t,L] using h
    exact (natLog_le_clogTwo (by omega : 0 < 2*p)).trans h'
  have hA : A ≤ p*(L+8) := by
    dsimp [A]
    have hu : Nat.log 2 (2*p)+1 ≤ L+7 := by omega
    calc
      1+(p-1)*(Nat.log 2 (2*p)+1) ≤ 1+(p-1)*(L+7) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (p-1) hu) 1
      _ ≤ 1+p*(L+7) := Nat.add_le_add_left
        (Nat.mul_le_mul_right (L+7) (Nat.sub_le p 1)) 1
      _ ≤ p*(L+8) := by nlinarith [hp]
  have hlogm : Nat.log 2 m ≤ t := by
    dsimp [t]
    exact Nat.log_mono_right (b:=2) (by omega : m ≤ 2+m)
  have hpk := adaptive_radix_pk_bound (p:=p) (m:=m) hm
  have hN : Nat.log 2 m+1+p^2*A+p^2 < p*(B+1) := by
    have hrem : t%p < p := Nat.mod_lt _ (by omega : 0 < p)
    have htdiv : t ≤ p*(t/p+1) := by
      calc
        t = p*(t/p)+t%p := (Nat.div_add_mod t p).symm
        _ ≤ p*(t/p)+p := Nat.add_le_add_left hrem.le _
        _ = p*(t/p+1) := by ring
    have hcharges : p^2*A+p^2 ≤ p^3*(L+8)+p^2 := by
      have h := Nat.mul_le_mul_left (p^2) hA
      calc
        _ = p^2*A+p^2 := rfl
        _ ≤ p^2*(p*(L+8))+p^2 := Nat.add_le_add_right h _
        _ = p^3*(L+8)+p^2 := by ring
    have hbase : Nat.log 2 m+1 ≤ t+1 := Nat.add_le_add_right hlogm 1
    have hsum : Nat.log 2 m+1+(p^2*A+p^2) ≤ t+1+(p^3*(L+8)+p^2) :=
      Nat.add_le_add hbase hcharges
    have hstrict : t+1+p^3*(L+8)+p^2 <
        p*(t/p+3+p^2*(L+8)+p) := by
      nlinarith [htdiv, hp]
    calc
      Nat.log 2 m+1+p^2*A+p^2 ≤ t+1+p^3*(L+8)+p^2 := by
        nlinarith [hsum]
      _ < p*(t/p+3+p^2*(L+8)+p) := hstrict
      _ = p*(B+1) := by dsimp [B]; ring
  have hquot : (Nat.log 2 m+1+p^2*A+p^2)/p ≤ B := by
    have hN' : Nat.log 2 m+1+p^2*A+p^2 < (B+1)*p := by
      nlinarith [hN]
    have h := (Nat.div_lt_iff_lt_mul (by omega : 0 < p)).2 hN'
    dsimp [B]
    omega
  have hpk' : p*adaptiveLabelRadixExponent p m ≤ B := by
    have hfactor := adaptive_radix_pk_bound (p:=p) (m:=m) hm
    have hfactor' : p*adaptiveLabelRadixExponent p m ≤
        (Nat.log 2 m+1+p^2*A+p^2)/p := by
      simpa [A] using hfactor
    exact hfactor'.trans hquot
  simpa [p,t,L,B] using hpk'

/-- At this exact adaptive dyadic alphabet the Section 3 pivot rank has mass
at most the full label set. This is the rank estimate needed to keep the
`m * rank` term in the *actual* emitted-call sum from carrying a p-dependent
factor. -/
theorem adaptive_radix_rank_mass {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    let q := 2 ^ adaptiveLabelRadixExponent p m
    m * (Interchange.hammingLabelMatrix p q).rank ≤ Fintype.card (Interchange.Label p q) := by
  dsimp only
  let c := adaptiveRankSavingConstant p
  let d := p^2
  let e := labelRadixExponent (m*c) d
  let q := 2^e
  have hc : 0 < c := by dsimp [c, adaptiveRankSavingConstant]; positivity
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hd : 0 < d := by dsimp [d]; positivity
  have hmc : 2 ≤ m*c := by nlinarith
  have hradix := labelRadixExponent_spec hmc hd
  have hrank := Interchange.hammingLabelMatrix_rank_saving p q (by dsimp [q]; positivity)
  have hmul : (m*c) * (Interchange.hammingLabelMatrix p q).rank ≤
      q^d * (Interchange.hammingLabelMatrix p q).rank :=
    Nat.mul_le_mul_right _ hradix.1
  have hsave : q^d * (Interchange.hammingLabelMatrix p q).rank ≤
      c * Fintype.card (Interchange.Label p q) := by
    simpa [c, adaptiveRankSavingConstant, Nat.mul_comm] using hrank
  have hcancel := hmul.trans hsave
  have hrewrite : (m*c) * (Interchange.hammingLabelMatrix p q).rank =
      c * (m * (Interchange.hammingLabelMatrix p q).rank) := by ring
  rw [hrewrite] at hcancel
  exact Nat.le_of_mul_le_mul_left hcancel hc

/-- Incidence bound for the actual Hamming rectangle family, expressed in
the explicit dyadic alphabet exponent used by the selector. -/
theorem adaptive_label_incidence_bound {p k : ℕ} (hp : 0 < p) :
    Interchange.labelIncidence p k hp ≤
      ((2*p-1).choose p)^(p+1) * (2^k)^p * (k+1)^(p^2) := by
  apply Finset.sup_le
  intro z _
  refine (Interchange.card_hammingRectangle_incident_le hp z.1 z.2).trans ?_
  rw [show p^2 = p*p from pow_two p]
  calc
    _ = ((2*p-1).choose p)^(p+1) * (2^k)^p * k^((p-1)*p) := by
      simp only [mul_pow, pow_succ, pow_mul]
      ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (Nat.le_succ _) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_right p (Nat.sub_le _ _))))

/-- The actual finite Section 3 batch ledger, with every repeated call
counted, is bounded by its bank volume times an explicit per-bank factor. The
rank mass uses the oversampled radix above; the repair term is absorbed using
the pinned defect fraction. -/
theorem adaptive_batch_calls_per_bank {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    let k := adaptiveLabelRadixExponent p m
    let q := 2^k
    let R := Interchange.independentRows m
    let N := Fintype.card (Interchange.Label p q)
    Interchange.batchCalls p k m 108 ≤
      R * N * (864 * SwapRepair.order m *
        (2 + (2*p-1)) * q^(2*p-1) *
          (1 + Interchange.labelIncidence p k (Fact.out : p.Prime).pos) + 1) := by
  dsimp only
  let q := 2 ^ adaptiveLabelRadixExponent p m
  let R := Interchange.independentRows m
  let N := Fintype.card (Interchange.Label p q)
  let r := (Interchange.hammingLabelMatrix p q).rank
  let D := Fintype.card (Interchange.GramIndex (2*p-1) (Interchange.Word p q))
  let inc := Interchange.labelIncidence p (adaptiveLabelRadixExponent p m)
    (Fact.out : p.Prime).pos
  have hmass : m*r ≤ N := by
    simpa [q, r, N] using adaptive_radix_rank_mass (p:=p) (m:=m) hm
  have hNR : N + m*r ≤ 2*N := by omega
  have hD : D ≤ (2+(2*p-1))*q^(2*p-1) := by
    dsimp [D]
    rw [Interchange.card_gramIndex, Interchange.card_word, Nat.add_mul]
    gcongr
    exact Nat.le_mul_of_pos_right _ (pow_pos (by dsimp [q]; positivity) _)
  have hinc : inc ≤ ((2*p-1).choose p)^(p+1) * q^p *
      (adaptiveLabelRadixExponent p m+1)^(p^2) := by
    simpa [inc, q] using adaptive_label_incidence_bound (p:=p)
      (k:=adaptiveLabelRadixExponent p m) (Fact.out : p.Prime).pos
  have hdef : 2*m^3*Interchange.correctedRows m ≤ R := by
    change 2*m^3*(SwapRepair.checks m * Interchange.componentWidth m) ≤ _
    rw [← mul_assoc, Nat.mul_comm (2*m^3)]
    exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self ..)
  have hdef' : 4*m*Interchange.correctedRows m ≤ R := by
    have hmR : (2:ℝ) ≤ m := by exact_mod_cast hm
    have hmSq : (4:ℝ) ≤ (m:ℝ)^2 := by
      nlinarith [sq_nonneg ((m:ℝ)-2)]
    have hm' : (4:ℝ)*m ≤ 2*(m:ℝ)^3 := by
      have := mul_le_mul_of_nonneg_left hmSq (show 0 ≤ (2:ℝ)*m by positivity)
      nlinarith
    have hm'' : 4*m ≤ 2*m^3 := by exact_mod_cast hm'
    exact (Nat.mul_le_mul_right _ hm'').trans hdef
  have hcoef : 864*SwapRepair.order m*D*(1+inc)+1 ≤
      864*SwapRepair.order m*((2+(2*p-1))*q^(2*p-1))*(1+inc)+1 := by
    have hbase : 864*SwapRepair.order m*D ≤
        864*SwapRepair.order m*((2+(2*p-1))*q^(2*p-1)) :=
      Nat.mul_le_mul_left _ hD
    exact Nat.add_le_add_right (Nat.mul_le_mul_right (1+inc) hbase) 1
  unfold Interchange.batchCalls
  dsimp only [R,N,r,D,inc]
  calc
    _ ≤ (4*SwapRepair.order m) *
        (108*R*D*(1+inc)*(2*N)) + R*N := by
      apply Nat.add_le_add
      · gcongr
      · exact Nat.mul_le_mul_right _ hdef'
    _ = R*N*(864*SwapRepair.order m*D*(1+inc)+1) := by ring
    R*N*(864*SwapRepair.order m*D*(1+inc)+1) ≤
        R*N*(864*SwapRepair.order m*(2+(2*p-1))*q^(2*p-1)*(1+inc)+1) := by
      apply Nat.mul_le_mul_left (R*N)
      calc
        _ ≤ 864*SwapRepair.order m*((2+(2*p-1))*q^(2*p-1))*(1+inc)+1 := hcoef
        _ = 864*SwapRepair.order m*(2+(2*p-1))*q^(2*p-1)*(1+inc)+1 := by ring

/-- The estimate applies to the selected native predictor and repair program:
its actual call counter is bounded by the explicit Section 3 bank invoice
at the oversampled dyadic alphabet. -/
theorem adaptive_native_stage_calls_per_bank {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m)
    (K : Interchange.StageKernel p (adaptiveLabelRadixExponent p m) m)
    (atlas : Interchange.RectangleAtlas
      (Interchange.nodeRectangles p (adaptiveLabelRadixExponent p m))
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m))) :
    K.calls atlas ≤
      Interchange.independentRows m *
        Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) *
        (864 * SwapRepair.order m * (2 + (2*p-1)) *
          (2^adaptiveLabelRadixExponent p m)^(2*p-1) *
          (1 + Interchange.labelIncidence p (adaptiveLabelRadixExponent p m)
            (Fact.out : p.Prime).pos) + 1) := by
  have h := Interchange.StageKernel.calls_le_batchCalls K atlas
  exact h.trans (adaptive_batch_calls_per_bank (p:=p) (m:=m) hm)

/-- Fully expanded per-bank count: the only remaining radix power is
`q^(3p-1)`, with the incidence factor polynomial in the exponent k. This is
the form used for the sharp one-frame logarithmic estimate. -/
theorem adaptive_batch_calls_explicit {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    let k := adaptiveLabelRadixExponent p m
    let q := 2^k
    let R := Interchange.independentRows m
    let N := Fintype.card (Interchange.Label p q)
    Interchange.batchCalls p k m 108 ≤
      R*N*(864*SwapRepair.order m*(2+(2*p-1))*q^(2*p-1)*
        (1+((2*p-1).choose p)^(p+1)*q^p*(k+1)^(p^2))+1) := by
  dsimp only
  let k := adaptiveLabelRadixExponent p m
  let q := 2^k
  let R := Interchange.independentRows m
  let N := Fintype.card (Interchange.Label p q)
  let inc := Interchange.labelIncidence p k (Fact.out : p.Prime).pos
  have hinc : inc ≤ ((2*p-1).choose p)^(p+1)*q^p*(k+1)^(p^2) := by
    simpa [inc,q,k] using adaptive_label_incidence_bound (p:=p) (k:=k)
      (Fact.out : p.Prime).pos
  have hbase := adaptive_batch_calls_per_bank (p:=p) (m:=m) hm
  have hcoef : 864*SwapRepair.order m*(2+(2*p-1))*q^(2*p-1)*(1+inc)+1 ≤
      864*SwapRepair.order m*(2+(2*p-1))*q^(2*p-1)*
        (1+((2*p-1).choose p)^(p+1)*q^p*(k+1)^(p^2))+1 := by
    gcongr
  calc
    _ ≤ R*N*(864*SwapRepair.order m*(2+(2*p-1))*q^(2*p-1)*(1+inc)+1) := hbase
    _ ≤ R*N*(864*SwapRepair.order m*(2+(2*p-1))*q^(2*p-1)*
        (1+((2*p-1).choose p)^(p+1)*q^p*(k+1)^(p^2))+1) := by
      exact Nat.mul_le_mul_left (R*N) hcoef

/-- Width-uniform specialization of the native call invoice using the
deterministic arity-driven prime selector. The alphabet and all Hamming
tables depend on the actual local arity `m`, which is the scale appearing in
the Section 3 radix invoice. -/
theorem adaptive_native_stage_calls_for_width {w m : ℕ} (hm : 2 ≤ m) :
    let p := adaptivePrimeForArity m
    letI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
    ∀ (K : Interchange.StageKernel p (adaptiveLabelRadixExponent p m) m)
      (atlas : Interchange.RectangleAtlas
        (Interchange.nodeRectangles p (adaptiveLabelRadixExponent p m))
        (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m))),
      K.calls atlas ≤
        Interchange.independentRows m *
          Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) *
          (864 * SwapRepair.order m * (2 + (2*p-1)) *
            (2^adaptiveLabelRadixExponent p m)^(2*p-1) *
            (1 + Interchange.labelIncidence p (adaptiveLabelRadixExponent p m)
              (Fact.out : p.Prime).pos) + 1) := by
  dsimp only
  intro K atlas
  let p := adaptivePrimeForArity m
  letI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  exact adaptive_native_stage_calls_per_bank (p:=p) hm K atlas

/-- The same checked call invoice with both the arity and prime tied to the
effective integer schedule at a requested width. -/
theorem adaptive_native_stage_calls_for_adaptive_width (b w : ℕ)
    (hm : 2 ≤ _root_.AdaptiveTape.interchangeArity b w) :
    let m := _root_.AdaptiveTape.interchangeArity b w
    let p := adaptivePrimeForArity m
    letI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
    ∀ (K : Interchange.StageKernel p (adaptiveLabelRadixExponent p m) m)
      (atlas : Interchange.RectangleAtlas
        (Interchange.nodeRectangles p (adaptiveLabelRadixExponent p m))
        (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m))),
      K.calls atlas ≤
        Interchange.independentRows m *
          Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) *
          (864 * SwapRepair.order m * (2+(2*p-1)) *
            (2^adaptiveLabelRadixExponent p m)^(2*p-1) *
            (1 + Interchange.labelIncidence p (adaptiveLabelRadixExponent p m)
              (Fact.out : p.Prime).pos) + 1) := by
  dsimp only
  intro K atlas
  let m := _root_.AdaptiveTape.interchangeArity b w
  let p := adaptivePrimeForArity m
  letI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  exact adaptive_native_stage_calls_per_bank (p:=p) hm K atlas

/-- Call-ledger interface directly on the executable schedule record. -/
theorem adaptiveNativeSchedule_stage_calls (parameter width : ℕ)
    (hm : 2 ≤ (adaptiveNativeSchedule parameter width).arity) :
    let s := adaptiveNativeSchedule parameter width
    letI : Fact s.prime.Prime := ⟨s.prime_cert⟩
    ∀ (K : Interchange.StageKernel s.prime s.radixExponent s.arity)
      (atlas : Interchange.RectangleAtlas
        (Interchange.nodeRectangles s.prime s.radixExponent)
        (Interchange.hammingReserve s.prime s.radixExponent)),
      K.calls atlas ≤
        Interchange.independentRows s.arity *
          Fintype.card (Interchange.Label s.prime (2^s.radixExponent)) *
          (864 * SwapRepair.order s.arity * (2+(2*s.prime-1)) *
            (2^s.radixExponent)^(2*s.prime-1) *
            (1 + Interchange.labelIncidence s.prime s.radixExponent
              (Fact.out : s.prime.Prime).pos) + 1) := by
  dsimp only
  let s := adaptiveNativeSchedule parameter width
  letI : Fact s.prime.Prime := ⟨s.prime_cert⟩
  intro K atlas
  exact adaptive_native_stage_calls_per_bank
    (p:=s.prime) (m:=s.arity) hm K atlas

/-- Expanded coefficient in the native per-bank call bound. -/
def adaptiveNativeCallFactor (p m : ℕ) : ℕ :=
  864 * InterchangeROMRepair.Sizes.pencilOrder m * (2+(2*p-1)) *
    (2^adaptiveLabelRadixExponent p m)^(2*p-1) *
    (1+((2*p-1).choose p)^(p+1) *
      (2^adaptiveLabelRadixExponent p m)^p *
      (adaptiveLabelRadixExponent p m+1)^(p^2)) + 1

/-- Convert the actual selected native call count to the aggregate coefficient
`theta` in `stepAccount`. The only frame-size premise is its generated bank
width `W ≤ b`; `groups_volume_le_twice` accounts for all padded final groups. -/
theorem adaptive_native_theta_bound {p m b : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (hWb : Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) ≤ b)
    (K : Interchange.StageKernel p (adaptiveLabelRadixExponent p m) m)
    (atlas : Interchange.RectangleAtlas
      (Interchange.nodeRectangles p (adaptiveLabelRadixExponent p m))
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m))) :
    let k := adaptiveLabelRadixExponent p m
    let q := 2^k
    let N := Fintype.card (Interchange.Label p q)
    let W := Interchange.independentRows m * N
    let F := 864 * SwapRepair.order m * (2+(2*p-1)) * q^(2*p-1) *
      (1+((2*p-1).choose p)^(p+1) * q^p * (k+1)^(p^2)) + 1
    ((K.calls atlas * BatchRows.groups b W : ℕ) : ℝ) / b +
        2 * Interchange.hammingReserve p k ≤ 2*F+2*Interchange.hammingReserve p k := by
  let k := adaptiveLabelRadixExponent p m
  let q := 2^k
  let N := Fintype.card (Interchange.Label p q)
  let W := Interchange.independentRows m * N
  let F := 864 * SwapRepair.order m * (2+(2*p-1)) * q^(2*p-1) *
    (1+((2*p-1).choose p)^(p+1) * q^p * (k+1)^(p^2)) + 1
  have hR : 0 < Interchange.independentRows m := by
    simp only [Interchange.independentRows, Interchange.componentWidth,
      SwapRepair.width, SwapRepair.BasisIndex, primePredictorRows,
      Fintype.card_fin, countPencilOrder]
    positivity
  have hN : 0 < N := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨fun _ _ => ⟨0, by positivity⟩⟩
  have hW : 0 < W := by dsimp [W]; exact Nat.mul_pos hR hN
  have hgb := BatchRows.groups_volume_le_twice (b:=b) (W:=W) hW hWb
  have hgbR : (W:ℝ) * BatchRows.groups b W ≤ 2*b := by exact_mod_cast hgb
  have hCallsNat : K.calls atlas ≤ W*F := by
    have h := adaptive_batch_calls_explicit (p:=p) (m:=m) hm
    have hn := Interchange.StageKernel.calls_le_batchCalls K atlas
    have h' := hn.trans h
    have h'' : K.calls atlas ≤ Interchange.independentRows m *
        ((q^(2*p-1))^(2*p-1)) * F := by simpa [F,k,q] using h'
    simpa [W,N,Interchange.card_label] using h''
  have hCalls : (K.calls atlas : ℝ) ≤ (W:ℝ)*(F:ℝ) := by exact_mod_cast hCallsNat
  have hF : (0:ℝ) ≤ (F:ℝ) := by dsimp [F]; positivity
  have hbg : 0 < (b:ℝ) := by exact_mod_cast (lt_of_lt_of_le hW hWb)
  have hcharge : ((K.calls atlas * BatchRows.groups b W : ℕ) : ℝ) / b ≤ 2*F := by
    have hprod := mul_le_mul_of_nonneg_right hCalls (show 0 ≤ (BatchRows.groups b W:ℝ) by positivity)
    have hprod' : (W:ℝ) * BatchRows.groups b W * (F:ℝ) ≤ (2*b:ℝ)*(F:ℝ) :=
      mul_le_mul_of_nonneg_right hgbR hF
    calc
      _ = (K.calls atlas:ℝ) * BatchRows.groups b W / b := by push_cast; ring
      _ ≤ ((W:ℝ) * BatchRows.groups b W * F) / b := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hbg)
        calc
          (K.calls atlas:ℝ) * BatchRows.groups b W ≤ (W:ℝ)*(F:ℝ)*BatchRows.groups b W := hprod
          _ = (W:ℝ)*BatchRows.groups b W*F := by ring
      _ ≤ (2*b:ℝ)*F/b := div_le_div_of_nonneg_right hprod' (le_of_lt hbg)
      _ = 2*F := by field_simp
  have hc := hcharge
  dsimp only [k,q,N,W,F] at hc
  rw [Interchange.card_label] at hc
  dsimp only [k,q,N,W,F]
  rw [Interchange.card_label]
  nlinarith [hc]

/-- The same padding invoice for the checked template compiler's conservative
`TemplateCost.calls` bound. This version is what allows a numeric selector
certificate to generate ROM data before choosing a particular StageKernel. -/
theorem adaptive_native_template_theta_bound {p m b : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m)
    (hWb : Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) ≤ b) :
    let k := adaptiveLabelRadixExponent p m
    let q := 2^k
    let N := Fintype.card (Interchange.Label p q)
    let W := Interchange.independentRows m * N
    let F := adaptiveNativeCallFactor p m
    ((Interchange.TemplateCost.calls m (Interchange.hammingReserve p k) N
      (Interchange.hammingLabelMatrix p q).rank
      (Interchange.labelIncidence p k (Fact.out : p.Prime).pos) *
      BatchRows.groups b W : ℕ) : ℝ) / b +
        2 * Interchange.hammingReserve p k ≤
      2*(F:ℝ) + 2*Interchange.hammingReserve p k := by
  let k := adaptiveLabelRadixExponent p m
  let q := 2^k
  let N := Fintype.card (Interchange.Label p q)
  let W := Interchange.independentRows m * N
  let F := adaptiveNativeCallFactor p m
  have hR : 0 < Interchange.independentRows m := by
    simp only [Interchange.independentRows, Interchange.componentWidth,
      SwapRepair.width, SwapRepair.BasisIndex, primePredictorRows,
      Fintype.card_fin, countPencilOrder]
    positivity
  have hN : 0 < N := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨fun _ _ => ⟨0, by positivity⟩⟩
  have hW : 0 < W := by dsimp [W]; exact Nat.mul_pos hR hN
  have hgb := BatchRows.groups_volume_le_twice (b:=b) (W:=W) hW hWb
  have hgbR : (W:ℝ) * BatchRows.groups b W ≤ 2*b := by exact_mod_cast hgb
  have hCallsNat : Interchange.TemplateCost.calls m
      (Interchange.hammingReserve p k) N (Interchange.hammingLabelMatrix p q).rank
      (Interchange.labelIncidence p k (Fact.out : p.Prime).pos) ≤ W*F := by
    rw [Interchange.TemplateCost.calls_eq]
    have h := adaptive_batch_calls_explicit (p:=p) (m:=m) hm
    have h' : Interchange.batchCalls p k m 108 ≤ W*F := by
      simpa [F,k,q,N,W,adaptiveNativeCallFactor,Interchange.card_label,
        InterchangeROMRepair.Sizes.pencilOrder_eq] using h
    exact h'
  have hCalls : (Interchange.TemplateCost.calls m
      (Interchange.hammingReserve p k) N (Interchange.hammingLabelMatrix p q).rank
      (Interchange.labelIncidence p k (Fact.out : p.Prime).pos) : ℝ) ≤ (W:ℝ)*(F:ℝ) :=
    by exact_mod_cast hCallsNat
  have hF : (0:ℝ) ≤ (F:ℝ) := by dsimp [F,adaptiveNativeCallFactor]; positivity
  have hbg : 0 < (b:ℝ) := by exact_mod_cast (lt_of_lt_of_le hW hWb)
  have hcharge : ((Interchange.TemplateCost.calls m
      (Interchange.hammingReserve p k) N (Interchange.hammingLabelMatrix p q).rank
      (Interchange.labelIncidence p k (Fact.out : p.Prime).pos) *
      BatchRows.groups b W : ℕ) : ℝ) / b ≤ 2*F := by
    have hprod := mul_le_mul_of_nonneg_right hCalls
      (show 0 ≤ (BatchRows.groups b W:ℝ) by positivity)
    have hprod' : (W:ℝ) * BatchRows.groups b W * (F:ℝ) ≤ (2*b:ℝ)*(F:ℝ) :=
      mul_le_mul_of_nonneg_right hgbR hF
    calc
      _ = (Interchange.TemplateCost.calls m
          (Interchange.hammingReserve p k) N (Interchange.hammingLabelMatrix p q).rank
          (Interchange.labelIncidence p k (Fact.out : p.Prime).pos):ℝ) *
            BatchRows.groups b W / b := by push_cast; ring
      _ ≤ ((W:ℝ) * BatchRows.groups b W * F) / b := by
        apply div_le_div_of_nonneg_right _ (le_of_lt hbg)
        calc
          (Interchange.TemplateCost.calls m
            (Interchange.hammingReserve p k) N (Interchange.hammingLabelMatrix p q).rank
            (Interchange.labelIncidence p k (Fact.out : p.Prime).pos):ℝ) *
              BatchRows.groups b W ≤ (W:ℝ)*(F:ℝ)*BatchRows.groups b W := hprod
          _ = (W:ℝ)*BatchRows.groups b W*F := by ring
      _ ≤ (2*b:ℝ)*F/b := div_le_div_of_nonneg_right hprod' (le_of_lt hbg)
      _ = 2*F := by field_simp
  have hc := hcharge
  dsimp only [k,q,N,W,F] at hc
  rw [Interchange.card_label] at hc
  dsimp only [k,q,N,W,F]
  rw [Interchange.card_label]
  nlinarith [hc]

/-- Actual Section 3 recordVolume coefficient after batching, padding, and
reserve charges. -/
noncomputable def adaptiveNativeLedgerTheta (p m : ℕ) : ℝ :=
  2*(adaptiveNativeCallFactor p m : ℝ) +
    2*(Interchange.hammingReserve p (adaptiveLabelRadixExponent p m) : ℝ)

/-- Log of the actual aggregate recordVolume charge normalized by `sqrt m`. -/
noncomputable def adaptiveNativeRawExcess (p m : ℕ) : ℝ :=
  Real.log (adaptiveNativeLedgerTheta p m / Real.sqrt (m : ℝ))

/-- Exact binary exponent envelope for the complete concrete coefficient.
Each summand records a factor from the actual call multiplier or reserve. -/
def adaptiveNativeLedgerExponent (p m : ℕ) : ℕ :=
  let k := adaptiveLabelRadixExponent p m
  let ec := 10 + Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) +
    Nat.clog 2 (2*p+1) + (2*p-1)*k
  let ex := (2*p-1)*(p+1) + p*k + p^2*Nat.clog 2 (k+1)
  let er := Nat.clog 2 (2*p-1) + (2*p-1)*k
  ec + ex + er + 5

/-- The ledger exponent after removing the pencil-order factor that cancels
against the normalized square root. -/
def adaptiveNativeResidualExponent (p m : ℕ) : ℕ :=
  let k := adaptiveLabelRadixExponent p m
  Nat.clog 2 (2*p+1) + Nat.clog 2 (2*p-1) +
    (2*p-1)*(p+1) + p*k + p^2*Nat.clog 2 (k+1) +
      2*(2*p-1)*k + 15

/-- Exact split of the binary ledger exponent into its pencil and residual
charges, preserving all integer rounding terms. -/
theorem adaptiveNativeLedgerExponent_split (p m : ℕ) :
    adaptiveNativeLedgerExponent p m =
      Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) +
        adaptiveNativeResidualExponent p m := by
  simp [adaptiveNativeLedgerExponent, adaptiveNativeResidualExponent]
  ring

/-- A coarse polynomial form of the remaining schedule charge. It isolates
the only mixed term, `p*k`, from the incidence logarithm `p² log(k)`. -/
theorem adaptiveNativeResidualExponent_le_basic (p m : ℕ)
    [Fact p.Prime] :
    adaptiveNativeResidualExponent p m ≤
      22*p^2 + p^2*Nat.clog 2 (adaptiveLabelRadixExponent p m+1) +
        5*p*adaptiveLabelRadixExponent p m := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hp2 : 2*p ≤ p^2 := by nlinarith
  have hclog₁ : Nat.clog 2 (2*p+1) ≤ 2*p+1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    exact Nat.le_of_lt Nat.lt_two_pow_self
  have hclog₂ : Nat.clog 2 (2*p-1) ≤ 2*p-1 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).2
    exact Nat.le_of_lt Nat.lt_two_pow_self
  dsimp [adaptiveNativeResidualExponent]
  have hpLin : 4*p ≤ 2*p^2 := by nlinarith
  have hpSq : p ≤ p^2 := by nlinarith
  have hpoly : (2*p-1)*(p+1) ≤ 3*p^2 := by
    calc
      (2*p-1)*(p+1) ≤ (2*p)*(p+1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ ≤ 3*p^2 := by nlinarith [hp2]
  have hconst : 15 ≤ 4*p^2 := by nlinarith
  have hpk : p + 2*(2*p-1) ≤ 5*p := by omega
  have hlog : Nat.clog 2 (2*p+1) + Nat.clog 2 (2*p-1) ≤ 2*p^2 := by
    calc
      _ ≤ (2*p+1)+(2*p-1) := Nat.add_le_add hclog₁ hclog₂
      _ = 4*p := by omega
      _ ≤ 2*p^2 := hpLin
  have hterms : (2*p-1)*(p+1) +
      Nat.clog 2 (2*p+1) + Nat.clog 2 (2*p-1) + 15 ≤ 9*p^2 := by
    nlinarith [hpoly, hlog, hconst]
  have hkt : p*adaptiveLabelRadixExponent p m +
      2*(2*p-1)*adaptiveLabelRadixExponent p m ≤
        5*p*adaptiveLabelRadixExponent p m := by
    calc
      p*adaptiveLabelRadixExponent p m +
          2*(2*p-1)*adaptiveLabelRadixExponent p m =
          (p + 2*(2*p-1))*adaptiveLabelRadixExponent p m := by ring
      _ ≤ (5*p)*adaptiveLabelRadixExponent p m :=
        Nat.mul_le_mul_right _ hpk
      _ = 5*p*adaptiveLabelRadixExponent p m := by ring
  omega

/-- The complete discrete Section 3 ledger charge is at most a constant
times the squared selected prime and the secondary arity logarithm. This
collects the radix, incidence, and rounding terms before translating to the
real one-frame profile. -/
theorem adaptiveNativeResidualExponent_le_prime_square_secondary {m : ℕ}
    (hm : 2 ≤ m) :
    adaptiveNativeResidualExponent (adaptivePrimeForArity m) m ≤
      100 * (adaptivePrimeForArity m)^2 *
        Nat.log 2 (2+Nat.log 2 (2+m)) := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  let p := adaptivePrimeForArity m
  have hp : 2 ≤ p := by
    have h := adaptivePrimeForArity_spec m
    dsimp [p]
    omega
  have ht0 : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hL : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
  have hLle : L ≤ t := by
    dsimp [L]
    exact natLog_two_add_le_self ht0
  have hcube := adaptivePrimeForArity_cube_lower m
  have hcube' : t/L ≤ p^3 := by simpa [p,t,L] using hcube
  have hrem : t%L < L := Nat.mod_lt _ (by omega)
  have ht : t ≤ 2*p^3*L := by
    have hsplit : t = t/L*L+t%L := by
      simpa [Nat.mul_comm] using (Nat.div_add_mod t L).symm
    have hscaled := Nat.mul_le_mul_right L hcube'
    have hp3 : 1 ≤ p^3 := by nlinarith [hp]
    have hLscaled := Nat.mul_le_mul_right L hp3
    nlinarith [hscaled, hLscaled, hrem]
  have htp : t/p ≤ 2*p^2*L := by
    apply (Nat.div_le_iff_le_mul (by omega : 0 < p)).2
    calc
      t ≤ 2*p^3*L := ht
      _ = (2*p^2*L)*p := by ring
      _ ≤ (2*p^2*L)*p+p-1 := by omega
  have hinc := adaptiveNativeRadixIncidenceLog_le_secondary hm
  have hinc' : Nat.clog 2
      (adaptiveLabelRadixExponent p m+1) ≤ L+12 := by
    simpa [p,t,L] using hinc
  have hpk := adaptivePrimeForArity_pk_le_secondary_charge hm
  have hpk' : p*adaptiveLabelRadixExponent p m ≤
      t/p+2+p^2*(L+8)+p := by
    simpa [p,t,L] using hpk
  letI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  have hres := adaptiveNativeResidualExponent_le_basic p m
  have hres' : adaptiveNativeResidualExponent p m ≤
      22*p^2+p^2*(L+12)+5*(t/p+2+p^2*(L+8)+p) := by
    calc
      adaptiveNativeResidualExponent p m ≤
          22*p^2+p^2*Nat.clog 2
            (adaptiveLabelRadixExponent p m+1)+5*p*adaptiveLabelRadixExponent p m := hres
      _ ≤ 22*p^2+p^2*(L+12)+5*(t/p+2+p^2*(L+8)+p) := by
        have hi := Nat.mul_le_mul_left (p^2) hinc'
        have hk := Nat.mul_le_mul_left 5 hpk'
        nlinarith
  have hbound : 22*p^2+p^2*(L+12)+5*(t/p+2+p^2*(L+8)+p) ≤
      100*p^2*L := by
    nlinarith [htp, hL, hp]
  simpa [p,L,t] using hres'.trans hbound

/-- The selected Hamming prime turns the discrete residual charge into the
canonical cubic-root logarithmic envelope in the arity bit length. -/
theorem adaptivePrimeForArity_square_secondary_le_rpow {m : ℕ}
    (hm : 2 ≤ m) :
    (adaptivePrimeForArity m : ℝ)^2 *
        (Nat.log 2 (2+Nat.log 2 (2+m)) : ℝ) ≤
      280 * (Nat.log 2 (2+m) : ℝ)^(2/3 : ℝ) *
        (Nat.log 2 (2+Nat.log 2 (2+m)) : ℝ)^(1/3 : ℝ) := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  let p := adaptivePrimeForArity m
  have ht0 : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hL : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
  have hLle : L ≤ t := by
    dsimp [L]
    exact natLog_two_add_le_self ht0
  have hqL : (t/L)*L ≤ t := Nat.div_mul_le_self _ _
  have hcube := adaptivePrimeForArity_cube_bound m
  have hpL : p^3*L ≤ 280*t := by
    have hu : p^3 ≤ 216+64*(t/L) := by simpa [p,t,L] using hcube
    calc
      p^3*L ≤ (216+64*(t/L))*L := Nat.mul_le_mul_right L hu
      _ = 216*L+64*((t/L)*L) := by ring
      _ ≤ 216*t+64*t := Nat.add_le_add
        (Nat.mul_le_mul_left 216 hLle) (Nat.mul_le_mul_left 64 hqL)
      _ = 280*t := by omega
  have hTpos : 0 < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
  have hLpos : 0 < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hpLreal : (p : ℝ)^3 * L ≤ 280*t := by exact_mod_cast hpL
  have hsq : ((p : ℝ)^3 * L)^2 ≤ (280*t)^2 :=
    (sq_le_sq₀ (by positivity) (by positivity)).2 hpLreal
  have hcubeProd : ((p : ℝ)^2 * L)^3 ≤
      (280 * (t : ℝ)^(2/3 : ℝ) * (L : ℝ)^(1/3 : ℝ))^3 := by
    have hleft : ((p : ℝ)^2 * L)^3 = ((p : ℝ)^3 * L)^2 * L := by ring
    have hrightT : ((t : ℝ)^(2/3 : ℝ))^3 = (t : ℝ)^2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hTpos)]
      norm_num
    have hrightL : ((L : ℝ)^(1/3 : ℝ))^3 = L := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hLpos)]
      norm_num
    rw [hleft]
    rw [show (280 * (t : ℝ)^(2/3 : ℝ) * (L : ℝ)^(1/3 : ℝ))^3 =
      280^3 * ((t : ℝ)^(2/3 : ℝ))^3 * ((L : ℝ)^(1/3 : ℝ))^3 by ring,
      hrightT, hrightL]
    have hsqL := mul_le_mul_of_nonneg_right hsq (le_of_lt hLpos)
    nlinarith [hsqL]
  have hxy : (p : ℝ)^2 * (L : ℝ) ≤
      280 * (t : ℝ)^(2/3 : ℝ) * (L : ℝ)^(1/3 : ℝ) :=
    le_of_pow_le_pow_left₀ (by norm_num : (3 : ℕ) ≠ 0)
      (by positivity) hcubeProd
  change (p : ℝ)^2 * (L : ℝ) ≤
    280 * (t : ℝ)^(2/3 : ℝ) * (L : ℝ)^(1/3 : ℝ)
  exact hxy

/-- Substitute the selected radix invoice into the residual ledger. This is
the exact discrete expression to compare against the cubic-root profile. -/
theorem adaptiveNativeResidualExponent_le_selected_radix_invoice
    {p m : ℕ} [Fact p.Prime] (hm : 2 ≤ m) :
    adaptiveNativeResidualExponent p m ≤
      22*p^2 + p^2*Nat.clog 2 (adaptiveLabelRadixExponent p m+1) +
        5 * ((Nat.log 2 m + 1 +
          p^2*(1+(p-1)*(Nat.log 2 (2*p)+1)) + p^2) / p) := by
  have hres := adaptiveNativeResidualExponent_le_basic p m
  have hpk := adaptive_radix_pk_bound (p:=p) (m:=m) hm
  calc
    adaptiveNativeResidualExponent p m ≤
        22*p^2 + p^2*Nat.clog 2 (adaptiveLabelRadixExponent p m+1) +
          5*p*adaptiveLabelRadixExponent p m := hres
    _ ≤ 22*p^2 + p^2*Nat.clog 2 (adaptiveLabelRadixExponent p m+1) +
          5*((Nat.log 2 m + 1 +
            p^2*(1+(p-1)*(Nat.log 2 (2*p)+1)) + p^2) / p) := by
      calc
        _ = 22*p^2 + p^2*Nat.clog 2 (adaptiveLabelRadixExponent p m+1) +
            5*(p*adaptiveLabelRadixExponent p m) := by ring
        _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left 5 hpk) _

private theorem nat_mul_le_two_pow {a b A B : ℕ}
    (ha : a ≤ 2^A) (hb : b ≤ 2^B) : a*b ≤ 2^(A+B) := by
  calc
    a*b ≤ 2^A * 2^B := Nat.mul_le_mul ha hb
    _ = 2^(A+B) := by rw [← pow_add]

/-- The concrete Section 3 ledger coefficient, including reserve calls, is
bounded by a power whose exponent exposes every radix and incidence cost. -/
theorem adaptiveNativeLedgerTheta_le_pow2 (p m : ℕ) [Fact p.Prime]
    (hm : 2 ≤ m) :
    adaptiveNativeLedgerTheta p m ≤
      (2 : ℝ) ^ adaptiveNativeLedgerExponent p m := by
  let k := adaptiveLabelRadixExponent p m
  let C := 864 * InterchangeROMRepair.Sizes.pencilOrder m * (2*p+1) *
    (2^k)^(2*p-1)
  let X := ((2*p-1).choose p)^(p+1) * (2^k)^p * (k+1)^(p^2)
  let EC := 10 + Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) +
    Nat.clog 2 (2*p+1) + (2*p-1)*k
  let EX := (2*p-1)*(p+1) + p*k + p^2*Nat.clog 2 (k+1)
  let ER := Nat.clog 2 (2*p-1) + (2*p-1)*k
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have h864 : 864 ≤ 2^10 := by norm_num
  have ho : InterchangeROMRepair.Sizes.pencilOrder m ≤
      2^Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) :=
    Nat.le_pow_clog Nat.one_lt_two _
  have hdim : 2*p+1 ≤ 2^Nat.clog 2 (2*p+1) :=
    Nat.le_pow_clog Nat.one_lt_two _
  have hrad : (2^k)^(2*p-1) ≤ 2^((2*p-1)*k) := by
    rw [← pow_mul]
    rw [Nat.mul_comm]
  have hC : C ≤ 2^EC := by
    dsimp [C, EC]
    calc
      864 * InterchangeROMRepair.Sizes.pencilOrder m * (2*p+1) * (2^k)^(2*p-1) ≤
          2^10 * 2^Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) *
            2^Nat.clog 2 (2*p+1) * 2^((2*p-1)*k) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul h864 ho) hdim) hrad
      _ = 2^(10 + Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) +
          Nat.clog 2 (2*p+1) + (2*p-1)*k) := by
        rw [← pow_add, ← pow_add, ← pow_add]
  have hchoose : (2*p-1).choose p ≤ 2^(2*p-1) := Nat.choose_le_two_pow _ _
  have hqpow : (2^k)^p ≤ 2^(p*k) := by
    rw [← pow_mul]
    rw [Nat.mul_comm]
  have hkplus : k+1 ≤ 2^Nat.clog 2 (k+1) := Nat.le_pow_clog Nat.one_lt_two _
  have hkpow : (k+1)^(p^2) ≤ 2^(p^2*Nat.clog 2 (k+1)) := by
    calc
      (k+1)^(p^2) ≤ (2^Nat.clog 2 (k+1))^(p^2) := Nat.pow_le_pow_left hkplus _
      _ = 2^(p^2*Nat.clog 2 (k+1)) := by
        rw [← pow_mul]
        rw [Nat.mul_comm]
  have hX : X ≤ 2^EX := by
    dsimp [X, EX]
    have hchoosePow : (2*p-1).choose p ^ (p+1) ≤
        2^((2*p-1)*(p+1)) := by
      calc
        _ ≤ (2^(2*p-1))^(p+1) := Nat.pow_le_pow_left hchoose _
        _ = 2^((2*p-1)*(p+1)) := by rw [← pow_mul]
    exact nat_mul_le_two_pow
      (nat_mul_le_two_pow hchoosePow hqpow) hkpow
  have hXpos : 1 ≤ X := by
    dsimp [X]
    have hc : 0 < (2*p-1).choose p := Nat.choose_pos (by omega)
    have h1 : 0 < ((2*p-1).choose p)^(p+1) := Nat.pow_pos hc
    have h2 : 0 < (2^k)^p := Nat.pow_pos (by positivity)
    have h3 : 0 < (k+1)^(p^2) := Nat.pow_pos (by omega)
    have : 0 < X := by dsimp [X]; exact Nat.mul_pos (Nat.mul_pos h1 h2) h3
    omega
  have hsumX : 1+X ≤ 2^(EX+1) := by
    calc
      1+X ≤ 2*X := by omega
      _ ≤ 2*2^EX := Nat.mul_le_mul_left 2 hX
      _ = 2^(EX+1) := by rw [pow_succ, Nat.mul_comm]
  have hprod : C*(1+X) ≤ 2^(EC+EX+1) := by
    simpa [Nat.add_assoc] using nat_mul_le_two_pow hC hsumX
  have hF : adaptiveNativeCallFactor p m ≤ 2^(EC+EX+2) := by
    have hoPos : 0 < InterchangeROMRepair.Sizes.pencilOrder m := by
      dsimp [InterchangeROMRepair.Sizes.pencilOrder]
      positivity
    have hCpos : 0 < C := by
      dsimp [C]
      exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hoPos) (by omega))
        (by positivity)
    have hsumXpos : 0 < 1+X := by omega
    have hprodpos : 1 ≤ C*(1+X) :=
      Nat.one_le_iff_ne_zero.mpr
        (Nat.mul_ne_zero (Nat.ne_of_gt hCpos) (Nat.ne_of_gt hsumXpos))
    have hsum : C*(1+X)+1 ≤ 2*(C*(1+X)) := by omega
    calc
      adaptiveNativeCallFactor p m = C*(1+X)+1 := by
        have heq : 2+(2*p-1) = 2*p+1 := by omega
        simp [adaptiveNativeCallFactor, C, X, k, heq]
      _ ≤ 2*(C*(1+X)) := hsum
      _ ≤ 2^(EC+EX+2) := by
        calc
          2*(C*(1+X)) ≤ 2*2^(EC+EX+1) := Nat.mul_le_mul_left 2 hprod
          _ = 2^(EC+EX+2) := by rw [pow_succ]; ring
  have hreserveEq : Interchange.hammingReserve p k =
      (2*p-1) * (2^k)^(2*p-1) := by
    simp [Interchange.hammingReserve, Interchange.card_word]
  have hreserve : Interchange.hammingReserve p k ≤ 2^ER := by
    rw [hreserveEq]
    exact nat_mul_le_two_pow (Nat.le_pow_clog Nat.one_lt_two _) hrad
  have hthetaNat : 2*adaptiveNativeCallFactor p m +
      2*Interchange.hammingReserve p k ≤ 2^(EC+EX+ER+5) := by
    have hF' : 2*adaptiveNativeCallFactor p m ≤ 2^(EC+EX+3) := by
      calc
        2*adaptiveNativeCallFactor p m ≤ 2*2^(EC+EX+2) := Nat.mul_le_mul_left 2 hF
        _ = 2^(EC+EX+3) := by rw [pow_succ]; ring
    have hR' : 2*Interchange.hammingReserve p k ≤ 2^(EC+EX+ER+3) := by
      calc
        2*Interchange.hammingReserve p k ≤ 2*2^ER := Nat.mul_le_mul_left 2 hreserve
        _ = 2^(ER+1) := by rw [pow_succ]; ring
        _ ≤ 2^(EC+EX+ER+3) := by
          apply Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ))
          omega
    have hF'' : 2*adaptiveNativeCallFactor p m ≤ 2^(EC+EX+ER+3) :=
      hF'.trans (by
        apply Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ))
        omega)
    calc
      _ ≤ 2^(EC+EX+ER+3) + 2^(EC+EX+ER+3) := Nat.add_le_add hF'' hR'
      _ = 2^(EC+EX+ER+4) := by
        calc
          _ = 2 * 2^(EC+EX+ER+3) := by omega
          _ = 2^(EC+EX+ER+4) := by rw [pow_succ]; ring
      _ ≤ 2^(EC+EX+ER+5) := by
        apply Nat.pow_le_pow_right (by norm_num : 0 < (2:ℕ))
        omega
  have hreal : ((2*adaptiveNativeCallFactor p m +
      2*Interchange.hammingReserve p k : ℕ) : ℝ) ≤ (2 : ℝ)^(EC+EX+ER+5) :=
    by exact_mod_cast hthetaNat
  simpa [adaptiveNativeLedgerTheta, adaptiveNativeLedgerExponent,
    adaptiveNativeCallFactor, k, EC, EX, ER] using hreal

/-- Taking the logarithm of the explicit ledger envelope isolates the
square-root cancellation exactly; no asymptotic estimate is used here. -/
theorem adaptiveNativeRawExcess_le_exponent (p m : ℕ) [Fact p.Prime]
    (hm : 2 ≤ m) :
    adaptiveNativeRawExcess p m ≤
      (adaptiveNativeLedgerExponent p m : ℝ) * Real.log 2 -
        Real.log (m : ℝ) / 2 := by
  have hmpos : 0 < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
  have htheta : 0 < adaptiveNativeLedgerTheta p m := by
    dsimp [adaptiveNativeLedgerTheta, adaptiveNativeCallFactor]
    positivity
  have hsqrt : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmpos
  have hratio : adaptiveNativeLedgerTheta p m / Real.sqrt (m : ℝ) ≤
      (2 : ℝ)^adaptiveNativeLedgerExponent p m / Real.sqrt (m : ℝ) :=
    div_le_div_of_nonneg_right (adaptiveNativeLedgerTheta_le_pow2 p m hm) hsqrt.le
  have hlog := Real.log_le_log (div_pos htheta hsqrt) hratio
  have heq : Real.log ((2 : ℝ)^adaptiveNativeLedgerExponent p m /
      Real.sqrt (m : ℝ)) =
      (adaptiveNativeLedgerExponent p m : ℝ) * Real.log 2 -
        Real.log (m : ℝ) / 2 := by
    rw [Real.log_div (by positivity) (by positivity), Real.log_pow,
      Real.log_sqrt hmpos.le]
  rw [adaptiveNativeRawExcess]
  exact hlog.trans_eq heq

/-- The repair-pencil prefactor is the unique part of the binary ledger
exponent that carries a half-logarithm of m; the pinned pencil-price bound
cancels it against the normalized square root, leaving only a secondary log. -/
theorem adaptive_pencil_log_cancellation (m : ℕ) (hm : 2 ≤ m) :
    (Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) : ℝ) * Real.log 2 -
        Real.log (m : ℝ) / 2 ≤
      Real.log 20 + 2*Real.log 2 +
        Real.log (Real.log (2*(m:ℝ)) + 1) / 2 := by
  let o := InterchangeROMRepair.Sizes.pencilOrder m
  let x := (m:ℝ) * Real.log (2*(m:ℝ))
  have hmpos : 0 < (m:ℝ) := by exact_mod_cast (by omega : 0 < m)
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hoPos : 0 < o := by
    dsimp [o, InterchangeROMRepair.Sizes.pencilOrder]
    positivity
  have hln2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogMm : 0 < Real.log (2*(m:ℝ)) :=
    Real.log_pos (by nlinarith [hm1])
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg m) hlogMm.le
  have hprice := InterchangeROMRepair.Sizes.pencil_price hm
  have hprice' : (o:ℝ) ≤ 16*Real.sqrt x + 4 := by
    dsimp [x, o]
    nlinarith [hprice]
  have hsqrt : 1 ≤ Real.sqrt (x+1) := by
    have hxs : 0 ≤ Real.sqrt (x+1) := Real.sqrt_nonneg _
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ x+1)
    nlinarith [hxs]
  have hroot : Real.sqrt x ≤ Real.sqrt (x+1) :=
    Real.sqrt_le_sqrt (by linarith)
  have hoBound : (o:ℝ) ≤ 20*Real.sqrt (x+1) := by
    nlinarith [hprice', hsqrt, hroot]
  have hlogOrder : Real.log (o:ℝ) ≤
      Real.log 20 + Real.log (x+1)/2 := by
    have h := Real.log_le_log (by positivity : 0 < (o:ℝ)) hoBound
    rw [Real.log_mul (by norm_num : (20:ℝ) ≠ 0)
        (ne_of_gt (Real.sqrt_pos.2 (by linarith : 0 < x+1))),
      Real.log_sqrt (by linarith : 0 ≤ x+1)] at h
    exact h
  have hclog : Nat.clog 2 o ≤ Nat.log 2 o + 1 := by
    apply Nat.clog_le_of_le_pow
    exact (Nat.lt_pow_succ_log_self (b:=2) Nat.one_lt_two o).le
  have hnatlog : (Nat.log 2 o : ℝ) * Real.log 2 ≤ Real.log (o:ℝ) := by
    have hpow := Nat.pow_log_le_self 2 (Nat.ne_of_gt hoPos)
    have hcast : (2:ℝ)^(Nat.log 2 o) ≤ (o:ℝ) := by exact_mod_cast hpow
    have hlog := Real.log_le_log (by positivity : (0:ℝ) < 2^(Nat.log 2 o)) hcast
    simpa only [Real.log_pow] using hlog
  have hclogReal : (Nat.clog 2 o:ℝ)*Real.log 2 ≤
      Real.log (o:ℝ) + Real.log 2 := by
    have hc : (Nat.clog 2 o:ℝ) ≤ (Nat.log 2 o:ℝ)+1 := by exact_mod_cast hclog
    have hmul := mul_le_mul_of_nonneg_right hc hln2.le
    nlinarith [hnatlog]
  have harg : x+1 ≤ (m:ℝ)*(Real.log (2*(m:ℝ))+1) := by
    dsimp [x]
    nlinarith [hm1]
  have hlogArg : Real.log (x+1) ≤
      Real.log (m:ℝ) + Real.log (Real.log (2*(m:ℝ))+1) := by
    have h := Real.log_le_log (by linarith : 0 < x+1) harg
    rw [Real.log_mul hmpos.ne' (by positivity)] at h
    exact h
  linarith [hclogReal, hlogOrder, hlogArg]

/-- The normalized ledger drops the full half-logarithm of the arity against
the pinned pencil-price factor. The remaining exponent contains only the
radix, incidence, and polynomial-in-prime charges. -/
theorem adaptiveNativeRawExcess_le_residual_exponent (p m : ℕ)
    [Fact p.Prime] (hm : 2 ≤ m) :
    adaptiveNativeRawExcess p m ≤
      ((adaptiveNativeLedgerExponent p m -
        Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) : ℕ) : ℝ) *
          Real.log 2 + Real.log 20 + 2*Real.log 2 +
            Real.log (Real.log (2*(m:ℝ)) + 1) / 2 := by
  have hraw := adaptiveNativeRawExcess_le_exponent p m hm
  have hcancel := adaptive_pencil_log_cancellation m hm
  have hle : (adaptiveNativeLedgerExponent p m -
      Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) : ℕ) +
      Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) =
      adaptiveNativeLedgerExponent p m := by
    have hpencil : Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) ≤
        adaptiveNativeLedgerExponent p m := by
      dsimp [adaptiveNativeLedgerExponent]
      omega
    omega
  rw [← hle] at hraw
  rw [Nat.cast_add] at hraw
  linarith

/-- The exact left side of the sharp-ledger selector premise has the same
residual exponent bound, with only its explicit `log 3` setup charge added. -/
theorem adaptiveNativeSharpSelectorCharge_le_residual (p m : ℕ)
    [Fact p.Prime] (hm : 2 ≤ m) :
    Real.log (3 * Real.exp (adaptiveNativeRawExcess p m)) ≤
      Real.log 3 +
        ((adaptiveNativeLedgerExponent p m -
          Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) : ℕ) : ℝ) *
            Real.log 2 + Real.log 20 + 2*Real.log 2 +
              Real.log (Real.log (2*(m:ℝ)) + 1) / 2 := by
  have h := adaptiveNativeRawExcess_le_residual_exponent p m hm
  have hlog : Real.log (3 * Real.exp (adaptiveNativeRawExcess p m)) =
      Real.log 3 + adaptiveNativeRawExcess p m := by
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0)
      (ne_of_gt (Real.exp_pos _)), Real.log_exp]
  rw [hlog]
  linarith

set_option maxHeartbeats 1000000 in
/-- The actual normalized native ledger, including the prime-dependent
incidence factor, is bounded by the cubic-root profile of the arity bit
length. This is the quantitative selector estimate consumed by the sharp
child-volume ledger. -/
theorem adaptiveNativeSharpSelectorCharge_le_cubic_profile {m : ℕ}
    (hm : 2 ≤ m) :
    Real.log (3 * Real.exp (adaptiveNativeRawExcess
        (adaptivePrimeForArity m) m)) ≤
      30000 * (Nat.log 2 (2+m) : ℝ)^(2/3 : ℝ) *
        (Nat.log 2 (2+Nat.log 2 (2+m)) : ℝ)^(1/3 : ℝ) := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  let p := adaptivePrimeForArity m
  let S := (t : ℝ)^(2/3 : ℝ) * (L : ℝ)^(1/3 : ℝ)
  have ht0 : 2 ≤ t := by
    dsimp [t]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
    omega
  have hT : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  have hLnat : 1 ≤ L := by
    dsimp [L]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    norm_num
  have hL : 1 ≤ (L : ℝ) := by exact_mod_cast hLnat
  have hpowT := Real.one_le_rpow hT (by norm_num : (0:ℝ) ≤ 2/3)
  have hpowL := Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 1/3)
  have hS1 : 1 ≤ S := by
    dsimp [S]
    calc
      1 = 1 * 1 := by ring
      _ ≤ (t : ℝ)^(2/3 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_right hpowT (by norm_num)
      _ ≤ (t : ℝ)^(2/3 : ℝ) * (L : ℝ)^(1/3 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowL (by positivity)
  have hpowTleS : (t : ℝ)^(2/3 : ℝ) ≤ S := by
    dsimp [S]
    calc
      (t:ℝ)^(2/3 : ℝ) = (t:ℝ)^(2/3 : ℝ) * 1 := by ring
      _ ≤ (t:ℝ)^(2/3 : ℝ) * (L:ℝ)^(1/3 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowL
          (Real.rpow_nonneg (by positivity : 0 ≤ (t:ℝ)) (2/3 : ℝ))
  have htSqrt : (t : ℝ)^(1/2 : ℝ) ≤ (t : ℝ)^(2/3 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le hT (by norm_num)
  have hsqrt : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 (by positivity)
  have hlogSqrt := Real.log_le_sub_one_of_pos hsqrt
  have hlogtEq : Real.log (t : ℝ) = 2*Real.log (Real.sqrt (t : ℝ)) := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ (t : ℝ)), Real.log_pow]
    norm_num
  have hlogt : Real.log (t : ℝ) ≤ 2*(t : ℝ)^(2/3 : ℝ) := by
    rw [hlogtEq]
    rw [Real.sqrt_eq_rpow] at hlogSqrt ⊢
    nlinarith [htSqrt]
  have hpowNat : (2+m : ℕ) < 2^(t+1) := by
    simpa [t] using Nat.lt_pow_succ_log_self (b:=2) Nat.one_lt_two (2+m)
  have hpowR : (2+m : ℝ) < (2 : ℝ)^(t+1) := by exact_mod_cast hpowNat
  have hpow2m : (2:ℝ)*(m:ℝ) < (2:ℝ)^(t+2) := by
    calc
      (2:ℝ)*(m:ℝ) < 2*(2+m) := by nlinarith
      _ < 2*(2:ℝ)^(t+1) := mul_lt_mul_of_pos_left hpowR (by norm_num)
      _ = (2:ℝ)^(t+2) := by rw [pow_succ]; ring
  have hlog2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    nlinarith
  have hlog2m : Real.log (2*(m:ℝ)) ≤ t+2 := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < 2*(m:ℝ)) hpow2m.le
    rw [Real.log_pow] at h
    have hlog2mul := mul_le_mul_of_nonneg_left hlog2 (by positivity : 0 ≤ (t:ℝ)+2)
    calc
      Real.log (2*(m:ℝ)) ≤ ((t:ℝ)+2)*Real.log 2 := by
        simpa [Nat.cast_add] using h
      _ ≤ t+2 := by simpa using hlog2mul
  have htReal : 2 ≤ (t:ℝ) := by exact_mod_cast ht0
  have harg : Real.log (2*(m:ℝ))+1 ≤ 3*t := by
    nlinarith [hlog2m, htReal]
  have hlogarg : Real.log (Real.log (2*(m:ℝ))+1) ≤ Real.log 3 +
      Real.log (t : ℝ) := by
    have h := Real.log_le_log (by
      have hm' : (2:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (by omega : 2 ≤ 2*m)
      have hp := Real.log_pos (by nlinarith : (1:ℝ) < 2*(m:ℝ))
      linarith) harg
    rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0) (by exact_mod_cast (by omega : t ≠ 0))] at h
    exact h
  have hlog3 : Real.log 3 ≤ 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
    linarith
  have hlog20 : Real.log 20 ≤ 19 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 20)
    linarith
  have hlogargBound : Real.log (Real.log (2*(m:ℝ))+1) ≤ 2+2*S := by
    calc
      Real.log (Real.log (2*(m:ℝ))+1) ≤ Real.log 3 + Real.log (t:ℝ) := hlogarg
      _ ≤ 2 + 2*S := by nlinarith [hlogt, hlog3, hpowTleS]
  have hprime := adaptivePrimeForArity_square_secondary_le_rpow hm
  have hprime' : (p : ℝ)^2*(L:ℝ) ≤ 280*S := by
    have hprime'' : (p : ℝ)^2*(L:ℝ) ≤
        280*(t:ℝ)^(2/3 : ℝ)*(L:ℝ)^(1/3 : ℝ) := by
      change (adaptivePrimeForArity m : ℝ)^2*(L:ℝ) ≤
        280*(t:ℝ)^(2/3 : ℝ)*(L:ℝ)^(1/3 : ℝ)
      exact hprime
    calc
      _ ≤ 280*(t:ℝ)^(2/3 : ℝ)*(L:ℝ)^(1/3 : ℝ) := hprime''
      _ = 280*S := by dsimp [S]; ring
  letI : Fact p.Prime := ⟨(adaptivePrimeForArity_spec m).2.2⟩
  have hresNat := adaptiveNativeResidualExponent_le_prime_square_secondary hm
  have hres : (adaptiveNativeResidualExponent p m : ℝ) ≤ 100*(p:ℝ)^2*(L:ℝ) := by
    have h := hresNat
    exact_mod_cast h
  have hcharge := adaptiveNativeSharpSelectorCharge_le_residual p m hm
  have hpencil : Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) ≤
      adaptiveNativeLedgerExponent p m := by
    dsimp [adaptiveNativeLedgerExponent]
    omega
  have hsplit := adaptiveNativeLedgerExponent_split p m
  have hdiff : adaptiveNativeLedgerExponent p m -
      Nat.clog 2 (InterchangeROMRepair.Sizes.pencilOrder m) =
        adaptiveNativeResidualExponent p m := by omega
  have hcharge' : Real.log (3 * Real.exp (adaptiveNativeRawExcess p m)) ≤
      Real.log 3 + (adaptiveNativeResidualExponent p m : ℝ)*Real.log 2 +
        Real.log 20+2*Real.log 2+
          Real.log (Real.log (2*(m:ℝ))+1)/2 := by
    simpa [hdiff] using hcharge
  have hrawBound : Real.log (3 * Real.exp (adaptiveNativeRawExcess p m)) ≤
      30000*S := by
    calc
      _ ≤ Real.log 3 + (adaptiveNativeResidualExponent p m : ℝ)*Real.log 2 +
          Real.log 20+2*Real.log 2+
            Real.log (Real.log (2*(m:ℝ))+1)/2 := hcharge'
      _ ≤ 2 + 100*(p:ℝ)^2*(L:ℝ) + 19+2+ (2+2*S)/2 := by
        have hresnonneg : 0 ≤ (adaptiveNativeResidualExponent p m : ℝ) := by
          exact_mod_cast Nat.zero_le (adaptiveNativeResidualExponent p m)
        nlinarith [hres, hprime', hlog2, hlog3, hlog20, hlogargBound]
      _ ≤ 30000*S := by nlinarith [hprime', hS1]
  simpa [p,t,L,S, mul_assoc] using hrawBound

/-- Convert the binary arity logarithms in the actual selector invoice to
the natural-log profile expected by the adaptive width interpolation. -/
theorem adaptiveNativeSharpSelectorCharge_le_natural_profile {m : ℕ}
    (hm : 2 ≤ m) :
    Real.log (3 * Real.exp (adaptiveNativeRawExcess
        (adaptivePrimeForArity m) m)) ≤
      (30000 * (4 : ℝ)^(2/3 : ℝ) * (12 : ℝ)^(1/3 : ℝ)) *
        (Real.log (m : ℝ))^(2/3 : ℝ) *
          (Real.log (2 + Real.log (m : ℝ)))^(1/3 : ℝ) := by
  let t := Nat.log 2 (2+m)
  let L := Nat.log 2 (2+t)
  let x := Real.log (m : ℝ)
  have hlog2lower : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hx : Real.log 2 ≤ x := by
    have hmR : (2:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 2) hmR
    simpa using h
  have hpowTnat : 2^t ≤ 2+m := Nat.pow_log_le_self 2 (by omega)
  have hpowTr : (2:ℝ)^t ≤ (2+m:ℝ) := by exact_mod_cast hpowTnat
  have hlogT : (t:ℝ)*Real.log 2 ≤ Real.log (2+m:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^t) hpowTr
    rw [Real.log_pow] at h
    exact h
  have hlogUpper : Real.log (2+m:ℝ) ≤ x+Real.log 2 := by
    have hsmall : (2+m:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast (by omega : 2+m ≤ 2*m)
    have h := Real.log_le_log (by positivity : (0:ℝ) < (2+m:ℝ)) hsmall
    rw [Real.log_mul (by norm_num : (2:ℝ) ≠ 0) (by exact_mod_cast (by omega : m ≠ 0))] at h
    simpa [x, add_comm] using h
  have htBound : (t:ℝ) ≤ 4*x := by
    have hmul := mul_le_mul_of_nonneg_left hlog2lower (by positivity : 0 ≤ (t:ℝ))
    have htx : (t:ℝ)/2 ≤ x+Real.log 2 := by nlinarith [hlogT,hlogUpper,hmul]
    have hsmall : 1 ≤ 2*x := by nlinarith [hx,hlog2lower]
    nlinarith [htx,hsmall]
  have hpowLnat : 2^L ≤ 2+t := Nat.pow_log_le_self 2 (by omega)
  have hpowLr : (2:ℝ)^L ≤ (2+t:ℝ) := by exact_mod_cast hpowLnat
  have hlogL : (L:ℝ)*Real.log 2 ≤ Real.log (2+t:ℝ) := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^L) hpowLr
    rw [Real.log_pow] at h
    exact h
  have hxnonneg : 0 ≤ x :=
    (Real.log_pos (by norm_num : (1:ℝ) < 2)).le.trans hx
  have hlogArgBound : Real.log (2+t:ℝ) ≤ 2*Real.log 2 + Real.log (2+x) := by
    have hTupper : (2+t:ℝ) ≤ 4*(2+x) := by
      nlinarith [htBound]
    have h := Real.log_le_log (by positivity : (0:ℝ) < 2+t) hTupper
    rw [Real.log_mul (by norm_num : (4:ℝ) ≠ 0) (by positivity)] at h
    have hlog4 : Real.log 4 = 2*Real.log 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.log_pow]
      norm_num
    rw [hlog4] at h
    exact h
  have hLBound : (L:ℝ) ≤ 12*Real.log (2+x) := by
    have hmul := mul_le_mul_of_nonneg_left hlog2lower (by positivity : 0 ≤ (L:ℝ))
    have hlog2nonneg : 0 ≤ Real.log 2 := by linarith [hlog2lower]
    have hlog2x : Real.log 2 ≤ Real.log (2+x) :=
      Real.log_le_log (by norm_num) (by nlinarith [hxnonneg])
    nlinarith [hlogL,hlogArgBound,hmul,hlog2x,hlog2nonneg]
  have hpowT : (t:ℝ)^(2/3 : ℝ) ≤ (4*x)^(2/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) htBound (by norm_num)
  have hpowLL : (L:ℝ)^(1/3 : ℝ) ≤ (12*Real.log (2+x))^(1/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) hLBound (by norm_num)
  have hprod : (t:ℝ)^(2/3 : ℝ)*(L:ℝ)^(1/3 : ℝ) ≤
      (4*x)^(2/3 : ℝ)*(12*Real.log (2+x))^(1/3 : ℝ) := by
    calc
      (t:ℝ)^(2/3 : ℝ)*(L:ℝ)^(1/3 : ℝ) ≤
          (4*x)^(2/3 : ℝ)*(L:ℝ)^(1/3 : ℝ) :=
        mul_le_mul_of_nonneg_right hpowT (Real.rpow_nonneg (by positivity) _)
      _ ≤ (4*x)^(2/3 : ℝ)*(12*Real.log (2+x))^(1/3 : ℝ) :=
        mul_le_mul_of_nonneg_left hpowLL (Real.rpow_nonneg (by positivity) _)
  have hbin := adaptiveNativeSharpSelectorCharge_le_cubic_profile hm
  have hconst : 0 ≤ (30000:ℝ) := by norm_num
  calc
    _ ≤ 30000*(t:ℝ)^(2/3 : ℝ)*(L:ℝ)^(1/3 : ℝ) := by simpa [t,L] using hbin
    _ ≤ 30000*(4*x)^(2/3 : ℝ)*(12*Real.log (2+x))^(1/3 : ℝ) := by
      simpa [mul_assoc] using mul_le_mul_of_nonneg_left hprod hconst
    _ = (30000*(4:ℝ)^(2/3 : ℝ)*(12:ℝ)^(1/3 : ℝ)) *
        x^(2/3 : ℝ)*(Real.log (2+x))^(1/3 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hxnonneg,
        Real.mul_rpow (by norm_num) (Real.log_nonneg (by nlinarith [hxnonneg]))]
      ring

/-- The actual arity schedule places the complete emitted-request charge
inside the sharp one-frame profile once the integer shift parameter is at
least one. The explicit coefficient decays with the shift, so the setup
parameter can be chosen before the recursive width is known. -/
theorem adaptiveNativeSharpSelectorCharge_le_arity_profile
    {b w : ℕ} (hb : 1 ≤ b)
    (he : 0 < AdaptiveTape.interchangeExponent b w)
    (hy : 2 ≤ Real.log (2 + (w : ℝ))) :
    Real.log (3 * Real.exp (adaptiveNativeRawExcess
        (adaptivePrimeForArity (AdaptiveTape.interchangeArity b w))
        (AdaptiveTape.interchangeArity b w)) ) ≤
      (30000 * (4 : ℝ)^(2/3 : ℝ) * (12 : ℝ)^(1/3 : ℝ) *
        (2 / (2 : ℝ)^b)^(2/3 : ℝ) * (2 : ℝ)^(1/3 : ℝ)) *
        AdaptiveTape.adaptiveSharpOneFrameProfile
          (Real.log (2 + (w : ℝ))) := by
  let m := AdaptiveTape.interchangeArity b w
  let y := Real.log (2 + (w : ℝ))
  let t := Real.log (m : ℝ)
  let a := 2 / (2 : ℝ)^b
  have hm : 2 ≤ m := by
    dsimp [m, AdaptiveTape.interchangeArity]
    have : 0 < 2 ^ AdaptiveTape.interchangeExponent b w :=
      Nat.two_pow_pos _
    omega
  have ht : 0 ≤ t := by
    dsimp [t]
    exact Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by omega))
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have ha1 : a ≤ 1 := by
    dsimp [a]
    have hden : (2 : ℝ) ≤ (2 : ℝ)^b := by
      exact_mod_cast (show 2 ≤ 2^b by
        have hpow : 2^1 ≤ 2^b := Nat.pow_le_pow_right (by omega) hb
        simpa using hpow)
    exact (div_le_one (by positivity)).2 (by linarith)
  have hy0 : 0 ≤ y := by dsimp [y]; linarith
  have hsq := AdaptiveTape.interchangeArity_sq_log_mul (b:=b) (w:=w) he
  have hlog2le : Real.log 2 ≤ 1 := by
    have := Real.add_one_le_exp (Real.log 2)
    rw [Real.exp_log (by norm_num : (0:ℝ) < 2)] at this
    linarith
  have hscaledSq : ((2:ℝ)^b * t)^2 ≤ 4*y := by
    dsimp [t, y] at hsq ⊢
    nlinarith [hsq, hlog2le, Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)]
  have hsqrt : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0
  have hscaled : (2:ℝ)^b * t ≤ 2 * Real.sqrt y := by
    have hleft : 0 ≤ (2:ℝ)^b * t := mul_nonneg (by positivity) ht
    have hroot := Real.sqrt_le_sqrt hscaledSq
    rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hleft,
      show 4*y = 2^2*y by ring,
      Real.sqrt_mul (by norm_num : (0:ℝ) ≤ (2:ℝ)^2),
      Real.sqrt_sq_eq_abs, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at hroot
    simpa using hroot
  have htsel : t ≤ a * Real.sqrt y := by
    dsimp [a]
    calc
      t = ((2:ℝ)^b * t) / (2:ℝ)^b := by field_simp
      _ ≤ (2 * Real.sqrt y) / (2:ℝ)^b :=
        div_le_div_of_nonneg_right hscaled (by positivity)
      _ = (2 / (2:ℝ)^b) * Real.sqrt y := by ring
  have hE := adaptiveNativeSharpSelectorCharge_le_natural_profile hm
  have hE' : Real.log (3 * Real.exp (adaptiveNativeRawExcess
      (adaptivePrimeForArity m) m)) ≤
      (30000 * (4 : ℝ)^(2/3 : ℝ) * (12 : ℝ)^(1/3 : ℝ)) *
        (t^(2/3 : ℝ) * Real.log (2+t)^(1/3 : ℝ)) := by
    simpa [m, t, mul_assoc] using hE
  have hinterp := AdaptiveTape.adaptive_selector_interpolation_excess
    ht ha ha1 hy htsel
  have hlogy : 0 ≤ Real.log y := Real.log_nonneg (by linarith [hy])
  have hroot : (y^(1/2 : ℝ))^(2/3 : ℝ) = y^(1/3 : ℝ) := by
    rw [← Real.rpow_mul hy0]
    congr 1 <;> norm_num
  have hfactor : (a * Real.sqrt y)^(2/3 : ℝ) *
      (2 * Real.log y)^(1/3 : ℝ) =
      a^(2/3 : ℝ) * 2^(1/3 : ℝ) *
        AdaptiveTape.adaptiveSharpOneFrameProfile y := by
    rw [Real.mul_rpow ha (Real.sqrt_nonneg y),
      Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hlogy,
      Real.sqrt_eq_rpow, hroot]
    norm_num [AdaptiveTape.adaptiveSharpOneFrameProfile]
    ring
  calc
    _ ≤ (30000 * (4:ℝ)^(2/3 : ℝ) * (12:ℝ)^(1/3 : ℝ)) *
        (t^(2/3 : ℝ) * Real.log (2+t)^(1/3 : ℝ)) := hE'
    _ ≤ (30000 * (4:ℝ)^(2/3 : ℝ) * (12:ℝ)^(1/3 : ℝ)) *
        ((a * Real.sqrt y)^(2/3 : ℝ) * (2 * Real.log y)^(1/3 : ℝ)) :=
      mul_le_mul_of_nonneg_left hinterp (by positivity)
    _ = _ := by
      rw [hfactor]
      dsimp [a]
      ring

/-- The schedule's one-frame selector coefficient can be made smaller than
any prescribed positive budget by choosing the shift parameter once. -/
theorem exists_interchangeShift_selector_coefficient {η : ℝ} (hη : 0 < η) :
    ∃ b : ℕ, 1 ≤ b ∧
      30000 * (4 : ℝ)^(2/3 : ℝ) * (12 : ℝ)^(1/3 : ℝ) *
        (2 / (2 : ℝ)^b)^(2/3 : ℝ) * (2 : ℝ)^(1/3 : ℝ) ≤ η := by
  let Q := 30000 * (4 : ℝ)^(2/3 : ℝ) *
    (12 : ℝ)^(1/3 : ℝ) * (2 : ℝ)^(1/3 : ℝ)
  let r := min (1 : ℝ) (η / (2*Q))
  have hQ : 0 < Q := by dsimp [Q]; positivity
  have hr : 0 < r := by
    dsimp [r]
    exact lt_min (by norm_num) (by positivity)
  have hr1 : r ≤ 1 := min_le_left _ _
  have hrη : r ≤ η / (2*Q) := min_le_right _ _
  obtain ⟨b, hbpow⟩ := pow_unbounded_of_one_lt (2 / r^3)
    (by norm_num : (1:ℝ) < 2)
  have hb : 1 ≤ b := by
    by_contra hn
    have : b = 0 := by omega
    subst b
    have hrSq : r^2 ≤ 1 := by nlinarith [hr, hr1]
    have hr3 : r^3 ≤ 1 := by
      calc
        r^3 = r^2*r := by ring
        _ ≤ 1*r := mul_le_mul_of_nonneg_right hrSq hr.le
        _ ≤ 1 := by nlinarith [hr1]
    have hpow0 : 2/r^3 < 1 := by simpa using hbpow
    have hcontr : 2 < r^3 := by
      have hh := (div_lt_iff₀ (by positivity : (0:ℝ) < r^3)).mp hpow0
      simpa only [one_mul] using hh
    linarith
  have hcross : 2 < (2:ℝ)^b * r^3 := by
    exact (div_lt_iff₀ (by positivity : (0:ℝ) < r^3)).mp hbpow
  have ha : 2 / (2:ℝ)^b ≤ r^3 := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (2:ℝ)^b)).2
    nlinarith
  have hpow : (2 / (2:ℝ)^b)^(2/3 : ℝ) ≤ (r^3)^(2/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) ha (by norm_num)
  have hpowEq : (r^3)^(2/3 : ℝ) = r^2 := by
    calc
      (r^3)^(2/3 : ℝ) = (r^(3:ℝ))^(2/3 : ℝ) := by
        exact (congrArg (fun z : ℝ => z^(2/3 : ℝ))
          (Real.rpow_natCast r 3)).symm
      _ = r^((3:ℝ)*(2/3:ℝ)) := by rw [← Real.rpow_mul hr.le]
      _ = r^(2:ℝ) := by rw [show (3:ℝ)*(2/3:ℝ) = 2 by norm_num]
      _ = r^2 := Real.rpow_natCast r 2
  have hrSq : r^2 ≤ r := by nlinarith
  have hcoef : Q * (2 / (2:ℝ)^b)^(2/3 : ℝ) ≤ Q*r := by
    calc
      _ ≤ Q * (r^3)^(2/3 : ℝ) := mul_le_mul_of_nonneg_left hpow hQ.le
      _ = Q * r^2 := by rw [hpowEq]
      _ ≤ Q*r := mul_le_mul_of_nonneg_left hrSq hQ.le
  have hsmall : Q*r ≤ η/2 := by
    calc
      Q*r ≤ Q*(η/(2*Q)) := mul_le_mul_of_nonneg_left hrη hQ.le
      _ = η/2 := by field_simp
  refine ⟨b, hb, ?_⟩
  have hfinish : Q * (2 / (2:ℝ)^b)^(2/3 : ℝ) ≤ η := by
    exact hcoef.trans (hsmall.trans (by linarith))
  convert hfinish using 1 <;> dsimp [Q] <;> ring

/-- A concrete small shift suffices for a unit one-frame charge coefficient.
This gives a fixed arity parameter without evaluating a real-valued search for
the shift. -/
theorem adaptiveNativeSelectorCoefficient_eighty :
    30000 * (4 : ℝ)^(2/3 : ℝ) * (12 : ℝ)^(1/3 : ℝ) *
      (2 / (2 : ℝ)^80)^(2/3 : ℝ) * (2 : ℝ)^(1/3 : ℝ) ≤ 1 := by
  have h1 : (4 : ℝ)^(2/3 : ℝ) ≤ 4 :=
    by simpa using (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 4) (by norm_num : (2/3:ℝ) ≤ 1))
  have h2 : (12 : ℝ)^(1/3 : ℝ) ≤ 12 :=
    by simpa using (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 12) (by norm_num : (1/3:ℝ) ≤ 1))
  have h3 : (2 : ℝ)^(1/3 : ℝ) ≤ 2 :=
    by simpa using (Real.rpow_le_rpow_of_exponent_le
      (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (1/3:ℝ) ≤ 1))
  have ha : 2 / (2 : ℝ)^80 ≤ 1 / (2 : ℝ)^60 := by norm_num
  have hp : (2 / (2 : ℝ)^80)^(2/3 : ℝ) ≤
      (1 / (2 : ℝ)^60)^(2/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) ha (by norm_num)
  have hx0 : 0 < (1 / (2 : ℝ)^60) := by positivity
  have hx1 : (1 / (2 : ℝ)^60) ≤ 1 := by norm_num
  have hroot : (1 / (2 : ℝ)^60)^(2/3 : ℝ) ≤ 1 / (2 : ℝ)^30 := by
    have h := Real.rpow_le_rpow_of_exponent_ge hx0 hx1
      (by norm_num : (1/2:ℝ) ≤ 2/3)
    have heq : (1 / (2 : ℝ)^60)^(1/2 : ℝ) = 1 / (2 : ℝ)^30 := by
      rw [← Real.sqrt_eq_rpow]
      apply (Real.sqrt_eq_iff_mul_self_eq (by positivity) (by positivity)).2
      field_simp
    exact h.trans_eq heq
  have hpowFinal : (2 / (2:ℝ)^80)^(2/3 : ℝ) ≤ 1 / (2:ℝ)^30 :=
    hp.trans hroot
  calc
    _ ≤ 30000*4*12*(1/(2:ℝ)^30)*2 := by gcongr
    _ ≤ 1 := by norm_num

/-- At the fixed shift 80 and above the explicit integer cutoff, the exact
emitted-call charge is at most one sharp-profile unit. This is the direct
`hExcess` instance for the normalized emitted-request ledger. -/
theorem adaptiveNativeSharpSelectorCharge_le_fixed_profile {w : ℕ}
    (hcut : (5 * 2^80)^2 ≤ Nat.log 2 (2+w)) :
    Real.log (3 * Real.exp (adaptiveNativeRawExcess
        (adaptivePrimeForArity (AdaptiveTape.interchangeArity 80 w))
        (AdaptiveTape.interchangeArity 80 w))) ≤
      AdaptiveTape.adaptiveSharpOneFrameProfile
        (Real.log (2 + (w : ℝ))) := by
  let L := Nat.log 2 (2+w)
  let y := Real.log (2 + (w : ℝ))
  have hfive : 5 ≤ AdaptiveTape.interchangeExponent 80 w :=
    AdaptiveTape.interchangeExponent_ge_five (b:=80) hcut
  have he : 0 < AdaptiveTape.interchangeExponent 80 w := by omega
  have hL4 : 4 ≤ L := by
    have : 4 ≤ (5 * 2^80)^2 := by norm_num
    exact this.trans hcut
  have hlog2lower : (1/2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9
    norm_num at h ⊢
    linarith
  have hpow : 2^L ≤ 2+w := Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2:ℝ)^L ≤ 2+(w:ℝ) := by exact_mod_cast hpow
  have hlog : (L:ℝ)*Real.log 2 ≤ y := by
    have h := Real.log_le_log (by positivity : (0:ℝ) < (2:ℝ)^L) hpowR
    rw [Real.log_pow] at h
    simpa [y] using h
  have hy : 2 ≤ y := by
    have hLcast : (4:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL4
    have hln : (0:ℝ) ≤ Real.log 2 := by linarith [hlog2lower]
    nlinarith [hlog, mul_le_mul_of_nonneg_right hLcast hln]
  have hcharge := adaptiveNativeSharpSelectorCharge_le_arity_profile
    (b:=80) (w:=w) (by norm_num) he hy
  have hprof : 0 ≤ AdaptiveTape.adaptiveSharpOneFrameProfile y := by
    dsimp [AdaptiveTape.adaptiveSharpOneFrameProfile]
    apply mul_nonneg
    · exact Real.rpow_nonneg (by linarith [hy]) _
    · exact Real.rpow_nonneg (Real.log_nonneg (by linarith [hy])) _
  calc
    _ ≤ (30000 * (4:ℝ)^(2/3:ℝ) * (12:ℝ)^(1/3:ℝ) *
        (2/(2:ℝ)^80)^(2/3:ℝ) * (2:ℝ)^(1/3:ℝ)) *
          AdaptiveTape.adaptiveSharpOneFrameProfile y := hcharge
    _ ≤ AdaptiveTape.adaptiveSharpOneFrameProfile y := by
      simpa using (mul_le_mul_of_nonneg_right
        adaptiveNativeSelectorCoefficient_eighty hprof)

/-- A selector chosen from a common lower width remains charged at every
larger request width.  This is the uniform-family form needed by BMain:
the frame may use the minimum active width while the indexed requests can
have different widths. -/
theorem adaptiveNativeSharpSelectorCharge_le_source_width_profile
    {w v : ℕ} (hcut : (5 * 2^80)^2 ≤ Nat.log 2 (2+w)) (hwv : w ≤ v) :
    Real.log (3 * Real.exp (adaptiveNativeRawExcess
        (adaptivePrimeForArity (AdaptiveTape.interchangeArity 80 w))
        (AdaptiveTape.interchangeArity 80 w))) ≤
      AdaptiveTape.adaptiveSharpOneFrameProfile
        (Real.log (2 + (v : ℝ))) := by
  have hcharge := adaptiveNativeSharpSelectorCharge_le_fixed_profile
    (w:=w) hcut
  have hL4 : 4 ≤ Nat.log 2 (2+w) := by
    exact (by norm_num : 4 ≤ (5 * 2^80)^2).trans hcut
  have hpow : 2 ^ Nat.log 2 (2+w) ≤ 2+w :=
    Nat.pow_log_le_self 2 (by omega)
  have hpowR : (2:ℝ) ^ Nat.log 2 (2+w) ≤ 2+(w:ℝ) := by
    exact_mod_cast hpow
  have hlog : (Nat.log 2 (2+w):ℝ) * Real.log 2 ≤
      Real.log (2+(w:ℝ)) := by
    have h := Real.log_le_log (by positivity : (0:ℝ) <
      (2:ℝ) ^ Nat.log 2 (2+w)) hpowR
    rw [Real.log_pow] at h
    exact h
  have hlog2nonneg : 0 ≤ Real.log 2 := by
    exact Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hy : 1 ≤ Real.log (2+(w:ℝ)) := by
    have hL : (4:ℝ) ≤ (Nat.log 2 (2+w):ℝ) := by exact_mod_cast hL4
    have hln : (1/2:ℝ) ≤ Real.log 2 := by
      have hh := Real.log_two_gt_d9
      norm_num at hh ⊢
      linarith
    nlinarith [hlog, mul_le_mul_of_nonneg_right hL hlog2nonneg, hln]
  have hrealwv : (w:ℝ) ≤ (v:ℝ) := by exact_mod_cast hwv
  have hyz : Real.log (2+(w:ℝ)) ≤ Real.log (2+(v:ℝ)) :=
    Real.log_le_log (by positivity) (by linarith)
  have hmono := AdaptiveTape.adaptiveSharpOneFrameProfile_mono hy hyz
  exact hcharge.trans hmono

/-- Family-shaped specialization of the source-width estimate.  If the one
frame has arity selected at a common lower width, the selector's exact native
charge meets `hExcess` for every request in the family. -/
theorem adaptiveNativeSharpSelectorCharge_le_family_profile
    {I : Type} {b : ℕ} (xs : I → InterchangeAddress.Request b) (w : ℕ)
    (hcut : (5 * 2^80)^2 ≤ Nat.log 2 (2+w))
    (hwidth : ∀ i, w ≤ (xs i).width) :
    ∀ i, Real.log (3 * Real.exp (adaptiveNativeRawExcess
        (adaptivePrimeForArity (AdaptiveTape.interchangeArity 80 w))
        (AdaptiveTape.interchangeArity 80 w))) ≤
      AdaptiveTape.adaptiveSharpOneFrameProfile
        (Real.log (2 + (xs i).width)) := by
  intro i
  exact adaptiveNativeSharpSelectorCharge_le_source_width_profile
    hcut (hwidth i)

/-- The excess profile is negligible compared with the square-root width
scale paid by the scheduled arity. -/
theorem adaptiveSharpOneFrameProfile_isLittleO_sqrt :
    AdaptiveTape.adaptiveSharpOneFrameProfile =o[atTop]
      (fun y : ℝ => Real.sqrt y) := by
  have h := (isBigO_refl (fun y : ℝ => y ^ (1/3 : ℝ)) atTop).mul_isLittleO
    (isLittleO_log_rpow_rpow_atTop (1/3 : ℝ)
      (by norm_num : 0 < (1/6 : ℝ)))
  unfold AdaptiveTape.adaptiveSharpOneFrameProfile
  apply h.congr' (EventuallyEq.rfl)
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  change y ^ (1/3 : ℝ) * y ^ (1/6 : ℝ) = Real.sqrt y
  rw [← Real.rpow_add hy, show (1/3 : ℝ) + 1/6 = 1/2 by norm_num,
    ← Real.sqrt_eq_rpow]

/-- The scheduled arity has logarithm at least a fixed multiple of the
square-root logarithmic width.  The integer square-root rounding is absorbed
by the `+1` in the exact exponent bound. -/
theorem adaptiveNativeArity_log_ge_sqrt {w : ℕ}
    (hcut : (5 * 2^80)^2 ≤ Nat.log 2 (2+w)) :
    (Real.log 2 / (2 * (2:ℝ)^80)) *
        Real.sqrt (Real.log (2 + (w:ℝ))) ≤
      Real.log (AdaptiveTape.interchangeArity 80 w) := by
  let L := Nat.log 2 (2+w)
  let e := AdaptiveTape.interchangeExponent 80 w
  let d : ℝ := (2:ℝ)^80
  have he5 : 5 ≤ e := AdaptiveTape.interchangeExponent_ge_five hcut
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpowNat : 2^L ≤ 2+w := Nat.pow_log_le_self 2 (by omega)
  have hpowReal : (2:ℝ)^L ≤ 2+(w:ℝ) := by exact_mod_cast hpowNat
  have hyUpper : Real.log (2+(w:ℝ)) ≤ ((L:ℝ)+1)*Real.log 2 := by
    have hpowNat' : (2+w:ℕ) ≤ 2^(L+1) := by
      apply le_of_lt
      exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
    have hpowReal' : (2+(w:ℝ)) ≤ (2:ℝ)^(L+1) := by exact_mod_cast hpowNat'
    have hh := Real.log_le_log (by positivity : (0:ℝ)<(2+(w:ℝ))) hpowReal'
    rw [Real.log_pow] at hh
    simpa using hh
  have hlnle : Real.log 2 ≤ 1 := by
    have hh := Real.add_one_le_exp (Real.log 2)
    rw [Real.exp_log (by norm_num : (0:ℝ)<2)] at hh
    linarith
  have hysq : Real.log (2+(w:ℝ)) ≤ (d*((e:ℝ)+1))^2 := by
    have hsqNat := (AdaptiveTape.interchangeExponent_squared_bounds 80 w).2
    have hsq : (L:ℝ)+1 ≤ ((2:ℝ)^80*((e:ℝ)+1))^2 := by
      exact_mod_cast hsqNat
    calc
      _ ≤ ((L:ℝ)+1)*Real.log 2 := hyUpper
      _ ≤ (L:ℝ)+1 := mul_le_of_le_one_right (by positivity) hlnle
      _ ≤ _ := hsq
  have hroot : Real.sqrt (Real.log (2+(w:ℝ))) ≤ d*((e:ℝ)+1) := by
    have hh := Real.sqrt_le_sqrt hysq
    rw [Real.sqrt_sq (by positivity : 0 ≤ d*((e:ℝ)+1))] at hh
    exact hh
  have heReal : 1 ≤ (e:ℝ) := by exact_mod_cast (by omega : 1 ≤ e)
  have hroot' : Real.sqrt (Real.log (2+(w:ℝ))) ≤ 2*d*(e:ℝ) := by
    calc
      _ ≤ d*((e:ℝ)+1) := hroot
      _ ≤ d*(2*(e:ℝ)) := by nlinarith [le_of_lt (show (0:ℝ)<d by positivity)]
      _ = 2*d*(e:ℝ) := by ring
  have hpowLe : (2:ℝ)^e ≤ (AdaptiveTape.interchangeArity 80 w:ℝ) := by
    have hn : 2^e ≤ AdaptiveTape.interchangeArity 80 w := by
      simp [AdaptiveTape.interchangeArity, e]
    exact_mod_cast hn
  have hlogpow := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^e) hpowLe
  have hlogArity : (e:ℝ)*Real.log 2 ≤ Real.log (AdaptiveTape.interchangeArity 80 w) := by
    rw [Real.log_pow] at hlogpow
    exact hlogpow
  have hcoeff : (Real.log 2 / (2*d))*Real.sqrt (Real.log (2+(w:ℝ))) ≤
      (e:ℝ)*Real.log 2 := by
    calc
      _ ≤ (Real.log 2 / (2*d))*(2*d*(e:ℝ)) :=
        mul_le_mul_of_nonneg_left hroot' (by positivity)
      _ = (e:ℝ)*Real.log 2 := by
        field_simp [d, ne_of_gt hlog2pos]
  exact hcoeff.trans hlogArity

/-- The actual selector's logarithmic excess is eventually strictly below
any fixed positive gap above the square-root exponent, measured against the
logarithm of this same integer-selected arity. -/
theorem adaptiveNativeProfile_lt_exponentGap_logArity (j : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      AdaptiveTape.adaptiveSharpOneFrameProfile
          (Real.log (2 + (w:ℝ))) <
        (Generator.targetExponent j - 1/2) *
          Real.log (AdaptiveTape.interchangeArity 80 w) := by
  let δ := Generator.targetExponent j - (1/2 : ℝ)
  let c := Real.log 2 / (2 * (2:ℝ)^80)
  have hδ : 0 < δ := by
    dsimp [δ, Generator.targetExponent]
    have hj : (0:ℝ) < (j:ℝ)+2 := by positivity
    linarith [div_pos (show (0:ℝ)<1 by norm_num) hj]
  have hc : 0 < c := by
    dsimp [c]
    positivity
  have hy : Tendsto (fun w : ℕ => Real.log (2 + (w:ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp
      (tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop)
  have hsmall := (isLittleO_iff.mp adaptiveSharpOneFrameProfile_isLittleO_sqrt)
    (show 0 < δ*c/2 by positivity)
  let T : ℕ := (5 * 2^80)^2
  filter_upwards [hy.eventually hsmall,
      hy.eventually (eventually_ge_atTop ((T:ℝ)*Real.log 2+1)),
      hy.eventually (eventually_ge_atTop (1:ℝ))] with w hs hyT hy1
  let L := Nat.log 2 (2+w)
  have hpowNat : 2^L ≤ 2+w := Nat.pow_log_le_self 2 (by omega)
  have hpowReal : (2:ℝ)^L ≤ 2+(w:ℝ) := by exact_mod_cast hpowNat
  have hlogLower : (L:ℝ)*Real.log 2 ≤ Real.log (2+(w:ℝ)) := by
    have hh := Real.log_le_log (by positivity : (0:ℝ)<(2:ℝ)^L) hpowReal
    rw [Real.log_pow] at hh
    exact hh
  have hlogUpper : Real.log (2+(w:ℝ)) ≤ ((L:ℝ)+1)*Real.log 2 := by
    have hpNat : (2+w:ℕ) ≤ 2^(L+1) := by
      apply le_of_lt
      exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
    have hpReal : (2+(w:ℝ)) ≤ (2:ℝ)^(L+1) := by exact_mod_cast hpNat
    have hh := Real.log_le_log (by positivity : (0:ℝ)<(2+(w:ℝ))) hpReal
    rw [Real.log_pow] at hh
    simpa using hh
  have hcut : T ≤ L := by
    by_contra hn
    have hLT : L+1 ≤ T := by omega
    have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have : Real.log (2+(w:ℝ)) ≤ (T:ℝ)*Real.log 2 := by
      calc
        _ ≤ ((L:ℝ)+1)*Real.log 2 := hlogUpper
        _ ≤ (T:ℝ)*Real.log 2 := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hLT) hln.le
    linarith
  have hroot : c * Real.sqrt (Real.log (2+(w:ℝ))) ≤
      Real.log (AdaptiveTape.interchangeArity 80 w) := by
    have hlower := adaptiveNativeArity_log_ge_sqrt (w:=w) (by simpa [T] using hcut)
    simpa [c] using hlower
  have hpnonneg : 0 ≤ AdaptiveTape.adaptiveSharpOneFrameProfile
      (Real.log (2+(w:ℝ))) := by
    dsimp [AdaptiveTape.adaptiveSharpOneFrameProfile]
    apply mul_nonneg
    · exact Real.rpow_nonneg (by linarith) _
    · exact Real.rpow_nonneg (Real.log_nonneg hy1) _
  have hs' : AdaptiveTape.adaptiveSharpOneFrameProfile
      (Real.log (2+(w:ℝ))) ≤ (δ*c/2) *
        Real.sqrt (Real.log (2+(w:ℝ))) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg hpnonneg,
      abs_of_nonneg (Real.sqrt_nonneg _)] using hs
  have hlogpos : 0 < Real.log (AdaptiveTape.interchangeArity 80 w) := by
    apply Real.log_pos
    have hp : 0 < 2 ^ AdaptiveTape.interchangeExponent 80 w := by positivity
    have : 2 ≤ AdaptiveTape.interchangeArity 80 w := by
      dsimp [AdaptiveTape.interchangeArity]
      omega
    exact_mod_cast (by omega : 1 < AdaptiveTape.interchangeArity 80 w)
  have hstrict : (δ*c/2)*Real.sqrt (Real.log (2+(w:ℝ))) <
      δ*Real.log (AdaptiveTape.interchangeArity 80 w) := by
    calc
      _ = (δ/2)*(c*Real.sqrt (Real.log (2+(w:ℝ)))) := by ring
      _ ≤ (δ/2)*Real.log (AdaptiveTape.interchangeArity 80 w) :=
        mul_le_mul_of_nonneg_left hroot (by positivity)
      _ < δ*Real.log (AdaptiveTape.interchangeArity 80 w) := by
        nlinarith [hδ, hlogpos]
  simpa [δ] using hs'.trans_lt hstrict

/-- Consequently the exact Section 3 coefficient for the executable
prime/arity schedule is eventually below the target ROM budget. -/
theorem adaptiveNativeSchedule_ledgerTheta_lt_target_eventually (j : ℕ) :
    ∀ᶠ w : ℕ in atTop,
      adaptiveNativeLedgerTheta (adaptivePrimeForArity
          (AdaptiveTape.interchangeArity 80 w))
        (AdaptiveTape.interchangeArity 80 w) <
      (AdaptiveTape.interchangeArity 80 w : ℝ) ^ Generator.targetExponent j := by
  let m (w : ℕ) := AdaptiveTape.interchangeArity 80 w
  let y (w : ℕ) := Real.log (2+(w:ℝ))
  let δ := Generator.targetExponent j - (1/2 : ℝ)
  let T : ℕ := (5*2^80)^2
  have hy : Tendsto y atTop atTop := Real.tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 2 tendsto_natCast_atTop_atTop)
  have hprofile := adaptiveNativeProfile_lt_exponentGap_logArity j
  have hcutEvent : ∀ᶠ w : ℕ in atTop, T ≤ Nat.log 2 (2+w) := by
    filter_upwards [hy.eventually (eventually_ge_atTop
        ((T:ℝ)*Real.log 2+1))] with w hlarge
    let L := Nat.log 2 (2+w)
    have hpNat : (2+w:ℕ) ≤ 2^(L+1) := by
      apply le_of_lt
      exact Nat.lt_pow_of_log_lt (by decide) (Nat.lt_succ_self _)
    have hpReal : (2+(w:ℝ)) ≤ (2:ℝ)^(L+1) := by exact_mod_cast hpNat
    have hu := Real.log_le_log (by positivity : (0:ℝ)<(2+(w:ℝ))) hpReal
    rw [Real.log_pow] at hu
    by_contra hn
    have hLT : L+1 ≤ T := by omega
    have hln : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hup : y w ≤ (T:ℝ)*Real.log 2 := by
      calc
        _ ≤ ((L:ℝ)+1)*Real.log 2 := by simpa [y] using hu
        _ ≤ (T:ℝ)*Real.log 2 :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hLT) hln.le
    linarith
  have hδ : 0 < δ := by
    dsimp [δ, Generator.targetExponent]
    have hj : (0:ℝ)<(j:ℝ)+2 := by positivity
    linarith [div_pos (show (0:ℝ)<1 by norm_num) hj]
  filter_upwards [hprofile, hcutEvent, eventually_ge_atTop (2:ℕ)]
    with w hprof hcut hw
  let mw := m w
  have hm : 2 ≤ mw := by
    dsimp [mw,m,AdaptiveTape.interchangeArity]
    have hp : 1 ≤ 2 ^ AdaptiveTape.interchangeExponent 80 w :=
      Nat.one_le_pow _ 2 (by decide)
    omega
  have hcharge0 := adaptiveNativeSharpSelectorCharge_le_fixed_profile
    (w:=w) (by
      have : (5*2^80)^2 ≤ Nat.log 2 (2+w) := hcut
      exact this)
  have hcharge : Real.log (3*Real.exp
      (adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw)) ≤
      AdaptiveTape.adaptiveSharpOneFrameProfile (Real.log (2+(w:ℝ))) := by
    simpa [mw,m] using hcharge0
  have hraw : adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw <
      δ*Real.log (mw:ℝ) := by
    have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hrewrite : Real.log (3*Real.exp
        (adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw)) =
        Real.log 3 + adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw := by
      rw [Real.log_mul (by norm_num : (3:ℝ) ≠ 0)
        (ne_of_gt (Real.exp_pos _)), Real.log_exp]
    have hcharge' := hcharge
    rw [hrewrite] at hcharge'
    have hprof' : AdaptiveTape.adaptiveSharpOneFrameProfile (y w) <
        δ*Real.log (mw:ℝ) := by
      simpa [δ,mw,m] using hprof
    dsimp [AdaptiveTape.adaptiveSharpOneFrameProfile] at hcharge'
    dsimp [AdaptiveTape.adaptiveSharpOneFrameProfile] at hprof'
    linarith [hcharge']
  have hmpos : 0 < (mw:ℝ) := by exact_mod_cast (by omega : 0 < mw)
  have hthetaPos : 0 < adaptiveNativeLedgerTheta (adaptivePrimeForArity mw) mw := by
    have hF : 0 < (adaptiveNativeCallFactor (adaptivePrimeForArity mw) mw : ℝ) := by
      exact_mod_cast (show 0 < adaptiveNativeCallFactor (adaptivePrimeForArity mw) mw by
        dsimp [adaptiveNativeCallFactor]
        positivity)
    unfold adaptiveNativeLedgerTheta
    positivity
  have hsqrtPos : 0 < Real.sqrt (mw:ℝ) := Real.sqrt_pos.2 hmpos
  have hexp : Real.exp (adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw) =
      adaptiveNativeLedgerTheta (adaptivePrimeForArity mw) mw / Real.sqrt (mw:ℝ) := by
    unfold adaptiveNativeRawExcess
    exact Real.exp_log (div_pos hthetaPos hsqrtPos)
  have hmul : adaptiveNativeLedgerTheta (adaptivePrimeForArity mw) mw =
      Real.exp (adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw) *
        Real.sqrt (mw:ℝ) := by
    rw [hexp]
    field_simp
  have hlogm : 0 < Real.log (mw:ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < mw))
  have hexplt : Real.exp (adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw) <
      Real.exp (δ*Real.log (mw:ℝ)) := Real.exp_lt_exp.mpr hraw
  have hrpow : Real.exp (δ*Real.log (mw:ℝ)) = (mw:ℝ)^δ := by
    rw [Real.rpow_def_of_pos hmpos]
    congr 1
    ring
  have hsqrt : Real.sqrt (mw:ℝ) = (mw:ℝ)^(1/2:ℝ) := by
    exact Real.sqrt_eq_rpow (mw:ℝ)
  have hcombine : (mw:ℝ)^δ * (mw:ℝ)^(1/2:ℝ) =
      (mw:ℝ)^Generator.targetExponent j := by
    rw [← Real.rpow_add hmpos]
    congr 1
    dsimp [δ,Generator.targetExponent]
    ring
  calc
    _ = Real.exp (adaptiveNativeRawExcess (adaptivePrimeForArity mw) mw) *
        Real.sqrt (mw:ℝ) := hmul
    _ < Real.exp (δ*Real.log (mw:ℝ))*Real.sqrt (mw:ℝ) :=
      mul_lt_mul_of_pos_right hexplt hsqrtPos
    _ = _ := by rw [hrpow,hsqrt,hcombine]

/-- Given the quantitative ledger bound, the executable arity/prime/radix
schedule supplies a valid finite ROM datum for the exact same prime and
arity. The remaining condition is solely the numeric budget on the concrete
emitted-call coefficient. -/
theorem adaptiveNativeSchedule_exists_valid_rom_of_budget
    (parameter width j threshold : ℕ)
    (hm : 2 ≤ (adaptiveNativeSchedule parameter width).arity)
    (hbudget : adaptiveNativeLedgerTheta
        (adaptiveNativeSchedule parameter width).prime
        (adaptiveNativeSchedule parameter width).arity <
      ((adaptiveNativeSchedule parameter width).arity : ℝ) ^
        Generator.targetExponent j) :
    ∃ x : Interchange.Template.Data, x.Valid j threshold ∧
      x.m = (adaptiveNativeSchedule parameter width).arity ∧
      x.p = (adaptiveNativeSchedule parameter width).prime := by
  classical
  let s := adaptiveNativeSchedule parameter width
  let m := s.arity
  let p := s.prime
  let k := adaptiveLabelRadixExponent p m
  letI : Fact p.Prime := ⟨s.prime_cert⟩
  have hp : 2 < p := by
    have hspec := adaptivePrimeForArity_spec m
    have hs : 3 ≤ max 3 (adaptiveScaleRoot
        (Nat.log 2 (2+m) / Nat.log 2 (2+Nat.log 2 (2+m)))) := by
      simp
    change 2 < adaptivePrimeForArity m
    exact lt_of_lt_of_le (by omega) hspec.1
  have hma : 2 ≤ m := by
    simpa [m, s] using hm
  let a := Interchange.hammingReserve p k
  let N := Fintype.card (Interchange.Label p (2^k))
  let W := Interchange.independentRows m * N
  have hWpos : 0 < W := by
    have hR : 0 < Interchange.independentRows m := by
      simp only [Interchange.independentRows, Interchange.componentWidth,
        SwapRepair.width, SwapRepair.BasisIndex, primePredictorRows,
        Fintype.card_fin, countPencilOrder]
      positivity
    have hN : 0 < N := by
      apply Fintype.card_pos_iff.mpr
      exact ⟨fun _ _ => ⟨0, by positivity⟩⟩
    dsimp [W]
    exact Nat.mul_pos hR hN
  obtain ⟨atlas⟩ := Interchange.hamming_atlas p k (Fact.out : p.Prime).pos
  obtain ⟨b, hb, hlarge, _code, _hcode, frame⟩ :=
    atlas.compile_frame m (max threshold W) ∅
  have hthreshold : threshold < b :=
    lt_of_le_of_lt (le_max_left threshold W) hlarge
  have hWb' : W < b := lt_of_le_of_lt (le_max_right threshold W) hlarge
  have hWb : W ≤ b := hWb'.le
  have hbank : bankWidth p k m < b := by
    simpa [W, N, bankWidth, HammingLabels] using hWb'
  have htheta := adaptive_native_template_theta_bound
    (p:=p) (m:=m) (b:=b) hma (by simpa [W,N] using hWb)
  have hbudget' : ((Interchange.TemplateCost.calls m a N
      (Interchange.hammingLabelMatrix p (2^k)).rank
      (Interchange.labelIncidence p k (Fact.out : p.Prime).pos) *
      BatchRows.groups b (bankWidth p k m) : ℕ) : ℝ) / b + 2*a <
      (m : ℝ) ^ Generator.targetExponent j := by
    have hsmall : 2*(adaptiveNativeCallFactor p m : ℝ) + 2*(a:ℝ) <
        (m : ℝ) ^ Generator.targetExponent j := by
      simpa [adaptiveNativeLedgerTheta, a, p, m] using hbudget
    have hθ := htheta.trans_lt hsmall
    simpa [a, N, W, k, s, m, p, bankWidth,
      adaptiveNativeLedgerTheta] using hθ
  obtain ⟨frame⟩ := frame
  obtain ⟨x, hx, hxm, hxp⟩ := Interchange.Template.Data.exists_valid_from_stage
    (j:=j) (threshold:=threshold) (p:=p) (k:=k) (m:=m) (b:=b)
    hp hb hthreshold atlas frame hma hbank hbudget'
  exact ⟨x, hx, by simpa [m] using hxm, by simpa [p] using hxp⟩

/-- Package the concrete emitted small/full lists with their aggregate
record-volume invoice; multiplicities are retained by the concatenation. -/
theorem adaptive_native_emitted_record_volume {I F : Type} {b : ℕ}
    [NeZero b] [Finite F] [Finite I] {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (digit : F → Tree)
    (K : Interchange.StageKernel p (adaptiveLabelRadixExponent p m) m)
    (atlas : Interchange.RectangleAtlas
      (Interchange.nodeRectangles p (adaptiveLabelRadixExponent p m))
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)))
    (hW : 3 ≤ Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)))
    (hWb : Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) < b)
    (xs : I → InterchangeAddress.Request b)
    (inside : ∀ i, InterchangeAddress.Request.positions
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m < (xs i).width)
    (packed : ∀ i, InterchangeAddress.Request.Packed digit (xs i))
    (main : InterchangeAddress.Request.BMain
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m xs digit
      (Interchange.independentRows m *
        Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)))
      (K.calls atlas)) :
    let a := Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)
    let W := Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m))
    let θ := ((↑(K.calls atlas * BatchRows.groups b W : ℕ) : ℝ)/b + 2*a)
    let F := 864 * SwapRepair.order m * (2+(2*p-1)) *
      (2^adaptiveLabelRadixExponent p m)^(2*p-1) *
      (1+((2*p-1).choose p)^(p+1) *
        (2^adaptiveLabelRadixExponent p m)^p *
        (adaptiveLabelRadixExponent p m+1)^(p^2)) + 1
    ∃ small full park H,
      (∀ i, InterchangeAddress.Request.stepAccount
        (InterchangeAddress.Request.Packed digit)
        (InterchangeAddress.Request.positions a m) θ (xs i) (small i ++ full i)) ∧
      (∀ i, ((small i ++ full i).map (fun y => (y.recordVolume : ℝ))).sum ≤
        (2*(F:ℝ)+2*(a:ℝ))*(xs i).recordVolume) ∧
      (∀ i, park i ≤ H*(Nat.log 2 (xs i).recordVolume+1)) ∧
      InterchangeSpace.CenterBody (InterchangeAddress.Request.regime xs)
        (fun i => (xs i).rows.count) (InterchangeAddress.Request.payloadWidth xs)
        (InterchangeAddress.Request.job b) small full park
        ((InterchangeAddress.Request.job b).issue ∘ xs)
        ((InterchangeAddress.Request.job b).reply ∘ xs) := by
  dsimp only
  let a := Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)
  let W := Interchange.independentRows m *
    Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m))
  let C := K.calls atlas
  let θ := (↑(C * BatchRows.groups b W : ℕ) : ℝ)/b + 2*a
  let F := 864 * SwapRepair.order m * (2+(2*p-1)) *
    (2^adaptiveLabelRadixExponent p m)^(2*p-1) *
    (1+((2*p-1).choose p)^(p+1) *
      (2^adaptiveLabelRadixExponent p m)^p *
      (adaptiveLabelRadixExponent p m+1)^(p^2)) + 1
  have hn : 0 < InterchangeAddress.Request.positions a m := by
    dsimp [InterchangeAddress.Request.positions,a]
    omega
  obtain ⟨small,full,park,H,account,_shrink,parkBound,center⟩ :=
    InterchangeAddress.Request.internal_bounded_ledger a m xs digit W C hW hWb hn inside packed main
  have hθ := adaptive_native_theta_bound hm (le_of_lt hWb) K atlas
  have account' : ∀ i, InterchangeAddress.Request.stepAccount
      (InterchangeAddress.Request.Packed digit)
      (InterchangeAddress.Request.positions
        (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m)
      ((↑(K.calls atlas * BatchRows.groups b W : ℕ) : ℝ)/b +
        2*Interchange.hammingReserve p (adaptiveLabelRadixExponent p m))
      (xs i) (small i ++ full i) := by
    simpa [a,C,θ] using account
  refine ⟨small,full,park,H,account',?_,parkBound,center⟩
  intro i
  have hv : ((small i ++ full i).map
      (fun y => (y.recordVolume : ℝ))).sum ≤ θ*(xs i).recordVolume := by
    have eq : (small i ++ full i).map (fun y => (y.recordVolume : ℝ)) =
        (small i ++ full i).map
          (fun y => (y.rows.count : ℝ) * ((xs i).recordWidth+1 : ℝ)) := by
      apply List.map_congr_left
      intro y hy
      simp only [InterchangeAddress.Request.recordVolume, Nat.cast_mul, Nat.cast_add]
      rw [(account' i).1 y hy |>.2.2.1]
      ring
    rw [eq, List.sum_map_mul_right]
    change _ ≤ θ * (((xs i).rows.count * ((xs i).recordWidth+1) : ℕ) : ℝ)
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (account' i).2
      (show 0 ≤ ((xs i).recordWidth+1 : ℝ) by positivity)
  have hvol : 0 ≤ ((xs i).recordVolume : ℝ) := by positivity
  have hθ' : θ ≤ 2*F+2*a := by
    simpa [θ,a,C,W,F,Interchange.card_label] using hθ
  exact (hv.trans (mul_le_mul_of_nonneg_right hθ' hvol))

/-- The finite-index sum over a list preserves every occurrence (including
duplicates). This is the bridge from `internal_bounded_ledger`'s executable
list representation to the `Fin (calls a)` interface used by the sharp
normalized ledger. -/
private theorem list_sum_eq_fin_get {α : Type} (f : α → ℝ)
    (xs : List α) :
    (xs.map f).sum = ∑ i : Fin xs.length, f (xs.get i) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
      change f x + (xs.map f).sum =
        ∑ i : Fin (xs.length + 1), f ((x :: xs).get i)
      rw [Fin.sum_univ_succ]
      simp only [List.get_cons_zero, List.get_cons_succ]
      exact congrArg (fun z : ℝ => f x + z) ih

/-- Sharpen one concrete emitted Request list using its recordVolume invoice.
The `wordInflation = 1` specialization is forced by this ABI: every emitted
child is another `Request b` with the same `recordWidth` field as its parent.
All child occurrences are indexed by their list position. -/
theorem adaptive_sharp_charge_of_one_emitted_list {b : ℕ} [NeZero b]
    (parent : InterchangeAddress.Request b)
    (children : List (InterchangeAddress.Request b))
    (m : ℕ) (D θ : ℝ)
    (hθ : 0 < θ)
    (hparent : 0 ≤ (parent.recordVolume : ℝ))
    (hm : 0 < m) (hmw : (m : ℝ) ≤ parent.width)
    (hshrink : ∀ y, y ∈ children → y.width * m ≤ parent.width)
    (hinvoice : ((children.map (fun y => (y.recordVolume : ℝ))).sum ≤
      θ * (parent.recordVolume : ℝ)))
    (hExcess : Real.log (3 * Real.exp (Real.log (θ / Real.sqrt (m : ℝ)))) ≤
      D * AdaptiveTape.adaptiveSharpOneFrameProfile
        (Real.log (2 + parent.width))) :
    ∑ i : Fin children.length,
        ((children.get i).recordVolume : ℝ) *
          Real.sqrt (2 + (children.get i).width) ≤
      Real.exp (D * AdaptiveTape.adaptiveSharpOneFrameProfile
        (Real.log (2 + parent.width))) *
        ((parent.recordVolume : ℝ) * Real.sqrt (2 + parent.width)) := by
  let volume (i : Fin children.length) := ((children.get i).recordVolume : ℝ)
  let width (i : Fin children.length) := ((children.get i).width : ℝ)
  let E := Real.log (θ / Real.sqrt (m : ℝ))
  have hraw : (∑ i : Fin children.length, volume i) ≤
      (parent.recordVolume : ℝ) * Real.sqrt (m : ℝ) * Real.exp E := by
    have hsum := hinvoice
    rw [list_sum_eq_fin_get (fun y : InterchangeAddress.Request b =>
      (y.recordVolume : ℝ)) children] at hsum
    have hmpos : 0 < (m : ℝ) := by exact_mod_cast hm
    have hfactor : Real.sqrt (m : ℝ) * Real.exp E = θ := by
      dsimp [E]
      rw [Real.exp_log (div_pos hθ (Real.sqrt_pos.2 hmpos))]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hmpos)]
    have heq : θ * (parent.recordVolume : ℝ) =
        ((parent.recordVolume : ℝ) * Real.sqrt (m : ℝ)) * Real.exp E := by
      calc
        _ = (Real.sqrt (m : ℝ) * Real.exp E) * parent.recordVolume := by rw [hfactor]
        _ = _ := by ring
    calc
      _ ≤ θ * (parent.recordVolume : ℝ) := by
        simpa [volume] using hsum
      _ = _ := heq
  have hwidth : ∀ i, 2 + width i ≤
      (3 / (m : ℝ)) * (2 + (parent.width : ℝ)) := by
    intro i
    have hnat := hshrink (children.get i) (List.get_mem children i)
    have hchild : width i * (m : ℝ) ≤ parent.width := by
      change ((children.get i).width : ℝ) * (m : ℝ) ≤ (parent.width : ℝ)
      exact_mod_cast hnat
    exact AdaptiveTape.adaptive_child_width_ratio_of_product hm hmw hchild
  have hvol : ∀ i, 0 ≤ volume i := by
    intro i
    dsimp [volume, InterchangeAddress.Request.recordVolume]
    positivity
  have hEx : Real.log (3 * Real.exp E * (1 : ℝ)) ≤
      D * AdaptiveTape.adaptiveSharpOneFrameProfile
        (Real.log (2 + (parent.width : ℝ))) := by
    simpa [E] using hExcess
  have hcharge := AdaptiveTape.adaptive_normalized_sharp_charge
    volume width (parent.recordVolume : ℝ) (parent.width : ℝ) m E 1 D
    (Real.log (2 + (parent.width : ℝ))) hvol hraw hwidth hm hmw hparent
    (by norm_num) hEx
  simpa [volume, width, AdaptiveTape.adaptiveSharpOneFrameProfile] using hcharge

/-- Compose the actual pinned BMain child ledger with the sharp normalized
ledger, retaining every small/full request occurrence. The displayed excess
condition is the remaining selector estimate; the frame, emitted requests,
recordVolume inflation, and width contraction are all discharged here. -/
theorem adaptive_native_sharp_emitted_record_volume {I F : Type} {b : ℕ}
    [NeZero b] [Finite F] [Finite I] {p m : ℕ} [Fact p.Prime]
    (hm : 2 ≤ m) (digit : F → Tree)
    (K : Interchange.StageKernel p (adaptiveLabelRadixExponent p m) m)
    (atlas : Interchange.RectangleAtlas
      (Interchange.nodeRectangles p (adaptiveLabelRadixExponent p m))
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)))
    (hW : 3 ≤ Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)))
    (hWb : Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) < b)
    (xs : I → InterchangeAddress.Request b)
    (inside : ∀ i, InterchangeAddress.Request.positions
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m < (xs i).width)
    (packed : ∀ i, InterchangeAddress.Request.Packed digit (xs i))
    (main : InterchangeAddress.Request.BMain
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m xs digit
      (Interchange.independentRows m *
        Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)))
      (K.calls atlas))
    (hmw : ∀ i, (m : ℝ) ≤ (xs i).width)
    (D : ℝ)
    (hExcess : ∀ i,
      Real.log (3 * Real.exp (adaptiveNativeRawExcess p m)) ≤
        D * AdaptiveTape.adaptiveSharpOneFrameProfile
          (Real.log (2 + (xs i).width))) :
    ∃ small full park H,
      (∀ i, InterchangeAddress.Request.stepAccount
        (InterchangeAddress.Request.Packed digit)
        (InterchangeAddress.Request.positions
          (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m)
        (((↑(K.calls atlas * BatchRows.groups b
          (Interchange.independentRows m *
            Fintype.card (Interchange.Label p
              (2^adaptiveLabelRadixExponent p m))) : ℕ) : ℝ)/b +
          2*Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)))
        (xs i) (small i ++ full i)) ∧
      (∀ i, ∑ j : Fin (small i ++ full i).length,
        (((small i ++ full i).get j).recordVolume : ℝ) *
          Real.sqrt (2 + ((small i ++ full i).get j).width) ≤
        Real.exp (D * AdaptiveTape.adaptiveSharpOneFrameProfile
          (Real.log (2 + (xs i).width))) *
          (((xs i).recordVolume : ℝ) * Real.sqrt (2 + (xs i).width))) ∧
      (∀ i, park i ≤ H*(Nat.log 2 (xs i).recordVolume+1)) ∧
      InterchangeSpace.CenterBody (InterchangeAddress.Request.regime xs)
        (fun i => (xs i).rows.count) (InterchangeAddress.Request.payloadWidth xs)
        (InterchangeAddress.Request.job b) small full park
        ((InterchangeAddress.Request.job b).issue ∘ xs)
        ((InterchangeAddress.Request.job b).reply ∘ xs) := by
  let a := Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)
  let W := Interchange.independentRows m *
    Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m))
  let F := adaptiveNativeCallFactor p m
  let θ := adaptiveNativeLedgerTheta p m
  have hθ : 0 < θ := by
    have hF : 0 < (adaptiveNativeCallFactor p m : ℝ) := by
      exact_mod_cast (show 0 < adaptiveNativeCallFactor p m by
        dsimp [adaptiveNativeCallFactor]
        positivity)
    dsimp [θ, adaptiveNativeLedgerTheta]
    positivity
  obtain ⟨small,full,park,H,account,hvolume,parkBound,center⟩ :=
    adaptive_native_emitted_record_volume hm digit K atlas hW hWb xs inside packed main
  have account' := account
  have invoice : ∀ i,
      ((small i ++ full i).map (fun y => (y.recordVolume : ℝ))).sum ≤
        θ * (xs i).recordVolume := by
    intro i
    simpa [a,F,θ,adaptiveNativeLedgerTheta,adaptiveNativeCallFactor,
      Interchange.card_label, InterchangeROMRepair.Sizes.pencilOrder_eq] using hvolume i
  have sharp : ∀ i, ∑ j : Fin (small i ++ full i).length,
        (((small i ++ full i).get j).recordVolume : ℝ) *
          Real.sqrt (2 + ((small i ++ full i).get j).width) ≤
        Real.exp (D * AdaptiveTape.adaptiveSharpOneFrameProfile
          (Real.log (2 + (xs i).width))) *
          (((xs i).recordVolume : ℝ) * Real.sqrt (2 + (xs i).width)) := by
    intro i
    have hpos : 0 ≤ ((xs i).recordVolume : ℝ) := by positivity
    have hn : m ≤ InterchangeAddress.Request.positions a m := by
      dsimp [InterchangeAddress.Request.positions]
      omega
    have hshrink : ∀ y, y ∈ small i ++ full i → y.width*m ≤ (xs i).width := by
      intro y hy
      have fields := (account i).1 y hy
      have hw := fields.2.1
      calc
        y.width*m = InterchangeAddress.Request.lanes
            (InterchangeAddress.Request.positions a m) (xs i).width * m := by rw [hw]
        _ ≤ InterchangeAddress.Request.lanes
            (InterchangeAddress.Request.positions a m) (xs i).width *
              InterchangeAddress.Request.positions a m :=
                Nat.mul_le_mul_left _ hn
        _ ≤ (xs i).width :=
          InterchangeAddress.Request.lanes_mul_le _ _
    have hlist : ((small i ++ full i).map
        (fun y => (y.recordVolume : ℝ))).sum ≤ θ*(xs i).recordVolume := invoice i
    exact adaptive_sharp_charge_of_one_emitted_list (xs i) (small i ++ full i)
      m D θ hθ hpos (by omega) (hmw i) hshrink hlist (hExcess i)
  exact ⟨small,full,park,H,account',sharp,parkBound,center⟩

/-- A concrete child list satisfying the Section 3 aggregate invoice and the
integer width shrink can be fed to the sharper recurrence. In this fixed-b
request ABI, children retain their parent's `recordWidth`, so the serialized
field-word multiplier is exactly one; the raw list invoice remains explicit.
The only analytic obligation left for a selected template is the displayed
`hExcess`, which includes the `log 3` normalization charge. -/
theorem adaptive_sharp_charge_of_emitted_requests {b : ℕ} [NeZero b]
    (ledger : InterchangeAddress.Request b → List (InterchangeAddress.Request b))
    (m : ℕ) (D θ : ℝ)
    (hθ : 0 < θ)
    (hvolume : ∀ a : InterchangeAddress.Request b, 0 ≤ (a.recordVolume : ℝ))
    (harity : ∀ a : InterchangeAddress.Request b, 0 < m)
    (harityLe : ∀ a : InterchangeAddress.Request b, (m : ℝ) ≤ a.width)
    (hshrink : ∀ a y, y ∈ ledger a →
      y.width * m ≤ a.width)
    (hinvoice : ∀ a : InterchangeAddress.Request b,
      ((ledger a).map (fun y => (y.recordVolume : ℝ))).sum ≤
        θ * (a.recordVolume : ℝ))
    (hExcess : ∀ a : InterchangeAddress.Request b,
      Real.log (3 * Real.exp (Real.log (θ / Real.sqrt (m : ℝ)))) ≤
      D * AdaptiveTape.adaptiveSharpOneFrameProfile (Real.log (2 + a.width)))
    (a : InterchangeAddress.Request b) :
    ∑ i : Fin (ledger a).length,
        ((ledger a).get i).recordVolume *
          Real.sqrt (2 + ((ledger a).get i).width) ≤
      Real.exp (D * AdaptiveTape.adaptiveSharpOneFrameProfile
        (Real.log (2 + a.width))) *
        ((a.recordVolume : ℝ) * Real.sqrt (2 + a.width)) := by
  let calls (x : InterchangeAddress.Request b) := (ledger x).length
  let child (x : InterchangeAddress.Request b) (i : Fin (calls x)) :=
    (ledger x).get i
  let volume (x : InterchangeAddress.Request b) := (x.recordVolume : ℝ)
  let width (x : InterchangeAddress.Request b) := (x.width : ℝ)
  let payload (x : InterchangeAddress.Request b) (i : Fin (calls x)) :=
    volume (child x i)
  let arity (_ : InterchangeAddress.Request b) := m
  let rawExcess (_ : InterchangeAddress.Request b) := Real.log (θ / Real.sqrt (m : ℝ))
  let wordInflation (_ : InterchangeAddress.Request b) := (1 : ℝ)
  have hraw (x : InterchangeAddress.Request b) :
      (∑ i : Fin (calls x), payload x i) ≤ volume x * Real.sqrt (m : ℝ) *
        Real.exp (rawExcess x) := by
    have hsum := hinvoice x
    rw [list_sum_eq_fin_get (fun y : InterchangeAddress.Request b =>
      (y.recordVolume : ℝ)) (ledger x)] at hsum
    have hsum' : (∑ i : Fin (calls x), payload x i) ≤ θ * volume x := by
      simpa [payload, child, volume, calls] using hsum
    have hfactor : (Real.sqrt (m : ℝ)) *
        Real.exp (Real.log (θ / Real.sqrt (m : ℝ))) = θ := by
      have hmpos : 0 < (m : ℝ) := by exact_mod_cast (harity x)
      rw [Real.exp_log (div_pos hθ (Real.sqrt_pos.2 hmpos))]
      field_simp [ne_of_gt (Real.sqrt_pos.2 hmpos)]
    calc
      (∑ i : Fin (calls x), payload x i) ≤ θ * volume x := hsum'
      _ = volume x * Real.sqrt (m : ℝ) * Real.exp (rawExcess x) := by
        simp only [rawExcess]
        calc
          θ * volume x =
              (Real.sqrt (m : ℝ) *
                Real.exp (Real.log (θ / Real.sqrt (m : ℝ)))) * volume x := by
                  rw [hfactor]
          _ = volume x * Real.sqrt (m : ℝ) *
              Real.exp (Real.log (θ / Real.sqrt (m : ℝ))) := by ring
  have hword : ∀ x, 1 ≤ wordInflation x := by
    intro x
    norm_num [wordInflation]
  have hserialized : ∀ x i,
      volume (child x i) = payload x i * wordInflation x := by
    intro x i
    change volume (child x i) = volume (child x i) * 1
    exact (mul_one _).symm
  have hpayload : ∀ x i, 0 ≤ payload x i := by
    intro x i
    exact hvolume _
  have hcontract : ∀ x i, width (child x i) * arity x ≤ width x := by
    intro x i
    have hi : child x i ∈ ledger x := List.get_mem (ledger x) i
    have hs := hshrink x (child x i) hi
    change ((child x i).width : ℝ) * (m : ℝ) ≤ (x.width : ℝ)
    exact_mod_cast hs
  have hexcess : ∀ x, Real.log (3 * Real.exp (rawExcess x) * wordInflation x) ≤
      D * AdaptiveTape.adaptiveSharpOneFrameProfile (Real.log (2 + width x)) := by
    intro x
    simpa [rawExcess, wordInflation, width] using hExcess x
  have charge := AdaptiveTape.adaptive_actual_child_scale_charge
    calls child volume width payload arity rawExcess wordInflation D
    hvolume hword hserialized hpayload (fun x => harity x)
    (fun x => by simpa [arity, width] using harityLe x)
    hcontract hraw hexcess a
  simpa [calls, child, volume] using charge

/-- The common-width scheduled instance of the emitted-request ledger.  This
removes the selector-excess premise from the generic frame theorem: choose
the frame arity at a lower width shared by all active requests, and use the
quantitative schedule estimate at each possibly larger request width. -/
theorem adaptive_native_sharp_emitted_record_volume_of_common_width
    {I F : Type} {b : ℕ} [NeZero b] [Finite F] [Finite I]
    {p m : ℕ} [Fact p.Prime]
    (w : ℕ)
    (hcut : (5 * 2^80)^2 ≤ Nat.log 2 (2+w))
    (hArity : m = AdaptiveTape.interchangeArity 80 w)
    (hPrime : p = adaptivePrimeForArity m)
    (hm : 2 ≤ m) (digit : F → Tree)
    (K : Interchange.StageKernel p (adaptiveLabelRadixExponent p m) m)
    (atlas : Interchange.RectangleAtlas
      (Interchange.nodeRectangles p (adaptiveLabelRadixExponent p m))
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)))
    (hW : 3 ≤ Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)))
    (hWb : Interchange.independentRows m *
      Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)) < b)
    (xs : I → InterchangeAddress.Request b)
    (inside : ∀ i, InterchangeAddress.Request.positions
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m < (xs i).width)
    (packed : ∀ i, InterchangeAddress.Request.Packed digit (xs i))
    (main : InterchangeAddress.Request.BMain
      (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m xs digit
      (Interchange.independentRows m *
        Fintype.card (Interchange.Label p (2^adaptiveLabelRadixExponent p m)))
      (K.calls atlas))
    (hwfamily : ∀ i : I, w ≤ (xs i).width) :
    ∃ small full park H,
      (∀ i, InterchangeAddress.Request.stepAccount
        (InterchangeAddress.Request.Packed digit)
        (InterchangeAddress.Request.positions
          (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m)
        (((↑(K.calls atlas * BatchRows.groups b
          (Interchange.independentRows m *
            Fintype.card (Interchange.Label p
              (2^adaptiveLabelRadixExponent p m))) : ℕ) : ℝ)/b +
          2*Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)))
        (xs i) (small i ++ full i)) ∧
      (∀ i, ∑ j : Fin (small i ++ full i).length,
        (((small i ++ full i).get j).recordVolume : ℝ) *
          Real.sqrt (2 + ((small i ++ full i).get j).width) ≤
        Real.exp (AdaptiveTape.adaptiveSharpOneFrameProfile
          (Real.log (2 + (xs i).width))) *
          (((xs i).recordVolume : ℝ) * Real.sqrt (2 + (xs i).width))) ∧
      (∀ i, park i ≤ H*(Nat.log 2 (xs i).recordVolume+1)) ∧
      InterchangeSpace.CenterBody (InterchangeAddress.Request.regime xs)
        (fun i => (xs i).rows.count) (InterchangeAddress.Request.payloadWidth xs)
        (InterchangeAddress.Request.job b) small full park
        ((InterchangeAddress.Request.job b).issue ∘ xs)
        ((InterchangeAddress.Request.job b).reply ∘ xs) := by
  have hExcess : ∀ i,
      Real.log (3 * Real.exp (adaptiveNativeRawExcess p m)) ≤
        1 * AdaptiveTape.adaptiveSharpOneFrameProfile
          (Real.log (2 + (xs i).width)) := by
    intro i
    have h := adaptiveNativeSharpSelectorCharge_le_family_profile
      xs w hcut hwfamily i
    simpa [hArity, hPrime, one_mul] using h
  have hmw : ∀ i, (m : ℝ) ≤ (xs i).width := by
    intro i
    have hp : m ≤ InterchangeAddress.Request.positions
        (Interchange.hammingReserve p (adaptiveLabelRadixExponent p m)) m := by
      dsimp [InterchangeAddress.Request.positions]
      omega
    exact_mod_cast hp.trans (Nat.le_of_lt (inside i))
  simpa only [one_mul] using
    (adaptive_native_sharp_emitted_record_volume hm digit K atlas hW hWb
      xs inside packed main hmw 1 hExcess)

/-- Every sufficiently wide adaptive arity has a finite ROM certificate at
that exact arity. The contract is charged using the conservative Hamming
batch price which the ROM validator actually checks. -/
theorem exists_adaptive_valid_rom {parameter j threshold : ℕ} {γ : ℝ}
    (hγ : 1 / 2 < γ) (hγα : γ < Generator.targetExponent j) :
    ∃ p : ℕ, ∃ hp : Fact p.Prime, 2 < p ∧ ∃ widthCutoff : ℕ,
      letI : Fact p.Prime := hp
      ∀ width : ℕ, widthCutoff ≤ width →
        ∃ x : NearSquareRoot.Interchange.Template.Data, x.Valid j threshold ∧
          x.m = _root_.AdaptiveTape.interchangeArity parameter width := by
  obtain ⟨p, hp, hpOdd, eventual⟩ := NearSquareRoot.Interchange.exists_contracted_frame hγ hγα
  letI : Fact p.Prime := hp
  obtain ⟨cutoff, large⟩ := Filter.eventually_atTop.mp eventual
  let widthCutoff := 2 ^ ((2 ^ parameter * Nat.clog 2 (max cutoff 2)) ^ 2)
  refine ⟨p, hp, hpOdd, widthCutoff, ?_⟩
  intro width hw
  let m := _root_.AdaptiveTape.interchangeArity parameter width
  have hmCut : max cutoff 2 ≤ m := by
    have hcut : cutoff ≤ m := le_trans (le_max_left ..) (by
      simpa [m] using _root_.AdaptiveTape.interchangeArity_ge_of_width_ge hw)
    have htwo : 2 ≤ m := le_trans (le_max_right ..) (by
      simpa [m] using _root_.AdaptiveTape.interchangeArity_ge_of_width_ge hw)
    exact max_le hcut htwo
  have hwidth : cutoff ≤ m := le_trans (le_max_left ..) hmCut
  obtain ⟨k, atlas, select⟩ := large m hwidth
  let W := independentRows m * Fintype.card (HammingLabels p k)
  obtain ⟨b, hb, hlarge, _code, _hcode, frame, _cheap, hbudget⟩ := select threshold ∅
  have hrows : 2 ≤ m := le_trans (le_max_right ..) hmCut
  have hbank : bankWidth p k m < b := by
    apply lt_of_le_of_lt (le_max_right ..) hlarge
  have conservative : ((↑(TemplateCost.calls m (hammingReserve p k)
      (Fintype.card (HammingLabels p k)) (hammingLabelMatrix p (2^k)).rank
      (labelIncidence p k hp.out.pos) * BatchRows.groups b (bankWidth p k m) : ℕ) : ℝ) / b +
      2 * hammingReserve p k) < (m : ℝ) ^ Generator.targetExponent j := by
    have hc := hbudget
    rw [← TemplateCost.calls_eq] at hc
    simpa [W, bankWidth, hammingReserve, HammingLabels, Label, Word,
      Fintype.card_fun, Fintype.card_fin] using hc
  obtain ⟨frame⟩ := frame
  obtain ⟨x, hx, hxm, _hxp⟩ := exists_valid_from_stage (j:=j) (threshold:=threshold)
    (p:=p) (k:=k) (m:=m) (b:=b) hpOdd hb (by omega) atlas frame hrows hbank conservative
  exact ⟨x, hx, by simpa [m] using hxm⟩

end AdaptiveTape

end NearSquareRoot
end Computability
end OAI

#print axioms OAI.Computability.NearSquareRoot.Interchange.Template.Data.exists_valid_from_stage
#print axioms OAI.Computability.NearSquareRoot.AdaptiveTape.exists_adaptive_valid_rom
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
