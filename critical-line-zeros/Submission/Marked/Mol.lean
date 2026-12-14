/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Tap
section Src_MarkedWPDMacro

open Lean Elab Command Meta Term
namespace Distinct67.MarkedMixed.WPDTransport
def pre : Name := `Distinct67.MarkedMixed.MWPD
def molType : Expr := .const `Distinct67.MarkedMixed.MolCoefSpec []
def bases : List Name := [`LowBand.bcoefP, `PrincipalBand.mollifier]
def inTarget (env : Environment) (n : Name) : Bool :=
  !pre.isPrefixOf n &&
  match env.getModuleIdxFor? n with
  | some i =>
    let m := env.header.moduleNames[i.toNat]!
    (`Submission.PublicKnausgard).isPrefixOf m || (`Submission.Marked).isPrefixOf m || m.getRoot == `LowBand || m.getRoot == `PrincipalBand ||
      (`Distinct67.WPD).isPrefixOf m
  | none => true
def cone (env : Environment) (roots : Array Name) : NameSet := Id.run do
  let bs : NameSet := bases.foldl NameSet.insert {}
  let mut memo : Std.HashMap Name Bool := {}
  let mut visiting : NameSet := {}
  let mut stack : Array (Name × Bool) := roots.map (·, false)
  while !stack.isEmpty do
    let (n, done) := stack.back!
    stack := stack.pop
    if memo.contains n then continue
    if bs.contains n then
      memo := memo.insert n true
      continue
    if !inTarget env n then
      memo := memo.insert n false
      continue
    match env.find? n with
    | none => memo := memo.insert n false
    | some ci =>
      let deps := ci.getUsedConstantsAsSet
      if done then
        memo := memo.insert n (deps.toList.any fun k => memo.getD k false)
      else if !visiting.contains n then
        visiting := visiting.insert n
        stack := stack.push (n, true)
        for k in deps do
          if !memo.contains k && !visiting.contains k then stack := stack.push (k, false)
  return memo.fold (fun acc k v => if v then acc.insert k else acc) {}
def subst (env : Environment) (m : Expr) (e : Expr) : Expr :=
  e.replace fun
    | .const k ls => if env.contains (pre ++ k) then some (mkApp (.const (pre ++ k) ls) m) else none
    | _ => none
def mfv : Expr := .fvar ⟨`_distinct67_marked_wpd_mol⟩
def abstractPi (env : Environment) (e : Expr) : Expr :=
  .forallE `m molType ((subst env mfv e).abstract #[mfv]) .default
def abstractLam (env : Environment) (e : Expr) : Expr :=
  .lam `m molType ((subst env mfv e).abstract #[mfv]) .default
structure St where
  done : NameSet := {}
  failed : Std.HashMap Name String := {}
  primary : Array Name := #[]
partial def transport (cn : NameSet) (n : Name) (explore := false) : StateRefT St CoreM Bool := do
  if (← getEnv).contains (pre ++ n) then return true
  if !cn.contains n then return true
  if (← get).failed.contains n then return false
  if bases.contains n then
    modify fun s => { s with failed := s.failed.insert n "base constant without a supplied version",
                             primary := s.primary.push n }
    return false
  let ci ← getConstInfo n
  unless ci matches .thmInfo _ | .defnInfo _ do
    modify fun s => { s with failed := s.failed.insert n "not a definition or theorem",
                             primary := s.primary.push n }
    return false
  for k in ci.getUsedConstantsAsSet do
    if k != n then
      unless ← transport cn k explore do
        modify fun s => { s with failed := s.failed.insert n s!"depends on {k}" }
        return false
  let env ← getEnv
  let name := pre ++ n
  let decl : Declaration ← match ci with
    | .thmInfo t =>
      let tv : TheoremVal := { t with name := name, type := abstractPi env t.type,
                                      value := abstractLam env t.value, all := [name] }
      pure (Declaration.thmDecl tv)
    | .defnInfo d =>
      if d.safety != .safe then throwError "expected a safe definition at {n}"
      let dv : DefinitionVal := { d with name := name, type := abstractPi env d.type,
                                         value := abstractLam env d.value, all := [name] }
      pure (Declaration.defnDecl dv)
    | _ => throwError "unreachable"
  try
    addDecl decl
    if decl matches .defnDecl _ then modifyEnv (addNoncomputable · name)
    modify fun s => { s with done := s.done.insert n }
    return true
  catch ex =>
    unless explore do setEnv env
    let msg ← ex.toMessageData.toString
    modify fun s => { s with failed := s.failed.insert n (msg.take 400).toString,
                             primary := s.primary.push n }
    return explore
elab "#wpd_transport " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n).run {}
  if st.primary.isEmpty then
    logInfo m!"transported {st.done.size} declarations (cone {cn.size})"
  else
    let lines := st.primary.toList.map fun n => m!"\n• {n}: {st.failed.getD n ""}"
    logError (m!"{st.primary.size} declarations failed ({st.done.size} transported):" ++
      MessageData.joinSep lines "")
elab "#wpd_explore " ns:ident+ : command => do
  let roots := ns.map (·.getId)
  let env ← getEnv
  let cn := cone env roots
  let (_, st) ← liftCoreM <| (roots.forM fun n => discard <| transport cn n true).run {}
  let lines := st.primary.toList.map fun n => m!"\n• {n}: {(st.failed.getD n "").take 250}"
  logError (m!"EXPLORE: {st.primary.size} declarations failed ({st.done.size} transported, cone {cn.size}):" ++
    MessageData.joinSep lines "")
def transportedType (n : Name) : CommandElabM (Expr × List Name) := do
  let env ← getEnv
  let ci ← getConstInfo n
  let cn := cone env #[n]
  let (_, st) ← liftCoreM <| (ci.type.getUsedConstantsAsSet.toList.forM fun k =>
    discard <| transport cn k).run {}
  unless st.primary.isEmpty do
    throwError m!"the statement of {n} needs declarations that failed: {st.primary.toList}"
  return (abstractPi (← getEnv) ci.type, ci.levelParams)
elab "#wpd_stmt " id:ident : command => do
  let (ty, _) ← transportedType id.getId
  logInfo m!"{ty}"
elab "wpd_theorem " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the proof of {n}"
    let tv : TheoremVal := { name := pre ++ n, levelParams := lps, type := ty, value := v }
    addDecl (.thmDecl tv)
elab "wpd_def " id:ident " := " t:term : command => do
  let n := id.getId
  let (ty, lps) ← transportedType n
  liftTermElabM do
    let v ← Term.elabTermEnsuringType t ty
    Term.synthesizeSyntheticMVarsNoPostponing
    let v ← instantiateMVars v
    if v.hasMVar then throwError "unassigned metavariables in the definition of {n}"
    let dv : DefinitionVal := { name := pre ++ n, levelParams := lps, type := ty, value := v,
                                hints := .abbrev, safety := .safe }
    addDecl (.defnDecl dv)
    modifyEnv (addNoncomputable · (pre ++ n))
end Distinct67.MarkedMixed.WPDTransport
end Src_MarkedWPDMacro
section Src_MarkedMolData

open Filter Complex MeasureTheory
open scoped BigOperators ArithmeticFunction Real
noncomputable section
set_option Elab.async false
namespace Distinct67.MarkedMixed
open Distinct67 LowBand BHB BHB.Red
structure MolCoefSpec where
  b : (ℝ → ℝ) → ℝ → ℝ → ℕ → ℝ
  mol : (ℝ → ℝ) → ℝ → ℕ → ℝ
  hb_sqfree : ∀ P θ T k, ¬ Squarefree k → b P θ T k = 0
  hb_le : ∀ P θ, 0 < θ → θ < 1 / 2 → ∀ M, (∀ x ∈ Set.Icc (0 : ℝ) 1, |P x| ≤ M) →
    ∀ T, 1 < T → ∀ k ∈ BHB.Krange θ T, |b P θ T k| ≤ M
  hb_eq_mol : ∀ (L : LowBand.Data) {T : ℝ}, 1 < T → ∀ {k : ℕ}, 1 ≤ k →
    b L.P L.θ T k = mol (Distinct67.WPD.Fm L) (Real.log T) k
wpd_def LowBand.bcoefP := fun m P θ T k => m.b P θ T k
wpd_def PrincipalBand.mollifier := fun m F L k => m.mol F L k
wpd_theorem LowBand.abs_b_le := fun m D M hM T hT k hk =>
  m.hb_le D.P D.θ D.hθ D.hθ' M hM T hT k hk
wpd_theorem LowBand.b_eq_zero_of_not_squarefree := fun m D T k hk =>
  m.hb_sqfree D.P D.θ T k hk
wpd_theorem Distinct67.WPD.bcoefP_eq_mollifier := fun m L _ hT _ hk =>
  m.hb_eq_mol L hT hk
wpd_theorem Distinct67.WPD.L1.abs_mollifier_le := fun m D T hT k hk => by
  show |m.mol (Distinct67.WPD.Fm D.L) (Real.log T) k| ≤ 1
  rw [← m.hb_eq_mol D.L hT (Finset.mem_Icc.mp hk).1]
  exact m.hb_le D.L.P D.L.θ D.L.hθ D.L.hθ' 1 D.hPb T hT k hk
#wpd_transport
  Distinct67.WPD.NData.reduction_short
  Distinct67.WPD.NData.dev_short
  Distinct67.WPD.NData.reduction_long
  Distinct67.WPD.NData.dev_long
  Distinct67.WPD.NData.LinVp_eq_LinV
  Distinct67.WPD.NData.MainV_approx_Phi
  Distinct67.WPD.NData.main_ident
  Distinct67.WPD.Asm.part_bound
  Distinct67.WPD.Asm.summable_cross
def markedMolCoef (P κ : Polynomial ℝ) (θ T : ℝ) (k : ℕ) : ℝ :=
  -(ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k) *
    ∑ p ∈ k.primeFactors, κ.eval (un T p)
def markedBmol (P κ : Polynomial ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  ∑ k ∈ BHB.Krange θ T, (markedMolCoef P κ θ T k : ℂ) * (k : ℂ) ^ (-s)
def markedDetector (P κ : Polynomial ℝ) (θ T : ℝ) (s : ℂ) : ℂ :=
  deriv riemannZeta s * markedBmol P κ θ T s / (Real.log T : ℂ)
def monoTapPoly (j : ℕ) (θ : ℝ) : Polynomial ℝ := Polynomial.C (θ ^ j) * Polynomial.X ^ j
def markedBmolMono (j c : ℕ) (θ T : ℝ) (s : ℂ) : ℂ :=
  markedBmol (monoTapPoly j θ) (Polynomial.X ^ c) θ T s
def markedDetectorMono (j c : ℕ) (θ T : ℝ) (s : ℂ) : ℂ :=
  markedDetector (monoTapPoly j θ) (Polynomial.X ^ c) θ T s
def f1G (P κ : Polynomial ℝ) (θ x : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), κ.eval v * Ptilde P θ (x + v)
def f2G (P κ : Polynomial ℝ) (θ x : ℝ) : ℝ :=
  ∫ v in Set.Ioi (0 : ℝ), v * κ.eval v * Ptilde P θ (x + v)
def If1G (P κ : Polynomial ℝ) (θ x : ℝ) : ℝ :=
  ∫ t in Set.Ioi x, f1G P κ θ t
def XS (P : Polynomial ℝ) (θ : ℝ) {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) : ℝ :=
  Ptilde P θ (∑ i ∈ S, u i) *
      (1 / 2 - ∑ i ∈ Sᶜ, u i + (∑ i ∈ Sᶜ, u i) ^ 2 / 2 - ∑ i ∈ Sᶜ, u i ^ 2) +
    (1 - ∑ i ∈ Sᶜ, u i) * ∫ t in Set.Ioi (∑ i ∈ S, u i), Ptilde P θ t
def DdG (P κ : Polynomial ℝ) (θ : ℝ) (d : ℕ) (u : Fin d → ℝ) : ℝ :=
  ∑ S : Finset (Fin d), (-1 : ℝ) ^ S.card *
    (-(∑ i ∈ S, κ.eval (u i)) * XS P θ S u +
      (∑ i ∈ Sᶜ, u i - 1) * f1G P κ θ (∑ i ∈ S, u i) +
      (1 / 2) * f2G P κ θ (∑ i ∈ S, u i) -
      If1G P κ θ (∑ i ∈ S, u i))
def DeltaG (P κ : Polynomial ℝ) (θ ψ : ℝ) (K : Kern) : ℝ :=
  ∑' r : ℕ, (r.factorial : ℝ)⁻¹ * ∫ u in Set.Ici (0 : Fin r → ℝ), (K.dilate ψ).f r u * DdG P κ θ r u
inductive DetectorSpec where
  | std (j : ℕ)
  | mk1 (j c : ℕ)
  deriving DecidableEq, Repr
def detectorSpec (spec : DetectorSpec) (θ T : ℝ) (s : ℂ) : ℂ :=
  match spec with
  | .std j => detector (Polynomial.X ^ j) θ T s
  | .mk1 j c => markedDetectorMono j c θ T s
def DeltaSpec (spec : DetectorSpec) (θ ψ : ℝ) (K : Kern) : ℝ :=
  match spec with
  | .std j => Delta (Polynomial.X ^ j) θ ψ K
  | .mk1 j c => DeltaG (monoTapPoly j θ) (Polynomial.X ^ c) θ ψ K
theorem markedMolCoef_eq_zero_of_not_squarefree (P κ : Polynomial ℝ) (θ T : ℝ) {k : ℕ}
    (hk : ¬ Squarefree k) : markedMolCoef P κ θ T k = 0 := by
  unfold markedMolCoef
  rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]
  simp
theorem markedMolCoef_one (P κ : Polynomial ℝ) (θ T : ℝ) : markedMolCoef P κ θ T 1 = 0 := by
  simp [markedMolCoef]
theorem markedMolCoef_eq_zero_of_not_mem (P κ : Polynomial ℝ) {θ T : ℝ} (hθ : 0 < θ) (hT : 1 < T)
    {k : ℕ} (hk : k ∉ BHB.Krange θ T) : markedMolCoef P κ θ T k = 0 := by
  have h0 := Distinct67.WPD.Asm.molCoef_eq_zero P hθ hT hk
  unfold Distinct67.WPD.molCoef at h0
  unfold markedMolCoef
  have : -(ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k) =
      -((ArithmeticFunction.moebius k : ℝ) * Ptilde P θ (un T k)) := by ring
  rw [this, h0]
  simp
theorem markedMolCoef_smul (P κ : Polynomial ℝ) (c θ T : ℝ) (k : ℕ) :
    markedMolCoef (Polynomial.C c * P) κ θ T k = c * markedMolCoef P κ θ T k := by
  unfold markedMolCoef Ptilde
  split_ifs
  · rw [Polynomial.eval_mul, Polynomial.eval_C]; ring
  · ring
theorem markedBmol_smul (P κ : Polynomial ℝ) (c θ T : ℝ) (s : ℂ) :
    markedBmol (Polynomial.C c * P) κ θ T s = (c : ℂ) * markedBmol P κ θ T s := by
  unfold markedBmol
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [markedMolCoef_smul]
  push_cast; ring
theorem markedDetector_smul (P κ : Polynomial ℝ) (c θ T : ℝ) (s : ℂ) :
    markedDetector (Polynomial.C c * P) κ θ T s = (c : ℂ) * markedDetector P κ θ T s := by
  unfold markedDetector
  rw [markedBmol_smul]
  ring
theorem markedDetectorMono_eq_smul (j c : ℕ) (θ T : ℝ) (s : ℂ) :
    markedDetectorMono j c θ T s = ((θ ^ j : ℝ) : ℂ) * markedDetector (Polynomial.X ^ j) (Polynomial.X ^ c) θ T s :=
  markedDetector_smul (Polynomial.X ^ j) (Polynomial.X ^ c) (θ ^ j) θ T s
theorem monoTapPoly_eval_zero {j : ℕ} (hj : 1 ≤ j) (θ : ℝ) : (monoTapPoly j θ).eval 0 = 0 := by
  unfold monoTapPoly
  rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
    zero_pow (by omega), mul_zero]
theorem Ptilde_monoTapPoly (j : ℕ) {θ u : ℝ} (hθ : 0 < θ) (hu0 : 0 ≤ u) (huθ : u ≤ θ) :
    Ptilde (monoTapPoly j θ) θ u = (θ - u) ^ j := by
  unfold Ptilde monoTapPoly
  simp only [hu0, huθ, and_self, ↓reduceIte, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, ← mul_pow]
  congr 1
  field_simp [hθ.ne']
theorem Ptilde_smul (P : Polynomial ℝ) (c θ u : ℝ) :
    Ptilde (Polynomial.C c * P) θ u = c * Ptilde P θ u := by
  unfold Ptilde
  split_ifs
  · rw [Polynomial.eval_mul, Polynomial.eval_C]
  · ring
theorem f1G_smul (P κ : Polynomial ℝ) (c θ x : ℝ) :
    f1G (Polynomial.C c * P) κ θ x = c * f1G P κ θ x := by
  unfold f1G
  simp_rw [Ptilde_smul, show ∀ v, κ.eval v * (c * Ptilde P θ (x + v)) = c * (κ.eval v * Ptilde P θ (x + v)) by
    intro v; ring]
  rw [integral_const_mul]
theorem f2G_smul (P κ : Polynomial ℝ) (c θ x : ℝ) :
    f2G (Polynomial.C c * P) κ θ x = c * f2G P κ θ x := by
  unfold f2G
  simp_rw [Ptilde_smul, show ∀ v, v * κ.eval v * (c * Ptilde P θ (x + v)) = c * (v * κ.eval v * Ptilde P θ (x + v)) by
    intro v; ring]
  rw [integral_const_mul]
theorem If1G_smul (P κ : Polynomial ℝ) (c θ x : ℝ) :
    If1G (Polynomial.C c * P) κ θ x = c * If1G P κ θ x := by
  unfold If1G
  simp_rw [f1G_smul]
  rw [integral_const_mul]
theorem XS_smul (P : Polynomial ℝ) (c θ : ℝ) {d : ℕ} (S : Finset (Fin d)) (u : Fin d → ℝ) :
    XS (Polynomial.C c * P) θ S u = c * XS P θ S u := by
  unfold XS
  simp_rw [Ptilde_smul]
  rw [integral_const_mul]
  ring
theorem DdG_smul (P κ : Polynomial ℝ) (c θ : ℝ) (d : ℕ) (u : Fin d → ℝ) :
    DdG (Polynomial.C c * P) κ θ d u = c * DdG P κ θ d u := by
  unfold DdG
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [XS_smul, f1G_smul, f2G_smul, If1G_smul]
  ring
theorem DeltaG_smul (P κ : Polynomial ℝ) (c θ ψ : ℝ) (K : Kern) :
    DeltaG (Polynomial.C c * P) κ θ ψ K = c * DeltaG P κ θ ψ K := by
  unfold DeltaG
  rw [← tsum_mul_left]
  refine tsum_congr fun r => ?_
  simp_rw [DdG_smul, show ∀ u, (K.dilate ψ).f r u * (c * DdG P κ θ r u) = c * ((K.dilate ψ).f r u * DdG P κ θ r u) by
    intro u; ring]
  rw [integral_const_mul]
  ring
theorem MM_marked_smul (P κ : Polynomial ℝ) (c θ T : ℝ) (a : ℕ → ℝ) :
    Distinct67.WPD.MM T (markedMolCoef (Polynomial.C c * P) κ θ T) a =
      c * Distinct67.WPD.MM T (markedMolCoef P κ θ T) a := by
  unfold Distinct67.WPD.MM
  simp_rw [markedMolCoef_smul]
  have : ∀ k n : ℕ, c * markedMolCoef P κ θ T k * a n / n * Distinct67.WPD.ckn T k n =
      c * (markedMolCoef P κ θ T k * a n / n * Distinct67.WPD.ckn T k n) := fun _ _ => by ring
  simp_rw [this, tsum_mul_left]
  ring
theorem markedDetector_eq_zero_of_mult_ne_one (P κ : Polynomial ℝ) (θ T : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) (h : Zeta23.zeroMult ρ ≠ 1) :
    markedDetector P κ θ T ρ = 0 := by
  unfold markedDetector
  rw [BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one ρ h, zero_mul, zero_div]
theorem detectorSpec_eq_zero_of_mult_ne_one (spec : DetectorSpec) (θ T : ℝ)
    (ρ : Zeta23.zetaZeroConfig.carrier) (h : Zeta23.zeroMult ρ ≠ 1) :
    detectorSpec spec θ T ρ = 0 := by
  cases spec with
  | std j =>
    simp only [detectorSpec, detector, BHB.Red.deriv_zeta_eq_zero_of_mult_ne_one ρ h, zero_mul, zero_div]
  | mk1 j c =>
    exact markedDetector_eq_zero_of_mult_ne_one _ _ θ T ρ h
theorem sum_un_primeFactors_of_squarefree {T : ℝ} {k : ℕ} (hsq : Squarefree k) :
    ∑ p ∈ k.primeFactors, un T p = un T k := by
  unfold un
  rw [← Finset.sum_div, ← Real.log_prod (fun p hp => by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero),
    ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
theorem exists_linear_bound_of_eval_zero {κ : Polynomial ℝ} (hκ : κ.eval 0 = 0) {R : ℝ} (_hR : 0 ≤ R) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Set.Icc (0 : ℝ) R, |κ.eval t| ≤ B * t := by
  have hdvd : Polynomial.X ∣ κ := Polynomial.X_dvd_iff.mpr (by simpa [Polynomial.coeff_zero_eq_eval_zero] using hκ)
  obtain ⟨κhat, hκhat⟩ := hdvd
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := R)).exists_bound_of_continuousOn
    κhat.continuous.continuousOn
  refine ⟨max M 0 + 1, by positivity, fun t ht => ?_⟩
  rw [hκhat, Polynomial.eval_mul, Polynomial.eval_X, abs_mul, abs_of_nonneg ht.1, mul_comm]
  have h1 : |κhat.eval t| ≤ M := by simpa [Real.norm_eq_abs] using hM t ht
  exact mul_le_mul_of_nonneg_right (by linarith [le_max_left M 0]) ht.1
theorem abs_eval_le_deriv_mul {κ : Polynomial ℝ} (hκ : κ.eval 0 = 0) {R Mκ' : ℝ}
    (hM : ∀ s ∈ Set.Icc (0 : ℝ) R, |κ.derivative.eval s| ≤ Mκ') {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) R) :
    |κ.eval t| ≤ Mκ' * t := by
  have hconv : Convex ℝ (Set.Icc (0 : ℝ) R) := convex_Icc 0 R
  have hder : ∀ s ∈ Set.Icc (0 : ℝ) R, HasDerivWithinAt (fun x => κ.eval x) (κ.derivative.eval s) (Set.Icc 0 R) s :=
    fun s _ => (Polynomial.hasDerivAt κ s).hasDerivWithinAt
  have hbd : ∀ s ∈ Set.Icc (0 : ℝ) R, ‖κ.derivative.eval s‖ ≤ Mκ' := fun s hs => by
    simpa [Real.norm_eq_abs] using hM s hs
  have h := hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd ⟨le_rfl, ht.1.trans ht.2⟩ ht
  simp only [hκ, sub_zero, Real.norm_eq_abs, abs_of_nonneg ht.1] at h
  exact h
theorem abs_sum_kappa_le {κ : Polynomial ℝ} {θ B T : ℝ} (hθ : 0 < θ) (hT : 1 < T)
    (hκB : ∀ t ∈ Set.Icc (0 : ℝ) θ, |κ.eval t| ≤ B * t) {k : ℕ} (hk : k ∈ BHB.Krange θ T)
    (hsq : Squarefree k) :
    |∑ p ∈ k.primeFactors, κ.eval (un T p)| ≤ B * θ := by
  obtain ⟨huk0, hukθ⟩ := Distinct67.WPD.Asm.un_mem hθ hT hk
  have hL : 0 < Real.log T := Real.log_pos hT
  have hB0 : 0 ≤ B * θ := by
    have := hκB θ ⟨hθ.le, le_rfl⟩
    exact (abs_nonneg _).trans this
  have hB : 0 ≤ B := nonneg_of_mul_nonneg_left hB0 hθ
  have hp_mem : ∀ p ∈ k.primeFactors, un T p ∈ Set.Icc (0 : ℝ) θ := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpk : p ≤ k := Nat.le_of_dvd (BHB.Arith.Asm.mem_Krange hk).1 (Nat.dvd_of_mem_primeFactors hp)
    refine ⟨div_nonneg (Real.log_natCast_nonneg p) hL.le, ?_⟩
    have hle : un T p ≤ un T k := div_le_div_of_nonneg_right
      (Real.log_le_log (by exact_mod_cast hpr.pos) (by exact_mod_cast hpk)) hL.le
    exact hle.trans hukθ
  calc |∑ p ∈ k.primeFactors, κ.eval (un T p)|
      ≤ ∑ p ∈ k.primeFactors, |κ.eval (un T p)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ k.primeFactors, B * un T p :=
        Finset.sum_le_sum fun p hp => hκB (un T p) (hp_mem p hp)
    _ = B * ∑ p ∈ k.primeFactors, un T p := by rw [Finset.mul_sum]
    _ = B * un T k := by rw [sum_un_primeFactors_of_squarefree hsq]
    _ ≤ B * θ := mul_le_mul_of_nonneg_left hukθ hB
theorem abs_markedMolCoef_le {P κ : Polynomial ℝ} (hκ : κ.eval 0 = 0) {θ Mf Mκ' T : ℝ}
    (hθ : 0 < θ) (hT : 1 < T) (hMf0 : 0 ≤ Mf) (hMκ0 : 0 ≤ Mκ')
    (hP : ∀ u ∈ Set.Icc (0 : ℝ) θ, |Ptilde P θ u| ≤ Mf)
    (hκ' : ∀ s ∈ Set.Icc (0 : ℝ) θ, |κ.derivative.eval s| ≤ Mκ') (k : ℕ) :
    |markedMolCoef P κ θ T k| ≤ θ * Mf * Mκ' := by
  by_cases hk : k ∈ BHB.Krange θ T
  · by_cases hsq : Squarefree k
    · unfold markedMolCoef
      rw [abs_mul, abs_mul, abs_neg]
      have hμ : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      have hPt : |Ptilde P θ (un T k)| ≤ Mf := hP _ (Distinct67.WPD.Asm.un_mem hθ hT hk)
      have hsum : |∑ p ∈ k.primeFactors, κ.eval (un T p)| ≤ Mκ' * θ :=
        abs_sum_kappa_le hθ hT (fun t ht => abs_eval_le_deriv_mul hκ hκ' ht) hk hsq
      calc |(ArithmeticFunction.moebius k : ℝ)| * |Ptilde P θ (un T k)| *
              |∑ p ∈ k.primeFactors, κ.eval (un T p)|
          ≤ 1 * Mf * (Mκ' * θ) :=
            mul_le_mul (mul_le_mul hμ hPt (abs_nonneg _) zero_le_one) hsum (abs_nonneg _) (by positivity)
        _ = θ * Mf * Mκ' := by ring
    · rw [markedMolCoef_eq_zero_of_not_squarefree P κ θ T hsq, abs_zero]
      positivity
  · rw [markedMolCoef_eq_zero_of_not_mem P κ hθ hT hk, abs_zero]
    positivity
def markedMolSpec (κ : Polynomial ℝ) (B : ℝ) (hB : 0 < B)
    (hκB : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |κ.eval t| ≤ B * t) : MolCoefSpec where
  b P θ T k :=
    -(ArithmeticFunction.moebius k : ℝ) *
      P (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) *
      ((1 / (1 + B)) * ∑ p ∈ k.primeFactors, κ.eval (Real.log (p : ℝ) / Real.log T))
  mol F L k :=
    -(ArithmeticFunction.moebius k : ℝ) *
      F (Real.log (k : ℝ) / L) *
      ((1 / (1 + B)) * ∑ p ∈ k.primeFactors, κ.eval (Real.log (p : ℝ) / L))
  hb_sqfree P θ T k hk := by
    rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hk]
    simp
  hb_le P θ hθ hθ' M hM T hT k hk := by
    have hM0 : 0 ≤ M := (abs_nonneg (P 0)).trans (hM 0 ⟨le_rfl, zero_le_one⟩)
    by_cases hsq : Squarefree k
    · have hT0 : 0 < T := by linarith
      obtain ⟨hk1, hky⟩ := BHB.Arith.Asm.mem_Krange hk
      have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
      have hly : 0 < Real.log (BHB.ymol θ T) := by
        rw [BHB.ymol, Real.log_rpow hT0]; exact mul_pos hθ (Real.log_pos hT)
      have hx0 : 0 ≤ Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T) :=
        div_nonneg (Real.log_nonneg ((one_le_div hk0).mpr (by simpa [BHB.ymol] using hky))) hly.le
      have hx1 : Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T) ≤ 1 := by
        rw [div_le_one hly]
        exact Real.log_le_log (div_pos (by unfold BHB.ymol; positivity) hk0)
          (div_le_self (by unfold BHB.ymol; positivity) (by exact_mod_cast hk1))
      have hP : |P (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T))| ≤ M := hM _ ⟨hx0, hx1⟩
      have hμ : |(ArithmeticFunction.moebius k : ℝ)| ≤ 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k)
      have hsum : |∑ p ∈ k.primeFactors, κ.eval (Real.log (p : ℝ) / Real.log T)| ≤ B * θ :=
        abs_sum_kappa_le hθ hT (fun t ht => hκB t ⟨ht.1, ht.2.trans hθ'.le⟩) hk hsq
      have hsc : (1 / (1 + B)) * (B * θ) ≤ 1 := by
        rw [one_div, inv_mul_le_iff₀ (by positivity)]
        nlinarith
      rw [abs_mul, abs_mul, abs_neg, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / (1 + B) by positivity)]
      calc |(ArithmeticFunction.moebius k : ℝ)| * |P (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T))| *
              (1 / (1 + B) * |∑ p ∈ k.primeFactors, κ.eval (Real.log (p : ℝ) / Real.log T)|)
          ≤ 1 * M * (1 / (1 + B) * (B * θ)) :=
            mul_le_mul (mul_le_mul hμ hP (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left hsum (by positivity)) (by positivity) (by positivity)
        _ ≤ 1 * M * 1 := mul_le_mul_of_nonneg_left hsc (by positivity)
        _ = M := by ring
    · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsq]
      simpa using hM0
  hb_eq_mol L {T} hT {k} hk := by
    have hk₁ : (0 : ℝ) < k := by exact_mod_cast hk
    have ht₀ : 0 < T := by linarith
    have ht : Real.log T ≠ 0 := (Real.log_pos hT).ne'
    have hθ : L.θ ≠ 0 := L.hθ.ne'
    have hid : Real.log (BHB.ymol L.θ T / k) / Real.log (BHB.ymol L.θ T) = 1 - Real.log k / Real.log T / L.θ := by
      rw [BHB.ymol, Real.log_div (Real.rpow_pos_of_pos ht₀ _).ne' hk₁.ne', Real.log_rpow ht₀]
      field_simp
    rw [hid, Distinct67.WPD.Fm]
theorem markedMolCoef_eq_spec_b (P κ : Polynomial ℝ) (B : ℝ) (hB : 0 < B)
    (hκB : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |κ.eval t| ≤ B * t)
    {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) {T : ℝ} (hT : 1 < T) {k : ℕ} (hk : k ∈ BHB.Krange θ T) :
    (1 / (1 + B)) * markedMolCoef P κ θ T k =
      (markedMolSpec κ B hB hκB).b (Distinct67.WPD.Asm.molData P hθ hθ').P θ T k := by
  have hPt : Ptilde P θ (un T k) =
      P.eval (Real.log (BHB.ymol θ T / k) / Real.log (BHB.ymol θ T)) := by
    obtain ⟨h0, h1⟩ := Distinct67.WPD.Asm.un_mem hθ hT hk
    have hk1 := (BHB.Arith.Asm.mem_Krange hk).1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
    have hT0 : 0 < T := by linarith
    have hL := Real.log_pos hT
    simp only [Ptilde, h0, h1, and_self, ↓reduceIte]
    congr 1
    rw [BHB.ymol, Real.log_div (Real.rpow_pos_of_pos hT0 _).ne' hk0.ne', Real.log_rpow hT0, un]
    field_simp
  unfold markedMolCoef markedMolSpec Distinct67.WPD.Asm.molData
  dsimp only
  rw [hPt]
  simp only [un]
  ring
private theorem marked_core (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P.eval x| ≤ 1)
    (B : ℝ) (hB : 0 < B) (hκB : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), |κ.eval t| ≤ B * t)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1)
    (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (ha : ∀ᶠ T : ℝ in atTop, Distinct67.WPD.CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (((1 / (1 + B) : ℝ) : ℂ) * markedDetector P κ θ T z * star (Distinct67.WPD.Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * ((1 / (1 + B)) * Distinct67.WPD.MM T (markedMolCoef P κ θ T) (a T)) *
          TMA.Dsc T : ℝ) : ℂ)‖ ≤ ε * TMA.Dsc T := by
  intro ε hε
  classical
  set m : MolCoefSpec := markedMolSpec κ B hB hκB with hmdef
  set θ₁ := Distinct67.WPD.cutθ θ h with hθ₁
  have hθθ₁ : θ < θ₁ := Distinct67.WPD.lt_cutθ hθ' hh'
  have hθ₁h : θ₁ < 1 / 2 := Distinct67.WPD.cutθ_lt hθ' hh'
  have hθ₁0 : 0 < θ₁ := hθ.trans hθθ₁
  set Ds := Distinct67.WPD.Asm.numData P hθ hθ' hPb h R M a θ₁ hθ₁0 (by linarith) Distinct67.WPD.Asm.sideS with hDs
  set Dl := Distinct67.WPD.Asm.numData P hθ hθ' hPb h R M a h hh hh' (Distinct67.WPD.Asm.sideL θ₁) with hDl
  obtain ⟨β, hβ⟩ := LowBand.smooth_sums hRH w
  have hRs : ∀ D : Distinct67.WPD.NData, D = Ds ∨ D = Dl →
      ∀ᶠ T : ℝ in atTop, ∀ n ∈ D.S T, n.primeFactors.card ≤ R := by
    rintro D (rfl | rfl) <;>
    exact Eventually.of_forall fun T n hn => (Finset.mem_filter.mp hn).2.2.2.1
  obtain ⟨Cs, hCs⟩ : ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖MWPD.Distinct67.WPD.NData.ZV m Ds w T -
        ((w.kap1 * (T / (2 * π)) * MWPD.Distinct67.WPD.Asm.mainOf m Ds T : ℝ) : ℂ)‖ ≤
        C * T * Real.log T := by
    have hD : Ds.h < 1 / 2 := hθ₁h
    obtain ⟨C1, η1, T1, hη1, h1⟩ := MWPD.Distinct67.WPD.NData.reduction_short m Ds hRH w hD
    obtain ⟨C2, T2, h2⟩ := MWPD.Distinct67.WPD.NData.dev_short m Ds w hD
    refine MWPD.Distinct67.WPD.Asm.part_bound m w β hβ Ds R (hRs Ds (Or.inl rfl))
      (C1 := |C1|) (C2 := |C2|) ?_ ?_
    · filter_upwards [eventually_ge_atTop (max T1 3)] with T hT
      exact (h1 T (le_trans (le_max_left _ _) hT)).trans
        (D9.AsmAux.rpow_le_TL hη1 (le_trans (le_max_right _ _) hT))
    · filter_upwards [eventually_ge_atTop (max T2 3)] with T hT
      exact (h2 T (le_trans (le_max_left _ _) hT)).trans
        (D9.AsmAux.lin_le_TL (le_trans (le_max_right _ _) hT))
  obtain ⟨Cl, hCl⟩ : ∃ C : ℝ, ∀ᶠ T in atTop,
      ‖MWPD.Distinct67.WPD.NData.ZV m Dl w T -
        ((w.kap1 * (T / (2 * π)) * MWPD.Distinct67.WPD.Asm.mainOf m Dl T : ℝ) : ℂ)‖ ≤
        C * T * Real.log T := by
    have hlow : ∀ᶠ T in atTop, ∀ n ∈ Dl.S T, T ^ Dl.L.θ < (n : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with T hT n hn
      have hs : T ^ θ₁ < (n : ℝ) := (Finset.mem_filter.mp hn).2.2.2.2
      exact lt_of_le_of_lt (Real.rpow_le_rpow_of_exponent_le hT hθθ₁.le) hs
    obtain ⟨C1, h1⟩ := MWPD.Distinct67.WPD.NData.reduction_long m Dl hRH w hlow
    have hv : ∀ᶠ T : ℝ in atTop, ∀ n, Dl.v T n = if T ^ Distinct67.WPD.cutθ Dl.L.θ Dl.h < (n : ℝ) then a T n else 0 := by
      filter_upwards [ha, eventually_ge_atTop 1] with T hc hT n
      show Distinct67.WPD.Asm.coef h R M a h (Distinct67.WPD.Asm.sideL θ₁) T n =
        if T ^ θ₁ < (n : ℝ) then a T n else 0
      have hsplit := Distinct67.WPD.Asm.coef_split (θ₁ := θ₁) hT hc n
      split_ifs with hs
      · have h0 : Distinct67.WPD.Asm.coef h R M a θ₁ Distinct67.WPD.Asm.sideS T n = 0 := by
          unfold Distinct67.WPD.Asm.coef
          refine ite_eq_right_iff.mpr fun hm => ?_
          have := BHB.Red.le_of_mem_Krange (by linarith) (Finset.mem_filter.mp hm).1
          linarith
        linarith
      · unfold Distinct67.WPD.Asm.coef
        exact ite_eq_right_iff.mpr fun hm => absurd (Finset.mem_filter.mp hm).2.2.2.2 hs
    obtain ⟨C2, h2⟩ := MWPD.Distinct67.WPD.NData.dev_long m Dl hRH w R M a ha hv
    exact MWPD.Distinct67.WPD.Asm.part_bound m w β hβ Dl R (hRs Dl (Or.inr rfl)) h1 h2
  have hlog := Real.tendsto_log_atTop.eventually_ge_atTop (2 * π * (|Cs| + |Cl|) / ε)
  filter_upwards [hCs, hCl, ha, hlog, eventually_ge_atTop 3] with T es el hc hL hT
  have hT2 : (2 : ℝ) ≤ T := by linarith
  have hT1 : (1 : ℝ) < T := by linarith
  have hT0 : (0 : ℝ) < T := by linarith
  have hL0 : 0 < Real.log T := Real.log_pos hT1
  have hπ : 0 < 2 * π := by positivity
  set L := Real.log T
  have hBmol_eq : ∀ s : ℂ,
      MWPD.LowBand.BmolP m Ds.L.P Ds.L.θ T s = ((1 / (1 + B) : ℝ) : ℂ) * markedBmol P κ θ T s := by
    intro s
    show ∑ k ∈ BHB.Krange θ T, (m.b (Distinct67.WPD.Asm.molData P hθ hθ').P θ T k : ℂ) * (k : ℂ) ^ (-s) = _
    unfold markedBmol
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← markedMolCoef_eq_spec_b P κ B hB hκB hθ hθ' hT1 hk]
    push_cast; ring
  have hX : ∀ s : ℂ, Distinct67.WPD.Xpoly (a T) s = Ds.V T s + Dl.V T s := by
    intro s
    have hfin : ∀ D : Distinct67.WPD.NData, D = Ds ∨ D = Dl →
        Summable fun n : ℕ => (D.v T n : ℂ) * (n : ℂ) ^ (-s) := by
      intro D _
      exact summable_of_ne_finset_zero (s := D.S T) fun n hn => by rw [D.hv T n hn]; simp
    have e1 : (∑' n : ℕ, (Ds.v T n : ℂ) * (n : ℂ) ^ (-s)) = ∑ n ∈ Ds.S T, (Ds.v T n : ℂ) * (n : ℂ) ^ (-s) :=
      tsum_eq_sum (fun n hn => by rw [Ds.hv T n hn]; simp)
    have e2 : (∑' n : ℕ, (Dl.v T n : ℂ) * (n : ℂ) ^ (-s)) = ∑ n ∈ Dl.S T, (Dl.v T n : ℂ) * (n : ℂ) ^ (-s) :=
      tsum_eq_sum (fun n hn => by rw [Dl.hv T n hn]; simp)
    unfold Distinct67.WPD.Xpoly Distinct67.WPD.NData.V D9.dirPoly
    rw [← e1, ← e2, ← (hfin Ds (Or.inl rfl)).tsum_add (hfin Dl (Or.inr rfl))]
    refine tsum_congr fun n => ?_
    rw [Distinct67.WPD.Asm.coef_split (θ₁ := θ₁) hT1.le hc n]
    show ((Distinct67.WPD.Asm.coef h R M a θ₁ Distinct67.WPD.Asm.sideS T n +
        Distinct67.WPD.Asm.coef h R M a h (Distinct67.WPD.Asm.sideL θ₁) T n : ℝ) : ℂ) * (n : ℂ) ^ (-s) =
      (Distinct67.WPD.Asm.coef h R M a θ₁ Distinct67.WPD.Asm.sideS T n : ℂ) * (n : ℂ) ^ (-s) +
      (Distinct67.WPD.Asm.coef h R M a h (Distinct67.WPD.Asm.sideL θ₁) T n : ℂ) * (n : ℂ) ^ (-s)
    push_cast; ring
  have hss := MWPD.Distinct67.WPD.Asm.summable_cross m hRH w Ds.L hT2 (Ds.S T) (Ds.v T)
  have hsl := MWPD.Distinct67.WPD.Asm.summable_cross m hRH w Dl.L hT2 (Dl.S T) (Dl.v T)
  refine ⟨(MWPD.Distinct67.WPD.NData.ZV m Ds w T + MWPD.Distinct67.WPD.NData.ZV m Dl w T) / (L : ℂ), ?_, ?_⟩
  · have hsum := (hss.hasSum.add hsl.hasSum).div_const (L : ℂ)
    have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (((1 / (1 + B) : ℝ) : ℂ) * markedDetector P κ θ T z * star (Distinct67.WPD.Xpoly (a T) z))) =
        fun z : Zeta23.zetaZeroConfig.carrier => ((Zeta23.zeroMult z : ℂ) *
          (deriv riemannZeta z * MWPD.LowBand.BmolP m Ds.L.P Ds.L.θ T z *
            (starRingEnd ℂ) (D9.dirPoly (Ds.S T) (Ds.v T) z)) *
            (w.h ((z : ℂ).im / T) : ℂ) + (Zeta23.zeroMult z : ℂ) *
          (deriv riemannZeta z * MWPD.LowBand.BmolP m Dl.L.P Dl.L.θ T z *
            (starRingEnd ℂ) (D9.dirPoly (Dl.S T) (Dl.v T) z)) *
            (w.h ((z : ℂ).im / T) : ℂ)) / (L : ℂ) := by
      funext z
      rw [hX z]
      have hLL : Dl.L = Ds.L := rfl
      rw [hLL, hBmol_eq z]
      unfold TMA.cw markedDetector Distinct67.WPD.NData.V
      simp only [star_add]
      show ((Zeta23.zeroMult (z : ℂ) * w.h ((z : ℂ).im / T) : ℝ) : ℂ) *
        (((1 / (1 + B) : ℝ) : ℂ) * (deriv riemannZeta z * markedBmol P κ θ T z / (L : ℂ)) *
          ((starRingEnd ℂ) (D9.dirPoly (Ds.S T) (Ds.v T) z) +
           (starRingEnd ℂ) (D9.dirPoly (Dl.S T) (Dl.v T) z))) = _
      push_cast
      ring
    rw [hfun]
    exact hsum
  · have hMM : (1 / (1 + B)) * Distinct67.WPD.MM T (markedMolCoef P κ θ T) (a T) =
        L⁻¹ ^ 2 * (MWPD.Distinct67.WPD.Asm.mainOf m Ds T + MWPD.Distinct67.WPD.Asm.mainOf m Dl T) := by
      unfold Distinct67.WPD.MM
      rw [mul_left_comm]
      congr 1
      have hinner : ∀ k : ℕ, ∑' n : ℕ, markedMolCoef P κ θ T k * a T n / n * Distinct67.WPD.ckn T k n =
          ∑ n ∈ BHB.Krange h T, markedMolCoef P κ θ T k * a T n / n * Distinct67.WPD.ckn T k n := by
        intro k
        refine tsum_eq_sum fun n hn => ?_
        have : a T n = 0 := by
          by_contra ha0
          obtain ⟨hn1, hnT, _⟩ := hc.supp n ha0
          exact hn (Finset.mem_Icc.mpr ⟨hn1, Nat.le_floor (by simpa [BHB.ymol] using hnT)⟩)
        rw [this]; simp
      simp_rw [hinner]
      rw [tsum_eq_sum (s := BHB.Krange θ T) (fun k hk => by
        rw [markedMolCoef_eq_zero_of_not_mem P κ hθ hT1 hk]; simp), Finset.sum_comm, Finset.mul_sum]
      have hb : ∀ n ∈ BHB.Krange h T,
          (1 / (1 + B)) * ∑ k ∈ BHB.Krange θ T, markedMolCoef P κ θ T k * a T n / n * Distinct67.WPD.ckn T k n =
          a T n / n * ∑ k ∈ BHB.Krange θ T,
            m.b (Distinct67.WPD.Asm.molData P hθ hθ').P θ T k * Distinct67.WPD.ckn T k n := by
        intro n _
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [← markedMolCoef_eq_spec_b P κ B hB hκB hθ hθ' hT1 hk]
        ring
      rw [Finset.sum_congr rfl hb]
      have hsplit : ∀ n ∈ BHB.Krange h T,
          a T n / n * ∑ k ∈ BHB.Krange θ T,
              m.b (Distinct67.WPD.Asm.molData P hθ hθ').P θ T k * Distinct67.WPD.ckn T k n =
          Ds.v T n / n * ∑ k ∈ BHB.Krange Ds.L.θ T,
              m.b Ds.L.P Ds.L.θ T k * Distinct67.WPD.ckn T k n +
          Dl.v T n / n * ∑ k ∈ BHB.Krange Dl.L.θ T,
              m.b Dl.L.P Dl.L.θ T k * Distinct67.WPD.ckn T k n := by
        intro n _
        set G := ∑ k ∈ BHB.Krange θ T,
          m.b (Distinct67.WPD.Asm.molData P hθ hθ').P θ T k * Distinct67.WPD.ckn T k n
        show a T n / n * G =
          Distinct67.WPD.Asm.coef h R M a θ₁ Distinct67.WPD.Asm.sideS T n / n * G +
          Distinct67.WPD.Asm.coef h R M a h (Distinct67.WPD.Asm.sideL θ₁) T n / n * G
        rw [Distinct67.WPD.Asm.coef_split (θ₁ := θ₁) hT1.le hc n]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      · exact (Finset.sum_subset (Distinct67.WPD.Asm.supp_sub hc) fun n _ hn => by rw [Ds.hv T n hn]; simp).symm
      · exact (Finset.sum_subset (Distinct67.WPD.Asm.supp_sub hc) fun n _ hn => by rw [Dl.hv T n hn]; simp).symm
    rw [hMM]
    have hDsc : TMA.Dsc T = T * L / (2 * π) := rfl
    have hkey : (MWPD.Distinct67.WPD.NData.ZV m Ds w T + MWPD.Distinct67.WPD.NData.ZV m Dl w T) / (L : ℂ) -
        ((w.kap1 * (L⁻¹ ^ 2 * (MWPD.Distinct67.WPD.Asm.mainOf m Ds T + MWPD.Distinct67.WPD.Asm.mainOf m Dl T)) *
            TMA.Dsc T : ℝ) : ℂ) =
        ((MWPD.Distinct67.WPD.NData.ZV m Ds w T -
            ((w.kap1 * (T / (2 * π)) * MWPD.Distinct67.WPD.Asm.mainOf m Ds T : ℝ) : ℂ)) +
          (MWPD.Distinct67.WPD.NData.ZV m Dl w T -
            ((w.kap1 * (T / (2 * π)) * MWPD.Distinct67.WPD.Asm.mainOf m Dl T : ℝ) : ℂ))) / (L : ℂ) := by
      rw [hDsc]
      have hL' : (L : ℂ) ≠ 0 := by exact_mod_cast hL0.ne'
      push_cast
      field_simp
      ring
    rw [hkey, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hL0, div_le_iff₀ hL0]
    rw [hDsc]
    have hb := (norm_add_le _ _).trans (add_le_add es el)
    have hε' : 2 * π * (|Cs| + |Cl|) ≤ ε * L := by
      rw [div_le_iff₀ hε] at hL; linarith
    have hfin : Cs * T * L + Cl * T * L ≤ ε * (T * L / (2 * π)) * L := by
      have h1 : Cs * T * L + Cl * T * L ≤ (|Cs| + |Cl|) * T * L := by
        have := mul_le_mul_of_nonneg_right (add_le_add (le_abs_self Cs) (le_abs_self Cl))
          (mul_nonneg hT0.le hL0.le)
        nlinarith
      have h2 : (|Cs| + |Cl|) * T * L ≤ ε * (T * L / (2 * π)) * L := by
        have e : ε * (T * L / (2 * π)) * L = (ε * L) * (T * L) / (2 * π) := by ring
        rw [e, le_div_iff₀ hπ]
        have := mul_le_mul_of_nonneg_right hε' (mul_nonneg hT0.le hL0.le)
        nlinarith
      linarith
    linarith
theorem marked_general_c (hRH : RiemannHypothesis) (w : BHB.Weight)
    (P κ : Polynomial ℝ) (hP : P.eval 0 = 0) (hκ : κ.eval 0 = 0)
    {θ h : ℝ} (hθ : 0 < θ) (hθ' : θ < 1 / 2) (hh : 0 < h) (hh' : h < 1)
    (R : ℕ) (M : ℝ) (a : ℝ → ℕ → ℝ) (ha : ∀ᶠ T : ℝ in atTop, Distinct67.WPD.CondN h R M T (a T)) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ∃ v : ℂ,
      HasSum (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (markedDetector P κ θ T z * star (Distinct67.WPD.Xpoly (a T) z))) v ∧
      ‖v - ((w.kap1 * Distinct67.WPD.MM T (markedMolCoef P κ θ T) (a T) * TMA.Dsc T : ℝ) : ℂ)‖ ≤
        ε * TMA.Dsc T := by
  have _ := hP
  intro ε hε
  obtain ⟨B, hB, hκB⟩ := exists_linear_bound_of_eval_zero hκ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  obtain ⟨BP, hBP⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (P.continuous.continuousOn (s := Set.Icc 0 1))
  set cP : ℝ := 1 / (1 + |BP|) with hcPdef
  have hcP0 : 0 < cP := by positivity
  set sκ : ℝ := 1 / (1 + B) with hsκdef
  have hsκ0 : 0 < sκ := by positivity
  set sc : ℝ := sκ * cP with hscdef
  have hsc0 : 0 < sc := mul_pos hsκ0 hcP0
  set P' := Polynomial.C cP * P
  have hPb : ∀ x ∈ Set.Icc (0 : ℝ) 1, |P'.eval x| ≤ 1 := by
    intro x hx
    rw [Polynomial.eval_mul, Polynomial.eval_C, abs_mul, abs_of_pos hcP0]
    have h1 : |P.eval x| ≤ |BP| := (Real.norm_eq_abs _ ▸ hBP x hx).trans (le_abs_self BP)
    rw [hcPdef, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
    linarith
  filter_upwards [marked_core hRH w P' κ hPb B hB hκB hθ hθ' hh hh' R M a ha (sc * ε) (by positivity)]
    with T ⟨v, hv, hb⟩
  refine ⟨v / (sc : ℂ), ?_, ?_⟩
  · have h1B : (1 + (B : ℂ)) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < 1 + B by positivity).ne'
    have hcP' : (cP : ℂ) ≠ 0 := by exact_mod_cast hcP0.ne'
    have hfun : (fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
        (markedDetector P κ θ T z * star (Distinct67.WPD.Xpoly (a T) z))) =
        fun z : Zeta23.zetaZeroConfig.carrier => (TMA.cw w.h T z : ℂ) *
          (((1 / (1 + B) : ℝ) : ℂ) * markedDetector P' κ θ T z *
            star (Distinct67.WPD.Xpoly (a T) z)) / (sc : ℂ) := by
      funext z
      rw [markedDetector_smul, hscdef, hsκdef]
      push_cast
      field_simp [h1B, hcP']
    rw [hfun]
    exact hv.div_const (sc : ℂ)
  · rw [MM_marked_smul] at hb
    have h1B : (1 + (B : ℂ)) ≠ 0 := by exact_mod_cast (show (0 : ℝ) < 1 + B by positivity).ne'
    have hcP' : (cP : ℂ) ≠ 0 := by exact_mod_cast hcP0.ne'
    have e : v / (sc : ℂ) -
        ((w.kap1 * Distinct67.WPD.MM T (markedMolCoef P κ θ T) (a T) * TMA.Dsc T : ℝ) : ℂ) =
        (v - ((w.kap1 * (1 / (1 + B) * (cP * Distinct67.WPD.MM T (markedMolCoef P κ θ T) (a T))) *
          TMA.Dsc T : ℝ) : ℂ)) / (sc : ℂ) := by
      rw [hscdef, hsκdef]
      push_cast
      field_simp [h1B, hcP']
    rw [e, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsc0, div_le_iff₀ hsc0]
    linarith
end Distinct67.MarkedMixed
end
end Src_MarkedMolData
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
