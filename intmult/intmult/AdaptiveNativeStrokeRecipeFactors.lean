/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRecipeMul
import AdaptiveNativeStrokeFanWire

/-! # Recipe factors at the `Fast` rate, with two Bool gate controls

Per chapters 03–04 of `intmult-handoff/completion-proof` (native predictor /
frame rates; priced control expansion with data-dependent branches priced at
the same bill), the three-factor recipe tally `a * G * S` is produced at the
`AstraMint.Fast R N` rate, uniformly in **every** parameter (`I`, `R`, `N`,
`a`, `G`, `S`, and the two control functions `cg`, `cs`; nothing is hardcoded).

* Unconditional core: `RecipeMul.mul_fast` applied twice gives
  `(tally a, tally G, tally S) ↦ tally (a * G * S)` at the `Fast` rate when
  `a, G, S` are positive and `a * G * S ≤ N` pointwise — no exponentiation
  beyond the bill `(N + 1) * (R + 1)^e` itself.
* Controlled form (`recipeFactors_fast`): each of `G`, `S` sits behind a Bool
  gate control.  The selected factor is `selNat b x = bif b then x else 1`,
  realised on tallies by `Easy.ifst` (replace the unselected factor by
  `tally 1`), so only the *selected* product needs to be bounded:
  `G, S ≤ N` individually, but only
  `a * selNat (cg) G * selNat (cs) S ≤ N` is assumed.  Both selections are
  `Easy`, hence `Fast`-priced from the fitted input, and the two
  `mul_fast` applications consume exactly the selected-product bound.
* Gate form (`recipeGate_fast`): the priced output is packaged as a physical
  gate code tuple following the `StrokeFanWireSlim40.gateCode` feed
  convention `(tally 4, first, second, coeff)` — opcode `4`, selected `G`
  and `S` tallies as the two index fields, and the recipe tally
  `a * selG * selS` in the coefficient field.

No downstream imports; namespace `AdaptiveTape.StrokeMinor.RecipeFactorsSlim42`.
No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.RecipeFactorsSlim42

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativeSite.AstraMint
open AdaptiveTape.StrokeMinor

noncomputable section

/-! ## Selected factors -/

/-- The selected factor at the natural level: `x` when the control is on,
`1` when it is off. -/
def selNat (b : Bool) (x : ℕ) : ℕ := bif b then x else 1

theorem selNat_pos {b : Bool} {x : ℕ} (hx : 0 < x) : 0 < selNat b x := by
  cases b <;> simp [selNat, hx]

theorem selNat_true (x : ℕ) : selNat true x = x := rfl

theorem selNat_false (x : ℕ) : selNat false x = 1 := rfl

/-! ## Recipe input and the `Easy.ifst` selections -/

/-- Physical recipe input: `(G-control, G tally, S-control, S tally, a tally)`. -/
abbrev RecipeFactorsInput := Bool × Tally × Bool × Tally × Tally

/-- Selected `G` tally: the `G` tally when its control is on, else `tally 1`. -/
def selG (q : RecipeFactorsInput) : Tally := bif q.1 then q.2.1 else tally 1

/-- Selected `S` tally: the `S` tally when its control is on, else `tally 1`. -/
def selS (q : RecipeFactorsInput) : Tally :=
  bif q.2.2.1 then q.2.2.2.1 else tally 1

/-- **The `G` selection is `Easy`**, by `Easy.ifst`: on `(control, G tally)`
the then-branch is the identity and the else-branch replaces the tally by
the constant `tally 1`. -/
theorem selG_easy : Easy selG :=
  (Easy.fst.pair Easy.snd.fstCompose).compose
    (Easy.ifst (Easy.const (tally 1)) Easy.identity)

/-- **The `S` selection is `Easy`**, by `Easy.ifst` on `(control, S tally)`. -/
theorem selS_easy : Easy selS :=
  (Easy.snd.sndCompose.fstCompose.pair
      Easy.snd.sndCompose.sndCompose.fstCompose).compose
    (Easy.ifst (Easy.const (tally 1)) Easy.identity)

/-- The recipe tally of a physical input:
`tally (a * selG * selS)` read off tally lengths. -/
def recipeTally (q : RecipeFactorsInput) : Tally :=
  tally (q.2.2.2.2.length * (selG q).length * (selS q).length)

/-- The selected `G` tally on tally inputs is `tally (selNat ..)`. -/
theorem selG_eq_tally (q : RecipeFactorsInput) :
    selG q = tally (selNat q.1 q.2.1.length) := by
  cases h : q.1
  · simp [selG, selNat, h]
  · simp only [selG, h, selNat_true]
    exact (AdaptiveTape.NativePrice.tally_eq_of_length (by simp)).symm.trans rfl

/-- The selected `S` tally on tally inputs is `tally (selNat ..)`. -/
theorem selS_eq_tally (q : RecipeFactorsInput) :
    selS q = tally (selNat q.2.2.1 q.2.2.2.1.length) := by
  cases h : q.2.2.1
  · simp [selS, selNat, h]
  · simp only [selS, h, selNat_true]
    exact (AdaptiveTape.NativePrice.tally_eq_of_length (by simp)).symm.trans rfl

/-! ## The priced recipe product -/

variable {I : Type} {R N a G S : I → ℕ} {cg cs : I → Bool}

/-- **Recipe factors at the `Fast` rate with two Bool gate controls**:
for positive `a, G, S` with `G, S ≤ N` pointwise and only the *selected*
product `a * selNat (cg) G * selNat (cs) S ≤ N`, the physical input
`(cg, tally G, cs, tally S, tally a)` is taken by an `AstraMint.Fast R N`
task to `tally (a * selNat (cg) G * selNat (cs) S)`.  The two selections are
`Easy.ifst` (unselected factors replaced by `tally 1`, realised by
`selG_easy`/`selS_easy`), and the product is `RecipeMul.mul_fast` applied
twice: first `a * selG` (bounded by the selected product since `selS ≥ 1`),
then `(a * selG) * selS ≤ N`.  No exponentiation: both multiplications fit
the bill at exponent `0` with constant `5` each, as in `RecipeMul.mul_fast`. -/
theorem recipeFactors_fast
    (ha : ∀ i, 0 < a i) (hG : ∀ i, 0 < G i) (hS : ∀ i, 0 < S i)
    (hGN : ∀ i, G i ≤ N i) (hSN : ∀ i, S i ≤ N i)
    (hprod : ∀ i, a i * selNat (cg i) (G i) * selNat (cs i) (S i) ≤ N i) :
    Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => tally (a i * selNat (cg i) (G i) * selNat (cs i) (S i))) := by
  have selGpos : ∀ i, 0 < selNat (cg i) (G i) := fun i => selNat_pos (hG i)
  have selSpos : ∀ i, 0 < selNat (cs i) (S i) := fun i => selNat_pos (hS i)
  -- The first partial product is bounded by the selected product (`selS ≥ 1`).
  have hAGle : ∀ i, a i * selNat (cg i) (G i) ≤ N i := fun i =>
    (Nat.le_mul_of_pos_right _ (selSpos i)).trans (hprod i)
  have haN : ∀ i, a i ≤ N i := fun i =>
    (Nat.le_mul_of_pos_right (a i) (selGpos i)).trans (hAGle i)
  -- Fitted costs: every input tally fits the bill at exponent `0`.
  have haCost : Cost R N a :=
    ⟨1, 0, fun i => by
      unfold bill
      simp only [pow_zero, mul_one, one_mul]
      exact (haN i).trans (Nat.le_succ _)⟩
  have hGCost : Cost R N G :=
    ⟨1, 0, fun i => by
      unfold bill
      simp only [pow_zero, mul_one, one_mul]
      exact (hGN i).trans (Nat.le_succ _)⟩
  have hSCost : Cost R N S :=
    ⟨1, 0, fun i => by
      unfold bill
      simp only [pow_zero, mul_one, one_mul]
      exact (hSN i).trans (Nat.le_succ _)⟩
  have hcgCost : Cost R N (fun i => size (cg i)) :=
    ⟨1, 0, fun i => by
      unfold bill
      simp only [size_bit, pow_zero, mul_one, one_mul]
      omega⟩
  have hcsCost : Cost R N (fun i => size (cs i)) :=
    ⟨1, 0, fun i => by
      unfold bill
      simp only [size_bit, pow_zero, mul_one, one_mul]
      omega⟩
  have hcgFits : AdaptiveTape.NativeSite.AstraMint.Fits R N (fun i => cg i) :=
    hcgCost
  have hcsFits : AdaptiveTape.NativeSite.AstraMint.Fits R N (fun i => cs i) :=
    hcsCost
  have inputFits : Fits R N
      (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i))) :=
    hcgFits.pair (hGCost.unary.pair (hcsFits.pair (hSCost.unary.pair haCost.unary)))
  -- Stage 0: the two `Easy.ifst` selections, as `Fast` from the fitted input.
  have hA : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => tally (a i)) :=
    Fast.easy inputFits Easy.snd.sndCompose.sndCompose.sndCompose
  have hGsel : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => tally (selNat (cg i) (G i))) :=
    (Fast.easy inputFits selG_easy).eq (fun i => by
      cases h : cg i <;> simp [selG, selNat, h])
  have hSsel : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => tally (selNat (cs i) (S i))) :=
    (Fast.easy inputFits selS_easy).eq (fun i => by
      cases h : cs i <;> simp [selS, selNat, h])
  -- Stage 1: `mul_fast` for `a * selG`, keeping the `selS` tally alongside.
  have hAG : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => tally (a i * selNat (cg i) (G i))) :=
    (hA.pair hGsel).thenDo
      (RecipeMul.mul_fast (a := a) (b := fun i => selNat (cg i) (G i))
        ha selGpos hAGle)
  -- Stage 2: `mul_fast` again for `(a * selG) * selS ≤ N`.
  exact (hAG.pair hSsel).thenDo
    (RecipeMul.mul_fast (a := fun i => a i * selNat (cg i) (G i))
      (b := fun i => selNat (cs i) (S i))
      (fun i => Nat.mul_pos (ha i) (selGpos i)) selSpos hprod)

/-- **Unconditional recipe product** (both controls on): for positive
`a, G, S` with `a * G * S ≤ N`, `(tally a, tally G, tally S)` maps at the
`Fast` rate to `tally (a * G * S)`, by `RecipeMul.mul_fast` twice via
`recipeFactors_fast` with `selNat true = id`. -/
theorem recipeFactors_fast_uncond
    (ha : ∀ i, 0 < a i) (hG : ∀ i, 0 < G i) (hS : ∀ i, 0 < S i)
    (hle : ∀ i, a i * G i * S i ≤ N i) :
    Fast R N (fun i => (true, tally (G i), true, tally (S i), tally (a i)))
      (fun i => tally (a i * G i * S i)) := by
  have hGN : ∀ i, G i ≤ N i := fun i =>
    ((Nat.le_mul_of_pos_left (G i) (ha i)).trans
      (Nat.le_mul_of_pos_right _ (hS i))).trans (hle i)
  have hSN : ∀ i, S i ≤ N i := fun i => by
    have h1 : S i ≤ a i * G i * S i :=
      Nat.le_mul_of_pos_left (S i) (Nat.mul_pos (ha i) (hG i))
    exact h1.trans (hle i)
  exact recipeFactors_fast (cg := fun _ => true) (cs := fun _ => true)
    ha hG hS hGN hSN (fun i => by simpa [selNat] using hle i)

/-! ## Gate-code packaging (opcode convention of `StrokeFanWireSlim40.gateCode`) -/

/-- The recipe gate code of a physical input, in the
`StrokeFanWireSlim40.gateCode` feed convention
`(opcode, first index, second index, coeff)` with opcode `tally 4`:
selected `G`/`S` tallies as index fields, recipe tally as coefficient. -/
def recipeGate (q : RecipeFactorsInput) : StrokeFanWireSlim40.GateCode :=
  (tally 4, selG q, selS q, recipeTally q)

/-- **Priced gate control expansion**: under the same hypotheses as
`recipeFactors_fast`, the physical recipe input is taken at the
`AstraMint.Fast R N` rate to the gate code `recipeGate` — opcode `tally 4`
(constant), the two `Easy.ifst` selections, and the twice-`mul_fast` recipe
tally in the coefficient field. -/
theorem recipeGate_fast
    (ha : ∀ i, 0 < a i) (hG : ∀ i, 0 < G i) (hS : ∀ i, 0 < S i)
    (hGN : ∀ i, G i ≤ N i) (hSN : ∀ i, S i ≤ N i)
    (hprod : ∀ i, a i * selNat (cg i) (G i) * selNat (cs i) (S i) ≤ N i) :
    Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => recipeGate (cg i, tally (G i), cs i, tally (S i), tally (a i))) := by
  have hrec : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => tally (a i * selNat (cg i) (G i) * selNat (cs i) (S i))) :=
    recipeFactors_fast (R := R) ha hG hS hGN hSN hprod
  have inputFits := hrec.start
  have hconst : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun _ => tally 4) :=
    Fast.easy inputFits (Easy.const (tally 4))
  have hselG : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => selG (cg i, tally (G i), cs i, tally (S i), tally (a i))) :=
    Fast.easy inputFits selG_easy
  have hselS : Fast R N (fun i => (cg i, tally (G i), cs i, tally (S i), tally (a i)))
      (fun i => selS (cg i, tally (G i), cs i, tally (S i), tally (a i))) :=
    Fast.easy inputFits selS_easy
  exact (hconst.pair (hselG.pair (hselS.pair hrec))).eq (fun i => by
    cases hg : cg i <;> cases hs : cs i <;>
      simp [recipeGate, recipeTally, selG, selS, selNat, hg, hs, tally_length])

#print axioms selNat_pos
#print axioms selG_easy
#print axioms selS_easy
#print axioms selG_eq_tally
#print axioms selS_eq_tally
#print axioms recipeFactors_fast
#print axioms recipeFactors_fast_uncond
#print axioms recipeGate_fast

end
end AdaptiveTape.StrokeMinor.RecipeFactorsSlim42
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
