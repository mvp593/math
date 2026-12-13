/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePriceStep
import AdaptiveNativePolyRange
import AdaptiveNativePolyMul
import OAI.Computability.IntegerMultiplication.Carry.Accum
import OAI.Computability.IntegerMultiplication.Carry.Shrink

/-!
# Uniform polynomial inverse in `ZMod p` by searching the range `p+1`

Per chapters 03 (§3: reductions mod `p` after every scalar operation,
§1/§4: finite loops over enumerations in runtime order) and 04 (§1:
trace by construction, finite loop concatenates visited indices) of
`intmult-handoff/completion-proof`, this file builds, uniformly for
every prime `p` (all parameters vary; nothing is hardcoded), the
polynomial compact control computing the field inverse of a residue
`a : ZMod p` from its tallies:

`invTally (tally p, tally a.val) = tally (a⁻¹).val`

for `[Fact p.Prime]`, including `a = 0`, where both sides are `[]`
(`(0 : ZMod p)⁻¹ = 0`).

Construction, using only checked `Poly` list/tally primitives
(`AdaptiveNativePolyRange.rangeT`, `AdaptiveNativePriceStep.mulTally`,
`modTally`, `addTally`, `Carry.trek`/`polyTrek`):

* candidates: `rangeT (tally p + tally 1) = [tally 0, …, tally p]`;
* hit test for a candidate `b`: `(a * b) % p = 1`, i.e. the tally
  `modTally (mulTally (a, b), p)` has length `1`
  (`Code.Iter.linked` against `[()]`);
* scan: `trek` with step `invStep`, which keeps the first hitting
  candidate and defaults to `[]` if none hits.  Since a hitting
  candidate has length `1`, it is never `[]`, so `[]` also serves as
  the "none found yet" state; the state is a single tally.

No downstream or WalshVisit imports. No `sorry`/`admit`/extra axioms.
-/

namespace AdaptiveTape.StrokeMinor.FieldInv28

open OAI.Computability.IntegerMultiplication.Code
open AdaptiveTape.NativePrice
open AdaptiveTape.NativePoly
open OAI.Computability.IntegerMultiplication.Carry

/-! ## The hit test `(a * b) % p = 1` on tallies -/

/-- Hit test on `(p, a, acc, b)` (only `p`, `a`, `b` are used):
the tally `(a * b) % p` has length exactly `1`. -/
def hitT (q : (Tally × Tally) × Tally × Tally) : Bool :=
  decide ((modTally (mulTally (q.1.2, q.2.2), q.1.1)).length =
    ([()] : List Unit).length)

@[fun_prop]
theorem hitT_poly : Poly hitT := by
  have hprod : Poly (fun q : (Tally × Tally) × Tally × Tally =>
      ((modTally (mulTally (q.1.2, q.2.2), q.1.1), ([()] : Tally)) : Tally × Tally)) := by fun_prop
  have h : Poly (fun p : Tally × Tally => decide (p.1.length = p.2.length)) := (Iter.linked (X := Unit) (Y := Unit)).poly
  have heq : hitT = fun q => decide
      (((modTally (mulTally (q.1.2, q.2.2), q.1.1), ([()] : Tally)) : Tally × Tally).1.length =
        ((modTally (mulTally (q.1.2, q.2.2), q.1.1), ([()] : Tally)) : Tally × Tally).2.length) := rfl
  rw [heq]
  exact hprod.compose h

/-- Exact hit test on tally inputs: `hitT ((tally pp, tally av), acc,
tally bv) = decide ((av * bv) % pp = 1)` for every accumulator. -/
theorem hitT_tally (pp av bv : ℕ) (acc : Tally) :
    hitT ((tally pp, tally av), acc, tally bv) =
      decide ((av * bv) % pp = 1) := by
  simp [hitT, mulTally_tally, modTally_tally, tally_length]

theorem hitT_tally_iff (pp av bv : ℕ) (acc : Tally) :
    hitT ((tally pp, tally av), acc, tally bv) = true ↔
      (av * bv) % pp = 1 := by
  rw [hitT_tally]; simp

/-- A hitting tally has length `1`, hence is nonempty. -/
theorem hitT_ne_nil {q : (Tally × Tally) × Tally × Tally}
    (h : hitT q = true) : q.2.2 ≠ [] := by
  intro hb
  -- `linked` says the product tally has length `[()].length = 1`;
  -- but the product is built from `q.2.2 = []`, so it has length `0 % _`.
  have hlen : (modTally (mulTally (q.1.2, q.2.2), q.1.1)).length = 1 := by
    have := congrArg (fun b : Bool => b = true) h
    simp only [hitT, decide_eq_true_eq] at this
    simpa using this
  rw [hb] at hlen
  have hmul : mulTally (q.1.2, ([] : Tally)) = [] := by
    apply tally_eq_of_length
    simp [mulTally, fill_eq]
  rw [hmul] at hlen
  have hmod : modTally (([] : Tally), q.1.1) = tally (0 % q.1.1.length) := by
    have h1 : ([] : Tally) = tally 0 := rfl
    rw [h1]
    have h2 : q.1.1 = tally q.1.1.length := tally_eq_len q.1.1
    rw [h2, modTally_tally]
    simp [tally_length]
  rw [hmod] at hlen
  simp at hlen

/-! ## The scan step and the inverse tally -/

/-- One scan step `invStep ((p, a), acc, b)`: keep a nonempty `acc`;
otherwise take `b` if it hits, else stay at `[]`. -/
def invStep (q : (Tally × Tally) × Tally × Tally) : Tally :=
  bif q.2.1.isEmpty then (bif hitT q then q.2.2 else []) else q.2.1

theorem invStep_poly : Poly invStep := by
  have hempty : Poly (fun q : (Tally × Tally) × Tally × Tally => q.2.1.isEmpty) :=
    (((Easy.fstCompose Easy.snd).compose (vacant Unit))).poly
  have hinner : Poly (fun q : (Tally × Tally) × Tally × Tally =>
      bif hitT q then q.2.2 else []) :=
    Poly.choose hitT_poly
      (show Poly (fun q : (Tally × Tally) × Tally × Tally => q.2.2) from by fun_prop)
      (show Poly (fun _ : (Tally × Tally) × Tally × Tally => ([] : Tally)) from by fun_prop)
  have hfst : Poly (fun q : (Tally × Tally) × Tally × Tally => q.2.1) := by fun_prop
  have h := Poly.choose hempty hinner hfst
  exact h

theorem invStep_size_le (ctrl : Tally × Tally) (acc b : Tally) :
    size (invStep (ctrl, acc, b)) ≤ size acc + 1 * (size ctrl + size b) := by
  have hpos : ∀ t : Tally, 1 ≤ size t := fun t => by rw [size_tally]; omega
  have hc : 1 ≤ size ctrl := by rw [size_prod]; have := hpos ctrl.1; have := hpos ctrl.2; omega
  have ha := hpos acc; have hb := hpos b
  unfold invStep
  by_cases h1 : acc.isEmpty = true
  · rw [h1]
    simp only [Bool.cond_true]
    by_cases h2 : hitT (ctrl, acc, b) = true
    · rw [h2]; simp only [Bool.cond_true]; omega
    · have h2' : hitT (ctrl, acc, b) = false := Bool.eq_false_iff.mpr (by simpa using h2)
      rw [h2']; simp only [Bool.cond_false, size_nil]
      omega
  · have h1' : acc.isEmpty = false := Bool.eq_false_iff.mpr (by simpa using h1)
    rw [h1']; simp only [Bool.cond_false]; omega

/-- `invTally (tally p, tally av)`: scan the candidates
`tally 0, …, tally p` for the first `b` with `(av * b) % p = 1`,
defaulting to `[]`. -/
def invTally (q : Tally × Tally) : Tally :=
  trek invStep (rangeT (addTally (q.1, [()])), q, ([] : Tally))

theorem invTally_poly : Poly invTally := by
  have hprep : Poly (fun q : Tally × Tally =>
      (rangeT (addTally (q.1, [()])), q, ([] : Tally))) := by fun_prop
  have htrek : Poly (trek invStep) :=
    polyTrek invStep invStep_poly 1 (fun ctrl acc b => invStep_size_le ctrl acc b)
  exact hprep.compose htrek

/-! ## Fold semantics of the scan -/

theorem fold_invStep_of_ne_nil (ctrl : Tally × Tally) (l : List Tally)
    {acc : Tally} (hacc : acc ≠ []) :
    l.foldl (fun x b => invStep (ctrl, x, b)) acc = acc := by
  induction l generalizing acc with
  | nil => rfl
  | cons b l ih =>
    have hempty : acc.isEmpty = false := by
      simp [List.isEmpty_iff, hacc]
    simp only [List.foldl_cons]
    have hstep : invStep (ctrl, acc, b) = acc := by
      unfold invStep; rw [hempty]; simp
    rw [hstep]; exact ih hacc

/-- Specification of one fold: the result is the initial state, or
`[]` (only from an empty initial state with no hit), or a hitting
member of the scanned list. -/
theorem fold_invStep_spec (ctrl : Tally × Tally) (l : List Tally) (acc : Tally) :
    (l.foldl (fun x b => invStep (ctrl, x, b)) acc = acc) ∨
    (l.foldl (fun x b => invStep (ctrl, x, b)) acc = [] ∧ acc = []) ∨
    (∃ b ∈ l, l.foldl (fun x b => invStep (ctrl, x, b)) acc = b ∧
      hitT (ctrl, [], b) = true) := by
  induction l generalizing acc with
  | nil => exact Or.inl rfl
  | cons b l ih =>
    simp only [List.foldl_cons]
    by_cases hacc : acc = []
    · subst hacc
      by_cases hhit : hitT (ctrl, [], b) = true
      · have hb : b ≠ [] := hitT_ne_nil hhit
        have hstep : invStep (ctrl, [], b) = b := by
          unfold invStep; rw [hhit]; simp
        rw [hstep, fold_invStep_of_ne_nil ctrl l hb]
        exact Or.inr (Or.inr ⟨b, List.mem_cons_self, rfl, hhit⟩)
      · have hhit' : hitT (ctrl, [], b) = false := Bool.eq_false_iff.mpr (by simpa using hhit)
        have hstep : invStep (ctrl, [], b) = [] := by
          unfold invStep; rw [hhit']; simp
        rw [hstep]
        rcases ih (acc := []) with h | ⟨h, _⟩ | ⟨c, hc, hfold, hcHit⟩
        · exact Or.inr (Or.inl ⟨h, rfl⟩)
        · exact Or.inr (Or.inl ⟨h, rfl⟩)
        · exact Or.inr (Or.inr ⟨c, List.mem_cons_of_mem b hc, hfold, hcHit⟩)
    · have hempty : acc.isEmpty = false := by simp [List.isEmpty_iff, hacc]
      have hstep : invStep (ctrl, acc, b) = acc := by
        unfold invStep; rw [hempty]; simp
      rw [hstep, fold_invStep_of_ne_nil ctrl l hacc]
      exact Or.inl rfl

/-- If some scanned candidate hits and the scan starts empty, the
result is nonempty. -/
theorem fold_invStep_ne_nil_of_exists (ctrl : Tally × Tally) (l : List Tally)
    (hex : ∃ b ∈ l, hitT (ctrl, [], b) = true) :
    l.foldl (fun x b => invStep (ctrl, x, b)) [] ≠ [] := by
  induction l with
  | nil => obtain ⟨b, hb, _⟩ := hex; simp at hb
  | cons b l ih =>
    simp only [List.foldl_cons]
    by_cases hhit : hitT (ctrl, [], b) = true
    · have hb : b ≠ [] := hitT_ne_nil hhit
      have hstep : invStep (ctrl, [], b) = b := by
        unfold invStep; rw [hhit]; simp
      rw [hstep, fold_invStep_of_ne_nil ctrl l hb]; exact hb
    · have hhit' : hitT (ctrl, [], b) = false := Bool.eq_false_iff.mpr (by simpa using hhit)
      have hstep : invStep (ctrl, [], b) = [] := by
        unfold invStep; rw [hhit']; simp
      rw [hstep]
      apply ih
      obtain ⟨c, hc, hcHit⟩ := hex
      rcases List.mem_cons.mp hc with rfl | hc'
      · exact absurd hcHit hhit
      · exact ⟨c, hc', hcHit⟩

/-! ## Exact semantics in `ZMod p` -/

variable {p : ℕ} [Fact p.Prime]

theorem invTally_candidates (pp : ℕ) :
    rangeT (addTally (tally pp, [()])) =
      List.ofFn (fun i : Fin (pp + 1) => tally i.val) := by
  have h1 : ([()] : Tally) = tally 1 := rfl
  rw [h1, addTally_tally, rangeT_tally]

theorem invTally_eq_trek (pp av : ℕ) :
    invTally (tally pp, tally av) =
      (rangeT (addTally (tally pp, [()]))).foldl
        (fun x b => invStep ((tally pp, tally av), x, b)) [] := by
  simp only [invTally, trek]

/-- **Main theorem**: for prime `p` and every `a : ZMod p` (including
`0`), `invTally (tally p, tally a.val) = tally (a⁻¹).val` — the search
over `rangeT (p+1)` is `Poly` and returns the exact field inverse,
defaulting to `[] = tally 0` at `a = 0`. -/
theorem invTally_zmod (a : ZMod p) :
    invTally (tally p, tally a.val) = tally (a⁻¹).val := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
  haveI : NeZero p := ⟨hp.ne'⟩
  set ctrl : Tally × Tally := (tally p, tally a.val) with hctrl
  set cand : List Tally := rangeT (addTally (tally p, [()])) with hcand
  have hfold : invTally (tally p, tally a.val) =
      cand.foldl (fun x b => invStep (ctrl, x, b)) [] := by
    simp only [invTally, trek, hctrl, hcand]
  have hcand_eq : cand = List.ofFn (fun i : Fin (p + 1) => tally i.val) :=
    invTally_candidates p
  have hmem : ∀ k : ℕ, k < p + 1 → tally k ∈ cand := by
    intro k hk; rw [hcand_eq]
    exact List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩
  have hmem_len : ∀ {t : Tally}, t ∈ cand → t.length ≤ p := by
    intro t ht
    rw [hcand_eq] at ht
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ht
    rw [← hi]; simp [tally_length, Nat.le_of_lt_succ i.isLt]
  have hhit_iff : ∀ k : ℕ, hitT (ctrl, [], tally k) = true ↔
      (a.val * k) % p = 1 := by
    intro k
    have h := hitT_tally_iff p a.val k ([] : Tally)
    exact h
  rcases eq_or_ne a 0 with rfl | ha
  · -- `a = 0`: no candidate hits (`0 * k % p = 0 ≠ 1`), result `[]`.
    have hspec := fold_invStep_spec ctrl cand []
    have hnohit : ¬ ∃ b ∈ cand, hitT (ctrl, [], b) = true := by
      rintro ⟨b, hb, hhit⟩
      have hlen_le := hmem_len hb
      have hb_eq : b = tally b.length := tally_eq_len b
      rw [hb_eq] at hhit
      rw [hhit_iff] at hhit
      simp only [ZMod.val_zero, Nat.zero_mul, Nat.zero_mod] at hhit; exact absurd hhit (by simp)
    rcases hspec with h | ⟨h, _⟩ | ⟨b, hb, _, hhit⟩
    · rw [hfold, h]; simp [tally]
    · rw [hfold, h]; simp [tally]
    · exact absurd ⟨b, hb, hhit⟩ hnohit
  · -- `a ≠ 0`: the inverse tally is a hitting candidate, the scan
    -- result is a hitting candidate, and the hit is unique below `p`.
    have hval_ne : a.val ≠ 0 := by
      intro hv
      apply ha
      have hcast : (a.val : ZMod p) = a := by rw [ZMod.natCast_val, ZMod.cast_id]
      rw [hv] at hcast; simpa using hcast.symm
    have hinv_lt : (a⁻¹).val < p := ZMod.val_lt a⁻¹
    have hprod_inv : (a.val * (a⁻¹).val) % p = 1 := by
      have hh : ((a.val * (a⁻¹).val : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
        push_cast
        rw [ZMod.natCast_val, ZMod.natCast_val, ZMod.cast_id, ZMod.cast_id]
        exact mul_inv_cancel₀ ha
      have hmod : a.val * (a⁻¹).val ≡ 1 [MOD p] :=
        (ZMod.natCast_eq_natCast_iff _ _ _).mp hh
      have := hmod
      unfold Nat.ModEq at this
      rwa [Nat.mod_eq_of_lt hp1] at this
    have hex : ∃ b ∈ cand, hitT (ctrl, [], b) = true :=
      ⟨tally (a⁻¹).val, hmem _ (Nat.lt_succ_of_lt hinv_lt),
        (hhit_iff _).mpr hprod_inv⟩
    have hne : cand.foldl (fun x b => invStep (ctrl, x, b)) [] ≠ [] :=
      fold_invStep_ne_nil_of_exists ctrl cand hex
    rcases fold_invStep_spec ctrl cand [] with h | ⟨h, _⟩ | ⟨b, hb, hfoldb, hhit⟩
    · exact absurd h hne
    · exact absurd h hne
    · -- `b` hits and `b.length ≤ p`; show `b.length = (a⁻¹).val`.
      have hb_eq : b = tally b.length := tally_eq_len b
      rw [hb_eq] at hhit
      rw [hhit_iff] at hhit
      have hb_len_le : b.length ≤ p := hmem_len hb
      have hb_len_lt : b.length < p := by
        rcases lt_or_eq_of_le hb_len_le with hlt | heq
        · exact hlt
        · exfalso
          rw [heq] at hhit
          simp [Nat.mul_mod_right] at hhit
      have hcast : (b.length : ZMod p) = (a⁻¹) := by
        have hh : ((a.val * b.length : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
          have hmod : a.val * b.length ≡ 1 [MOD p] := by
            unfold Nat.ModEq
            rw [hhit, Nat.mod_eq_of_lt hp1]
          exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
        push_cast at hh
        rw [ZMod.natCast_val, ZMod.cast_id] at hh
        have hh2 : (b.length : ZMod p) * a = 1 := by rw [mul_comm]; exact hh
        exact eq_inv_of_mul_eq_one_left hh2
      have hlen_eq : b.length = (a⁻¹).val := by
        have h1 : ((b.length : ℕ) : ZMod p) = (((a⁻¹).val : ℕ) : ZMod p) := by
          rw [hcast, ZMod.natCast_val, ZMod.cast_id]
        have := congrArg ZMod.val h1
        rwa [ZMod.val_cast_of_lt hb_len_lt, ZMod.val_cast_of_lt hinv_lt] at this
      rw [hfold, hfoldb, hb_eq, hlen_eq]

/-- Length form: the output length is exactly `(a⁻¹).val` (hence `< p`
for `p` positive), for every `a : ZMod p` including `0`. -/
theorem invTally_zmod_length (a : ZMod p) :
    (invTally (tally p, tally a.val)).length = (a⁻¹).val ∧
      (a⁻¹).val < p := by
  rw [invTally_zmod a, tally_length]
  exact ⟨rfl, ZMod.val_lt a⁻¹⟩

/-- Cast form: the output tally, read back in `ZMod p`, is `a⁻¹`. -/
theorem invTally_zmod_cast (a : ZMod p) :
    ((invTally (tally p, tally a.val)).length : ZMod p) = a⁻¹ := by
  rw [(invTally_zmod_length a).1]
  haveI : NeZero p := ⟨(Fact.out : p.Prime).pos.ne'⟩
  rw [ZMod.natCast_val, ZMod.cast_id]

#print axioms hitT_poly
#print axioms invStep_poly
#print axioms invTally_poly
#print axioms invTally_zmod
#print axioms invTally_zmod_length
#print axioms invTally_zmod_cast

end AdaptiveTape.StrokeMinor.FieldInv28
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
