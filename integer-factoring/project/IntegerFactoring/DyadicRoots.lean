/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Lean

namespace IntegerFactoring

def clearedHornerStep (x : Int) (d : Nat) (a : Int) (state : Int × Nat) : Int × Nat :=
  let den := d * state.2
  (a * Int.ofNat den + x * state.1, den)

/-- Evaluate a polynomial at `x/d` using an exact numerator and denominator.
The latter is `d` raised to the number of coefficients. -/
def clearedHorner (x : Int) (d : Nat) (coeffs : List Int) : Int × Nat :=
  coeffs.foldr (clearedHornerStep x d) (0, 1)

def clearedValue (x : Int) (d : Nat) (coeffs : List Int) : Int := (clearedHorner x d coeffs).1

theorem clearedHorner_den (x : Int) (d : Nat) (coeffs : List Int) :
    (clearedHorner x d coeffs).2 = d ^ coeffs.length := by
  induction coeffs with
  | nil => rfl
  | cons _ rest ih =>
    change d * (clearedHorner x d rest).2 = d ^ (rest.length + 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

theorem clearedValue_cons (x : Int) (d : Nat) (a : Int) (rest : List Int) :
    clearedValue x d (a :: rest) = a * Int.ofNat (d ^ (rest.length + 1)) + x * clearedValue x d rest := by
  change a * Int.ofNat (d * (clearedHorner x d rest).2) + x * clearedValue x d rest = _
  rw [clearedHorner_den, Nat.pow_succ, Nat.mul_comm d]

theorem clearedValue_scale (x : Int) (d k : Nat) (coeffs : List Int) :
    clearedValue (Int.ofNat k * x) (k * d) coeffs = Int.ofNat (k ^ coeffs.length) * clearedValue x d coeffs := by
  induction coeffs with
  | nil => simp [clearedValue, clearedHorner]
  | cons a rest ih =>
    have castMul (u v : Nat) : Int.ofNat (u * v) = Int.ofNat u * Int.ofNat v := Int.natCast_mul u v
    rw [clearedValue_cons, clearedValue_cons, ih, List.length_cons, Nat.mul_pow, castMul,
      Int.mul_add]
    have hk : Int.ofNat (k ^ (rest.length + 1)) = Int.ofNat (k ^ rest.length) * Int.ofNat k := by
      rw [Nat.pow_succ, castMul]
    rw [hk]
    ac_rfl

theorem clearedHorner_magnitude (x : Int) (d : Nat) (coeffs : List Int) (A X D : Nat)
    (hx : x.natAbs ≤ X) (hd : d ≤ D) (ha : ∀ a ∈ coeffs, a.natAbs ≤ A) :
    let C := A * D + X + D + 1
    let q := clearedHorner x d coeffs
    q.1.natAbs ≤ C ^ coeffs.length ∧ q.2 ≤ C ^ coeffs.length := by
  let C := A * D + X + D + 1
  induction coeffs with
  | nil => simp [clearedHorner]
  | cons c rest ih =>
    let q := clearedHorner x d rest
    let K := C ^ rest.length
    have hc := ha c (by simp)
    obtain ⟨hv, hp⟩ := ih (fun a hm => ha a (by simp [hm]))
    change q.1.natAbs ≤ K at hv
    change q.2 ≤ K at hp
    have hden : d * q.2 ≤ D * K := Nat.mul_le_mul hd hp
    have hl : (c * Int.ofNat (d * q.2)).natAbs ≤ A * (D * K) := by
      rw [Int.natAbs_mul, show (Int.ofNat (d * q.2)).natAbs = d * q.2 from Int.natAbs_natCast _]
      exact Nat.mul_le_mul hc hden
    have hr : (x * q.1).natAbs ≤ X * K := by
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul hx hv
    change (c * Int.ofNat (d * q.2) + x * q.1).natAbs ≤ C ^ (rest.length + 1) ∧
      d * q.2 ≤ C ^ (rest.length + 1)
    rw [Nat.pow_succ, Nat.mul_comm K]
    have h1 : A * (D * K) + X * K ≤ C * K := by
      rw [← Nat.mul_assoc, ← Nat.add_mul]
      exact Nat.mul_le_mul_right K (by dsimp only [C]; omega)
    have h2 : D * K ≤ C * K := Nat.mul_le_mul_right K
      (Nat.le_trans (Nat.le_add_left D (A * D + X)) (Nat.le_add_right _ 1))
    exact ⟨Nat.le_trans (Int.natAbs_add_le _ _) (Nat.le_trans (Nat.add_le_add hl hr) h1),
      Nat.le_trans hden h2⟩

theorem clearedHorner_bitBound (x : Int) (d : Nat) (coeffs : List Int) (b m : Nat)
    (hx : x.natAbs ≤ 2 ^ b) (hd : d ≤ 2 ^ b) (ha : ∀ a ∈ coeffs, a.natAbs ≤ 2 ^ b)
    (hm : coeffs.length ≤ m) :
    let q := clearedHorner x d coeffs
    q.1.natAbs < 2 ^ ((b + b + 2) * m + 1) ∧ q.2 < 2 ^ ((b + b + 2) * m + 1) := by
  let M := (2 : Nat) ^ b
  let C := M * M + M + M + 1
  have hpos : 1 ≤ M := Nat.two_pow_pos b
  have hmul : M ≤ M * M := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left M hpos
  have hc : C ≤ (2 : Nat) ^ (b + b + 2) := by
    rw [Nat.pow_add, Nat.pow_add]
    change C ≤ M * M * 4
    dsimp only [C]
    omega
  obtain ⟨hv, hp⟩ := clearedHorner_magnitude x d coeffs M M M hx hd ha
  have hpow : C ^ coeffs.length < (2 : Nat) ^ ((b + b + 2) * m + 1) := by
    calc
      _ ≤ ((2 : Nat) ^ (b + b + 2)) ^ coeffs.length := Nat.pow_le_pow_left hc _
      _ ≤ ((2 : Nat) ^ (b + b + 2)) ^ m := Nat.pow_le_pow_right (Nat.two_pow_pos _) hm
      _ < _ := by
        rw [← Nat.pow_mul, Nat.pow_succ]
        have h := Nat.two_pow_pos ((b + b + 2) * m)
        omega
  exact ⟨Nat.lt_of_le_of_lt hv hpow, Nat.lt_of_le_of_lt hp hpow⟩

private theorem clearedValue_double (x : Int) (d : Nat) (coeffs : List Int) :
    clearedValue (2 * x) (2 * d) coeffs = Int.ofNat (2 ^ coeffs.length) * clearedValue x d coeffs :=
  clearedValue_scale x d 2 coeffs

abbrev DyadicBracket := Int × Int × Nat

/-- Encode the scaled template center plus and minus the normalized
radius 2^(-radiusBits) with one positive denominator. -/
def candidateInitialBracket (degree width : Nat) (second : Bool) (j radiusBits : Nat) : DyadicBracket :=
  let scale := 4 * degree
  let denom := 2 ^ radiusBits
  let center := (2 * j + if second then 2 else 1) * denom
  let w := Int.ofNat width
  let c := Int.ofNat center
  let s := Int.ofNat scale
  (w * (c - s), w * (c + s), scale * denom)

def candidateInitialBrackets (degree width : Nat) (second : Bool) (radiusBits : Nat) : List DyadicBracket :=
  (List.range degree).map (fun j => candidateInitialBracket degree width second j radiusBits)

@[simp] theorem candidateInitialBrackets_length (degree width : Nat) (second : Bool) (radiusBits : Nat) :
    (candidateInitialBrackets degree width second radiusBits).length = degree := by
  simp [candidateInitialBrackets]

def oppositeSigns (a b : Int) : Prop := (a < 0 ∧ 0 < b) ∨ (0 < a ∧ b < 0)

instance (a b : Int) : Decidable (oppositeSigns a b) := by unfold oppositeSigns; infer_instance

def validBracket (coeffs : List Int) (q : DyadicBracket) : Prop :=
  let (left, right, den) := q
  0 < den ∧ left ≤ right ∧
    (left = right ∧ clearedValue left den coeffs = 0 ∨
      oppositeSigns (clearedValue left den coeffs) (clearedValue right den coeffs))

/-- Accept an ordered sign-changing interval and collapse exact endpoint roots. -/
def checkRootBracket (coeffs : List Int) (q : DyadicBracket) : Option DyadicBracket :=
  let (left, right, den) := q
  if den = 0 ∨ right < left then none
  else if clearedValue left den coeffs = 0 then some (left, left, den)
  else if clearedValue right den coeffs = 0 then some (right, right, den)
  else if oppositeSigns (clearedValue left den coeffs) (clearedValue right den coeffs) then some q
  else none

theorem checkRootBracket_spec {coeffs : List Int} {q out : DyadicBracket}
    (h : checkRootBracket coeffs q = some out) :
    validBracket coeffs out ∧ out.2.2 = q.2.2 ∧ out.2.1 - out.1 ≤ q.2.1 - q.1 := by
  obtain ⟨left, right, den⟩ := q
  unfold checkRootBracket at h
  dsimp only at h
  split at h
  · cases h
  · rename_i hbad
    have hd : 0 < den := by omega
    have horder : left ≤ right := by omega
    split at h
    · rename_i hz
      cases h
      exact ⟨⟨hd, Int.le_refl _, Or.inl ⟨rfl, hz⟩⟩, rfl, by dsimp only; omega⟩
    · split at h
      · rename_i hz
        cases h
        exact ⟨⟨hd, Int.le_refl _, Or.inl ⟨rfl, hz⟩⟩, rfl, by dsimp only; omega⟩
      · split at h
        · rename_i hs
          cases h
          exact ⟨⟨hd, horder, Or.inr hs⟩, rfl, Int.le_refl _⟩
        · cases h

theorem checkRootBracket_of_valid {coeffs : List Int} {q : DyadicBracket} (h : validBracket coeffs q) :
    checkRootBracket coeffs q = some q := by
  obtain ⟨left, right, den⟩ := q
  obtain ⟨hden, horder, hs⟩ := h
  change 0 < den at hden
  change left ≤ right at horder
  change (left = right ∧ clearedValue left den coeffs = 0) ∨
    oppositeSigns (clearedValue left den coeffs) (clearedValue right den coeffs) at hs
  have hgood : ¬(den = 0 ∨ right < left) := by omega
  rcases hs with ⟨rfl, hz⟩ | hs
  · simp [checkRootBracket, Nat.ne_of_gt hden, hz]
  · have hn : clearedValue left den coeffs ≠ 0 ∧ clearedValue right den coeffs ≠ 0 := by
      rcases hs with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;> omega
    simp [checkRootBracket, hgood, hn.1, hn.2, hs]

/-- One bisection with a shared denominator. Keeping the denominator explicit
also lets exact roots pass through the same fixed-length scan. -/
def bisectBracket (coeffs : List Int) (q : DyadicBracket) : DyadicBracket :=
  let (left, right, den) := q
  let mid := left + right
  let midValue := clearedValue mid (2 * den) coeffs
  if midValue = 0 then (mid, mid, 2 * den)
  else if oppositeSigns (clearedValue left den coeffs) midValue then (2 * left, mid, 2 * den)
  else (mid, 2 * right, 2 * den)

theorem bisectBracket_den (coeffs : List Int) (q : DyadicBracket) :
    (bisectBracket coeffs q).2.2 = 2 * q.2.2 := by
  obtain ⟨left, right, den⟩ := q
  unfold bisectBracket
  dsimp only
  split
  · rfl
  · split <;> rfl

theorem bisectBracket_bounds (coeffs : List Int) (q : DyadicBracket) (h : q.1 ≤ q.2.1) :
    let out := bisectBracket coeffs q
    out.2.2 = 2 * q.2.2 ∧ 2 * q.1 ≤ out.1 ∧ out.1 ≤ out.2.1 ∧
      out.2.1 ≤ 2 * q.2.1 ∧ out.2.1 - out.1 ≤ q.2.1 - q.1 := by
  obtain ⟨left, right, den⟩ := q
  unfold bisectBracket
  dsimp only at h ⊢
  split
  · dsimp only; omega
  · split <;> (dsimp only; omega)

private theorem oppositeSigns_mul_left {a b k : Int} (h : oppositeSigns a b) (hk : 0 < k) :
    oppositeSigns (k * a) b := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨Int.mul_neg_of_pos_of_neg hk ha, hb⟩
  · exact Or.inr ⟨Int.mul_pos hk ha, hb⟩

private theorem oppositeSigns_mul_right {a b k : Int} (h : oppositeSigns a b) (hk : 0 < k) :
    oppositeSigns a (k * b) := by
  rcases h with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · exact Or.inl ⟨ha, Int.mul_pos hk hb⟩
  · exact Or.inr ⟨ha, Int.mul_neg_of_pos_of_neg hk hb⟩

private theorem oppositeSigns_other {a b mid : Int} (h : oppositeSigns a b)
    (hz : mid ≠ 0) (hl : ¬oppositeSigns a mid) : oppositeSigns mid b := by
  unfold oppositeSigns at h hl ⊢
  omega

theorem bisectBracket_valid (coeffs : List Int) (q : DyadicBracket) (h : validBracket coeffs q) :
    validBracket coeffs (bisectBracket coeffs q) := by
  obtain ⟨left, right, den⟩ := q
  obtain ⟨hd, ho, hs⟩ := h
  change left ≤ right at ho
  have hd' : 0 < 2 * den := Nat.mul_pos (by decide) hd
  have hk : (0 : Int) < Int.ofNat (2 ^ coeffs.length) := by
    change (0 : Int) < ((2 ^ coeffs.length : Nat) : Int)
    have hp := Nat.two_pow_pos coeffs.length
    omega
  rcases hs with ⟨he, hz⟩ | hs
  · change left = right at he
    subst right
    change clearedValue left den coeffs = 0 at hz
    have hm : clearedValue (left + left) (2 * den) coeffs = 0 := by
      rw [show left + left = 2 * left by omega, clearedValue_double, hz, Int.mul_zero]
    exact by
      simp only [bisectBracket, hm, if_true]
      exact ⟨hd', Int.le_refl _, Or.inl ⟨rfl, hm⟩⟩
  · change oppositeSigns (clearedValue left den coeffs) (clearedValue right den coeffs) at hs
    unfold bisectBracket
    dsimp only
    split
    · rename_i hz
      exact ⟨hd', Int.le_refl _, Or.inl ⟨rfl, hz⟩⟩
    · rename_i hn
      split
      · rename_i hl
        refine ⟨hd', by omega, Or.inr ?_⟩
        change oppositeSigns (clearedValue (2 * left) (2 * den) coeffs)
          (clearedValue (left + right) (2 * den) coeffs)
        rw [clearedValue_double]
        exact oppositeSigns_mul_left hl hk
      · rename_i hl
        refine ⟨hd', by omega, Or.inr ?_⟩
        change oppositeSigns (clearedValue (left + right) (2 * den) coeffs)
          (clearedValue (2 * right) (2 * den) coeffs)
        rw [clearedValue_double]
        exact oppositeSigns_mul_right (oppositeSigns_other hs hn hl) hk

theorem bisectBracket_abs (coeffs : List Int) (q : DyadicBracket) (B : Nat)
    (hl : q.1.natAbs ≤ B) (hr : q.2.1.natAbs ≤ B) :
    let out := bisectBracket coeffs q
    out.1.natAbs ≤ 2 * B ∧ out.2.1.natAbs ≤ 2 * B := by
  obtain ⟨left, right, den⟩ := q
  have hm : (left + right).natAbs ≤ 2 * B := by
    have hh := Int.natAbs_add_le left right
    dsimp only at hl hr
    omega
  have hleft : (2 * left).natAbs ≤ 2 * B := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left 2 hl
  have hright : (2 * right).natAbs ≤ 2 * B := by
    rw [Int.natAbs_mul]
    exact Nat.mul_le_mul_left 2 hr
  unfold bisectBracket
  dsimp only
  split
  · exact ⟨hm, hm⟩
  · split
    · exact ⟨hleft, hm⟩
    · exact ⟨hm, hright⟩

def refineDyadicBracket (coeffs : List Int) (slots : List Bool) (q : DyadicBracket) : DyadicBracket :=
  slots.foldl (fun bracket _ => bisectBracket coeffs bracket) q

theorem refineDyadicBracket_den (coeffs : List Int) (slots : List Bool) (q : DyadicBracket) :
    (refineDyadicBracket coeffs slots q).2.2 = 2 ^ slots.length * q.2.2 := by
  induction slots generalizing q with
  | nil => simp [refineDyadicBracket]
  | cons _ rest ih =>
    change (refineDyadicBracket coeffs rest (bisectBracket coeffs q)).2.2 = 2 ^ (rest.length + 1) * q.2.2
    rw [ih, bisectBracket_den, Nat.pow_succ, Nat.mul_assoc]

theorem refineDyadicBracket_spec (coeffs : List Int) (slots : List Bool) (q : DyadicBracket)
    (hq : validBracket coeffs q) :
    let out := refineDyadicBracket coeffs slots q
    validBracket coeffs out ∧ out.2.2 = 2 ^ slots.length * q.2.2 ∧
      out.2.1 - out.1 ≤ q.2.1 - q.1 := by
  induction slots generalizing q with
  | nil => simp [refineDyadicBracket, hq]
  | cons bit rest ih =>
    let next := bisectBracket coeffs q
    let out := refineDyadicBracket coeffs rest next
    obtain ⟨hout, _, hw⟩ := ih next (bisectBracket_valid coeffs q hq)
    have hnext := bisectBracket_bounds coeffs q (by cases q; exact hq.2.1)
    change validBracket coeffs out ∧ out.2.2 = 2 ^ (rest.length + 1) * q.2.2 ∧
      out.2.1 - out.1 ≤ q.2.1 - q.1
    exact ⟨hout, refineDyadicBracket_den coeffs (bit :: rest) q, Int.le_trans hw hnext.2.2.2.2⟩

/-- After rescaling by the denominator growth, the new endpoints lie
inside the original endpoints. -/
theorem refineDyadicBracket_endpoints (coeffs : List Int) (slots : List Bool) (q : DyadicBracket)
    (hq : validBracket coeffs q) :
    let out := refineDyadicBracket coeffs slots q
    Int.ofNat (2 ^ slots.length) * q.1 ≤ out.1 ∧
      out.2.1 ≤ Int.ofNat (2 ^ slots.length) * q.2.1 := by
  induction slots generalizing q with
  | nil => simp [refineDyadicBracket]
  | cons _ rest ih =>
    let next := bisectBracket coeffs q
    let out := refineDyadicBracket coeffs rest next
    obtain ⟨hlo, hhi⟩ := ih next (bisectBracket_valid coeffs q hq)
    have hnext := bisectBracket_bounds coeffs q (by cases q; exact hq.2.1)
    let scale := Int.ofNat (2 ^ rest.length)
    have hscale (x : Int) : Int.ofNat (2 ^ (rest.length + 1)) * x = scale * (2 * x) := by
      rw [Nat.pow_succ]
      change (scale * 2) * x = scale * (2 * x)
      exact Int.mul_assoc _ _ _
    change Int.ofNat (2 ^ (rest.length + 1)) * q.1 ≤ out.1 ∧
      out.2.1 ≤ Int.ofNat (2 ^ (rest.length + 1)) * q.2.1
    rw [hscale q.1, hscale q.2.1]
    have hs : 0 ≤ scale := Int.natCast_nonneg _
    exact ⟨Int.le_trans (Int.mul_le_mul_of_nonneg_left hnext.2.1 hs) hlo,
      Int.le_trans hhi (Int.mul_le_mul_of_nonneg_left hnext.2.2.2.1 hs)⟩

theorem refineDyadicBracket_abs (coeffs : List Int) (slots : List Bool) (q : DyadicBracket) (B : Nat)
    (hl : q.1.natAbs ≤ B) (hr : q.2.1.natAbs ≤ B) :
    let out := refineDyadicBracket coeffs slots q
    out.1.natAbs ≤ 2 ^ slots.length * B ∧ out.2.1.natAbs ≤ 2 ^ slots.length * B := by
  induction slots generalizing q B with
  | nil => simpa [refineDyadicBracket] using And.intro hl hr
  | cons _ rest ih =>
    let next := bisectBracket coeffs q
    let out := refineDyadicBracket coeffs rest next
    obtain ⟨hnextl, hnextr⟩ := bisectBracket_abs coeffs q B hl hr
    change out.1.natAbs ≤ 2 ^ (rest.length + 1) * B ∧ out.2.1.natAbs ≤ 2 ^ (rest.length + 1) * B
    rw [Nat.pow_succ, Nat.mul_assoc]
    exact ih next (2 * B) hnextl hnextr

def refineRootBracket (coeffs : List Int) (slots : List Bool) (q : DyadicBracket) : Option DyadicBracket :=
  (checkRootBracket coeffs q).map (refineDyadicBracket coeffs slots)

theorem refineRootBracket_of_valid {coeffs : List Int} (slots : List Bool) {q : DyadicBracket}
    (h : validBracket coeffs q) :
    refineRootBracket coeffs slots q = some (refineDyadicBracket coeffs slots q) := by
  simp [refineRootBracket, checkRootBracket_of_valid h]

theorem refineRootBracket_spec {coeffs : List Int} {slots : List Bool} {q out : DyadicBracket}
    (h : refineRootBracket coeffs slots q = some out) :
    validBracket coeffs out ∧ out.2.2 = 2 ^ slots.length * q.2.2 ∧ out.2.1 - out.1 ≤ q.2.1 - q.1 := by
  cases hcheck : checkRootBracket coeffs q with
  | none => simp [refineRootBracket, hcheck] at h
  | some initial =>
    obtain ⟨hvalid, hden, hwidth⟩ := checkRootBracket_spec hcheck
    have he : refineDyadicBracket coeffs slots initial = out := by simpa [refineRootBracket, hcheck] using h
    subst out
    obtain ⟨hv, hd, hw⟩ := refineDyadicBracket_spec coeffs slots initial hvalid
    exact ⟨hv, hd.trans (congrArg (fun d => 2 ^ slots.length * d) hden), Int.le_trans hw hwidth⟩

/-- Distance from an integer mark to the midpoint of a refined bracket. -/
def markRootDistance (x : Int) (q : DyadicBracket) : Nat × Nat :=
  let d := 2 * q.2.2
  ((x * Int.ofNat d - (q.1 + q.2.1)).natAbs, d)

theorem markRootDistance_num_bound (x : Int) (q : DyadicBracket) :
    (markRootDistance x q).1 ≤ x.natAbs * (2 * q.2.2) + q.1.natAbs + q.2.1.natAbs := by
  unfold markRootDistance
  dsimp only
  have h := Int.natAbs_sub_le (x * Int.ofNat (2 * q.2.2)) (q.1 + q.2.1)
  rw [Int.natAbs_mul, show (Int.ofNat (2 * q.2.2)).natAbs = 2 * q.2.2 from Int.natAbs_natCast _] at h
  have hsum := Int.natAbs_add_le q.1 q.2.1
  omega

theorem markRootDistance_pos (x : Int) (q : DyadicBracket) (hd : 0 < q.2.2)
    (hx : x * Int.ofNat (2 * q.2.2) ≠ q.1 + q.2.1) :
    0 < (markRootDistance x q).1 ∧ 0 < (markRootDistance x q).2 := by
  unfold markRootDistance
  exact ⟨Int.natAbs_pos.mpr (fun h => hx (Int.sub_eq_zero.mp h)), Nat.mul_pos (by decide) hd⟩

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
