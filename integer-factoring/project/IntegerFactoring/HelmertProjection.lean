/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicLogs

namespace IntegerFactoring

def helmertSquare (k j : Nat) : Nat := k * (k + 1) * (j * j)

def helmertBisectStep (k bound : Nat) (q : Nat × Nat) : Nat × Nat :=
  let mid := (q.1 + q.2) / 2
  if helmertSquare k mid ≤ bound then (mid, q.2) else (q.1, mid)

def helmertBisect (k bound : Nat) : Nat → (Nat × Nat) → Nat × Nat
  | 0, q => q
  | n + 1, q => helmertBisect k bound n (helmertBisectStep k bound q)

theorem helmertBisect_foldl (k bound : Nat) (slots : List Bool) (q : Nat × Nat) :
    slots.foldl (fun s _ => helmertBisectStep k bound s) q = helmertBisect k bound slots.length q := by
  induction slots generalizing q with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem helmertBisect_magnitude (k bound n : Nat) (q : Nat × Nat) (B : Nat) (hl : q.1 ≤ B) (hu : q.2 ≤ B) :
    let out := helmertBisect k bound n q
    out.1 ≤ B ∧ out.2 ≤ B := by
  induction n generalizing q with
  | zero => exact ⟨hl, hu⟩
  | succ n ih =>
    have hm : (q.1 + q.2) / 2 ≤ B := by omega
    have hstep : (helmertBisectStep k bound q).1 ≤ B ∧ (helmertBisectStep k bound q).2 ≤ B := by
      unfold helmertBisectStep
      dsimp only
      split
      · exact ⟨hm, hu⟩
      · exact ⟨hl, hm⟩
    exact ih _ hstep.1 hstep.2

private theorem helmertBisect_bounds (k bound n : Nat) (q : Nat × Nat)
    (hl : helmertSquare k q.1 ≤ bound) (hu : bound < helmertSquare k q.2)
    (ho : q.1 < q.2) (hw : q.2 - q.1 ≤ 2 ^ n) :
    let out := helmertBisect k bound n q
    helmertSquare k out.1 ≤ bound ∧ bound < helmertSquare k out.2 ∧ out.2 = out.1 + 1 := by
  induction n generalizing q with
  | zero =>
    change helmertSquare k q.1 ≤ bound ∧ bound < helmertSquare k q.2 ∧ q.2 = q.1 + 1
    exact ⟨hl, hu, by simp at hw; omega⟩
  | succ n ih =>
    let mid := (q.1 + q.2) / 2
    have hmidlt : mid < q.2 := by dsimp only [mid]; omega
    simp only [helmertBisect, helmertBisectStep]
    split
    · rename_i h
      exact ih (mid, q.2) h hu hmidlt (by dsimp only [mid, Prod.fst, Prod.snd]; omega)
    · rename_i h
      have hmid : q.1 < mid := by
        have hle : q.1 ≤ mid := by dsimp only [mid]; omega
        by_cases he : q.1 = mid
        · have hf : helmertSquare k mid ≤ bound := (congrArg (helmertSquare k) he) ▸ hl
          exact (h hf).elim
        · omega
      exact ih (q.1, mid) hl (Nat.lt_of_not_ge h) hmid (by dsimp only [mid, Prod.fst, Prod.snd]; omega)

/-- The dyadic coefficient for the `k`th Helmert contrast, with `k` starting at one.
The comparison uses exact squares and avoids a floating-point square root. -/
def helmertWeight (k bits : Nat) : Nat :=
  let scale := 2 ^ bits
  (helmertBisect k (scale * scale) (bits + 1) (0, scale + 1)).1

theorem helmertWeight_spec (k bits : Nat) (hk : 0 < k) :
    let scale := 2 ^ bits
    let j := helmertWeight k bits
    helmertSquare k j ≤ scale * scale ∧ scale * scale < helmertSquare k (j + 1) := by
  let scale := (2 : Nat) ^ bits
  have hscale : 0 < scale := Nat.two_pow_pos _
  have hcoef : 1 ≤ k * (k + 1) := Nat.mul_pos hk (by omega)
  have hlarge : scale * scale < helmertSquare k (scale + 1) := by
    have hs : scale * scale < (scale + 1) * (scale + 1) := by
      rw [Nat.add_mul, Nat.mul_add]
      omega
    exact Nat.lt_of_lt_of_le hs (Nat.le_mul_of_pos_left _ hcoef)
  have hh := helmertBisect_bounds k (scale * scale) (bits + 1) (0, scale + 1)
    (by simp [helmertSquare]) hlarge (by dsimp only; omega) (by rw [Nat.pow_succ]; dsimp only; omega)
  dsimp only at hh ⊢
  exact ⟨hh.1, hh.2.2 ▸ hh.2.1⟩

theorem helmertWeight_pos (k bits : Nat) (hk : 0 < k)
    (h : helmertSquare k 1 ≤ (2 ^ bits) * (2 ^ bits)) : 0 < helmertWeight k bits := by
  have hw := (helmertWeight_spec k bits hk).2
  by_cases hz : helmertWeight k bits = 0
  · rw [hz, Nat.zero_add] at hw
    omega
  · omega

/-- The unnormalized coordinate is a prefix sum minus `k` times the next
coordinate. Prefix sums are shared by all rows. -/
def helmertContrastsFrom (k : Nat) (running : Int) : List Int → List Int
  | [] => []
  | x :: rest => (running - Int.ofNat k * x) :: helmertContrastsFrom (k + 1) (running + x) rest

def helmertContrasts : List Int → List Int
  | [] => []
  | first :: rest => helmertContrastsFrom 1 first rest

private theorem helmertContrastsFrom_length (k : Nat) (running : Int) (xs : List Int) :
    (helmertContrastsFrom k running xs).length = xs.length := by
  induction xs generalizing k running with
  | nil => rfl
  | cons x xs ih => simp [helmertContrastsFrom, ih]

theorem helmertContrasts_length (xs : List Int) : (helmertContrasts xs).length = xs.length - 1 := by
  cases xs with
  | nil => rfl
  | cons x xs => exact helmertContrastsFrom_length 1 x xs

private theorem helmertContrastsFrom_getElem? (xs : List Int) (k : Nat) (running : Int)
    (j : Nat) (hj : j < xs.length) :
    (helmertContrastsFrom k running xs)[j]? =
      some (running + (xs.take j).sum - Int.ofNat (k + j) * xs[j]) := by
  induction xs generalizing k running j with
  | nil => simp at hj
  | cons x xs ih =>
    cases j with
    | zero => simp [helmertContrastsFrom]
    | succ j =>
      have hj' : j < xs.length := by simpa using hj
      change (helmertContrastsFrom (k + 1) (running + x) xs)[j]? =
        some (running + (x :: xs.take j).sum - Int.ofNat (k + (j + 1)) * xs[j])
      rw [ih (k + 1) (running + x) j hj', List.sum_cons, Int.add_assoc,
        show k + 1 + j = k + (j + 1) by omega]

/-- Row index `j` weighs the first `j+1` logs against the next log. -/
theorem helmertContrasts_getElem? (xs : List Int) (j : Nat) (hj : j + 1 < xs.length) :
    (helmertContrasts xs)[j]? =
      some ((xs.take (j + 1)).sum - Int.ofNat (j + 1) * xs[j + 1]) := by
  cases xs with
  | nil => simp at hj
  | cons x xs =>
    have hj' : j < xs.length := by simpa using hj
    change (helmertContrastsFrom 1 x xs)[j]? =
      some ((x :: xs.take j).sum - Int.ofNat (j + 1) * xs[j])
    rw [helmertContrastsFrom_getElem? _ _ _ _ hj', List.sum_cons, Nat.add_comm 1 j]

private theorem helmertContrastsFrom_translate (xs : List Int) (k : Nat) (running shift : Int) :
    helmertContrastsFrom k (running + Int.ofNat k * shift) (xs.map fun x => x + shift) =
      helmertContrastsFrom k running xs := by
  induction xs generalizing k running with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, helmertContrastsFrom]
    have h₁ : running + Int.ofNat k * shift - Int.ofNat k * (x + shift) = running - Int.ofNat k * x := by
      rw [Int.mul_add]
      omega
    have h₂ : running + Int.ofNat k * shift + (x + shift) = running + x + Int.ofNat (k + 1) * shift := by
      rw [show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl, Int.add_mul, Int.one_mul]
      omega
    rw [h₁, h₂, ih]

theorem helmertContrasts_translate (xs : List Int) (shift : Int) :
    helmertContrasts (xs.map fun x => x + shift) = helmertContrasts xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simpa [helmertContrasts] using helmertContrastsFrom_translate xs 1 x shift

private theorem helmertContrastsFrom_zero_iff (xs : List Int) (k : Nat) (x : Int) (hk : 0 < k) :
    (∀ a ∈ helmertContrastsFrom k (Int.ofNat k * x) xs, a = 0) ↔ ∀ y ∈ xs, y = x := by
  induction xs generalizing k with
  | nil => simp [helmertContrastsFrom]
  | cons y rest ih =>
    have hp : Int.ofNat k ≠ 0 := by
      intro h
      have hzero : k = 0 := Int.ofNat.inj h
      omega
    have hzero : Int.ofNat k * x - Int.ofNat k * y = 0 ↔ y = x := by
      rw [← Int.mul_sub, Int.mul_eq_zero, or_iff_right hp, Int.sub_eq_zero]
      exact eq_comm
    simp only [helmertContrastsFrom, List.mem_cons, forall_eq_or_imp]
    constructor
    · intro h
      have he := hzero.mp h.1
      refine ⟨he, (ih (k + 1) (by omega)).mp ?_⟩
      have hsum : Int.ofNat (k + 1) * x = Int.ofNat k * x + y := by
        rw [show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl, Int.add_mul, Int.one_mul, he]
      rw [hsum]
      exact h.2
    · intro h
      have hsum : Int.ofNat k * x + y = Int.ofNat (k + 1) * x := by
        rw [show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl, Int.add_mul, Int.one_mul, h.1]
      rw [hsum]
      exact ⟨hzero.mpr h.1, (ih (k + 1) (by omega)).mpr h.2⟩

theorem helmertContrasts_zero_iff (x : Int) (xs : List Int) :
    (∀ a ∈ helmertContrasts (x :: xs), a = 0) ↔ ∀ y ∈ xs, y = x := by
  simpa [helmertContrasts] using helmertContrastsFrom_zero_iff xs 1 x (by decide)

def helmertWeightsFrom (k bits : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => helmertWeight k bits :: helmertWeightsFrom (k + 1) bits n

theorem helmertWeightsFrom_length (k bits n : Nat) : (helmertWeightsFrom k bits n).length = n := by
  induction n generalizing k with
  | zero => rfl
  | succ n ih => simp [helmertWeightsFrom, ih]

theorem helmertWeightsFrom_getElem? (k bits n j : Nat) (hj : j < n) :
    (helmertWeightsFrom k bits n)[j]? = some (helmertWeight (k + j) bits) := by
  induction n generalizing k j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => simp [helmertWeightsFrom]
    | succ j =>
      change (helmertWeightsFrom (k + 1) bits n)[j]? = some (helmertWeight (k + (j + 1)) bits)
      rw [ih (k + 1) j (by omega), show k + 1 + j = k + (j + 1) by omega]

def helmertProjectEntry (value : Int) (weight coefficientBits : Nat) : Int :=
  roundDyadic (value * Int.ofNat weight) (2 ^ coefficientBits) 0

/-- Weight and round each coordinate at the same scale as the input logarithms. -/
def projectHelmert (weights : List Nat) (cts : List Int) (coefficientBits : Nat) : List Int :=
  (helmertContrasts cts).zipWith (fun v weight => helmertProjectEntry v weight coefficientBits) weights

theorem projectHelmert_length (weights : List Nat) (cts : List Int) (coefficientBits : Nat)
    (hw : weights.length = cts.length - 1) : (projectHelmert weights cts coefficientBits).length = cts.length - 1 := by
  simp [projectHelmert, List.length_zipWith, helmertContrasts_length, hw]

theorem projectHelmert_getElem? (cts : List Int) (bits j : Nat) (hj : j + 1 < cts.length) :
    (projectHelmert (helmertWeightsFrom 1 bits (cts.length - 1)) cts bits)[j]? =
      some (helmertProjectEntry ((cts.take (j + 1)).sum - Int.ofNat (j + 1) * cts[j + 1])
        (helmertWeight (j + 1) bits) bits) := by
  rw [projectHelmert, List.getElem?_zipWith, helmertContrasts_getElem? _ _ hj,
    helmertWeightsFrom_getElem? _ _ _ _ (by omega), Nat.add_comm 1 j] <;> rfl

/-- The concatenated projection uses the same side and within-field index
as the two-field real matrix. -/
theorem projectHelmert_append_getElem? (left right : List Int) (bits row : Nat)
    (hr : row < 2 * (left.length - 1)) :
    let count := left.length - 1
    let wl := helmertWeightsFrom 1 bits count
    let wr := helmertWeightsFrom 1 bits (right.length - 1)
    let pl := projectHelmert wl left bits
    let pr := projectHelmert wr right bits
    (pl ++ pr)[row]? = (if decide (count ≤ row) then pr else pl)[row % count]? := by
  intro count wl wr pl pr
  have hlen : pl.length = count :=
    projectHelmert_length wl left bits (helmertWeightsFrom_length _ _ _)
  by_cases hleft : row < count
  · have hleft' : row < pl.length := hlen.symm ▸ hleft
    rw [List.getElem?_append_left hleft', Nat.mod_eq_of_lt hleft]
    simp [Nat.not_le_of_gt hleft]
  · have hright : count ≤ row := Nat.le_of_not_gt hleft
    have hright' : pl.length ≤ row := hlen.symm ▸ hright
    have hsub : row - count < count := by change row < 2 * count at hr; omega
    rw [List.getElem?_append_right hright', hlen, Nat.mod_eq_sub_mod hright, Nat.mod_eq_of_lt hsub]
    simp [hright]

theorem projectHelmert_translate (weights : List Nat) (cts : List Int) (coefficientBits : Nat) (shift : Int) :
    projectHelmert weights (cts.map fun x => x + shift) coefficientBits = projectHelmert weights cts coefficientBits := by
  simp only [projectHelmert, helmertContrasts_translate]

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
