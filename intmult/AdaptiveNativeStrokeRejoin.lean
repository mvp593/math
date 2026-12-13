/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintSpeed

/-! Generic stroke rejoin: for a list of length `n*l`, flattening the `n`
contiguous chunks of length `l` (drop/take slices) recovers the list, and
the rejoin is `Fast` by `Easy.flatten` given `Fits` of the list and of
`tally n`.  All parameters (`n`, `l`, the list, the index family) vary. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeRejoin
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication.Code

section Pure

variable {A : Type} {n l : ℕ} {x : List A}

/-- The `n` contiguous length-`l` chunks of `x`, in order. -/
def chunks (x : List A) (n l : ℕ) : List (List A) :=
  List.ofFn fun i : Fin n => (x.drop (i.val * l)).take l

theorem chunks_succ (x : List A) (n l : ℕ) :
    chunks x (n + 1) l =
      x.take l :: chunks (x.drop l) n l := by
  unfold chunks
  rw [List.ofFn_succ]
  congr 1
  · simp
  · congr 1
    funext ⟨i, hi⟩
    simp only [Fin.val_succ, List.drop_drop]
    congr 2
    ring

theorem flatten_chunks (hx : x.length = n * l) :
    (chunks x n l).flatten = x := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.zero_mul] at hx
    rw [List.length_eq_zero_iff] at hx
    simp [chunks, hx]
  | succ n ih =>
    have hlen : (x.drop l).length = n * l := by
      rw [List.length_drop, hx, Nat.succ_mul]; omega
    rw [chunks_succ, List.flatten_cons, ih hlen, List.take_append_drop]

theorem size_chunks_le [Codec A] (hx : x.length = n * l) :
    size (chunks x n l) ≤ size x + 2 * n + 2 := by
  induction n generalizing x with
  | zero =>
    simp only [Nat.zero_mul] at hx
    have : chunks x 0 l = [] := by simp [chunks]
    rw [this]
    simp [size_pos x]
  | succ n ih =>
    have hlen : (x.drop l).length = n * l := by
      rw [List.length_drop, hx, Nat.succ_mul]; omega
    have hsplit := size_append_right (x.take l) (x.drop l)
    rw [List.take_append_drop] at hsplit
    rw [chunks_succ, size_cons]
    have h := ih hlen
    omega

end Pure

section FastRejoin

variable {I A : Type} [Codec A] {R N n l : I → ℕ} {x : I → List A}

/-- The chunk family of a `Fits`-bounded list is again `Fits`-bounded:
partitioning adds only the `n` separators, no duplication of payload. -/
theorem fits_chunks (hx : Fits R N x)
    (hn : Fits R N (fun i => tally (n i)))
    (hlen : ∀ i, (x i).length = n i * l i) :
    Fits R N (fun i => chunks (x i) (n i) (l i)) := by
  have hn' : Cost R N (fun i => n i) :=
    hn.mono fun i => by rw [size_tally, tally_length]; omega
  have hcost : Cost R N (fun i => (size (x i) + 2 * n i) + 2) :=
    (hx.add (hn'.times 2)).add (Cost.const R N 2)
  exact hcost.mono fun i => size_chunks_le (hlen i)

/-- Inverse rejoin: flattening the chunks is `Fast` (via `Easy.flatten`)
and recovers `x` exactly. -/
theorem rejoin_fast (hx : Fits R N x)
    (hn : Fits R N (fun i => tally (n i)))
    (hlen : ∀ i, (x i).length = n i * l i) :
    Fast R N (fun i => chunks (x i) (n i) (l i)) x :=
  (Fast.easy (fits_chunks hx hn hlen) Easy.flatten).eq
    fun i => flatten_chunks (hlen i)

#print axioms flatten_chunks
#print axioms size_chunks_le
#print axioms fits_chunks
#print axioms rejoin_fast

end FastRejoin

end AdaptiveTape.NativeSite.AstraMint.StrokeRejoin
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
