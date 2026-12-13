/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolveUniform
import OAI.Computability.IntegerMultiplication.Carry.Small

/-! # Bounded sizes for one generated `AstraSolve.Setup` and one extension word

For `hm : 2 ≤ m` and a prime `p ≤ m + 2`, let `u : AstraSolve.Setup p m`.
The generated header in `u.generated` is the tape-minted candidate header:
its first word is literally `Carry.born p` (not merely a word of value `p`,
whose length would be unbounded), its width is `Nat.clog p (rows m)`, and
its third component is the tally `p ^ width - 2`, hence of size polynomial
in `rows m`.  A single canonical extension word (`digits` or
`Presentation.encode`) has full width and size `O((log m)^3)`: only
polylogarithmic overhead per check word. -/

namespace AdaptiveTape.NativeFourier.Batch

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.AstraSolve AdaptiveTape.NativeGood

variable {p m : ℕ} [Fact p.Prime]

/-- `Nat.clog 2 p ≤ Nat.clog 2 m + 2` when `p ≤ m + 2` (for `2 ≤ m`). -/
theorem clog_two_prime_le (hm : 2 ≤ m) (hp : p ≤ m + 2) :
    Nat.clog 2 p ≤ Nat.clog 2 m + 2 := by
  rw [Nat.clog_le_iff_le_pow (by norm_num)]
  calc p ≤ m + 2 := hp
    _ ≤ 2 ^ Nat.clog 2 m + 2 :=
      Nat.add_le_add_right (Nat.le_pow_clog (by norm_num) m) 2
    _ ≤ 2 ^ (Nat.clog 2 m + 2) := by
      rw [pow_add]
      have h1 : (0 : ℕ) < 2 ^ Nat.clog 2 m := pow_pos (by norm_num) _
      simp only [pow_two]
      omega

/-- The canonical binary word of any `v ≤ p` has length `≤ clog 2 m + 3`.
This uses that the word is `Carry.born v` (`Carry.depth`); the value bound
alone would not bound the length. -/
theorem born_length_le_clog (hm : 2 ≤ m) (hp : p ≤ m + 2) {v : ℕ} (hv : v ≤ p) :
    (Carry.born v).length ≤ Nat.clog 2 m + 3 := by
  refine (Carry.depth v).trans ?_
  have h1 : Nat.clog 2 v ≤ Nat.clog 2 p := Nat.clog_mono_right 2 hv
  have h2 := clog_two_prime_le (p := p) hm hp
  omega

/-- Width of the generated presentation: `width P.d = clog p (rows m) ≤ 6 (clog 2 m)^2`. -/
theorem setup_width_le (hm : 2 ≤ m) (u : Setup p m) :
    width u.P.d ≤ 6 * (Nat.clog 2 m) ^ 2 := by
  have hprime := (Fact.out : p.Prime)
  have heq : Nat.clog 2 (rows m) = Nat.clog 2 m * (6 * Nat.clog 2 m) :=
    Nat.clog_pow 2 _ (by norm_num)
  calc width u.P.d = Nat.clog p (rows m) := u.degree
    _ ≤ Nat.clog 2 (rows m) := Nat.clog_anti_left (by norm_num) hprime.two_le
    _ = 6 * (Nat.clog 2 m) ^ 2 := by rw [heq]; ring

/-- The generated header itself is a minted candidate: replaying the head of
the successful list (as in `search_correct`) identifies `P.d`, via
`u.generated`, with `candidate p n j` for some tuple index `j`. -/
theorem setup_d_eq_candidate (hm : 2 ≤ m) (u : Setup p m) :
    ∃ j : Fin (p ^ Nat.clog p (rows m)),
      u.P.d = candidate p (Nat.clog p (rows m)) j.val := by
  have hprime := (Fact.out : p.Prime)
  set n := Nat.clog p (rows m) with hn_def
  have hr2 : 2 ≤ rows m := rows_ge_two hm
  have hn : 0 < n := Nat.clog_pos hprime.one_lt hr2
  have hc : Nat.card (Extension p m) = p ^ n := galoisField_card hr2
  have hf : Module.finrank (ZMod p) (Extension p m) = n :=
    GaloisField.finrank p hn.ne'
  obtain ⟨i, hi⟩ := accepted_exists (Extension p m) hn hc hf
  have hmem : candidate p n i.val ∈ successful (allArgs p n) :=
    (successful_iff p n _).mpr ⟨i, rfl, hi⟩
  have hhead : (successful (allArgs p n)).headD default ∈ successful (allArgs p n) := by
    cases hs : successful (allArgs p n) with
    | nil => rw [hs] at hmem; simp at hmem
    | cons a t => simp [hs]
  obtain ⟨j, hj, -⟩ := (successful_iff p n _).mp hhead
  refine ⟨j, ?_⟩
  have hmint := u.generated
  rw [mint, dimensions_eq hprime.one_lt (rows m)] at hmint
  have hd : u.P.d = search (tally p, tally n, tally (p ^ n)) := by
    have h := congrArg Prod.fst hmint
    simpa using h.symm
  rw [hd, search]
  have hnodes : nodes ((tally p, tally n), tally (p ^ n)) = List.ofFn (tuples p n) := by
    rw [nodes_eq]; rfl
  rw [hnodes]
  exact hj

/-- The prime word of the generated header is literally `Carry.born p`
(from `mint`/`generated` and the candidate form), so its length is
`≤ clog 2 m + 3`.  This is not deduced from `Valid.modulus` alone. -/
theorem setup_primeWord_eq_born (hm : 2 ≤ m) (u : Setup p m) :
    u.P.d.1 = Carry.born p := by
  obtain ⟨j, hj⟩ := setup_d_eq_candidate hm u
  rw [hj]; rfl

theorem setup_primeWord_length_le (hm : 2 ≤ m) (hp : p ≤ m + 2) (u : Setup p m) :
    u.P.d.1.length ≤ Nat.clog 2 m + 3 := by
  rw [setup_primeWord_eq_born hm u]
  exact born_length_le_clog hm hp le_rfl

/-- Size of a list of words each of length `≤ clog 2 m + 3`. -/
theorem born_list_size_le (hm : 2 ≤ m) (hp : p ≤ m + 2)
    (xs : List Word) (n : ℕ) (hl : xs.length = n)
    (h : ∀ w ∈ xs, w.length ≤ Nat.clog 2 m + 3) :
    size xs ≤ n * (2 * (Nat.clog 2 m + 3) + 2) + 1 := by
  refine (size_list_le xs (2 * (Nat.clog 2 m + 3) + 1) ?_).trans ?_
  · intro i hi
    rw [size_word]
    have := h xs[i] (List.getElem_mem hi)
    omega
  · rw [hl]

/-- Each canonical extension word `digits p n a` of width
`n ≤ 6 (clog 2 m)^2` has size `≤ 25 (clog 2 m + 2)^3`: polylog overhead. -/
theorem size_digits_le_clog_cube (hm : 2 ≤ m) (hp : p ≤ m + 2) (hp0 : 0 < p)
    {n a : ℕ} (hn : n ≤ 6 * (Nat.clog 2 m) ^ 2) :
    size (digits p n a) ≤ 25 * (Nat.clog 2 m + 2) ^ 3 := by
  set t := Nat.clog 2 m with ht
  have hdig : size (digits p n a) ≤ n * (2 * (t + 3) + 2) + 1 := by
    refine born_list_size_le hm hp _ n List.length_ofFn ?_
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    show (Carry.born (a / p ^ i.val % p)).length ≤ _
    exact born_length_le_clog hm hp (Nat.mod_lt _ hp0).le
  refine hdig.trans ?_
  have hn2 : n ≤ 6 * (t + 2) ^ 2 :=
    hn.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
  have hle : n * (2 * (t + 3) + 2) + 1 ≤ (6 * (t + 2) ^ 2) * (4 * (t + 2)) + 1 := by
    refine Nat.add_le_add_right (Nat.mul_le_mul hn2 ?_) 1
    omega
  refine hle.trans ?_
  have h1 : (1 : ℕ) ≤ (t + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  have heq : (6 * (t + 2) ^ 2) * (4 * (t + 2)) = 24 * (t + 2) ^ 3 := by ring
  omega

/-- Header size: polynomial in `rows m` (the tally component `p^width - 2`
dominates, and `p^width ≤ p * rows m`). -/
theorem setup_header_size_le (hm : 2 ≤ m) (hp : p ≤ m + 2) (u : Setup p m) :
    size u.P.d ≤ 100 * (rows m + 1) ^ 3 := by
  have hprime := (Fact.out : p.Prime)
  set n := Nat.clog p (rows m) with hn_def
  have hex : ∃ j : Fin (p ^ n), u.P.d = candidate p n j.val := setup_d_eq_candidate hm u
  obtain ⟨j, hj⟩ := hex
  set t := Nat.clog 2 m with ht
  set s := rows m + 1 with hs
  have hr2 : 2 ≤ rows m := rows_ge_two hm
  have hts : t ≤ s := by
    have ht1 : t ≤ m := by
      rw [ht, Nat.clog_le_iff_le_pow (by norm_num)]
      exact (Nat.lt_two_pow_self).le
    have ht2 : m ≤ rows m := arity_rows hm
    omega
  have hs1 : 1 ≤ s := by omega
  have hs3 : s ≤ s ^ 3 := Nat.le_self_pow (by norm_num) s
  have h13 : (1 : ℕ) ≤ s ^ 3 := Nat.one_le_pow 3 _ hs1
  have hw : n ≤ 6 * t ^ 2 := by
    rw [hn_def]
    have := setup_width_le hm u
    rwa [u.degree] at this
  -- prime word component
  have hborn : (Carry.born p).length ≤ t + 3 := born_length_le_clog hm hp le_rfl
  have hcomp1 : size (Carry.born p) ≤ 9 * s ^ 3 := by
    rw [size_word]; omega
  -- coefficient word component `digits p n j`
  have hp0 : 0 < p := hprime.pos
  have hdig : size (digits p n j.val) ≤ 61 * s ^ 3 := by
    have h1 := born_list_size_le hm hp (digits p n j.val) n List.length_ofFn (by
      intro w hw
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      show (Carry.born (j.val / p ^ i.val % p)).length ≤ _
      exact born_length_le_clog hm hp (Nat.mod_lt _ hp0).le)
    refine h1.trans ?_
    have h2 : n * (2 * (t + 3) + 2) + 1 ≤ (6 * s ^ 2) * (10 * s) + 1 := by
      refine Nat.add_le_add_right (Nat.mul_le_mul ?_ ?_) 1
      · exact hw.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left hts 2))
      · omega
    refine h2.trans ?_
    have heq : (6 * s ^ 2) * (10 * s) = 60 * s ^ 3 := by ring
    omega
  -- tally component, using `p^n ≤ p * rows m`
  have hpn : p ^ n ≤ p * rows m := by
    have hn0 : 0 < n := Nat.clog_pos hprime.one_lt hr2
    obtain ⟨k, hk⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    have hlt : p ^ k < rows m := by
      have h := Nat.pow_pred_clog_lt_self hprime.one_lt hr2
      rw [← hn_def, hk] at h
      simpa using h
    rw [hk, pow_succ, mul_comm p (rows m)]
    exact Nat.mul_le_mul_right p hlt.le
  have hpr : p ≤ rows m + 2 := le_trans hp (Nat.add_le_add_right (arity_rows hm) 2)
  have hcomp3 : size (tally (p ^ n - 2)) ≤ 4 * s ^ 3 := by
    rw [size_tally, tally_length]
    have hle : 2 * (p ^ n - 2) + 1 ≤ 4 * s ^ 3 := by
      have h1 : p ^ n ≤ 2 * s ^ 2 := by
        refine hpn.trans ?_
        have : p * rows m ≤ (2 * s) * s := Nat.mul_le_mul (by omega) (by omega)
        calc p * rows m ≤ (2 * s) * s := this
          _ = 2 * s ^ 2 := by ring
      have hs23 : s ^ 2 ≤ s ^ 3 := by
        rw [pow_succ]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega
    exact hle
  rw [hj]
  simp only [candidate, size_prod, size_word]
  omega

/-- The canonical encoding of an arbitrary extension element: full width,
size `≤ 25 (clog 2 m + 2)^3`, and reads back to the element.  This is the
single physical word for one check, at polylog overhead. -/
theorem setup_encode_size (hm : 2 ≤ m) (hp : p ≤ m + 2) (u : Setup p m)
    (x : Extension p m) :
    (u.P.encode x).length = width u.P.d ∧
    size (u.P.encode x) ≤ 25 * (Nat.clog 2 m + 2) ^ 3 ∧
    read u.P.d u.P.α (u.P.encode x) = x := by
  have hprime := (Fact.out : p.Prime)
  haveI : NeZero p := ⟨hprime.pos.ne'⟩
  have hlen : (u.P.encode x).length = width u.P.d := List.length_ofFn
  have hsize : size (u.P.encode x) ≤ width u.P.d * (2 * (Nat.clog 2 m + 3) + 2) + 1 := by
    refine born_list_size_le hm hp _ _ hlen ?_
    intro w hw
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
    show (Carry.born (u.P.basis.coord i x).val).length ≤ _
    exact born_length_le_clog hm hp (ZMod.val_lt _).le
  have hw := setup_width_le hm u
  refine ⟨hlen, ?_, by simp⟩
  refine hsize.trans ?_
  set t := Nat.clog 2 m with ht
  have hw2 : width u.P.d ≤ 6 * (t + 2) ^ 2 :=
    hw.trans (Nat.mul_le_mul_left 6 (Nat.pow_le_pow_left (by omega) 2))
  have hle : width u.P.d * (2 * (t + 3) + 2) + 1 ≤ (6 * (t + 2) ^ 2) * (4 * (t + 2)) + 1 := by
    refine Nat.add_le_add_right (Nat.mul_le_mul hw2 ?_) 1
    omega
  refine hle.trans ?_
  have h1 : (1 : ℕ) ≤ (t + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
  have heq : (6 * (t + 2) ^ 2) * (4 * (t + 2)) = 24 * (t + 2) ^ 3 := by ring
  omega

/-- The generated node words are also full-width canonical words of the
same polylog size. -/
theorem setup_encodedNode_size (hm : 2 ≤ m) (hp : p ≤ m + 2) (u : Setup p m)
    (i : Fin (rows m)) :
    (u.encodedNode i).length = width u.P.d ∧
    size (u.encodedNode i) ≤ 25 * (Nat.clog 2 m + 2) ^ 3 := by
  have hprime := (Fact.out : p.Prime)
  constructor
  · simp [Setup.encodedNode, digits]
  · exact size_digits_le_clog_cube hm hp hprime.pos (setup_width_le hm u)

/-- Combined statement: bounded width, prime word, header, and a single
full-width coherent extension word, all for the generated `Setup`. -/
theorem setup_sizes_bundle (hm : 2 ≤ m) (hp : p ≤ m + 2) (u : Setup p m)
    (x : Extension p m) :
    width u.P.d ≤ 6 * (Nat.clog 2 m) ^ 2 ∧
    u.P.d.1.length ≤ Nat.clog 2 m + 3 ∧
    size u.P.d ≤ 100 * (rows m + 1) ^ 3 ∧
    (u.P.encode x).length = width u.P.d ∧
    size (u.P.encode x) ≤ 25 * (Nat.clog 2 m + 2) ^ 3 ∧
    read u.P.d u.P.α (u.P.encode x) = x := by
  obtain ⟨h1, h2, h3⟩ := setup_encode_size hm hp u x
  exact ⟨setup_width_le hm u, setup_primeWord_length_le hm hp u,
    setup_header_size_le hm hp u, h1, h2, h3⟩

#print axioms setup_sizes_bundle
#print axioms setup_header_size_le
#print axioms setup_encode_size

end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
