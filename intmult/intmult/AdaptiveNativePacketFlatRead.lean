/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketNative

/-! # Live rectangle read: native packet input -> flat ordinal bit bank

One scoped N0 sub-slice (completion-proof chapters 01-02): from the actual
`AdaptivePacketNative.input p` tree, produce the packet's own bit bank
`p.rows.tab p.bits` flattened to one serialized stream, with the exact
ordinal law `ord(pre,k) = pre * p.w + k`.

Scope, honestly: this reads the packet at its own full record width `p.w`.
It does not split a positive fragment, pad to `L = 2^b`, generate chart
controls, or perform odd-field arithmetic; those remain the next slices.
No input data is pre-restored: the only input is the live packet `p`. -/

namespace AdaptiveTape.NativePacketFlatRead

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.InterchangeBeadConvert
open OAI.Computability.NearSquareRoot.AdaptivePacketNative

/-- The packet's live bit rows, in `Series.explore` order. -/
def flatRows (p : Packet) : List (List Bool) := p.rows.tab p.bits

/-- The same bank as one serialized bit stream. -/
def flatBits (p : Packet) : List Bool := (flatRows p).flatten

/-- Encoded pair whose `send` is definitionally the native input tree. -/
def bitRows (p : Packet) : List (List Tally) :=
  (p.rows.tab p.bits).map (List.map bitTally)

def encodedPair (p : Packet) : Tree × List (List Tally) :=
  (p.description, bitRows p)

/-- Decode tallies back to bits and flatten (the runtime read function). -/
def decodeFlatRows (rows : List (List Tally)) : List Bool :=
  (rows.map (List.map readTally)).flatten

def decodeFlat (z : Tree × List (List Tally)) : List Bool :=
  decodeFlatRows z.2

/-! ## Generic flatten facts for uniform rows -/

private theorem flatten_length_uniform {A : Type*} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, x.length = w) : xs.flatten.length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx : x.length = w := h x (by simp)
    have ih' := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    simp only [List.flatten_cons, List.length_append, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    rw [hx, ih', Nat.add_comm]

private theorem flatten_getElem_uniform {A : Type*} (xs : List (List A)) (w : ℕ)
    (h : ∀ x ∈ xs, x.length = w) (pre k : ℕ)
    (hpre : pre < xs.length) (hk : k < w) :
    xs.flatten[pre * w + k]'(by
      rw [flatten_length_uniform xs w h]
      have h1 : pre * w + k < (pre + 1) * w := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * w ≤ xs.length * w :=
        Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre)
      omega) =
      (xs[pre]'hpre)[k]'(by rw [h _ (List.getElem_mem hpre)]; exact hk) := by
  induction xs generalizing pre with
  | nil => simp at hpre
  | cons x xs ih =>
    have hx : x.length = w := h x (by simp)
    have hunif : ∀ y ∈ xs, y.length = w :=
      fun y hy => h y (List.mem_cons_of_mem x hy)
    cases pre with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.flatten_cons, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hx]; exact hk)]
    | succ pre =>
      have hpre' : pre < xs.length := by
        simpa using hpre
      have hlt : pre * w + k < xs.flatten.length := by
        rw [flatten_length_uniform xs w hunif]
        have h1 : pre * w + k < (pre + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * w ≤ xs.length * w :=
          Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre')
        omega
      have hq : ((x ++ xs.flatten)[(pre + 1) * w + k]? ) =
          xs.flatten[pre * w + k]? := by
        have e2 : (pre + 1) * w + k = x.length + (pre * w + k) := by rw [hx]; ring
        rw [e2]
        have hrr : ∀ (as bs : List A) (i : ℕ), as.length ≤ i →
            (as ++ bs)[i]? = bs[i - as.length]? := fun as bs i hi =>
          List.getElem?_append_right hi
        rw [hrr x xs.flatten (x.length + (pre * w + k)) (Nat.le_add_right _ _)]
        simp
      have hmem : (pre + 1) * w + k < (x ++ xs.flatten).length := by
        simp only [List.length_append, hx]
        rw [flatten_length_uniform xs w hunif]
        have h1 : pre * w + k < (pre + 1) * w := by
          rw [Nat.add_mul, Nat.one_mul]; omega
        have h2 : (pre + 1) * w ≤ xs.length * w :=
          Nat.mul_le_mul_right w (Nat.succ_le_of_lt hpre')
        omega
      have hget : (x ++ xs.flatten)[pre * w + w + k]'(by
            have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
            rw [e3]; exact hmem) =
          xs.flatten[pre * w + k]'hlt := by
        have h1 : (x ++ xs.flatten)[pre * w + w + k]? = xs.flatten[pre * w + k]? := by
          have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
          rw [e3]; exact hq
        have h2 : (x ++ xs.flatten)[pre * w + w + k]'(
            by have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
               rw [e3]; exact hmem) = xs.flatten[pre * w + k]'hlt := by
          have e4 := List.getElem?_eq_getElem (l := x ++ xs.flatten)
            (i := pre * w + w + k) (by
              have e3 : pre * w + w + k = (pre + 1) * w + k := by ring
              rw [e3]; exact hmem)
          rw [e4, List.getElem?_eq_getElem hlt] at h1
          exact Option.some.inj h1
        exact h2
      simp only [Nat.succ_mul, List.flatten_cons, List.getElem_cons_succ]
      rw [hget]
      exact ih hunif pre hpre'

/-! ## Row shape of a live packet -/

theorem flatRows_length (p : Packet) :
    (flatRows p).length = p.rows.count := by
  simp [flatRows]

theorem flatRows_uniform (p : Packet) :
    ∀ row ∈ flatRows p, row.length = p.w := by
  intro row hr
  obtain ⟨a, rfl⟩ := (Series.elements _ _ _).mp hr
  exact p.exactWidth a

theorem flatRow_index (p : Packet) (pre : ℕ) (hpre : pre < p.rows.count) :
    (flatRows p)[pre]'(by rw [flatRows_length]; exact hpre) =
      p.bits (p.rows.index.symm ⟨pre, hpre⟩) :=
  p.rows.get p.bits ⟨pre, hpre⟩ _

theorem flat_length (p : Packet) :
    (flatBits p).length = p.rows.count * p.w := by
  unfold flatBits
  rw [flatten_length_uniform _ p.w (flatRows_uniform p), flatRows_length]

/-- The ordinal law: flat ordinal `pre * p.w + k` is bit `k` of row `pre`. -/
theorem flat_ordinal (p : Packet) (pre k : ℕ)
    (hpre : pre < p.rows.count) (hk : k < p.w) :
    (flatBits p)[pre * p.w + k]'(by
      rw [flat_length]
      have h1 : pre * p.w + k < (pre + 1) * p.w := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (pre + 1) * p.w ≤ p.rows.count * p.w :=
        Nat.mul_le_mul_right p.w (Nat.succ_le_of_lt hpre)
      omega) =
      ((flatRows p)[pre]'(by rw [flatRows_length]; exact hpre))[k]'(
        by
          have hpre' : pre < (flatRows p).length := by rwa [flatRows_length]
          rw [flatRows_uniform p _ (List.getElem_mem hpre')]
          exact hk) := by
  have hpre' : pre < (flatRows p).length := by rwa [flatRows_length]
  unfold flatBits
  exact flatten_getElem_uniform (flatRows p) p.w (flatRows_uniform p) pre k hpre' hk

/-! ## Size bounds -/

private theorem size_list_le_local {A : Type} [Codec A] (items : List A)
    (a : ℕ) (h : ∀ x ∈ items, size x ≤ a) :
    size items ≤ items.length * (a + 1) + 1 := by
  induction items with
  | nil => simp
  | cons x xs ih =>
    have hx : size x ≤ a := h x (by simp)
    have hxs : ∀ y ∈ xs, size y ≤ a := by
      intro y hy; exact h y (List.mem_cons_of_mem _ hy)
    have htail := ih hxs
    simp only [size_cons, List.length_cons, Nat.succ_mul]
    omega

private theorem boolList_size (bits : List Bool) :
    size bits = 2 * bits.length + 1 := by
  induction bits with
  | nil => decide
  | cons x rest ih => cases x <;> simp [size_cons, ih, Nat.mul_succ] <;> omega

private theorem encodedRow_le (bits : List Bool) :
    size (bits.map bitTally) ≤ 4 * bits.length + 1 := by
  induction bits with
  | nil => simp
  | cons b rest ih =>
    have digit : size (bitTally b) ≤ 3 := by cases b <;> decide
    simp only [List.map_cons, List.length_cons, size_cons]
    omega

private theorem size_flatten_le {A : Type*} [Codec A] (xs : List (List A)) :
    size xs.flatten ≤ size xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have happ := size_append_right x xs.flatten
    simp only [List.flatten_cons, size_cons]
    omega

theorem flatRows_size_le (p : Packet) :
    size (flatRows p) ≤ p.rows.count * (2 * p.w + 2) + 1 := by
  have h := size_list_le_local (flatRows p) (2 * p.w + 1) (fun row hrow => by
    rw [boolList_size, flatRows_uniform p row hrow])
  rw [flatRows_length] at h
  have hmul : p.rows.count * (2 * p.w + 1 + 1) = p.rows.count * (2 * p.w + 2) := rfl
  omega

theorem bitRows_size_le (p : Packet) :
    size (bitRows p) ≤ p.rows.count * (4 * p.w + 2) + 1 := by
  have hlen : ∀ row ∈ bitRows p, size row ≤ 4 * p.w + 1 := by
    intro row hrow
    obtain ⟨bits, hbits, rfl⟩ := List.mem_map.mp hrow
    have hw : bits.length = p.w := by
      have hmem : bits ∈ p.rows.tab p.bits := hbits
      obtain ⟨a, rfl⟩ := (Series.elements _ _ _).mp hmem
      exact p.exactWidth a
    have := encodedRow_le bits
    omega
  have h := size_list_le_local (bitRows p) (4 * p.w + 1) hlen
  have htab : (bitRows p).length = p.rows.count := by simp [bitRows]
  rw [htab] at h
  have hmul : p.rows.count * (4 * p.w + 1 + 1) = p.rows.count * (4 * p.w + 2) := rfl
  omega

theorem flatBits_size_le (p : Packet) :
    size (flatBits p) ≤ 2 * (AdaptivePacketDirect.volume p + 1) := by
  have h1 : size (flatBits p) ≤ size (flatRows p) := size_flatten_le _
  have h2 := flatRows_size_le p
  have hmul : p.rows.count * (2 * p.w + 2) ≤ 2 * (p.rows.count * (p.w + 1)) := by
    have h := Nat.mul_le_mul_left p.rows.count
      (show 2 * p.w + 2 ≤ 2 * (p.w + 1) by omega)
    calc p.rows.count * (2 * p.w + 2)
        ≤ p.rows.count * (2 * (p.w + 1)) := h
      _ = 2 * (p.rows.count * (p.w + 1)) := by ring
  have hvol : AdaptivePacketDirect.volume p =
      p.rows.count * (p.w + 1) + p.description.count := rfl
  omega

theorem encodedPair_size_add_one_le (p : Packet) :
    size (encodedPair p) + 1 ≤ 6 * (AdaptivePacketDirect.volume p + 1) := by
  have hdesc : size p.description = p.description.count := rfl
  have hrows := bitRows_size_le p
  have hmul : p.rows.count * (4 * p.w + 2) ≤ 4 * (p.rows.count * (p.w + 1)) := by
    have h := Nat.mul_le_mul_left p.rows.count
      (show 4 * p.w + 2 ≤ 4 * (p.w + 1) by omega)
    calc p.rows.count * (4 * p.w + 2)
        ≤ p.rows.count * (4 * (p.w + 1)) := h
      _ = 4 * (p.rows.count * (p.w + 1)) := by ring
  have hvol : AdaptivePacketDirect.volume p =
      p.rows.count * (p.w + 1) + p.description.count := rfl
  have hpair : size (encodedPair p) =
      size p.description + size (bitRows p) + 1 := rfl
  omega

/-! ## Input conformance and the bounded read -/

theorem nativeInput_eq (p : Packet) :
    AdaptivePacketNative.input p = send (encodedPair p) := by
  rw [AdaptivePacketNative.input_stripe, stripe_eq']
  simp only [encodedPair, bitRows, send_prod]
  congr 1
  exact congrArg send (Series.map_tab p.rows p.bits (List.map bitTally)).symm

theorem decodeFlatRows_bitRows (p : Packet) :
    decodeFlatRows (bitRows p) = flatBits p := by
  simp [decodeFlatRows, bitRows, flatBits, flatRows, List.map_map, Function.comp_def]

theorem decodeFlat_encoded (p : Packet) :
    decodeFlat (encodedPair p) = flatBits p :=
  decodeFlatRows_bitRows p

theorem decodeFlatRows_easy : Easy decodeFlatRows := by
  have h1 : Easy (fun rows : List (List Tally) => rows.map (List.map readTally)) :=
    easy_readTally.mapping.mapping
  exact h1.compose Easy.flatten

theorem decodeFlat_easy : Easy decodeFlat :=
  Easy.snd.compose decodeFlatRows_easy

/-- **The live rectangle read as one bounded command.** From the actual
native input tree to the flattened bit bank, in time and space linear in
the packet's own `AdaptivePacketDirect.volume`. -/
theorem flat_read_bounded :
    BoundedTask AdaptivePacketDirect.volume AdaptivePacketDirect.volume
      AdaptivePacketNative.input (fun p => send (flatBits p)) := by
  have task : Task (fun p => (AdaptivePacketNative.input p).count)
      AdaptivePacketNative.input (fun p => send (flatBits p)) :=
    (decodeFlat_easy.on encodedPair).conform
      (fun p => by rw [nativeInput_eq p]; rfl)
      (fun p => (nativeInput_eq p).symm)
      (fun p => by rw [← decodeFlat_encoded p])
  refine (BoundedTask.of_time task).bound 6 13 ?_ ?_
  · intro p
    have hcount : (send (encodedPair p)).count + 1 ≤
        6 * (AdaptivePacketDirect.volume p + 1) :=
      encodedPair_size_add_one_le p
    rw [nativeInput_eq p]
    exact hcount
  · intro p
    have hcount : (send (encodedPair p)).count + 1 ≤
        6 * (AdaptivePacketDirect.volume p + 1) :=
      encodedPair_size_add_one_le p
    show (AdaptivePacketNative.input p).count +
        (AdaptivePacketNative.input p).count + 1 ≤
      13 * (AdaptivePacketDirect.volume p + 1)
    rw [nativeInput_eq p]
    omega

#print axioms flat_ordinal
#print axioms flat_read_bounded

end AdaptiveTape.NativePacketFlatRead
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
