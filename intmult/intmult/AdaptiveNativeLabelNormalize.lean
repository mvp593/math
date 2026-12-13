/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeLabelWire
import AdaptiveNativeFlatDecode
import AdaptiveNativeTileInject

set_option autoImplicit false

/-! # Native label wire: normalization by low bit of the first word

`AdaptiveTape.NativeLabelWire.inject` writes each bit `b` as the singleton
record `[bitWord b]`.  A raw field bank `buf : Buffer` (records of words, any
representatives) is normalized by reading, for every record, the low bit of
its first word (`[]` reads `false`) and re-injecting the resulting bit list
with `inject`.  The bridge from a `ZMod P` residue to that low bit needs the
canonical bound `< P` on the first word (see
`AdaptiveTape.NativeTileInject.decodeWord_of_bounded_zmod`); parity is never
read from the residue class alone. -/
namespace AdaptiveTape.NativeLabelWire

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot
open AdaptiveTape.NativeTileInject

noncomputable section

/-- The first word of a record, defaulting to the empty word. -/
def firstWord (rec : List Word) : Word := rec.head?.getD []

/-- The bit carried by a record: low bit of its first word. -/
def firstBit (rec : List Word) : Bool := lowBit (firstWord rec)

theorem firstBit_cons (w : Word) (ws : List Word) : firstBit (w :: ws) = lowBit w := rfl

theorem firstBit_nil : firstBit ([] : List Word) = false := rfl

/-- Normalize a raw buffer: extract the first-word low bit of every record
and re-inject the bits as singleton records. -/
def normalize (buf : Buffer) : Buffer := inject (buf.map firstBit)

theorem firstWord_easy : Easy firstWord := by
  have heq : firstWord
      = (fun rec : List Word =>
          List.casesOn (motive := fun _ : List Word => Word) rec [] (fun a _ => a)) := by
    funext rec
    cases rec <;> rfl
  rw [heq]
  exact Easy.listCase [] Easy.fst

theorem firstBit_easy : Easy firstBit :=
  firstWord_easy.compose decodeWord_easy

/-- Normalization is `Easy`: map the (easy) first-bit extraction, then the
(easy) injection from `AdaptiveNativeLabelWire`. -/
theorem normalize_easy : Easy normalize :=
  firstBit_easy.mapping.compose inject_easy

/-- **Normalization correctness (zip form).**  If `buf` and `xs` have the
same length, every zipped record is nonempty, and its first word `w` is
canonical (`value w < P`, with `1 < P`) and carries the zipped bit `b` as a
`ZMod P` residue (`(value w : ZMod P) = (digit b : ZMod P)`), then
normalizing `buf` gives exactly `inject xs`. -/
theorem normalize_eq_inject_of_zip {P : ℕ} (hP : 1 < P) {xs : List Bool} {buf : Buffer}
    (hlen : buf.length = xs.length)
    (h : ∀ bw ∈ List.zip xs buf,
      bw.2 ≠ [] ∧ ∀ w ws, bw.2 = w :: ws →
        value w < P ∧ (value w : ZMod P) = (digit bw.1 : ZMod P)) :
    normalize buf = inject xs := by
  induction xs generalizing buf with
  | nil =>
    have hbuf : buf = [] := List.length_eq_zero_iff.mp hlen
    subst hbuf
    rfl
  | cons b xs ih =>
    cases buf with
    | nil => simp at hlen
    | cons rec buf =>
      have hhead := h (b, rec) (by simp)
      obtain ⟨hne, hfirst⟩ := hhead
      obtain ⟨w, ws, hrec⟩ : ∃ w ws, rec = w :: ws := by
        cases rec with
        | nil => exact absurd rfl hne
        | cons w ws => exact ⟨w, ws, rfl⟩
      subst hrec
      obtain ⟨hlt, hz⟩ := hfirst w ws rfl
      have hbit : firstBit (w :: ws) = b :=
        decodeWord_of_bounded_zmod hP b hlt hz
      have hlen' : buf.length = xs.length := by
        have hh := hlen
        simp only [List.length_cons] at hh
        omega
      have htail : ∀ bw ∈ List.zip xs buf,
          bw.2 ≠ [] ∧ ∀ w ws, bw.2 = w :: ws →
            value w < P ∧ (value w : ZMod P) = (digit bw.1 : ZMod P) := by
        intro bw hbw
        refine h bw ?_
        simp only [List.zip_cons_cons, List.mem_cons]
        exact Or.inr hbw
      have htailEq : normalize buf = inject xs := ih hlen' htail
      have hcons : normalize ((w :: ws) :: buf) = [bitWord b] :: normalize buf := by
        simp only [normalize, List.map_cons, inject, List.map_cons, hbit]
      rw [hcons, htailEq]
      simp only [inject, List.map_cons]

/-- **Normalization correctness (indexed form).**  Same conclusion from
pointwise hypotheses at every index `i < buf.length`: the record is
nonempty, its first word is canonical `< P`, and its `ZMod P` residue is
the digit of `xs[i]`. -/
theorem normalize_eq_inject_of_getElem {P : ℕ} (hP : 1 < P) {xs : List Bool} {buf : Buffer}
    (hlen : buf.length = xs.length)
    (hne : ∀ rec ∈ buf, rec ≠ [])
    (h : ∀ (i : ℕ) (hi : i < buf.length) (w : Word) (ws : List Word),
      buf[i]'hi = w :: ws →
        value w < P ∧ (value w : ZMod P)
          = (digit (xs[i]'(by rw [← hlen]; exact hi)) : ZMod P)) :
    normalize buf = inject xs := by
  apply normalize_eq_inject_of_zip hP hlen
  intro bw hbw
  obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hbw
  have hlenz : (List.zip xs buf).length = min xs.length buf.length := List.length_zip
  have hi' : i < min xs.length buf.length := hlenz ▸ hi
  have hixs : i < xs.length := Nat.lt_of_lt_of_le hi' (min_le_left _ _)
  have hibuf : i < buf.length := Nat.lt_of_lt_of_le hi' (min_le_right _ _)
  have hzi : (List.zip xs buf)[i]'hi = (xs[i]'hixs, buf[i]'hibuf) := by
    rw [List.getElem_zip]
  rw [hzi] at hget
  obtain ⟨hb1, hb2⟩ : bw.1 = xs[i]'hixs ∧ bw.2 = buf[i]'hibuf := by
    have hh := congrArg Prod.fst hget
    have hh2 := congrArg Prod.snd hget
    simp only [] at hh hh2
    exact ⟨hh.symm, hh2.symm⟩
  constructor
  · rw [hb2]
    exact hne _ (List.getElem_mem hibuf)
  · intro w ws hw
    rw [hb2] at hw
    have hh := h i hibuf w ws hw
    rw [hb1]
    exact hh

/-- Flattening `decodeRows` over singleton records gives first bits:
if every record of `buf` has length `1`, every row of `rows` has length
`1`, and `decodeRows buf = rows`, then `buf.map firstBit = rows.flatten`. -/
theorem map_firstBit_eq_flatten_of_decodeRows {buf : Buffer} {rows : List (List Bool)}
    (hdec : AdaptiveTape.NativeTileInject.decodeRows buf = rows)
    (hbuf : ∀ rec ∈ buf, rec.length = 1)
    (hrows : ∀ row ∈ rows, row.length = 1) :
    buf.map firstBit = rows.flatten := by
  induction buf generalizing rows with
  | nil =>
    simp only [AdaptiveTape.NativeTileInject.decodeRows, List.map_nil] at hdec
    subst hdec
    rfl
  | cons rec buf ih =>
    cases rows with
    | nil =>
      simp only [AdaptiveTape.NativeTileInject.decodeRows, List.map_cons] at hdec
      simp at hdec
    | cons row rows =>
      have hrecLen : rec.length = 1 := hbuf rec (by simp)
      have hrowLen : row.length = 1 := hrows row (by simp)
      obtain ⟨w, hw⟩ : ∃ w, rec = [w] := by
        have hh := List.length_eq_one_iff.mp hrecLen
        obtain ⟨w, rfl⟩ := hh
        exact ⟨w, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, row = [b] := by
        have hh := List.length_eq_one_iff.mp hrowLen
        obtain ⟨b, rfl⟩ := hh
        exact ⟨b, rfl⟩
      subst hw
      subst hb
      have hhead : decodeRow [w] = [b] := by
        have hh := hdec
        simp only [AdaptiveTape.NativeTileInject.decodeRows, List.map_cons,
          List.cons.injEq] at hh
        exact hh.1
      have hbit : firstBit [w] = b := by
        have hh : decodeRow [w] = [decodeWord w] := rfl
        rw [hh] at hhead
        have : decodeWord w = b := List.singleton_inj.mp hhead
        exact this
      have htaildec : AdaptiveTape.NativeTileInject.decodeRows buf = rows := by
        have hh := hdec
        simp only [AdaptiveTape.NativeTileInject.decodeRows, List.map_cons,
          List.cons.injEq] at hh
        exact hh.2
      have htailbuf : ∀ r ∈ buf, r.length = 1 :=
        fun r hr => hbuf r (List.mem_cons_of_mem _ hr)
      have htailrows : ∀ r ∈ rows, r.length = 1 :=
        fun r hr => hrows r (List.mem_cons_of_mem _ hr)
      show firstBit [w] :: buf.map firstBit = [b] ++ rows.flatten
      rw [hbit, ih htaildec htailbuf htailrows]
      simp

/-- **Action output at `k = 1`.**  For an `Action` whose records have length
`k = 1`, with prime modulus `value a.p`, bit rows of the flat shape
(`P*b*S` rows, each of length `k`), and the correct destination-bank
readings over `ZMod (value a.p)` (exactly the hypothesis of
`Action.decodeRows_out` in `AdaptiveNativeFlatDecode`), normalization of
`a.out` is the injection of the flattened rows. -/
theorem normalize_action_out_eq_inject
    (a : AdaptiveTape.NativePairLoop.Action)
    (hM : Nat.Prime (value a.p))
    (hk : a.i.k = 1)
    (rows : List (List Bool)) (xs : List Bool)
    (hlen : rows.length = a.i.P * a.i.b * a.i.S)
    (hrows : ∀ row ∈ rows, row.length = a.i.k)
    (hbank : ∀ (t : ℕ), t < a.i.k →
      ∀ (pr : Fin a.i.P) (h : Fin a.i.b) (r : Fin a.i.S),
        AdaptiveNativePairedValue.dstBank (P := value a.p) (Pd := a.i.P)
            (b := a.i.b) (S := a.i.S) a.out t pr h r
          = ((digit ((rows[(AdaptiveNativeDigitOrdinal.idx pr h r).val]?.getD [])[t]?.getD false)) : ZMod (value a.p)))
    (hxs : xs = rows.flatten) :
    normalize a.out = inject xs := by
  have hdec : AdaptiveTape.NativeTileInject.decodeRows a.out = rows :=
    AdaptiveTape.NativePairLoop.Action.decodeRows_out a hM rows hlen hrows hbank
  have hgood : AdaptiveTape.NativePairLoop.Good a.i
      (runStages AdaptiveTape.NativePairLoop.stepFun a.fs a.start) :=
    AdaptiveTape.NativePairLoop.runStages_good a.i a.fs a.start a.valid a.good
  have houtfull : ∀ rec ∈ a.out, rec.length = a.i.k := hgood.full
  have hbuf1 : ∀ rec ∈ a.out, rec.length = 1 := by
    intro rec hrec
    have hh := houtfull rec hrec
    rw [hk] at hh
    exact hh
  have hrows1 : ∀ row ∈ rows, row.length = 1 := by
    intro row hrow
    have hh := hrows row hrow
    rw [hk] at hh
    exact hh
  have hflat : a.out.map firstBit = rows.flatten :=
    map_firstBit_eq_flatten_of_decodeRows hdec hbuf1 hrows1
  show normalize a.out = inject xs
  rw [hxs]
  simp only [normalize, hflat]

#print axioms normalize_easy
#print axioms normalize_eq_inject_of_zip
#print axioms normalize_action_out_eq_inject

end
end AdaptiveTape.NativeLabelWire
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
