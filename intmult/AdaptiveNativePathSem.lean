/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI

namespace AdaptiveTape.NativePairLoop.Path

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open AdaptiveTape.NativeFieldZmod
open AdaptiveNativePairedValue
open AdaptiveNativeDigitOrdinal
open AdaptiveTape.NativePairLoop

noncomputable section

/-- Generic flat read at word coordinate `t`: the `t`-th word of the
`j`-th record of a buffer, read over `ZMod M` (zero-padded). -/
def atWord (M : ℕ) (x : List (List Word)) (t : ℕ) : Fin x.length → ZMod M :=
  fun j => wordValZ M ((x[j.val]?.getD [])[t]?.getD [])

/-- Flat read of a buffer known to have `n` records, at word `t`. -/
def readFlat {n : ℕ} (M : ℕ) (x : List (List Word)) (hx : x.length = n) (t : ℕ) :
    Fin n → ZMod M :=
  fun j => atWord M x t (Fin.cast hx.symm j)

theorem readFlat_apply {n : ℕ} (M : ℕ) (x : List (List Word)) (hx : x.length = n)
    (t : ℕ) (j : Fin n) :
    readFlat M x hx t j = wordValZ M ((x[j.val]?.getD [])[t]?.getD []) := rfl

/-- The volume of the shape attached to a legal control is `l.n`. -/
theorem shape_volume {l : Limits} {c : Control} (hc : Legal l c) :
    (shape hc).P * (shape hc).b * (shape hc).S = l.n := hc.count

/-- Legal factors of a control, as an attached list at its shape. -/
def legalFactors {l : Limits} (c : Control) (hc : Legal l c) :
    List {f : Factor // legal (shape hc) f} :=
  c.1.attach.map fun hf => ⟨hf.1, by exact hc.pairs hf.1 hf.2⟩

theorem legalFactors_map_val {l : Limits} (c : Control) (hc : Legal l c) :
    (legalFactors c hc).map Subtype.val = c.1 := by
  unfold legalFactors
  rw [List.map_map]
  exact List.attach_map_subtype_val _

/-- `decodedFactors` depends only on the underlying factor list. -/
theorem decodedFactors_eq_of_map_val_eq {i : Shape} {M : ℕ} [Fact M.Prime]
    {fs gs : List {f : Factor // legal i f}}
    (h : fs.map Subtype.val = gs.map Subtype.val) :
    decodedFactors (M := M) fs = decodedFactors (M := M) gs := by
  induction fs generalizing gs with
  | nil =>
      cases gs with
      | nil => rfl
      | cons g gs => simp at h
  | cons f fs ih =>
      cases gs with
      | nil => simp at h
      | cons g gs =>
          simp only [List.map_cons, List.cons.injEq] at h
          obtain ⟨hfg, htail⟩ := h
          have : f = g := Subtype.ext hfg
          subst this
          simp only [decodedFactors_cons]
          rw [ih htail]

variable {l : Limits} {M : ℕ} [Fact M.Prime]

/-- Decoded pairs of a legal control over `ZMod M` (no buffer involved). -/
def decodedOf (c : Control) (hc : Legal l c) :
    List (Pair (shape hc).b (ZMod M)) :=
  decodedFactors (M := M) (legalFactors c hc)

/-- The flat operator of a legal control at word coordinate `t`: it acts
on the flat source vector by `runPairs` from zero with the control's
decoded pairs.  It is independent of any buffer/`x`. -/
def operator (c : Control) (hc : Legal l c) (t : ℕ) :
    (Fin l.n → ZMod M) → (Fin l.n → ZMod M) :=
  fun y j =>
    toFlat
      (runPairs
        (ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
          y (Fin.cast (shape_volume hc) q)))
        (fun _ _ _ => 0)
        (decodedOf (M := M) c hc))
      (Fin.cast (shape_volume hc).symm j)

/-- Flat view of a destination bank at word `t`, as a read of the list. -/
theorem toFlat_dstBank_apply' {Pd b S : ℕ} (L : List (List Word)) (t : ℕ)
    (x : Fin (Pd * b * S)) :
    toFlat (dstBank (P := M) (Pd := Pd) (b := b) (S := S) L t) x
      = wordValZ M ((L[x.val]?.getD [])[t]?.getD []) := by
  obtain ⟨⟨⟨p, h⟩, r⟩, hx⟩ := idx_surjective x
  rw [← hx, toFlat_idx]
  rfl

/-- The source bank of a buffer, transported from its flat read along
`Fin.cast` of the shape volume, is the original source bank. -/
theorem ofFlat_readFlat_cast_eq_srcBank {c : Control} (hc : Legal l c)
    (x : List (List Word)) (hx : x.length = l.n) (t : ℕ) :
    ofFlat (fun q : Fin ((shape hc).P * (shape hc).b * (shape hc).S) =>
        readFlat M x hx t (Fin.cast (shape_volume hc) q))
      = @srcBank M (shape hc).P (shape hc).b (shape hc).S x t := by
  funext p h r
  simp [ofFlat, readFlat_apply, srcBank]

/-- One tick, at word coordinate `t < l.k`: the flat read of the output
equals `toFlat (runPairs (original source bank) 0 (decodedFactors))`
transported along the volume cast. -/
theorem tick_flat {c : Control} (hc : Legal l c) (x : List (List Word))
    (hx : Full l x) {t : ℕ} (ht : t < l.k) (hM : M = value l.p) :
    readFlat M (tick (c, x)) (preserve l c x hc hx).len t
      = fun j : Fin l.n =>
          toFlat
            (runPairs
              (@srcBank M (shape hc).P (shape hc).b (shape hc).S x t)
              (fun _ _ _ => 0)
              (decodedOf (M := M) c hc))
            (Fin.cast (shape_volume hc).symm j) := by
  haveI : Fact (Nat.Prime (value l.p)) := ⟨hM ▸ (show Nat.Prime M from Fact.out)⟩
  -- The action attached to this request, and its bank identity.
  set q : Request := ⟨(l, c, x), hc, hx⟩ with hq
  have hbank := Action.dstBank_out_eq_runPairs (M := M) (action q) (by
    show value l.p = M
    rw [hM]) ht
  have hdec : decodedFactors (M := M) (action q).factors
      = decodedOf (M := M) c hc := by
    apply decodedFactors_eq_of_map_val_eq
    exact (Action.factors_map_val (action q)).trans (legalFactors_map_val c hc).symm
  rw [hdec] at hbank
  funext j
  have hte : tick (c, x) = (action q).out := tick_eq q
  rw [readFlat_apply, hte]
  -- `(action q).out` read at the cast index is its destination bank read.
  have h1 := toFlat_dstBank_apply' (M := M) (Pd := (shape hc).P)
    (b := (shape hc).b) (S := (shape hc).S) (action q).out t
    (Fin.cast (shape_volume hc).symm j)
  exact h1.symm.trans (congrArg (fun y => toFlat y (Fin.cast (shape_volume hc).symm j)) hbank)

/-- Pointwise form of `tick_flat` at a triple index, via `Fin.cast idx`. -/
theorem tick_flat_idx {c : Control} (hc : Legal l c) (x : List (List Word))
    (hx : Full l x) {t : ℕ} (ht : t < l.k) (hM : M = value l.p)
    (p : Fin (shape hc).P) (h : Fin (shape hc).b) (r : Fin (shape hc).S) :
    readFlat M (tick (c, x)) (preserve l c x hc hx).len t
        (Fin.cast (shape_volume hc) (idx p h r))
      = runPairs
          (@srcBank M (shape hc).P (shape hc).b (shape hc).S x t)
          (fun _ _ _ => 0)
          (decodedOf (M := M) c hc) p h r := by
  have h := congrFun (tick_flat (M := M) hc x hx ht hM)
    (Fin.cast (shape_volume hc) (idx p h r))
  rw [h]
  simp [toFlat_idx]

/-- The operator applied to the flat read of the input buffer is the
flat read of the tick output. -/
theorem operator_readFlat_tick {c : Control} (hc : Legal l c)
    (x : List (List Word)) (hx : Full l x) {t : ℕ} (ht : t < l.k)
    (hM : M = value l.p) :
    operator (M := M) c hc t
        (readFlat M x hx.len t)
      = readFlat M (tick (c, x)) (preserve l c x hc hx).len t := by
  rw [tick_flat hc x hx ht hM]
  funext j
  unfold operator
  rw [ofFlat_readFlat_cast_eq_srcBank hc x hx.len t]

/-- Iterate ticks over a list of legal controls (buffer level). -/
def runTicks (cs : List {c : Control // Legal l c}) (x : List (List Word)) :
    List (List Word) :=
  cs.foldl (fun acc cc => tick (cc.1, acc)) x

/-- Iterate flat operators over a list of legal controls (flat level). -/
def runOperators (t : ℕ) (cs : List {c : Control // Legal l c})
    (y : Fin l.n → ZMod M) : Fin l.n → ZMod M :=
  cs.foldl (fun y cc => operator (M := M) cc.1 cc.2 t y) y

theorem full_runTicks (cs : List {c : Control // Legal l c})
    (x : List (List Word)) (hx : Full l x) :
    Full l (runTicks cs x) := by
  induction cs generalizing x with
  | nil => exact hx
  | cons cc cs ih =>
      exact ih _ (preserve l cc.1 _ cc.2 hx)

/-- **Iterated flat semantics.**  The flat read at word `t` of the buffer
obtained by ticking through `cs` equals the foldl of the flat operators
of `cs`, applied to the flat read of the initial buffer. -/
theorem runTicks_flat (cs : List {c : Control // Legal l c})
    (x : List (List Word)) (hx : Full l x) {t : ℕ} (ht : t < l.k)
    (hM : M = value l.p) :
    readFlat M (runTicks cs x) (full_runTicks cs x hx).len t
      = runOperators (M := M) t cs (readFlat M x hx.len t) := by
  induction cs generalizing x with
  | nil => rfl
  | cons cc cs ih =>
      show readFlat M (runTicks cs (tick (cc.1, x))) _ t
          = runOperators (M := M) t cs (operator (M := M) cc.1 cc.2 t (readFlat M x hx.len t))
      rw [ih _ (preserve l cc.1 x cc.2 hx), operator_readFlat_tick cc.2 x hx ht hM]

#print axioms tick_flat
#print axioms tick_flat_idx
#print axioms operator_readFlat_tick
#print axioms runTicks_flat

end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
