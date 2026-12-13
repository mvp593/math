/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePolyMul
import AdaptiveNativeStrokeIncident

/-! # Poly equality on `Incidence.Key × Incidence.Key` (chapters 03–04)

All parameters `h p k hp` vary; nothing is specialised.

* A generic tagged-`zipSafe` list equality (`listEqGen`), in the style of
  `AdaptiveNativeStrokeBinaryEq` (`BinaryEqSlim32.boolListEq`), for any
  element type with a `Poly` element equality test; paired with a generic
  componentwise pair test (`pairEq`) this builds, level by level, a
  `Code.Poly` test `keyEq : Incidence.Key × Incidence.Key → Bool` and
  `keyEq_iff : keyEq (a, b) = true ↔ a = b` for *all* coded keys `a b`.
* Semantic injectivity `Incidence.key r = Incidence.key s ↔ r = s` for
  actual `r s : FarRectangles.LabelKey h p k hp`, proved from the
  coordinate lists (`Incidence.coords`): the support is recovered from
  the tally indices in the active list, then per-coordinate values are
  recovered by tally-index membership in the same coordinate list
  (no appeal to incidence/extensionality).  The inner `rowKey` is
  injective by the same argument (support from the inactive tally list,
  then anchor letters, active `bits`, inactive letters).
* Hence `keyEq (key r, key s) = true ↔ r = s`.

Namespace `AdaptiveTape.StrokeMinor.FindKey39`.  No downstream imports,
no `sorry`/`admit`/extra axioms. -/

namespace AdaptiveTape.StrokeMinor.FindKey39

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open AdaptiveTape.StrokeMinor.BinaryEqSlim32

noncomputable section
set_option maxHeartbeats 850000

variable {h p k : ℕ} {hp : 0 < p}

/-! ## Generic pair and list equality tests -/

/-- Componentwise pair equality test. -/
def pairEq {α β : Type} (Ra : α × α → Bool) (Rb : β × β → Bool) :
    (α × β) × (α × β) → Bool :=
  fun q => Ra (q.1.1, q.2.1) && Rb (q.1.2, q.2.2)

theorem pairEq_poly {α β : Type} [Codec α] [Codec β]
    {Ra : α × α → Bool} {Rb : β × β → Bool} (hRa : Poly Ra) (hRb : Poly Rb) :
    Poly (pairEq Ra Rb) := by
  have hf : Poly (fun q : (α × β) × (α × β) => Ra (q.1.1, q.2.1)) := by
    have hp1 : Poly (fun q : (α × β) × (α × β) => ((q.1.1, q.2.1) : α × α)) := by
      fun_prop
    exact hp1.compose hRa
  have hg : Poly (fun q : (α × β) × (α × β) => Rb (q.1.2, q.2.2)) := by
    have hp2 : Poly (fun q : (α × β) × (α × β) => ((q.1.2, q.2.2) : β × β)) := by
      fun_prop
    exact hp2.compose hRb
  have hAnd : Poly (fun q : Bool × Bool => q.1 && q.2) := (Easy.finite _).poly
  exact (hf.pair hg).compose hAnd

theorem pairEq_iff {α β : Type} {Ra : α × α → Bool} {Rb : β × β → Bool}
    (hRa : ∀ a b : α, Ra (a, b) = true ↔ a = b)
    (hRb : ∀ a b : β, Rb (a, b) = true ↔ a = b)
    (x y : α × β) : pairEq Ra Rb (x, y) = true ↔ x = y := by
  simp [pairEq, hRa, hRb, Prod.ext_iff]

/-- `pairGood R` is `Poly` when the element test `R` is. -/
theorem pairGood_poly_gen {α : Type} [Codec α] {R : α → α → Bool}
    (hR : Poly (fun q : α × α => R q.1 q.2)) : Poly (pairGood R) := by
  have htestNe : Poly (fun q : (Bool × α) × (Bool × α) => !(q.1.1 = q.2.1)) := by
    have hp : Easy (fun q : (Bool × α) × (Bool × α) => ((q.1.1, q.2.1) : Bool × Bool)) := by
      fun_prop
    have hneg : Easy (fun b : Bool => !b) := Easy.finite _
    have heq : Easy (fun q : Bool × Bool => decide (q.1 = q.2)) := Easy.finite _
    exact ((hp.compose heq).compose hneg).poly
  have htestVal : Poly (fun q : (Bool × α) × (Bool × α) => q.1.1) := by fun_prop
  have hinner : Poly (fun q : (Bool × α) × (Bool × α) => R q.1.2 q.2.2) := by
    have hpair : Poly (fun q : (Bool × α) × (Bool × α) => ((q.1.2, q.2.2) : α × α)) := by
      fun_prop
    exact hpair.compose hR
  have hfalse : Poly (fun _ : (Bool × α) × (Bool × α) => (false : Bool)) :=
    (Easy.const false).poly
  have htrue : Poly (fun _ : (Bool × α) × (Bool × α) => (true : Bool)) :=
    (Easy.const true).poly
  have hinnerChoose : Poly (fun q : (Bool × α) × (Bool × α) =>
      bif q.1.1 then R q.1.2 q.2.2 else true) :=
    htestVal.choose hinner htrue
  have hfull : Poly (fun q : (Bool × α) × (Bool × α) =>
      bif !(q.1.1 = q.2.1) then false
      else bif q.1.1 then R q.1.2 q.2.2 else true) :=
    htestNe.choose hfalse hinnerChoose
  exact hfull

/-- Generic list equality test via tagged `zipSafe` and the `&&` fold. -/
def listEqGen {α : Type} (R : α → α → Bool) (d₀ : α) :
    List α × List α → Bool :=
  fun q => allTrue ((zipSafe (false, d₀) (false, d₀)
    (q.1.map tag, q.2.map tag)).map (pairGood R))

theorem listEqGen_poly {α : Type} [Codec α] {R : α → α → Bool} {d₀ : α}
    (hR : Poly (fun q : α × α => R q.1 q.2)) : Poly (listEqGen R d₀) := by
  have hmap₁ : Poly (fun q : List α × List α => q.1.map (tag (α := α))) := by
    have hfst : Poly (fun q : List α × List α => q.1) := by fun_prop
    exact hfst.compose (Poly.maps (tag (α := α)) tag_poly)
  have hmap₂ : Poly (fun q : List α × List α => q.2.map (tag (α := α))) := by
    have hsnd : Poly (fun q : List α × List α => q.2) := by fun_prop
    exact hsnd.compose (Poly.maps (tag (α := α)) tag_poly)
  have hpair : Poly (fun q : List α × List α =>
      (q.1.map (tag (α := α)), q.2.map (tag (α := α)))) :=
    hmap₁.pair hmap₂
  have hzip : Poly (fun q : List α × List α =>
      zipSafe (false, d₀) (false, d₀)
        (q.1.map (tag (α := α)), q.2.map (tag (α := α)))) :=
    hpair.compose (Easy.zipSafe (false, d₀) (false, d₀)).poly
  have hgood : Poly (fun l : List ((Bool × α) × (Bool × α)) =>
      l.map (pairGood R)) :=
    Poly.maps _ (pairGood_poly_gen hR)
  exact (hzip.compose hgood).compose allTrue_poly

theorem listEqGen_iff {α : Type} {R : α → α → Bool}
    (hR : ∀ a b : α, R a b = true ↔ a = b) (d₀ : α) (xs ys : List α) :
    listEqGen R d₀ (xs, ys) = true ↔ xs = ys := by
  unfold listEqGen
  rw [allTrue_true_iff]
  have hmap : (∀ b ∈ (zipSafe (false, d₀) (false, d₀)
        (xs.map tag, ys.map tag)).map (pairGood R), b = true) ↔
      ∀ p ∈ zipSafe (false, d₀) (false, d₀) (xs.map tag, ys.map tag),
        pairGood R p = true := by
    simp only [List.mem_map]
    constructor
    · intro h p hp
      exact h _ ⟨p, hp, rfl⟩
    · intro h b hb
      obtain ⟨p, hp, rfl⟩ := hb
      exact h p hp
  rw [hmap]
  exact zipSafe_tagged_all_iff hR d₀ xs ys

/-! ## Level-by-level equality tests for `Incidence.Key` -/

def boolEq (q : Bool × Bool) : Bool := decide (q.1 = q.2)

theorem boolEq_poly : Poly boolEq := (Easy.finite _).poly

theorem boolEq_iff (a b : Bool) : boolEq (a, b) = true ↔ a = b := by
  simp [boolEq]

def unitEqPair (_q : Unit × Unit) : Bool := true
def unitEq (_a _b : Unit) : Bool := true

theorem unitEq_poly : Poly (fun q : Unit × Unit => unitEq q.1 q.2) :=
  (Easy.const true).poly

theorem unitEq_iff (a b : Unit) : unitEq a b = true ↔ a = b := by
  simp [unitEq, Subsingleton.elim a b]

/-- Tally equality (lists of `Unit`). -/
def tallyEq : Tally × Tally → Bool := listEqGen unitEq ()

theorem tallyEq_poly : Poly tallyEq :=
  listEqGen_poly unitEq_poly

theorem tallyEq_iff (a b : Tally) : tallyEq (a, b) = true ↔ a = b :=
  listEqGen_iff unitEq_iff () a b

/-- Letter-key equality component: `(tally index, prefix bits, bit)`. -/
def bitKeyEq : Incidence.BitKey × Incidence.BitKey → Bool :=
  pairEq tallyEq (pairEq boolListEq boolEq)

theorem bitKeyEq_poly : Poly bitKeyEq :=
  pairEq_poly tallyEq_poly (pairEq_poly boolListEq_poly boolEq_poly)

theorem bitKeyEq_iff (a b : Incidence.BitKey) :
    bitKeyEq (a, b) = true ↔ a = b :=
  pairEq_iff tallyEq_iff
    (pairEq_iff boolListEq_iff boolEq_iff) a b

def actBitListEq : List (Tally × Incidence.BitKey) × List (Tally × Incidence.BitKey) → Bool :=
  listEqGen (fun a b => pairEq tallyEq bitKeyEq (a, b)) (tally 0, (tally 0, [], false))

theorem actBitListEq_poly : Poly actBitListEq :=
  listEqGen_poly (show Poly (fun q : (Tally × Incidence.BitKey) × (Tally × Incidence.BitKey) => pairEq tallyEq bitKeyEq (q.1, q.2)) from pairEq_poly tallyEq_poly bitKeyEq_poly)

theorem actBitListEq_iff (a b : List (Tally × Incidence.BitKey)) :
    actBitListEq (a, b) = true ↔ a = b :=
  listEqGen_iff (fun x y => pairEq_iff tallyEq_iff bitKeyEq_iff x y) _ a b

def inactBitListEq : List (Tally × List Bool) × List (Tally × List Bool) → Bool :=
  listEqGen (fun a b => pairEq tallyEq boolListEq (a, b)) (tally 0, [])

theorem inactBitListEq_poly : Poly inactBitListEq :=
  listEqGen_poly (show Poly (fun q : (Tally × List Bool) × (Tally × List Bool) => pairEq tallyEq boolListEq (q.1, q.2)) from pairEq_poly tallyEq_poly boolListEq_poly)

theorem inactBitListEq_iff (a b : List (Tally × List Bool)) :
    inactBitListEq (a, b) = true ↔ a = b :=
  listEqGen_iff (fun x y => pairEq_iff tallyEq_iff boolListEq_iff x y) _ a b

/-- Row-key equality: the full `Incidence.Enc Incidence.BitKey`. -/
def rowKeyEq : Incidence.RowKey × Incidence.RowKey → Bool :=
  pairEq tallyEq (pairEq boolListEq
    (pairEq boolListEq (pairEq actBitListEq inactBitListEq)))

theorem rowKeyEq_poly : Poly rowKeyEq :=
  pairEq_poly tallyEq_poly (pairEq_poly boolListEq_poly
    (pairEq_poly boolListEq_poly
      (pairEq_poly actBitListEq_poly inactBitListEq_poly)))

theorem rowKeyEq_iff (a b : Incidence.RowKey) :
    rowKeyEq (a, b) = true ↔ a = b :=
  pairEq_iff tallyEq_iff (pairEq_iff boolListEq_iff
    (pairEq_iff boolListEq_iff
      (pairEq_iff actBitListEq_iff inactBitListEq_iff))) a b

/-- Row (nested word) equality. -/
def rowEq : Incidence.Row × Incidence.Row → Bool :=
  listEqGen (fun a b => boolListEq (a, b)) []

theorem rowEq_poly : Poly rowEq := listEqGen_poly (show Poly (fun q : List Bool × List Bool => boolListEq (q.1, q.2)) from boolListEq_poly)

theorem rowEq_iff (a b : Incidence.Row) : rowEq (a, b) = true ↔ a = b :=
  listEqGen_iff boolListEq_iff [] a b

def activeListEq : List (Tally × Incidence.RowKey) × List (Tally × Incidence.RowKey) → Bool :=
  listEqGen (fun a b => pairEq tallyEq rowKeyEq (a, b)) (tally 0, (tally 0, [], [], [], []))

theorem activeListEq_poly : Poly activeListEq :=
  listEqGen_poly (show Poly (fun q : (Tally × Incidence.RowKey) × (Tally × Incidence.RowKey) => pairEq tallyEq rowKeyEq (q.1, q.2)) from pairEq_poly tallyEq_poly rowKeyEq_poly)

theorem activeListEq_iff (a b : List (Tally × Incidence.RowKey)) :
    activeListEq (a, b) = true ↔ a = b :=
  listEqGen_iff (fun x y => pairEq_iff tallyEq_iff rowKeyEq_iff x y) _ a b

def inactiveListEq : List (Tally × Incidence.Row) × List (Tally × Incidence.Row) → Bool :=
  listEqGen (fun a b => pairEq tallyEq rowEq (a, b)) (tally 0, [])

theorem inactiveListEq_poly : Poly inactiveListEq :=
  listEqGen_poly (show Poly (fun q : (Tally × Incidence.Row) × (Tally × Incidence.Row) => pairEq tallyEq rowEq (q.1, q.2)) from pairEq_poly tallyEq_poly rowEq_poly)

theorem inactiveListEq_iff (a b : List (Tally × Incidence.Row)) :
    inactiveListEq (a, b) = true ↔ a = b :=
  listEqGen_iff (fun x y => pairEq_iff tallyEq_iff rowEq_iff x y) _ a b

/-- **The Poly equality on `Incidence.Key × Incidence.Key`.** -/
def keyEq : Incidence.Key × Incidence.Key → Bool :=
  pairEq activeListEq inactiveListEq

theorem keyEq_poly : Poly keyEq :=
  pairEq_poly activeListEq_poly inactiveListEq_poly

/-- Coded equality is exact on all coded keys. -/
theorem keyEq_iff (a b : Incidence.Key) : keyEq (a, b) = true ↔ a = b :=
  pairEq_iff activeListEq_iff inactiveListEq_iff a b

/-! ## Coordinate recovery -/

theorem tally_inj {a b : ℕ} (h : tally a = tally b) : a = b := by
  have h2 := congrArg List.length h
  simpa using h2

theorem ofFn_bool_inj' {n : ℕ} {a b : Fin n → Bool}
    (h : List.ofFn a = List.ofFn b) : a = b := by
  funext i
  have h2 := congrArg (fun l : List Bool => l[i.val]?) h
  simp only [List.getElem?_ofFn, Fin.isLt, ↓reduceDIte, Option.some.injEq] at h2
  exact h2

theorem mem_coords_iff {P : Fin h → Prop} [DecidablePred P]
    {j : {i // P i}} : j ∈ Incidence.coords P ↔ P j.val := by
  constructor
  · intro hj
    unfold Incidence.coords at hj
    obtain ⟨a, -, hj2⟩ := List.mem_filterMap.mp hj
    by_cases hPa : P a
    · simp only [hPa, ↓reduceDIte, Option.some.injEq] at hj2
      have : j.val = a := by
        have h3 := congrArg Subtype.val hj2
        simpa using h3.symm
      rw [this]
      exact hPa
    · simp [hPa] at hj2
  · intro _
    exact Incidence.mem_coords j

/-- Tally-index membership in a coordinate list characterises the predicate. -/
theorem mem_tally_map_coords {P : Fin h → Prop} [DecidablePred P] (i : Fin h) :
    tally i.val ∈ (Incidence.coords P).map (fun j => tally j.val.val) ↔ P i := by
  simp only [List.mem_map]
  constructor
  · rintro ⟨j, hj, hjeq⟩
    have hPj : P j.val := mem_coords_iff.mp hj
    have hval : j.val.val = i.val := tally_inj hjeq
    have : j.val = i := Fin.ext hval
    rw [this] at hPj
    exact hPj
  · intro hPi
    exact ⟨⟨i, hPi⟩, Incidence.mem_coords ⟨i, hPi⟩, rfl⟩

/-- Per-coordinate recovery from an equality of pair maps over one list. -/
theorem pairMap_apply_eq {α β γ : Type} {l : List α} {enc : α → γ}
    {u v : α → β}
    (hmap : l.map (fun j => (enc j, u j)) = l.map (fun j => (enc j, v j)))
    (henc : ∀ {a b : α}, enc a = enc b → a = b)
    {j : α} (hj : j ∈ l) : u j = v j := by
  have hmem : (enc j, u j) ∈ l.map (fun j => (enc j, v j)) := by
    rw [← hmap]
    exact List.mem_map.mpr ⟨j, hj, rfl⟩
  obtain ⟨j', -, heq⟩ := List.mem_map.mp hmem
  have hjj : j' = j := henc (congrArg Prod.fst heq)
  subst hjj
  exact (congrArg Prod.snd heq).symm

theorem subtype_tally_inj {P : Fin h → Prop} {a b : {i // P i}}
    (heq : tally a.val.val = tally b.val.val) : a = b :=
  Subtype.ext (Fin.ext (tally_inj heq))

/-- Row injectivity. -/
theorem row_inj {x y : FarRectangles.Word h k}
    (heq : Incidence.row x = Incidence.row y) : x = y := by
  funext i
  apply ofFn_bool_inj'
  have h2 := congrArg (fun l : Incidence.Row => l[i.val]?) heq
  simp only [Incidence.row, List.getElem?_ofFn, Fin.isLt, ↓reduceDIte,
    Option.some.injEq] at h2
  exact h2

/-- Letter-key (`bits`) injectivity. -/
theorem bits_inj {a b : LetterRectangles.Key k}
    (heq : Incidence.bits a = Incidence.bits b) : a = b := by
  obtain ⟨i, pre₁, ob₁⟩ := a
  obtain ⟨j, pre₂, ob₂⟩ := b
  simp only [Incidence.bits, Prod.mk.injEq] at heq
  obtain ⟨h1, h2, h3⟩ := heq
  have hij : i = j := Fin.ext (tally_inj h1)
  subst hij
  have hpre : pre₁ = pre₂ := ofFn_bool_inj' h2
  subst hpre
  subst h3
  rfl

/-- Support of a far key is recovered from the inactive tally list of its row key. -/
theorem farSupport_eq_of_rowKey_eq {q₁ q₂ : FarRectangles.Key h p k hp}
    (heq : Incidence.rowKey q₁ = Incidence.rowKey q₂) :
    q₁.1.val = q₂.1.val := by
  have hin : (Incidence.rowKey q₁).2.2.2.2 = (Incidence.rowKey q₂).2.2.2.2 :=
    congrArg (fun t : Incidence.RowKey => t.2.2.2.2) heq
  have mem₁ : ∀ i : Fin h,
      tally i.val ∈ (Incidence.rowKey q₁).2.2.2.2.map Prod.fst ↔ i ∉ q₁.1.val := by
    intro i
    have hform : (Incidence.rowKey q₁).2.2.2.2.map Prod.fst =
        (Incidence.coords (fun i => i ∉ q₁.1.val)).map (fun j => tally j.val.val) := by
      simp [Incidence.rowKey, List.map_map]
    rw [hform]
    exact mem_tally_map_coords i
  have mem₂ : ∀ i : Fin h,
      tally i.val ∈ (Incidence.rowKey q₂).2.2.2.2.map Prod.fst ↔ i ∉ q₂.1.val := by
    intro i
    have hform : (Incidence.rowKey q₂).2.2.2.2.map Prod.fst =
        (Incidence.coords (fun i => i ∉ q₂.1.val)).map (fun j => tally j.val.val) := by
      simp [Incidence.rowKey, List.map_map]
    rw [hform]
    exact mem_tally_map_coords i
  ext i
  have hiff : (i ∉ q₁.1.val) ↔ (i ∉ q₂.1.val) := by
    rw [← mem₁ i, ← mem₂ i, hin]
  exact not_iff_not.mp hiff

/-- `rowKey` is injective on far keys. -/
theorem rowKey_inj {q₁ q₂ : FarRectangles.Key h p k hp}
    (heq : Incidence.rowKey q₁ = Incidence.rowKey q₂) : q₁ = q₂ := by
  have hsup : q₁.1 = q₂.1 :=
    Subtype.ext (farSupport_eq_of_rowKey_eq heq)
  obtain ⟨sup₁, ⟨a₁, b₁⟩, act₁, inact₁⟩ := q₁
  obtain ⟨sup₂, ⟨a₂, b₂⟩, act₂, inact₂⟩ := q₂
  simp only [] at hsup
  subst hsup
  simp only [Incidence.rowKey, Prod.mk.injEq] at heq
  obtain ⟨-, h1, h2, hact, hinact⟩ := heq
  have ha : a₁ = a₂ := ofFn_bool_inj' h1
  subst ha
  have hb : b₁ = b₂ := ofFn_bool_inj' h2
  subst hb
  have hactf : act₁ = act₂ := by
    funext j
    apply bits_inj
    exact pairMap_apply_eq hact (fun hh => subtype_tally_inj hh)
      (Incidence.mem_coords j)
  subst hactf
  have hinactf : inact₁ = inact₂ := by
    funext j
    apply ofFn_bool_inj'
    exact pairMap_apply_eq hinact (fun hh => subtype_tally_inj hh)
      (Incidence.mem_coords j)
  subst hinactf
  rfl

/-- Support of a label key is recovered from the active tally list of its coded key. -/
theorem labelSupport_eq_of_key_eq {r s : FarRectangles.LabelKey h p k hp}
    (heq : Incidence.key r = Incidence.key s) : r.1.val = s.1.val := by
  have h1 : (Incidence.key r).1.map Prod.fst = (Incidence.key s).1.map Prod.fst := by
    rw [heq]
  have mem₁ : ∀ i : Fin h,
      tally i.val ∈ (Incidence.key r).1.map Prod.fst ↔ i ∈ r.1.val := by
    intro i
    have hform : (Incidence.key r).1.map Prod.fst =
        (Incidence.coords (fun i => i ∈ r.1.val)).map (fun j => tally j.val.val) := by
      simp [Incidence.key, List.map_map]
    rw [hform]
    exact mem_tally_map_coords i
  have mem₂ : ∀ i : Fin h,
      tally i.val ∈ (Incidence.key s).1.map Prod.fst ↔ i ∈ s.1.val := by
    intro i
    have hform : (Incidence.key s).1.map Prod.fst =
        (Incidence.coords (fun i => i ∈ s.1.val)).map (fun j => tally j.val.val) := by
      simp [Incidence.key, List.map_map]
    rw [hform]
    exact mem_tally_map_coords i
  ext i
  rw [← mem₁ i, ← mem₂ i, h1]

/-- `Incidence.key` is injective on actual label keys. -/
theorem key_inj {r s : FarRectangles.LabelKey h p k hp}
    (heq : Incidence.key r = Incidence.key s) : r = s := by
  have hsup : r.1 = s.1 := Subtype.ext (labelSupport_eq_of_key_eq heq)
  obtain ⟨supr, fr, gr⟩ := r
  obtain ⟨sups, fs, gs⟩ := s
  simp only [] at hsup
  subst hsup
  have h1 : (Incidence.key ⟨supr, fr, gr⟩).1 = (Incidence.key ⟨supr, fs, gs⟩).1 :=
    congrArg Prod.fst heq
  have h2 : (Incidence.key ⟨supr, fr, gr⟩).2 = (Incidence.key ⟨supr, fs, gs⟩).2 :=
    congrArg Prod.snd heq
  simp only [Incidence.key] at h1 h2
  have hfr : fr = fs := by
    funext j
    apply rowKey_inj
    exact pairMap_apply_eq h1 (fun hh => subtype_tally_inj hh)
      (Incidence.mem_coords j)
  subst hfr
  have hgr : gr = gs := by
    funext j
    apply row_inj
    exact pairMap_apply_eq h2 (fun hh => subtype_tally_inj hh)
      (Incidence.mem_coords j)
  subst hgr
  rfl

theorem key_eq_iff {r s : FarRectangles.LabelKey h p k hp} :
    Incidence.key r = Incidence.key s ↔ r = s :=
  ⟨key_inj, fun hh => by subst hh; rfl⟩

/-- **Main theorem**: the Poly test recognises semantic label-key equality. -/
theorem keyEq_labelKey_iff {r s : FarRectangles.LabelKey h p k hp} :
    keyEq (Incidence.key r, Incidence.key s) = true ↔ r = s := by
  rw [keyEq_iff]
  exact key_eq_iff

#print axioms keyEq_poly
#print axioms keyEq_iff
#print axioms keyEq_labelKey_iff

end
end AdaptiveTape.StrokeMinor.FindKey39
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
