/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import IntegerFactoring.DyadicRoots
import IntegerFactoring.FactoringScheduleMachine
import IntegerFactoring.RootLogObservations
import ToTuring.Lib.Int
import ToTuring.Lib.List1
import ToTuring.Lib.List2

namespace IntegerFactoring

open Groundwork

private theorem optionMapM_eq {α β : Type} (f : α → Option β) (xs : List α) :
    xs.mapM f = if (xs.map f).all Option.isSome then some ((xs.map f).filterMap id) else none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.mapM_cons, ih]
    cases h : f x with
    | none => simp [h, Bind.bind, Option.bind]
    | some y =>
      by_cases hs : (xs.map f).all Option.isSome
      · simp [h, hs, Bind.bind, Option.bind, Pure.pure]
      · simp [h, hs, Bind.bind, Option.bind]

/-- Compile a checked traversal by evaluating the entries once and checking
that each entry succeeded. Groundwork's list map preserves their order. -/
theorem optionMapM_polyT {α β γ : Type} [Enc α] [Enc β] [Enc γ]
    {f : α → β → Option γ} {xs : α → List β}
    (hf : PolyT (fun p : α × β => f p.1 p.2)) (hxs : PolyT xs) :
    PolyT (fun p => (xs p).mapM (f p)) := by
  let values := fun p => (xs p).map (f p)
  have hv : PolyT values := PolyT.map (f := f) hf hxs
  have entry := PolyT.snd (PolyT.id' (α := α × Option γ))
  have hall : PolyT (fun p => (values p).all Option.isSome) :=
    PolyT.all (f := fun (_ : α) v => v.isSome) (PolyT.optionIsSome entry) hv
  have hs : PolyT (fun p => (values p).filterMap id) :=
    PolyT.filterMap (f := fun (_ : α) option => option) entry hv
  exact (PolyT.ite' (PolyT.decide_eq_true hall) (PolyT.some' hs) (PolyT.const none)).congr
    (fun p => (optionMapM_eq (f p) (xs p)).symm)

/-- The two schedules pay for the list length and the precision of the
initial brackets. The width is encoded in binary. -/
theorem candidateInitialBrackets_polyT :
    PolyT (fun p : List Bool × Nat × Bool × List Bool =>
      candidateInitialBrackets p.1.length p.2.1 p.2.2.1 p.2.2.2.length) := by
  let P := List Bool × Nat × Bool × List Bool
  have input := PolyT.id' (α := P × Nat)
  have context := PolyT.fst input
  have degree := PolyT.fst context
  have width := PolyT.natCast (PolyT.fst (PolyT.snd context))
  have flags := PolyT.snd (PolyT.snd context)
  have upper := PolyT.ite' (PolyT.decide_eq_true (PolyT.fst flags)) (PolyT.const 2) (PolyT.const 1)
  have denom := PolyT.two_pow (Unary.of_length (PolyT.snd flags))
  have center := PolyT.natCast (PolyT.mul (PolyT.add (PolyT.mul (PolyT.const 2) (PolyT.snd input)) upper) denom)
  have scale := PolyT.mul (PolyT.const 4) (PolyT.length degree)
  have hentry : PolyT (fun p : P × Nat =>
      candidateInitialBracket p.1.1.length p.1.2.1 p.1.2.2.1 p.2 p.1.2.2.2.length) :=
    (PolyT.prodMk (PolyT.mulZ width (PolyT.subZ center (PolyT.natCast scale))) (PolyT.prodMk
      (PolyT.mulZ width (PolyT.addZ center (PolyT.natCast scale))) (PolyT.mul scale denom))).congr
      (fun _ => rfl)
  exact PolyT.map (f := fun (p : P) j => candidateInitialBracket p.1.length p.2.1 p.2.2.1 j p.2.2.2.length)
    hentry (PolyT.range (Unary.of_length (PolyT.fst PolyT.id')))

set_option maxHeartbeats 1000000 in
/-- Generate initial brackets directly from the encoded cofactor and the
field selector, using the fixed degree, width, and radius schedule. -/
theorem factoringInitialBrackets_polyT :
    PolyT (fun p : Nat × Bool => candidateInitialBrackets
      (factoringDegree (factoringLog p.1)) (factoringWidth (factoringLog p.1)) p.2
      (factoringBracketBits (factoringLog p.1))) := by
  let arg (p : Nat × Bool) : List Bool × Nat × Bool × List Bool :=
    (List.replicate (factoringDegree (factoringLog p.1)) true, factoringWidth (factoringLog p.1), p.2,
      List.replicate (factoringBracketBits (factoringLog p.1)) true)
  have input := PolyT.id' (α := Nat × Bool)
  have number := PolyT.fst input
  have hdegree : PolyT (fun p : Nat × Bool => List.replicate (factoringDegree (factoringLog p.1)) true) :=
    boolSlots_polyT (factoringInputDegree_unary.comp number)
  have hradius : PolyT (fun p : Nat × Bool => List.replicate (factoringBracketBits (factoringLog p.1)) true) :=
    boolSlots_polyT (factoringInputBracketBits_unary.comp number)
  have hwidth : PolyT (fun p : Nat × Bool => factoringWidth (factoringLog p.1)) :=
    PolyT.comp (f := fun n => factoringWidth (factoringLog n)) factoringInputWidth_polyT number
  have harg : PolyT arg := PolyT.prodMk hdegree (PolyT.prodMk hwidth (PolyT.prodMk (PolyT.snd input) hradius))
  exact (PolyT.comp candidateInitialBrackets_polyT harg).congr fun p => by simp [arg]

private theorem nat_bound_of_length {n B : ℕ} (h : len n ≤ B) : n ≤ 2 ^ B := by
  rw [len_nat] at h
  exact (Nat.lt_size_self n).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem int_bound_of_length {z : ℤ} {B : ℕ} (h : len z ≤ B) : z.natAbs ≤ 2 ^ B := by
  rw [len_int] at h
  exact (Nat.lt_size_self z.natAbs).le.trans (Nat.pow_le_pow_right (by decide) (by omega))

private abbrev ClearedHornerInput := Int × Nat × List Int

private def clearedHornerBits (b : Nat) : Nat := (b + b + 2) * b + 1

private theorem clearedHornerBits_pb : PB clearedHornerBits :=
  (((PB.id'.add PB.id').add (PB.const 2)).mul PB.id').add (PB.const 1)

private theorem clearedHornerSuffix_len (p : ClearedHornerInput) (k : Nat) :
    len (clearedHorner p.1 p.2.1 (p.2.2.drop k)) ≤ 6 * clearedHornerBits (len p) + 9 := by
  have hp : len p.1 ≤ len p ∧ len p.2.1 ≤ len p ∧ len p.2.2 ≤ len p := by
    obtain ⟨x, d, cs⟩ := p
    simp only [Prod.fst, Prod.snd, len_pair]
    omega
  have ha (c : ℤ) (hc : c ∈ p.2.2.drop k) : c.natAbs ≤ 2 ^ len p :=
    int_bound_of_length ((len_le_of_mem (List.mem_of_mem_drop hc)).trans hp.2.2)
  have hm : (p.2.2.drop k).length ≤ len p := by
    rw [List.length_drop]
    exact (Nat.sub_le _ _).trans ((length_le_len p.2.2).trans hp.2.2)
  let q := clearedHorner p.1 p.2.1 (p.2.2.drop k)
  obtain ⟨hv, hd⟩ := clearedHorner_bitBound p.1 p.2.1 (p.2.2.drop k) (len p) (len p)
    (int_bound_of_length hp.1) (nat_bound_of_length hp.2.1) ha hm
  have hval : q.1.natAbs.size ≤ clearedHornerBits (len p) := Nat.size_le.mpr hv
  have hden : q.2.size ≤ clearedHornerBits (len p) := Nat.size_le.mpr hd
  change len q ≤ 6 * clearedHornerBits (len p) + 9
  rw [show len q = len q.1 + len q.2 + 2 from len_pair q.1 q.2, len_int, len_nat]
  omega

private abbrev ClearedHornerTick := ClearedHornerInput × Int × (Int × Nat)

private theorem clearedHornerTick_polyT : PolyT (fun p : ClearedHornerTick =>
    clearedHornerStep p.1.1 p.1.2.1 p.2.1 p.2.2) := by
  have input := PolyT.id' (α := ClearedHornerTick)
  have context := PolyT.fst input
  have state := PolyT.snd (PolyT.snd input)
  have coefficient := PolyT.fst (PolyT.snd input)
  have denominator := PolyT.mul (PolyT.fst (PolyT.snd context)) (PolyT.snd state)
  exact PolyT.prodMk (PolyT.addZ (PolyT.mulZ coefficient (PolyT.natCast denominator))
    (PolyT.mulZ (PolyT.fst context) (PolyT.fst state))) denominator

theorem clearedHorner_polyT : PolyT (fun p : ClearedHornerInput => clearedHorner p.1 p.2.1 p.2.2) :=
  (PolyT.foldr (l := fun p : ClearedHornerInput => p.2.2)
    (g := fun p a s => clearedHornerStep p.1 p.2.1 a s)
    (PolyT.snd (PolyT.snd (PolyT.id' (α := ClearedHornerInput))))
    (PolyT.const ((0, 1) : Int × Nat)) clearedHornerTick_polyT
    ⟨_, ((PB.const 6).mul clearedHornerBits_pb).add (PB.const 9), clearedHornerSuffix_len⟩).congr
    (fun _ => rfl)

theorem clearedValue_polyT : PolyT (fun p : ℤ × ℕ × List ℤ => clearedValue p.1 p.2.1 p.2.2) :=
  PolyT.fst clearedHorner_polyT

private theorem oppositeSigns_polyT : PolyT (fun p : Int × Int => decide (oppositeSigns p.1 p.2)) := by
  have input := PolyT.id' (α := Int × Int)
  have left := PolyT.fst input
  have right := PolyT.snd input
  exact PolyT.decide_or
    (PolyT.decide_and (PolyT.decide_ltZ left (PolyT.const 0)) (PolyT.decide_ltZ (PolyT.const 0) right))
    (PolyT.decide_and (PolyT.decide_ltZ (PolyT.const 0) left) (PolyT.decide_ltZ right (PolyT.const 0)))

private abbrev BracketInput := List Int × DyadicBracket

private theorem bracketLeftValue_polyT : PolyT (fun p : BracketInput => clearedValue p.2.1 p.2.2.2 p.1) := by
  have input := PolyT.id' (α := BracketInput)
  have bracket := PolyT.snd input
  exact (PolyT.comp clearedValue_polyT (PolyT.prodMk (PolyT.fst bracket)
    (PolyT.prodMk (PolyT.snd (PolyT.snd bracket)) (PolyT.fst input)))).congr (fun _ => rfl)

private theorem bracketRightValue_polyT : PolyT (fun p : BracketInput => clearedValue p.2.2.1 p.2.2.2 p.1) := by
  have input := PolyT.id' (α := BracketInput)
  have tail := PolyT.snd (PolyT.snd input)
  exact (PolyT.comp clearedValue_polyT (PolyT.prodMk (PolyT.fst tail)
    (PolyT.prodMk (PolyT.snd tail) (PolyT.fst input)))).congr (fun _ => rfl)

theorem checkRootBracket_polyT : PolyT (fun p : BracketInput => checkRootBracket p.1 p.2) := by
  have input := PolyT.id' (α := BracketInput)
  have bracket := PolyT.snd input
  have left := PolyT.fst bracket
  have right := PolyT.fst (PolyT.snd bracket)
  have denom := PolyT.snd (PolyT.snd bracket)
  have invalid := PolyT.decide_or (PolyT.decide_eq denom (PolyT.const 0)) (PolyT.decide_ltZ right left)
  have singleton {endpt : BracketInput → Int} (h : PolyT endpt) :=
    PolyT.some' (PolyT.prodMk h (PolyT.prodMk h denom))
  have l := bracketLeftValue_polyT
  have r := bracketRightValue_polyT
  have sign := PolyT.comp oppositeSigns_polyT (PolyT.prodMk l r)
  exact (PolyT.ite' invalid (PolyT.const (none : Option DyadicBracket))
    (PolyT.ite' (PolyT.decide_eq l (PolyT.const 0)) (singleton left)
      (PolyT.ite' (PolyT.decide_eq r (PolyT.const 0)) (singleton right)
        (PolyT.ite' sign (PolyT.some' bracket) (PolyT.const none))))).congr
    (fun ⟨_, _, _, _⟩ => rfl)

private theorem bracketMidValue_polyT : PolyT (fun p : BracketInput =>
    clearedValue (p.2.1 + p.2.2.1) (2 * p.2.2.2) p.1) := by
  have input := PolyT.id' (α := BracketInput)
  have bracket := PolyT.snd input
  have tail := PolyT.snd bracket
  exact (PolyT.comp clearedValue_polyT (PolyT.prodMk (PolyT.addZ (PolyT.fst bracket) (PolyT.fst tail))
    (PolyT.prodMk (PolyT.mul (PolyT.const 2) (PolyT.snd tail)) (PolyT.fst input)))).congr (fun _ => rfl)

theorem bisectBracket_polyT : PolyT (fun p : BracketInput => bisectBracket p.1 p.2) := by
  have bracket := PolyT.snd (PolyT.id' (α := BracketInput))
  have left := PolyT.fst bracket
  have right := PolyT.fst (PolyT.snd bracket)
  have midpoint := PolyT.addZ left right
  have denom := PolyT.mul (PolyT.const 2) (PolyT.snd (PolyT.snd bracket))
  have m := bracketMidValue_polyT
  have sign := PolyT.comp oppositeSigns_polyT (PolyT.prodMk bracketLeftValue_polyT m)
  exact (PolyT.ite' (PolyT.decide_eq m (PolyT.const 0)) (PolyT.prodMk midpoint (PolyT.prodMk midpoint denom))
    (PolyT.ite' sign (PolyT.prodMk (PolyT.mulZ (PolyT.const 2) left) (PolyT.prodMk midpoint denom))
      (PolyT.prodMk midpoint (PolyT.prodMk (PolyT.mulZ (PolyT.const 2) right) denom)))).congr
    (fun ⟨_, _, _, _⟩ => rfl)

private abbrev RefineInput := List Int × List Bool × DyadicBracket

private theorem refineDyadicPrefix_len (p : RefineInput) (k : Nat) :
    len (refineDyadicBracket p.1 (p.2.1.take k) p.2.2) ≤ 18 * len p + 25 := by
  let B := len p
  let slots := p.2.1.take k
  let q := p.2.2
  have hlen : len p.2.1 ≤ B ∧ len q.1 ≤ B ∧ len q.2.1 ≤ B ∧ len q.2.2 ≤ B := by
    obtain ⟨cs, ticks, l, r, d⟩ := p
    dsimp only [B, q, Prod.fst, Prod.snd]
    simp only [len_pair]
    omega
  have hs : slots.length ≤ B := (List.length_take_le' _ _).trans ((length_le_len p.2.1).trans hlen.1)
  let out := refineDyadicBracket p.1 slots q
  obtain ⟨hl, hr⟩ := refineDyadicBracket_abs p.1 slots q (2 ^ B)
    (int_bound_of_length hlen.2.1) (int_bound_of_length hlen.2.2.1)
  have hd : out.2.2 ≤ 2 ^ slots.length * 2 ^ B := by
    rw [show out.2.2 = _ from refineDyadicBracket_den p.1 slots q]
    exact Nat.mul_le_mul_left _ (nat_bound_of_length hlen.2.2.2)
  have hsize (n : ℕ) (hn : n ≤ 2 ^ slots.length * 2 ^ B) : n.size ≤ 2 * B + 1 := by
    have hb : 2 ^ slots.length * 2 ^ B ≤ 2 ^ (2 * B) := by
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (by omega)
    apply Nat.size_le.mpr
    rw [pow_succ]
    have hpos := Nat.two_pow_pos (2 * B)
    have hle := hn.trans hb
    omega
  have hla : out.1.natAbs.size ≤ 2 * B + 1 := hsize _ hl
  have hra : out.2.1.natAbs.size ≤ 2 * B + 1 := hsize _ hr
  have hda : out.2.2.size ≤ 2 * B + 1 := hsize _ hd
  change len out ≤ 18 * B + 25
  rw [show len out = len out.1 + (len out.2.1 + len out.2.2 + 2) + 2 by
    exact (len_pair out.1 out.2).trans (by rw [len_pair out.2.1 out.2.2]), len_int, len_int, len_nat]
  omega

private abbrev RefineTick := RefineInput × DyadicBracket × Bool

private theorem refineTick_polyT : PolyT (fun p : RefineTick => bisectBracket p.1.1 p.2.1) :=
  let input := PolyT.id' (α := RefineTick)
  (PolyT.comp bisectBracket_polyT (PolyT.prodMk (PolyT.fst (PolyT.fst input))
    (PolyT.fst (PolyT.snd input)))).congr (fun _ => rfl)

set_option maxHeartbeats 1000000 in
theorem refineDyadicBracket_polyT : PolyT (fun p : RefineInput => refineDyadicBracket p.1 p.2.1 p.2.2) := by
  have tail := PolyT.snd (PolyT.id' (α := RefineInput))
  have hfold : PolyT (fun p : RefineInput =>
      p.2.1.foldl (fun s _ => bisectBracket p.1 s) p.2.2) :=
    PolyT.foldl (l := fun p : RefineInput => p.2.1) (a := fun p => p.2.2)
      (g := fun p s _ => bisectBracket p.1 s) (PolyT.fst tail) (PolyT.snd tail) refineTick_polyT
      ⟨_, ((PB.const 18).mul PB.id').add (PB.const 25), refineDyadicPrefix_len⟩
  exact hfold.congr (fun _ => rfl)

theorem refineRootBracket_polyT : PolyT (fun p : RefineInput => refineRootBracket p.1 p.2.1 p.2.2) := by
  have input := PolyT.id' (α := RefineInput)
  have hcheck := PolyT.comp checkRootBracket_polyT (PolyT.prodMk (PolyT.fst input) (PolyT.snd (PolyT.snd input)))
  have tick := PolyT.id' (α := RefineInput × DyadicBracket)
  have context := PolyT.fst tick
  have hbody := PolyT.comp refineDyadicBracket_polyT (PolyT.prodMk (PolyT.fst context)
    (PolyT.prodMk (PolyT.fst (PolyT.snd context)) (PolyT.snd tick)))
  exact (PolyT.optionElim (f := fun (p : RefineInput) q => some (refineDyadicBracket p.1 p.2.1 q))
    hcheck (PolyT.const none) (PolyT.some' hbody)).congr
    (fun p => by unfold refineRootBracket; cases checkRootBracket p.1 p.2.2 <;> rfl)

theorem refineRootBrackets_polyT :
    PolyT (fun p : List Int × List Bool × List DyadicBracket => refineRootBrackets p.1 p.2.1 p.2.2) := by
  let P := List Int × List Bool × List DyadicBracket
  have input := PolyT.id' (α := P × DyadicBracket)
  have context := PolyT.fst input
  have refineOne : PolyT (fun q : P × DyadicBracket => refineRootBracket q.1.1 q.1.2.1 q.2) :=
    (PolyT.comp refineRootBracket_polyT (PolyT.prodMk (PolyT.fst context) (PolyT.prodMk
      (PolyT.fst (PolyT.snd context)) (PolyT.snd input)))).congr (fun _ => rfl)
  exact optionMapM_polyT (f := fun (p : P) q => refineRootBracket p.1 p.2.1 q)
    refineOne (PolyT.snd (PolyT.snd (PolyT.id' (α := P))))

theorem factoringRefinedBrackets_polyT :
    PolyT (fun p : Nat × List Int × Bool × List Bool => factoringRefinedBrackets p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  let P := Nat × List Int × Bool × List Bool
  have input := PolyT.id' (α := P)
  have tail := PolyT.snd input
  have flags := PolyT.snd tail
  have brackets := PolyT.comp factoringInitialBrackets_polyT (PolyT.prodMk (PolyT.fst input) (PolyT.fst flags))
  exact (PolyT.comp (f := fun p : List Int × List Bool × List DyadicBracket => refineRootBrackets p.1 p.2.1 p.2.2)
    refineRootBrackets_polyT (PolyT.prodMk (PolyT.fst tail) (PolyT.prodMk (PolyT.snd flags) brackets))).congr
    (fun _ => rfl)

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
