/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartLiveRegroup
import OAI.Computability.NearSquareRoot.BoundedProduct

/-! Read the slotted child's existing unary-width geometry header and produce the
unary schedules for the two native transposes. -/
namespace AdaptiveTape.InterchangeNativeChartRegroup

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.InterchangePivotHeader
open AdaptiveTape.MultiplierWorkDraft

abbrev UnarySpectator := Tally × Tally × Tally × Tally × Tally

def chartTallyMul (p : Tally × Tally) : Tally := (fill p.2 p.1).flatten

/-- Unary multiplication is charged to the generated rectangle, not a
polynomial in the size of the two dimension descriptors. -/
theorem chartTallyMul_bounded :
    BoundedTask (fun p : Tally × Tally => (p.1.length+1)*(p.2.length+1))
      (fun p => (p.1.length+1)*(p.2.length+1)) send (send ∘ chartTallyMul) := by
  let I := Tally × Tally
  let copies (p : I) := List.replicate p.1.length p.2
  let V (p : I) := (p.1.length+1)*(p.2.length+1)
  have emit := (generate (X := Tally))
  have run := emit.compose (Easy.flatten.on copies)
  have h (p : I) : size (copies p) = p.1.length*(size p.2+1)+1 := by
    have aux (n : ℕ) : size (List.replicate n p.2) = n*(size p.2+1)+1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul n]; omega
    exact aux _
  have out (p : I) : send (copies p).flatten = (send ∘ chartTallyMul) p := by
    simp [copies, chartTallyMul, fill_eq]
  have task := (BoundedTask.of_time run).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) out
  refine task.bound 8 12 ?_ ?_
  all_goals
    intro p
    have a : size p.1 = 2*p.1.length+1 := size_tally _
    have b : size p.2 = 2*p.2.length+1 := size_tally _
    have c : size p = size p.1 + size p.2 + 1 := rfl
    first
    | change (p.1.length+1)*size p.2 + size (copies p) + 1 ≤ 8*(V p+1)
      rw [h, b]
      dsimp [V]
      nlinarith
    | change size p + ((p.1.length+1)*size p.2 + size (copies p)) + 1 ≤ 12*(V p+1)
      rw [h,c,a,b]
      dsimp [V]
      nlinarith

private theorem chartTallyMul_poly : Poly chartTallyMul := by
  have h : Poly (fun p : Tally × Tally => fill p.2 p.1) := by
    exact Easy.exchange.poly.compose
      (Poly.push ([] : Tally) () (Easy.fst (X := Tally) (Y := Unit)).poly)
  exact h.compose Easy.flatten.poly

@[simp] private theorem chartTallyMul_tally (x y : ℕ) :
    chartTallyMul (tally x, tally y) = tally (x * y) := by
  rw [chartTallyMul, fill_eq, tally_length, tallies]

private theorem tallyMul_length (p : Tally × Tally) :
    (chartTallyMul p).length = p.1.length * p.2.length := by
  have e (t : Tally) : tally t.length = t := by
    induction t with
    | nil => rfl
    | cons x xs ih => cases x; simp [tally, List.replicate_succ] at ih ⊢; exact ih
  obtain ⟨a,b⟩ := p
  have eq := chartTallyMul_tally a.length b.length
  rw [e a, e b] at eq
  simp [eq]

private def unaryPrefixSchedule (p : Tally × Tally × Tally × Tally) : PrefixSchedule :=
  ((p.2.1, (p.2.2.2, p.2.2.1)), fill (chartTallyMul (p.2.2.1, p.2.2.2)) p.1)

private theorem unaryPrefixSchedule_bounded :
    let I := Tally × Tally × Tally × Tally
    let V (p : I) := 50 * (p.2.1.length + 1 + (p.1.length+1)*(p.2.2.1.length+1)*(p.2.2.2.length+1))
    BoundedTask V V (send : I → Tree) (send ∘ unaryPrefixSchedule) := by
  intro I V
  have prep : Easy (fun p : I => ((p.2.1,(p.2.2.2,p.2.2.1)), ((p.2.2.1,p.2.2.2),p.1))) := by fun_prop
  let left (p : I) := (p.2.1,(p.2.2.2,p.2.2.1))
  let prod (p : I) := chartTallyMul (p.2.2.1,p.2.2.2)
  have a := BoundedTask.of_time prep
  have b := ((chartTallyMul_bounded.on (fun p : I => (p.2.2.1,p.2.2.2))).left
    (fun p => send p.1)).right (fun p => send (left p))
  have rearrange : Easy (fun p : (Tally × (Tally × Tally)) × (Tally × Tally) =>
    (p.1,(p.2.2,p.2.1))) := by fun_prop
  have c := BoundedTask.of_time (rearrange.on (fun p : I => (left p,(prod p,p.1))))
  have d := (BoundedTask.of_time ((generate (X := Tally)).on (fun p : I => (p.1,prod p)))).right
    (fun p => send (left p))
  have run := ((a.compose b).compose c).compose d
  have run' := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := send ∘ unaryPrefixSchedule) (fun p => by simp [unaryPrefixSchedule,fill_eq,left,prod])
  refine run'.mono ?_ ?_
  all_goals
    intro p
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    have cs {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    simp only [V,left,prod,cs,sp,size_prod,size_tally,tallyMul_length,max_le_iff]
    repeat' apply And.intro
    all_goals (ring_nf; omega)

private theorem unaryPrefixSchedule_poly : Poly unaryPrefixSchedule := by
  let P := Tally × Tally × Tally × Tally
  have out : Easy (fun p : P => (p.2.1, (p.2.2.2, p.2.2.1))) := by fun_prop
  have c : Easy (fun p : P => (p.2.2.1, p.2.2.2)) := by fun_prop
  have a : Poly (fun p : P => (chartTallyMul (p.2.2.1, p.2.2.2), p.1)) :=
    (c.poly.compose chartTallyMul_poly).pair Easy.fst.poly
  exact out.poly.pair (a.compose (Poly.push ([] : Tally) () (Easy.fst (X := Tally) (Y := Unit)).poly))

private def unarySpectatorSchedules (p : UnarySpectator) : PrefixSchedule × PrefixSchedule :=
  let (w, H, B, G, S) := p
  (unaryPrefixSchedule (B, w, H, chartTallyMul (G, chartTallyMul (H, S))),
    unaryPrefixSchedule (chartTallyMul (B, G), w, H, chartTallyMul (S, H)))

/-- Pair two bounded computations on a common encoded input. The first
output is parked while the second copy is consumed. -/
private theorem chartTaskPair {I X Y Z : Type} [Codec X] [Codec Y] [Codec Z]
    (x : I → X) (y : I → Y) (z : I → Z) {t s t' s' : I → ℕ}
    (a : BoundedTask t s (send ∘ x) (send ∘ y))
    (b : BoundedTask t' s' (send ∘ x) (send ∘ z)) :
    BoundedTask (fun i => size (x i) + t i + size (y i) + t' i)
      (fun i => 2*size (x i) + s i + size (x i) + s' i + size (y i))
      (send ∘ x) (fun i => send (y i,z i)) := by
  have dup := BoundedTask.of_time (Task.copy (send ∘ x))
  have run := (dup.compose (a.left (send ∘ x))).compose (b.right (send ∘ y))
  refine run.mono ?_ ?_
  · intro i
    change size (x i) + t i + (size (y i) + t' i) ≤ _
    omega
  · intro i
    change max (max (size (x i) + size (x i)) (s i + size (x i))) (s' i + size (y i)) ≤ _
    omega

private theorem unarySpectatorSchedules_bounded :
    let V (p : UnarySpectator) := p.1.length+1 +
      (p.2.1.length+1)^2*(p.2.2.1.length+1)*(p.2.2.2.1.length+1)*(p.2.2.2.2.length+1)
    BoundedTask (fun p => 3000*V p) (fun p => 3000*V p) send (send ∘ unarySpectatorSchedules) := by
  intro V
  let I := UnarySpectator
  let h (p : I) := p.2.1
  let b (p : I) := p.2.2.1
  let g (p : I) := p.2.2.2.1
  let s (p : I) := p.2.2.2.2
  let hs (p : I) := chartTallyMul (h p,s p)
  let ghs (p : I) := chartTallyMul (g p,hs p)
  let bg (p : I) := chartTallyMul (b p,g p)
  let sh (p : I) := chartTallyMul (s p,h p)
  have prep1 : Easy (fun p : I => ((p.2.2.1,p.1,p.2.1), (p.2.2.2.1,(p.2.1,p.2.2.2.2)))) := by fun_prop
  have a1 := BoundedTask.of_time prep1
  have m1 := ((chartTallyMul_bounded.on (fun p : I => (h p,s p))).right (fun p => send (g p))).right
    (fun p => send (b p,p.1,h p))
  have m2 := (chartTallyMul_bounded.on (fun p : I => (g p,hs p))).right (fun p => send (b p,p.1,h p))
  have assoc : Easy (fun p : (Tally × Tally × Tally) × Tally => (p.1.1,p.1.2.1,p.1.2.2,p.2)) := by fun_prop
  have a2 := BoundedTask.of_time (assoc.on (fun p : I => ((b p,p.1,h p),ghs p)))
  let x1 (p : I) := (b p,p.1,h p,ghs p)
  have first := (((a1.compose m1).compose m2).compose a2).compose (unaryPrefixSchedule_bounded.on x1)
  have prep2 : Easy (fun p : I => ((p.2.2.1,p.2.2.2.1),((p.1,p.2.1),(p.2.2.2.2,p.2.1)))) := by fun_prop
  have b1 := BoundedTask.of_time prep2
  have m3 := (chartTallyMul_bounded.on (fun p : I => (b p,g p))).left (fun p => send ((p.1,h p),(s p,h p)))
  have m4 := ((chartTallyMul_bounded.on (fun p : I => (s p,h p))).right (fun p => send (p.1,h p))).right
    (fun p => send (bg p))
  have assoc2 : Easy (fun p : Tally × ((Tally × Tally) × Tally) => (p.1,p.2.1.1,p.2.1.2,p.2.2)) := by fun_prop
  have b2 := BoundedTask.of_time (assoc2.on (fun p : I => (bg p,((p.1,h p),sh p))))
  let x2 (p : I) := (bg p,p.1,h p,sh p)
  have second := (((b1.compose m3).compose m4).compose b2).compose (unaryPrefixSchedule_bounded.on x2)
  have first' := first.mono (time' := fun p => 500*V p) (space' := fun p => 500*V p) (by
    intro p
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    have cs {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    simp only [V,x1,h,b,g,s,hs,ghs,cs,sp,size_prod,size_tally,tallyMul_length]
    ring_nf; omega) (by
    intro p
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    have cs {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    simp only [V,x1,h,b,g,s,hs,ghs,cs,sp,size_prod,size_tally,tallyMul_length,max_le_iff]
    repeat' apply And.intro
    all_goals (ring_nf; omega))
  have second' := second.mono (time' := fun p => 500*V p) (space' := fun p => 500*V p) (by
    intro p
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    have cs {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    simp only [V,x2,h,b,g,s,bg,sh,cs,sp,size_prod,size_tally,tallyMul_length]
    ring_nf; omega) (by
    intro p
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    have cs {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    simp only [V,x2,h,b,g,s,bg,sh,cs,sp,size_prod,size_tally,tallyMul_length,max_le_iff]
    repeat' apply And.intro
    all_goals (ring_nf; omega))
  have run := chartTaskPair id (unaryPrefixSchedule ∘ x1) (unaryPrefixSchedule ∘ x2) first' second'
  refine run.mono ?_ ?_
  all_goals
    intro p
    have rep (n : ℕ) (t : Tally) : size (List.replicate n t) = n*(size t+1)+1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul n]; omega
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    simp only [V,id_eq,Function.comp_apply,x1,h,b,g,s,hs,ghs,unaryPrefixSchedule,fill_eq,sp,size_prod,rep,size_tally,tallyMul_length]
    ring_nf; omega

private theorem unarySpectatorSchedules_eq (B G S w : ℕ) :
    unarySpectatorSchedules (tally w, tally (2 ^ w), tally B, tally G, tally S) =
      spectatorSchedules B G S w := by
  simp [unarySpectatorSchedules, unaryPrefixSchedule, spectatorSchedules, prefixSchedule, fill_eq]

private theorem shape_size_le (l : Tape) (hl : solid l) : size (shape l) ≤ 6*room l := by
  induction l with
  | nil => simp [shape]
  | cons a l ih =>
    obtain ⟨ha, hs⟩ := (solid_cons a l).mp hl
    have t := ih hs
    have p := wide l hs
    have h1 := Nat.mul_le_mul_right (room l) ha
    have h2 := Nat.le_mul_of_pos_right a p
    rw [shape_cons, size_cons, size_tally, tally_length, room_cons]
    omega

/-- Read the native slot width (as an exponent) and the three unary strip
shapes. Each intermediate expansion starts from the actual header fields. -/
theorem unarySpectator_task :
    let I := {q : ℕ × Tape × Tape × Tape // solid q.2.1 ∧ solid q.2.2.1 ∧ solid q.2.2.2}
    let V (q : I) := 100 * (q.val.1 + 2 ^ q.val.1 + room q.val.2.1 + room q.val.2.2.1 + room q.val.2.2.2 + 1)
    BoundedTask V V
        (fun q => header q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2)
        (fun q => send ((tally q.val.1, tally (2 ^ q.val.1), tally (room q.val.2.1),
          tally (room q.val.2.2.1), tally (room q.val.2.2.2)) : UnarySpectator)) := by
  intro I V
  let w (q : I) := tally q.val.1
  let b (q : I) := shape q.val.2.1
  let g (q : I) := shape q.val.2.2.1
  let z (q : I) := shape q.val.2.2.2
  let B (q : I) := tally (room q.val.2.1)
  let G (q : I) := tally (room q.val.2.2.1)
  let S (q : I) := tally (room q.val.2.2.2)
  have bt := Dims.unary.on (fun q : I => ⟨q.val.2.1, q.property.1⟩)
  have gt := Dims.unary.on (fun q : I => ⟨q.val.2.2.1, q.property.2.1⟩)
  have st := Dims.unary.on (fun q : I => ⟨q.val.2.2.2, q.property.2.2⟩)
  have stripTask := ((bt.left (fun q => send (g q, z q))).compose
    ((gt.left (fun q => send (z q))).right (fun q => send (B q)))).compose
      ((st.right (fun q => send (G q))).right (fun q => send (B q)))
  have strips := BoundedTask.of_time (stripTask.right (fun q => send (w q)))
  have dup := BoundedTask.of_time ((Task.copy (fun q => send (w q))).left (fun q => send (B q, G q, S q)))
  have pow := (unaryPowerOfTwo_bounded.on w).conform
    (output' := fun q : I => send (tally (2 ^ q.val.1))) (fun _ => rfl) (fun _ => rfl)
    (fun _ => rfl) (fun q => by simp only [w, tally_length])
  -- The width is retained while its unary power expands on the left.
  have move : Easy (fun p : (Tally × Tally) × (Tally × Tally × Tally) =>
      (p.1.2, (p.1.1, p.2))) := by fun_prop
  have pack : Easy (fun p : Tally × (Tally × (Tally × Tally × Tally)) =>
      (p.2.1, p.1, p.2.2)) := by fun_prop
  have hpack := BoundedTask.of_time (pack.on (fun q : I => (tally (2 ^ q.val.1),w q,B q,G q,S q)))
  have hpow := (pow.left (fun q => send (w q, B q,G q,S q))).compose hpack
  have hmove := (BoundedTask.of_time (move.on (fun q : I => ((w q,w q),(B q,G q,S q))))).compose hpow
  have pipeline := (strips.compose dup).compose hmove
  refine pipeline.mono ?_ ?_
  all_goals
    intro q
    have hb := shape_size_le q.val.2.1 q.property.1
    have hg := shape_size_le q.val.2.2.1 q.property.2.1
    have hz := shape_size_le q.val.2.2.2 q.property.2.2
    have countSize {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    have inputSize : (header q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2).count =
      size (w q,b q,g q,z q) := rfl
    simp only [V, Tree.count, countSize, w,b,g,z,B,G,S, size_prod, size_tally,tally_length,max_le_iff] at ⊢
    repeat' apply And.intro
    all_goals (ring_nf; omega)

theorem spectatorSchedules_task :
    let I := {q : ℕ × Tape × Tape × Tape // solid q.2.1 ∧ solid q.2.2.1 ∧ solid q.2.2.2}
    let V (q : I) := 100000 * (room q.val.2.1 * room q.val.2.2.1 * room q.val.2.2.2 *
      (2 ^ q.val.1 * 2 ^ q.val.1) + 1)
    BoundedTask V V (fun q => header q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2)
      (fun q => send (spectatorSchedules (room q.val.2.1) (room q.val.2.2.1) (room q.val.2.2.2) q.val.1)) := by
  intro I V
  have h := unarySpectator_task
  have hf := unarySpectatorSchedules_bounded
  have run := h.compose (hf.on (fun q : I =>
    (tally q.val.1, tally (2 ^ q.val.1), tally (room q.val.2.1),
      tally (room q.val.2.2.1), tally (room q.val.2.2.2))))
  have run' := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := fun q => send (spectatorSchedules (room q.val.2.1) (room q.val.2.2.1) (room q.val.2.2.2) q.val.1))
    (fun q => congrArg send (unarySpectatorSchedules_eq _ _ _ _))
  refine run'.mono ?_ ?_
  all_goals
    intro q
    let B := room q.val.2.1
    let G := room q.val.2.2.1
    let S := room q.val.2.2.2
    let H := 2 ^ q.val.1
    let N := B*G*S*(H*H)
    have b : 1 ≤ B := wide _ q.property.1
    have g : 1 ≤ G := wide _ q.property.2.1
    have s : 1 ≤ S := wide _ q.property.2.2
    have h : 1 ≤ H := Nat.two_pow_pos _
    have w : q.val.1+1 ≤ H := Nat.lt_two_pow_self
    have a1 : 1 ≤ B*G*S := Nat.mul_pos (Nat.mul_pos b g) s
    have a2 : 1 ≤ H*H := Nat.mul_pos h h
    have hn : H ≤ N := (Nat.le_mul_of_pos_right H h).trans (Nat.le_mul_of_pos_left _ a1)
    have bn : B ≤ N := ((Nat.le_mul_of_pos_right B g).trans (Nat.le_mul_of_pos_right _ s)).trans (Nat.le_mul_of_pos_right _ a2)
    have gn : G ≤ N := ((Nat.le_mul_of_pos_left G b).trans (Nat.le_mul_of_pos_right _ s)).trans (Nat.le_mul_of_pos_right _ a2)
    have sn : S ≤ N := (Nat.le_mul_of_pos_left S (Nat.mul_pos b g)).trans (Nat.le_mul_of_pos_right _ a2)
    have prod : (H+1)^2*(B+1)*(G+1)*(S+1) ≤ 32*N := by
      calc
        _ ≤ (2*H)^2*(2*B)*(2*G)*(2*S) := by
          gcongr <;> omega
        _ = _ := by unfold N; ring
    have u : 100*(q.val.1+H+B+G+S+1) +
        3000*(q.val.1+1+(H+1)^2*(B+1)*(G+1)*(S+1)) ≤ 100000*(N+1) := by omega
    simp only [V, tally_length, max_le_iff]
    first
    | exact u
    | exact ⟨(Nat.le_add_right _ _).trans u, (Nat.le_add_left _ _).trans u⟩

noncomputable def nativeScheduleBudget {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) : ℕ :=
  100000 * ((nativeFlat (G.slot i)).length + 1) +
    10 * ((G.regime.header i).count + (G.childHeader i).count + (G.rows i).count + 1)

/-- Generate the transpose schedules from the actual child description while
retaining both headers and the complete native bank. -/
theorem nativeScheduleTask {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter) :
    BoundedTask (nativeScheduleBudget G) (nativeScheduleBudget G) G.bankInit
      (fun i => .fork (.fork (G.regime.header i) (G.childHeader i))
        (send ((spectatorSchedules (room (G.slot i).before) (room (G.slot i).gap)
          (room (G.slot i).suffix) (G.slot i).width), nativeFlat (G.slot i)))) := by
  let q (i : WidePacket cutoff) : {q : ℕ × Tape × Tape × Tape //
      solid q.2.1 ∧ solid q.2.2.1 ∧ solid q.2.2.2} :=
    ⟨((G.slot i).width, (G.slot i).before, (G.slot i).gap, (G.slot i).suffix), by
      let p := (G.slot i).child
      have hs : solid (p.P ++ p.G ++ p.B) := fun d hd => (p.admissible d hd).1
      rw [solid_cat, solid_cat] at hs
      simpa only [p, Slice.child] using (And.intro hs.1.1 (And.intro hs.1.2 hs.2))⟩
  have h := spectatorSchedules_task
  let H (i : WidePacket cutoff) := G.regime.header i
  let D := G.childHeader
  let R := G.rows
  have copy := (BoundedTask.of_time ((Task.copy D).right H)).left R
  have arrange : Easy (fun p : (Tree × (Tree × Tree)) × Tree =>
      ((p.1.1, p.1.2.1), (p.1.2.2, p.2))) := by fun_prop
  have rearrange := BoundedTask.of_time (arrange.on (fun i => ((H i, D i, D i), R i)))
  have produce := ((h.on q).left R).right (fun i => .fork (H i) (D i))
  have pipeline := (copy.compose rearrange).compose produce
  refine (pipeline.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  · intro i
    have len := (nativeSpectatorInput G i).property.2.2
    dsimp only [nativeSpectatorInput] at len
    have cs : size ((H i, D i, D i), R i) =
        (H i).count + (D i).count + (D i).count + (R i).count + 3 := by
      change (H i).count + ((D i).count + (D i).count + 1) + 1 + (R i).count + 1 = _
      omega
    unfold nativeScheduleBudget
    rw [len]
    simp only [cs, H, D, R, q, Tree.count]
    ring_nf
    omega
  · intro i
    have len := (nativeSpectatorInput G i).property.2.2
    dsimp only [nativeSpectatorInput] at len
    have cs : size ((H i, D i, D i), R i) =
        (H i).count + (D i).count + (D i).count + (R i).count + 3 := by
      change (H i).count + ((D i).count + (D i).count + 1) + 1 + (R i).count + 1 = _
      omega
    have sendSize : (send ((H i, D i, D i), R i)).count = size ((H i, D i, D i), R i) := rfl
    unfold nativeScheduleBudget
    rw [len]
    simp only [sendSize, cs, H, D, R, q, Tree.count, max_le_iff]
    ring_nf
    omega
  · intro i
    dsimp only [R]
    rw [nativeFlat_present G i]
    rfl

open OAI.Computability.IntegerMultiplication.Loom
open UniformBlock

/-- Convert the spectator-major stream into a list of complete chart matrices.
The segmentation schedules are lengths, not record data. -/
noncomputable def nativeChartMatrices (s : Slice) : List (List (List (List Tally))) :=
  (spectator s).tab (chartRows s (nativeResidues s))

/-- Exact two-level segmentation, using one common row length and the count
of spectator keys. -/
theorem nativeChartMatrices_segment (s : Slice) :
    (Piecework.segment
      (List.replicate (spectator s).count (tally (2 ^ s.width * 2 ^ s.width)))
      ((chart s).tab (fun x => nativeResidues s (chartAddress s x)))).1 =
      (nativeChartMatrices s).map List.flatten := by
  let M := nativeChartMatrices s
  have hlen : M.length = (spectator s).count := Series.card _ _
  have hrow : ∀ row ∈ M, row.flatten.length = 2 ^ s.width * 2 ^ s.width := by
    intro row hr
    obtain ⟨key, rfl⟩ := (Series.elements _ _ _).mp hr
    exact chartBlock_length s _ key
  have hcounts : (M.map List.flatten).map (fun row => tally row.length) =
      List.replicate (spectator s).count (tally (2 ^ s.width * 2 ^ s.width)) := by
    rw [List.map_map, ← hlen, ← List.map_const]
    exact List.map_congr_left (fun row hr => congrArg tally (hrow row hr))
  have hflat : M.map List.flatten =
      (spectator s).tab (fun key => (chartRows s (nativeResidues s) key).flatten) :=
    Series.map_tab _ _ _
  rw [chart_tab, ← hcounts, ← hflat]
  change (Piecework.segment ((M.map List.flatten).map fun row => tally row.length)
    (M.map List.flatten).flatten).1 = _
  rw [segmentPrefixBlocks_exact]

/-- Within each spectator block, cut the actual consecutive destination rows. -/
theorem nativeChartRows_segment (s : Slice) :
    ((nativeChartMatrices s).map List.flatten).map
      (fun flat => (Piecework.segment (List.replicate (2 ^ s.width) (tally (2 ^ s.width))) flat).1) =
      nativeChartMatrices s := by
  rw [List.map_map]
  conv_rhs => rw [← List.map_id (nativeChartMatrices s)]
  apply List.map_congr_left
  intro rows hr
  obtain ⟨key, rfl⟩ := (Series.elements (spectator s) (chartRows s (nativeResidues s)) rows).mp hr
  have hc : (chartRows s (nativeResidues s) key).map (fun row => tally row.length) =
      List.replicate (2 ^ s.width) (tally (2 ^ s.width)) := by
    rw [← chartRows_length s (nativeResidues s) key, ← List.map_const]
    apply List.map_congr_left
    intro row hm
    rw [chartRows_rows s _ key row hm, chartRows_length]
    rfl
  change (Piecework.segment _ (chartRows s (nativeResidues s) key).flatten).1 = _
  rw [← hc, segmentPrefixBlocks_exact]
  rfl

abbrev MatrixSchedule := List Tally × List Tally

def unaryMatrixSchedule (p : UnarySpectator) : MatrixSchedule :=
  (fill (chartTallyMul (p.2.1, p.2.1))
    (chartTallyMul (chartTallyMul (p.2.2.1, p.2.2.2.1), p.2.2.2.2)),
    fill p.2.1 p.2.1)

/-- Generate both matrix schedules by bounded unary products and replication. -/
theorem unaryMatrixSchedule_task :
    let V (p : UnarySpectator) := (p.1.length+1) +
      (p.2.1.length+1)^2 * (p.2.2.1.length+1)*(p.2.2.2.1.length+1)*(p.2.2.2.2.length+1)
    BoundedTask (fun p => 200*V p) (fun p => 200*V p) send (send ∘ unaryMatrixSchedule) := by
  intro V
  let I := UnarySpectator
  let h (p : I) := p.2.1
  let b (p : I) := p.2.2.1
  let g (p : I) := p.2.2.2.1
  let s (p : I) := p.2.2.2.2
  let hh (p : I) := chartTallyMul (h p,h p)
  let bg (p : I) := chartTallyMul (b p,g p)
  let bgs (p : I) := chartTallyMul (bg p,s p)
  have prep : Easy (fun p : I => ((p.2.1,p.2.1), ((p.2.2.1,p.2.2.2.1), (p.2.2.2.2,(p.2.1,p.2.1))))) := by fun_prop
  have a := BoundedTask.of_time prep
  have m1 := (chartTallyMul_bounded.on (fun p : I => (h p,h p))).left
    (fun p => send ((b p,g p),(s p,(h p,h p))))
  have m2 := ((chartTallyMul_bounded.on (fun p : I => (b p,g p))).left
    (fun p => send (s p,(h p,h p)))).right (fun p => send (hh p))
  have regroup : Easy (fun p : Tally × (Tally × (Tally × (Tally × Tally))) =>
    (p.1, ((p.2.1,p.2.2.1),p.2.2.2))) := by fun_prop
  have mid := BoundedTask.of_time (regroup.on (fun p : I => (hh p,bg p,s p,h p,h p)))
  have m3 := ((chartTallyMul_bounded.on (fun p : I => (bg p,s p))).left
    (fun p => send (h p,h p))).right (fun p => send (hh p))
  have arrange : Easy (fun p : Tally × (Tally × (Tally × Tally)) => ((p.2.1,p.1),p.2.2)) := by fun_prop
  have arr := BoundedTask.of_time (arrange.on (fun p : I => (hh p,bgs p,h p,h p)))
  have gen1 := (BoundedTask.of_time ((generate (X := Tally)).on (fun p : I => (bgs p,hh p)))).left
    (fun p => send (h p,h p))
  have gen2 := (BoundedTask.of_time ((generate (X := Tally)).on (fun p : I => (h p,h p)))).right
    (fun p => send (List.replicate (bgs p).length (hh p)))
  have pipeline := ((((((a.compose m1).compose m2).compose mid).compose m3).compose arr).compose gen1).compose gen2
  have run := pipeline.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := send ∘ unaryMatrixSchedule)
    (fun p => by simp [unaryMatrixSchedule, fill_eq, bgs,bg,hh,b,g,s,h])
  refine run.mono ?_ ?_
  all_goals
    intro p
    have rep (n : ℕ) (t : Tally) : size (List.replicate n t) = n*(size t+1)+1 := by
      induction n with
      | zero => simp
      | succ n ih => rw [List.replicate_succ, size_cons, ih, Nat.succ_mul n]; omega
    have sp : size p = size p.1 + size p.2 + 1 := rfl
    have countSize {X : Type} [Codec X] (x : X) : (send x).count = size x := rfl
    simp only [V, h, b, g, s, hh, bg, bgs, countSize, sp, size_prod, rep, size_tally,
      tallyMul_length, max_le_iff] at ⊢
    repeat' apply And.intro
    all_goals ring_nf <;> omega

def matrixSchedule (B G S w : ℕ) : MatrixSchedule :=
  (List.replicate ((B * G) * S) (tally (2 ^ w * 2 ^ w)),
    List.replicate (2 ^ w) (tally (2 ^ w)))

/-- All geometry expansion and schedule generation are funded by the number
of actual matrix entries, even when the outside strips are not dyadic. -/
theorem matrixSchedule_task :
    let I := {q : ℕ × Tape × Tape × Tape // solid q.2.1 ∧ solid q.2.2.1 ∧ solid q.2.2.2}
    let V (q : I) := 7100 * (room q.val.2.1 * room q.val.2.2.1 * room q.val.2.2.2 *
      (2 ^ q.val.1 * 2 ^ q.val.1) + 1)
    BoundedTask V V (fun q => header q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2)
      (fun q => send (matrixSchedule (room q.val.2.1) (room q.val.2.2.1) (room q.val.2.2.2) q.val.1)) := by
  intro I V
  have h := unarySpectator_task
  have hf := unaryMatrixSchedule_task
  have run := h.compose (hf.on (fun q : I =>
    (tally q.val.1, tally (2 ^ q.val.1), tally (room q.val.2.1),
      tally (room q.val.2.2.1), tally (room q.val.2.2.2))))
  have run' := run.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (output' := fun q => send (matrixSchedule (room q.val.2.1) (room q.val.2.2.1) (room q.val.2.2.2) q.val.1))
    (fun q => by simp only [Function.comp_apply, unaryMatrixSchedule, chartTallyMul_tally, fill_eq, tally_length, matrixSchedule])
  refine run'.mono ?_ ?_
  all_goals
    intro q
    let B := room q.val.2.1
    let G := room q.val.2.2.1
    let S := room q.val.2.2.2
    let H := 2 ^ q.val.1
    let N := B*G*S*(H*H)
    have b : 1 ≤ B := wide _ q.property.1
    have g : 1 ≤ G := wide _ q.property.2.1
    have s : 1 ≤ S := wide _ q.property.2.2
    have h : 1 ≤ H := Nat.two_pow_pos _
    have w : q.val.1+1 ≤ H := Nat.lt_two_pow_self
    have a1 : 1 ≤ B*G*S := Nat.mul_pos (Nat.mul_pos b g) s
    have a2 : 1 ≤ H*H := Nat.mul_pos h h
    have hn : H ≤ N := (Nat.le_mul_of_pos_right H h).trans (Nat.le_mul_of_pos_left _ a1)
    have bn : B ≤ N := ((Nat.le_mul_of_pos_right B g).trans (Nat.le_mul_of_pos_right _ s)).trans (Nat.le_mul_of_pos_right _ a2)
    have gn : G ≤ N := ((Nat.le_mul_of_pos_left G b).trans (Nat.le_mul_of_pos_right _ s)).trans (Nat.le_mul_of_pos_right _ a2)
    have sn : S ≤ N := (Nat.le_mul_of_pos_left S (Nat.mul_pos b g)).trans (Nat.le_mul_of_pos_right _ a2)
    have prod : (H+1)^2*(B+1)*(G+1)*(S+1) ≤ 32*N := by
      calc
        _ ≤ (2*H)^2*(2*B)*(2*G)*(2*S) := by
          gcongr <;> omega
        _ = _ := by unfold N; ring
    have u : 100*(q.val.1+H+B+G+S+1) +
        200*(q.val.1+1+(H+1)^2*(B+1)*(G+1)*(S+1)) ≤ 7100*(N+1) := by omega
    simp only [V, tally_length, max_le_iff]
    first
    | exact u
    | exact ⟨(Nat.le_add_right _ _).trans u, (Nat.le_add_left _ _).trans u⟩

def segmentMatrices {A : Type} (p : MatrixSchedule × List A) : List (List (List A)) :=
  polyPush (fun q : List Tally × List A => (Piecework.segment q.1 q.2).1)
    (p.1.2, (Piecework.segment p.1.1 p.2).1)

theorem segmentMatrices_poly {A : Type} [Codec A] : Poly (segmentMatrices (A := A)) := by
  let I := MatrixSchedule × List A
  have cut : Easy (fun q : List Tally × List A => (Piecework.segment q.1 q.2).1) :=
    (Piecework.easySegment Easy.fst Easy.snd).fstCompose
  have prep : Easy (fun p : I => (p.1.1, p.2)) := by fun_prop
  have second : Easy (fun p : I => p.1.2) := by fun_prop
  exact (second.pair (prep.compose cut)).poly.compose (Poly.push ([] : List Tally) ([] : List A) cut.poly)

theorem segmentMatrices_native (s : Slice) :
    segmentMatrices (matrixSchedule (room s.before) (room s.gap) (room s.suffix) s.width,
      (chart s).tab (fun x => nativeResidues s (chartAddress s x))) = nativeChartMatrices s := by
  unfold segmentMatrices polyPush matrixSchedule
  simp only [← spectator_count s, nativeChartMatrices_segment, nativeChartRows_segment]

end AdaptiveTape.InterchangeNativeChartRegroup

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.spectatorSchedules_task
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeScheduleTask
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartMatrices_segment
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeChartRows_segment
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.matrixSchedule_task

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.chartTallyMul_bounded

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.unaryMatrixSchedule_task

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.unaryPrefixSchedule_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
