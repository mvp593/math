/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentFold
import AdaptiveWalshMomentWeights

/-! Stream the coefficient rows while retaining just one source bank, one
initialized accumulator slice, and the completed output slices. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code hiding volume
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open private markSlice short Scale ticks room marked_size Marked from AdaptiveWalshMomentFold
open private volume from AdaptiveWalshMomentFold
open private constantCells from AdaptiveWalshMomentScan
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

abbrev MomentCoeffRow := List HermiteFraction
abbrev MomentBankState := (List WalshMomentSlice × WalshMomentSlice) × List WalshMomentSlice

private def rowInput (q : MomentCoeffRow) (s : MomentBankState) := (q,s.1.1,s.1.2)
private def computeRow (q : MomentCoeffRow) (s : MomentBankState) :=
  walshMomentFold (walshMomentTerms (q,s.1.1)) s.1.2
private def advance (q : MomentCoeffRow) (s : MomentBankState) : MomentBankState :=
  (s.1,computeRow q s :: s.2)

private def packedBank {k m r : ℕ} (x : Fin r → Fin m → FixedPoint.Record k) :=
  List.ofFn (fun j => markSlice (x j))

private def momentRow {k m r : ℕ} (q : Fin r → HermiteFraction)
    (x : Fin r → Fin m → FixedPoint.Record k) (a : Fin m → FixedPoint.Record k) :=
  walshMomentTrajectory (List.ofFn fun j => (q j,x j)) a

private theorem computeRow_eq {k m r : ℕ} (q : Fin r → HermiteFraction)
    (x : Fin r → Fin m → FixedPoint.Record k) (a : Fin m → FixedPoint.Record k)
    (out : List WalshMomentSlice) :
    computeRow (List.ofFn q) ((packedBank x,markSlice a),out) = markSlice (momentRow q x a) := by
  change walshMomentFold (walshMomentTerms (List.ofFn q,List.ofFn (fun j => markSlice (x j))))
    (markSlice a) = _
  unfold momentRow
  rw [walshMomentTerms_ofFn]
  rw [← walshMomentFold_trajectory, List.map_ofFn]
  rfl

abbrev SweepShape := ℕ × ℕ × ℕ × ℕ × ℕ
private def shScale (g : SweepShape) : Scale := (g.1,g.2.1,g.2.2.1)
private def shR (g : SweepShape) := g.2.2.2.1
private def shS (g : SweepShape) := g.2.2.2.2
private def shVol (g : SweepShape) := volume (shScale g)
private def shState (g : SweepShape) := (shR g+shS g+5)*shVol g
private def shLocal (g : SweepShape) := (shR g+2)*shVol g
private def shTime (g : SweepShape) := 4*shState g + 4*shLocal g + (ticks (shScale g)+1)*shR g
private def shRoom (g : SweepShape) := 4*shState g + 4*shLocal g + room (shScale g)

private def RectState (g : SweepShape) (s : MomentBankState) : Prop :=
  (∃ x : Fin (shR g) → Fin g.2.1 → FixedPoint.Record g.1, s.1.1 = packedBank x) ∧
  Marked g.1 g.2.1 s.1.2 ∧ (∀ w ∈ s.2, Marked g.1 g.2.1 w)

private def allowed (g : SweepShape) (q : MomentCoeffRow) (s : MomentBankState) : Prop :=
  (∃ f : Fin (shR g) → HermiteFraction, q = List.ofFn f ∧ ∀ j, short (f j) ≤ g.2.2.1) ∧
    RectState g s ∧ s.2.length ≤ shS g

private theorem rowSize {g : SweepShape} (q : MomentCoeffRow)
    (h : ∃ f : Fin (shR g) → HermiteFraction, q = List.ofFn f ∧ ∀ j, short (f j) ≤ g.2.2.1) :
    size q ≤ shR g*(2*g.2.2.1+4)+1 := by
  obtain ⟨f,rfl,hf⟩ := h
  have aux (xs : MomentCoeffRow) (hc : ∀ x ∈ xs, short x ≤ g.2.2.1) :
      size xs ≤ xs.length*(2*g.2.2.1+4)+1 := by
    induction xs with
    | nil => simp [size_nil]
    | cons x xs ih =>
      have hx := hc x (by simp)
      unfold short at hx
      rw [size_cons,hermiteFraction_size,List.length_cons,Nat.add_mul,Nat.one_mul]
      have ht := ih (fun y hy => hc y (by simp [hy]))
      omega
  have h := aux (List.ofFn f) (fun x hx => by
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx; exact hf j)
  rw [List.length_ofFn] at h
  exact h

private def sliceSize (g : SweepShape) := g.2.1*(384*g.1+24)+1

private theorem blocksSize {g : SweepShape} (xs : List WalshMomentSlice)
    (h : ∀ x ∈ xs, Marked g.1 g.2.1 x) : size xs = xs.length*(sliceSize g+1)+1 :=
  constantCells _ _ (fun x hx => marked_size (h x hx))

private theorem bankSize {g : SweepShape} {s : MomentBankState} (h : RectState g s) :
    size s.1.1 = shR g*(sliceSize g+1)+1 := by
  obtain ⟨x,hx⟩ := h.1
  rw [blocksSize _ (fun y hy => by
    rw [hx] at hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨x j,rfl⟩), hx]
  simp [packedBank]

private theorem vol_cap (g : SweepShape) :
    sliceSize g+ (2*g.2.2.1+4) + 4 ≤ shVol g := by
  unfold shVol shScale sliceSize
  change _ ≤ (g.2.1+1)*(768*g.1+2*g.2.2.1+52)
  rw [Nat.add_mul,Nat.one_mul]
  have h := Nat.mul_le_mul_left g.2.1 (show 384*g.1+24 ≤ 768*g.1+2*g.2.2.1+52 by omega)
  omega

private theorem stateSize {g : SweepShape} {s : MomentBankState}
    (h : RectState g s) (bound : s.2.length ≤ shS g+1) : size s ≤ shState g := by
  have v := vol_cap g
  have hs := Nat.mul_le_mul bound (show sliceSize g+1 ≤ shVol g by omega)
  have hr := Nat.mul_le_mul_left (shR g) (show sliceSize g+1 ≤ shVol g by omega)
  have hz : size s.1.2 = sliceSize g := marked_size h.2.1
  rw [size_prod s,size_prod s.1, bankSize h, hz, blocksSize _ h.2.2]
  change _ ≤ (shR g+shS g+5)*shVol g
  simp only [Nat.add_mul,Nat.one_mul] at hs ⊢
  omega

private theorem advancedState {g : SweepShape} {q : MomentCoeffRow} {s : MomentBankState}
    (h : allowed g q s) : RectState g (advance q s) := by
  refine ⟨h.2.1.1,h.2.1.2.1,?_⟩
  intro y hy
  rcases List.mem_cons.mp hy with he | he
  · subst y
    obtain ⟨f,hf,_⟩ := h.1
    obtain ⟨x,hx⟩ := h.2.1.1
    obtain ⟨a,ha⟩ := h.2.1.2.1
    refine ⟨momentRow f x a,?_⟩
    cases s with | mk p out =>
      cases p with | mk source seed =>
        dsimp at hx ha
        subst source; subst seed; subst q
        exact computeRow_eq _ _ _ _
  · exact h.2.1.2.2 _ he

private theorem rowVolumes (k m b r : ℕ) (q : Fin r → HermiteFraction)
    (x : Fin r → Fin m → FixedPoint.Record k) (a : Fin m → FixedPoint.Record k)
    (hw : ∀ j, short (q j) ≤ b) (s : ℕ) :
    let g : SweepShape := (k,m,b,r,s)
    size ((List.ofFn q,packedBank x),markSlice a) ≤ shLocal g ∧
      size (walshMomentTerms (List.ofFn q,packedBank x)) ≤ shLocal g := by
  intro g
  have hv := vol_cap g
  change sliceSize g + (2*b+4) + 4 ≤ _ at hv
  have hq := rowSize (g := g) (List.ofFn q) ⟨q,rfl,hw⟩
  have ha : size (markSlice a) = sliceSize g := marked_size (show Marked k m (markSlice a) from ⟨a,rfl⟩)
  have hx := bankSize (g := g) (s := ((packedBank x, markSlice a), []))
    ⟨⟨x,rfl⟩,⟨a,rfl⟩, by simp⟩
  change size (packedBank x) = r*(sliceSize g+1)+1 at hx
  have hm (j : Fin r) : size (markSlice (x j)) = sliceSize g :=
    marked_size (show Marked k m (markSlice (x j)) from ⟨x j,rfl⟩)
  have hs := Nat.mul_le_mul_left r (show 2*b+4+(sliceSize g+1) ≤ shVol g by omega)
  change size ((List.ofFn q,packedBank x),markSlice a) ≤ (r+2)*shVol g ∧
    size (walshMomentTerms (List.ofFn q,List.ofFn fun j => markSlice (x j))) ≤ (r+2)*shVol g
  constructor
  · rw [size_prod ((List.ofFn q,packedBank x),markSlice a),size_prod (List.ofFn q,packedBank x)]
    change (size (List.ofFn q)+size (packedBank x)+1)+size (markSlice a)+1 ≤ _
    rw [ha,hx,Nat.add_mul]
    change size (List.ofFn q) ≤ r*(2*b+4)+1 at hq
    rw [Nat.mul_add] at hs
    omega
  · rw [walshMomentTerms_ofFn]
    have aux {X : Type} [Codec X] (l : List X) (c : ℕ) (h : ∀ z ∈ l, size z + 1 ≤ c) :
        size l ≤ l.length*c+1 := by
      induction l with
      | nil => simp [size_nil]
      | cons z l ih =>
        have hz := h z (by simp)
        have ht := ih (fun y hy => h y (by simp [hy]))
        rw [size_cons,List.length_cons,Nat.add_mul,Nat.one_mul]; omega
    have cap := aux (List.ofFn fun j => (q j, markSlice (x j))) (shVol g) (fun z hz => by
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hz
      rw [size_prod (q j,markSlice (x j))]
      change size (q j) + size (markSlice (x j)) + 1 + 1 ≤ _
      rw [hm,hermiteFraction_size]
      have h := hw j
      unfold short at h
      omega)
    rw [List.length_ofFn] at cap
    rw [Nat.add_mul]; omega

private theorem advance_bounded :
    let I := {p : SweepShape × MomentCoeffRow × MomentBankState // allowed p.1 p.2.1 p.2.2}
    BoundedTask (fun i : I => shTime i.val.1) (fun i : I => shRoom i.val.1)
      (fun i => send i.val.2) (fun i => send (advance i.val.2.1 i.val.2.2)) := by
  classical
  intro I
  let g (i : I) := i.val.1
  let q (i : I) := i.val.2.1
  let s (i : I) := i.val.2.2
  let f (i : I) := Classical.choose i.property.1
  let x (i : I) := Classical.choose i.property.2.1.1
  let a (i : I) := Classical.choose i.property.2.1.2.1
  have hf (i : I) : q i = List.ofFn (f i) := (Classical.choose_spec i.property.1).1
  have hw (i : I) : ∀ j, short (f i j) ≤ (g i).2.2.1 := (Classical.choose_spec i.property.1).2
  have hx (i : I) : (s i).1.1 = packedBank (x i) := Classical.choose_spec i.property.2.1.1
  have ha (i : I) : (s i).1.2 = markSlice (a i) := Classical.choose_spec i.property.2.1.2.1
  let inp (i : I) := ((q i,(s i).1.1),(s i).1.2)
  let ds (i : I) := walshMomentTerms (q i,(s i).1.1)
  let v (i : I) := shScale (g i)
  have agree (i : I) : inp i = ((List.ofFn (f i),packedBank (x i)),markSlice (a i)) := by
    unfold inp; rw [hf,hx,ha]
  have eval (i : I) : computeRow (q i) (s i) = markSlice (momentRow (f i) (x i) (a i)) := by
    have h := computeRow_eq (f i) (x i) (a i) (s i).2
    unfold computeRow at h ⊢
    rw [hf,hx,ha]; exact h
  have copy : Easy (fun p : MomentCoeffRow × MomentBankState => (((p.1,p.2.1.1),p.2.1.2),p.2)) := by fun_prop
  have finish : Easy (fun p : WalshMomentSlice × MomentBankState => (p.2.1,p.1::p.2.2)) := by fun_prop
  have run := (walshMomentRow_bounded (fun i => (g i).1) (fun i => (g i).2.1)
    (fun i => (g i).2.2.1) (fun i => shR (g i)) f x a hw)
  have row : BoundedTask
      (fun i => size (inp i) + ((ticks (v i)+1)*shR (g i)+size (ds i)))
      (fun i => max (2*size (inp i)) (room (v i)+size (ds i)))
      (fun i => send (inp i)) (fun i => send (computeRow (q i) (s i))) := by
    refine run.conform ?_ ?_ (fun i => congrArg send (agree i).symm) (fun i => congrArg send (eval i).symm)
    all_goals intro i; unfold inp ds; rw [hf,hx,ha]; rfl
  have exec := ((BoundedTask.of_time (copy.on (fun i => (q i,s i)))).compose
    (row.left (fun i => send (s i)))).compose
    (BoundedTask.of_time (finish.on (fun i => (computeRow (q i) (s i),s i))))
  have cert (i : I) : size (inp i) ≤ shLocal (g i) ∧ size (ds i) ≤ shLocal (g i) := by
    unfold inp ds
    rw [hf,hx,ha]
    exact rowVolumes _ _ _ _ _ _ _ (hw i) _
  have st (i : I) : size (s i) ≤ shState (g i) :=
    stateSize i.property.2.1 (i.property.2.2.trans (Nat.le_succ _))
  have coeff (i : I) : size (q i) + 1 ≤ shLocal (g i) := by
    have h := (cert i).1
    change size ((q i,(s i).1.1),(s i).1.2) ≤ _ at h
    simp only [size_prod] at h
    omega
  have computed (i : I) : size (computeRow (q i) (s i)) + 1 ≤ shLocal (g i) := by
    have h : size (computeRow (q i) (s i)) = sliceSize (g i) := by
      rw [eval]; exact marked_size (show Marked (g i).1 (g i).2.1 _ from ⟨_,rfl⟩)
    rw [h]; unfold shLocal; rw [Nat.add_mul]
    have := vol_cap (g i); omega
  refine exec.mono ?_ ?_
  · intro i
    obtain ⟨h₁,h₂⟩ := cert i
    have h₃ := st i; have h₄ := coeff i; have h₅ := computed i
    change size (q i,s i) + (size (inp i) + ((ticks (v i)+1)*shR (g i)+size (ds i))) +
      size (computeRow (q i) (s i),s i) ≤ _
    rw [size_prod (q i,s i),size_prod (computeRow (q i) (s i),s i)]
    change _ ≤ shTime (g i)
    unfold shTime
    change _ ≤ 4*shState (g i)+4*shLocal (g i)+(ticks (v i)+1)*shR (g i)
    change size (q i) + size (s i) + 1 + _ + (size (computeRow (q i) (s i)) + size (s i) + 1) ≤ _
    omega
  · intro i
    obtain ⟨h₁,h₂⟩ := cert i
    have h₃ := st i; have h₄ := coeff i; have h₅ := computed i
    let A := size (q i,s i)
    let B := size (computeRow (q i) (s i),s i)
    change max (max (A+A) (max (2*size (inp i)) (room (v i)+size (ds i)) + size (s i)))
      (B+B) ≤ shRoom (g i)
    have hA : A = size (q i)+size (s i)+1 := size_prod _
    have hB : B = size (computeRow (q i) (s i))+size (s i)+1 := size_prod _
    change _ ≤ 4*shState (g i)+4*shLocal (g i)+room (v i)
    simp only [max_le_iff]
    omega

private theorem sweepCertificates (g : SweepShape) (qs : List MomentCoeffRow) (s : MomentBankState)
    (shape : RectState g s) (count : s.2.length + qs.length ≤ shS g)
    (width : ∀ q ∈ qs, ∃ f : Fin (shR g) → HermiteFraction,
      q = List.ofFn f ∧ ∀ j, short (f j) ≤ g.2.2.1) :
    ValidStages (allowed g) advance qs s ∧
      StageBudget (fun _ _ => shRoom g) (shRoom g) advance qs s ∧
      StageBudget (fun _ _ => shTime g) (shTime g) advance qs s := by
  have limits (s : MomentBankState) (h : RectState g s) (n : s.2.length ≤ shS g) :
      size s ≤ shRoom g ∧ size s ≤ shTime g := by
    have base := stateSize h (n.trans (Nat.le_succ _))
    constructor <;> simp only [shRoom, shTime] <;> omega
  induction qs generalizing s with
  | nil => exact ⟨trivial,(limits s shape (by omega)).1,(limits s shape (by omega)).2⟩
  | cons q qs ih =>
    obtain ⟨hr,ht⟩ := limits s shape (by omega)
    have allow : allowed g q s := ⟨width q (by simp), shape, by omega⟩
    have next : (advance q s).2.length + qs.length ≤ shS g := by
      change (_ :: s.2).length + qs.length ≤ _
      simp only [List.length_cons] at count ⊢
      omega
    obtain ⟨v,r,t⟩ := ih _ (advancedState allow) next (fun u hu => width u (by simp [hu]))
    exact ⟨⟨allow,v⟩,⟨hr,by dsimp; omega,r⟩,⟨ht,by dsimp; omega,t⟩⟩

private theorem sweepResult {k m r : ℕ} (qs : List (Fin r → HermiteFraction))
    (x : Fin r → Fin m → FixedPoint.Record k) (a : Fin m → FixedPoint.Record k)
    (out : List WalshMomentSlice) :
    runStages advance (qs.map List.ofFn) ((packedBank x,markSlice a),out) =
      ((packedBank x,markSlice a), (qs.map (fun q => markSlice (momentRow q x a))).reverse ++ out) := by
  induction qs generalizing out with
  | nil => rfl
  | cons q qs ih =>
    simp only [List.map_cons, runStages, advance, computeRow_eq]
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

/-- Apply an entire rectangular coefficient matrix to a live bank of
aligned slices. The output is in coefficient-row order. The tape executes
one row at a time, so the source is not duplicated once per output row in
workspace. The input accumulator slice is reused as the seed of every row. -/
theorem walshMomentSweep_bounded {I : Type} (k m b r n : I → ℕ)
    (q : (i : I) → Fin (n i) → Fin (r i) → HermiteFraction)
    (x : (i : I) → Fin (r i) → Fin (m i) → FixedPoint.Record (k i))
    (a : (i : I) → Fin (m i) → FixedPoint.Record (k i))
    (hw : ∀ i l j, short (q i l j) ≤ b i) :
    let g (i : I) : SweepShape := (k i,m i,b i,r i,n i)
    let Q (i : I) := List.ofFn (fun l => List.ofFn (q i l))
    let out (i : I) := List.ofFn (fun l => markSlice (momentRow (q i l) (x i) (a i)))
    BoundedTask (fun i => (shTime (g i)+1)*n i + 2*size (Q i) + 4*shState (g i))
      (fun i => shRoom (g i) + 2*size (Q i) + 4*shState (g i))
      (fun i => send (Q i,(packedBank (x i),markSlice (a i)))) (fun i => send (out i)) := by
  intro g Q out
  let src (i : I) := (packedBank (x i),markSlice (a i))
  let init (i : I) : MomentBankState := (src i,[])
  let final (i : I) : MomentBankState := (src i,(out i).reverse)
  have inputRect (i : I) : RectState (g i) (init i) := ⟨⟨x i,rfl⟩,⟨a i,rfl⟩,by simp [init]⟩
  have resultRect (i : I) : RectState (g i) (final i) := by
    refine ⟨⟨x i,rfl⟩,⟨a i,rfl⟩,?_⟩
    intro y hy
    change y ∈ (out i).reverse at hy
    rw [List.mem_reverse] at hy
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hy
    exact ⟨_,rfl⟩
  have cert (i : I) := sweepCertificates (g i) (Q i) (init i) (inputRect i)
    (by simp [Q,init,g,shS]) (by
      intro row h
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
      exact ⟨q i j,rfl,hw i j⟩)
  let index (i : I) : {p : SweepShape × ℕ × ℕ × List MomentCoeffRow × MomentBankState //
      ValidStages (allowed p.1) advance p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun _ _ => shRoom p.1) p.2.2.1 advance p.2.2.2.1 p.2.2.2.2 ∧
      StageBudget (fun _ _ => shTime p.1) p.2.1 advance p.2.2.2.1 p.2.2.2.2} :=
    ⟨(g i,shTime (g i),shRoom (g i),Q i,init i),cert i⟩
  have sweep := (runStages_bounded_separate allowed advance (fun g _ _ => shTime g)
    (fun g _ _ => shRoom g) advance_bounded).on index
  have order (i : I) : runStages advance (Q i) (init i) = final i := by
    have h := sweepResult (List.ofFn (q i)) (x i) (a i) []
    simp only [List.map_ofFn,Function.comp_def,List.append_nil] at h
    exact h
  have ready : Easy (fun p : List MomentCoeffRow × (List WalshMomentSlice × WalshMomentSlice) =>
    (p.1,(p.2,([] : List WalshMomentSlice)))) := by fun_prop
  have done : Easy (fun p : MomentBankState => p.2.reverse) := by fun_prop
  have run := ((BoundedTask.of_time (ready.on (fun i => (Q i,src i)))).compose
    (sweep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun i => congrArg send (order i)))).compose
    (BoundedTask.of_time (done.on final))
  have finalSize (i : I) : size (final i) ≤ shState (g i) :=
    stateSize (resultRect i) (by simp [final,out,g,shS])
  have inputSize (i : I) : size (Q i,src i) ≤ size (Q i)+shState (g i) := by
    have h := stateSize (inputRect i) (by simp [init])
    rw [size_prod (Q i,src i)]
    change size (Q i)+size (src i)+1 ≤ _
    change size (src i,([] : List WalshMomentSlice)) ≤ _ at h
    rw [size_prod (src i,([] : List WalshMomentSlice)),size_nil] at h
    change size (src i)+1+1 ≤ _ at h
    omega
  refine (run.mono ?_ ?_).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_
  · intro i
    change size (Q i,src i) + ((shTime (g i)+1)*(Q i).length+size (Q i)) + size (final i) ≤ _
    have hi := inputSize i; have ho := finalSize i
    rw [show (Q i).length = n i from List.length_ofFn]
    omega
  · intro i
    let X := size (Q i,src i)
    let Y := size (final i)
    change max (max (X+X) (shRoom (g i)+size (Q i))) (Y+Y) ≤ _
    have hi : X ≤ size (Q i)+shState (g i) := inputSize i
    have ho : Y ≤ shState (g i) := finalSize i
    simp only [max_le_iff]
    omega
  · intro i
    change send ((out i).reverse.reverse) = _
    rw [List.reverse_reverse]

/-- Generate the forward Vandermonde weights from the unary width and apply
all their rows to the same live bank. No coefficient rows are supplied to
this tape task. Its accumulator seed is a separate live slice. -/
theorem walshGeneratedMomentSweep_bounded {I : Type} (k m : I → ℕ)
    (x : (i : I) → Fin (walshShiftCount (k i)) → Fin (m i) → FixedPoint.Record (k i))
    (a : (i : I) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C d D e : ℕ,
      let n (i : I) := walshRepairChecks (k i)
      let b (i : I) := D*(walshWireScale (k i)+1)^e
      let g (i : I) : SweepShape := (k i,m i,b i,walshShiftCount (k i),n i)
      let setup (i : I) := C*(walshWireScale (k i)+1)^d
      let src (i : I) := (packedBank (x i),markSlice (a i))
      let Q (i : I) := walshGeneratedMomentWeights (k i)
      let out (i : I) := List.ofFn (fun l : Fin (n i) => markSlice (momentRow
        (fun j => walshMomentWeight (tally l.val,walshPackedRowTag (k i) j)) (x i) (a i)))
      BoundedTask (fun i => setup i + ((shTime (g i)+1)*n i + 2*size (Q i) + 4*shState (g i)))
        (fun i => max (setup i + size (src i)) (shRoom (g i) + 2*size (Q i) + 4*shState (g i)))
        (fun i => send (tally (k i),src i)) (fun i => send (out i)) := by
  obtain ⟨D,e,h⟩ := walshGeneratedMomentWeights_cellWidth
  let src (i : I) := (packedBank (x i),markSlice (a i))
  obtain ⟨C,d,gen⟩ := walshGeneratedMomentWeights_bounded k (fun i => send (src i))
  let q (i : I) (l : Fin (walshRepairChecks (k i))) (j : Fin (walshShiftCount (k i))) :=
    walshMomentWeight (tally l.val,walshPackedRowTag (k i) j)
  have eq (i : I) : walshGeneratedMomentWeights (k i) = List.ofFn (fun l => List.ofFn (q i l)) :=
    walshGeneratedMomentWeights_eq (k i)
  have width (i : I) (l : Fin (walshRepairChecks (k i))) (j : Fin (walshShiftCount (k i))) :
      short (q i l j) ≤ D*(walshWireScale (k i)+1)^e :=
    h (k i) (List.ofFn (q i l)) (by rw [eq]; exact List.mem_ofFn.mpr ⟨l,rfl⟩)
      (q i l j) (List.mem_ofFn.mpr ⟨j,rfl⟩)
  have sweep := walshMomentSweep_bounded k m (fun i => D*(walshWireScale (k i)+1)^e)
    (fun i => walshShiftCount (k i)) (fun i => walshRepairChecks (k i)) q x a width
  refine ⟨C,d,D,e,gen.compose (sweep.conform ?_ ?_ ?_ (fun _ => rfl))⟩
  · intro i; dsimp only; rw [eq i]
  · intro i; dsimp only; rw [eq i]
  · intro i; rw [eq i]; rfl

/-- The inverse side uses the transposed compact weights and the same tape
iterator. Its inputs are the physical records returned by inverse conversion;
its outputs are in the original shift order. -/
theorem walshGeneratedLiftSweep_bounded {I : Type} (k m : I → ℕ)
    (x : (i : I) → Fin (walshRepairChecks (k i)) → Fin (m i) → FixedPoint.Record (k i))
    (a : (i : I) → Fin (m i) → FixedPoint.Record (k i)) :
    ∃ C d D e : ℕ,
      let n (i : I) := walshShiftCount (k i)
      let b (i : I) := D*(walshWireScale (k i)+1)^e
      let g (i : I) : SweepShape := (k i,m i,b i,walshRepairChecks (k i),n i)
      let setup (i : I) := C*(walshWireScale (k i)+1)^d
      let src (i : I) := (packedBank (x i),markSlice (a i))
      let Q (i : I) := walshGeneratedLiftWeights (k i)
      let out (i : I) := List.ofFn (fun l : Fin (n i) => markSlice (momentRow
        (fun j => walshMomentWeight (tally j.val,walshPackedRowTag (k i) l)) (x i) (a i)))
      BoundedTask (fun i => setup i + ((shTime (g i)+1)*n i + 2*size (Q i) + 4*shState (g i)))
        (fun i => max (setup i + size (src i)) (shRoom (g i) + 2*size (Q i) + 4*shState (g i)))
        (fun i => send (tally (k i),src i)) (fun i => send (out i)) := by
  obtain ⟨D,e,h⟩ := walshGeneratedMomentWeights_cellWidth
  obtain ⟨T,hT,emit⟩ := walshGeneratedLiftWeights_task
  have data : Dom walshWireScale (fun k => size (tally k)) := by
    refine ⟨1,2,fun k => ?_⟩
    simp only [size_tally,tally_length,walshWireScale,pow_one]; omega
  obtain ⟨d,C,cap⟩ := data.add hT
  let src (i : I) := (packedBank (x i),markSlice (a i))
  let gen := ((BoundedTask.of_time (emit.on k)).left (fun i => send (src i))).mono
    (fun i => (Nat.le_add_left (T (k i)) (size (tally (k i)))).trans (cap (k i)))
    (fun i => Nat.add_le_add_right (cap (k i)) (size (src i)))
  let q (i : I) (l : Fin (walshShiftCount (k i))) (j : Fin (walshRepairChecks (k i))) :=
    walshMomentWeight (tally j.val,walshPackedRowTag (k i) l)
  have eq (i : I) : walshGeneratedLiftWeights (k i) = List.ofFn (fun l => List.ofFn (q i l)) :=
    walshGeneratedLiftWeights_eq (k i)
  have width (i : I) (l : Fin (walshShiftCount (k i))) (j : Fin (walshRepairChecks (k i))) :
      short (q i l j) ≤ D*(walshWireScale (k i)+1)^e := by
    let row := List.ofFn (fun l => q i l j)
    have hm : row ∈ walshGeneratedMomentWeights (k i) := by
      rw [walshGeneratedMomentWeights_eq]; exact List.mem_ofFn.mpr ⟨j,rfl⟩
    exact h _ row hm _ (List.mem_ofFn.mpr ⟨l,rfl⟩)
  have sweep := walshMomentSweep_bounded k m (fun i => D*(walshWireScale (k i)+1)^e)
    (fun i => walshRepairChecks (k i)) (fun i => walshShiftCount (k i)) q x a width
  refine ⟨C,d,D,e,gen.compose (sweep.conform ?_ ?_ ?_ (fun _ => rfl))⟩
  · intro i; dsimp only; rw [eq i]
  · intro i; dsimp only; rw [eq i]
  · intro i; rw [eq i]; rfl

end AdaptiveTape

#print axioms AdaptiveTape.walshGeneratedLiftSweep_bounded
#print axioms AdaptiveTape.walshGeneratedMomentSweep_bounded
#print axioms AdaptiveTape.walshMomentSweep_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
