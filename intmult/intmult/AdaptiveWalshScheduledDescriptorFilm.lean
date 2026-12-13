/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshChargedRectangleExecution

namespace AdaptiveTape.SharedExecution
open OAI.Computability.NearSquareRoot KernelPass PhysicalWalshNode FixedPoint Space
open OAI.Computability.IntegerMultiplication Code PhysicalWalsh WalshGeneratedPhysical
open OAI.LinearAlgebra.FiniteFourier Matrix
open scoped Classical
open private predAxes projected_cast roleAddr scheduledFreeSlot_injective from AdaptiveWalshFreeRectangleExecution
open private exactFraction from AdaptiveWalshGeneratedNodeIdentity
open private p axes_eq queries_eq queryWeight rectangleDelivery horner from AdaptiveWalshSharedPencil
noncomputable section

variable {k : ℕ} {I : Type}
variable (mask : Finset (Fin k)) (j : Fin (agenda mask).length)
private abbrev sh := (agenda mask).get j
private abbrev N := count (A k) (sh mask j)
private abbrev Bank := WalshPieceState (fun _ : I => k) (fun _ => N mask j)
private abbrev Descriptor (k : ℕ) := WalshRectangleAt k × HermiteFraction
private abbrev Wire := List Dusk.Pair
private abbrev Width := H k (sh mask j)
private abbrev Slice := Fin (groups (W k) (sh mask j)) × Fin (sh mask j).suff

/-- One scratch label for all charged visits; it is not an endpoint choice. -/
private def scratchLabel (k : ℕ) : WalshFilmLabel k := fun _ => 0

/-- Chronological physical axis and role requests, before erasing to rank pairs. -/
def scheduledDescriptorRequests (d : Descriptor k) : List (Fin (A k) × Fin (W k)) :=
  match d.1 with
  | .inl _ => scheduledChargedRequests (scratchLabel k)
  | .inr f => scheduledFreeRequests f

/-- Rounded transition of a descriptor on separate banks. -/
def ScheduledDescriptorStep (hs : (sh mask j).level = 1)
    (d : Descriptor k) (src total next : Bank (I := I) mask j) : Prop :=
  match d.1 with
  | .inl r => next = fun i => scheduledChargedTotal mask j hs r (scratchLabel k) d.2 (src i) (total i)
  | .inr f => ∃ (mid : Bank (I := I) mask j) (T S : I → ℕ)
      (err : I → (Record k → ℚ) → Fin (N mask j) → List ℚ),
      let source := emitScheduledFreeSources mask j hs f src
      let target := emitScheduledFreeTargets mask j hs f mid
      next = (fun i n => walshGrainMulAdd ((false,[true]),[true])
        ((target.code.trajectory i).final n) (total i n)) ∧
      BoundedTask T S (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (total i)))
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (next i))) ∧
      (∀ i, source.out i = (source.code.trajectory i).final ∧
        target.out i = (target.code.trajectory i).final) ∧
      (∀ i value n, (err i value n).length = (Finset.univ.toList : List (ScheduledMiddleEntry f)).length) ∧
      (∀ i value (a : Slice mask j) w b (u : FlatWalshNode.NodeAddress (predAxes k) (sh mask j)),
        let z := roleAddr mask j u
        let n := scheduledFreeSlot mask j hs a (w,b,z)
        value (mid i n) = value 0 +
          freeMiddleRows f d.2 (fun v b z => value (source.out i (scheduledFreeSlot mask j hs a (v,b,z)))) w b z +
          (err i value n).sum) ∧
      scheduledFreePrecision mask j hs f d.2 src total mid

/-- The bank states, in chronological descriptor order. -/
inductive ScheduledDescriptorTrajectory (hs : (sh mask j).level = 1)
    (src : Bank (I := I) mask j) : List (Descriptor k) → Bank (I := I) mask j → Bank (I := I) mask j → Prop
  | nil (a) : ScheduledDescriptorTrajectory hs src [] a a
  | cons {d ds a b c} : ScheduledDescriptorStep mask j hs d src a b →
      ScheduledDescriptorTrajectory hs src ds b c → ScheduledDescriptorTrajectory hs src (d :: ds) a c

private theorem stepRun (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena)
    (d : Descriptor k) (src total : Bank (I := I) mask j) :
    ∃ (next : Bank (I := I) mask j) (T S : I → ℕ),
      BoundedTask T S (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (total i)))
        (fun i => send (walshPieceProgBank (src i), walshPieceProgBank (next i))) ∧
      ScheduledDescriptorStep mask j hs d src total next := by
  rcases d with ⟨r,q⟩
  cases r with
  | inl r =>
    obtain ⟨T,S,R⟩ := scheduledChargedRectangle mask j hs r (scratchLabel k) q src total
    exact ⟨_,T,S,R,rfl⟩
  | inr f =>
    obtain ⟨mid,T,S,err,rnd,R,len,eq,precision⟩ := scheduledStreamedRectangle mask j hs f q cost fit routes src total
    exact ⟨_,T,S,R,mid,T,S,err,rfl,R,rnd,len,eq,precision⟩

/-- Execute the entire provided descriptor film, keeping both the original
operand and the independent saved Horner bank live. Each successive total is
obtained from the preceding *rounded* total. -/
theorem scheduledDescriptorFold (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena)
    (ds : List (Descriptor k)) (saved src total : Bank (I := I) mask j) :
    ∃ (next : Bank (I := I) mask j) (T S : I → ℕ),
      BoundedTask T S (fun i => send ((walshPieceProgBank (src i), walshPieceProgBank (total i)), walshPieceProgBank (saved i)))
        (fun i => send ((walshPieceProgBank (src i), walshPieceProgBank (next i)), walshPieceProgBank (saved i))) ∧
      ScheduledDescriptorTrajectory mask j hs src ds total next := by
  induction ds generalizing total with
  | nil =>
    exact ⟨total,_,_,(BoundedTask.of_time (Easy.identity : Easy (id : (Wire × Wire) × Wire → _))).on
      (fun i => ((walshPieceProgBank (src i),walshPieceProgBank (total i)),walshPieceProgBank (saved i))), .nil total⟩
  | cons d ds ih =>
    obtain ⟨z,_,_,R,H⟩ := stepRun mask j hs cost fit routes d src total
    obtain ⟨out,_,_,U,J⟩ := ih z
    exact ⟨out,_,_,(R.left (fun i => send (walshPieceProgBank (saved i)))).compose U,.cons H J⟩

/-- At exact precision, the same descriptor order and words yield the
shared shifted count on each slice. This is not a rounded error estimate. -/
theorem scheduledDescriptorFilm_delivery {h : ℕ} (u : RationalRows k h) :
    (walshRectangleDescriptorFilm k).foldl (fun a d => a + delivery d u)
      (fun w b z => ((walshQueryCount k : ℚ) / 2) * u w b z) = walshSharedShiftedCount u :=
  delivery_fold u

open private ChargedAt endpoints slot exactFold exactFold_row endpointRead scatterEntries gatherEntries from
  AdaptiveWalshChargedRectangleExecution

/-- The exact weighted row after one charged query. -/
private def chargedQuery (r : ChargedAt k) (q : HermiteFraction) {h : ℕ} (u : RationalRows k h)
    (d : Fin (p k + 1)) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) h) : ℚ :=
  let C := walshChargedKernelFactors (p k) r
  let e := Equiv.cast (congrArg (fun A => Addr A h) (axes_eq k))
  if w ∈ chargedEndpoint r then
    let wt := queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue q
    (oneRow ((C.output d w).eval h) *ᵥ (oneRow ((C.common d).eval h) *ᵥ
      (∑ v, if v ∈ chargedEndpoint r then
        wt • (oneRow ((C.input d v).eval h) *ᵥ (fun t => u v b (e t))) else 0))) (e.symm z)
  else 0

private theorem chargedQuery_sum {h : ℕ} (r : ChargedAt k) (q : HermiteFraction)
    (u : RationalRows k h) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (z : Addr (A k) h) :
    (∑ d, chargedQuery r q u d w b z) = delivery (.inl r,q) u w b z := by
  unfold delivery rectangleDelivery
  by_cases hw : w ∈ chargedEndpoint r <;> simp [chargedQuery, hw, Finset.sum_apply]

set_option maxHeartbeats 3000000 in
/-- The exact gather, common action, and scatter used by the rounded visit
produce the corresponding query term of shared delivery. -/
theorem scheduledChargedVisit_readback (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (d : Fin (p k+1)) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k)) (q : HermiteFraction)
    (src total : Bank (I := I) mask j) (i : I) (x acc : Vector (N mask j))
    (a : Slice mask j) (u : RationalRows k (Width mask j))
    (hu : readRows (scheduledFreeSlot mask j hs a) x u)
    (v : WalshFilmLabel k) (z : Addr (A k) (Width mask j)) :
    let common := emitChargedCommon mask j hs w b (chargedGather mask j hs r d w b ∘ src)
    let mid := common.action i (WithLp.toLp 2 (exactFold (gatherEntries mask j hs r d w b) x 0))
    exactFold (scatterEntries mask j hs r d w b q) mid acc (slot mask j hs v b (a,z)) =
      acc (slot mask j hs v b (a,z)) + (chargedQuery r q u d v b z : ℂ) := by
  intro common mid
  rw [scheduledChargedVisit_exact mask j hs r d w v b q src total i x acc a z]
  congr 1
  let C := walshChargedKernelFactors (p k) r
  let h := Width mask j
  let e := Equiv.cast (congrArg (fun A => Addr A h) (axes_eq k))
  let K (s : WalshFilmLabel k) := oneRow ((C.input d s).eval h) *ᵥ (fun t => u s b (e t))
  let U := ∑ s, if s ∈ chargedEndpoint r then K s else 0
  let castRow (y : Addr (WalshFilmAxes k (p k)) h → ℚ) (t : Addr (A k) h) := (y (e.symm t) : ℂ)
  have image (P : Plan (WalshFilmAxes k (p k)) 1 1) (y : Addr (WalshFilmAxes k (p k)) h → ℚ) :
      complexPlan h (cast (congrArg (fun a => Plan a 1 1) (axes_eq k)) P) *ᵥ castRow y =
        castRow (oneRow (P.eval h) *ᵥ y) := by
    funext t
    simpa only [castRow, e, Function.comp_apply, Equiv.symm_apply_apply] using
      (projected_cast (axes_eq k) P (y ∘ e.symm) t)
  have inRow (s : WalshFilmLabel k) :
      (fun t => x (slot mask j hs s b (a,t))) = castRow (fun t => u s b (e t)) := by
    funext t
    simpa only [castRow, Equiv.apply_symm_apply, flatten, slot] using hu (s,b,t)
  have sumRow (t : Addr (A k) h) :
      ((endpoints r).map fun s =>
        (complexPlan h (cast (congrArg (fun a => Plan a 1 1) (axes_eq k)) (C.input d s)) *ᵥ
          (fun q => x (slot mask j hs s b (a,q)))) t).sum = castRow U t := by
    simp only [K, U, castRow, endpoints, Finset.sum_map_toList, Rat.cast_sum,
      Finset.sum_apply, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    have ef : (Finset.univ.filter (fun s => s ∈ chargedEndpoint r)) = (chargedEndpoint r).toFinset := by
      ext s
      simp
    rw [ef]
    apply Finset.sum_congr rfl
    intro s _
    rw [inRow s]
    exact congrFun (image (C.input d s) (fun t => u s b (e t))) t
  change (if _ then _ * ((complexPlan h (cast _ (C.output d v))) *ᵥ
    (complexPlan h (cast _ (C.common d)) *ᵥ _)) z else 0) = _
  rw [funext sumRow, image, image]
  by_cases hv : v ∈ chargedEndpoint r
  · let wt := queryWeight k b (d.cast (queries_eq k)) * hermiteFractionValue q
    have hwt : (∑ s, if s ∈ chargedEndpoint r then wt • K s else 0) = wt • U := by
      dsimp only [U]
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl (fun s _ => by split_ifs <;> simp)
    rw [ite_eq_left hv, chargedQuery, ite_eq_left hv]
    change (wt : ℂ) * castRow (oneRow ((C.output d v).eval h) *ᵥ
      (oneRow ((C.common d).eval h) *ᵥ U)) z =
      castRow (oneRow ((C.output d v).eval h) *ᵥ
        (oneRow ((C.common d).eval h) *ᵥ (∑ s, if s ∈ chargedEndpoint r then wt • K s else 0))) z
    rw [hwt, Matrix.mulVec_smul, Matrix.mulVec_smul]
    simp only [castRow, Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
  · simp [chargedQuery, hv]

/-- Other shifts are copied by the scatter, including in the exact model. -/
theorem scheduledChargedVisit_otherShift (hs : (sh mask j).level = 1) (r : ChargedAt k)
    (d : Fin (p k+1)) (w v : WalshFilmLabel k) (b b' : Fin (walshShiftCount k))
    (hne : b ≠ b') (q : HermiteFraction) (mid acc : Fin (N mask j) → ℂ)
    (a : Slice mask j) (z : Addr (A k) (Width mask j)) :
    exactFold (scatterEntries mask j hs r d w b q) mid acc (slot mask j hs v b' (a,z)) =
      acc (slot mask j hs v b' (a,z)) := by
  have miss (s : WalshFilmLabel k) :
      endpointRead mask j hs d w s s b true (slot mask j hs v b' (a,z)) = none := by
    unfold endpointRead
    rw [dite_eq_right]
    rintro ⟨⟨a',z'⟩,he⟩
    apply hne
    exact congrArg (fun p : Slice mask j × Coord k (Width mask j) => p.2.2.1)
      (scheduledFreeSlot_injective mask j hs (a₁ := (a',s,b,z')) (a₂ := (a,v,b',z)) he)
  rw [exactFold_row, scatterEntries, List.map_map]
  simp [Function.comp_def, miss]

/-- Accumulate the ideal charged visit contributions in the same
query-major, shift-minor order; a visit does not write the other shifts. -/
theorem scheduledChargedDescriptor_readback {h : ℕ} (r : ChargedAt k) (q : HermiteFraction)
    (u : RationalRows k h) (a : ℚ) (w : WalshFilmLabel k) (b : Fin (walshShiftCount k))
    (z : Addr (A k) h) :
    (scheduledChargedEntries k).foldl (fun a e =>
      a + if e.2 = b then chargedQuery r q u e.1 w b z else 0) a = a + delivery (.inl r,q) u w b z := by
  let term (e : Fin (p k+1) × Fin (walshShiftCount k)) :=
    if e.2 = b then chargedQuery r q u e.1 w b z else 0
  have fold (es : List (Fin (p k+1) × Fin (walshShiftCount k))) (a : ℚ) :
      es.foldl (fun a e => a + term e) a = a + (es.map term).sum := by
    induction es generalizing a with
    | nil => simp
    | cons e es ih => simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons, add_assoc]
  have each (d : Fin (p k+1)) :
      (((List.finRange (walshShiftCount k)).map (fun b => (d,b))).map term).sum =
        chargedQuery r q u d w b z := by
    rw [List.map_map, ← List.ofFn_eq_map, List.sum_ofFn]
    simp [term]
  have all (ds : List (Fin (p k+1))) :
      ((ds.flatMap fun d => (List.finRange (walshShiftCount k)).map (fun b => (d,b))).map term).sum =
        (ds.map (fun d => chargedQuery r q u d w b z)).sum := by
    induction ds with
    | nil => rfl
    | cons d ds ih => simp only [List.flatMap_cons, List.map_append, List.sum_append, each, ih,
        List.map_cons, List.sum_cons]
  change (scheduledChargedEntries k).foldl (fun a e => a + term e) a = _
  rw [fold, scheduledChargedEntries, all, ← List.ofFn_eq_map, List.sum_ofFn, chargedQuery_sum]

/-- The free exact source, middle and target stages on the same physical
slice as the streamed run. The intermediate hypothesis is the *ideal*
streamed middle readback, not a claim about the rounded `mid` records. -/
theorem scheduledFreeDescriptor_readback (hs : (sh mask j).level = 1)
    (f : FreeBitRectangle 2 (2 * walshHalfLabels k) (walshAlphabetExponent k))
    (q : HermiteFraction) (src mid : Bank (I := I) mask j) (a : Slice mask j) (i : I)
    (x m : Vector (N mask j)) (u : RationalRows k (Width mask j))
    (hu : readRows (scheduledFreeSlot mask j hs a) x u)
    (hm : readRows (scheduledFreeSlot mask j hs a) m (freeMiddleRows f q (freeSourceRows f u))) :
    readRows (scheduledFreeSlot mask j hs a) ((emitScheduledFreeSources mask j hs f src).action i x)
      (freeSourceRows f u) ∧
    readRows (scheduledFreeSlot mask j hs a) ((emitScheduledFreeTargets mask j hs f mid).action i m)
      (delivery (.inr f,q) u) := by
  refine ⟨emitScheduledFreeSources_rows mask j hs f a src i x u hu, ?_⟩
  intro r
  rw [emitScheduledFreeTargets_rows mask j hs f a mid i m _ hm r]
  congr 1
  have he := congrArg (fun y => flatten y r) (freeMiddle_target_eq_delivery f q u)
  refine Eq.trans ?_ he
  rcases r with ⟨w,b,z⟩
  by_cases ht : w ∈ bitTargets f.val
  · simp [flatten, ht]
  · simp [flatten, freeMiddleRows, ht, mulVec, dotProduct]

open private address from AdaptiveWalshFreeMiddleExecution

/-- Separate-bank pre-round descriptor operator. The charged branch replays
its visits in query/shift order; the free branch applies one target sweep
on the summed middle. The readback lemmas identify these staged expressions
with the exact actions of the respective physical implementations. -/
def scheduledIdealDescriptor {h : ℕ} (d : Descriptor k) (u a : RationalRows k h) : RationalRows k h :=
  match d.1 with
  | .inl r => fun w b z => (scheduledChargedEntries k).foldl (fun acc e =>
      acc + if e.2 = b then chargedQuery r d.2 u e.1 w b z else 0) (a w b z)
  | .inr f => fun w b z => a w b z +
      if w ∈ bitTargets f.val then
        (oneRow (((walshFreeKernelFactors (p k) f).target w).eval h) *ᵥ
          (fun t => freeMiddleRows f d.2 (freeSourceRows f u) w b (address k h t))) ((address k h).symm z)
      else 0

theorem scheduledIdealDescriptor_eq {h : ℕ} (d : Descriptor k) (u a : RationalRows k h) :
    scheduledIdealDescriptor d u a = a + delivery d u := by
  rcases d with ⟨r,q⟩
  cases r with
  | inl r =>
    funext w b z
    exact scheduledChargedDescriptor_readback r q u (a w b z) w b z
  | inr f =>
    funext w b z
    exact congrArg (fun y : RationalRows k h => a w b z + y w b z)
      (freeMiddle_target_eq_delivery f q u)

/-- Full ideal descriptor fold, not a query-by-query dense comparator. -/
theorem scheduledIdealFilm_eq {h : ℕ} (ds : List (Descriptor k)) (u a : RationalRows k h) :
    ds.foldl (fun acc d => scheduledIdealDescriptor d u acc) a =
      ds.foldl (fun acc d => acc + delivery d u) a := by
  simp only [scheduledIdealDescriptor_eq]

open private eps chargedExactStep from AdaptiveWalshChargedRectangleExecution

/-- A charged descriptor, keeping its emitted coefficient word. -/
abbrev ChargedWord (k : ℕ) := ChargedAt k × HermiteFraction

def chargedWordDescriptor (d : ChargedWord k) : Descriptor k := (.inl d.1, d.2)

def chargedWordGather (X : ℝ) (d : ChargedWord k) : ℝ :=
  (endpoints d.1).length * X + (endpoints d.1).length * eps k

def chargedWordSize (X : ℝ) (d : ChargedWord k) : ℝ :=
  let L : ℝ := (endpoints d.1).length
  let W := L * (|(hermiteFractionValue d.2 : ℝ)| / 2)
  (scheduledChargedEntries k).length *
    (W * (Real.sqrt (N mask j) * chargedWordGather X d + chargedCommonFault mask j) + L * eps k)

def chargedWordError (d : ChargedWord k) : ℝ :=
  let L : ℝ := (endpoints d.1).length
  let W := L * (|(hermiteFractionValue d.2 : ℝ)| / 2)
  (scheduledChargedEntries k).length *
    (W * (Real.sqrt (N mask j) * (L * eps k) + chargedCommonFault mask j) + L * eps k)

def chargedWordExact (hs : (sh mask j).level = 1) (src : Fin (N mask j) → Record k)
    (a : Fin (N mask j) → ℂ) (d : ChargedWord k) : Fin (N mask j) → ℂ :=
  (scheduledChargedEntries k).foldl (chargedExactStep mask j hs d.1 (scratchLabel k) d.2 src) a

/-- Precision for the actual charged descriptor trajectory. The scalar
checks concern only the generated word sizes and bank volume, not the
operator norms or any rounded intermediate states. -/
theorem scheduledChargedDescriptorTrajectory_bounds (hs : (sh mask j).level = 1)
    (ds : List (ChargedWord k)) (src total next : Bank (I := I) mask j)
    (traj : ScheduledDescriptorTrajectory mask j hs src (ds.map chargedWordDescriptor) total next)
    (i : I) (acc : Fin (N mask j) → ℂ) (X Y D : ℝ) (hX : 0 ≤ X)
    (source : ∀ z, ‖value k (src i z)‖ ≤ X)
    (initial : ∀ z, ‖value k (total i z)‖ ≤ Y)
    (accError : ∀ z, ‖value k (total i z) - acc z‖ ≤ D)
    (gatherHeadroom : ∀ d ∈ ds, chargedWordGather X d ≤ (2 : ℝ)^(24*k))
    (terminalPrefixHeadroom : ∀ d ∈ ds,
      8 * (Real.sqrt (N mask j) * chargedWordGather X d + chargedCommonFault mask j) + 6 * eps k ≤
        (2 : ℝ)^(24*k))
    (scatterHeadroom : Y + (ds.map (chargedWordSize mask j X)).sum ≤ (2 : ℝ)^(24*k)) :
    (∀ z, ‖value k (next i z)‖ ≤ Y + (ds.map (chargedWordSize mask j X)).sum) ∧
    (∀ z, ‖value k (next i z) - ds.foldl (chargedWordExact mask j hs (src i)) acc z‖ ≤
      D + (ds.map (chargedWordError mask j)).sum) := by
  induction ds generalizing total next acc Y D with
  | nil => cases traj; simpa using And.intro initial accError
  | cons d ds ih =>
    cases traj with
    | cons head tail =>
      rename_i mid
      have sizeNonneg (d : ChargedWord k) : 0 ≤ chargedWordSize mask j X d := by
        dsimp [chargedWordSize,chargedWordGather,chargedCommonFault]; positivity
      have sumNonneg : 0 ≤ (ds.map (chargedWordSize mask j X)).sum := by
        exact List.sum_nonneg fun _ h => by
          obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
          exact sizeNonneg d
      have headFit : Y + chargedWordSize mask j X d ≤ (2 : ℝ)^(24*k) := by
        simp only [List.map_cons, List.sum_cons] at scatterHeadroom
        linarith
      have eq : mid = fun i => scheduledChargedTotal mask j hs d.1 (scratchLabel k) d.2 (src i) (total i) := head
      obtain ⟨sz,er⟩ := scheduledChargedTotal_bounds mask j hs d.1 (scratchLabel k) d.2 (src i) (total i)
        acc X Y D hX source initial accError (gatherHeadroom d (List.mem_cons_self ..))
        (terminalPrefixHeadroom d (List.mem_cons_self ..)) headFit
      have fitTail : Y + chargedWordSize mask j X d + (ds.map (chargedWordSize mask j X)).sum ≤
          (2 : ℝ)^(24*k) := by
        simpa only [List.map_cons,List.sum_cons,add_assoc] using scatterHeadroom
      obtain ⟨sz',er'⟩ := ih mid next tail (chargedWordExact mask j hs (src i) acc d)
        (Y + chargedWordSize mask j X d) (D + chargedWordError mask j d)
        (by rw [eq]; exact sz) (by rw [eq]; exact er)
        (fun r hr => gatherHeadroom r (List.mem_cons_of_mem _ hr))
        (fun r hr => terminalPrefixHeadroom r (List.mem_cons_of_mem _ hr)) fitTail
      simpa only [List.map_cons,List.sum_cons,List.foldl_cons,add_assoc] using And.intro sz' er'

#print axioms scheduledChargedDescriptorTrajectory_bounds

/-- Scalar-exponent interface to the charged descriptor fold. At precision
`k ≥ 1`, four bits per `k` of prefix slack suffice for the two butterflies
and scale. The generated aggregate-size and aggregate-error inequalities
remain explicit; no reached-state invariant is assumed. -/
theorem scheduledChargedDescriptorTrajectory_precision (hs : (sh mask j).level = 1)
    (ds : List (ChargedWord k)) (src total next : Bank (I := I) mask j)
    (traj : ScheduledDescriptorTrajectory mask j hs src (ds.map chargedWordDescriptor) total next)
    (i : I) (acc : Fin (N mask j) → ℂ) (X Y D : ℝ) (hk : 1 ≤ k) (hX : 0 ≤ X)
    (source : ∀ z, ‖value k (src i z)‖ ≤ X)
    (initial : ∀ z, ‖value k (total i z)‖ ≤ Y)
    (accError : ∀ z, ‖value k (total i z) - acc z‖ ≤ D)
    (gatherSize : ∀ d ∈ ds, chargedWordGather X d ≤ (2 : ℝ)^(24*k))
    (commonSize : ∀ d ∈ ds,
      Real.sqrt (N mask j) * chargedWordGather X d + chargedCommonFault mask j ≤ (2 : ℝ)^(20*k))
    (aggregateSize : Y + (ds.map (chargedWordSize mask j X)).sum ≤ (2 : ℝ)^(24*k))
    (aggregateError : (ds.map (chargedWordError mask j)).sum ≤ 1 / (2 : ℝ)^(50*k)) :
    (∀ z, ‖value k (next i z)‖ ≤ (2 : ℝ)^(24*k)) ∧
    (∀ z, ‖value k (next i z) - ds.foldl (chargedWordExact mask j hs (src i)) acc z‖ ≤
      D + 1 / (2 : ℝ)^(50*k)) := by
  have prefixFit (d : ChargedWord k) (hd : d ∈ ds) :
      8 * (Real.sqrt (N mask j) * chargedWordGather X d + chargedCommonFault mask j) + 6 * eps k ≤
        (2 : ℝ)^(24*k) := by
    have hε : eps k ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity)
    have h₀ : (1 : ℝ) ≤ 2^(20*k) := one_le_pow₀ (by norm_num)
    calc
      _ ≤ 16 * (2 : ℝ)^(20*k) := by linarith only [commonSize d hd, hε, h₀]
      _ = (2 : ℝ)^(20*k+4) := by rw [pow_add]; norm_num [mul_comm]
      _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨sz,er⟩ := scheduledChargedDescriptorTrajectory_bounds mask j hs ds src total next traj
    i acc X Y D hX source initial accError gatherSize prefixFit aggregateSize
  exact ⟨fun z => (sz z).trans aggregateSize, fun z => (er z).trans (add_le_add_right aggregateError D)⟩

#print axioms scheduledChargedDescriptorTrajectory_precision

/-- Actual requests of the generated film, with the fixed charged scratch
role and the free source/target ordering retained. -/
def scheduledFilmRequests (k : ℕ) : List (Fin (A k) × Fin (W k)) :=
  (walshRectangleDescriptorFilm k).flatMap scheduledDescriptorRequests

open private visitCommon from AdaptiveWalshChargedRectangleExecution

/-- Rank erasure of the chronological per-rectangle request ledger. The
free middle and local MACs have no recursive calls. -/
theorem scheduledDescriptorRequests_ranks (hs : (sh mask j).level = 1)
    (d : Descriptor k) (src mid : Bank (I := I) mask j) :
    (match d.1 with
    | .inl r => (scheduledChargedEntries k).flatMap (fun e => (visitCommon mask j hs r (scratchLabel k) e).code.calls)
    | .inr f => (emitScheduledFreeSources mask j hs f src).code.calls ++
        (emitScheduledFreeTargets mask j hs f mid).code.calls) =
    (scheduledDescriptorRequests d).map (fun _ => (1,0)) := by
  rcases d with ⟨r,q⟩
  cases r with
  | inl r => exact scheduledChargedRequests_ranks mask j hs r (scratchLabel k)
  | inr f =>
    simp [scheduledDescriptorRequests, scheduledFreeRequests, emitScheduledFreeSources_calls,
      emitScheduledFreeTargets_calls, generatedSourceRequests, List.map_flatMap, List.map_map, Function.comp_def]

/-- Concatenation of the actual branch spines in descriptor order. Source
and middle banks may vary with each descriptor; the ledger does not. -/
theorem scheduledFilmRequests_ranks (hs : (sh mask j).level = 1)
    (src mid : Descriptor k → Bank (I := I) mask j) :
    ((walshRectangleDescriptorFilm k).flatMap fun d =>
      match d.1 with
      | .inl r => (scheduledChargedEntries k).flatMap
          (fun e => (visitCommon mask j hs r (scratchLabel k) e).code.calls)
      | .inr f => (emitScheduledFreeSources mask j hs f (src d)).code.calls ++
          (emitScheduledFreeTargets mask j hs f (mid d)).code.calls) =
      (scheduledFilmRequests k).map (fun _ => (1,0)) := by
  simp only [scheduledFilmRequests, List.map_flatMap]
  congr 1
  funext d
  exact scheduledDescriptorRequests_ranks mask j hs d (src d) (mid d)

/-- Geometry-specialized bank MAC, with a constant exact rational payload. -/
private theorem bankMac (q : ℚ) (x a : Bank (I := I) mask j) :
    ∃ T S, BoundedTask T S (fun i => send (walshPieceProgBank (x i), walshPieceProgBank (a i)))
      (fun i => send (walshPieceProgBank fun n => walshGrainMulAdd (exactFraction q) (x i n) (a i n))) := by
  let word := exactFraction q
  let coeffs := List.ofFn (fun _ : Fin (N mask j) => word)
  let frame (z : Wire × Wire) := (coeffs,z)
  have E : Easy frame := (Easy.const _).pair Easy.identity
  exact ⟨_,_,((BoundedTask.of_time E).on (fun i => (walshPieceProgBank (x i),walshPieceProgBank (a i)))).compose
    (walshFixedPointSlice_bounded (fun _ => k) (fun _ => N mask j)
      (fun _ => word.1.2.length + word.2.length + 1) (fun _ _ => word) x a (fun _ _ => le_rfl))⟩

private def halfCount (k : ℕ) : ℚ := (walshQueryCount k : ℚ) / 2

/-- A full level-one Horner step on serialized independent banks. No
`RectangleABI` is supplied. Input is `(operand,saved)` and output is
`(new operand,saved)`. `total` records the rounded descriptor-film result
before the final coefficient injection. -/
theorem scheduledHornerIteration (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena)
    (c : ℚ) (saved src : Bank (I := I) mask j) :
    let initial : Bank (I := I) mask j := fun i n =>
      walshGrainMulAdd (exactFraction (halfCount k)) (src i n) 0
    ∃ (total : Bank (I := I) mask j) (T S : I → ℕ),
      ScheduledDescriptorTrajectory mask j hs src (walshRectangleDescriptorFilm k) initial total ∧
      BoundedTask T S (fun i => send (walshPieceProgBank (src i),walshPieceProgBank (saved i)))
        (fun i => send (walshPieceProgBank (fun n =>
          walshGrainMulAdd (exactFraction c) (saved i n) (total i n)),walshPieceProgBank (saved i))) := by
  intro initial
  let zero : Bank (I := I) mask j := fun _ _ => 0
  let x i := walshPieceProgBank (src i)
  let y i := walshPieceProgBank (saved i)
  let z : Wire := walshPieceProgBank (fun _ : Fin (N mask j) => (0 : Record k))
  let start (a : Wire × Wire) := ((a.1,z),a)
  have E : Easy start := (Easy.fst.pair (Easy.const _)).pair Easy.identity
  obtain ⟨_,_,seed⟩ := bankMac mask j (halfCount k) src zero
  let rearrange (a : Wire × Wire × Wire) := ((a.2.1,a.1),a.2.2)
  have F : Easy rearrange := by unfold rearrange; fun_prop
  let before := (((BoundedTask.of_time E).on (fun i => (x i,y i))).compose
    (seed.left (fun i => send (x i,y i)))).compose
    ((BoundedTask.of_time F).on (fun i => (walshPieceProgBank (initial i),x i,y i)))
  obtain ⟨total,_,_,film,traj⟩ := scheduledDescriptorFold mask j hs cost fit routes
    (walshRectangleDescriptorFilm k) saved src initial
  let finish (a : (Wire × Wire) × Wire) := ((a.2,a.1.2),a.2)
  have G : Easy finish := by unfold finish; fun_prop
  obtain ⟨_,_,inject⟩ := bankMac mask j c saved total
  let after := ((BoundedTask.of_time G).on (fun i => ((x i,walshPieceProgBank (total i)),y i))).compose
    (inject.left (fun i => send (y i)))
  exact ⟨total,_,_,traj,(before.compose film).compose after⟩

/-- Exact (pre-round) Horner readback of the seed, descriptor fold, and
final injection, on one slice. The operand must be the previous Horner value. -/
theorem scheduledHornerIteration_delivery {h : ℕ} (saved : RationalRows k h)
    (f : ℕ → ℚ) (n : ℕ) :
    let src := horner saved (fun j => f (j+1)) n
    let total := (walshRectangleDescriptorFilm k).foldl (fun a d => scheduledIdealDescriptor d src a)
      (fun w b z => halfCount k * src w b z)
    (fun w b z => total w b z + f 0 * saved w b z) = horner saved f (n+1) := by
  dsimp only
  rw [scheduledIdealFilm_eq, halfCount, delivery_fold]
  rfl

open private numerator phase from AdaptiveWalshSharedPencil

private def numeratorCoeff (k n : ℕ) : ℚ := ((numerator k).coeff n : ℚ)

/-- Lower coefficient indices in actual execution order, excluding the seed. -/
def scheduledDescending : ℕ → List ℕ
  | 0 => []
  | n+1 => (scheduledDescending n).map (· + 1) ++ [0]

private def predictorScale (k : ℕ) (b : Fin (walshShiftCount k)) : ℚ :=
  (-1 : ℚ) ^ (phase k b).val / ((walshWindowDegree k).factorial : ℚ)

open private slot_role from AdaptiveWalshFreeRectangleExecution

/-- Rowwise final multiplier in the very same physical placement as the film. -/
private def slotScale (hs : (sh mask j).level = 1) (n : Fin (N mask j)) : ℚ :=
  let hl : 0 < (sh mask j).level := by omega
  let lane := (bankChart k _ hl n).1.val % W k
  predictorScale k ⟨lane % walshShiftCount k, Nat.mod_lt _ (by unfold walshShiftCount; positivity)⟩

private theorem slotScale_at (hs : (sh mask j).level = 1) (a : Slice mask j)
    (r : Coord k (Width mask j)) :
    slotScale mask j hs (scheduledFreeSlot mask j hs a r) = predictorScale k r.2.1 := by
  unfold slotScale
  refine congrArg (predictorScale k) (Fin.ext ?_)
  change ((bankChart k _ _ (scheduledFreeSlot mask j hs a r)).1.val % W k) % walshShiftCount k = r.2.1.val
  have e : (bankChart k _ (show 0 < (sh mask j).level by omega)
      (scheduledFreeSlot mask j hs a r)).1.val % W k = (role r.1 r.2.1).val :=
    slot_role mask j hs a.1 a.2 (r.1,r.2.1) r.2.2
  rw [e, role_val, Nat.mul_add_mod', Nat.mod_eq_of_lt r.2.1.isLt]

private def scaledBank (q : Fin (N mask j) → ℚ) (src : Bank (I := I) mask j) :
    Bank (I := I) mask j := fun i n => walshGrainMulAdd (exactFraction (q n)) (src i n) 0

private theorem scaleRun (q : Fin (N mask j) → ℚ) (src : Bank (I := I) mask j) :
    ∃ T S, BoundedTask T S (fun i => send (walshPieceProgBank (src i)))
      (fun i => send (walshPieceProgBank (scaledBank mask j q src i))) := by
  let word n := exactFraction (q n)
  let zeros : Bank (I := I) mask j := fun _ _ => 0
  let frame (z : Wire) := (List.ofFn word,(z,walshPieceProgBank (fun _ : Fin (N mask j) => (0 : Record k))))
  have E : Easy frame := (Easy.const _).pair (Easy.identity.pair (Easy.const _))
  exact ⟨_,_,((BoundedTask.of_time E).on (fun i => walshPieceProgBank (src i))).compose
    (walshFixedPointSlice_bounded (fun _ => k) (fun _ => N mask j)
      (fun _ => ∑ n, ((word n).1.2.length + (word n).2.length + 1)) (fun _ => word) src zeros
      (fun _ n => Finset.single_le_sum (f := fun t => (word t).1.2.length + (word t).2.length + 1)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ n)))⟩

/-- Chronological rounded Horner fold. For each coefficient the witness is
its *actual* rounded film total, threaded into the next operand. -/
inductive ScheduledNumeratorFold (hs : (sh mask j).level = 1)
    (saved : Bank (I := I) mask j) : List ℕ → Bank (I := I) mask j → Bank (I := I) mask j → Prop
  | nil (src) : ScheduledNumeratorFold hs saved [] src src
  | cons {d ds src total out} :
      ScheduledDescriptorTrajectory mask j hs src (walshRectangleDescriptorFilm k)
        (scaledBank mask j (fun _ => halfCount k) src) total →
      ScheduledNumeratorFold hs saved ds
        (fun i n => walshGrainMulAdd (exactFraction (numeratorCoeff k d)) (saved i n) (total i n)) out →
      ScheduledNumeratorFold hs saved (d :: ds) src out

private theorem numeratorFoldRun (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena)
    (saved : Bank (I := I) mask j) (ds : List ℕ) (src : Bank (I := I) mask j) :
    ∃ (out : Bank (I := I) mask j) (T S : I → ℕ), ScheduledNumeratorFold mask j hs saved ds src out ∧
      BoundedTask T S (fun i => send (walshPieceProgBank (src i),walshPieceProgBank (saved i)))
        (fun i => send (walshPieceProgBank (out i),walshPieceProgBank (saved i))) := by
  induction ds generalizing src with
  | nil => exact ⟨src,_,_,.nil src,(BoundedTask.of_time (Easy.identity : Easy (id : Wire × Wire → _))).on _⟩
  | cons d ds ih =>
    obtain ⟨total,_,_,traj,run⟩ := scheduledHornerIteration mask j hs cost fit routes (numeratorCoeff k d) saved src
    obtain ⟨out,_,_,tail,finish⟩ := ih (fun i n =>
      walshGrainMulAdd (exactFraction (numeratorCoeff k d)) (saved i n) (total i n))
    exact ⟨out,_,_,.cons traj tail,run.compose finish⟩

/-- One serialized input bank: copy it to the parked bank, round the top
coefficient seed, execute every lower coefficient, and round the shift scale.
Returns `(weighted, plain)` with the original plain bank unchanged. -/
theorem scheduledRoundedPredictor (hs : (sh mask j).level = 1)
    {scan arena : Shape → ℕ} (cost : ∀ s, arena s ≤ scan s)
    (fit : ∀ s, PhysicalWalshContext.routeArena (coords (predAxes k) (W k)) Shape.w
      (Header.wire (predAxes k+1)) s ≤ arena s)
    (routes : FlatXorRuns (predAxes k) (W k) scan arena) (saved : Bank (I := I) mask j) :
    ∃ (num : Bank (I := I) mask j) (T S : I → ℕ),
      ScheduledNumeratorFold mask j hs saved (scheduledDescending (walshWindowDegree k))
        (scaledBank mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved) num ∧
      BoundedTask T S (fun i => send (walshPieceProgBank (saved i)))
        (fun i => send (walshPieceProgBank (scaledBank mask j (slotScale mask j hs) num i),walshPieceProgBank (saved i))) := by
  obtain ⟨_,_,seed⟩ := scaleRun mask j (fun _ => numeratorCoeff k (walshWindowDegree k)) saved
  obtain ⟨num,_,_,traj,run⟩ := numeratorFoldRun mask j hs cost fit routes saved (scheduledDescending (walshWindowDegree k)) _
  obtain ⟨_,_,finish⟩ := scaleRun mask j (slotScale mask j hs) num
  let dup : Wire → Wire × Wire := fun x => (x,x)
  have easyDup : Easy dup := Easy.identity.pair Easy.identity
  exact ⟨num,_,_,traj,(((BoundedTask.of_time easyDup).on (fun i => walshPieceProgBank (saved i))).compose
    (seed.left (fun i => send (walshPieceProgBank (saved i))))).compose
      (run.compose (finish.left (fun i => send (walshPieceProgBank (saved i)))))⟩

private def idealNumeratorStep {h : ℕ} (saved src : RationalRows k h) (c : ℚ) : RationalRows k h :=
  let total := (walshRectangleDescriptorFilm k).foldl (fun a d => scheduledIdealDescriptor d src a)
    (fun w b z => halfCount k * src w b z)
  fun w b z => total w b z + c * saved w b z

private theorem idealNumeratorFold {h : ℕ} (saved : RationalRows k h) (f : ℕ → ℚ) (d : ℕ) :
    (scheduledDescending d).foldl (fun src n => idealNumeratorStep saved src (f n))
      (fun w b z => f d * saved w b z) = horner saved f d := by
  induction d generalizing f with
  | zero => rfl
  | succ d ih =>
    simp only [scheduledDescending, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
    rw [ih (fun n => f (n+1))]
    exact scheduledHornerIteration_delivery saved f d

/-- The ideal arithmetic of the same seed, indexed fold and physical scale
is the shared pencil predictor. No rounded bank is identified with this value. -/
theorem scheduledRoundedPredictor_ideal (hs : (sh mask j).level = 1) (a : Slice mask j)
    (saved : RationalRows k (Width mask j)) (r : Coord k (Width mask j)) :
    slotScale mask j hs (scheduledFreeSlot mask j hs a r) *
      flatten ((scheduledDescending (walshWindowDegree k)).foldl
        (fun src n => idealNumeratorStep saved src (numeratorCoeff k n))
        (fun w b z => numeratorCoeff k (walshWindowDegree k) * saved w b z)) r =
    flatten (walshFilmPredictor saved) r := by
  rw [slotScale_at, idealNumeratorFold]
  rfl

/-- Nested ledger: descending coefficient index, then descriptor (with its
rational word), then recursive axis and physical role in order. The seed,
injections and phase/scale do not make recursive requests. -/
def scheduledPredictorLedger (k : ℕ) : List (ℕ × List (Descriptor k × List (Fin (A k) × Fin (W k)))) :=
  (scheduledDescending (walshWindowDegree k)).map fun n =>
    (n, (walshRectangleDescriptorFilm k).map fun d => (d,scheduledDescriptorRequests d))

theorem scheduledDescending_eq (d : ℕ) : scheduledDescending d = (List.range d).reverse := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [scheduledDescending, ih, List.range_succ_eq_map, List.reverse_cons, List.map_reverse]

/-- Erasure of the whole numerator loop's recursive spine, allowing the
source and intermediate banks to change at each chronological visit. -/
theorem scheduledPredictorLedger_ranks (hs : (sh mask j).level = 1)
    (src mid : ℕ → Descriptor k → Bank (I := I) mask j) :
    ((scheduledDescending (walshWindowDegree k)).flatMap fun n =>
      (walshRectangleDescriptorFilm k).flatMap fun d =>
        match d.1 with
        | .inl r => (scheduledChargedEntries k).flatMap
            (fun e => (visitCommon mask j hs r (scratchLabel k) e).code.calls)
        | .inr f => (emitScheduledFreeSources mask j hs f (src n d)).code.calls ++
            (emitScheduledFreeTargets mask j hs f (mid n d)).code.calls) =
    ((scheduledPredictorLedger k).flatMap fun entry => entry.2.flatMap Prod.snd).map (fun _ => (1,0)) := by
  simp only [scheduledPredictorLedger, List.flatMap_map, Function.comp_def, List.map_flatMap]
  congr 1
  funext n
  simpa only [scheduledFilmRequests, List.map_flatMap] using
    scheduledFilmRequests_ranks mask j hs (src n) (mid n)

/-- Two check slices of a physical pair of banks. The component is selected
before the exact check functional; this does not implement that functional
as a rounded tape conversion. -/
private def bankRows (hs : (sh mask j).level = 1) (a : Slice mask j) (imag : Bool)
    (x : Fin (N mask j) → Record k) : RationalRows k (Width mask j) :=
  fun w b z => WalshGeneratedPhysical.component imag (x (scheduledFreeSlot mask j hs a (w,b,z)))

private def checkSlice {h : ℕ} (x : RationalRows k h) (w : WalshFilmLabel k)
    (z : Addr (A k) h) : Fin (walshRepairChecks k) → ℚ :=
  fun d => (walshConversionPlan (A k) (walshRepairChecks k)).applyAt h
    (walshMomentBank (walshRepairChecks k) (fun b : Fin (walshShiftCount k) => (b.val : ℚ)) (x w)) d z

/-- Readback of the exact check functional on the two actual output banks.
The weighted defect is relative to the film on the *same* parked input;
the plain input incurs no predictor defect at all. -/
theorem scheduledPredictor_checkSlices (hs : (sh mask j).level = 1) (a : Slice mask j) (imag : Bool)
    (saved num : Bank (I := I) mask j) (i : I) (w : WalshFilmLabel k)
    (z : Addr (A k) (Width mask j)) :
    let u := bankRows mask j hs a imag (saved i)
    let v := bankRows mask j hs a imag (scaledBank mask j (slotScale mask j hs) num i)
    let C := fun x => checkSlice x w z
    (C v, C u) = (C (walshFilmPredictor u) + (C v - C (walshFilmPredictor u)), C u) ∧
    walshGeneratedNodeSolveWithImage (u w) (walshFilmPredictor u w) z = walshGeneratedNodeSolve (u w) z := by
  dsimp only
  constructor
  · exact Prod.ext (by abel_nf) rfl
  · rw [walshFilmPredictor_eq]
    rfl

#print axioms scheduledPredictor_checkSlices

/-- The exact ideal pair passed to repair has the expected frequency-local
weighted and plain samples. In contrast, `scheduledPredictor_checkSlices`
keeps the actual weighted-bank defect in its first check slice. -/
theorem scheduledPredictor_idealCheckSlices {h : ℕ} (u : RationalRows k h)
    (w : WalshFilmLabel k) (z : Addr (A k) h) :
    let H := repairCheck (fun b : Fin (walshShiftCount k) => (b.val : ℚ)) (walshRepairChecks k)
    let S := fun b => walshCheckSample (u w) b z
    let P := generatedWalshRepairPredictorValue k (walshGeneratedNodeSign z)
    (checkSlice (walshFilmPredictor u) w z, checkSlice u w z) = (H *ᵥ (P * S), H *ᵥ S) := by
  dsimp only
  rw [show checkSlice (walshFilmPredictor u) w z = checkSlice
    (fun v => walshGeneratedPredictor (u v)) w z from by
      unfold checkSlice
      rw [walshFilmPredictor_eq]]
  exact walshMomentBanks_hermite _ _ _ _ (fun a => generatedWalshRepairPredictorValue k (walshGeneratedNodeSign a))
    (fun a b => walshGeneratedPredictor_frequency (u w) b a) z

#print axioms scheduledPredictor_idealCheckSlices

open private exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity

/-- Each seed, injection, or final scale MAC has this local defect under
headroom. It does not bound the intermediate banks of the numerator loop. -/
theorem scheduledPredictor_macDefect {k : ℕ} (q : ℚ) (x a : Record k)
    (headroom : ‖(q : ℂ) * FixedPoint.value k x + FixedPoint.value k a‖ *
        (2 : ℝ) ^ fractionBits k + 1 < (2 : ℝ) ^ componentBits k) :
    ‖FixedPoint.value k (walshGrainMulAdd (exactFraction q) x a) -
      ((q : ℂ) * FixedPoint.value k x + FixedPoint.value k a)‖ ≤ 1 / (2 : ℝ) ^ (70*k) := by
  have h := walshFixedPointMulAdd_accuracy (exactFraction q) x a (exactFraction_spec q).2
  rw [(exactFraction_spec q).1] at h
  push_cast at h
  exact h headroom

#print axioms scheduledPredictor_macDefect

#print axioms scheduledDescending_eq
#print axioms scheduledPredictorLedger_ranks
#print axioms scheduledRoundedPredictor
#print axioms scheduledRoundedPredictor_ideal
#print axioms scheduledPredictorLedger
#print axioms scheduledChargedVisit_otherShift
#print axioms scheduledIdealFilm_eq
#print axioms scheduledFreeDescriptor_readback
#print axioms scheduledDescriptorRequests_ranks
#print axioms scheduledFilmRequests_ranks
#print axioms scheduledChargedVisit_readback
#print axioms scheduledChargedDescriptor_readback
#print axioms chargedQuery_sum
#print axioms scheduledHornerIteration
#print axioms scheduledHornerIteration_delivery
#print axioms scheduledDescriptorFold
#print axioms scheduledDescriptorFilm_delivery
end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
