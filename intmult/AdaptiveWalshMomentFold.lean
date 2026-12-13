/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshMomentScan
import BoundedStages

/-! Accumulate one moment (or one row of the transpose lift) over ordered
weighted slices. The tape state is one accumulator slice; the unread sources
are parked by the bounded stage iterator. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space

open private constantCells from AdaptiveWalshMomentScan
open private hermiteFraction_size from AdaptiveHermiteTapeArithmetic

abbrev WalshMomentSlice := List Dusk.Pair
abbrev WalshMomentTerm := HermiteFraction × WalshMomentSlice

private def step (d : WalshMomentTerm) (a : WalshMomentSlice) : WalshMomentSlice :=
  walshMomentScan (d.1,(d.2,a))

private def markSlice {m k : ℕ} (a : Fin m → FixedPoint.Record k) : WalshMomentSlice :=
  List.ofFn (fun j => Dusk.mark (a j))

private def Marked (k m : ℕ) (a : WalshMomentSlice) : Prop :=
  ∃ f : Fin m → FixedPoint.Record k, a = markSlice f

private theorem marked_size {k m : ℕ} {a : WalshMomentSlice} (h : Marked k m a) :
    size a = m * (384*k+24)+1 := by
  obtain ⟨f,rfl⟩ := h
  unfold markSlice
  rw [constantCells _ (384*k+23),List.length_ofFn]
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact FixedPoint.record_size _ _

/-- The rounded slice accumulation. Its addition order is the tape order. -/
def walshMomentFold (ds : List WalshMomentTerm) (a : WalshMomentSlice) : WalshMomentSlice :=
  runStages step ds a

private def short (q : HermiteFraction) := q.1.2.length + q.2.length + 1
private def Scale := ℕ × ℕ × ℕ
private def ok (g : Scale) (d : WalshMomentTerm) (a : WalshMomentSlice) : Prop :=
  short d.1 ≤ g.2.2 ∧ Marked g.1 g.2.1 d.2 ∧ Marked g.1 g.2.1 a
private def volume (g : Scale) := (g.2.1+1)*(768*g.1+2*g.2.2+52)
private def room (g : Scale) := 16400*volume g
private def ticks (g : Scale) := (16384*g.2.2+12)*volume g

private theorem step_bounded :
    let I := {p : Scale × WalshMomentTerm × WalshMomentSlice // ok p.1 p.2.1 p.2.2}
    BoundedTask (fun i : I => ticks i.val.1) (fun i : I => room i.val.1)
      (fun i : I => send i.val.2) (fun i : I => send (step i.val.2.1 i.val.2.2)) := by
  classical
  intro I
  let k (i : I) := i.val.1.1
  let m (i : I) := i.val.1.2.1
  let q (i : I) := i.val.2.1.1
  let x (i : I) := Classical.choose i.property.2.1
  let a (i : I) := Classical.choose i.property.2.2
  have hx (i : I) : i.val.2.1.2 = markSlice (x i) := Classical.choose_spec i.property.2.1
  have ha (i : I) : i.val.2.2 = markSlice (a i) := Classical.choose_spec i.property.2.2
  let input (i : I) : WalshMomentScanInput := (q i,(i.val.2.1.2,i.val.2.2))
  have start (i : I) : (q i,(markSlice (x i),markSlice (a i))) = input i := by
    rw [← hx, ← ha]
  let V (i : I) := (m i+1)*(768*k i+2*short (q i)+52)
  have run : BoundedTask (fun i => (16384*short (q i)+8)*V i) (fun i => 16392*V i)
      (fun i => send (input i)) (fun i => send (step i.val.2.1 i.val.2.2)) := by
    refine (walshMomentScan_volume k m q x a).conform (fun _ => rfl) (fun _ => rfl)
      (fun i => congrArg send (start i)) ?_
    intro i
    exact congrArg (fun p : WalshMomentScanInput => send (walshMomentScan p)) (start i)
  have hv (i : I) : V i ≤ volume i.val.1 := by
    apply Nat.mul_le_mul_left
    have h := Nat.mul_le_mul_left 2 i.property.1
    dsimp only [k,q,volume]
    omega
  have rotate : Easy (fun p : WalshMomentTerm × WalshMomentSlice => (p.1.1,p.1.2,p.2)) := by fun_prop
  have full := (BoundedTask.of_time (rotate.on (fun i : I => i.val.2))).compose run
  have hs (i : I) : size i.val.2 ≤ 4 * volume i.val.1 := by
    have hq := hermiteFraction_size (q i)
    have hb := i.property.1
    change short (q i) ≤ _ at hb
    change size (i.val.2.1,i.val.2.2) ≤ _
    rw [size_prod (i.val.2.1,i.val.2.2), size_prod i.val.2.1]
    change (size (q i) + size i.val.2.1.2 + 1) + size i.val.2.2 + 1 ≤ _
    have width (z : WalshMomentSlice) (hz : Marked (k i) (m i) z) :
        size z = m i*(384*k i+24)+1 := marked_size hz
    rw [width _ i.property.2.1, width _ i.property.2.2,hq]
    change _ ≤ 4 * ((m i+1)*(768*k i+2*i.val.1.2.2+52))
    unfold short at hb
    rw [Nat.add_mul, Nat.one_mul]
    have hm := Nat.mul_le_mul_left (m i) (show 384*k i+24 ≤ 768*k i+2*i.val.1.2.2+52 by omega)
    omega
  refine full.mono ?_ ?_
  · intro i
    have h := Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left 16384 i.property.1) 8) (hv i)
    change size i.val.2 + (16384*short (q i)+8)*V i ≤ _
    have hh := Nat.add_le_add (hs i) h
    unfold ticks
    simpa only [Nat.add_mul, q] using hh.trans (show
        4*volume i.val.1 + (16384*i.val.1.2.2+8)*volume i.val.1 ≤
          (16384*i.val.1.2.2+12)*volume i.val.1 from by
      rw [← Nat.add_mul]; apply Nat.mul_le_mul_right; omega)
  · intro i
    change max (size i.val.2 + size i.val.2) (16392*V i) ≤ _
    have h := Nat.mul_le_mul_left 16392 (hv i)
    have hs' := hs i
    unfold room
    rw [max_le_iff]
    omega

private theorem step_marked {k m : ℕ} {d : WalshMomentTerm} {a : WalshMomentSlice}
    (hd : Marked k m d.2) (ha : Marked k m a) : Marked k m (step d a) := by
  obtain ⟨x,hx⟩ := hd
  obtain ⟨y,hy⟩ := ha
  refine ⟨fun j => walshGrainMulAdd d.1 (x j) (y j), ?_⟩
  unfold step
  rw [hx,hy]
  exact walshMomentScan_records _ _ _

private theorem sized {g : Scale} {a : WalshMomentSlice} (ha : Marked g.1 g.2.1 a) :
    size a ≤ volume g := by
  rw [marked_size ha]
  unfold volume
  rw [Nat.add_mul, Nat.one_mul]
  have h := Nat.mul_le_mul_left g.2.1 (show 384*g.1+24 ≤ 768*g.1+2*g.2.2+52 by omega)
  omega

private theorem stageCertificates (g : Scale) (ds : List WalshMomentTerm) (a : WalshMomentSlice)
    (ha : Marked g.1 g.2.1 a) (hd : ∀ d ∈ ds, short d.1 ≤ g.2.2 ∧ Marked g.1 g.2.1 d.2) :
    ValidStages (ok g) step ds a ∧ StageBudget (fun _ _ => room g) (room g) step ds a ∧
      StageBudget (fun _ _ => ticks g) (ticks g) step ds a := by
  have hs (a : WalshMomentSlice) (ha : Marked g.1 g.2.1 a) : size a ≤ room g ∧ size a ≤ ticks g :=
    ⟨(sized ha).trans (Nat.le_mul_of_pos_left _ (by decide)),
      (sized ha).trans (Nat.le_mul_of_pos_left _ (by omega))⟩
  induction ds generalizing a with
  | nil => exact ⟨trivial, (hs a ha).1, (hs a ha).2⟩
  | cons d ds ih =>
    obtain ⟨hw,hx⟩ := hd d (by simp)
    obtain ⟨hv,hr,ht⟩ := ih (step d a) (step_marked hx ha) (fun e he => hd e (by simp [he]))
    exact ⟨⟨⟨hw,hx,ha⟩,hv⟩, ⟨(hs a ha).1, by dsimp; omega, hr⟩, ⟨(hs a ha).2, by dsimp; omega, ht⟩⟩

/-- Fold one row of weight cells across live slices, in time linear in the
number of slice visits and without accumulating the scratch for past visits. -/
theorem walshMomentFold_bounded {I : Type} (k m b : I → ℕ)
    (ds : I → List WalshMomentTerm) (a : (i : I) → Fin (m i) → FixedPoint.Record (k i))
    (hd : ∀ i d, d ∈ ds i → short d.1 ≤ b i ∧ Marked (k i) (m i) d.2) :
    let g (i : I) : Scale := (k i,m i,b i)
    BoundedTask (fun i => (ticks (g i)+1)*(ds i).length + size (ds i))
      (fun i => room (g i) + size (ds i))
      (fun i => send (ds i,markSlice (a i)))
      (fun i => send (walshMomentFold (ds i) (markSlice (a i)))) := by
  intro g
  let index (i : I) : {p : Scale × ℕ × ℕ × List WalshMomentTerm × WalshMomentSlice //
      ValidStages (ok p.1) step p.2.2.2.1 p.2.2.2.2 ∧
        StageBudget (fun _ _ => room p.1) p.2.2.1 step p.2.2.2.1 p.2.2.2.2 ∧
        StageBudget (fun _ _ => ticks p.1) p.2.1 step p.2.2.2.1 p.2.2.2.2} := ⟨(g i, ticks (g i), room (g i), ds i, markSlice (a i)),
    stageCertificates (g i) (ds i) (markSlice (a i)) ⟨a i,rfl⟩ (hd i)⟩
  exact (runStages_bounded_separate ok step (fun g _ _ => ticks g) (fun g _ _ => room g) step_bounded).on index

/-- Pack one coefficient row with the corresponding source slices without
traversing the records more than once. Rectangular inputs do not use the
fallbacks of `lock`. -/
def walshMomentTerms (p : List HermiteFraction × List WalshMomentSlice) : List WalshMomentTerm :=
  lock id hermiteFractionZero [] p

theorem walshMomentTerms_easy : Easy walshMomentTerms :=
  easy_lock id Easy.identity _ _

theorem walshMomentTerms_ofFn {r : ℕ} (q : Fin r → HermiteFraction) (x : Fin r → WalshMomentSlice) :
    walshMomentTerms (List.ofFn q,List.ofFn x) = List.ofFn (fun j => (q j,x j)) := by
  simp only [walshMomentTerms, lock, fair, List.ofFn_eq_map, List.map_map, Function.comp_def, id_eq]

/-- The emitted fold is the coordinatewise rounded multiply-add trajectory,
with every coordinate visiting the same list of source slices and weights. -/
def walshMomentTrajectory {m k : ℕ} (rows : List (HermiteFraction × (Fin m → FixedPoint.Record k)))
    (a : Fin m → FixedPoint.Record k) : Fin m → FixedPoint.Record k :=
  rows.foldl (fun acc t j => walshGrainMulAdd t.1 (t.2 j) (acc j)) a

theorem walshMomentFold_trajectory {m k : ℕ}
    (rows : List (HermiteFraction × (Fin m → FixedPoint.Record k))) (a : Fin m → FixedPoint.Record k) :
    walshMomentFold (rows.map (fun t => (t.1,markSlice t.2))) (markSlice a) =
      markSlice (walshMomentTrajectory rows a) := by
  induction rows generalizing a with
  | nil => rfl
  | cons t ts ih =>
    change walshMomentFold (ts.map (fun t => (t.1,markSlice t.2)))
      (step (t.1,markSlice t.2) (markSlice a)) =
        markSlice (walshMomentTrajectory ts (fun j => walshGrainMulAdd t.1 (t.2 j) (a j)))
    have h : step (t.1,markSlice t.2) (markSlice a) =
        markSlice (fun j => walshGrainMulAdd t.1 (t.2 j) (a j)) := walshMomentScan_records _ _ _
    rw [h, ih]

/-- The live row enters as a coefficient list and a separate source bank.
The finite indices below specify their positional agreement only; the tape
pairs them and executes the same command for every row and slice length. -/
theorem walshMomentRow_bounded {I : Type} (k m b r : I → ℕ)
    (q : (i : I) → Fin (r i) → HermiteFraction)
    (x : (i : I) → Fin (r i) → Fin (m i) → FixedPoint.Record (k i))
    (a : (i : I) → Fin (m i) → FixedPoint.Record (k i))
    (hw : ∀ i j, short (q i j) ≤ b i) :
    let src (i : I) := ((List.ofFn (q i),List.ofFn (fun j => markSlice (x i j))),markSlice (a i))
    let rows (i : I) := List.ofFn (fun j => (q i j,x i j))
    let ds (i : I) := walshMomentTerms (src i).1
    let g (i : I) : Scale := (k i,m i,b i)
    BoundedTask (fun i => size (src i) + ((ticks (g i)+1)*r i + size (ds i)))
      (fun i => max (2*size (src i)) (room (g i)+size (ds i)))
      (fun i => send (src i)) (fun i => send (markSlice (walshMomentTrajectory (rows i) (a i)))) := by
  intro src rows ds g
  have eq (i : I) : ds i = (rows i).map (fun t => (t.1,markSlice t.2)) := by
    change walshMomentTerms (List.ofFn (q i),List.ofFn (fun j => markSlice (x i j))) = _
    rw [walshMomentTerms_ofFn, show rows i = List.ofFn (fun j => (q i j,x i j)) from rfl,
      List.map_ofFn]
    rfl
  have valid (i : I) (d : WalshMomentTerm) (hd : d ∈ ds i) : short d.1 ≤ b i ∧ Marked (k i) (m i) d.2 := by
    rw [eq,List.mem_map] at hd
    obtain ⟨t,ht,rfl⟩ := hd
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨hw i j, x i j,rfl⟩
  have pack : Easy (fun p : (List HermiteFraction × List WalshMomentSlice) × WalshMomentSlice =>
    (walshMomentTerms p.1,p.2)) := (Easy.fst.compose walshMomentTerms_easy).pair Easy.snd
  have run := (BoundedTask.of_time (pack.on src)).compose (walshMomentFold_bounded k m b ds a valid)
  refine run.conform ?_ (fun i => by rw [Nat.two_mul]; rfl) (fun _ => rfl) ?_
  · intro i
    have len : (ds i).length = r i := by rw [eq,List.length_map]; exact List.length_ofFn
    change size (src i) + ((ticks (g i)+1)*(ds i).length + size (ds i)) = _
    rw [len]
  · intro i
    rw [eq]
    exact congrArg send (walshMomentFold_trajectory (rows i) (a i))

private noncomputable def exactTerm {m k : ℕ} (t : HermiteFraction × (Fin m → FixedPoint.Record k))
    (j : Fin m) : ℂ := ((hermiteFractionValue t.1 : ℝ) : ℂ) * FixedPoint.value k (t.2 j)

/-- Headroom is required at each unrounded multiply-add on the live
trajectory. The invariant tests the reached accumulator, not an unrelated
bound on the inputs of the fold. -/
def WalshMomentHeadroom {m k : ℕ}
    (rows : List (HermiteFraction × (Fin m → FixedPoint.Record k)))
    (a : Fin m → FixedPoint.Record k) : Prop :=
  ValidStages (fun t acc => hermiteFractionValid t.1 ∧ ∀ j,
    ‖exactTerm t j + FixedPoint.value k (acc j)‖ ≤ (2 : ℝ)^(24*k))
      (fun t acc j => walshGrainMulAdd t.1 (t.2 j) (acc j)) rows a

/-- Every rounding fault enters the sum additively. In particular no norm
of a Vandermonde weight multiplies an earlier accumulator fault. -/
theorem walshMomentTrajectory_accuracy {m k : ℕ}
    (rows : List (HermiteFraction × (Fin m → FixedPoint.Record k)))
    (a : Fin m → FixedPoint.Record k) (guard : WalshMomentHeadroom rows a) (j : Fin m) :
    ‖FixedPoint.value k (walshMomentTrajectory rows a j) -
      (FixedPoint.value k (a j) + (rows.map (fun t => exactTerm t j)).sum)‖ ≤
        rows.length * (1 / (2 : ℝ)^(70*k)) := by
  induction rows generalizing a with
  | nil => simp [walshMomentTrajectory]
  | cons t ts ih =>
    obtain ⟨⟨valid,head⟩,rest⟩ := guard
    let a' := fun l => walshGrainMulAdd t.1 (t.2 l) (a l)
    have one := walshFixedPointMulAdd_accuracy t.1 (t.2 j) (a j) valid
      (walshFixedPoint_headroom _ (head j))
    change ‖FixedPoint.value k (a' j) - (exactTerm t j + FixedPoint.value k (a j))‖ ≤ _ at one
    have tail := ih a' rest
    let y := FixedPoint.value k (walshMomentTrajectory ts a' j)
    let s := (ts.map (fun t => exactTerm t j)).sum
    change ‖y - (FixedPoint.value k (a' j) + s)‖ ≤ _ at tail
    change ‖y - (FixedPoint.value k (a j) + (exactTerm t j + s))‖ ≤ _
    rw [show y - (FixedPoint.value k (a j) + (exactTerm t j + s)) =
      (y - (FixedPoint.value k (a' j) + s)) +
        (FixedPoint.value k (a' j) - (exactTerm t j + FixedPoint.value k (a j))) by ring]
    refine (norm_add_le _ _).trans ((add_le_add tail one).trans ?_)
    simp only [List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    rfl

/-- A sufficient uniform magnitude certificate for the reached trajectory.
It charges all source contributions, plus one rounding allowance per visit. -/
theorem walshMomentHeadroom_of_budget {m k : ℕ}
    (rows : List (HermiteFraction × (Fin m → FixedPoint.Record k)))
    (a : Fin m → FixedPoint.Record k)
    (valid : ∀ t ∈ rows, hermiteFractionValid t.1)
    (budget : ∀ j, ‖FixedPoint.value k (a j)‖ + (rows.map (fun t => ‖exactTerm t j‖)).sum +
      rows.length * (1 / (2 : ℝ)^(70*k)) ≤ (2 : ℝ)^(24*k)) :
    WalshMomentHeadroom rows a := by
  induction rows generalizing a with
  | nil => exact trivial
  | cons t ts ih =>
    let ε : ℝ := 1 / (2 : ℝ)^(70*k)
    have he : 0 ≤ ε := by unfold ε; positivity
    have sumNonneg (j : Fin m) : 0 ≤ (ts.map (fun t => ‖exactTerm t j‖)).sum :=
      List.sum_nonneg (by
        intro y h
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp h
        exact norm_nonneg _)
    have ht := valid t (by simp)
    have head (j : Fin m) : ‖exactTerm t j + FixedPoint.value k (a j)‖ ≤ (2 : ℝ)^(24*k) := by
      have h := budget j
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
      have hs := sumNonneg j
      have hε : 0 ≤ (ts.length : ℝ)*ε := mul_nonneg (Nat.cast_nonneg _) he
      exact (norm_add_le _ _).trans (by change _ + (_ * ε + ε) ≤ _ at h; linarith)
    refine ⟨⟨ht,head⟩,ih _ (fun u hu => valid u (List.mem_cons_of_mem _ hu)) ?_⟩
    intro j
    have one := walshFixedPointMulAdd_accuracy t.1 (t.2 j) (a j) ht
      (walshFixedPoint_headroom _ (head j))
    let z := exactTerm t j + FixedPoint.value k (a j)
    let y := FixedPoint.value k (walshGrainMulAdd t.1 (t.2 j) (a j))
    change ‖y - z‖ ≤ ε at one
    have chy : ‖y‖ ≤ ε + (‖exactTerm t j‖ + ‖FixedPoint.value k (a j)‖) := by
      have h := (norm_add_le (y-z) z).trans (add_le_add one (norm_add_le (exactTerm t j) _))
      rwa [sub_add_cancel] at h
    have h := budget j
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul] at h
    change _ + (_ * ε + ε) ≤ _ at h
    change ‖y‖ + _ + _ * ε ≤ _
    linarith

end AdaptiveTape

#print axioms AdaptiveTape.walshMomentRow_bounded
#print axioms AdaptiveTape.walshMomentHeadroom_of_budget
#print axioms AdaptiveTape.walshMomentTrajectory_accuracy
#print axioms AdaptiveTape.walshMomentFold_trajectory
#print axioms AdaptiveTape.walshMomentTerms_easy
#print axioms AdaptiveTape.walshMomentFold_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
