/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTerminalStream
import AdaptiveWalshMomentTerminal
import AdaptiveWalshMomentReached

/-! # Common aligned blocks for terminal conversion -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode

/-- The largest traced quartet is the smallest positive common aligned span. -/
def walshTerminalCommonSpan {a W : ℕ} (s : Shape) (axes : List (Fin (a+1))) : ℕ :=
  axes.foldr (fun axis span => Nat.lcm (4*(descend (a+1) W axis s).suff) span) 1

theorem walshTerminalCommonSpan_pos {a W : ℕ} (s : Shape) (axes : List (Fin (a+1))) :
    0 < walshTerminalCommonSpan (W := W) s axes := by
  induction axes with
  | nil => exact Nat.zero_lt_one
  | cons axis axes ih =>
    have := (descend (a+1) W axis s).suff_pos
    exact Nat.lcm_pos (by omega) ih

theorem walshTerminalCommonSpan_dvd {a W : ℕ} (s : Shape) (axes : List (Fin (a+1))) (N : ℕ) :
    walshTerminalCommonSpan (W := W) s axes ∣ N ↔
      ∀ axis ∈ axes, 4*(descend (a+1) W axis s).suff ∣ N := by
  induction axes with
  | nil => simp [walshTerminalCommonSpan]
  | cons axis axes ih => simpa only [walshTerminalCommonSpan, List.foldr_cons, List.forall_mem_cons,
      Nat.lcm_dvd_iff] using and_congr_right (fun _ => ih)

theorem walshTerminalCommonSpan_minimal {a W : ℕ} (s : Shape) (axes : List (Fin (a+1)))
    {N : ℕ} (hN : 0 < N) (h : ∀ axis ∈ axes, 4*(descend (a+1) W axis s).suff ∣ N) :
    walshTerminalCommonSpan (W := W) s axes ≤ N :=
  Nat.le_of_dvd hN ((walshTerminalCommonSpan_dvd s axes N).2 h)

/-- The terminal strides divide in reverse axis order. -/
theorem walshTerminalQuartet_dvd_of_le {a W : ℕ} (s : Shape)
    {i j : Fin (a+1)} (h : i ≤ j) :
    4*(descend (a+1) W j s).suff ∣ 4*(descend (a+1) W i s).suff := by
  change 4*(2^((a+1-1-j.val)*grow (a+1) (s.level-1))*s.suff) ∣
    4*(2^((a+1-1-i.val)*grow (a+1) (s.level-1))*s.suff)
  exact Nat.mul_dvd_mul_left _ (mul_dvd_mul (pow_dvd_pow _
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_left h _))) dvd_rfl)

/-- The earliest traced axis dictates the block size, without simulating the
read trace or enumerating its dependencies. -/
theorem walshTerminalCommonSpan_eq_of_first {a W : ℕ} (s : Shape)
    (axes : List (Fin (a+1))) (i : Fin (a+1)) (hi : i ∈ axes)
    (hfirst : ∀ j ∈ axes, i ≤ j) :
    walshTerminalCommonSpan (W := W) s axes = 4*(descend (a+1) W i s).suff := by
  apply Nat.dvd_antisymm
  · exact (walshTerminalCommonSpan_dvd s axes _).2 fun j hj =>
      walshTerminalQuartet_dvd_of_le s (hfirst j hj)
  · exact (walshTerminalCommonSpan_dvd s axes _).1 dvd_rfl i hi

private theorem shift_read (c : Shape) (b n : ℕ) (h : 4*c.suff ∣ b) (j : Fin 4) :
    walshTerminalSlabRead c (b+n) j = b + walshTerminalSlabRead c n j := by
  obtain ⟨q,rfl⟩ := h
  have h1 : 4*c.suff*q+n = n+(q*4)*c.suff := by ring
  rw [walshTerminalSlabRead, walshTerminalSlabRead, h1,
    Nat.add_mul_div_right _ _ c.suff_pos, Nat.add_mul_div_right _ _ (by decide),
    Nat.add_mul_mod_self_right]
  ring

private theorem shift_run {a W : ℕ} (hw : 0 < W) (parent : KernelPass.Plan (a+1) W W)
    {s : Shape} (hone : s.level = 1) (axis : Fin (a+1)) (y : Data s) (b : ℕ)
    (hb : 4*(descend (a+1) W axis s).suff ∣ b) (n : ℕ) :
    run hw parent (descend (a+1) W axis s) (fun k => y (b+k)) n =
      run hw parent (descend (a+1) W axis s) y (b+n) := by
  let c := descend (a+1) W axis s
  change run hw parent c _ _ = run hw parent c _ _
  rw [run_base hw parent c (Reached.descend_level_one hone axis)]
  change PhysicalWalshBase.transform (fun j => y (b+walshTerminalSlabRead c n j))
    (walshTerminalSlot c n) = PhysicalWalshBase.transform
      (fun j => y (walshTerminalSlabRead c (b+n) j)) (walshTerminalSlot c (b+n))
  rw [show (fun j => y (walshTerminalSlabRead c (b+n) j)) =
    (fun j => y (b+walshTerminalSlabRead c n j)) from funext fun j => congrArg y (shift_read c b n hb j)]
  congr 1
  apply Fin.ext
  obtain ⟨q,hq⟩ := hb
  have he : b+n = n+(q*4)*c.suff := by rw [hq]; ring
  simp only [walshTerminalSlot, he, Nat.add_mul_div_right _ _ c.suff_pos,
    Nat.add_mul_mod_self_right]

private theorem cover_exact (d N : ℕ) (hd : 0 < d) (h : 4*d ∣ N) :
    walshTerminalCovered d 0 N * (4*d) = N := by
  obtain ⟨q,rfl⟩ := h
  have hp : 0 < 4*d := by omega
  rw [walshTerminalCovered, Nat.zero_add, Nat.add_comm, Nat.mul_comm (4*d) q,
    Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt (by omega : 4*d-1 < 4*d), Nat.zero_add]

/-- The block payload, in original absolute order. -/
def walshTerminalBlockBank {s : Shape} (y : Data s) (b N : ℕ) : WalshTerminalBank :=
  List.ofFn fun i : Fin N => Dusk.mark (y (b+i.val))

/-- Controls are supplied in execution order, from the last axis to the first. -/
def walshTerminalBlockControls {a W : ℕ} (s : Shape) (axes : List (Fin (a+1))) (N : ℕ) :
    List WalshTerminalGeometry :=
  axes.reverse.map fun ax => (tally (descend (a+1) W ax s).suff, [], tally N)

/-- Terminal guards on the actual unshifted intermediate rows. -/
def walshTerminalBlockGood {a W : ℕ} (hw : 0 < W) (parent : KernelPass.Plan (a+1) W W)
    (s : Shape) (y : Data s) (axes : List (Fin (a+1))) : Prop :=
  ∀ pre axis rest, axes = pre ++ axis :: rest →
    Good hw parent (descend (a+1) W axis s) (Reached.applyAxes hw parent s rest y)

private theorem block_fit {a W : ℕ} (hw : 0 < W) (parent : KernelPass.Plan (a+1) W W)
    {s : Shape} (hone : s.level = 1) (axis : Fin (a+1)) (y : Data s) (b N : ℕ)
    (hb : 4*(descend (a+1) W axis s).suff ∣ b)
    (hN : 4*(descend (a+1) W axis s).suff ∣ N)
    (hend : b+N ≤ laneCount a W s)
    (hg : Good hw parent (descend (a+1) W axis s) y) :
    let c := descend (a+1) W axis s
    ∀ (i : Fin (walshTerminalCovered c.suff 0 N)) (r : Fin c.suff),
      PhysicalWalshBase.FitsGroup (fun j => y (b+(i.val*(4*c.suff)+j.val*c.suff+r.val))) := by
  let c := descend (a+1) W axis s
  intro c' i r
  change 4*c.suff ∣ b at hb
  obtain ⟨q,hq⟩ := hb
  have hcount := Reached.baseSize_descend (W := W) hone axis
  change c.pref * 4 * c.suff = laneCount a W s at hcount
  have he := cover_exact c.suff N c.suff_pos hN
  have hqi : q+i.val < c.pref := by
    have hp : 0 < 4*c.suff := by have := c.suff_pos; omega
    apply Nat.lt_of_mul_lt_mul_left (a := 4*c.suff)
    calc
      4*c.suff*(q+i.val) < b+N := by
        rw [Nat.mul_add, ← hq]
        apply Nat.add_lt_add_left
        rw [← Nat.mul_comm i.val]
        exact (Nat.mul_lt_mul_of_pos_right i.isLt hp).trans_le he.le
      _ ≤ 4*c.suff*c.pref := by
        rwa [show 4*c.suff*c.pref = laneCount a W s by rw [← hcount]; ring]
  have hf := (good_level_zero hw parent (Reached.descend_level_one hone axis) y).mp hg
    ⟨q+i.val,hqi⟩ r
  change PhysicalWalshBase.FitsGroup (fun j => y (b+(i.val*(4*c.suff)+j.val*c.suff+r.val)))
  refine Eq.mpr (congrArg PhysicalWalshBase.FitsGroup ?_) hf
  funext j
  apply congrArg y
  change b+(i.val*(4*c.suff)+j.val*c.suff+r.val) = ((q+i.val)*4+j.val)*c.suff+r.val
  rw [hq]
  ring

/-- A fixed traced axis list compiles to a bounded chain on one common aligned
block. Its ledgers are independent: sequential scan costs add, live peaks take
maxima (with the remaining controls parked only where needed). -/
theorem walshTerminalBlock_bounded {a W : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) (axes : List (Fin (a+1)))
    {I : Type} (s : I → Shape) (y : ∀ t, Data (s t)) (b N : I → ℕ)
    (hone : ∀ t, (s t).level = 1)
    (hb : ∀ t, walshTerminalCommonSpan (W := W) (s t) axes ∣ b t)
    (hN : ∀ t, walshTerminalCommonSpan (W := W) (s t) axes ∣ N t)
    (hend : ∀ t, b t + N t ≤ laneCount a W (s t))
    (hg : ∀ t, walshTerminalBlockGood hw parent (s t) (y t) axes) :
    ∃ scan peak : I → ℕ, BoundedTask scan peak
      (fun t => send (walshTerminalBlockBank (y t) (b t) (N t),
        walshTerminalBlockControls (W := W) (s t) axes (N t)))
      (fun t => send (walshTerminalBlockBank (Reached.applyAxes hw parent (s t) axes (y t)) (b t) (N t))) := by
  induction axes with
  | nil =>
    exact ⟨_, _, BoundedTask.of_time (Easy.fst.on (fun t =>
      (walshTerminalBlockBank (y t) (b t) (N t), ([] : List WalshTerminalGeometry))))⟩
  | cons ax rest ih =>
    let B (t : I) := walshTerminalBlockBank (y t) (b t) (N t)
    let C (t : I) := walshTerminalBlockControls (W := W) (s t) rest (N t)
    let d (t : I) := (descend (a+1) W ax (s t)).suff
    let g (t : I) : WalshTerminalGeometry := (tally (d t), [], tally (N t))
    let z (t : I) := Reached.applyAxes hw parent (s t) rest (y t)
    let Z (t : I) := walshTerminalBlockBank (z t) (b t) (N t)
    have hb' (t : I) := (walshTerminalCommonSpan_dvd (s t) (ax::rest) _).1 (hb t)
    have hN' (t : I) := (walshTerminalCommonSpan_dvd (s t) (ax::rest) _).1 (hN t)
    obtain ⟨scan,peak,tail⟩ := ih
      (fun t => (walshTerminalCommonSpan_dvd (s t) rest _).2 fun i hi => hb' t i (by simp [hi]))
      (fun t => (walshTerminalCommonSpan_dvd (s t) rest _).2 fun i hi => hN' t i (by simp [hi]))
      (fun t pre i rem he => hg t (ax::pre) i rem (by simp [he]))
    obtain ⟨work,_,step⟩ := walshTerminalStream_bounded
    have H (t : I) : 4*d t ∣ N t := hN' t ax (by simp)
    have Fit (t : I) := block_fit hw parent (hone t) ax (z t) (b t) (N t)
      (hb' t ax (by simp)) (H t) (hend t) (hg t [] ax rest rfl)
    have go := step hw parent s hone (fun _ => ax) (fun t n => z t (b t+n)) N (fun _ => 0) N
      Fit (fun t => (cover_exact (d t) (N t) (descend (a+1) W ax (s t)).suff_pos (H t)).le)
    -- Expose only the final geometry of the recursive split. The rearrangement
    -- is a tape operation, not a free reindexing of an encoded list.
    let rev : (WalshTerminalBank × List WalshTerminalGeometry) →
        (WalshTerminalBank × List WalshTerminalGeometry) := fun p => (p.1,p.2.reverse)
    have er : Easy rev := Easy.fst.pair (Easy.snd.compose Easy.reverse)
    let split : (WalshTerminalBank × List WalshTerminalGeometry) →
        (WalshTerminalBank × List WalshTerminalGeometry) × WalshTerminalGeometry :=
      fun p => ((p.1,p.2.tail.reverse),p.2.headD ([],[],[]))
    have et : Easy (List.tail : List WalshTerminalGeometry → List WalshTerminalGeometry) :=
      by
        convert (Easy.listCase ([] : List WalshTerminalGeometry) Easy.snd) using 1
        funext l; cases l <;> rfl
    have es : Easy split := (Easy.fst.pair (Easy.snd.compose (et.compose Easy.reverse))).pair
      (Easy.snd.compose (Iter.leader ([],[],[])))
    have arrange := BoundedTask.of_time ((er.compose es).on (fun t => (B t,
      walshTerminalBlockControls (W := W) (s t) (ax::rest) (N t))))
    have ha (t : I) : split (rev (B t, walshTerminalBlockControls (W := W) (s t) (ax::rest) (N t))) =
        ((B t,C t),g t) := by simp [split, rev, walshTerminalBlockControls, C, g, d]
    have joined := (arrange.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
      (fun t => congrArg send (ha t))).compose (tail.left (fun t => send (g t)))
    refine ⟨_, _, joined.compose (go.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_)⟩
    intro t
    apply congrArg send
    apply congrArg List.ofFn
    funext i
    change Dusk.mark (run hw parent (descend (a+1) W ax (s t))
      (fun n => z t (b t+n)) (0+i.val)) =
      Dusk.mark (run hw parent (descend (a+1) W ax (s t)) (z t) (b t+i.val))
    simpa only [Nat.zero_add] using congrArg Dusk.mark (shift_run hw parent (hone t) ax (z t) (b t)
      (hb' t ax (by simp)) i.val)

/-- Every read in the trace stays in the same aligned block. -/
theorem walshTerminalBlock_closed {a W : ℕ} (s : Shape) (axes : List (Fin (a+1)))
    (b N n : ℕ) (hn : b ≤ n) (hn' : n < b+N)
    (hb : walshTerminalCommonSpan (W := W) s axes ∣ b)
    (hN : walshTerminalCommonSpan (W := W) s axes ∣ N) :
    ∀ m, walshTerminalSlabDepends (W := W) s axes n m → b ≤ m ∧ m < b+N := by
  have htrace : ∀ i m, walshTerminalSlabDepends (W := W) s axes (b+i) m →
      ∃ j, m = b+j ∧ walshTerminalSlabDepends (W := W) s axes i j := by
    induction axes with
    | nil => intro i m hm; exact ⟨i, hm, rfl⟩
    | cons ax rest ih =>
      intro i m hm
      obtain ⟨d,hd⟩ := hm
      have hb' := (walshTerminalCommonSpan_dvd s (ax::rest) b).1 hb
      rw [shift_read _ _ _ (hb' ax (by simp))] at hd
      obtain ⟨j,hj,hdep⟩ := ih
        ((walshTerminalCommonSpan_dvd s rest b).2 fun i hi => hb' i (by simp [hi]))
        ((walshTerminalCommonSpan_dvd s rest N).2 fun i hi =>
          (walshTerminalCommonSpan_dvd s (ax::rest) N).1 hN i (by simp [hi])) _ _ hd
      exact ⟨j,hj,d,hdep⟩
  intro m hm
  have e : b+(n-b) = n := by omega
  obtain ⟨j,rfl,hj⟩ := htrace (n-b) m (e.symm ▸ hm)
  have := walshTerminalStream_prefix_closed s axes N (n-b) (by omega)
    ((walshTerminalCommonSpan_dvd s axes N).1 hN) j hj
  omega

/-- Compile one smallest aligned block of an actual emitted moment row. The
moment headroom theorem supplies the guard for every rounded intermediate.
The input representation needs only the block's marked cells and its controls. -/
theorem walshTerminalMomentBlock_bounded {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (width : ∀ t, (s t).w = FixedPoint.componentBits k)
    (x : ∀ t, Fin (walshShiftCount k) → Data (s t)) (l : I → Fin (walshRepairChecks k))
    (budget : ∀ t, Reached.MomentRowBound (width t) (x t) (l t))
    (hvol : ∀ t, count (a+1) (s t) ≤ 2^(2*k)) (q : I → ℕ) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * q t
    let y (t : I) := walshForwardMomentPacketData (a := a) (W := W) (s t) (width t) (x t) (l t)
    (∀ t, b t + N t ≤ laneCount a W (s t)) →
    ∃ scan peak : I → ℕ, BoundedTask scan peak
      (fun t => send (walshTerminalBlockBank (y t) (b t) (N t),
        walshTerminalBlockControls (W := W) (s t) axes (N t)))
      (fun t => send (walshTerminalBlockBank (Reached.applyAxes hw parent (s t) axes (y t)) (b t) (N t))) := by
  intro axes N b y hend
  apply walshTerminalBlock_bounded hw parent axes s y b N hone
    (fun t => ⟨q t,rfl⟩) (fun _ => dvd_rfl) hend
  intro t pre ax rest he
  exact momentConversion_child_good hw parent (hone t) (width t) (x t) (l t)
    (budget t) (hvol t) ax pre rest he

/-- A requested ordinal selects its own common aligned block by Euclidean
quotient. The shape's lane length is divisible by every terminal quartet, so
this block stays inside the real lane, including at the last ordinal. -/
theorem walshTerminalBlock_at {a W : ℕ} (s : Shape) (hone : s.level = 1)
    (axes : List (Fin (a+1))) (n : ℕ) (hn : n < laneCount a W s) :
    let N := walshTerminalCommonSpan (W := W) s axes
    let b := N*(n/N)
    b ≤ n ∧ n < b+N ∧ b+N ≤ laneCount a W s := by
  intro N b
  have hp : 0 < N := walshTerminalCommonSpan_pos s axes
  have hd : N ∣ laneCount a W s := (walshTerminalCommonSpan_dvd s axes _).2 (by
    intro ax _
    have he := Reached.baseSize_descend (W := W) hone ax
    let c := descend (a+1) W ax s
    change c.pref * 4 * c.suff = laneCount a W s at he
    rw [← he, show c.pref * 4 * c.suff = (4*c.suff)*c.pref by ring]
    exact dvd_mul_right _ _)
  have he := Nat.div_add_mod n N
  have hm := Nat.mod_lt n hp
  change b+n%N = n at he
  refine ⟨by omega, by omega, ?_⟩
  obtain ⟨p,hp'⟩ := hd
  have hq : n/N < p := (Nat.div_lt_iff_lt_mul hp).2 (by rwa [Nat.mul_comm, ← hp'])
  change N*(n/N)+N ≤ laneCount a W s
  rw [hp', ← Nat.mul_succ]
  exact Nat.mul_le_mul_left N hq

/-- The actual check-width conversion at an arbitrary requested lane ordinal.
Only the common block containing that ordinal must be provided on tape. -/
theorem walshTerminalMomentBlock_at_bounded {a W k : ℕ} (hw : 0 < W)
    (parent : KernelPass.Plan (a+1) W W) {I : Type} (s : I → Shape)
    (hone : ∀ t, (s t).level = 1) (width : ∀ t, (s t).w = FixedPoint.componentBits k)
    (x : ∀ t, Fin (walshShiftCount k) → Data (s t)) (l : I → Fin (walshRepairChecks k))
    (budget : ∀ t, Reached.MomentRowBound (width t) (x t) (l t))
    (hvol : ∀ t, count (a+1) (s t) ≤ 2^(2*k)) (n : I → ℕ)
    (hn : ∀ t, n t < laneCount a W (s t)) :
    let axes := List.finRange (a+1)
    let N (t : I) := walshTerminalCommonSpan (W := W) (s t) axes
    let b (t : I) := N t * (n t / N t)
    let y (t : I) := walshForwardMomentPacketData (a := a) (W := W) (s t) (width t) (x t) (l t)
    ∃ scan peak : I → ℕ, BoundedTask scan peak
      (fun t => send (walshTerminalBlockBank (y t) (b t) (N t),
        walshTerminalBlockControls (W := W) (s t) axes (N t)))
      (fun t => send (walshTerminalBlockBank (Reached.applyAxes hw parent (s t) axes (y t)) (b t) (N t))) := by
  intro axes N b y
  exact walshTerminalMomentBlock_bounded hw parent s hone width x l budget hvol
    (fun t => n t / N t) (fun t => (walshTerminalBlock_at (s t) (hone t) axes (n t) (hn t)).2.2)

#print axioms walshTerminalMomentBlock_at_bounded
#print axioms walshTerminalCommonSpan_eq_of_first
#print axioms walshTerminalBlock_at
#print axioms walshTerminalCommonSpan_minimal
#print axioms walshTerminalBlock_closed
#print axioms walshTerminalBlock_bounded
#print axioms walshTerminalMomentBlock_bounded
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
