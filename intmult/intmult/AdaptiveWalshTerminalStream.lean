/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshTerminalSlab
import OAI.Computability.NearSquareRoot.BoundedProductRight
import OAI.Computability.IntegerMultiplication.Staff.Nat

/-! # Streaming terminal slabs
One segmenter consumes the resident bank. Each covered block is split into its
four disjoint lanes, zipped by suffix, mixed, and unzipped into ordinal order.
-/
namespace AdaptiveTape
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot OAI.Computability.NearSquareRoot.Space
open PhysicalWalsh PhysicalWalshNode KernelPassMix

private def pad : Dusk.Pair := ([], [])

private def four (s : Tally) := s ++ s ++ s ++ s

private def cut {A : Type} (s : Tally) (b : List A) := cutLists (s,b)

private theorem cut_easy {A : Type} [Codec A] : Easy (fun p : Tally × List A => cut p.1 p.2) :=
  easy_cut Easy.identity

private def zipMarks := zipFair pad pad
private def zipPairs := zipFair (pad,pad) (pad,pad)

private def laneGather (s : Tally) (b : WalshTerminalBank) : List (List Dusk.Pair) :=
  let x := cut s b
  let y := cut s x.2
  let z := cut s y.2
  (zipPairs (zipMarks (x.1,y.1), zipMarks (z.1,z.2))).map
    (fun ((a,b),(c,d)) => [a,b,c,d])

private theorem laneGather_easy : Easy (fun p : Tally × WalshTerminalBank => laneGather p.1 p.2) := by
  have hc (f : (Tally × WalshTerminalBank) → WalshTerminalBank) (e : Easy f) :
      Easy (fun p : Tally × WalshTerminalBank => cut p.1 (f p)) :=
    (Easy.fst.pair e).compose cut_easy
  have x := hc Prod.snd Easy.snd
  have y := hc _ x.sndCompose
  have z := hc _ y.sndCompose
  have l := (x.fstCompose.pair y.fstCompose).compose (easy_zip pad pad)
  have r := (z.fstCompose.pair z.sndCompose).compose (easy_zip pad pad)
  have mk : Easy (fun p : (Dusk.Pair × Dusk.Pair) × (Dusk.Pair × Dusk.Pair) =>
      [p.1.1,p.1.2,p.2.1,p.2.2]) := by fun_prop
  exact (((l.pair r).compose (easy_zip (pad,pad) (pad,pad))).compose mk.mapping)

private def mixQuartet (v : List Dusk.Pair) : List Dusk.Pair :=
  mixMarked PhysicalWalshBase.coeff (ruler (v.headD pad).1,v)

private theorem mixQuartet_easy : Easy mixQuartet := by
  have prep : Easy (fun v : List Dusk.Pair => (ruler (v.headD pad).1,v)) := by fun_prop
  exact prep.compose (mixMarked_easy _)

private def laneEmit (b : List (List Dusk.Pair)) : WalshTerminalBank :=
  (List.ofFn fun d : Fin 4 => b.map (fun v => Iter.pick pad (v,tally d.val))).flatten

private theorem laneEmit_easy : Easy laneEmit := by
  apply Easy.compose _ Easy.flatten
  apply Toom.easy_ofFn
  intro d
  exact ((Easy.identity.pair (Easy.const (tally d.val))).compose (Iter.facile pad)).mapping

private def block (p : Tally × WalshTerminalBank) : WalshTerminalBank :=
  laneEmit ((laneGather p.1 p.2).map mixQuartet)

private theorem block_easy : Easy block :=
  (laneGather_easy.compose mixQuartet_easy.mapping).compose laneEmit_easy

private theorem laneGather_exact {s : ℕ} (v : Fin 4 → Fin s → Dusk.Pair) :
    laneGather (tally s) ((List.ofFn fun j => List.ofFn (v j)).flatten) =
      List.ofFn (fun r => List.ofFn fun j => v j r) := by
  simp only [laneGather, cut]
  have hc (f : Fin s → Dusk.Pair) (tail : WalshTerminalBank) :
      cutLists (tally s,List.ofFn f ++ tail) = (List.ofFn f,tail) :=
    Piecework.cut_of_length _ _ _ (by simp)
  rw [show (List.ofFn fun j => List.ofFn (v j)).flatten =
    List.ofFn (v 0) ++ (List.ofFn (v 1) ++ (List.ofFn (v 2) ++ List.ofFn (v 3))) by
      simp [List.ofFn_succ]]
  rw [hc, hc, hc]
  simp only [zipMarks, zipPairs, List.ofFn_eq_map, fair, List.map_map]
  rfl

private theorem block_exact {s w : ℕ} (v : Fin 4 → Fin s → Dusk.Grain w)
    (hf : ∀ r, PhysicalWalshBase.FitsGroup (fun j => v j r)) :
    block (tally s, (List.ofFn fun j => List.ofFn fun r => Dusk.mark (v j r)).flatten) =
      (List.ofFn fun d : Fin 4 => List.ofFn fun r =>
        Dusk.mark (PhysicalWalshBase.transform (fun j => v j r) d)).flatten := by
  unfold block
  rw [laneGather_exact]
  have hm (r : Fin s) : mixQuartet (List.ofFn fun j => Dusk.mark (v j r)) =
      List.ofFn (fun d => Dusk.mark (PhysicalWalshBase.transform (fun j => v j r) d)) := by
    have hw : ruler ((List.ofFn fun j => Dusk.mark (v j r)).headD pad).1 = tally (w+1) := by
      change ruler (Dusk.mark (v 0 r)).1 = _
      simp [ruler, tally, Dusk.mark]
    simp only [mixQuartet, hw]
    exact mixMarked_exact _ _ (fun d => divA_fits _ _ _ (hf r d))
  simp only [laneEmit, List.map_ofFn, Function.comp_def, hm]
  rfl

/-- Only the unary slab geometry is used to generate the segmentation schedule. -/
abbrev WalshTerminalGeometry := Tally × Tally × Tally
private abbrev Controls := Tally × Tally × List Tally × List Tally

/-- Number of complete quartet blocks in the covering prefix. -/
def walshTerminalCovered (s base len : ℕ) := (base + len + (4*s-1)) / (4*s)

private def controls (g : WalshTerminalGeometry) : Controls :=
  let span := four g.1
  let count := (Staff.quot (g.2.1 ++ g.2.2 ++ span.drop 1,span)).1
  (g.2.1,g.2.2,fill span count,fill g.1 count)

private theorem controls_poly : Poly controls := by
  have hs : Easy (fun g : WalshTerminalGeometry => four g.1) := by unfold four; fun_prop
  have tail : Easy (fun g : WalshTerminalGeometry => (four g.1).drop 1) := by
    have e : Easy (fun g : WalshTerminalGeometry => cut (tally 1) (four g.1)) :=
      ((Easy.const _).pair hs).compose cut_easy
    exact e.sndCompose
  have total : Easy (fun g : WalshTerminalGeometry => (g.2.1 ++ g.2.2 ++ (four g.1).drop 1, four g.1)) := by
    exact (easy_append (by fun_prop) tail).pair hs
  have q := (total.poly.compose Staff.stable_q).fstCompose
  have rep : Poly (fun p : Tally × Tally => fill p.2 p.1) := Packed.chamber (X := Tally)
  have schedule := (q.pair hs.poly).compose rep
  have widths := (q.pair Easy.fst.poly).compose rep
  exact (Easy.snd.fstCompose.poly.pair (Easy.snd.sndCompose.poly.pair (schedule.pair widths)))

private theorem controls_exact (s base len : ℕ) :
    controls (tally s,tally base,tally len) =
      (tally base,tally len,List.replicate (walshTerminalCovered s base len) (tally (4*s)),List.replicate (walshTerminalCovered s base len) (tally s)) := by
  have hs : four (tally s) = tally (4*s) := by
    rw [← recover_tally (four (tally s))]
    congr 1
    simp [four]
    omega
  unfold controls
  dsimp only
  rw [hs, ← recover_tally (tally base ++ tally len ++ (tally (4*s)).drop 1)]
  change (_,_,fill _ (Staff.quot (Staff.box _, Staff.box _)).1,fill _ (Staff.quot (Staff.box _, Staff.box _)).1) = _
  rw [Staff.quot_r, fill_eq, fill_eq]
  simp [Staff.box, walshTerminalCovered, Nat.add_assoc]

private def blocks (p : WalshTerminalBank × Controls) : List WalshTerminalBank :=
  (Piecework.segment p.2.2.2.1 p.1).1

private def batch (p : WalshTerminalBank × Controls) : WalshTerminalBank :=
  let chunks := blocks p
  (lock block [] [] (p.2.2.2.2,chunks)).flatten

private def execute (p : WalshTerminalBank × Controls) : WalshTerminalBank :=
  (cut p.2.2.1 (cut p.2.1 (batch p)).2).1

private theorem execute_easy : Easy execute := by
  have hb : Easy blocks := (Piecework.easySegment (by fun_prop) Easy.fst).fstCompose
  have hf : Easy (fun p : WalshTerminalBank × Controls => p.2.2.2.2) := by fun_prop
  have he : Easy batch := ((hf.pair hb).compose (easy_lock block block_easy [] [])).compose Easy.flatten
  have hc := ((show Easy (fun p : WalshTerminalBank × Controls => p.2.1) by fun_prop).pair he).compose cut_easy
  exact (((show Easy (fun p : WalshTerminalBank × Controls => p.2.2.1) by fun_prop).pair
    hc.sndCompose).compose cut_easy).fstCompose

private theorem segment_append {A : Type} (xs : List (List A)) (ys : List A) :
    Piecework.segment (xs.map (tally ∘ List.length)) (xs.flatten ++ ys) = (xs,ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.flatten_cons, List.append_assoc, Piecework.segment, Function.comp_apply]
    rw [Piecework.cut_of_length _ _ _ (tally_length _), ih]

private theorem flatGroups {A : Type} (f : ℕ → A) (k s : ℕ) :
    (List.ofFn (fun i : Fin k => (List.ofFn fun j : Fin 4 => List.ofFn fun r : Fin s =>
      f (i.val*(4*s)+j.val*s+r.val)).flatten)).flatten =
      List.ofFn (fun n : Fin (k*(4*s)) => f n.val) := by
  rw [List.ofFn_mul]
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [List.ofFn_mul]
  simp only [Nat.add_assoc]

private theorem blockRead (s i d r : ℕ) (hs : 0 < s) (hd : d < 4) (hr : r < s) :
    (i*(4*s)+d*s+r)/s/4 = i ∧ (i*(4*s)+d*s+r)/s%4 = d ∧
      (i*(4*s)+d*s+r)%s = r := by
  have h : i*(4*s)+d*s+r = r+(d+i*4)*s := by ring
  rw [h, Nat.add_mul_div_right _ _ hs, Nat.div_eq_of_lt hr, Nat.zero_add,
    Nat.add_mul_div_right _ _ (by decide), Nat.div_eq_of_lt hd, Nat.zero_add,
    Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]
  exact ⟨rfl,rfl,rfl⟩

private def bank {s : Shape} (y : Data s) (N : ℕ) : WalshTerminalBank :=
  List.ofFn fun i : Fin N => Dusk.mark (y i.val)

private theorem execute_exact {a W : ℕ} (hw : 0 < W) (parent : KernelPass.Plan (a+1) W W)
    {s : Shape} (hone : s.level = 1) (axis : Fin (a+1)) (y : Data s) (N base len : ℕ)
    (hfit : let c := descend (a+1) W axis s
      ∀ (i : Fin (walshTerminalCovered c.suff base len)) (r : Fin c.suff),
        PhysicalWalshBase.FitsGroup (fun j => y (i.val*(4*c.suff)+j.val*c.suff+r.val)))
    (hbank : walshTerminalCovered (descend (a+1) W axis s).suff base len *
      (4*(descend (a+1) W axis s).suff) ≤ N) :
    execute (bank y N, controls (tally (descend (a+1) W axis s).suff,tally base,tally len)) =
      List.ofFn (fun i : Fin len => Dusk.mark (run hw parent (descend (a+1) W axis s) y (base+i.val))) := by
  let c := descend (a+1) W axis s
  let k := walshTerminalCovered c.suff base len
  let span := 4*c.suff
  change k*span ≤ N at hbank
  let v (i : Fin k) (j : Fin 4) (r : Fin c.suff) := y (i.val*span+j.val*c.suff+r.val)
  let bs := List.ofFn fun i : Fin k => (List.ofFn fun j : Fin 4 => List.ofFn fun r : Fin c.suff =>
    Dusk.mark (v i j r)).flatten
  have hsplit : bank y N = bs.flatten ++ List.ofFn (fun n : Fin (N-k*span) => Dusk.mark (y (k*span+n.val))) := by
    rw [show bs.flatten = bank y (k*span) from flatGroups (fun n => Dusk.mark (y n)) k c.suff]
    unfold bank
    apply List.ext_getElem
    · simp; omega
    · intro n hn hn'
      simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
      split <;> congr 2; omega
  have hlen (i : Fin k) : ((List.ofFn fun j : Fin 4 => List.ofFn fun r : Fin c.suff =>
      Dusk.mark (v i j r)).flatten).length = span := by
    simp [span, List.ofFn_succ]; omega
  have hseg : (Piecework.segment (List.replicate k (tally span)) (bank y N)).1 = bs := by
    rw [hsplit, ← show bs.map (tally ∘ List.length) = List.replicate k (tally span) by
      simp only [bs, List.map_ofFn, Function.comp_def, hlen, List.ofFn_const]]
    rw [segment_append]
  have hrun : batch (bank y N, (tally base,tally len,List.replicate k (tally span),List.replicate k (tally c.suff))) =
      bank (run hw parent c y) (k*span) := by
    have hx : zipFair ([] : Tally) ([] : WalshTerminalBank)
        (List.replicate k (tally c.suff),bs) = List.ofFn (fun i : Fin k => (tally c.suff,
          (List.ofFn fun j : Fin 4 => List.ofFn fun r : Fin c.suff => Dusk.mark (v i j r)).flatten)) := by
      rw [← List.ofFn_const]
      dsimp only [bs]
      simp only [List.ofFn_eq_map, fair]
    have hh : batch (bank y N, (tally base,tally len,List.replicate k (tally span),List.replicate k (tally c.suff))) =
        ((List.ofFn (fun i : Fin k => (tally c.suff,
          (List.ofFn fun j : Fin 4 => List.ofFn fun r : Fin c.suff => Dusk.mark (v i j r)).flatten))).map block).flatten := by
      unfold batch blocks lock
      rw [show (bank y N, tally base,tally len,List.replicate k (tally span),List.replicate k (tally c.suff)).2.2.2.1 = _ from rfl, hseg]
      exact congrArg (fun l => (l.map block).flatten) hx
    rw [hh, List.map_ofFn]
    simp only [Function.comp_def]
    unfold bank
    rw [← flatGroups (fun n => Dusk.mark (run hw parent c y n)) k c.suff]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext i
    rw [block_exact (v i) (hfit i)]
    apply congrArg List.flatten
    apply congrArg List.ofFn
    funext j
    apply congrArg List.ofFn
    funext r
    have he := blockRead c.suff i.val j.val r.val c.suff_pos j.isLt r.isLt
    rw [run_base hw parent c (Reached.descend_level_one hone axis)]
    apply congrArg Dusk.mark
    dsimp only [v, span, PhysicalWalshNode.base]
    have hd : (⟨_, Nat.mod_lt _ (by decide)⟩ : Fin 4) = j := Fin.ext he.2.1
    rw [hd, he.1, he.2.2]
    congr 1
    funext b
    congr 1
    ring
  change execute (bank y N, controls (tally c.suff,tally base,tally len)) = _
  rw [controls_exact]
  change (cut (tally len) (cut (tally base) (batch (bank y N,
    (tally base,tally len,List.replicate k (tally span),List.replicate k (tally c.suff))))).2).1 = _
  rw [hrun]
  have hcover : base+len ≤ k*span := by
    have hp : 0 < span := by have := c.suff_pos; dsimp [span]; omega
    have hm := Nat.mod_lt (base+len+(span-1)) hp
    have he := Nat.div_add_mod (base+len+(span-1)) span
    change span*((base+len+(span-1))/span) + _ = _ at he
    change span*k + _ = _ at he
    rw [Nat.mul_comm] at he
    omega
  simp only [cut, cutLists, tally_length, bank]
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simp [c]

/-- A uniform one-axis tape pass. `controlWork` is polynomial in the *geometry*
encoding alone. The resident bank adds only a linear term, independently of the
number of outputs: it is parked during control generation and scanned by the
split/zip/mix pipeline. Headroom is required for the complete covering prefix. -/
theorem walshTerminalStream_bounded :
    ∃ controlWork : WalshTerminalGeometry → ℕ, Dom size controlWork ∧
    ∀ {I : Type} {a W : ℕ} (hw : 0 < W) (parent : KernelPass.Plan (a+1) W W)
      (s : I → Shape) (_hone : ∀ t, (s t).level = 1) (axis : I → Fin (a+1))
      (y : ∀ t, Data (s t)) (N base len : I → ℕ),
    let c (t : I) := descend (a+1) W (axis t) (s t)
    let g (t : I) : WalshTerminalGeometry := (tally (c t).suff,tally (base t),tally (len t))
    let b (t : I) := bank (y t) (N t)
    (∀ t (i : Fin (walshTerminalCovered (c t).suff (base t) (len t))) (r : Fin (c t).suff),
      PhysicalWalshBase.FitsGroup (fun j => y t (i.val*(4*(c t).suff)+j.val*(c t).suff+r.val))) →
    (∀ t, walshTerminalCovered (c t).suff (base t) (len t) * (4*(c t).suff) ≤ N t) →
    BoundedTask
      (fun t => (size (b t) + controlWork (g t)) + size (b t, controls (g t)))
      (fun t => max ((size (g t) + controlWork (g t)) + size (b t))
        (size (b t, controls (g t)) + size (b t, controls (g t))))
      (fun t => send (b t,g t))
      (fun t => send (List.ofFn fun i : Fin (len t) =>
        Dusk.mark (run hw parent (c t) (y t) (base t+i.val)))) := by
  obtain ⟨work, hwork, prep⟩ := controls_poly
  refine ⟨work, hwork, ?_⟩
  intro I a W hw parent s hone axis y N base len c g b hf hn
  have first := ((BoundedTask.of_time (prep.on g)).right (fun t => send (b t)))
  have next := BoundedTask.of_time (execute_easy.on (fun t => (b t,controls (g t))))
  exact (first.compose next).conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    (fun t => congrArg send (execute_exact hw parent (hone t) (axis t) (y t)
      (N t) (base t) (len t) (hf t) (hn t)))

/-- A prefix aligned for each axis is closed under the entire terminal read
trace. The alignment condition is on the four-lane block, not just its stride. -/
theorem walshTerminalStream_prefix_closed {a W : ℕ} (s : Shape)
    (axes : List (Fin (a+1))) (N n : ℕ) (hn : n < N)
    (halign : ∀ axis ∈ axes, 4*(descend (a+1) W axis s).suff ∣ N) :
    ∀ m, walshTerminalSlabDepends (W := W) s axes n m → m < N := by
  induction axes generalizing n with
  | nil => intro m hm; exact hm.symm ▸ hn
  | cons axis rest ih =>
    intro m hm
    obtain ⟨j,hj⟩ := hm
    apply ih _ _ (fun axis ha => halign axis (List.mem_cons_of_mem _ ha)) m hj
    let d := (descend (a+1) W axis s).suff
    have hd : 0 < d := (descend (a+1) W axis s).suff_pos
    obtain ⟨k,hk⟩ := halign axis (by simp)
    change N = (4*d)*k at hk
    have hq : n/d/4 < k := by
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm d 4]
      exact (Nat.div_lt_iff_lt_mul (by positivity)).2 (by rwa [Nat.mul_comm k, ← hk])
    change (n/d/4*4+j.val)*d+n%d < N
    calc
      _ < (n/d/4*4+j.val)*d+d := Nat.add_lt_add_left (Nat.mod_lt _ hd) _
      _ ≤ N := by
        rw [hk, ← Nat.succ_mul, Nat.mul_assoc, Nat.mul_comm d k, ← Nat.mul_assoc]
        apply Nat.mul_le_mul_right
        have := j.isLt
        omega

#print axioms walshTerminalStream_bounded
#print axioms walshTerminalStream_prefix_closed
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
