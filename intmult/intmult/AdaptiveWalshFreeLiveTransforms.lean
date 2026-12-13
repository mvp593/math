/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFreeMiddleExecution
import AdaptiveWalshTerminalChild
import OAI.Computability.NearSquareRoot.PhysicalWalshLaneIndex

namespace AdaptiveTape.SharedExecution

open OAI.Computability.NearSquareRoot KernelPass FixedPoint Space
open OAI.Computability.IntegerMultiplication Code
open scoped Classical

noncomputable section
variable {I : Type} {n r precision : ℕ}

private def pick {m : ℕ} (j : Fin m) (bank : List Dusk.Pair) : Dusk.Pair :=
  Iter.pick ([], []) (bank, tally j.val)

private theorem pick_easy {m : ℕ} (j : Fin m) : Easy (pick j) :=
  (Easy.identity.pair (Easy.const _)).compose (Iter.facile _)

/-- The parked slots are exactly the complement of the physical embedding. -/
def Park (e : Fin r ↪ Fin n) := {j : Fin n // ¬ ∃ a, e a = j}

private instance (e : Fin r ↪ Fin n) : Fintype (Park e) := by unfold Park; infer_instance

private def parkIdx (e : Fin r ↪ Fin n) := (Fintype.equivFin (Park e)).symm

private def parkBank (e : Fin r ↪ Fin n) (x : Fin n → Record precision) : List Dusk.Pair :=
  walshPieceProgBank (fun j => x (parkIdx e j).val)

private def gatherLane (e : Fin r ↪ Fin n) (bank : List Dusk.Pair) :=
  (List.ofFn fun j => pick (e j) bank, List.ofFn fun j => pick (parkIdx e j).val bank)

private theorem gatherLane_easy (e : Fin r ↪ Fin n) : Easy (gatherLane e) :=
  (Toom.easy_ofFn _ (fun j => pick_easy (e j))).pair
    (Toom.easy_ofFn _ (fun j => pick_easy (parkIdx e j).val))

private def returnLane (e : Fin r ↪ Fin n) (banks : List Dusk.Pair × List Dusk.Pair) :=
  List.ofFn fun j => if h : ∃ a, e a = j then pick (Classical.choose h) banks.1
    else pick ((Fintype.equivFin (Park e)) ⟨j, h⟩) banks.2

private theorem returnLane_easy (e : Fin r ↪ Fin n) : Easy (returnLane e) := by
  apply Toom.easy_ofFn
  intro j
  split
  · exact Easy.fst.compose (pick_easy _)
  · exact Easy.snd.compose (pick_easy _)

private def rejoinLane (e : Fin r ↪ Fin n) (x : Fin n → Record precision)
    (y : Fin r → Record precision) (j : Fin n) : Record precision :=
  if h : ∃ a, e a = j then y (Classical.choose h) else x j

/-- Assemble an actual call on a compact gathered lane, not on a full-size
bank containing identity instructions for the other slots. -/
def onLane (e : Fin r ↪ Fin n) (x : WalshPieceState (fun _ : I => precision) (fun _ => n))
    {z ticks room} (p : WalshPieceProg (fun _ => precision) (fun _ => r) (fun i => x i ∘ e) z ticks room) :
    Pass 1 x := by
  let prep := BoundedTask.of_time ((gatherLane_easy e).on (fun i => walshPieceProgBank (x i)))
  let up := BoundedTask.of_time ((returnLane_easy e).on (fun i => (walshPieceProgBank (z i), parkBank e (x i))))
  refine ⟨fun i => rejoinLane e (x i) (z i), _, _, .lane (d := 0) (by decide)
    (fun _ => e) p (fun i => send (parkBank e (x i)))
    (prep.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_)
    (up.conform (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) ?_) ?_ ?_⟩
  · intro i
    simp only [gatherLane, pick, walshPieceProgBank, Iter.entry, parkBank, Function.comp_apply]
    rfl
  · intro i
    apply congrArg send
    apply congrArg List.ofFn
    funext j
    by_cases h : ∃ a, e a = j
    · simp [rejoinLane, h, pick, walshPieceProgBank, Iter.entry]
    · simp only [rejoinLane, dite_eq_right h, pick, walshPieceProgBank, parkBank, parkIdx, Iter.entry]
      exact congrArg (fun a : Park e => Dusk.mark (x i a.val)) ((Fintype.equivFin (Park e)).symm_apply_apply ⟨j,h⟩)
  · intro i j
    have h : ∃ a, e a = e j := ⟨j, rfl⟩
    have eq : Classical.choose h = j := e.injective (Classical.choose_spec h)
    simp [rejoinLane]
  · intro i j h
    simp [rejoinLane, h]

private theorem laneAction (e : Fin r ↪ Fin n) (plan : ℕ → Fin r → WalshArrayEntry (Fin r))
    (t : ℕ) (v : Vector n) :
    let z := exactInterval (fun j => walshArrayOperator (walshLanePlan e plan j)) 0 t v
    (∀ a, z (e a) = exactInterval (fun j => walshArrayOperator (plan j)) 0 t
      (WithLp.toLp 2 fun b => v (e b)) a) ∧
    (∀ j, (¬ ∃ a, e a = j) → z j = v j) := by
  induction t with
  | zero => exact ⟨fun _ => rfl, fun _ _ => rfl⟩
  | succ t ih =>
    constructor
    · intro a
      simp only [exactInterval, ContinuousLinearMap.comp_apply, walshArrayOperator_apply, zero_add]
      have h : ∃ b, e b = e a := ⟨a, rfl⟩
      have eq : Classical.choose h = a := e.injective (Classical.choose_spec h)
      simp only [walshLanePlan, dite_eq_left h, eq]
      cases plan t a <;> simp only [WalshArrayEntry.eval, ih.1]
    · intro j hj
      simp only [exactInterval, ContinuousLinearMap.comp_apply, walshArrayOperator_apply, zero_add,
        walshLanePlan, dite_eq_right hj, WalshArrayEntry.eval]
      exact ih.2 j hj

variable (e : Fin r ↪ Fin n) (x : WalshPieceState (fun _ : I => precision) (fun _ => n))
    {z ticks room} (p : WalshPieceProg (fun _ => precision) (fun _ => r) (fun i => x i ∘ e) z ticks room)

@[simp] theorem onLane_calls : (onLane e x p).code.calls = [(1,0)] := rfl

theorem onLane_action (i : I) (v : Vector n) (a : Fin r) :
    (onLane e x p).action i v (e a) = exactInterval (fun j => walshArrayOperator ((p.segment i).2 j))
      0 (p.segment i).1 (WithLp.toLp 2 fun b => v (e b)) a := by
  rw [Pass.action]
  exact (laneAction e (p.segment i).2 (p.segment i).1 v).1 a

theorem onLane_other (i : I) (v : Vector n) (j : Fin n) (h : ¬ ∃ a, e a = j) :
    (onLane e x p).action i v j = v j := by
  rw [Pass.action]
  exact (laneAction e (p.segment i).2 (p.segment i).1 v).2 j h

@[simp] theorem onLane_out_other (i : I) (j : Fin n) (h : ¬ ∃ a, e a = j) :
    (onLane e x p).out i j = x i j := by simp [onLane, rejoinLane, h]

end

open private loQ loSrc loAcc hiQ hiSrc hiAcc halfQ plus minus minusHalf
  from AdaptiveWalshTerminalChild

noncomputable section
variable {I : Type} {n fibers precision : ℕ}

/-- A lane's layout in its terminal view: all prefix/suffix spectators are
indexed first, and the two active bits last. -/
def terminalCells (fibers : ℕ) : Fin fibers × Fin 4 ≃ Fin (fibers * 4) := finProdFinEquiv

private def termSlot (a : Fin (fibers * 4)) (f : Fin 4 → Fin 4) : Fin (fibers * 4) :=
  let p := (terminalCells fibers).symm a
  terminalCells fibers (p.1, f p.2)

private def butterflies (x : WalshPieceState (fun _ : I => precision) (fun _ => fibers * 4)) : Pass 0 x :=
  let a := mac 0 x (fun j => hermiteFractionValue (loQ ((terminalCells fibers).symm j).2))
    (fun j => termSlot j loSrc) (fun j => termSlot j loAcc)
  let b := mac 0 a.out (fun j => hermiteFractionValue (hiQ ((terminalCells fibers).symm j).2))
    (fun j => termSlot j hiSrc) (fun j => termSlot j hiAcc)
  a.thenDo (b.thenDo (mac 0 b.out (fun _ => hermiteFractionValue (halfQ 0)) id id))

private def terminalProg (x : WalshPieceState (fun _ : I => precision) (fun _ => fibers * 4)) :
    WalshPieceProg (fun _ => precision) (fun _ => fibers * 4) x (butterflies x).out
      (butterflies x).ticks (butterflies x).room := by
  unfold butterflies mac Pass.thenDo
  exact .seq (macProg _ _ _ _) (.seq (macProg _ _ _ _) (macProg _ _ _ _))

/-- Execute the terminal butterflies once on the live lane. Each spectator
fiber within the lane participates in the same three packed scans. -/
def terminalLane (e : Fin (fibers * 4) ↪ Fin n)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) : Pass 1 x :=
  onLane e x (terminalProg (fun i => x i ∘ e))

private theorem terminalLane_proof (x : WalshPieceState (fun _ : I => precision) (fun _ => fibers * 4)) (i : I) :
    (terminalProg x).segment i = (butterflies x).code.segment i := rfl

open private row from AdaptiveWalshTerminalChild

/-- Exact normalized Walsh action on a lane's selected two bits. -/
theorem terminalLane_action (e : Fin (fibers * 4) ↪ Fin n)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) (i : I) (v : Vector n)
    (g : Fin fibers) (b : Fin 4) :
    (terminalLane e x).action i v (e (terminalCells fibers (g,b))) =
      ∑ j : Fin 4, (pairEntry (PhysicalWalshBase.bits b) (PhysicalWalshBase.bits j) : ℂ) *
        v (e (terminalCells fibers (g,j))) := by
  rw [terminalLane, onLane_action, terminalLane_proof, ← Pass.action]
  simp only [butterflies, Pass.then_action, mac_action, id_eq, termSlot, Equiv.symm_apply_apply]
  rw [Fin.sum_univ_four]
  simp only [row]
  fin_cases b <;>
    norm_num [loQ, hiQ, halfQ, loSrc, loAcc, hiSrc, hiAcc, plus, minus, minusHalf,
      hermiteFractionValue, Grid.whole, Grid.tag, Bits.value] <;> ring

/-- The normalized terminal preserves the full bank norm, including parked slots. -/
theorem terminalLane_isometry (e : Fin (fibers * 4) ↪ Fin n)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) (i : I) (v : Vector n) :
    ‖(terminalLane e x).action i v‖ = ‖v‖ := by
  let y := (terminalLane e x).action i v
  let lane := Finset.univ.map e
  have split (u : Vector n) : ‖u‖ ^ 2 =
      (∑ a : Fin (fibers * 4), ‖u (e a)‖ ^ 2) + ∑ a ∈ Finset.univ \ lane, ‖u a‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.sum_map Finset.univ e (fun a => ‖u a‖ ^ 2)]
    exact (Finset.sum_sdiff (Finset.subset_univ lane)).symm.trans (add_comm _ _)
  have active : (∑ a : Fin (fibers * 4), ‖y (e a)‖ ^ 2) =
      ∑ a : Fin (fibers * 4), ‖v (e a)‖ ^ 2 := by
    rw [← Equiv.sum_comp (terminalCells fibers), ← Equiv.sum_comp (terminalCells fibers)]
    simp only [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro g _
    simp only [y, terminalLane_action, Fin.sum_univ_four, row]
    norm_num [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    ring
  have parked : (∑ a ∈ Finset.univ \ lane, ‖y a‖ ^ 2) =
      ∑ a ∈ Finset.univ \ lane, ‖v a‖ ^ 2 := by
    apply Finset.sum_congr rfl
    intro a ha
    have h : ¬ ∃ b, e b = a := by
      rintro ⟨b, rfl⟩
      exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_map.mpr ⟨b, Finset.mem_univ _, rfl⟩)
    rw [show y a = v a from onLane_other _ _ _ i v a h]
  apply le_antisymm
  · apply le_of_sq_le_sq _ (norm_nonneg v)
    rw [split y, split v, active, parked]
  · apply le_of_sq_le_sq _ (norm_nonneg y)
    rw [split y, split v, active, parked]

#print axioms terminalLane_isometry

@[simp] theorem terminalLane_calls (e : Fin (fibers * 4) ↪ Fin n)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) :
    (terminalLane e x).code.calls = [(1,0)] := rfl

open private exactFraction exactFraction_spec from AdaptiveWalshGeneratedNodeIdentity
/-- A packed MAC has one local rounding fault at each row that fits. -/
theorem mac_row_fault {k l : ℕ} (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → ℚ) (a b : Fin n → Fin n) (i : I) (z : Fin n)
    (fit : ‖(mac l x q a b).action i (recordArray (x i)) z‖ ≤ (2 : ℝ)^(24*k)) :
    ‖value k ((mac l x q a b).out i z) - (mac l x q a b).action i (recordArray (x i)) z‖ ≤
      1 / (2 : ℝ)^(70*k) := by
  rw [mac_action] at fit ⊢
  have h := walshFixedPointMulAdd_accuracy (exactFraction (q z)) (x i (a z)) (x i (b z))
    (exactFraction_spec (q z)).2 (walshFixedPoint_headroom _ (by
      simpa only [(exactFraction_spec (q z)).1, Complex.ofReal_ratCast, recordArray, WithLp.ofLp_toLp] using fit))
  change ‖value k (walshGrainMulAdd (exactFraction (q z)) (x i (a z)) (x i (b z))) -
    ((q z : ℂ) * value k (x i (a z)) + value k (x i (b z)))‖ ≤ _
  simpa only [(exactFraction_spec (q z)).1, Complex.ofReal_ratCast, recordArray, WithLp.ofLp_toLp] using h

#print axioms mac_row_fault

theorem mac_row_gain {k l : ℕ} (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → ℚ) (a b : Fin n → Fin n) (i : I) (v : Vector n) (B : ℝ)
    (hB : 0 ≤ B) (hq : ∀ z, |(q z : ℝ)| ≤ 1) (hv : ∀ z, ‖v z‖ ≤ B) (z : Fin n) :
    ‖(mac l x q a b).action i v z‖ ≤ 2 * B := by
  rw [mac_action]
  have hn : ‖(q z : ℂ)‖ ≤ 1 := by rw [← Complex.ofReal_ratCast, Complex.norm_real]; exact hq z
  refine (norm_add_le ..).trans ?_
  rw [norm_mul]
  have hh := mul_le_mul hn (hv (a z)) (norm_nonneg _) zero_le_one
  linarith only [hh, hv (b z)]

private theorem mac_row_propagate {k l : ℕ} (x : WalshPieceState (fun _ : I => k) (fun _ => n))
    (q : Fin n → ℚ) (a b : Fin n → Fin n) (i : I) (v : Vector n) (D : ℝ)
    (hD : 0 ≤ D) (hq : ∀ z, |(q z : ℝ)| ≤ 1)
    (hv : ∀ z, ‖value k (x i z) - v z‖ ≤ D)
    (fit : ∀ z, ‖(mac l x q a b).action i (recordArray (x i)) z‖ ≤ (2 : ℝ)^(24*k))
    (z : Fin n) : ‖value k ((mac l x q a b).out i z) - (mac l x q a b).action i v z‖ ≤
      2 * D + 1 / (2 : ℝ)^(70*k) := by
  let f := (mac l x q a b).action i
  let u := recordArray (x i)
  rw [show value k ((mac l x q a b).out i z) - f v z =
    (value k ((mac l x q a b).out i z) - f u z) + f (u-v) z by
      rw [map_sub]; change _ = (_ - f u z) + (f u z - f v z); ring]
  exact (norm_add_le ..).trans (by linarith only [mac_row_fault x q a b i z (fit z), mac_row_gain (l := l) x q a b i (u-v) D hD hq hv z])

/-- The two unnormalized scans and the final scaling scan have successive
row prefix bounds `2B`, `4B+2ε`, `8B+6ε`. Their rounded discrepancy
against the *normalized* exact block is at most `7ε` per live row. -/
theorem terminalLane_row_fault (e : Fin (fibers * 4) ↪ Fin n)
    (x : WalshPieceState (fun _ : I => precision) (fun _ => n)) (i : I) (B : ℝ)
    (hB : 0 ≤ B) (input : ∀ z, ‖value precision (x i z)‖ ≤ B)
    (fit : 8 * B + 6 * (1 / (2 : ℝ)^(70*precision)) ≤ (2 : ℝ)^(24*precision))
    (z : Fin n) : ‖value precision ((terminalLane e x).out i z) -
      (terminalLane e x).action i (recordArray (x i)) z‖ ≤ 7 * (1 / (2 : ℝ)^(70*precision)) := by
  let ε : ℝ := 1 / (2 : ℝ)^(70*precision)
  have hε : 0 ≤ ε := by positivity
  change 8 * B + 6 * ε ≤ _ at fit
  let y : WalshPieceState (fun _ : I => precision) (fun _ => fibers * 4) := fun i => x i ∘ e
  let q₁ (j : Fin (fibers * 4)) := hermiteFractionValue (loQ ((terminalCells fibers).symm j).2)
  let q₂ (j : Fin (fibers * 4)) := hermiteFractionValue (hiQ ((terminalCells fibers).symm j).2)
  let q₃ (_ : Fin (fibers * 4)) := hermiteFractionValue (halfQ 0)
  let a := mac 0 y q₁ (fun j => termSlot j loSrc) (fun j => termSlot j loAcc)
  let b := mac 0 a.out q₂ (fun j => termSlot j hiSrc) (fun j => termSlot j hiAcc)
  let c := mac 0 b.out q₃ id id
  have h₁ : ∀ j, |(q₁ j : ℝ)| ≤ 1 := by
    intro j; dsimp [q₁, loQ]; split <;> norm_num [plus, minus, hermiteFractionValue, Grid.whole, Grid.tag]
  have h₂ : ∀ j, |(q₂ j : ℝ)| ≤ 1 := by
    intro j; dsimp [q₂, hiQ]; split <;> norm_num [plus, minus, hermiteFractionValue, Grid.whole, Grid.tag]
  have h₃ : ∀ j, |(q₃ j : ℝ)| ≤ 1 := by
    intro j; norm_num [q₃, halfQ, minusHalf, hermiteFractionValue, Grid.whole, Grid.tag]
  have g₁ := mac_row_gain (l := 0) y q₁ (fun j => termSlot j loSrc) (fun j => termSlot j loAcc) i (recordArray (y i)) B hB h₁ (fun j => input (e j))
  have f₁ : ∀ j, ‖a.action i (recordArray (y i)) j‖ ≤ (2 : ℝ)^(24*precision) :=
    fun j => (g₁ j).trans (by linarith)
  have s₁ : ∀ j, ‖value precision (a.out i j)‖ ≤ 2*B+ε := fun j =>
    (norm_le_norm_sub_add _ (a.action i (recordArray (y i)) j)).trans
      (by linarith only [g₁ j, mac_row_fault y q₁ _ _ i j (f₁ j)])
  have g₂ := mac_row_gain (l := 0) a.out q₂ (fun j => termSlot j hiSrc) (fun j => termSlot j hiAcc) i (recordArray (a.out i)) (2*B+ε) (by positivity) h₂ s₁
  have f₂ : ∀ j, ‖b.action i (recordArray (a.out i)) j‖ ≤ (2 : ℝ)^(24*precision) :=
    fun j => (g₂ j).trans (by linarith)
  have s₂ : ∀ j, ‖value precision (b.out i j)‖ ≤ 4*B+3*ε := fun j =>
    (norm_le_norm_sub_add _ (b.action i (recordArray (a.out i)) j)).trans
      (by linarith only [g₂ j, mac_row_fault a.out q₂ _ _ i j (f₂ j)])
  have g₃ := mac_row_gain (l := 0) b.out q₃ id id i (recordArray (b.out i)) (4*B+3*ε) (by positivity) h₃ s₂
  have f₃ : ∀ j, ‖c.action i (recordArray (b.out i)) j‖ ≤ (2 : ℝ)^(24*precision) :=
    fun j => (g₃ j).trans (by linarith)
  have d₁ : ∀ j, ‖value precision (a.out i j) - a.action i (recordArray (y i)) j‖ ≤ ε :=
    fun j => mac_row_fault y q₁ _ _ i j (f₁ j)
  have d₂ : ∀ j, ‖value precision (b.out i j) - b.action i (a.action i (recordArray (y i))) j‖ ≤ 3*ε :=
    fun j => (mac_row_propagate a.out q₂ _ _ i _ ε hε h₂ d₁ f₂ j).trans (by dsimp [ε]; ring_nf; rfl)
  by_cases hz : ∃ a, e a = z
  · obtain ⟨j,rfl⟩ := hz
    rw [terminalLane, onLane_action, terminalLane_proof, ← Pass.action]
    have hit : (onLane e x (terminalProg y)).out i (e j) = c.out i j := by
      have h : ∃ a, e a = e j := ⟨j,rfl⟩
      have eq : Classical.choose h = j := e.injective (Classical.choose_spec h)
      change rejoinLane e (x i) (c.out i) (e j) = _
      simp [rejoinLane, h, eq]
    rw [show (onLane e x (terminalProg (fun i => x i ∘ e))).out i (e j) = c.out i j from hit]
    change ‖value precision (c.out i j) - (a.thenDo (b.thenDo c)).action i (recordArray (y i)) j‖ ≤ _
    simp only [Pass.then_action]
    exact (mac_row_propagate b.out q₃ id id i _ (3*ε) (by positivity) h₃ d₂ f₃ j).trans
      (by dsimp [ε]; ring_nf; rfl)
  · rw [terminalLane, onLane_other _ _ _ i _ z hz, onLane_out_other _ _ _ i z hz]
    change ‖value precision (x i z) - value precision (x i z)‖ ≤ _
    simp [sub_self, hε]

#print axioms terminalLane_row_fault

section Physical
open PhysicalWalshNode

private theorem terminalCount (A : ℕ) (s : Shape) (h : s.level = 0) :
    count A s = (s.pref * s.suff) * 4 := by
  simp [count, PhysicalWalshNode.inner, grow, h]; ring

/-- Physical level-one child: same selected role, quotient/remainder layout,
and strided two-bit active field as `PhysicalWalshNode.descend`. -/
def physicalEmbedding {A W : ℕ} (s : Shape) (hs : s.level = 1)
    (hd : W ^ s.level ∣ s.pref) (axis : Fin A) (role : Fin W) :
    Fin (((descend A W axis s).pref * (descend A W axis s).suff) * 4) ↪ Fin (count A s) :=
  let d := descend A W axis s
  let pos : 0 < s.level := by omega
  let groupCast : groups W s * W * PhysicalWalshNode.inner A s = count A s := by
    rw [groups_mul pos hd, count]
  let toChild : Fin ((d.pref * d.suff) * 4) ≃ Fin (d.pref * (4 * d.suff)) :=
    (terminalCells (d.pref * d.suff)).symm.trans <|
    (Equiv.prodCongr finProdFinEquiv.symm (Equiv.refl (Fin 4))).trans <|
    (Equiv.prodAssoc (Fin d.pref) (Fin d.suff) (Fin 4)).trans <|
    (Equiv.prodCongr (Equiv.refl (Fin d.pref)) ((Equiv.prodComm (Fin d.suff) (Fin 4)).trans finProdFinEquiv)).trans
      finProdFinEquiv
  let countCast : d.pref * (4 * d.suff) = groups W s * PhysicalWalshNode.inner A s := by
    rw [← child_count s axis pos]
    simp [count, PhysicalWalshNode.inner, grow, d, descend, hs]
  ((toChild.trans (finCongr countCast)).toEmbedding.trans
    ⟨fun j => (PhysicalWalsh.ChildLanes.laneEquiv (groups W s) W (PhysicalWalshNode.inner A s)).symm (role,j),
      fun _ _ eq => congrArg Prod.snd ((PhysicalWalsh.ChildLanes.laneEquiv _ _ _).symm.injective eq)⟩).trans
    (finCongr groupCast).toEmbedding

/-- The transform actually run on a selected physical role at level one. -/
def physicalChild {A W : ℕ} (s : Shape) (hs : s.level = 1) (hd : W ^ s.level ∣ s.pref)
    (axis : Fin A) (role : Fin W) (x : WalshPieceState (fun _ : I => precision) (fun _ => count A s)) : Pass 1 x :=
  terminalLane (physicalEmbedding s hs hd axis role) x

@[simp] theorem physicalChild_calls {A W : ℕ} (s : Shape) (hs : s.level = 1) (hd : W ^ s.level ∣ s.pref)
    (axis : Fin A) (role : Fin W) (x : WalshPieceState (fun _ : I => precision) (fun _ => count A s)) :
    (physicalChild s hs hd axis role x).code.calls = [(1,0)] := rfl

theorem physicalChild_volume {A W : ℕ} (s : Shape) (hs : s.level = 1) (hd : W ^ s.level ∣ s.pref)
    (axis : Fin A) : W * (((descend A W axis s).pref * (descend A W axis s).suff) * 4) = count A s := by
  rw [← terminalCount A _ (by simp [descend, hs])]
  exact volume_split s axis (by omega) hd

/-- The full parent action on the active role is the strided terminal
Fourier row, in the same physical embedding used by the command. -/
theorem physicalChild_action {A W : ℕ} (s : Shape) (hs : s.level = 1) (hd : W ^ s.level ∣ s.pref)
    (axis : Fin A) (role : Fin W) (x : WalshPieceState (fun _ : I => precision) (fun _ => count A s))
    (i : I) (v : Vector (count A s)) (g : Fin ((descend A W axis s).pref * (descend A W axis s).suff))
    (b : Fin 4) :
    let e := physicalEmbedding s hs hd axis role
    (physicalChild s hs hd axis role x).action i v (e (terminalCells _ (g,b))) =
      ∑ j : Fin 4, (pairEntry (PhysicalWalshBase.bits b) (PhysicalWalshBase.bits j) : ℂ) *
        v (e (terminalCells _ (g,j))) :=
  terminalLane_action _ x i v g b

/-- Both the exact action and the rounded records restore every spectator. -/
theorem physicalChild_other {A W : ℕ} (s : Shape) (hs : s.level = 1) (hd : W ^ s.level ∣ s.pref)
    (axis : Fin A) (role : Fin W) (x : WalshPieceState (fun _ : I => precision) (fun _ => count A s))
    (i : I) (v : Vector (count A s)) (j : Fin (count A s))
    (h : ¬ ∃ a, physicalEmbedding s hs hd axis role a = j) :
    (physicalChild s hs hd axis role x).action i v j = v j ∧
    (physicalChild s hs hd axis role x).out i j = x i j :=
  ⟨onLane_other _ _ _ i v j h, onLane_out_other _ _ _ i j h⟩

private theorem pairVal {a b : ℕ} (x : Fin a) (y : Fin b) :
    (finProdFinEquiv (x,y)).val = x.val * b + y.val := by
  change y.val + b * x.val = _
  ac_rfl

/-- Verify the gather against the physical flat-bank ordinals, not just
against an abstract finite-type equivalence. -/
theorem physicalEmbedding_val {A W : ℕ} (s : Shape) (hs : s.level = 1) (hd : W ^ s.level ∣ s.pref)
    (axis : Fin A) (role : Fin W)
    (g : Fin (descend A W axis s).pref) (t : Fin (descend A W axis s).suff) (b : Fin 4) :
    let j := (g.val * 4 + b.val) * (descend A W axis s).suff + t.val
    let R := PhysicalWalshNode.inner A s
    (physicalEmbedding s hs hd axis role (terminalCells _ (finProdFinEquiv (g,t), b))).val =
      (j / R * W + role.val) * R + j % R := by
  simp only [physicalEmbedding, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.trans_apply,
    terminalCells, Equiv.symm_apply_apply, Equiv.prodCongr_apply, Prod.map, Equiv.refl_apply,
    Equiv.prodAssoc_apply, Equiv.prodComm_apply, Prod.swap, finCongr_apply, PhysicalWalsh.ChildLanes.laneEquiv,
    Equiv.coe_fn_symm_mk, Function.Embedding.coeFn_mk, Fin.val_cast, pairVal, Fin.divNat, Fin.modNat]
  rw [show g.val * (4 * (descend A W axis s).suff) +
    (b.val * (descend A W axis s).suff + t.val) =
    (g.val * 4 + b.val) * (descend A W axis s).suff + t.val by ring]

/-- Specialization to a legal agenda entry. Lane width and radix come from the
same generated geometry used by the reached projection. -/
def scheduledPhysicalChild {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (WalshGeneratedPhysical.agenda bits).length)
    (hs : ((WalshGeneratedPhysical.agenda bits).get j).level = 1)
    (axis : Fin (WalshGeneratedPhysical.A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k))
    (x : WalshPieceState (fun _ : I => precision)
      (fun _ => count (WalshGeneratedPhysical.A k) ((WalshGeneratedPhysical.agenda bits).get j))) : Pass 1 x :=
  physicalChild _ hs (WalshGeneratedPhysical.geometry bits j).2.2 axis
    (WalshGeneratedPhysical.role w b) x

@[simp] theorem scheduledPhysicalChild_calls {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (WalshGeneratedPhysical.agenda bits).length)
    (hs : ((WalshGeneratedPhysical.agenda bits).get j).level = 1)
    (axis : Fin (WalshGeneratedPhysical.A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k))
    (x : WalshPieceState (fun _ : I => precision)
      (fun _ => count (WalshGeneratedPhysical.A k) ((WalshGeneratedPhysical.agenda bits).get j))) :
    (scheduledPhysicalChild bits j hs axis w b x).code.calls = [(1,0)] := rfl

theorem scheduledPhysicalChild_rounded {k : ℕ} (bits : Finset (Fin k))
    (j : Fin (WalshGeneratedPhysical.agenda bits).length)
    (hs : ((WalshGeneratedPhysical.agenda bits).get j).level = 1)
    (axis : Fin (WalshGeneratedPhysical.A k)) (w : WalshFilmLabel k)
    (b : Fin (walshShiftCount k))
    (x : WalshPieceState (fun _ : I => precision)
      (fun _ => count (WalshGeneratedPhysical.A k) ((WalshGeneratedPhysical.agenda bits).get j))) :
    let a := scheduledPhysicalChild bits j hs axis w b x
    WalshOpenPiece.Runs a.code.command a.ticks a.room
      (fun i => send (walshPieceProgBank (x i))) (fun i => send (walshPieceProgBank (a.out i))) :=
  (scheduledPhysicalChild bits j hs axis w b x).code.runs

#print axioms scheduledPhysicalChild_rounded
#print axioms scheduledPhysicalChild_calls
#print axioms physicalEmbedding_val
#print axioms physicalChild_action
#print axioms physicalChild_other
#print axioms physicalChild_calls
#print axioms physicalChild_volume

end Physical

#print axioms terminalLane_action
#print axioms terminalLane_calls

#print axioms onLane_action
#print axioms onLane_other
#print axioms onLane_calls

end
end AdaptiveTape.SharedExecution
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
