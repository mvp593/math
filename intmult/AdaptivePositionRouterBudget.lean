/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.CRTPositionCommand
import OAI.Computability.NearSquareRoot.PhysicalWalshPositionCommandRate
import OAI.Computability.NearSquareRoot.PhysicalWalshPositionCommand

/-! Run the pinned position command using a width-dependent clock. The
same tape program carves its high prefixes and scans one row at a time.
The explicit high-prefix bound pays for the entire grouped row's running
time inside the workspace budget of the original array. -/

namespace OAI.Computability.NearSquareRoot

open IntegerMultiplication IntegerMultiplication.Code IntegerMultiplication.Strip
open IntegerMultiplication.Adic IntegerMultiplication.Loom
open Space Controlled Controlled.PositionProgram Controlled.PositionRows

noncomputable section

namespace Controlled.PositionRows.RowCommand

open CommonRegisters GeneratorSyntax Filter Window.Packets
open private cut_mono from OAI.Computability.NearSquareRoot.CRTPositionRowCommandRun

/-- The grouped instruction receives the actual carved row and its encoded
table. The supplied width-dependent factor bounds its elapsed steps. -/
def GroupedRunsAtRate (core : Cmd) (F : ℕ → ℕ) : Prop :=
  ∃ d : ℕ, ∀ {Y : Type} (select : Y → Window.Row),
    (∀ y, payloadBits d (select y).1.k ≤ (select y).1.lo) →
    EffectiveTask.Runs core (fun y => RowCommandLow.rowVolume (select y) * F (select y).1.k)
      (RowCommandLow.middleInput ∘ select) (RowCommandLow.groupedOut ∘ select)

/- The following two compositions use the same row commands and bounds as
CRTPositionRowCommandRun. Only the width-dependent clock changes. -/

theorem windowRunsAtRate {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k) (core : Cmd)
    (has : GroupedRunsAtRate core F) :
    ∃ D : ℕ, ∀ {I : Type} (pick : I → Window),
      (∀ i, payloadBits D (pick i).k ≤ (pick i).lo) →
      (∀ i, payloadBits D (pick i).k ≤ (pick i).hi) →
      (∀ i, F (pick i).k ≤ 2^(pick i).hi) →
      EffectiveBoundedTask.Runs (command core) (fun i => vol (pick i)*(F (pick i).k+1))
        (vol ∘ pick) ((fun x => .fork (Window.regime.header x) (flat x)) ∘ pick) (result ∘ pick) := by
  obtain ⟨d,hd⟩ := has
  let D := max Window.Packets.degree (max d RowCommandLow.degree)
  refine ⟨D,fun pick low high budget => ?_⟩
  have k₁ := fun i => cut_mono (le_max_left ..) (low i)
  have k₂ := fun i => cut_mono (le_max_left ..) (high i)
  obtain ⟨first,last,hi,ho⟩ := commandRuns pick k₁ k₂
  let highSeries i := line 2 (pick i).hi
  let z (i : Sigma (fun i => Block 2 (pick i).hi)) : Window.Row := ⟨pick i.1,i.2⟩
  let factor i := F (pick i).k
  let W i := 2^(pick i).mid*(2^(pick i).lo*(pick i).w)
  have grouped := hd z (fun a => cut_mono ((le_max_left ..).trans (le_max_right ..)) (low a.1))
  have framed := RowCommandLow.frame_runs z (fun a => cut_mono ((le_max_right ..).trans (le_max_right ..))
    (low a.1)) core _ grouped
  have hr i : 1 ≤ factor i := positive _
  have cost := framed.bound (b := fun a => W a.1*factor a.1) 2 (fun a => by
    change W a.1*factor a.1+W a.1+1 ≤ 2 * (W a.1*factor a.1+1)
    have h := Nat.mul_le_mul_left (W a.1) (hr a.1)
    rw [Nat.mul_one] at h
    omega)
  have scan := RowCommandScan.seriesRows (RowCommandLow.frameCmd core) highSeries
    (fun i a => rowIn ⟨pick i,a⟩) (fun i a => rowOut ⟨pick i,a⟩) W (vol ∘ pick) factor
    cost capCoefficient hi ho (fun i => by
      dsimp only [highSeries,W,Function.comp_apply,vol]
      rw [lineSize,← Nat.mul_assoc,← Nat.mul_assoc,← pow_add,← pow_add]
      have := (pick i).fit
      rw [show (pick i).hi+(pick i).mid+(pick i).lo = (pick i).k by unfold Window.mid; omega])
    (fun i => by simpa only [highSeries,lineSize] using budget i)
  have run := PhysicalWalsh.AgendaOps.compose (PhysicalWalsh.AgendaOps.compose first scan) last
  exact run.bound 3 1 (fun i => by
    change vol (pick i)+vol (pick i)*(factor i+1)+vol (pick i)+1 ≤ 3*(vol (pick i)*(factor i+1)+1)
    rw [Nat.mul_succ]; omega) (fun i => by simp)

theorem tableMiddleAtRate {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k) (core : Cmd)
    (has : GroupedRunsAtRate core F) :
    ∃ D : ℕ, ∀ {I : Type} (k lo hi : I → ℕ) (fit : ∀ i, lo i+hi i ≤ k i)
      {U : I → Type} (u : (i : I) → Series (U i)) (_pos : ∀ i, 0 < (u i).count)
      (q : (i : I) → Equiv.Perm (Fin (k i-lo i-hi i)))
      (f : (i : I) → Block 2 (k i) → U i → Bead),
      (∀ i, payloadBits D (k i) ≤ lo i) → (∀ i, payloadBits D (k i) ≤ hi i) →
      (∀ i, F (k i) ≤ 2^(hi i)) →
      let V i := 2^(k i)*(u i).count
      EffectiveBoundedTask.Runs (command core) (fun i => V i*(F (k i)+1)) V
        (fun i => .fork (send (tally (hi i),tally (k i-lo i-hi i),tally (lo i),Reflections.table (q i)))
          (cloth (fun i => line 2 (k i)) u f i))
        (cloth (fun i => line 2 (k i)) u (fun i a => f i (ReserveTile.lift (fit i) (flatBitPullback (q i)) a))) := by
  obtain ⟨D,run⟩ := windowRunsAtRate positive core has
  refine ⟨D,fun k lo hi fit U u pos q f low high factor => ?_⟩
  let pick i : Window := ⟨k i,lo i,hi i,(u i).count,pos i,fit i,q i,fun z j => f i z ((u i).follow j)⟩
  have h := run pick low high factor
  have cell (i) (a : Block 2 (k i)) : cells (pick i) a = strip (u i) (f i a) :=
    Controlled.PositionProgram.stripe_natural_follow (u i) (fun j => send (f i a j))
  refine PhysicalWalsh.AgendaOps.conform h (fun _ => rfl) (fun _ => rfl) ?_ ?_
  · intro i
    exact congrArg (Tree.fork _) (congrArg (stripe _) (funext (cell i)))
  · intro i
    exact congrArg (stripe _) (funext (fun a => cell i ((pick i).routed a)))

end Controlled.PositionRows.RowCommand

namespace Controlled.PositionCmd

open EffectiveBoundedTask GeneratorSyntax ReserveStage KernelEffectiveFamily CommonRegisters
open private takeStep from OAI.Computability.NearSquareRoot.CRTPositionFourCommandRun

set_option maxHeartbeats 1200000 in
/-- Parameterized by the named compiled table schedule, the explicit command
reads all three widths and twelve stage keys from actual tape. -/
theorem reserveRunsAtRate {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k) (core : Cmd)
    (hc : RowCommand.GroupedRunsAtRate core F) :
    ∃ D : ℕ, ∀ {I : Type} (k lo hi : I → ℕ)
    (_cap : ∀ i, lo i+hi i ≤ k i/2-2)
    {U : I → Type} (u : (i : I) → Series (U i)) (_pos : ∀ i, 0<(u i).count)
    (p : (i : I) → Equiv.Perm (Fin (k i))) (f : (i : I) → Block 2 (k i) → U i → Bead),
    (∀ i, payloadBits D (k i) ≤ lo i) → (∀ i, payloadBits D (k i) ≤ hi i) →
    (∀ i, F (k i) ≤ 2^(hi i)) →
    let V i := 2^(k i)*(u i).count
    EffectiveBoundedTask.Runs (reserveCmd core)
      (fun i => (lo i+hi i+1)*V i + V i*(F (k i)+1)) V
      (fun i => .fork (send (tally (lo i),tally (hi i),Reflections.table (p i)))
        (cloth (fun i => line 2 (k i)) u f i))
      (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  obtain ⟨D,mid⟩ := RowCommand.tableMiddleAtRate positive core hc
  refine ⟨D,fun k lo hi cap U u pos p f low high enough => ?_⟩
  let V i := 2^k i*(u i).count
  let W i := 5*V i
  let T i := (lo i+hi i+1)*W i + V i*(F (k i)+1)
  let stages i := four (p i) (cap i)
  let s (j : Fin 4) i := ReserveProgram.atStage (p i) (cap i) j
  have fit i : lo i+hi i ≤ k i := by have := cap i; omega
  let m i (a : ReserveStage (k i) (lo i) (hi i)) := ReserveTile.lift (fit i) (flatBitPullback a.inner)
  let act i (n : ℕ) := flatReads ((stages i).take n) (m i)
  let current (j : Fin 5) i a := f i (act i j.val a)
  let file (j : Fin 5) := cloth (fun i => line 2 (k i)) u (current j)
  have wc (y : (i : _) → Block 2 (k i) → U i → Bead) i :
      (cloth (fun i => line 2 (k i)) u y i).count ≤ W i :=
    ReserveSmall.beadClothCap k (fun i => (u i).count) u y pos (fun _ => le_rfl) i
  have room i : W i ≤ T i := (Nat.le_mul_of_pos_left (W i) (Nat.succ_pos _)).trans (Nat.le_add_right _ _)
  let pick i : PreCase := ⟨k i,lo i,hi i,p i,cap i,W i,
    (Nat.le_mul_of_pos_right (2^k i) (pos i)).trans (Nat.le_mul_of_pos_left _ (by decide : 0<5)),
    file 0 i,wc _ i⟩
  have step (j : Fin 4) : EffectiveBoundedTask.Runs (stageCmd (swapCmd false) (RowCommand.command core) (swapCmd true))
      T W (fun i => shell (s j i) (file j.castSucc i)) (file j.succ) := by
    have h (i) := four_bounds (p i) (cap i) (s j i) (ReserveProgram.atStage_mem (p i) (cap i) j)
    let y i := current j.castSucc i ∘ swapsFlat (s j i).moves
    let z i := y i ∘ (m i (s j i))
    have len i := (h i).1.trans (fit i)
    have fast i : ((s j i).moves.length+1)*W i ≤ T i :=
      (Nat.mul_le_mul_right _ (Nat.succ_le_succ (h i).1)).trans (Nat.le_add_right _ _)
    have fwd := (swap_runs false k W (fun i => (s j i).moves) (fun i => (h i).2.1) len
      (fun i a => strip (u i) (current j.castSucc i a)) (wc _)).mono fast (fun _ => le_rfl)
    have work := (mid k lo hi fit u pos (fun i => (s j i).inner) y low high enough).mono (t' := T) (s' := W)
      (fun i => Nat.le_add_left _ _) (fun i => Nat.le_mul_of_pos_left (V i) (by decide : 0<5))
    have back := (swap_runs true k W (fun i => (s j i).moves) (fun i => (h i).2.1) len
      (fun i a => strip (u i) (z i a)) (wc _)).mono fast (fun _ => le_rfl)
    apply stage_runs (s j) room (keyBound_on pick j) fwd work
    apply PhysicalWalsh.AgendaOps.conform back (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro i
    apply congrArg (stripe (line 2 (k i)))
    funext a
    apply congrArg (strip (u i))
    apply congrArg (f i)
    change (act i j.val) ((s j i).flatRead (m i (s j i)) a) = act i (j.val+1) a
    exact (takeStep (stages i) (m i) (j := j.val) (by simp [stages]) a).symm
  have body := four_runs (s := s) file room (keyBound_on pick) step
  have prep := (prepare_runs.on pick).mono room (fun _ => le_rfl)
  have all := prep.sequence body
  apply PhysicalWalsh.AgendaOps.conform (all.bound (t' := fun i => (lo i+hi i+1)*V i + V i*(F (k i)+1))
    (s' := V) 5 5 (fun i => ?_) (fun i => ?_))
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  · intro i
    change stripe _ (fun a => strip (u i) (f i (flatReads ((stages i).take 4) (m i) a))) = _
    have len : (stages i).length = 4 := length_four _ _
    rw [← len,List.take_length,show flatReads (stages i) (m i) = flatBitPullback (p i) from four_canonicalReads _ _]
    rfl
  · dsimp only [T,W]
    nlinarith only [Nat.zero_le (V i*(F (k i)+1))]
  · change 5*V i+1 ≤ 5*(V i+1)
    omega


/-- Combine the same fixed reserve and cutoff commands at a supplied clock.
Only the two logarithmic reserve widths are read from the command literals. -/
theorem positionRunsAtRate {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k)
    (core : Cmd) (hc : RowCommand.GroupedRunsAtRate core F)
    (e : ℕ) (highFits : ∀ k : ℕ, 0 < k → F k ≤ 2 ^ payloadBits e k) :
    ∃ a b K : ℕ, ∀ {I : Type} (k : I → ℕ) {U : I → Type} (u : (i : I) → Series (U i))
      (_pos : ∀ i, 0 < (u i).count) (p : (i : I) → Equiv.Perm (Fin (k i)))
      (f : (i : I) → Block 2 (k i) → U i → Bead),
      let V i := 2 ^ (k i) * (u i).count
      Runs (positionCmd K a b core)
        (fun i => (payloadBits a (k i) + payloadBits b (k i) + 1) * V i + V i * (F (k i) + 1))
        V (fun i => .fork (send (Reflections.table (p i))) (cloth (fun i => line 2 (k i)) u f i))
        (cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))) := by
  obtain ⟨a, large⟩ := reserveRunsAtRate positive core hc
  let b := max a e
  obtain ⟨K, fits⟩ := Filter.eventually_atTop.1 (ReserveShort.eventually_two_reserves a b)
  refine ⟨a, b, K, ?_⟩
  intro I k U u pos p f V
  let T i := (payloadBits a (k i) + payloadBits b (k i) + 1) * V i + V i * (F (k i) + 1)
  let data := cloth (fun i => line 2 (k i)) u f
  let output := cloth (fun i => line 2 (k i)) u (fun i z => f i (flatBitPullback (p i) z))
  have area i : 2 ^ (k i) ≤ V i := Nat.le_mul_of_pos_right _ (pos i)
  have room i : V i ≤ T i :=
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_add_left _ _)
  have dataSize i : (data i).count ≤ 5 * V i :=
    ReserveSmall.beadClothCap k (fun i => (u i).count) u f pos (fun _ => le_rfl) i
  apply cutoff_runs K k T V p data output room area 5
    (fun i => (dataSize i).trans (Nat.mul_le_mul_left 5 (Nat.le_succ _)))
  · let J := {i : I // K < k i}
    let width (j : J) := k j.val
    let degreeLo (j : J) := payloadBits a (width j)
    let degreeHi (j : J) := payloadBits b (width j)
    have runs := large width degreeLo degreeHi
      (fun j => fits (width j) j.property.le)
      (fun j => u j.val) (fun j => pos j.val) (fun j => p j.val) (fun j => f j.val)
      (fun _ => le_rfl)
      (fun j => Nat.mul_le_mul_right (Nat.clog 2 (width j + 1)) (le_max_left a e))
      (fun j => (highFits (width j) (Nat.zero_lt_of_lt j.property)).trans
        (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (le_max_right a e))))
    have prep := width_runs a b width (fun j => V j.val) (fun j => p j.val)
      (fun j => area j.val) (fun j => data j.val) 5 (fun j => dataSize j.val)
    exact (prep.mono (fun j => room j.val) (fun _ => le_rfl)).sequence runs
  · exact (small_cloth_runs K (fun i : {i : I // k i ≤ K} => k i.val)
      (fun i => (u i.val).count) (fun i => u i.val) (fun i => p i.val) (fun i => f i.val)
      (fun i => i.property) (fun i => pos i.val) (fun _ => le_rfl)).mono
        (fun i => room i.val) (fun _ => le_rfl)

end Controlled.PositionCmd

#print axioms Controlled.PositionRows.RowCommand.windowRunsAtRate
#print axioms Controlled.PositionCmd.positionRunsAtRate

namespace PhysicalWalsh.GatherProgram

open FixedPoint PositionCloth

/-- Use the actual position table and fixed-point record cloth with the
width-dependent command. Both CRT placement and Walsh routing use this ABI. -/
theorem nativeRunsAtRate {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k) (core : Cmd)
    (hc : RowCommand.GroupedRunsAtRate core F)
    (e : ℕ) (highFits : ∀ k : ℕ, 0 < k → F k ≤ 2 ^ payloadBits e k) (P : ℕ) :
    ∃ a b K : ℕ,
      NativeAt (PositionCmd.positionCmd K a b core)
        (fun q : NativeInput P => (payloadBits a q.val.k + payloadBits b q.val.k + 1) * nativeVolume q.val.k +
          nativeVolume q.val.k * (F q.val.k + 1))
        (fun q => nativeVolume q.val.k) (fun q => flatBitPullback q.val.positions) := by
  obtain ⟨a, b, K, execute⟩ := PositionCmd.positionRunsAtRate positive core hc e highFits
  let k (q : NativeInput P) := q.val.k
  let u (q : NativeInput P) := Series.natural (2 * (componentBits (k q) + 1))
  let p (q : NativeInput P) := q.val.positions
  let f (q : NativeInput P) (x : Block 2 (k q)) := Dusk.stock (q.val.row (flatAddress 2 (k q) x))
  refine ⟨a, b, K, ?_⟩
  have h := execute k u (fun q => by simp only [u, Series.count_natural]; omega) p f
  simpa only [NativeAt, nativeVolume, PositionCloth.nativeRows, DigitPacking.recordCloth,
    u, p, f, k, Series.count_natural] using h

end PhysicalWalsh.GatherProgram

#print axioms PhysicalWalsh.GatherProgram.nativeRunsAtRate

end

end OAI.Computability.NearSquareRoot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
