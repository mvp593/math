/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokePullBank
import AdaptiveNativeStrokeLocal
import AdaptiveNativeStrokeInject
import AdaptiveNativeStrokeBlocks
import AdaptiveNativeAstraFourierPlan

/-! Pull stroke take (chapters 03-04): consume `StrokePullBank.bankRun`
on an arbitrary index family via `StrokeAllowance.localRequest`,
reusing the existing `StrokeFeed.Injection` record with source
`.inr digit` (no new sigma).  The dose uses coefficient `-c`, so its
pull gate is generically the `undo` of the first/second pull atom
(at every digit, axis and coefficient). -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokeTake
open NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint
open StrokeFirst StrokeSecond StrokeFeed
noncomputable section
set_option maxHeartbeats 700000
set_option synthInstance.maxSize 512

theorem homPull_neg {p k f : ℕ} (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    (-homPull a c) = homPull a (-c) := by
  apply AddMonoidHom.ext
  intro y
  rw [AddMonoidHom.neg_apply,homPull_apply,homPull_apply,neg_mul]
  exact Prod.ext rfl neg_zero

theorem gatherHomSecond_neg {p k f : ℕ} (a : AstraPivot.Axis p k) (c : ZMod (2 ^ f)) :
    (-gatherHomSecond a c) = gatherHomSecond a (-c) := by
  apply AddMonoidHom.ext
  intro y
  rw [AddMonoidHom.neg_apply,gatherHomSecond_apply,gatherHomSecond_apply,neg_mul]
  exact Prod.ext neg_zero rfl

theorem gatePull_undo {p k f m : ℕ} (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2 ^ f)) :
    (gatePull j a c).undo = gatePull j a (-c) := by
  show AstraPivot.Gate.pull j (-homPull a c) = AstraPivot.Gate.pull j (homPull a (-c))
  rw [homPull_neg]

theorem gateGatherSecond_undo {p k f m : ℕ} (j : Fin m) (a : AstraPivot.Axis p k)
    (c : ZMod (2 ^ f)) :
    (gateGatherSecond j a c).undo = gateGatherSecond j a (-c) := by
  show AstraPivot.Gate.pull j (-gatherHomSecond a c) =
    AstraPivot.Gate.pull j (gatherHomSecond a (-c))
  rw [gatherHomSecond_neg]

abbrev Inj := StrokeFeed.Injection

/-- The pull atom on an `Injection` record at digit `digit`, with
first (`sel = false`) or second (`sel = true`) selector. -/
def opPull (u : Inj) (digit : Fin (m (Jb u.H u.i))) (sel : Bool) : Atom u.H u.i :=
  if sel then gateGatherSecond digit u.ax u.c else gatePull digit u.ax u.c

/-- Pull dose on an `Injection` record: source `.inr digit`, axis and
negated coefficient from the record. -/
def dosePull (u : Inj) (digit : Fin (m (Jb u.H u.i))) (sel : Bool) : Dose Word where
  p := Mod (parameter := u.parameter) u.i
  k := k u.parameter u.i
  m := m u.j
  f := f u.j
  G := G u.j
  S := S u.j
  N := T u.j
  h := blockCap u.H u.i
  live := (blocks_pos u.j).2
  R := u.R
  source := .inr digit
  axis := u.ax
  coeff := -u.c
  x := u.rows ⟨0, (blocks_pos u.j).1⟩
  size_le := Injection.width u _

/-- Generic undo: the pull-scan gate of the negated dose is the undo
of the pull atom, for both selectors. -/
theorem undoPull (u : Inj) (digit : Fin (m (Jb u.H u.i))) (sel : Bool) :
    StrokePullScan.gate (dosePull u digit sel) digit sel = (opPull u digit sel).undo := by
  cases sel with
  | false =>
    show gatePull digit u.ax (-u.c) = (gatePull digit u.ax u.c).undo
    exact (gatePull_undo digit u.ax u.c).symm
  | true =>
    show gateGatherSecond digit u.ax (-u.c) = (gateGatherSecond digit u.ax u.c).undo
    exact (gateGatherSecond_undo digit u.ax u.c).symm

theorem resultPull (u : Inj) (digit : Fin (m (Jb u.H u.i))) (sel : Bool) :
    (List.ofFn fun q => List.ofFn
      (u.rows q ∘ pullback (dosePull u digit sel).h
        (StrokePullScan.gate (dosePull u digit sel) digit sel))).flatten =
      List.ofFn (advance u.H u.i u.x (opPull u digit sel)).x := by
  have h : (opPull u digit sel).calls = [] := by
    cases sel with
    | false => exact gatePull_free digit u.ax u.c
    | true => exact gateGatherSecond_free digit u.ax u.c
  have h₁ : advance u.H u.i u.x (opPull u digit sel) =
      free u.H u.i (opPull u digit sel) u.x := by rw [advance, h]
  rw [h₁]
  refine Eq.trans ?_ (flatten_segments u.H u.i (free u.H u.i (opPull u digit sel) u.x))
  apply congrArg List.flatten; apply congrArg List.ofFn; funext q
  rw [segment_free, undoPull u digit sel]; rfl

def pullInput (u : Inj) (digit : Fin (m (Jb u.H u.i))) (sel : Bool) :=
  (tally (P u.j), tally (T u.j),
    StrokePullScan.fields (dosePull u digit sel) digit sel, u.x.code)

/-- `bankRun` consumed on an arbitrary index family `I` mapped into
`Injection`, digit and selector varying per index. -/
theorem pullFastArbitrary {I : Type} (u : I → Inj)
    (digit : ∀ i, Fin (m (Jb (u i).H (u i).i))) (sel : I → Bool) :
    Fast (fun i => (u i).R) (fun i => P (u i).j * T (u i).j)
      (fun i => pullInput (u i) (digit i) (sel i))
      (fun i => (advance (u i).H (u i).i (u i).x (opPull (u i) (digit i) (sel i))).code) :=
  StrokePullBank.bankRun (P := fun i => P (u i).j)
    (fun i => (blocks_pos (u i).j).1) (fun i => dosePull (u i) (digit i) (sel i))
    digit sel (fun i => physicalArity (u i).H (u i).i)
    (fun i => (u i).x.x)
    (fun i => (advance (u i).H (u i).i (u i).x (opPull (u i) (digit i) (sel i))).x)
    (fun i => (u i).rows) (fun i => Injection.width (u i))
    (fun i => flatten_segments (u i).H (u i).i (u i).x)
    (fun i => resultPull (u i) (digit i) (sel i))

/-- Digit recovered from an `Injection` source: `.inr j` gives `j`. -/
def digitOf (u : Inj) : Fin (m (Jb u.H u.i)) :=
  match u.src with
  | .inr j => j
  | .inl _ => ⟨0, lt_of_lt_of_le (by decide : 0 < 2) (physicalArity u.H u.i)⟩

/-- Generic pull request: one exponent `d`, chosen before the Ready
clock and any subfamily, for arbitrary packets, cells, digits,
selectors, axes and coefficients (source `.inr digit`). -/
theorem pullRequest :
    ∃ d, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter) {J : Type}
      (w : J → WidePacket cutoff) (x : ∀ j, Cell H (w j))
      (digit : ∀ j, Fin (m (Jb H (w j)))) (sel : J → Bool)
      (ax : ∀ j, AstraPivot.Axis (Mod (parameter := parameter) (w j)) (k parameter (w j)))
      (c : ∀ j, ZMod (2 ^ f (Jb H (w j)))),
      Pass (fun j => budget parameter d (w j))
        (fun j => pullInput ⟨cutoff, parameter, ⟨H⟩, w j, x j, .inr (digit j), ax j, c j⟩
          (digit j) (sel j))
        (fun j => (advance H (w j) (x j)
          (if sel j then gateGatherSecond (digit j) (ax j) (c j)
           else gatePull (digit j) (ax j) (c j))).code) := by
  obtain ⟨d, hd⟩ := StrokeAllowance.localRequest (I := Inj × Bool)
    (cut := fun u => u.1.1) (param := fun u => Injection.parameter u.1)
    (h := fun u => Injection.H u.1) (i := fun u => Injection.i u.1)
    (x := fun u => pullInput u.1 (digitOf u.1) u.2)
    (y := fun u => (advance u.1.H u.1.i u.1.x (opPull u.1 (digitOf u.1) u.2)).code)
    (pullFastArbitrary Prod.fst (fun u => digitOf u.1) Prod.snd)
  refine ⟨d, ?_⟩
  intro cutoff parameter H J w x digit sel ax c
  exact hd H w
    (fun j => (⟨cutoff, parameter, ⟨H⟩, w j, x j, .inr (digit j), ax j, c j⟩, sel j))
    (fun j => le_rfl) (fun j => le_rfl)

#print axioms homPull_neg
#print axioms gatePull_undo
#print axioms gateGatherSecond_undo
#print axioms undoPull
#print axioms resultPull
#print axioms pullFastArbitrary
#print axioms pullRequest
end
end AdaptiveTape.NativeSite.AstraMint.StrokeTake
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
