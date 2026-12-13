/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPieceProg
import OAI.Computability.NearSquareRoot.BoundedBranch

/-! A finite, level-indexed tree of lexical calls. Each call binds its own
scope; neither its tape witness nor its reached trajectory is supplied by
its caller. The compiler here specializes to the finite syntax tree, rather
than implementing an input-dependent recursion dispatcher. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot.FixedPoint

/-- Park the complement of an ordered lane. The embedding is the inverse
of the physical gather permutation on the selected lane. -/
noncomputable def walshLanePlan {m r : ℕ} (e : Fin r ↪ Fin m)
    (plan : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ) (j : Fin m) :
    WalshArrayEntry (Fin m) := by
  classical
  exact if h : ∃ a, e a = j then
    match plan t (Classical.choose h) with
    | .copy a => .copy (e a)
    | .mulAdd q a b => .mulAdd q (e a) (e b)
  else .copy j

inductive WalshOpenPiece {I : Type} (k m : I → ℕ) :
    ℕ → WalshPieceState k m → WalshPieceState k m → (I → ℕ) → (I → ℕ) → Type where
  | basic {l x y t s} (p : WalshPieceProg k m x y t s) : WalshOpenPiece k m l x y t s
  | child {l d x y t s} (smaller : d < l) (p : WalshOpenPiece k m d x y t s) :
      WalshOpenPiece k m l x y (fun i => t i + 16) (fun i => s i + 4)
  | lane {l d r x y z t s u v a b}
      (smaller : d < l) (e : (i : I) → Fin (r i) ↪ Fin (m i))
      (p : WalshPieceProg k r (fun i => x i ∘ e i) z t s)
      (parked : I → Tree)
      (prepare : BoundedTask u v (fun i => send (walshPieceProgBank (x i)))
        (fun i => .fork (send (walshPieceProgBank (x i ∘ e i))) (parked i)))
      (restore : BoundedTask a b (fun i => .fork (send (walshPieceProgBank (z i))) (parked i))
        (fun i => send (walshPieceProgBank (y i))))
      (onLane : ∀ i j, y i (e i j) = z i j)
      (offLane : ∀ i j, (¬ ∃ a, e i a = j) → y i j = x i j) :
      WalshOpenPiece k m l x y
        (fun i => u i + (t i + 24) + a i)
        (fun i => max (v i) (max (s i + (parked i).count +
          (Tree.fork (send (walshPieceProgBank (x i ∘ e i))) (parked i)).count +
          (Tree.fork (send (walshPieceProgBank (z i))) (parked i)).count + 8) (b i)))
  | seq {l x y z t s u v} (p : WalshOpenPiece k m l x y t s)
      (q : WalshOpenPiece k m l y z u v) :
      WalshOpenPiece k m l x z (fun i => t i + u i) (fun i => max (s i) (v i))

namespace WalshOpenPiece
variable {I : Type} {k m : I → ℕ} {l : ℕ} {x y : WalshPieceState k m} {t s : I → ℕ}

/-- Preorder, with each caller level and the strictly smaller callee level.
In a sequence all calls of the left operand precede the right operand's calls. -/
def calls : {l : ℕ} → {x y : WalshPieceState k m} → {t s : I → ℕ} →
    WalshOpenPiece k m l x y t s → List (ℕ × ℕ) := fun p =>
  match p with
  | .basic _ => []
  | @child _ _ _ l d _ _ _ _ _ p => (l,d) :: p.calls
  | @lane _ _ _ l d .. => [(l,d)]
  | .seq p q => p.calls ++ q.calls

theorem calls_descend (p : WalshOpenPiece k m l x y t s) :
    ∀ e ∈ p.calls, e.2 < e.1 := by
  induction p with
  | basic => simp [calls]
  | child h p ih =>
    intro e he
    simp only [calls, List.mem_cons] at he
    rcases he with rfl | he
    · exact h
    · exact ih e he
  | lane h _ _ _ _ _ _ _ => simpa [calls] using h
  | seq p q hp hq =>
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact hp e he
    · exact hq e he

/-- Erase the call boundaries, but not the instructions of any child. -/
noncomputable def segment : {l : ℕ} → {x y : WalshPieceState k m} → {t s : I → ℕ} →
    WalshOpenPiece k m l x y t s → (i : I) → WalshTrajectorySegment (m i) := fun p i =>
  match p with
  | .basic p => p.segment i
  | .child _ p => p.segment i
  | .lane _ e p _ _ _ _ _ => ⟨(p.segment i).1, walshLanePlan (e i) (p.segment i).2⟩
  | .seq p q =>
    let a := p.segment i
    let b := q.segment i
    ⟨a.1 + b.1, concatPlan a.2 a.1 b.2⟩

private theorem lanePlan_hit {m r : ℕ} (e : Fin r ↪ Fin m)
    (p : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ) (j : Fin r)
    {k : ℕ} (x : Fin m → Record k) :
    (walshLanePlan e p t (e j)).rounded x = (p t j).rounded (x ∘ e) := by
  classical
  have h : ∃ a, e a = e j := ⟨j, rfl⟩
  have eq : Classical.choose h = j := e.injective (Classical.choose_spec h)
  simp only [walshLanePlan, dite_eq_left h, eq]
  cases p t j <;> rfl

private theorem laneRecords {m r k : ℕ} (e : Fin r ↪ Fin m)
    (p : ℕ → Fin r → WalshArrayEntry (Fin r)) (t : ℕ) (x : Fin m → Record k) :
    (walshArrayRecords (walshLanePlan e p) x t ∘ e = walshArrayRecords p (x ∘ e) t) ∧
    ∀ j, (¬ ∃ a, e a = j) → walshArrayRecords (walshLanePlan e p) x t j = x j := by
  induction t with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ t ih =>
    refine ⟨funext fun j => ?_, fun j h => ?_⟩
    · change (walshLanePlan e p t (e j)).rounded _ = (p t j).rounded _
      rw [lanePlan_hit, ih.1]
    · change (walshLanePlan e p t j).rounded _ = _
      simpa [walshLanePlan, h, WalshArrayEntry.rounded] using ih.2 j h

theorem records (p : WalshOpenPiece k m l x y t s) (i : I) :
    walshArrayRecords (p.segment i).2 (x i) (p.segment i).1 = y i := by
  induction p with
  | basic p => exact p.records i
  | child _ _ ih => exact ih
  | lane _ e p _ _ _ h₁ h₂ =>
    funext j
    rename_i x₀ _ _ _ _ _ _ _ _ _ _ _ _
    have hr := laneRecords (e i) (p.segment i).2 (p.segment i).1 (x₀ i)
    by_cases h : ∃ a, e i a = j
    · obtain ⟨a, rfl⟩ := h
      exact (congrFun hr.1 a).trans ((congrFun (p.records i) a).trans (h₁ i a).symm)
    · exact (hr.2 j h).trans (h₂ i j h).symm
  | seq p q hp hq =>
    simp only [segment]
    rw [walshArrayRecords_concatPlan, hp, hq]

theorem valid (p : WalshOpenPiece k m l x y t s) (i : I) :
    ∀ j < (p.segment i).1, ∀ r, ((p.segment i).2 j r).Valid := by
  induction p with
  | basic p => exact p.valid i
  | child _ _ ih => exact ih
  | lane _ e p _ _ _ _ _ =>
    intro t ht j
    by_cases h : ∃ a, e i a = j
    · have hv := p.valid i t ht (Classical.choose h)
      simp only [segment, walshLanePlan, dite_eq_left h]
      cases hh : (p.segment i).2 t (Classical.choose h) <;> rw [hh] at hv <;> exact hv
    · simp [segment, walshLanePlan, h, WalshArrayEntry.Valid]
  | seq _ _ hp hq => exact concatPlan_valid hp hq

noncomputable def trajectory (p : WalshOpenPiece k m l x y t s) (i : I) :
    WalshEmittedTrajectory (m i) (k i) :=
  ⟨(p.segment i).1, (p.segment i).2, x i, p.valid i⟩

@[simp] theorem trajectory_final (p : WalshOpenPiece k m l x y t s) (i : I) :
    (p.trajectory i).final = y i := p.records i

/-- The `true` entry transfers to the bound body via `again 0`. The second
entry removes its `false` tag and runs the compiled lower-level code. Tags
are private to this command; spectators and the bank encoding are unchanged. -/
def callBody (c : Cmd) : Cmd := .look 0 fun tag =>
  match tag with
  | some (.bit true) => .join (.pop 0) (.join (.push 0 (.bit false)) (.again 0))
  | _ => .join (.pop 0) c

def callCmd (c : Cmd) : Cmd := .join (.push 0 (.bit true)) (.tie (callBody c))

private theorem callFits {env : Env} {c : Cmd} {a b : Deck} {n cap depth : ℕ}
    (h : BoundedFits (callBody c :: env) c a b n cap depth) :
    BoundedFits env (callCmd c) a b (n + 16) (cap + 1) (depth + 4) := by
  obtain ⟨w, hw, run⟩ := h
  let tagged (v : Bool) := Function.update (letters a) 0 (Ltr.bit v :: letters a 0)
  have headTag (v : Bool) : (tagged v 0).head? = some (.bit v) := by simp [tagged]
  have popTag (v : Bool) : Function.update (tagged v) 0 ((tagged v 0).tail) = letters a := by
    simp [tagged, Function.update_idem]
  have height (v : Bool) (j : ℕ) : (tagged v j).length ≤ cap + 1 := by
    by_cases hj : j = 0
    · subst j; simpa [tagged] using run.start 0
    · simpa [tagged, Function.update_of_ne hj] using (run.start j).trans (Nat.le_succ _)
  have pop (v : Bool) : BoundedRun (cap + 1) 0 (callBody c :: env) (.pop 0) (tagged v) 1 (letters a) := by
    rw [← popTag v] at ⊢
    exact .pop (height v)
  have falseRun : BoundedRun (cap + 1) (depth + 1) (callBody c :: env)
      (callBody c) (tagged false) (1+(1+1+1+w)) (letters b) := by
    apply BoundedRun.look
    rw [headTag]
    exact .join (pop false) (run.mono (Nat.le_succ _) (Nat.le_succ depth)) (by omega)
  have againRun : BoundedRun (cap + 1) (depth + 1) (callBody c :: env)
      (.again 0) (tagged false) (1+(1+(1+1+1+w))) (letters b) := .again rfl falseRun
  have trueRun : BoundedRun (cap + 1) (depth + 1) (callBody c :: env)
      (callBody c) (tagged true) (1+(1+1+1+(1+1+1+(1+(1+(1+1+1+w)))))) (letters b) := by
    apply BoundedRun.look
    rw [headTag]
    exact .join (pop true) (.join (.push (depth := 0) (height false)) againRun (by omega)) (by omega)
  refine ⟨_, ?_, .join (.push (depth := 0) (height true))
    (.tie (trueRun.mono le_rfl (show depth + 1 ≤ depth + 4 by omega))) (by omega)⟩
  omega

/-- The quantified command witness of `BoundedTask`, retaining the command
so the lexical wrapper can invoke that exact code. -/
def Runs (c : Cmd) (t s : I → ℕ) (input output : I → Tree) : Prop :=
  ∃ C : ℕ, ∀ i env r base, (∀ j, (letters r j).length ≤ base) →
    BoundedFits env c (pile 0 (input i) r) (pile 0 (output i) r)
      (C * (t i + 1)) (base + C * (s i + 1)) (C * (s i + 1))

theorem Runs.call {c : Cmd} {input output : I → Tree} (h : Runs c t s input output) :
    Runs (callCmd c) (fun i => t i + 16) (fun i => s i + 4) input output := by
  obtain ⟨C, h⟩ := h
  refine ⟨C + 1, fun i env r base hr => ?_⟩
  apply (callFits (h i (callBody c :: env) r base hr)).mono
  all_goals simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega

theorem Runs.seq {c d : Cmd} {input mid output : I → Tree} {u v : I → ℕ}
    (h : Runs c t s input mid) (g : Runs d u v mid output) :
    Runs (.join c d) (fun i => t i + u i) (fun i => max (s i) (v i)) input output := by
  obtain ⟨C, hc⟩ := h
  obtain ⟨D, hd⟩ := g
  refine ⟨C + D + 2, fun i env r base hr => ?_⟩
  let cap := (C + D + 2) * (max (s i) (v i) + 1)
  have hc' : C * (s i + 1) ≤ C * (max (s i) (v i) + 1) := Nat.mul_le_mul_left C (Nat.succ_le_succ (le_max_left (s i) (v i)))
  have hd' : D * (v i + 1) ≤ D * (max (s i) (v i) + 1) := Nat.mul_le_mul_left D (Nat.succ_le_succ (le_max_right (s i) (v i)))
  have h₁ : C * (s i + 1) + 1 ≤ cap := by
    dsimp [cap]; simp only [Nat.add_mul, Nat.two_mul]; omega
  have h₂ : D * (v i + 1) ≤ cap := by
    dsimp [cap]; simp only [Nat.add_mul, Nat.two_mul]; omega
  have first := (hc i env r base hr).mono le_rfl
    (Nat.add_le_add_left (Nat.le_of_lt h₁) base) le_rfl
  have second := (hd i env r base hr).mono le_rfl (Nat.add_le_add_left h₂ base) h₂
  apply (first.join second h₁).mono _ le_rfl le_rfl
  simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.two_mul]
  omega

/-- Split the serialized fork, call only on the lane, and repack with the
untouched spectators for the inverse routing stage. -/
def frameCmd (c : Cmd) : Cmd := splitRoot 0 (fun _ => .pass) (.join (callCmd c) (Code.pack 0))

theorem Runs.frame {c : Cmd} {input output parked : I → Tree}
    (h : Runs c t s input output) :
    Runs (frameCmd c) (fun i => t i + 24)
      (fun i => s i + (parked i).count + (Tree.fork (input i) (parked i)).count +
        (Tree.fork (output i) (parked i)).count + 8)
      (fun i => .fork (input i) (parked i)) (fun i => .fork (output i) (parked i)) := by
  obtain ⟨C, hc⟩ := h.call
  refine ⟨C + 1, fun i env r base hr => ?_⟩
  let S := s i + (parked i).count + (Tree.fork (input i) (parked i)).count +
    (Tree.fork (output i) (parked i)).count + 8
  let cap := (C + 1) * (S + 1)
  have bound : (parked i).count + C * (s i + 4 + 1) + 1 ≤ cap := by
    dsimp [cap, S]; simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul]; omega
  have inputCap : DeckCap (base + cap) (pile 0 (.fork (input i) (parked i)) r) :=
    (DeckCap.pile hr 0 _).mono (by dsimp [cap, S]; simp [Nat.add_mul]; omega)
  have outputCap : DeckCap (base + cap) (pile 0 (.fork (output i) (parked i)) r) :=
    (DeckCap.pile hr 0 _).mono (by dsimp [cap, S]; simp [Nat.add_mul]; omega)
  simp only at hc
  have child := (hc i env (pile 0 (parked i) r) (base + (parked i).count) (DeckCap.pile hr 0 _)).mono
    le_rfl (show _ ≤ base + cap by omega) le_rfl
  have pack := BoundedFits.pack (output i) (parked i) r 0 env (depth := cap) outputCap
  have run := BoundedFits.pair (c := fun _ => .pass) (child.join pack (by omega)) inputCap (by omega)
  exact run.mono (by simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]; omega) le_rfl le_rfl

/-- One command, with the same recursive shape on every input. The only
nonconstructive choices in this emitter select the tape witnesses of the
already-certified elementary stages. -/
noncomputable def command : {l : ℕ} → {x y : WalshPieceState k m} → {t s : I → ℕ} →
    WalshOpenPiece k m l x y t s → Cmd
  | _, _, _, _, _, .basic p => Classical.choose p.compile
  | _, _, _, _, _, .child _ p => callCmd p.command
  | _, _, _, _, _, .lane _ _ p _ prepare restore _ _ =>
    .join (.join (Classical.choose prepare) (frameCmd (Classical.choose p.compile))) (Classical.choose restore)
  | _, _, _, _, _, .seq p q => .join p.command q.command

theorem runs (p : WalshOpenPiece k m l x y t s) :
    Runs p.command t s (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (y i))) := by
  induction p with
  | basic p =>
    have h := Classical.choose_spec p.compile
    simpa only [Runs, command, WalshPieceProg.records] using h
  | child _ _ ih => exact ih.call
  | lane _ _ p _ prepare restore _ _ =>
    have leaf {r : I → ℕ} {x z : WalshPieceState k r} {t s : I → ℕ}
        (p : WalshPieceProg k r x z t s) :
        Runs (Classical.choose p.compile) t s (fun i => send (walshPieceProgBank (x i)))
          (fun i => send (walshPieceProgBank (z i))) := by
      simpa only [Runs, WalshPieceProg.records] using Classical.choose_spec p.compile
    simpa only [command, max_assoc] using
      (Runs.seq (Runs.seq (Classical.choose_spec prepare) (Runs.frame (leaf p))) (Classical.choose_spec restore))
  | seq _ _ hp hq => exact hp.seq hq

theorem runs_trajectory (p : WalshOpenPiece k m l x y t s) :
    Runs p.command t s (fun i => send (walshPieceProgBank (x i)))
      (fun i => send (walshPieceProgBank (p.trajectory i).final)) := by
  simpa only [trajectory_final] using p.runs

#print axioms calls_descend
#print axioms runs_trajectory

end WalshOpenPiece
end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
