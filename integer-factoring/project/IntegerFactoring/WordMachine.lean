/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ToTuring.Machine.Host
import ToTuring.Lib.List1b
import IntegerFactoring.LogarithmicRate

namespace IntegerFactoring

open Computability Filter Groundwork Groundwork.TM Groundwork.Host Turing

/- The prologue in Groundwork turns the raw bits into a bracketed list. The
   epilogue below reads its elements into a work stack and then reverses them
   onto the raw stack. One closing bracket remains per element after reading. -/

private def collectBitsQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .main) (fun _ _ => none) <|
    .pop (some .main) (fun _ s => s) <|
      .branch (fun s => s == some .R)
        (.load (fun _ => none) .halt)
        (.push (some .a) (fun s => s.getD .L) <|
          .load (fun _ => none) <| .goto fun _ => ())

private def collectBits : FrIO := Frag.loop collectBitsQ skip

private theorem collectBits_runs (W : List Bool) (B N : List Sym) :
    ∀ (x : List Bool) (tail A : List Sym),
      collectBits.Runs none (withIO W (st (wd x ++ tail) A B N)) (2 * x.length + 1)
        (withIO W (st (List.replicate x.length .R ++ tail)
          ((x.map Sym.bit).reverse ++ A) B N))
  | [], tail, A => by
    have hl : TM2.stepAux collectBitsQ none (withIO W (st (wd ([] : List Bool) ++ tail) A B N)) =
        ⟨none, none, withIO W (st tail A B N)⟩ := by
      simp [collectBitsQ, TM2.stepAux, wd_nil]
    have hr : collectBits.Runs none _ 1 _ := Frag.loop_runs_exit hl
    simpa using hr
  | b :: x, tail, A => by
    have hl : TM2.stepAux collectBitsQ none (withIO W (st (wd (b :: x) ++ tail) A B N)) =
        ⟨some (), none, withIO W (st (wd x ++ .R :: tail) (.bit b :: A) B N)⟩ := by
      simp [collectBitsQ, TM2.stepAux, wd_cons, wd_bool, List.append_assoc]
    have hr := Frag.loop_runs_iter hl (skip_runs _) (collectBits_runs W B N x (.R :: tail) (.bit b :: A))
    have htime : 1 + 1 + (2 * x.length + 1) = 2 * (b :: x).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [htime] at hr
    simpa [collectBits, List.replicate_succ', List.append_assoc] using hr

private def emitBitsQ : TM2.Stmt Γio Unit (Option Sym) :=
  .pop (some .a) (fun _ s => s) <|
    .branch (fun s => s.isSome)
      (.push none bitOf <| .pop (some .main) (fun _ _ => none) <| .goto fun _ => ())
      .halt

private def emitBits : FrIO := Frag.loop emitBitsQ skip

private theorem emitBits_runs (M B N : List Sym) :
    ∀ (x : List Bool) (W : List Bool),
      emitBits.Runs none (withIO W (st (List.replicate x.length .R ++ M) (x.map Sym.bit) B N))
        (2 * x.length + 1) (withIO (x.reverse ++ W) (st M [] B N))
  | [], W => by
    have hl : TM2.stepAux emitBitsQ none (withIO W (st M [] B N)) =
        ⟨none, none, withIO W (st M [] B N)⟩ := by
      simp [emitBitsQ, TM2.stepAux]
    have hr : emitBits.Runs none _ 1 _ := Frag.loop_runs_exit hl
    simpa using hr
  | b :: x, W => by
    have hl : TM2.stepAux emitBitsQ none
        (withIO W (st (List.replicate (b :: x).length .R ++ M) ((b :: x).map Sym.bit) B N)) =
          ⟨some (), none, withIO (b :: W) (st (List.replicate x.length .R ++ M) (x.map Sym.bit) B N)⟩ := by
      simp [emitBitsQ, TM2.stepAux, bitOf, List.replicate_succ]
    have hr := Frag.loop_runs_iter hl (skip_runs _) (emitBits_runs M B N x (b :: W))
    have htime : 1 + 1 + (2 * x.length + 1) = 2 * (b :: x).length + 1 := by
      simp only [List.length_cons]
      omega
    rw [htime] at hr
    simpa [emitBits, List.append_assoc] using hr

/-- Convert a bracketed word on the main stack into raw bits on the I/O stack. -/
def wordEpilogue : FrIO := collectBits.seq emitBits

theorem wordEpilogue_within (x : List Bool) :
    wordEpilogue.Within (withIO [] (st (wd x) [] [] [])) (4 * x.length + 2)
      (withIO x (st [] [] [] [])) := by
  have hcollect : collectBits.Within (withIO [] (st (wd x) [] [] [])) (2 * x.length + 1)
      (withIO [] (st (List.replicate x.length .R) ((x.map Sym.bit).reverse) [] [])) :=
    ⟨_, le_rfl, by simpa using collectBits_runs [] [] [] x [] []⟩
  have hemit : emitBits.Within
      (withIO [] (st (List.replicate x.length .R) ((x.map Sym.bit).reverse) [] []))
      (2 * x.length + 1) (withIO x (st [] [] [] [])) :=
    ⟨_, le_rfl, by simpa using emitBits_runs [] [] [] x.reverse []⟩
  exact (hcollect.seq hemit).mono (by omega)

/-- Put one word-to-word fragment between the raw input and output adapters. -/
def wordMachine (P : Fr) : FinTM2 :=
  tmOf ((prologue.seq P.io).seq wordEpilogue)

theorem wordMachine_finite (P : Fr) : ∀ k, Finite ((wordMachine P).Γ k) := by
  intro k
  change Finite (Γio k)
  cases k
  · exact inferInstanceAs (Finite Bool)
  · exact inferInstanceAs (Finite Sym)

theorem wordMachine_outputs {P : Fr} {x y : List Bool} {t : ℕ}
    (h : P.Within (st (wd x) [] [] []) t (st (wd y) [] [] [])) :
    Nonempty (TM2OutputsInTime (wordMachine P) x (some y)
      (4 * x.length + 3 + t + (4 * y.length + 2))) :=
  outputs_of_within (((prologue_within x).seq (within_io h [])).seq (wordEpilogue_within y)) rfl rfl

private noncomputable def wordMachineComputes (P : Fr) (f : ℕ → ℕ) (clock : ℕ → ℕ)
    (run : ∀ n, P.Within (st (wd (encodeNat n)) [] [] []) (clock n)
      (st (wd (encodeNat (f n))) [] [] [])) :
    TM2Computable encodeNat encodeNat f where
  tm := wordMachine P
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  outputsFun n := by
    let ev := Classical.choice (wordMachine_outputs (run n))
    refine ⟨ev.steps, ?_⟩
    change Nat.iterate (flip Bind.bind (wordMachine P).step) ev.steps
        (some (initList (wordMachine P) ((encodeNat n).map (id : Bool → Bool)))) =
      some (haltList (wordMachine P) ((encodeNat (f n)).map (id : Bool → Bool)))
    let evalInput (x : List Bool) :=
      Nat.iterate (flip Bind.bind (wordMachine P).step) ev.steps
        (some (initList (wordMachine P) x))
    let haltOutput (y : List Bool) := some (haltList (wordMachine P) y)
    exact (congrArg evalInput (List.map_id (encodeNat n))).trans
      (ev.evals_in_steps.trans ((congrArg haltOutput (List.map_id (encodeNat (f n)))).symm))

private theorem wordMachineComputes_steps (P : Fr) (f : ℕ → ℕ) (clock : ℕ → ℕ)
    (run : ∀ n, P.Within (st (wd (encodeNat n)) [] [] []) (clock n)
      (st (wd (encodeNat (f n))) [] [] [])) (n : ℕ) :
    ((wordMachineComputes P f clock run).outputsFun n).steps ≤
      4 * (encodeNat n).length + 3 + clock n + (4 * (encodeNat (f n)).length + 2) := by
  change (Classical.choice (wordMachine_outputs (run n))).steps ≤ _
  exact (Classical.choice (wordMachine_outputs (run n))).steps_le_m

/-- A word fragment for the complete search suffices when its clock plus the
binary input and output adapters is polynomial in the certified charge. -/
theorem twoThirds_of_factoring_fragment (P : Fr) (clock charge : ℕ → ℕ)
    (run : ∀ n, P.Within (st (wd (encodeNat n)) [] [] []) (clock n)
      (st (wd (encodeNat n.minFac)) [] [] []))
    (A : ℝ) (hA : 0 ≤ A) (D d : ℕ)
    (hcharge : ∀ᶠ n : ℕ in atTop, (charge n : ℝ) ≤ Real.exp (A * twoThirdsScale n))
    (hsim : ∀ᶠ n : ℕ in atTop, clock n + 8 * n.size + 5 ≤ D * (charge n + 1) ^ d) :
    TwoThirdsBound := by
  let M := wordMachineComputes P Nat.minFac clock run
  apply twoThirds_of_polynomial_simulation M (wordMachine_finite P) charge A D hA
    (Nat.cast_nonneg D) d hcharge
  filter_upwards [hsim, eventually_ge_atTop (1 : ℕ)] with n hsim hn
  have hsz : n.minFac.size ≤ n.size := Nat.size_le_size (Nat.minFac_le (Nat.succ_le_iff.mp hn))
  have hsteps := wordMachineComputes_steps P Nat.minFac clock run n
  simp only [encodeNat_length] at hsteps
  have hbound : ((wordMachineComputes P Nat.minFac clock run).outputsFun n).steps ≤
      D * (charge n + 1) ^ d :=
    hsteps.trans ((show _ ≤ clock n + 8 * n.size + 5 by omega).trans hsim)
  exact_mod_cast hbound

section WordStepper

variable {M : Stepped (List Bool) (List Bool)}

/-- Use the host's Boolean exit signal, retaining the final state so its
complete output word can be read after the loop. -/
private def wordStepDone (M : Stepped (List Bool) (List Bool)) (s : M.σ) : Option Bool :=
  (M.out s).map (fun _ => true)

private theorem wordStep_size [Enc M.σ] {S t : Nat} {y : List Bool} {s : M.σ}
    (h : M.Reaches S y s t) : size s ≤ S := by
  cases h with
  | halt _ hs => exact hs
  | step _ hs _ => exact hs

private theorem wordStep_look [Enc M.σ] {Po : Fr} {tO : Nat → Nat}
    (hO : ∀ (s : M.σ) (rest A B N : List Sym),
      Po.Within (st (wd s ++ rest) A B N) (tO (len s))
        (st (wd (wordStepDone M s) ++ rest) A B N)) (s : M.σ) :
    (look Po).Within (st (wd s) [] [] []) (3 * len s + 3 + tO (len s))
      (st (wd (wordStepDone M s) ++ wd s) [] [] []) := by
  simpa only [look, wd, len, List.append_nil] using
    (dupF_within (Enc.toV s) [] [] [] []).seq (hO s (wd s ++ []) [] [] [])

private theorem wordStep_loop [Enc M.σ] {Ps Po : Fr} {tS tO : Nat → Nat}
    (hS : ∀ (s : M.σ) (rest A B N : List Sym),
      Ps.Within (st (wd s ++ rest) A B N) (tS (len s)) (st (wd (M.step s) ++ rest) A B N))
    (hO : ∀ (s : M.σ) (rest A B N : List Sym),
      Po.Within (st (wd s ++ rest) A B N) (tO (len s))
        (st (wd (wordStepDone M s) ++ rest) A B N))
    (mS : Monotone tS) (mO : Monotone tO) {S L : Nat}
    (hL : ∀ s : M.σ, size s ≤ S → len s ≤ L) {y : List Bool} {s : M.σ} {t : Nat}
    (h : M.Reaches S y s t) :
    ∃ s' : M.σ, size s' ≤ S ∧ M.out s' = some y ∧
      (mainLoop Ps Po).Within (withIO [] (st (wd (wordStepDone M s) ++ wd s) [] [] []))
        (t * (1 + (tS L + (3 * L + 3 + tO L))) + 1) (withIO [true] (st (wd s') [] [] [])) := by
  induction h with
  | @halt s t hdone hs =>
    have ho : wordStepDone M s = some true := by simp [wordStepDone, hdone]
    refine ⟨s, hs, hdone, 1, by omega, ?_⟩
    rw [ho]
    exact Frag.loop_runs_exit (chkQ_some _ _ _ _ _ true)
  | @step s t hmore hs hr ih =>
    obtain ⟨s', hs', hdone', rounds, hrounds, hrun⟩ := ih
    have hfirst := (hS s [] [] [] [])
    simp only [List.append_nil] at hfirst
    obtain ⟨cost, hcost, hbody⟩ := within_io (hfirst.seq (wordStep_look hO (M.step s))) []
    refine ⟨s', hs', hdone', 1 + cost + rounds, ?_, ?_⟩
    · have hnow := mS (hL s hs)
      have hnext := hL _ (wordStep_size hr)
      have hlook := mO hnext
      rw [Nat.succ_mul]
      omega
    · have ho : wordStepDone M s = none := by simp [wordStepDone, hmore]
      rw [ho]
      exact Frag.loop_runs_iter (chkQ_none _ _ _ _ _) hbody hrun

private def clearWordStepDone : FrIO :=
  Frag.ofStmt (.pop none (fun old _ => old) .halt)

private theorem clearWordStepDone_within (S : Stk → List Sym) :
    clearWordStepDone.Within (withIO [true] S) 1 (withIO [] S) := by
  refine ⟨1, le_rfl, Frag.ofStmt_runs ?_⟩
  simp [TM2.stepAux]

/-- Compile a stepped word algorithm with a supplied bound on the sizes of
all visited states. The overhead is polynomial in the input and state sizes,
and linear in the number of high-level iterations. -/
theorem exists_wordStepped_machine (M : Stepped (List Bool) (List Bool)) [IsPolyT M] :
    ∃ (N : TM2ComputableAux Bool Bool) (c : Nat), (∀ k, Finite (N.tm.Γ k)) ∧
      ∀ (x : List Bool) (T S : Nat) (y : List Bool), M.Runs x T S y → y.length ≤ S →
        Nonempty (TM2OutputsInTime N.tm (x.map N.inputAlphabet.invFun)
          (some (y.map N.outputAlphabet.invFun)) (c * (T + 1) * (x.length + S + 1) ^ c)) := by
  have hdone : PolyT (wordStepDone M) := PolyT.optionMap (PolyT.const true) IsPolyT.out
  have hvalue : PolyT (fun s : M.σ => (M.out s).getD []) :=
    PolyT.optionGetD IsPolyT.out (PolyT.const [])
  obtain ⟨Pi, tI, pI, mI, hI, -⟩ := (IsPolyT.init (M := M)).elim
  obtain ⟨Ps, tS, pS, mS, hS, -⟩ := (IsPolyT.step (M := M)).elim
  obtain ⟨Po, tO, pO, mO, hO, -⟩ := hdone.elim
  obtain ⟨Pf, tF, pF, mF, hF, -⟩ := hvalue.elim
  let P := ((((prologue.seq (Pi.seq (look Po)).io).seq (mainLoop Ps Po)).seq
    clearWordStepDone).seq Pf.io).seq wordEpilogue
  let L (b : Nat) := 7 * b
  let Rep (b : Nat) := 3 * L b + 3 + tO (L b)
  let Next (b : Nat) := 1 + (tS (L b) + Rep b)
  let Overhead (b : Nat) := (4 * b + 3) + (tI (3 * b + 2) + Rep b) + 1 + 1 +
    tF (L b) + (4 * b + 2)
  have bL : PB L := (PB.const 7).mul PB.id'
  have bRep : PB Rep := (((PB.const 3).mul bL).add (PB.const 3)).add (pO.comp bL)
  have bNext : PB Next := (PB.const 1).add ((pS.comp bL).add bRep)
  have bInput : PB (fun b => 3 * b + 2) := ((PB.const 3).mul PB.id').add (PB.const 2)
  have bFour : PB (fun b => 4 * b) := (PB.const 4).mul PB.id'
  have bOverhead : PB Overhead :=
    (((((bFour.add (PB.const 3)).add ((pI.comp bInput).add bRep)).add (PB.const 1)).add
      (PB.const 1)).add (pF.comp bL)).add (bFour.add (PB.const 2))
  obtain ⟨c, hc⟩ := bOverhead.add bNext
  refine ⟨⟨tmOf P, Equiv.refl _, Equiv.refl _⟩, c, fun k => ?_, fun x T S y hr hy => ?_⟩
  · cases k
    · exact inferInstanceAs (Finite Bool)
    · exact inferInstanceAs (Finite Sym)
  · let b := x.length + S
    have hL (s : M.σ) (hs : size s ≤ S) : len s ≤ L b := by
      have hl := Carried.le s
      dsimp only [L, b]
      omega
    have hinitState := hL _ (wordStep_size hr)
    have hinitLen : len x ≤ 3 * b + 2 := by rw [len_bools]; dsimp [b]; omega
    have hinit := hI x [] [] [] []
    simp only [List.append_nil] at hinit
    have hstart := (prologue_within x).seq
      (within_io (hinit.seq (wordStep_look hO (M.init x))) [])
    obtain ⟨s', hs', hout, hloop⟩ := wordStep_loop hS hO mS mO hL hr
    have hfinish := hF s' [] [] [] []
    simp only [List.append_nil, hout, Option.getD_some] at hfinish
    have hrun := ((((hstart.seq hloop).seq (clearWordStepDone_within _)).seq
      (within_io hfinish [])).seq (wordEpilogue_within y))
    have hclock : Overhead b + Next b ≤ c * (b + 1) ^ c := hc b
    have hcost_step : T * Next b ≤ T * (c * (b + 1) ^ c) :=
      Nat.mul_le_mul_left T ((Nat.le_add_left _ _).trans hclock)
    have htime :
      4 * x.length + 3 + (tI (len x) + (3 * len (M.init x) + 3 + tO (len (M.init x)))) +
        (T * Next b + 1) + 1 + tF (len s') + (4 * y.length + 2) ≤
      c * (T + 1) * (b + 1) ^ c := by
      have hI' := mI hinitLen
      have hO' := mO hinitState
      have hF' := mF (hL s' hs')
      have hx' : x.length ≤ b := by dsimp [b]; omega
      have hy' : y.length ≤ b := by dsimp [b]; omega
      rw [show c * (T + 1) * (b + 1) ^ c =
          T * (c * (b + 1) ^ c) + c * (b + 1) ^ c by ring]
      dsimp only [Overhead, Rep] at hclock
      omega
    exact outputs_of_within (hrun.mono htime) (List.map_id x) (List.map_id y)

end WordStepper

end IntegerFactoring
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
