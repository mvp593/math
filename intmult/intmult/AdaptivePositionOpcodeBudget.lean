/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePositionPackedBudget
import AdaptivePositionTableBudget

/-! The position instruction dispatcher with the width-dependent clock for
its physical rectangle calls. -/

namespace OAI.Computability.NearSquareRoot

namespace Controlled.Effective

open IntegerMultiplication Code Adic Strip Strip.Dims Loom Packed Staff

noncomputable section

/-- Charge a full-word P192 pass using the widths, residual shift, and original
(unshifted) finite-source table from the header. -/
theorem trimmedSelectedTemplateAtRate {X : Type} {R : Regime X} {l : X → ℕ} (H i p N g s r : X → ℕ)
    {U : X → Type} (u : (x : X) → Series (U x))
    (src : (x : X) → Fin (i x) → Option (Fin (p x)))
    (fit : ∀ x, r x + cap (i x) (H x) 0 ≤ N x)
    (hc : R.Has (tally ∘ extent H (fun _ => 0) i))
    (shape : R.Has fun x => Packed.signs (H x) 0 (i x))
    (sparse : ∀ x, (3 * cap (i x) (H x) 0 + 1) * (32 * i x) ≤ 2 ^ width (H x) 0)
    (hp : R.Has (tally ∘ p)) (hN : R.Has (tally ∘ N)) (hg : R.Has (tally ∘ g))
    (hs : R.Has (tally ∘ s)) (hr : R.Has (tally ∘ r))
    (indices : R.Has fun x => List.ofFn fun j => tally (((src x j).map Fin.val).getD (p x)))
    (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (p x + N x + g x + N x + s x) → U x → Bead) :
    let flat x := line 2 (p x + N x + g x + N x + s x)
    ProgramAtRate RectClockAtRate (extent H (fun _ => 0) i) R (fun x => (flat x).count) l
      (together R.header (cloth flat u f))
      (cloth flat u fun x a => f x (trimmedMask (p x) (N x) (g x) (s x) (r x) (fit x) (src x) a)) := by
  let h := extent H (fun _ => 0) i
  let top x := trimTop (N x) (r x) (h x)
  let P x := p x+top x
  let G x := r x+g x+top x
  let S x := r x+s x
  let raw x := line 2 (P x+h x+G x+h x+S x)
  let full x := line 2 (p x+N x+g x+N x+s x)
  let c x := trimCast (p x) (N x) (g x) (s x) (r x) (h x) (fit x)
  have ht : R.Has (tally ∘ top) := ((show Realizes R N from hN).minused hr).minused hc
  have w := flatSelectedTemplateAtRate H i P G S u (fun x j => (src x j).map (trimPort (top x)))
    hc shape sparse ((show Realizes R p from hp).plus ht) (((show Realizes R r from hr).plus hg).plus ht)
    ((show Realizes R r from hr).plus hs)
    (shiftedSelectorHeader src ht indices) z (fun x a => f x ((c x).cast a))
  have transfer (v : (x : X) → Block 2 (p x+N x+g x+N x+s x) → U x → Bead) :
      cloth full u v = cloth raw u (fun x a => v x ((c x).cast a)) := by
    funext x
    exact (c x).packet _
  change ProgramAtRate RectClockAtRate _ R (fun x => (full x).count) l (together R.header (cloth full u f))
    (cloth full u fun x a => f x (trimmedMask (p x) (N x) (g x) (s x) (r x) (fit x) (src x) a))
  rw [← funext (fun x => (c x).cost), transfer f, transfer]
  convert w using 1
  apply congrArg (cloth raw u)
  funext x a
  change f x ((c x).cast (flatMask (P x) (G x) (S x) (trimSource (top x) (src x))
    ((c x).cast.symm ((c x).cast a)))) = _
  rw [Equiv.symm_apply_apply]
  simp only [Option.map_map, Function.comp_def]
  rfl

/-- All dimensions and selector indices for an occupied pass are manufactured from
the three rulers and the table of the original position gate. -/
theorem crossFitTemplateAtRate {X : Type} {R : Regime X} {l : X → ℕ}
    (N G r : X → ℕ) (read : (x : X) → Fin (N x) → Option (Fin (N x)))
    (hg : ∀ x, 0 < G x) (fit : ∀ x, r x+G x ≤ N x)
    (hn : Realizes R N) (hG : Realizes R G) (hr : Realizes R r)
    (tab : R.Has fun x => List.ofFn fun j => tally (((read x j).map Fin.val).getD (N x)))
    (sparse : ∀ x, (3 * crossExtent (N x) (G x) (r x) + 1) * (32 * slots (N x) (G x) (r x)) ≤
        2 ^ width (G x-1) 0)
    {U : X → Type} (u : (x : X) → Series (U x)) (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (crossWidth (N x)) → U x → Bead) :
    let flat x := line 2 (crossWidth (N x))
    ProgramAtRate RectClockAtRate (fun x => crossExtent (N x) (G x) (r x))
      R (fun x => (flat x).count) l (together R.header (cloth flat u f))
      (cloth flat u fun x a => f x (crossResidueMask (r := r x) (hg x) (read x) a)) := by
  let H := fun x => G x-1
  let i := fun x => slots (N x) (G x) (r x)
  have hh : Realizes R H := hG.minused (Realizes.fix 1)
  have si : Realizes R i := ((hn.minused hr).dividing hG).minused (Realizes.fix 1)
  have c : Realizes R (extent H (fun _ => 0) i) :=
    (si.plus (Realizes.fix 1)).times ((hh.plus (Realizes.fix 1)).plus (Realizes.fix 0))
  have sh : R.Has (fun x => signs (H x) 0 (i x)) :=
    Regime.Has.pair hh (Regime.Has.pair (Realizes.fix 0) si)
  have run := trimmedSelectedTemplateAtRate H i N N (fun _ => 0) (fun _ => 0) r u
    (fun x => crossRead (read x) (G x) (r x)) (fun x => crossFit (hg x) (fit x)) c sh sparse
    hn hn (Realizes.fix 0) (Realizes.fix 0) hr (crossReadHeader N G r read hg hn hG hr tab) z f
  simpa only [crossResidueMask,dite_eq_left (fit _),extent,crossExtent,H,i,crossWidth,Nat.add_zero] using run


end
end Controlled.Effective

namespace Controlled.PositionProgram

open IntegerMultiplication Code Strip Adic Loom Packed Staff NamedPacked Effective
open PositionPreparation
open private nativeFrom from OAI.Computability.NearSquareRoot.CRTPositionOpcodeStage
open private dimensions guard swapInput swapOutput from
  OAI.Computability.NearSquareRoot.CRTPositionNamedSwap

noncomputable section

private theorem crossProgramAtRate {X : Type} {R : Regime X} {l : X → ℕ}
    (N G r k : X → ℕ) (read : (x : X) → Fin (N x) → Option (Fin (N x)))
    (hg : ∀ x, 0 < G x) (hn : Realizes R N) (hG : Realizes R G) (hr : Realizes R r)
    (tab : R.Has fun x => List.ofFn fun j => tally (((read x j).map Fin.val).getD (N x)))
    (hnk : ∀ x, N x ≤ k x) (guard : ∀ x, guardWidth (k x) ≤ G x)
    {U : X → Type} (u : (x : X) → Series (U x)) (z : ∀ x, (u x).count ≤ l x)
    (f : (x : X) → Block 2 (crossWidth (N x)) → U x → Bead) :
    let flat x := line 2 (crossWidth (N x))
    ProgramAtRate RectClockAtRate k R (fun x => (flat x).count) l (together R.header (cloth flat u f))
      (cloth flat u fun x a => f x (crossResidueMask (r := r x) (hg x) (read x) a)) := by
  let flat x := line 2 (crossWidth (N x))
  have stat := terminal (p:=2) (by decide) (fun x => crossWidth (N x)) ((hn.plus hn).plus hn)
  have live := cloth_size flat u stat f z
  obtain ⟨tag,ready,tagged⟩ := hn.below (hr.plus hG)
  have both := (Rip.header (l:=l) stat.1 ready).left live
  have prep := both.split.1.twice both.again
  let Y := {x : X // tag x = false}
  let input := together R.header (cloth flat u f)
  let output := cloth flat u fun x a => f x (crossResidueMask (r := r x) (hg x) (read x) a)
  have fit (y : Y) : r y.val + G y.val ≤ N y.val := Nat.le_of_not_gt fun h => by
    have ht := (tagged y.val).1 h
    rw [y.property] at ht
    contradiction
  obtain ⟨yes,hy⟩ := crossFitTemplateAtRate (R := R.pull (Subtype.val : Y → X)) (l := l ∘ Subtype.val)
    (N ∘ Subtype.val) (G ∘ Subtype.val) (r ∘ Subtype.val) (fun x => read x) (fun x => hg x) fit
    (Task.BT.map hn _) (Task.BT.map hG _) (Task.BT.map hr _) (Task.BT.map tab _)
    (fun y => crossSparse (hg _) (fit y) (hnk _) (guard _)) (fun x => u x) (fun x => z x) (fun x => f x)
  obtain ⟨no,he⟩ := ProgramAtRate.ofRip (rect := RectClockAtRate) (width := k) both.split.2
  obtain ⟨pre,decode⟩ := namedBranch (u := input) (v := output) tag prep
  refine ⟨.branch pre yes no,fun c F positive mono hc => decode (F ∘ k) _ _ ?_ ?_⟩
  · apply (hy c F positive mono hc).raise
    intro y
    have fits := crossFit (hg y.val) (fit y)
    have hnk' := hnk y.val
    have le : crossExtent (N y.val) (G y.val) (r y.val) ≤ k y.val := by unfold crossExtent; omega
    exact mono le
  · let nofit := (Subtype.val : {x : X // tag x = true} → X)
    have h := (he c F positive mono hc).on nofit
    convert h using 1
    funext x
    change stripe _ (fun a => strip _ (f x.val (crossResidueMask (r := r x.val) (hg x.val) (read x.val) a))) = _
    simp only [crossResidueMask,dite_eq_right (Nat.not_le_of_gt ((tagged x.val).2 x.property))]
    rfl

private def prefixFrame (H : Type) [Codec H] : Effective.Frame where
  apply := PrefixCommand.command H
  effective := PrefixCommand.command_effective H
  within := PrefixCommand.command_within H

open private posGuard from OAI.Computability.NearSquareRoot.CRTPositionPackedDispatch

/-- The same syntax handles every native width, residue, legal selector table
and record array. An exponent is supplied only when instantiating the rectangle. -/
theorem packedProgramAtRate :
    ProgramAtRate RectClockAtRate Call.k (Call.regime packed) (fun x => (line 2 x.k).count) Call.width
      Call.input Call.output := by
  let X := Call packed
  let k : X → ℕ := Call.k
  let R := Call.regime packed
  let q : X → Tally × List Tally := Call.operand
  let l : X → ℕ := Call.width
  let u (x : X) := Series.natural x.width
  let head (x : X) := (tally x.k,packed x.operand)
  let p (x : X) := k x % 3
  let n (x : X) := crossWidth (k x / 3)
  let flat x := line 2 (k x)
  let move (x : X) := crossResidueMask (N := k x / 3) (r := (q x).1.length) (posGuard (k x)) (packedRead (q x).2)
  let f (x : X) := x.data
  let view x := prefixView (chunkFactor (k x))
  let Y := (x : X) × Block 2 (p x)
  let pr : Y → X := Sigma.fst
  let fs (v : Y) (a : Block 2 (n v.1)) := f v.1 ((view v.1).cast (v.2,a))
  have key (x : X) : R.header x = send (head x) := rfl
  have hk : Realizes R k := Call.widthHas
  have payload : R.Has q := packedPayload_has (Call.opcodeHas (wrap:=packed))
  have hN := third_realizes hk
  have hn : Realizes R n := (hN.plus hN).plus hN
  have hp : Realizes R p := thirdRemainder_realizes hk
  have hG := guardWidth_realizes hk
  have hr : Realizes R (fun x => (q x).1.length) := by
    have hd := payload.ez Easy.fst
    change R.Has (fun x => tally (q x).1.length)
    simpa only [recover_tally] using hd
  have ht : R.Has (fun x => List.ofFn (fun j : Fin (k x/3) =>
      tally (((packedRead (q x).2 j).map Fin.val).getD (k x/3)))) := by
    have valid (x : X) : WellFormed (k x) (guardWidth (k x)) (packed (q x)) := x.legal
    simpa only [packedRead_table (valid _)] using (payload.ez Easy.snd)
  have hu (x : X) : (u x).count ≤ l x := by simp [u,l]
  have inner := crossProgramAtRate (R := R.pull pr) (l := l ∘ pr)
    (fun y => k (pr y)/3) (fun y => guardWidth (k (pr y))) (fun y => (q (pr y)).1.length) (k ∘ pr)
    (fun y => packedRead (q (pr y)).2) (fun y => posGuard _) (Task.BT.map hN pr)
    (Task.BT.map hG pr) (Task.BT.map hr pr) (Task.BT.map ht pr) (fun y => Nat.div_le_self ..)
    (fun _ => le_rfl) (fun y => u (pr y)) (fun y => hu (pr y)) fs
  obtain ⟨low,run⟩ := inner
  have hh : R.Has head := Regime.self
  have dims := (hp.pair hn).pair hh
  have stat := terminal (p:=2) (by decide) k hk
  have prep := (Rip.header (l:=l) stat.1 dims).left (cloth_size flat u stat f hu)
  obtain ⟨front,pre⟩ := ProgramAtRate.ofRip (rect:=RectClockAtRate) (width:=k) prep
  have same (x : X) (a : Block 2 (k x)) : nativeOp (k x) (guardWidth (k x)) (packed (q x)) a =
      underPrefix (chunkFactor (k x)) (move x) a :=
    prefixBit_injective _ ((nativeOp_bits ..).trans (packedPass_bits (q x) x.legal a).symm)
  refine ⟨.next front (.frame (prefixFrame (Tally × Op)) low),fun c F positive mono hc => ?_⟩
  have step := PrefixCommand.binaryPrefixPassFor (r := R) (width := l)
    (rate := F ∘ k) p n k (fun x => chunkFactor (k x)) head key hp hn
    (fun x => positive (k x)) u hu move f (run c F positive mono hc)
  have out := (pre c F positive mono hc).next step
  convert out using 1 <;> try rfl
  funext x
  change stripe _ (fun a => strip _ (x.data (nativeOp (k x) (guardWidth (k x)) (packed (q x)) a))) = _
  simp only [same]
  rfl


def OpAtRate {T : Type} (c : Cmd) (F : ℕ → ℝ) (wrap : T → Op) : Prop :=
  BreezeAt c (F ∘ Call.k) (Call.regime wrap) (fun x => (line 2 x.k).count)
    Call.width Call.input Call.output

abbrev OpcodeTemplateAtRate {A : Type} (wrap : A → Op) :=
  ∃ t : Effective.Template, ∀ c (F : ℕ → ℝ), (∀ k, 1 ≤ F k) → Monotone F → Effective.RectClockAtRate c F → OpAtRate (t.eval c) F wrap

private def splitArg {A B : Type} [Codec A] [Codec B] : A ⊕ B → Bool × Tree
  | .inl a => (false,send a)
  | .inr b => (true,send b)

private theorem callRegime_eq {A B X : Type} {p : A → Op} {q : B → Op}
    (l : X → Call p) (r : X → Call q) (k : ∀ x, (l x).k=(r x).k)
    (h : ∀ x, (l x).key = (r x).key) :
    (Call.regime p).pull l = (Call.regime q).pull r := by
  unfold Regime.pull
  congr 1
  · exact funext k
  · exact funext h

theorem opcodeTemplate_sum_atRate {A B : Type} [Codec A] [Codec B] (wrap : A ⊕ B → Op)
    (payload : (Call.regime wrap).Has Call.operand)
    (left : OpcodeTemplateAtRate (wrap ∘ Sum.inl)) (right : OpcodeTemplateAtRate (wrap ∘ Sum.inr)) :
    OpcodeTemplateAtRate wrap := by
  let X := Call wrap
  let tag (x : X) := (splitArg x.operand).1
  let L := {x : X // tag x = false}
  let H := {x : X // tag x = true}
  let reg := Call.regime wrap
  have pairCode (t : A ⊕ B) : send (splitArg t) = send t := by cases t <;> rfl
  have both : reg.Has (fun x => splitArg x.operand) := by
    unfold Regime.Has
    simpa only [Function.comp_def,pairCode] using (show reg.Small (send ∘ Call.operand) from payload)
  have know := both.ez Easy.fst
  have st := terminal (p:=2) (r:=reg) (by decide) Call.k Call.widthHas
  have live := cloth_size (fun x : X => line 2 x.k) (fun x => Series.natural x.width) st Call.data
    (l:=Call.width) (fun _ => by simp)
  have get : Rip reg (fun x => (line 2 x.k).count) Call.width Call.input (send ∘ tag) :=
    Drive.small st.1 live know
  obtain ⟨pre,branch⟩ := namedBranch (v:=Call.output) tag (get.twice get.again)
  obtain ⟨l,left⟩ := left
  obtain ⟨r,right⟩ := right
  refine ⟨.branch pre l r,?_⟩
  intro c F pos mono good
  apply branch (F ∘ Call.k)
  · have has (x : L) : ∃ a, x.val.operand = Sum.inl a := by
      have h := x.property
      cases e : x.val.operand with
      | inl a => exact ⟨a,rfl⟩
      | inr b => simp [tag,e,splitArg] at h
    choose val eq using has
    let pick (x : L) : Call (wrap ∘ Sum.inl) := ⟨x.val.k,val x,by
      change WellFormed _ _ (wrap (Sum.inl (val x)))
      rw [←eq]; exact x.val.legal,x.val.width,x.val.data⟩
    have key (x:L) : (pick x).key = x.val.key := by
      simp only [pick,Call.key,Function.comp_apply,eq]
    have rr := callRegime_eq pick (Subtype.val : L → X) (fun _ => rfl) key
    have run := (left c F pos mono good).on pick
    rw [rr] at run
    convert run using 1 <;> try rfl
    · funext x
      change Tree.fork (Call.key x.val) _ = Tree.fork ((pick x).key) _
      rw [key]
      rfl
    · funext x
      change x.val.packet (x.val.data ∘ nativeOp _ _ (wrap x.val.operand)) =
        x.val.packet (x.val.data ∘ nativeOp _ _ (wrap (.inl (val x))))
      rw [eq]
  · have has (x : H) : ∃ b, x.val.operand = Sum.inr b := by
      have h := x.property
      cases e : x.val.operand with
      | inl a => simp [tag,e,splitArg] at h
      | inr b => exact ⟨b,rfl⟩
    choose val eq using has
    let pick (x : H) : Call (wrap ∘ Sum.inr) := ⟨x.val.k,val x,by
      change WellFormed _ _ (wrap (Sum.inr (val x)))
      rw [←eq]; exact x.val.legal,x.val.width,x.val.data⟩
    have key (x:H) : (pick x).key = x.val.key := by
      simp only [pick,Call.key,Function.comp_apply,eq]
    have rr := callRegime_eq pick (Subtype.val : H → X) (fun _ => rfl) key
    have run := (right c F pos mono good).on pick
    rw [rr] at run
    convert run using 1 <;> try rfl
    · funext x
      change Tree.fork (Call.key x.val) _ = Tree.fork ((pick x).key) _
      rw [key]
      rfl
    · funext x
      change x.val.packet (x.val.data ∘ nativeOp _ _ (wrap x.val.operand)) =
        x.val.packet (x.val.data ∘ nativeOp _ _ (wrap (.inr (val x))))
      rw [eq]


private theorem fixedOperandAtRate {T : Type} [Codec T] (wrap : T → Op) (op : OpFamily 0 wrap)
    (payload : (Call.regime wrap).Has Call.operand) :
    OpcodeTemplateAtRate wrap := by
  apply Effective.ProgramAtRate.fixed
  have execute := op (R := Call.regime wrap) Call.k Call.operand Call.widthHas payload Call.legal
    (fun x => Series.natural x.width) (l := Call.width) (fun _ => (Series.count_natural _).le) Call.data
  exact execute

/-- A single command computes the upper singleton CNOT for every legal pair
of positions and every payload. -/
theorem highCnotTemplateAtRate :
    OpcodeTemplateAtRate highCnot := by
  apply fixedOperandAtRate highCnot _ (highPayload_has Call.opcodeHas)
  intro X R l k q hk hq valid U u hu f
  have same (x : X) := nativeFrom (G := guardWidth (k x)) (k := k x) (highCnot (q x))
    (highCnotBlock (q x) (valid x)) (highCnotBlock_bits (q x) (valid x))
  simpa only [← same] using highCnotStage k q hk hq (fun x => guardWidth (k x)) valid 0 le_rfl u hu f

/-- A single command exchanges the two indicated tail positions while
retaining the order of the records at all other positions. -/
theorem tailSwapTemplateAtRate :
    OpcodeTemplateAtRate tailSwap := by
  apply fixedOperandAtRate tailSwap _ (tailPayload_has Call.opcodeHas)
  intro X R l k q hk hq valid U u hu f
  have same (x : X) := nativeFrom (G := guardWidth (k x)) (k := k x) (tailSwap (q x))
    (tailBlock (q x) (valid x)) (tailBlock_bits (q x) (valid x))
  simpa only [← same] using tailStage k q hk hq (fun x => guardWidth (k x)) valid 0 le_rfl u hu f


/-- Compile a coarse chunk transposition using the same canonical rectangle
as the prepared masked XOR. -/
private theorem swapNativeProgramAtRate {X : Type} {r : Regime X}
    (q : X → Fin 3 × Fin 3) (k : X → ℕ) {U : X → Type} (u : (x : X) → Series (U x))
    {l : X → ℕ} (f : (x : X) → Block 2 (k x) → U x → Bead)
    (hq : r.Has q) (hk : Realizes r k) (hu : ∀ x, (u x).count ≤ l x) :
    let t x := line 2 (k x)
    ProgramAtRate RectClockAtRate k r (fun x => (t x).count) l
      (together r.header (cloth t u f)) (cloth t u (fun x a => f x (swapNative (k x) (q x) a))) := by
  obtain ⟨P,G,B⟩ := dimensions q k hq hk
  let n x := k x / 3
  let op x := swapOf (q x)
  let v := fun x a => f x ((swapView (k x) (op x)).cast a)
  obtain ⟨node,executes⟩ := rectangleAtRate _ _ _ n (hk.dividing (Realizes.fix 3)) P G B
    (guard q k) l u hu v
  refine ⟨node, fun c F positive mono clk => ?_⟩
  change BreezeAt _ _ _ (fun x => (line 2 (k x)).count) _ _ _
  rw [← funext (fun x => (swapView (k x) (op x)).cost), swapOutput q k u f, swapInput q k u f]
  exact (executes c F positive mono clk).raise (fun x => mono (Nat.div_le_self (k x) 3))

private theorem coarseTemplateAtRate : OpcodeTemplateAtRate swapChunks := by
  let X := Call swapChunks
  let r := Call.regime swapChunks
  have code : r.Has (fun x : X => (false,x.operand)) := Call.opcodeHas
  have run := swapNativeProgramAtRate (r:=r) (q:=fun x : X => x.operand) (k:=Call.k)
    (u:=fun x : X => Series.natural x.width) (l:=Call.width) (f:=Call.data)
    (code.ez Easy.snd) Call.widthHas (fun _ => by simp)
  have eq (x : X) (a : Block 2 x.k) :
      swapNative x.k x.operand a = nativeOp x.k (guardWidth x.k) (swapChunks x.operand) a := by
    apply prefixBit_injective x.k
    rw [nativeOp_bits]
    exact swapNative_bits x.k x.operand.1 x.operand.2 x.legal a
  obtain ⟨t,run⟩ := run
  refine ⟨t,?_⟩
  intro c F positive mono ok
  have step := run c F positive mono ok
  simp only [eq] at step
  exact step

/-- The same command tree handles every valid interchange backend. Each of its
three tests reads a sum-constructor bit from the physical instruction header. -/
theorem opcodeTemplateAtRate : OpcodeTemplateAtRate id := by
  apply opcodeTemplate_sum_atRate id Call.opcodeHas coarseTemplateAtRate
  refine opcodeTemplate_sum_atRate _ ?_ packedProgramAtRate ?_
  · have code : (Call.regime (id ∘ Sum.inr)).Has (fun x => (true,x.operand)) := Call.opcodeHas
    exact code.ez Easy.snd
  refine opcodeTemplate_sum_atRate _ ?_ highCnotTemplateAtRate tailSwapTemplateAtRate
  have code : (Call.regime ((id ∘ Sum.inr) ∘ Sum.inr)).Has (fun x => (true,true,x.operand)) := Call.opcodeHas
  exact code.ez (Easy.snd.compose Easy.snd)


/-- Charge the compiled opcode to a single polynomial descriptor reserve and
the width-dependent rectangle factor. -/
theorem opcodeAtRate_of_rectangle {c : Cmd} {F : ℕ → ℕ} (positive : ∀ k, 1 ≤ F k)
    (mono : Monotone F) (run : RectClockAtRate c (fun k => (F k : ℝ))) :
    ∃ dispatch : Cmd, OpcodeRunsAtRate dispatch F := by
  have fpos (k : ℕ) : (1 : ℝ) ≤ (F k : ℝ) := by exact_mod_cast positive k
  have fmono : Monotone (fun k => (F k : ℝ)) := by
    intro a b h
    change (F a : ℝ) ≤ (F b : ℝ)
    exact_mod_cast mono h
  obtain ⟨t,executes⟩ := opcodeTemplateAtRate
  obtain ⟨_,d,carry⟩ := executes c _ fpos fmono run
  refine ⟨t.eval c, d, carry.bounds _ (fun i => ?_)⟩
  simp only [runrate, mass, lineSize, Call.regime, Function.comp_apply, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, le_refl]

#print axioms opcodeAtRate_of_rectangle

end
end Controlled.PositionProgram

end OAI.Computability.NearSquareRoot
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
