/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshSpectralConvert
import OAI.Computability.NearSquareRoot.KernelPassComputableEncode
import OAI.Computability.NearSquareRoot.PhysicalWalshCompileDispatchPlans

/-! Packed instructions for the normalized conversion, and compiler soundness
restricted to the instructions present in the input program. -/
namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.NearSquareRoot
open OAI.Computability.NearSquareRoot.GeneratorSyntax
open OAI.Computability.NearSquareRoot.CommonRegisters
open OAI.Computability.NearSquareRoot.KernelPass
open OAI.Computability.NearSquareRoot.KernelPass.Plan
open OAI.Computability.NearSquareRoot.KernelPass.ComputableSyntax
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open OAI.Computability.NearSquareRoot.PhysicalWalshNode
open OAI.Computability.NearSquareRoot.PhysicalWalshContext
open OAI.Computability.NearSquareRoot.PhysicalWalshCompile.Dispatch
open Filter
open private runParallel from OAI.Computability.NearSquareRoot.PhysicalWalshCompileSound

private theorem opcodeParse_rel {σ τ : Type*} {a : Algebra σ} {b : Algebra τ}
    (P : σ → τ → Prop) (h₀ : P a.empty b.empty) (ops : List Op)
    (h₁ : ∀ op ∈ ops, P (a.leaf op) (b.leaf op))
    (h₂ : ∀ p q s t, P p s → P q t → P (a.seq p q) (b.seq s t))
    (h₃ : ∀ p q s t, P p s → P q t → P (a.parallel p q) (b.parallel s t)) :
    P (a.parse ops) (b.parse ops) := by
  have atIndex {xs : List σ} {ys : List τ} (h : List.Forall₂ P xs ys) (k : ℕ) :
      P (xs.getD k a.empty) (ys.getD k b.empty) := by
    induction h generalizing k with
    | nil => exact h₀
    | cons hd _ ih => cases k with
      | zero => exact hd
      | succ k => exact ih k
  have hr : List.Forall₂ P (ops.foldr a.step []) (ops.foldr b.step []) := by
    induction ops with
    | nil => exact .nil
    | cons op rest ih =>
      have tail := ih (fun q hq => h₁ q (List.mem_cons_of_mem _ hq))
      simp only [List.foldr_cons, Algebra.step]
      split_ifs
      · exact .cons (h₂ _ _ _ _ (atIndex tail 0) (atIndex tail 1)) (List.forall₂_drop 2 tail)
      · exact .cons (h₃ _ _ _ _ (atIndex tail 0) (atIndex tail 1)) (List.forall₂_drop 2 tail)
      · exact .cons (h₁ _ List.mem_cons_self) tail
  exact atIndex hr 0

/-- The compiler reads only its named prefix program. A physical contract
for an absent leaf is unnecessary, even when the dispatcher is total. -/
theorem walshCommand_sound_onOps {X U H R : Type} [Codec H] [Codec R]
    {m : Meter U} {l : Layout U H R} {A : ℕ}
    (f : Ops A l) (G : Guards A l) (u : X → U) (fit : FitsLayout m l)
    (b : PhysicalWalshCompile.BankCode) (ok : PhysicalWalshCompile.BankOK b H R)
    (zero : Cmd) (leaf : ℕ → Op → Cmd)
    (emptyOK : PhysicalWalshCompile.Implements f G m u (Packed.empty A) zero)
    (ops : List Op)
    (leafOK : ∀ op ∈ ops, PhysicalWalshCompile.Implements f G m u (Packed.leaf A op) (leaf A op)) :
    PhysicalWalshCompile.Implements f G m u (Packed.decode A ops)
      (PhysicalWalshCompile.command b zero leaf A ops) := by
  let P (p : Packed A) (v : ComputableSyntax.Shape × Cmd) :=
    p.shape = v.1 ∧ PhysicalWalshCompile.Implements f G m u p v.2
  apply (opcodeParse_rel (a := Packed.algebra A)
    (b := PhysicalWalshCompile.algebra A zero (leaf A) Prog.join b.parallel) P
    ⟨rfl,emptyOK⟩ ops (fun op hop => ⟨Packed.leaf_shape A op,leafOK op hop⟩) ?_ ?_).2
  · rintro ⟨i,o,p⟩ ⟨k,j,q⟩ ⟨sp,cp⟩ ⟨sq,cq⟩ ⟨rfl,hp⟩ ⟨rfl,hq⟩
    constructor
    · exact Packed.seq_shape _ _
    · by_cases h : j = i
      · subst i
        simp [PhysicalWalshCompile.algebra,Packed.algebra,Packed.seq,Packed.shape]
        intro x ready
        have first := hq x fun t => (ready t).1
        have second := hp (fun t => f.applyPlan q _ (x t)) fun t => (ready t).2
        simpa only [Plan.calls,Ops.applyPlan,Nat.add_comm p.calls q.calls] using first.seq second
      · simpa [PhysicalWalshCompile.algebra,Packed.algebra,Packed.seq,Packed.shape,h] using emptyOK
  · rintro ⟨i,o,p⟩ ⟨j,v,q⟩ ⟨sp,cp⟩ ⟨sq,cq⟩ ⟨rfl,hp⟩ ⟨rfl,hq⟩
    refine ⟨rfl,?_⟩
    intro x ready
    exact runParallel ok fit x _ _ (hp _ (fun t => (ready t).1)) (hq _ (fun t => (ready t).2))

private def noXor (ops : List Op) : Prop := ∀ op ∈ ops, op.1 ≠ 1

private theorem noXor_seq {A i j o : ℕ} (p : Plan A j o) (q : Plan A i j)
    (hp : noXor (Packed.encode p)) (hq : noXor (Packed.encode q)) :
    noXor (Packed.encode (p.seq q)) := by
  intro op hm
  simp only [Packed.encode,List.mem_cons,List.mem_append] at hm
  rcases hm with (rfl | hm) | hm
  · decide
  · exact hp _ hm
  · exact hq _ hm

private theorem noXor_fork {A i o u : ℕ} (p : Plan A i o) (q : Plan A i u)
    (hp : noXor (Packed.encode p)) (hq : noXor (Packed.encode q)) :
    noXor (Packed.encode (p.fork q)) := by
  apply noXor_seq
  · intro op hm
    simp only [Packed.encode,List.mem_cons,List.mem_append] at hm
    rcases hm with (rfl | hm) | hm
    · decide
    · exact hp _ hm
    · exact hq _ hm
  · simp [noXor, route, Packed.encode]

private theorem noXor_conversion {A : ℕ} (axes : List (Fin A)) :
    noXor (Packed.encode (fullConversion axes)) := by
  induction axes with
  | nil => simp [noXor,fullConversion,identity,Packed.encode]
  | cons a rest ih =>
    change noXor (Packed.encode ((Plan.child a).seq (fullConversion rest)))
    exact noXor_seq _ _ (by simp [noXor,Packed.encode]) ih

private theorem noXor_collect {A i : ℕ} (n : ℕ) (p : Fin n → Plan A i 1)
    (h : ∀ j, noXor (Packed.encode (p j))) : noXor (Packed.encode (collect n p)) := by
  induction n with
  | zero => simp [noXor,collect,Packed.encode]
  | succ n ih =>
    exact noXor_fork _ _ (ih _ (fun j => h j.castSucc)) (h (Fin.last n))

/-- Prefix instructions fed to the physical compiler, not a precomputed bank. -/
def walshConversionOps (A W : ℕ) : List Op := Packed.encode (walshConversionPlan A W)

theorem walshConversionOps_decode (A W : ℕ) :
    Packed.decode A (walshConversionOps A W) = ⟨W,W,walshConversionPlan A W⟩ :=
  Packed.decode_encode _

theorem walshConversionOps_noXor {A W : ℕ} (op : Op) (hm : op ∈ walshConversionOps A W) :
    op.1 ≠ 1 := by
  have h : noXor (walshConversionOps A W) := by
    unfold walshConversionOps walshConversionPlan convertBank perRow
    apply noXor_collect
    intro j
    exact noXor_seq _ _ (noXor_conversion _) (by simp [noXor, route, Packed.encode])
  exact h op hm

/-- Specialize the physical dispatcher to the exact encoded conversion plan.
The input is the live physical lane at a reached recursive step, not a
precomputed frequency bank. This uses the pinned total-router interface;
`walshConversionOps_noXor` separately proves that the encoded program has no
XOR instructions. -/
theorem walshConversion_physical (flat : Raw → Op → Cmd)
    (effective : Effective ltr (Function.uncurry flat)) (N : ℕ)
    (within : ∀ r op, Within N (flat r op)) :
    ∃ (emit : Raw → Cmd) (R d : ℕ), Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧
      (∀ raw, Within R (emit raw)) ∧
      ∀ (a W : ℕ) (hw : 0 < W)
        (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
        (∀ s, PhysicalWalshNode.allowance (a+1) d s ≤ arena s) →
        (∀ s, PhysicalWalshContext.routeArena (PhysicalWalshNode.coords a W)
          PhysicalWalshNode.Shape.w (PhysicalWalshNode.Header.wire (a+1)) s ≤ arena s) →
        PhysicalWalshCompile.Dispatch.XorRuns flat a W (walshConversionOps (a+1) W)
          scan arena →
        PhysicalWalshCompile.Dispatch.Body hw (walshConversionPlan (a+1) W)
          scan arena cost (emit (a+1,walshConversionOps (a+1) W)) := by
  obtain ⟨emit,R,d,he,hR,hd,reg,run⟩ := PhysicalWalshCompile.Dispatch.plans flat effective N within
  refine ⟨emit,R,d,he,hR,hd,reg,?_⟩
  intro a W hw scan arena cost allowance fit xor
  exact run a W _ hw _ (walshConversionOps_decode (a+1) W) scan arena cost allowance fit xor

private theorem compileNonXorLeaves :
    ∃ (emit : Raw → Op → Cmd) (R d : ℕ), Effective ltr (Function.uncurry emit) ∧
      1 ≤ d ∧ (∀ raw op, Within R (emit raw op)) ∧
      ∀ (a W : ℕ) (ops : List Op), (Packed.decode (a+1) ops).i = W →
        ∀ (hw : 0<W) (p : Plan (a+1) W W) (scan arena : PhysicalWalshNode.Shape → ℕ)
          (cost : ∀ s, arena s ≤ scan s), (∀ s, allowance (a+1) d s ≤ arena s) →
          (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w
            (Header.wire (a+1)) s ≤ arena s) →
          ∀ op, op.1 ≠ 1 →
            PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op (emit (a+1,ops) op) := by
  obtain ⟨child,Rc,d,ec,hd,hc,childOK⟩ := PhysicalWalshCompileChild.compileRaw
  obtain ⟨R,mixPack,scalePack,rc⟩ := ((KernelEffectiveMixBank.compileRoute Header.Wire).and
    (EffectiveScale.compile.and (eventually_ge_atTop Rc))).exists
  obtain ⟨mix,em,hm⟩ := mixPack
  obtain ⟨scale,es,hs⟩ := scalePack
  let flat : Raw → Op → Cmd := fun _ _ => .pass
  refine ⟨dispatch mix scale flat child,R,d,effective_dispatch em es (effective_const ltr _) ec,hd,
    fun raw op => within_dispatch (xorCode := flat) (fun op => (hm op).1) (fun k => (hs k).1)
      (fun _ _ => trivial) (fun raw op => RegisterSelect.within_mono rc _ (hc raw op)) raw op,?_⟩
  intro a W ops width hw p scan arena cost cap fit op t1
  let vm := spec hw p scan arena cost
  let u (t : vm.Step) := t.val.shape
  let L := coords a W
  let w := PhysicalWalshNode.Shape.w
  let desc := Header.wire (a+1)
  let xc := PhysicalWalshNode.xor a
  let cc := fun axis s => run hw p (descend (a+1) W axis s)
  let xr := fun (_ : Fin (a+1) × Fin (a+1)) (s : PhysicalWalshNode.Shape) (_ : Data s) => True
  let cr := fun axis s => Good hw p (descend (a+1) W axis s)
  have mixOK (op : Op) (ht : op.1 = 0) :
      PhysicalWalshCompileChild.LeafRuns hw p scan arena cost op (mix op) :=
    (hm op).2 L w desc vm.meter fit xc cc xr cr u ht
  have zeroOK := mixOK zeroOpcode rfl
  dsimp only [PhysicalWalshCompileChild.LeafRuns] at zeroOK
  rw [leaf_zeroOpcode] at zeroOK
  by_cases t0 : op.1 = 0
  · simpa [dispatch,t0] using mixOK op t0
  by_cases t2 : op.1 = 2
  · simp only [dispatch,ite_eq_right t0,ite_eq_right t1,ite_eq_left t2,Nat.add_sub_cancel]
    exact (hs (a,op)).2 L w desc vm.meter fit xc cc xr cr u t2
  by_cases t3 : op.1 = 3
  · by_cases v0 : arg op 0<a+1
    · simpa [dispatch,t0,t1,t2,t3,v0] using childOK a W ops width hw p scan arena cost cap op t3 v0
    · simpa [PhysicalWalshCompileChild.LeafRuns,Packed.leaf,dispatch,t0,t1,t2,t3,v0] using zeroOK
  · simp only [PhysicalWalshCompileChild.LeafRuns,Packed.leaf,dispatch,ite_eq_right t0,ite_eq_right t1,ite_eq_right t2,ite_eq_right t3]
    exact PhysicalWalshCompile.empty_sound (routeOps L w desc xc cc) (routeGuards L w desc xr cr) u
      (fitsLayout (m:=vm.meter) L w desc fit)

/-- A subsidiary physical plan acts on the reached lanes but its child
opcodes call `parent`, not the subsidiary plan. Readiness is checked on the
actual lanes under those parent-call semantics. -/
def WalshSubsidiaryRuns {a W I O : ℕ} (hw : 0 < W) (parent : Plan (a+1) W W)
    (q : Plan (a+1) I O) (scan arena : PhysicalWalshNode.Shape → ℕ)
    (cost : ∀ s, arena s ≤ scan s) (cmd : Cmd) : Prop :=
  let vm := spec hw parent scan arena cost
  let u := fun t : vm.Step => t.val.shape
  let L := coords a W
  let w := PhysicalWalshNode.Shape.w
  let desc := Header.wire (a+1)
  let cc := fun axis s => run hw parent (descend (a+1) W axis s)
  let f := routeOps L w desc (PhysicalWalshNode.xor a) cc
  let G : Guards (a+1) (work a W) := routeGuards L w desc (fun _ _ _ => True)
    (fun axis s => Good hw parent (descend (a+1) W axis s))
  PhysicalWalshCompile.Implements f G vm.meter u ⟨I,O,q⟩ cmd

/-- Compile a no-XOR subsidiary plan against the enclosing recursion. The
child adapter still reads the actual parent width and preserves its headers. -/
theorem walshSubsidiary_physical_noRouter :
    ∃ (emit : Raw → Cmd) (R d : ℕ), Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧
      (∀ raw, Within R (emit raw)) ∧
      ∀ (a W O : ℕ) (hw : 0 < W) (parent : Plan (a+1) W W)
        (q : Plan (a+1) W O) (ops : List Op),
        Packed.decode (a+1) ops = ⟨W,O,q⟩ → (∀ op ∈ ops, op.1 ≠ 1) →
        ∀ (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
        (∀ s, allowance (a+1) d s ≤ arena s) →
        (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w
          (Header.wire (a+1)) s ≤ arena s) →
        WalshSubsidiaryRuns hw parent q scan arena cost (emit (a+1,ops)) := by
  obtain ⟨leaf,M,d,el,hd,rl,runLeaf⟩ := compileNonXorLeaves
  obtain ⟨b,ok,hs,n,hn,hcut,hswap,hfinish⟩ :=
    PhysicalWalshCompile.effectiveBankRegisters (PhysicalWalshGrid.Header × Header.Wire) (List Dusk.Pair)
  let emit (raw : Raw) := PhysicalWalshCompile.command b .pass (fun _ => leaf raw) raw.1 raw.2
  let R := max n M
  have hr : 0 < R := hn.trans_le (le_max_left ..)
  have he : Effective ltr emit :=
    PhysicalWalshCompile.effective_family b .pass leaf _ _ Computable.fst Computable.snd hs el
  refine ⟨emit,R,d,he,hr,hd,?_,?_⟩
  · intro raw
    exact PhysicalWalshCompile.command_within hr b .pass (fun _ => leaf raw)
      (fun i => RegisterSelect.within_mono (le_max_left n M) _ (hcut i))
      (RegisterSelect.within_mono (le_max_left n M) _ hswap)
      (RegisterSelect.within_mono (le_max_left n M) _ hfinish) trivial
      (fun _ op => RegisterSelect.within_mono (le_max_right n M) _ (rl raw op)) _ _
  · intro a W O hw p q ops decode only scan arena cost cap fit
    let vm := spec hw p scan arena cost
    let u (t : vm.Step) := t.val.shape
    let L := coords a W
    let w := PhysicalWalshNode.Shape.w
    let desc := Header.wire (a+1)
    let xc := PhysicalWalshNode.xor a
    let cc := fun axis s => run hw p (descend (a+1) W axis s)
    let xr := fun (_ : Fin (a+1) × Fin (a+1)) (s : PhysicalWalshNode.Shape) (_ : Data s) => True
    let cr := fun axis s => Good hw p (descend (a+1) W axis s)
    let f := routeOps L w desc xc cc
    let G : Guards (a+1) (work a W) := routeGuards L w desc xr cr
    have hl := fitsLayout (m:=vm.meter) L w desc fit
    have checked : PhysicalWalshCompile.Implements f G vm.meter u (Packed.decode (a+1) ops)
        (emit (a+1,ops)) :=
      walshCommand_sound_onOps f G u hl b ok .pass (fun _ => leaf (a+1,ops))
        (PhysicalWalshCompile.empty_sound f G u hl) ops
        (fun op hop => runLeaf a W ops (congrArg Packed.i decode) hw p scan arena cost cap fit
          op (only op hop))
    rw [decode] at checked
    exact checked

private def parentWidthTag (W : ℕ) : List Op := [(0,[W,0],[])]

private theorem parentWidthTag_width (A W : ℕ) :
    (Packed.decode A (parentWidthTag W)).i = W := rfl

private theorem parentWidthTag_effective : Computable parentWidthTag := by
  have op : Primrec (fun W : ℕ => (0,[W,0],[]) : ℕ → Op) :=
    (Primrec.const 0).pair ((Primrec.list_cons.comp Primrec.id (.const [0])).pair (.const []))
  exact (Primrec.list_cons.comp op (.const [])).to_comp

/-- Compile with parent width independent of subsidiary input and output lane counts. -/
theorem walshSubsidiaryAtWidth_physical_noRouter :
    ∃ (emit : Raw × ℕ → Cmd) (R d : ℕ), Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧
      (∀ raw, Within R (emit raw)) ∧
      ∀ (a W I O : ℕ) (hw : 0 < W) (parent : Plan (a+1) W W)
        (q : Plan (a+1) I O) (ops : List Op),
        Packed.decode (a+1) ops = ⟨I,O,q⟩ → (∀ op ∈ ops, op.1 ≠ 1) →
        ∀ (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
        (∀ s, allowance (a+1) d s ≤ arena s) →
        (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w
          (Header.wire (a+1)) s ≤ arena s) →
        WalshSubsidiaryRuns hw parent q scan arena cost (emit ((a+1,ops),W)) := by
  obtain ⟨leaf,M,d,el,hd,rl,runLeaf⟩ := compileNonXorLeaves
  obtain ⟨b,ok,hs,n,hn,hcut,hswap,hfinish⟩ :=
    PhysicalWalshCompile.effectiveBankRegisters (PhysicalWalshGrid.Header × Header.Wire) (List Dusk.Pair)
  -- The leaf compiler reads only the arity and decoded input width from
  -- its raw parameter. This width tag is never executed as a plan.
  let atWidth (v : Raw × ℕ) : Raw := (v.1.1,parentWidthTag v.2)
  let emit (raw : Raw × ℕ) := PhysicalWalshCompile.command b .pass
    (fun _ => leaf (atWidth raw)) raw.1.1 raw.1.2
  have cfg : Computable atWidth :=
    (Computable.fst.comp (Computable.fst : Computable (Prod.fst : Raw × ℕ → Raw))).pair
      (parentWidthTag_effective.comp Computable.snd)
  have key : Computable (fun e : (Raw × ℕ) × Op => (atWidth e.1,e.2)) :=
    (cfg.comp Computable.fst).pair Computable.snd
  let l (raw : Raw × ℕ) := leaf (atWidth raw)
  have effectiveLeaf : Effective ltr (Function.uncurry l) := by
    unfold Effective at el ⊢
    exact Computable.comp (f := fun e : Raw × Op => file ltr (leaf e.1 e.2))
      (g := fun e : (Raw × ℕ) × Op => (atWidth e.1,e.2)) el key
  let R := max n M
  have hr : 0 < R := hn.trans_le (le_max_left ..)
  have he : Effective ltr emit :=
    PhysicalWalshCompile.effective_family b .pass l
      (fun raw => raw.1.1) (fun raw => raw.1.2)
      (Computable.fst.comp Computable.fst) (Computable.snd.comp Computable.fst) hs effectiveLeaf
  refine ⟨emit,R,d,he,hr,hd,?_,?_⟩
  · intro raw
    exact PhysicalWalshCompile.command_within hr b .pass (fun _ => leaf (atWidth raw))
      (fun i => RegisterSelect.within_mono (le_max_left n M) _ (hcut i))
      (RegisterSelect.within_mono (le_max_left n M) _ hswap)
      (RegisterSelect.within_mono (le_max_left n M) _ hfinish) trivial
      (fun _ op => RegisterSelect.within_mono (le_max_right n M) _ (rl (atWidth raw) op)) _ _
  · intro a W I O hw p q ops decode only scan arena cost cap fit
    let vm := spec hw p scan arena cost
    let u (t : vm.Step) := t.val.shape
    let L := coords a W
    let w := PhysicalWalshNode.Shape.w
    let desc := Header.wire (a+1)
    let xc := PhysicalWalshNode.xor a
    let cc := fun axis s => run hw p (descend (a+1) W axis s)
    let xr := fun (_ : Fin (a+1) × Fin (a+1)) (s : PhysicalWalshNode.Shape) (_ : Data s) => True
    let cr := fun axis s => Good hw p (descend (a+1) W axis s)
    let f := routeOps L w desc xc cc
    let G : Guards (a+1) (work a W) := routeGuards L w desc xr cr
    have hl := fitsLayout (m:=vm.meter) L w desc fit
    have checked : PhysicalWalshCompile.Implements f G vm.meter u (Packed.decode (a+1) ops)
        (emit ((a+1,ops),W)) :=
      walshCommand_sound_onOps f G u hl b ok .pass (fun _ => leaf (a+1,parentWidthTag W))
        (PhysicalWalshCompile.empty_sound f G u hl) ops
        (fun op hop => runLeaf a W (parentWidthTag W) (parentWidthTag_width (a+1) W) hw p scan arena cost cap fit
          op (only op hop))
    rw [decode] at checked
    exact checked

/-- In particular, the full conversion can run as its own recursive body. -/
theorem walshConversion_physical_noRouter :
    ∃ (emit : Raw → Cmd) (R d : ℕ), Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧
      (∀ raw, Within R (emit raw)) ∧
      ∀ (a W : ℕ) (hw : 0 < W)
        (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
        (∀ s, allowance (a+1) d s ≤ arena s) →
        (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w
          (Header.wire (a+1)) s ≤ arena s) →
        Body hw (walshConversionPlan (a+1) W) scan arena cost
          (emit (a+1,walshConversionOps (a+1) W)) := by
  obtain ⟨emit,R,d,he,hr,hd,reg,check⟩ := walshSubsidiary_physical_noRouter
  refine ⟨emit,R,d,he,hr,hd,reg,?_⟩
  intro a W hw scan arena cost cap fit
  let p := walshConversionPlan (a+1) W
  let ops := walshConversionOps (a+1) W
  let vm := spec hw p scan arena cost
  let u (t : vm.Step) := t.val.shape
  let L := coords a W
  let w := PhysicalWalshNode.Shape.w
  let desc := Header.wire (a+1)
  let xc := PhysicalWalshNode.xor a
  let cc := fun axis s => run hw p (descend (a+1) W axis s)
  let xr := fun (_ : Fin (a+1) × Fin (a+1)) (s : PhysicalWalshNode.Shape) (_ : Data s) => True
  let cr := fun axis s => Good hw p (descend (a+1) W axis s)
  let f := routeOps L w desc xc cc
  let G : Guards (a+1) (work a W) := routeGuards L w desc xr cr
  have checked := check a W W hw p p ops (walshConversionOps_decode (a+1) W)
    walshConversionOps_noXor scan arena cost cap fit
  let src (t : vm.Step) := lane (a+1) W (u t) t.val.row
  have ready (t : vm.Step) : Ready f G p (u t) (src t) :=
    (routeReady_iff L w desc xc cc xr cr p (u t) (src t)).mpr
      (good_step hw p t.property t.val.representable)
  have h := (show PhysicalWalshCompile.Implements f G vm.meter u ⟨W,W,p⟩
    (emit (a+1,ops)) from checked) src ready
  have out (t : vm.Step) : f.applyPlan p (u t) (src t) =
      (nodeOps hw p).applyPlan p (u t) (src t) :=
    routeApply_eq L w desc xc cc p (u t) (src t)
  change Runs (emit (a+1,ops)) vm.meter p.calls u
    (fun t => send (packet (work a W) (u t) (src t)))
    (fun t => send (packet (work a W) (u t) (f.applyPlan p (u t) (src t)))) at h
  simpa only [Body,p,ops,out] using h

/-- Route just the selected check roles into the axis conversion. Routing
may repeat a role; it never converts a role absent from the selection. -/
def walshSelectedConversion {A W J : ℕ} (select : Fin J → Fin W) : Plan A W J :=
  (walshConversionPlan A J).seq (route select)

theorem walshSelectedConversion_calls {A W J : ℕ} (select : Fin J → Fin W) :
    (walshSelectedConversion (A := A) select).calls = J * A := by
  simp [walshSelectedConversion,Plan.calls,walshConversionPlan_calls]

theorem walshSelectedConversion_applyAt {A W J h : ℕ} (select : Fin J → Fin W)
    (x : Bank A h W) (j : Fin J) (row : Addr A h) :
    (walshSelectedConversion select).applyAt h x j row = walshCheckSample x (select j) row := by
  rw [walshSelectedConversion,applyAt_seq,applyAt_route,walshConversionPlan_applyAt]
  rfl

theorem walshSelectedConversion_noXor {A W J : ℕ} (select : Fin J → Fin W) (op : Op)
    (hop : op ∈ Packed.encode (walshSelectedConversion (A := A) select)) : op.1 ≠ 1 := by
  apply noXor_seq _ _ (fun op hop => walshConversionOps_noXor op hop) _ op hop
  simp [noXor,route,Packed.encode]

/-- With the check-role list fixed, the physical pass runs under the enclosing
recursion, with exactly `J * (a+1)` child-call units. The role producer and
representability of the reached lanes are separate from this compiler pass. -/
theorem walshSelectedConversion_physical :
    ∃ (emit : Raw → Cmd) (R d : ℕ), Effective ltr emit ∧ 0 < R ∧ 1 ≤ d ∧
      (∀ raw, Within R (emit raw)) ∧
      ∀ (a W J : ℕ) (hw : 0 < W) (parent : Plan (a+1) W W) (select : Fin J → Fin W)
        (scan arena : PhysicalWalshNode.Shape → ℕ) (cost : ∀ s, arena s ≤ scan s),
        (∀ s, allowance (a+1) d s ≤ arena s) →
        (∀ s, routeArena (coords a W) PhysicalWalshNode.Shape.w
          (Header.wire (a+1)) s ≤ arena s) →
        WalshSubsidiaryRuns hw parent (walshSelectedConversion select) scan arena cost
          (emit (a+1,Packed.encode (walshSelectedConversion (A := a+1) select))) := by
  obtain ⟨emit,R,d,he,hr,hd,reg,check⟩ := walshSubsidiary_physical_noRouter
  refine ⟨emit,R,d,he,hr,hd,reg,?_⟩
  intro a W J hw parent select scan arena cost cap fit
  exact check a W J hw parent _ _ (Packed.decode_encode _)
    (walshSelectedConversion_noXor select) scan arena cost cap fit

end AdaptiveTape

#print axioms AdaptiveTape.walshCommand_sound_onOps
#print axioms AdaptiveTape.walshConversionOps_noXor
#print axioms AdaptiveTape.walshConversionOps_decode
#print axioms AdaptiveTape.walshConversion_physical
#print axioms AdaptiveTape.walshSubsidiary_physical_noRouter
#print axioms AdaptiveTape.walshConversion_physical_noRouter
#print axioms AdaptiveTape.walshSelectedConversion_calls
#print axioms AdaptiveTape.walshSelectedConversion_applyAt
#print axioms AdaptiveTape.walshSelectedConversion_physical

#print axioms AdaptiveTape.walshSubsidiaryAtWidth_physical_noRouter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
