/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexPolarity
import AdaptiveWalshXorElimination
import AdaptiveWalshFreeMiddleRoute

/-! A bounded sequence of single-label column gates for a chart. One gate
acts on every shift and every spectator position of that label. -/
namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open OAI.LinearAlgebra.FiniteFourier WalshGeneratedPhysical VisitSplice AstraWeighted
open private readAddr readAddr_spec from AdaptiveWalshFreeMiddleRoute
open scoped Classical
noncomputable section
set_option maxHeartbeats 420000
variable {k h : ℕ} {P : Parent}

abbrev Gate (k : ℕ) := WalshFilmLabel k × Fin (A k) × Fin (A k)

def columns (s : Signed (A k)) := walshCompileXor s.address.toLinearMap.toMatrix'

theorem columns_read (s : Signed (A k)) (z : Addr (A k) h) :
    readAddr (columns (k := k) s) z = s.pull z := by
  let M := s.address.toLinearMap.toMatrix'
  have action : M.mulVec = ⇑s.address := funext (fun x => LinearMap.toMatrix'_mulVec _ _)
  have inj : Function.Injective M.mulVec := by rw [action]; exact s.address.injective
  apply (expose h).injective
  rw [readAddr_spec,columns,walshCompileXor_matrix M inj,action,Signed.pull,freeBridgeRoute,
    Equiv.apply_symm_apply]
  rfl

def pass (x : P.Bank) (g : Gate P.k) : P.Bank :=
  liftRows (fun a v b z => if v = g.1 then a v b (xorColumn g.2 ∘ z) else a v b z) x

private theorem one (v : WalshFilmLabel P.k) (w : KernelColumn.Word (A P.k)) (x : P.Bank)
    (g : Group P) (t : Fin P.s.suff) (u : WalshFilmLabel P.k) (b : Shift P.k) (z : Addr (A P.k) (H P.k P.s)) :
    read ((w.map (Prod.mk v)).foldl pass x) g t u b z =
      read x g t u b (if u = v then readAddr w z else z) := by
  induction w generalizing x with
  | nil => simp [readAddr]
  | cons q w ih =>
    rw [List.map_cons,List.foldl_cons,ih,pass,liftRows,read_write]
    by_cases e : u = v <;> simp only [e,ite_true,ite_false,readAddr,List.foldr_cons]

def gates (s : Chart k) (l : List (WalshFilmLabel k)) : List (Gate k) :=
  l.flatMap (fun v => (columns (k := k) (s v)).map (Prod.mk v))

private theorem run (s : Chart P.k) (l : List (WalshFilmLabel P.k)) (hl : l.Nodup) (x : P.Bank)
    (g : Group P) (t : Fin P.s.suff) (u : WalshFilmLabel P.k) (b : Shift P.k) (z : Addr (A P.k) (H P.k P.s)) :
    read ((gates s l).foldl pass x) g t u b z =
      read x g t u b (if u ∈ l then (s u).pull z else z) := by
  induction l generalizing x with
  | nil => simp [gates]
  | cons v l ih =>
    obtain ⟨hv,nd⟩ := List.nodup_cons.mp hl
    rw [gates,List.flatMap_cons,List.foldl_append,← gates,ih nd,one]
    by_cases e : u = v
    · subst u; simp [hv,columns_read]
    · simp [e]

def program (s : Chart k) := gates s (Gather.labels k)

theorem program_length (s : Chart k) : (program s).length ≤ labelWidth k * (A k * (A k + 3)) := by
  have bound (l : List (WalshFilmLabel k)) : (gates s l).length ≤ l.length * (A k * (A k+3)) := by
    induction l with
    | nil => simp [gates]
    | cons v l ih =>
      rw [gates,List.flatMap_cons,List.length_append,List.length_map,← gates,List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add ih (walshCompileXor_length _)
  simpa only [program,Gather.labels,List.length_map,List.length_finRange] using bound (Gather.labels k)

theorem program_result (s : Chart P.k) (x : P.Bank) : (program s).foldl pass x = relocate s x := by
  apply Film.ext
  intro g t
  funext u b z
  have nd : (Gather.labels P.k).Nodup := (List.nodup_finRange _).map (label P.k).symm.injective
  have hu : u ∈ Gather.labels P.k := List.mem_map.mpr ⟨label P.k u,List.mem_finRange _,Equiv.symm_apply_apply _ _⟩
  rw [program,run s _ nd,if_pos hu,relocate,liftRows,read_write]

#print axioms program_result
#print axioms program_length
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
