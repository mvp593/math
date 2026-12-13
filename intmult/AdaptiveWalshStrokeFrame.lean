/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeSweep

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape AdaptiveWalshVisitSpace
open private cost from AdaptiveWalshAstraPredictEnrich
open private plus from AdaptiveWalshChargedRectangleExecution
noncomputable section
set_option maxHeartbeats 600000
set_option synthInstance.maxSize 1024

theorem ready_bound : ∃ M : ℕ, ∀ P : Parent, Route.Good P P.k → ∀ b ∈ plan P.k,
    size (Routes.ready P b) ≤ M*P.volume := by
  obtain ⟨d,C,h⟩ := Routes.task
  have r : Lookup.reg.Has (fun u => Routes.ready u.parent u.b) := ⟨_,⟨d,C,fun _ => le_rfl⟩,h.forget⟩
  obtain ⟨e,F,lim⟩ := r.extent
  obtain ⟨M,hM⟩ := cost e F
  exact ⟨M,fun P g b hb => (lim ⟨P,g.width,g.high,b,hb⟩).trans (hM P g)⟩

structure Frame where
  p : Parent
  good : Route.Good p p.k
  b : Block p.k
  legal : b ∈ plan p.k
  saved : p.Bank
  x : p.Bank
  a : p.Bank
  y : p.Bank

namespace Frame
variable (u : Frame)

def ctx := (u.p.words u.x,u.p.words u.saved)
def loadIn := (send (Routes.ready u.p u.b),u.p.words u.a,u.ctx)
def storeIn := (send (Routes.ready u.p u.b),u.p.words u.y,u.p.words u.a,u.ctx)

theorem ctx_size : size u.ctx ≤ 3*u.p.volume := by
  rw [ctx,size_prod]; dsimp only
  have := volume_pos u.p
  have := u.p.words_le u.x
  have := u.p.words_le u.saved
  omega

abbrev Row := List Dusk.Pair
private def load (v : Tree × Row × Row × Row) := (v.2.2.1,v.2)
private def stage (v : Tree × Row × Row × Row × Row) := ((plus,v.2.1,v.2.2.1),v.2.2.2)

theorem widths : ∃ M : ℕ, ∀ v : Frame, size v.loadIn ≤ M*v.p.volume ∧ size v.storeIn ≤ M*v.p.volume := by
  obtain ⟨M,hM⟩ := ready_bound
  refine ⟨M+9,fun v => ?_⟩
  have w := hM v.p v.good v.b v.legal
  have h := v.ctx_size
  have a := v.p.words_le v.a
  have y := v.p.words_le v.y
  have pos := volume_pos v.p
  have z : size (send (Routes.ready v.p v.b)) ≤ M*v.p.volume := w
  simp only [loadIn,storeIn,size_prod,Nat.add_mul] at h ⊢
  omega

theorem load_task : ∃ cmd : Cmd, ∃ L : ℕ, ∀ v : Frame,
    Routes.Local cmd L v.p v.b (packed v.p (base v.saved v.x v.a))
      (packed v.p (exposed v.saved v.x v.a v.x)) := by
  obtain ⟨M,h⟩ := widths
  have easy : Easy load := by unfold load; fun_prop
  obtain ⟨cmd,K,t⟩ := BoundedTask.of_time (easy.on loadIn)
  refine ⟨cmd,K*(2*M+1),fun v env r b hr => ?_⟩
  have le (n : ℕ) (hn : n ≤ 2*size v.loadIn+1) : K*n ≤ K*(2*M+1)*v.p.volume := by
    rw [Nat.mul_assoc]
    apply Nat.mul_le_mul_left
    have := (h v).1
    have := volume_pos v.p
    rw [Nat.add_mul,one_mul,Nat.mul_assoc]; omega
  have space := le (size v.loadIn + size v.loadIn + 1) (by omega)
  exact (t v env r b hr).mono (le (size v.loadIn+1) (by omega)) (Nat.add_le_add_left space b) space

def area := (count (A u.p.k) u.p.s + 1)*(768*u.p.k+58)

theorem area_le : u.area ≤ 6*u.p.volume := by
  let m := count (A u.p.k) u.p.s
  have hm : 0 < m := by
    unfold m count PhysicalWalshNode.inner
    exact Nat.mul_pos u.p.s.pref_pos (Nat.mul_pos (by positivity) u.p.s.suff_pos)
  refine (Nat.mul_le_mul (show m+1 ≤ 2*m by omega)
    (show 768*u.p.k+58 ≤ 3*(384*u.p.k+24) by omega)).trans ?_
  change 2*m*_ ≤ 6*(m*(384*u.p.k+24)+1)
  ring_nf; omega

def summed : u.p.Bank := fun j => u.y j + u.a j

theorem store_task : ∃ cmd : Cmd, ∃ L : ℕ, ∀ v : Frame,
    Routes.Local cmd L v.p v.b (packed v.p (exposed v.saved v.x v.a v.y))
      (packed v.p (base v.saved v.x v.summed)) := by
  obtain ⟨M,h⟩ := widths
  have easy : Easy stage := by unfold stage; fun_prop
  have scan := walshMomentScan_volume (fun v : Frame => v.p.k) (fun v => count (A v.p.k) v.p.s)
    (fun _ => plus) Frame.y Frame.a
  have joined := (BoundedTask.of_time (easy.on storeIn)).compose (scan.left (fun v => send v.ctx))
  have eq (v : Frame) : walshMomentScan (plus,v.p.words v.y,v.p.words v.a) = v.p.words v.summed := by
    simp only [Parent.words,Function.comp_def,walshMomentScan_records,Gather.mac_add,summed]
  obtain ⟨cmd,K,t⟩ := joined
  refine ⟨cmd,K*(2*M+300000),fun v env r b hr => ?_⟩
  have z := t v env r b hr
  change BoundedFits env cmd (pile 0 (send v.storeIn) r)
    (pile 0 (.fork (send (walshMomentScan (plus,v.p.words v.y,v.p.words v.a))) (send v.ctx)) r)
    (K*(size v.storeIn + 49160*v.area + 1))
    (b+K*(max (size v.storeIn + size v.storeIn) (16392*v.area + size v.ctx) + 1))
    (K*(max (size v.storeIn + size v.storeIn) (16392*v.area + size v.ctx) + 1)) at z
  rw [eq] at z
  have a := v.area_le
  have c := v.ctx_size
  have i := (h v).2
  have pos := volume_pos v.p
  have le (n : ℕ) (hn : n ≤ 2*(M*v.p.volume)+300000*v.p.volume) : K*n ≤ K*(2*M+300000)*v.p.volume := by
    rw [Nat.mul_assoc,Nat.add_mul,Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hn
  exact z.mono (le _ (by omega)) (Nat.add_le_add_left (le _ (by omega)) b) (le _ (by omega))

#print axioms ready_bound
#print axioms load_task
#print axioms store_task
end Frame
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
