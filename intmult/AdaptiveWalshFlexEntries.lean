/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexTableGen
import AdaptiveWalshFlexGenerate

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
open OAI.Computability.IntegerMultiplication Code Strip
open OAI.Computability.NearSquareRoot KernelPass
open WalshGeneratedPhysical VisitSplice
noncomputable section
set_option maxHeartbeats 480000
variable {X I J Y : Type} {r : Regime X} {s : Regime I} {t : Regime J} {j : I → X} {l : J → I}

structure Access (s : Regime I) (r : Regime X) (j : I → X) : Prop where
  scale : ∀ i, s.scale i = r.scale (j i)
  read : s.Has (fun i => r.header (j i))

theorem Access.trans (a : Access s r j) (b : Access t s l) : Access t r (fun i => j (l i)) := by
  refine ⟨fun i => (b.scale i).trans (a.scale _),b.read.chain ?_⟩
  rw [show t.scale = fun i => s.scale (l i) from funext b.scale]
  exact Task.BT.map a.read l

theorem Access.get [Codec Y] (a : Access s r j) {f : X → Y} (h : r.Has f) : s.Has (fun i => f (j i)) := by
  apply a.read.chain
  rw [show s.scale = fun i => r.scale (j i) from funext a.scale]
  exact Task.BT.map h j

theorem Access.env {P : X → Parent} (a : Access s r j) (b : Environment r P) : Environment s (fun i => P (j i)) :=
  ⟨fun i => (a.scale i).trans (b.scale _),fun _ => b.good _,a.get b.wire⟩

theorem tableBy [Codec Y] {n : X → ℕ} (h : r.Has (fun i => tally (n i))) (v : (i : X) → Fin (n i) → Y)
    (entry : ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j → ∀ z : (i : I) → Fin (n (j i)),
      s.Has (fun i => tally (z i).val) → s.Has (fun i => v (j i) (z i))) :
    r.Has (fun i => List.ofFn (v i)) := by
  apply tabulate h v
  have a : Access (indices h).item r Sigma.fst :=
    ⟨fun _ => rfl,(indices h).inheritHas (f:=r.header) Regime.self⟩
  exact entry Sigma.fst a Sigma.snd (indices h).readTag

theorem matrixBy {n : X → ℕ} (h : r.Has (fun i => tally (n i))) (m : (i : X) → Form (n i))
    (cell : ∀ {I : Type} {s : Regime I} (j : I → X), Access s r j → ∀ u v : (i : I) → Fin (n (j i)),
      s.Has (fun i => tally (u i).val) → s.Has (fun i => tally (v i).val) →
      s.Has (fun i => m (j i) (u i) (v i) == 1)) :
    r.Has (fun i => walshQuadraticRows (m i)) := by
  apply tableBy h (fun i u => List.ofFn fun v => m i u v == 1)
  intro I s j a u hu
  apply tableBy (n:=fun i => n (j i)) (a.get h) (fun i v => m (j i) (u i) v == 1)
  intro J t l b v hv
  exact cell _ (a.trans b) (fun i => u (l i)) v (b.get hu) hv

#print axioms matrixBy
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil.Film
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
