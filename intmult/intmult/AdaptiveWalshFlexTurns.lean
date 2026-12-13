/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshFlexSweep

namespace AdaptiveTape.SharedExecution.AstraPredict.Pencil
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode FixedPoint
open WalshGeneratedPhysical VisitSplice Tape Route Forecast
open private pass_split from AdaptiveWalshAstraPredictWrap
noncomputable section
set_option maxHeartbeats 410000
set_option synthInstance.maxSize 1024

structure Scalars (R : Parent → Check) (k : ℕ) : Prop where
  stage : ∀ mode (f : Horner.Frame), Good f.p k → R f.p (Horner.address mode f.addr)
    (packed f.p (Horner.incoming mode f)) (packed f.p (Horner.outgoing mode f))
  last : ∀ v : Phase.Last, Good v.p k → R v.p (Phase.mark v.p)
    (packed v.p (single v.p v.saved v.x)) (packed v.p (empty v.p (Phase.scale v.p v.x)))

variable {R : Parent → Check} {k : ℕ} {P : Parent} (g : Good P k) (sc : Scalars R k)
  (o : Ops P) (c : Calls P) (src : CoreSource) (saved : P.Bank)
include g sc

theorem passWalk (n : ℕ) (hn : n ≤ walshWindowDegree P.k) (x : P.Bank)
    (s : Sweep o (R P) saved x n) :
    Walk (wrap P saved (driver o c)) src (R P) (pass P.k n) (single P saved x)
      (single P saved (Forecast.inject P n saved (total o c src x n (Forecast.init P x)))) := by
  let y := total o c src x n (Forecast.init P x)
  let f : Horner.Frame := ⟨⟨P,g.width,g.high,n,hn⟩,x,saved,y⟩
  have head : Walk (wrap P saved (driver o c)) src (R P) [(n,.pencil)] (single P saved x)
      (base saved x (Forecast.init P x)) := Walk.one rfl rfl (sc.stage .beginPass f g)
  have last : Walk (wrap P saved (driver o c)) src (R P) [(n,.horner)] (base saved x y)
      (single P saved (Forecast.inject P n saved y)) := Walk.one rfl rfl (sc.stage .inject f g)
  rw [pass_split]
  exact (head.add (s.walk c src _)).add last

private theorem passes (l : List ℕ) (h : ∀ n ∈ l, n ≤ walshWindowDegree P.k)
    (s : ∀ n ∈ l, ∀ x, Sweep o (R P) saved x n) (x : P.Bank) :
    ∃ y, Walk (wrap P saved (driver o c)) src (R P) (l.flatMap (pass P.k))
      (single P saved x) (single P saved y) := by
  let upd := fun u n => Forecast.inject P n saved (total o c src u n (Forecast.init P u))
  exact ⟨l.foldl upd x, Walk.many l _ (single P saved) upd
    (fun n hn z => passWalk g sc o c src saved n (h n hn) z (s _ hn z)) x⟩

theorem allTurns (s : ∀ n ∈ scheduledDescending (walshWindowDegree P.k), ∀ x, Sweep o (R P) saved x n) :
    let d := wrap P saved (driver o c)
    ∀ u ∈ Tape.log P d src (empty P saved), R P (mark P u.1) (packed P u.2) (packed P (d.work u.1 u.2)) := by
  intro d
  obtain ⟨y,mid⟩ := passes g sc o c src saved (scheduledDescending (walshWindowDegree P.k)) (fun n hn => by
    rw [scheduledDescending_eq,List.mem_reverse,List.mem_range] at hn; exact hn.le) s (Forecast.seed P saved)
  have first : Walk d src (R P) [(walshWindowDegree P.k,.start)] (empty P saved)
      (single P saved (Forecast.seed P saved)) := Walk.one rfl rfl
        (sc.stage .seed ⟨⟨P,g.width,g.high,_,le_rfl⟩,saved,saved,saved⟩ g)
  have last : Walk d src (R P) [(0,.finish)] (single P saved y) (empty P (Phase.scale P y)) :=
    Walk.one rfl rfl (sc.last ⟨P,g.width,g.high,y,saved⟩ g)
  exact ((first.add mid).add last).live

#print axioms allTurns
end
end AdaptiveTape.SharedExecution.AstraPredict.Pencil
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
