/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshStrokeOuter
import AdaptiveWalshStrokeCoreError

namespace AdaptiveTape.SharedExecution.AstraWeighted.Recenter
open OAI.Computability.NearSquareRoot KernelPass FixedPoint
open WalshGeneratedPhysical VisitSplice AstraPredict.Pencil
noncomputable section
set_option maxHeartbeats 350000
variable {p : Parent} {δ : ℝ}

def route (s : Signed (A p.k)) (x : p.Bank) : p.Bank :=
  Film.write p fun g t w b => s.act (Film.read x g t w b)

theorem route_spatial (s : Signed (A p.k)) (x : p.Bank) (a : Place p) (part : Bool) :
    spatial part (route s x) a = signedRows s (spatial part x a) := by
  funext b z
  have eq (u : p.Bank) : spatial part u a b = fun i => WalshGeneratedPhysical.component (!part)
      (Film.read u a.1.1 a.2.2 a.1.2 b i) := by cases part <;> rfl
  rw [signedRows,eq,eq,route,Film.read_write]
  exact congrFun (Film.component_act s (!part) (Film.read x a.1.1 a.2.2 a.1.2 b)) z

theorem route_peak (s : Signed (A p.k)) (x : p.Bank) (h : Peak x δ) : Peak (route s x) δ := by
  intro i
  obtain ⟨⟨b,j⟩,rfl⟩ := (physical p).surjective i
  obtain ⟨a,rfl⟩ := (placeRank p).surjective j
  rw [physical_slot]
  change ‖value p.k (Film.read (route s x) a.1.1 a.2.2 a.1.2 b a.2.1)‖ ≤ δ
  rw [route,Film.read_write,Film.act_norm]
  exact h _

theorem route_gap (s : Signed (A p.k)) {x : p.Bank} {u : Image p} {a : Place p} {part : Bool}
    (h : Accurate x u a part δ) : Accurate (route s x) (signedRows s u) a part δ := by
  unfold Accurate
  rw [route_spatial]
  intro b z
  simp only [signedRows,Signed.act]
  split
  · exact h b _
  · rw [Rat.cast_neg,Rat.cast_neg,neg_sub_neg,norm_sub_rev]; exact h b _

def enterCore (x : p.Bank) := route (preChart p.k) x

def normalized (w : Wiring p) (x : p.Bank) :=
  route (postChart p.k) (core (circuit w (enterCore x)) (enterCore x))

theorem normalized_error {M ε : ℝ} (w : Wiring p) (x : p.Bank) (f : RepairCaps p ε) (hd : 0 ≤ δ)
    (h : CoreBounds (circuit w (enterCore x)) (enterCore x) M δ)
    (jobs : Job.Close ε (circuit w (enterCore x)).middle) (a : Place p) (part : Bool) :
    Accurate (normalized w x) (walshCheckSample (spatial part x a)) a part (totalNoise p δ ε) := by
  have he := route_gap (postChart p.k) (core_error w (enterCore x) f hd h jobs a part)
  have eq : spatial part (enterCore x) a = signedRows (preChart p.k) (spatial part x a) :=
    route_spatial _ _ _ _
  rw [eq,outer_exact _ a.1.2] at he
  exact he

#print axioms route_peak
#print axioms normalized_error
end
end AdaptiveTape.SharedExecution.AstraWeighted.Recenter
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
