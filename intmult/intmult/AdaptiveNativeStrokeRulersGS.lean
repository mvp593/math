/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeRulersPT

namespace AdaptiveTape.NativeFourier.ThinRun.StrokeRulers
open NativeSite.AstraMint Triangle Mask NativeAstraChart.Layout NativeAstraChart.Slab.Wing
open NativeLiveFragment NativeStrideGather
open OAI.Computability.IntegerMultiplication Code Strip Strip.Dims
noncomputable section
set_option maxHeartbeats 760000
set_option synthInstance.maxSize 512

abbrev n (v : Case) := (src (stage v)).n
abbrev front (v : Case) := a (stage v) * f (stage v)
abbrev width (v : Case) := m (stage v) * f (stage v)
abbrev free (v : Case) := n v - (frag (stage v) + front v + width v + front v)

theorem spare (v : Case) : frag (stage v) + front v + width v + front v ≤ n v :=
  AstraPivot.spareFits v.parameter (src (stage v)) (frag (stage v)) (a (stage v)) (stage v).1.fragmentFits

theorem g_eq (v : Case) : G (stage v) = 2^(n v - width v) * room (src (stage v)).G := by
  let q := frag (stage v) + front v
  have h : q + width v ≤ n v := (Nat.le_add_right _ _).trans (spare v)
  have e : n v - width v = n v - (q + width v) + q := by omega
  change room (Adic.field 2 (n v - (q + width v)) ++ ((src (stage v)).G ++ Adic.field 2 q)) = _
  rw [e,pow_add]
  simp only [room_cat,NativeAstraChart.room_field]
  ac_rfl

theorem s_eq (v : Case) : S (stage v) = 2^(free v) * Triangle.back (stage v) :=
  Nat.mul_assoc _ _ _

theorem dv (v : Case) : 2^n v ∣ T (stage v) ∧ G (stage v) ∣ T (stage v) ∧ S (stage v) ∣ T (stage v) := by
  constructor
  · unfold T tail tailCount
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_left ..) _) _
  rw [← NativeAstraChart.Slab.Wing.suffix]
  unfold NativeAstraChart.count
  constructor
  · exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_right ..) _) _
  · repeat' first | exact dvd_refl _ | apply dvd_mul_of_dvd_right

theorem price {x : Case → ℕ} (h : ∀ v, x v ∣ T (stage v)) : Cost Case.R Case.N x :=
  (Cost.vol _ _).mono fun v => (Nat.le_of_dvd v.batch.post (h v)).trans (t_le v)

theorem pow_make {x : Case → ℕ} (h : Mask.mk x) (hx : ∀ v, x v ≤ n v) :
    Mask.mk (fun v => 2^x v) :=
  Makes.pow h (price (fun v => dvd_trans (pow_dvd_pow 2 (hx v)) (dv v).1))

theorem widths : Mask.mk front ∧ Mask.mk width := by
  have c := price (fun v => (dv v).1)
  have b : Cost Case.R Case.N n := c.mono (fun v => (Nat.lt_two_pow_self).le)
  refine ⟨Makes.mul reserve slotWidth (b.mono ?_),Makes.mul (arity ctx_fits) slotWidth (b.mono ?_)⟩
  · intro v; change front v ≤ n v; have := spare v; omega
  · intro v; change width v ≤ n v; have := spare v; omega

theorem g_makes : Mask.mk (fun v => G (stage v)) := by
  have h := pow_make (Makes.sub packetWidth widths.2) (fun _ => Nat.sub_le ..)
  have c := price (fun v => (dv v).2.1)
  exact (Makes.mul h (spaces ctx_fits).1 (c.mono (fun v => (g_eq v).ge))).eq
    (fun v => congrArg tally (g_eq v).symm)

theorem s_makes : Mask.mk (fun v => S (stage v)) := by
  have a := Makes.add (Makes.add (Makes.add fragment widths.1) widths.2) widths.1
  have h := pow_make (Makes.sub packetWidth a) (fun _ => Nat.sub_le ..)
  have c := price (fun v => (dv v).2.2)
  exact (Makes.mul h (spaces ctx_fits).2 (c.mono (fun v => (s_eq v).ge))).eq
    (fun v => congrArg tally (s_eq v).symm)

#print axioms g_makes
#print axioms s_makes
end
end AdaptiveTape.NativeFourier.ThinRun.StrokeRulers
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
