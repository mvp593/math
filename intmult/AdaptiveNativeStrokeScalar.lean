/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFeed

namespace AdaptiveTape.NativeSite.AstraMint.StrokeFeed
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open AstraTri NativeFourier.Triangle
noncomputable section
set_option maxHeartbeats 500000
variable {A I : Type} [Codec A]

/-- The only additional tape fields beyond the flat bank ABI are the
source digit stride and a single scalar coefficient. -/
def scalar (d : Dose A) :=
  ((tally (skip d), tally d.coeff.val),bare d.before (2^d.f) d.afterCount d.x)

private theorem bounds (d : Dose A) :
    0 < d.G ∧ skip d ≤ d.N ∧ d.coeff.val ≤ d.N := by
  have h := d.live
  rw [← d.dim] at h
  have h1 := Nat.pos_of_mul_pos_right h
  have hp := Nat.pos_of_mul_pos_right h1
  have hs := Nat.pos_of_mul_pos_left h
  have hg : 0 < d.G := by
    by_contra! hn
    have hz : d.G = 0 := by omega
    simp [Dose.before,pre,middle,hz] at hp
  have cap : d.before * 2^d.f ≤ d.N := by rw [← d.dim]; exact Nat.le_mul_of_pos_right _ hs
  obtain ⟨q,hq,_,eq⟩ := StrokeDivide.dose_exists_eq d hg
  change q * 2^d.f * skip d = d.before at eq
  have hn : 0 < 2^d.f := by positivity
  exact ⟨hg, (Nat.le_mul_of_pos_left _ (Nat.mul_pos hq hn)).trans
    (eq.le.trans ((Nat.le_mul_of_pos_right _ hn).trans cap)),
    d.coeff.val_lt.le.trans ((Nat.le_mul_of_pos_left _ hp).trans cap)⟩

theorem scalarRun (d : I → Dose A) (hm : ∀ i, 2 ≤ (d i).m) :
    Fast (Dose.R ∘ d) (Dose.N ∘ d) (scalar ∘ d)
      (fun i => List.ofFn ((d i).x ∘ pullback (d i).h (d i).gate)) := by
  have vol := Cost.vol (Dose.R ∘ d) (Dose.N ∘ d)
  have u := (vol.mono (fun i => (bounds (d i)).2.1)).unary
  have v := (vol.mono (fun i => (bounds (d i)).2.2)).unary
  have h : Fits (Dose.R ∘ d) (Dose.N ∘ d) (scalar ∘ d) :=
    (u.pair v).pair ((Dose.whole.on d).start.easy Easy.fst)
  have p : Makes (Dose.R ∘ d) (Dose.N ∘ d) (scalar ∘ d) (fun i => (d i).before) :=
    Fast.easy h Easy.snd.fstCompose
  have n : Makes (Dose.R ∘ d) (Dose.N ∘ d) (scalar ∘ d) (fun i => 2^(d i).f) :=
    Fast.easy h Easy.snd.sndCompose.fstCompose
  have b : Makes (Dose.R ∘ d) (Dose.N ∘ d) (scalar ∘ d) (fun i => skip (d i)) :=
    Fast.easy h Easy.fst.fstCompose
  have q := Makes.div (Makes.div p n) b
  exact run d hm (fun i => (bounds (d i)).1)
    (q.eq fun i => congrArg tally (Nat.div_div_eq_div_mul _ _ _)) b
    (n.pair (Fast.easy h Easy.fst.sndCompose)) (Fast.easy h Easy.snd)

#print axioms scalarRun
end
end AdaptiveTape.NativeSite.AstraMint.StrokeFeed
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
