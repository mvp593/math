/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraPivotCompile
import AdaptiveNativeAstraMint

/-! Explicit factorisation of the early rank-one map in `Pin.prepare`.
Anchor `a = b.z`, vector `v = mark b.ref.lab`, functional `φ = b.delta i c`.
`u = v - spike a`, `ψ = φ + (φ u) • proj a`, `χ = ψ + 2 • proj a`.
`earlyFn = push ∘ mid ∘ back` with `back x = x + x a • (-u)`,
`push x = x + x a • u`, `mid` = ψ-gather if `φ v = 0`, else
χ-gather ∘ negateSlot.  All parameters vary; no choice / existential. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokePre
open NativeSite.AstraMint
open AdaptiveTape.AstraPivot
open scoped Classical

noncomputable section
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 512

variable {p k n m : ℕ} {hp : 0 < p} {r : Key k hp} (b : Pin r)

def anchor : Axis p k := b.z
def vecA : Reserve p k n := AdaptiveTape.AstraPivot.mark b.ref.lab

theorem vecA_anchor : vecA b (anchor b) = (1 : ZMod n) := by
  simp [vecA, anchor, AdaptiveTape.AstraPivot.mark, Pin.z]

def phi (i : Pt r) (c : ZMod n) : Reserve p k n →ₗ[ZMod n] ZMod n := b.delta i c
def uA : Reserve p k n := vecA b - spike (anchor b)

theorem uA_anchor : uA b (anchor b) = (0 : ZMod n) := by
  simp [uA, vecA_anchor, Bank.spot]

theorem vecA_eq : vecA b = (spike (anchor b) : Reserve p k n) + uA b := by simp [uA]

def psi (i : Pt r) (c : ZMod n) : Reserve p k n →ₗ[ZMod n] ZMod n :=
  phi b i c + (phi b i c (uA b)) • (LinearMap.proj (anchor b))

def chi (i : Pt r) (c : ZMod n) : Reserve p k n →ₗ[ZMod n] ZMod n :=
  psi b i c + (2 : ZMod n) • (LinearMap.proj (anchor b))

theorem psi_apply (i : Pt r) (c : ZMod n) (x : Reserve p k n) :
    psi b i c x = phi b i c x + phi b i c (uA b) * x (anchor b) := by simp [psi]

theorem chi_apply (i : Pt r) (c : ZMod n) (x : Reserve p k n) :
    chi b i c x = psi b i c x + 2 * x (anchor b) := by simp [chi]

theorem psi_spike (i : Pt r) (c : ZMod n) :
    psi b i c (spike (anchor b)) = phi b i c (vecA b) := by
  have h : phi b i c (uA b) = phi b i c (vecA b) - phi b i c (spike (anchor b)) := by
    rw [uA, map_sub]
  rw [psi_apply, Bank.spot, mul_one, h]; abel

theorem chi_spike (i : Pt r) (c : ZMod n) :
    chi b i c (spike (anchor b)) = phi b i c (vecA b) + 2 := by
  rw [chi_apply, psi_spike, Bank.spot]; ring

def back (i : Pt r) (c : ZMod n) (x : Reserve p k n) : Reserve p k n :=
  x + x (anchor b) • (-uA b)

def gatherPsi (i : Pt r) (c : ZMod n) (x : Reserve p k n) : Reserve p k n :=
  x + psi b i c x • spike (anchor b)

def gatherChi (i : Pt r) (c : ZMod n) (x : Reserve p k n) : Reserve p k n :=
  x + chi b i c x • spike (anchor b)

def neg (i : Pt r) (c : ZMod n) (x : Reserve p k n) : Reserve p k n :=
  negateSlot (anchor b) x

def mid (i : Pt r) (c : ZMod n) (x : Reserve p k n) : Reserve p k n :=
  if phi b i c (vecA b) = 0 then gatherPsi b i c x
  else gatherChi b i c (neg b i c x)

def push (i : Pt r) (c : ZMod n) (x : Reserve p k n) : Reserve p k n :=
  x + x (anchor b) • uA b

def earlyFn (i : Pt r) (c : ZMod n) (x : Reserve p k n) : Reserve p k n :=
  push b i c (mid b i c (back b i c x))

theorem earlyFn_factor (i : Pt r) (c : ZMod n) :
    earlyFn b i c = push b i c ∘ mid b i c ∘ back b i c := rfl

theorem back_anchor (i : Pt r) (c : ZMod n) (x : Reserve p k n) :
    back b i c x (anchor b) = x (anchor b) := by simp [back, uA_anchor]

theorem psi_back (i : Pt r) (c : ZMod n) (x : Reserve p k n) :
    psi b i c (back b i c x) = phi b i c x := by
  rw [psi_apply, back_anchor]
  rw [back, map_add, map_smul, map_neg, smul_eq_mul]
  ring

theorem chi_spike_zero (i : Pt r) (c : ZMod n) (h : phi b i c (vecA b) = -2) :
    chi b i c (spike (anchor b)) = 0 := by
  rw [chi_spike, h]; simp

theorem chi_neg (i : Pt r) (c : ZMod n) (h : phi b i c (vecA b) = -2)
    (y : Reserve p k n) :
    chi b i c (neg b i c y) = psi b i c y + 2 * y (anchor b) := by
  have h0 := chi_spike_zero b i c h
  have hz : chi b i c (neg b i c y) = chi b i c y := by
    rw [neg, negateSlot, map_add, map_smul, h0, smul_eq_mul, mul_zero, add_zero]
  rw [hz, chi_apply]

theorem mid_of_zero (i : Pt r) (c : ZMod n) {x : Reserve p k n}
    (h : phi b i c (vecA b) = 0) : mid b i c x = gatherPsi b i c x := by
  rw [mid, if_pos h]

theorem mid_of_ne (i : Pt r) (c : ZMod n) {x : Reserve p k n}
    (h : phi b i c (vecA b) ≠ 0) :
    mid b i c x = gatherChi b i c (neg b i c x) := by
  rw [mid, if_neg h]

theorem back_bank (i : Pt r) (c : ZMod n) :
    Bank (back b i c) (2 * Fintype.card (Axis p k)) := by
  have h : back b i c = fun x : Reserve p k n => x + x (anchor b) • (-uA b) := rfl
  rw [h]; exact Bank.fan _ _ (by simp [uA_anchor])

theorem push_bank (i : Pt r) (c : ZMod n) :
    Bank (push b i c) (2 * Fintype.card (Axis p k)) := by
  have h : push b i c = fun x : Reserve p k n => x + x (anchor b) • uA b := rfl
  rw [h]; exact Bank.fan _ _ (uA_anchor b)

theorem gatherPsi_bank (i : Pt r) (c : ZMod n) (h : phi b i c (vecA b) = 0) :
    Bank (gatherPsi b i c) (2 * Fintype.card (Axis p k)) := by
  have h0 : psi b i c (spike (anchor b)) = 0 := by rw [psi_spike]; exact h
  have hg : Bank (fun x : Reserve p k n => x + psi b i c x • spike (anchor b))
      (2 * Fintype.card (Axis p k)) := Bank.gather _ _ h0
  exact hg

theorem neg_bank (i : Pt r) (c : ZMod n) : Bank (neg b i c) 0 := Bank.flip _

theorem gatherNeg_bank (i : Pt r) (c : ZMod n) (h : phi b i c (vecA b) = -2) :
    Bank (gatherChi b i c ∘ neg b i c) (2 * Fintype.card (Axis p k)) := by
  have hg : Bank (gatherChi b i c) (2 * Fintype.card (Axis p k)) := by
    have hg' : Bank (fun x : Reserve p k n => x + chi b i c x • spike (anchor b))
        (2 * Fintype.card (Axis p k)) := Bank.gather _ _ (chi_spike_zero b i c h)
    exact hg'
  have hn : Bank (neg b i c) 0 := neg_bank b i c
  simpa using hn.thenDo hg

theorem mid_bank (i : Pt r) (c : ZMod n) (hc : c * p = 1) :
    Bank (mid b i c) (2 * Fintype.card (Axis p k)) := by
  rcases b.determinant i c hc with h | h
  · have hh : phi b i c (vecA b) = 0 := h
    have hm : mid b i c = gatherPsi b i c := funext fun x => mid_of_zero b i c hh
    rw [hm]; exact gatherPsi_bank b i c hh
  · have hh : phi b i c (vecA b) = -2 := h
    by_cases h0 : phi b i c (vecA b) = 0
    · have hm : mid b i c = gatherPsi b i c := funext fun x => mid_of_zero b i c h0
      rw [hm]; exact gatherPsi_bank b i c h0
    · have hm : mid b i c = gatherChi b i c ∘ neg b i c :=
        funext fun x => mid_of_ne b i c h0
      rw [hm]; exact gatherNeg_bank b i c hh

theorem earlyFn_bank (i : Pt r) (c : ZMod n) (hc : c * p = 1) :
    Bank (earlyFn b i c) (6 * Fintype.card (Axis p k)) := by
  rw [earlyFn_factor]
  exact (((back_bank b i c).thenDo (mid_bank b i c hc)).thenDo
    (push_bank b i c)).weaken (by omega)

theorem earlyFn_apply (i : Pt r) (c : ZMod n) (hc : c * p = 1) (x : Reserve p k n) :
    earlyFn b i c x = x + phi b i c x • vecA b := by
  rcases b.determinant i c hc with h | h
  · have hh : phi b i c (vecA b) = 0 := h
    have hpb : psi b i c (back b i c x) = phi b i c x := psi_back b i c x
    have hb : back b i c x (anchor b) = x (anchor b) := back_anchor b i c x
    have hmid : mid b i c (back b i c x) =
        back b i c x + phi b i c x • spike (anchor b) := by
      rw [mid_of_zero b i c hh, gatherPsi, hpb]
    have hmida : mid b i c (back b i c x) (anchor b) = x (anchor b) + phi b i c x := by
      rw [hmid]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bank.spot, mul_one, hb]
    rw [earlyFn, push, hmida, hmid, back]
    rw [vecA_eq b, smul_add, add_smul]
    module
  · have hh : phi b i c (vecA b) = -2 := h
    by_cases h0 : phi b i c (vecA b) = 0
    · have hpb : psi b i c (back b i c x) = phi b i c x := psi_back b i c x
      have hb : back b i c x (anchor b) = x (anchor b) := back_anchor b i c x
      have hmid : mid b i c (back b i c x) =
          back b i c x + phi b i c x • spike (anchor b) := by
        rw [mid_of_zero b i c h0, gatherPsi, hpb]
      have hmida : mid b i c (back b i c x) (anchor b) = x (anchor b) + phi b i c x := by
        rw [hmid]; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bank.spot, mul_one, hb]
      rw [earlyFn, push, hmida, hmid, back]
      rw [vecA_eq b, smul_add, add_smul]
      module
    have hpb : psi b i c (back b i c x) = phi b i c x := psi_back b i c x
    have hb : back b i c x (anchor b) = x (anchor b) := back_anchor b i c x
    have hc1 : chi b i c (neg b i c (back b i c x)) = phi b i c x + 2 * x (anchor b) := by
      rw [chi_neg b i c hh, hpb, hb]
    have hnegback : neg b i c (back b i c x) =
        back b i c x + (-2 * x (anchor b)) • spike (anchor b) := by
      rw [neg, negateSlot, hb]
    have hmid : mid b i c (back b i c x) =
        neg b i c (back b i c x) + (phi b i c x + 2 * x (anchor b)) • spike (anchor b) := by
      rw [mid_of_ne b i c h0, gatherChi, hc1]
    have hmida : mid b i c (back b i c x) (anchor b) = x (anchor b) + phi b i c x := by
      rw [hmid, hnegback]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Bank.spot, mul_one, hb]
      ring
    rw [earlyFn, push, hmida, hmid, hnegback, back]
    rw [vecA_eq b, smul_add, add_smul]
    module

theorem earlyFn_eq (i : Pt r) (c : ZMod n) [NeZero n] (hc : c * p = 1) :
    earlyFn b i c = fun x : Reserve p k n => x + b.delta i c x • AdaptiveTape.AstraPivot.mark b.ref.lab := by
  funext x
  rw [earlyFn_apply b i c hc x]
  rfl

theorem early_eq (i : Pt r) (c : ZMod n) [NeZero n] (hc : c * p = 1) :
    ⇑(b.split i c hc).early = earlyFn b i c := by
  rw [earlyFn_eq b i c hc]
  exact funext (b.leading i c)

theorem earlyFn_compiles_left (i : Pt r) (c : ZMod n) [NeZero n] (hc : c * p = 1) :
    Compiles (m := m) (Compiles.left (earlyFn b i c)) (6 * Fintype.card (Axis p k)) :=
  (Compiles.bank (earlyFn_bank b i c hc)).1

theorem earlyFn_compiles_right (i : Pt r) (c : ZMod n) [NeZero n] (hc : c * p = 1) :
    Compiles (m := m) (Compiles.right (earlyFn b i c)) (6 * Fintype.card (Axis p k)) :=
  (Compiles.bank (earlyFn_bank b i c hc)).2

theorem prep_eq (i : Pt r) (c : ZMod n) [NeZero n] (hc : c * p = 1) :
    ⇑((b.make c hc).prep i) =
      ⇑(Relative.exchange b.project b.idem) ∘ Prod.map (earlyFn b i c) id := by
  have h : ⇑((b.make c hc).prep i) =
      ⇑(Relative.exchange b.project b.idem) ∘
        Prod.map ⇑(b.split i c hc).early id := rfl
  rw [h, early_eq b i c hc]

end
#print axioms earlyFn_eq
#print axioms early_eq
#print axioms earlyFn_compiles_left
#print axioms prep_eq
end AdaptiveTape.NativeSite.AstraMint.StrokePre
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
