/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePencilCompiler

namespace AdaptiveTape.NativeSite

open AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Bits

variable {l : Limits} {P b d S : ℕ}

/-- Left clock site: prefix `P`, digit `b`, suffix `d*b*S`. -/
def leftSite (hP : 0 < P) (hb : 0 < b) (hd : 0 < d) (hS : 0 < S)
    (hcount : P * (b * d * b) * S = l.n) (_hsmall : b * d ≤ l.b)
    (hsteps : (b * d) ^ 2 ≤ l.steps) : Site l where
  P := P
  b := b
  S := d * b * S
  hp := hP
  hb := hb
  hs := Nat.mul_pos (Nat.mul_pos hd hb) hS
  count := by
    calc P * b * (d * b * S) = P * (b * d * b) * S := by ring
      _ = l.n := hcount
  small := (Nat.le_mul_of_pos_right b hd).trans _hsmall
  steps := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right b hd) 2).trans hsteps

/-- Right clock site: prefix `P*b*d`, digit `b`, suffix `S`. -/
def rightSite (hP : 0 < P) (hb : 0 < b) (hd : 0 < d) (hS : 0 < S)
    (hcount : P * (b * d * b) * S = l.n) (_hsmall : b * d ≤ l.b)
    (hsteps : (b * d) ^ 2 ≤ l.steps) : Site l where
  P := P * b * d
  b := b
  S := S
  hp := Nat.mul_pos (Nat.mul_pos hP hb) hd
  hb := hb
  hs := hS
  count := by
    calc (P * b * d) * b * S = P * (b * d * b) * S := by ring
      _ = l.n := hcount
  small := (Nat.le_mul_of_pos_right b hd).trans _hsmall
  steps := (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right b hd) 2).trans hsteps

/-- Phase block: prefix `P`, clocks `b` and `d`, suffix `b*S`. -/
def phaseBlock (hP : 0 < P) (hb : 0 < b) (hd : 0 < d) (hS : 0 < S)
    (hcount : P * (b * d * b) * S = l.n) (hsmall : b * d ≤ l.b)
    (hsteps : (b * d) ^ 2 ≤ l.steps)
    (aw : Fin b → Fin d → Fin d → Word)
    (haw : ∀ i j k, (aw i j k).length ≤ l.w) : Block l where
  P := P
  c := b
  d := d
  S := b * S
  hp := hP
  hc := hb
  hd := hd
  hs := Nat.mul_pos hb hS
  count := by
    calc P * (b * d) * (b * S) = P * (b * d * b) * S := by ring
      _ = l.n := hcount
  small := hsmall
  steps := hsteps
  aw := aw
  short := haw

/-- Bundled aligned sites and phase block for one sum-node layout. -/
theorem sites_and_phaseBlock (hP : 0 < P) (hb : 0 < b) (hd : 0 < d) (hS : 0 < S)
    (hcount : P * (b * d * b) * S = l.n) (hsmall : b * d ≤ l.b)
    (hsteps : (b * d) ^ 2 ≤ l.steps)
    (aw : Fin b → Fin d → Fin d → Word)
    (haw : ∀ i j k, (aw i j k).length ≤ l.w) :
    ∃ sl sr : Site l, ∃ bl : Block l,
      sl.P = P ∧ sl.b = b ∧ sl.S = d * b * S ∧
      sr.P = P * b * d ∧ sr.b = b ∧ sr.S = S ∧
      bl.P = P ∧ bl.c = b ∧ bl.d = d ∧ bl.S = b * S :=
  ⟨leftSite hP hb hd hS hcount hsmall hsteps,
   rightSite hP hb hd hS hcount hsmall hsteps,
   phaseBlock hP hb hd hS hcount hsmall hsteps aw haw,
   rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Default identity site: all radices `1`, prefix `l.n`. -/
def idSite (hn : 0 < l.n) (hb : 1 ≤ l.b) (hs : 1 ≤ l.steps) (_hw : 1 ≤ l.w) :
    Site l where
  P := l.n
  b := 1
  S := 1
  hp := hn
  hb := Nat.one_pos
  hs := Nat.one_pos
  count := by simp
  small := hb
  steps := by simpa using hs

/-- Default identity block: all radices `1`, prefix `l.n`, empty phase words. -/
def idBlock (hn : 0 < l.n) (hb : 1 ≤ l.b) (hs : 1 ≤ l.steps) (_hw : 1 ≤ l.w) :
    Block l where
  P := l.n
  c := 1
  d := 1
  S := 1
  hp := hn
  hc := Nat.one_pos
  hd := Nat.one_pos
  hs := Nat.one_pos
  count := by simp
  small := by simpa using hb
  steps := by simpa using hs
  aw := fun _ _ _ => []
  short := fun _ _ _ => Nat.zero_le _

/-- The default identity site and block have prefix `l.n` and unit radices/suffix. -/
theorem idSite_idBlock_layout (hn : 0 < l.n) (hb : 1 ≤ l.b) (hs : 1 ≤ l.steps)
    (hw : 1 ≤ l.w) :
    (idSite hn hb hs hw).P = l.n ∧ (idSite hn hb hs hw).b = 1 ∧
      (idSite hn hb hs hw).S = 1 ∧
    (idBlock hn hb hs hw).P = l.n ∧ (idBlock hn hb hs hw).c = 1 ∧
      (idBlock hn hb hs hw).d = 1 ∧ (idBlock hn hb hs hw).S = 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

#print axioms leftSite
#print axioms rightSite
#print axioms phaseBlock
#print axioms sites_and_phaseBlock
#print axioms idSite
#print axioms idBlock
#print axioms idSite_idBlock_layout

end AdaptiveTape.NativeSite
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
