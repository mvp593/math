/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintControl

namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot.PhysicalWalsh
open NativePairLoop NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 900000
set_option synthInstance.maxSize 512

private theorem tag0 {p : ℕ} {t : Tok} (h : (op p 0 t).1.length = 0) :
    ∃ q z, t = .coeff q z := by cases t <;> simp_all [op]
private theorem tag1 {p : ℕ} {t : Tok} (h : (op p 0 t).1.length = 1) :
    ∃ id r lo hi, t = .clockTest id r lo hi := by cases t <;> simp_all [op]
private theorem tag2 {p : ℕ} {t : Tok} (h : (op p 0 t).1.length = 2) :
    ∃ id, t = .phase id := by cases t <;> simp_all [op]
private theorem tag3 {p : ℕ} {t : Tok} (h₀ : (op p 0 t).1.length ≠ 0)
    (h₁ : (op p 0 t).1.length ≠ 1) (h₂ : (op p 0 t).1.length ≠ 2) :
    ∃ id r, t = .advance id r := by cases t <;> simp_all [op]

variable {I : Type} {r : Regime I} {a : I → Plan}

theorem Source.control (h : Source r a) {t : I → Tok} (ht : r.Has (fun i => op (a i).p 0 (t i)))
    (live : ∀ i id, tokId (t i) = some id → id ∈ (a i).f.sumIds) :
    Mint r (fun i => ctrl (a i) (t i)) := by
  have tag := hlen (fpart ht)
  refine mintTest (eqNum tag (Realizes.fix 0)) ?_ ?_
  · intro J s u z H
    choose q w E using fun k => tag0 (H k)
    have x := z.has ht
    simp_rw [E] at x ⊢
    exact (h.lift z).coeff (toNum (spart (spart (spart (spart x)))))
  intro J s u z h₀
  refine mintTest (eqNum (z.num tag) (Realizes.fix 1)) ?_ ?_
  · intro K v w y H
    choose id b lo hi E using fun k => tag1 (H k)
    have x := (z.comp y).has ht
    simp only [E,op,zero_add] at x ⊢
    exact (h.lift (z.comp y)).mask (toNum (fpart (spart (spart x))))
      (fun k => live _ _ (by rw [E]; rfl)) (fpart (spart x))
      (toNum (fpart (spart (spart (spart x))))) (toNum (spart (spart (spart (spart x)))))
  intro K v w y h₁
  refine mintTest (eqNum ((z.comp y).num tag) (Realizes.fix 2)) ?_ ?_
  · intro L r' b e H
    choose id E using fun k => tag2 (H k)
    have x := ((z.comp y).comp e).has ht
    simp only [E,op,zero_add] at x ⊢
    exact (h.lift ((z.comp y).comp e)).phase (toNum (fpart (spart (spart x))))
      (fun k => live _ _ (by rw [E]; rfl))
  intro L r' b e h₂
  choose id d E using fun k => tag3 (h₀ (w (b k))) (h₁ (b k)) (h₂ k)
  have x := ((z.comp y).comp e).has ht
  simp only [E,op,zero_add] at x ⊢
  exact (h.lift ((z.comp y).comp e)).advance (toNum (fpart (spart (spart x))))
    (fun k => live _ _ (by rw [E]; rfl)) (fpart (spart x))

def controls (a : Plan) (s q : ℕ) := (a.f.paths s q).map (fun l => l.map (ctrl a))

theorem Source.stream (h : Source r a) {s q : I → ℕ}
    (hpaths : r.Has (fun i => ((a i).f.paths (s i) (q i)).map
      (fun l => l.map (op (a i).p 0)))) :
    Mint r (fun i => controls (a i) (s i) (q i)) := by
  refine mintMap hpaths (fun i l => l.map (ctrl (a i))) ?_
  intro J v u z path mem hpath
  refine mintMap hpath (fun k => ctrl (a (u k))) ?_
  intro K w b e t ht htok
  exact (h.lift (z.comp e)).control htok (fun k _ id => clockId_mem_paths_sumIds (mem _) (ht k) id)

theorem controls_raw (a : Plan) (s q : ℕ) (x : Buffer) (hx : Full a.l x) :
    controls a s q = (a.D.compiler.family a.f s q x hx).toProgram.raw := by
  rw [controls,Program.raw,(family_toProgram_paths a.D.compiler a.f s q x hx).2.1]
  change _ = ((a.f.paths s q).map (fun path => path.map a.D.compiler.one)).map (fun p => p.map Subtype.val)
  rw [List.map_map]
  apply List.map_congr_left
  intro l _; rw [Function.comp_apply,List.map_map]; rfl

/-- This emits `(raw,p)`, before attaching the live buffer. -/
theorem mintProgram (h : Source r a) {s q : I → ℕ} (hs : Realizes r s)
    (hv : r.Has (fun i => view (a i).p (q i) 0 (a i).f)) :
    Mint r (fun i => (controls (a i) (s i) (q i),(a i).l.p)) :=
  (h.stream (pathTape hv hs)).pair (Mint.of_has h.modulus)

#print axioms mintProgram
#print axioms controls_raw
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
