/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintAtlas

/-! Shape of the exact `Compiler.one` controls. The prefix is recovered by
binary division of the full bank volume by the local radix times the suffix;
the pad spectator never needs its own enumeration. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open NativePairLoop NativePairLoop.Path Formula NativeLarge
noncomputable section
set_option maxHeartbeats 850000
set_option synthInstance.maxSize 512

structure Plan where
  p : ℕ
  prime : p.Prime
  f : Formula
  l : Limits
  D : Layout p f l
  g : ℕ
  large : f.grade ≤ g

instance (a : Plan) : Fact a.p.Prime := ⟨a.prime⟩

def ctrl (a : Plan) (t : Tok) : Control := (a.D.compiler.one t).val

def shell (l : Limits) (fs : List Factor) (b S : ℕ) : Control :=
  (fs,l.p,tally (l.n / (b*S)),tally b,tally S)

private theorem pre {l : Limits} (x : Site l) : l.n / (x.b * x.S) = x.P := by
  rw [← x.count,Nat.mul_assoc]; exact Nat.mul_div_cancel _ (Nat.mul_pos x.hb x.hs)

private theorem advanceEq {l : Limits} (x : Site l) (hw : 1 ≤ l.w) :
    (x.advance hw).val = shell l (clockWrapFactors (tally x.b)) x.b x.S := by
  rw [shell,pre]; rfl

private theorem maskEq {l : Limits} (x : Site l) (hw : 1 ≤ l.w) (lo hi : ℕ) :
    (x.mask hw lo hi).val = shell l (mintRangeFactors (tally x.b,tally lo,tally hi)) x.b x.S := by
  rw [shell,pre,mintRangeFactors_tally x.P x.hb x.hs hw]; rfl

private theorem phaseEq {l : Limits} (x : Block l) [NeZero x.c] :
    x.phase.val = shell l (mintMatrixFactors (tally (x.c*x.d),
      List.ofFn (fun j => List.ofFn (phaseOnlyWordMatrix x.aw j)))) (x.c*x.d) x.S := by
  have h : l.n / (x.c*x.d * x.S) = x.P := by
    rw [← x.count,Nat.mul_assoc]; exact Nat.mul_div_cancel _ (Nat.mul_pos (Nat.mul_pos x.hc x.hd) x.hs)
  rw [shell,h,mintMatrixFactors_eq_legalFactors
    (i := tileShape x.P x.c x.d x.S l.k l.w (Nat.mul_pos x.hc x.hd) x.hs)
    (phaseOnlyWordMatrix x.aw) (phaseOnlyWordMatrix_length_le x.aw x.short)]
  rfl

theorem coeffEq (a : Plan) (q : ℕ) (z : ℤ) :
    ctrl a (.coeff q z) = scalarControl a.l.n a.l.p
      (phrase (Nat.clog 2 a.p+1) (res a.p z)) := rfl

structure Address (a : Plan) (id : ℕ) where
  left : List (ℕ × ℕ)
  b : ℕ
  right : List (ℕ × ℕ)
  hit : splitAtId (tiles a.f) id = some (left,b,right)

theorem hasAddress (a : Plan) {id : ℕ} (h : id ∈ a.f.sumIds) : Nonempty (Address a id) := by
  cases e : splitAtId (tiles a.f) id with
  | none => exact ((splitAtId_eq_none_iff _ _).mp e (by rw [tiles_fst]; exact h)).elim
  | some z => exact ⟨⟨z.1,z.2.1,z.2.2,e⟩⟩

namespace Address
variable {a : Plan} {id : ℕ} (w : Address a id)

theorem split : tiles a.f = w.left ++ (id,w.b) :: w.right := (splitAtId_some_spec w.hit).1

theorem bound : 0 < w.b ∧ w.b ≤ a.g := by
  have h : (id,w.b) ∈ tiles a.f := by rw [w.split]; simp
  exact ⟨tiles_snd_pos a.D.valid h,(tiles_snd_le_grade a.D.valid h).trans a.large⟩

theorem small : ∀ t ∈ w.right, 0 < t.2 ∧ t.2 ≤ a.g := by
  intro t ht
  have h : t ∈ tiles a.f := by rw [w.split]; simp [ht]
  exact ⟨tiles_snd_pos a.D.valid h,(tiles_snd_le_grade a.D.valid h).trans a.large⟩

theorem atEq : a.D.atId id = a.D.buildAt w.split := by
  unfold Layout.atId
  split
  · rename_i h; rw [w.hit] at h; contradiction
  · rename_i u b v h
    have e := Option.some.inj (h.symm.trans w.hit)
    simp only [Prod.mk.injEq] at e; obtain ⟨rfl,rfl,rfl⟩ := e; rfl

def tail := span a.p w.right * a.D.post

def suffix (r : Bool) := if r then w.tail else phaseRadixAt a.p w.b * w.b * w.tail

theorem site (r : Bool) :
    (a.D.compiler.site id r).b = w.b ∧ (a.D.compiler.site id r).S = w.suffix r := by
  change ((a.D.atId id).1 r).b = _ ∧ ((a.D.atId id).1 r).S = _
  rw [w.atEq]; cases r <;> exact ⟨rfl,rfl⟩

theorem advance (r : Bool) : ctrl a (.advance id r) =
    shell a.l (clockWrapFactors (tally w.b)) w.b (w.suffix r) := by
  change ((a.D.compiler.site id r).advance a.D.compiler.hw).val = _
  rw [advanceEq,(w.site r).1,(w.site r).2]

theorem mask (r : Bool) (lo hi : ℕ) : ctrl a (.clockTest id r lo hi) =
    shell a.l (mintRangeFactors (tally w.b,tally lo,tally hi)) w.b (w.suffix r) := by
  change ((a.D.compiler.site id r).mask a.D.compiler.hw lo hi).val = _
  rw [maskEq,(w.site r).1,(w.site r).2]

theorem phase : ctrl a (.phase id) =
    shell a.l (mintMatrixFactors (tally (w.b * phaseRadixAt a.p w.b),(phaseRow a.prime w.bound.1).2))
      (w.b * phaseRadixAt a.p w.b) (w.b * w.tail) := by
  change (a.D.atId id).2.phase.val = _
  rw [w.atEq]
  let x := (a.D.buildAt w.split).2
  letI : NeZero x.c := ⟨x.hc.ne'⟩
  exact phaseEq x

#print axioms advance
#print axioms mask
#print axioms phase
end Address
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
