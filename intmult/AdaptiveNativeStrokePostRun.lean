/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeFeed
import AdaptiveNativeStrokePostRight
import AdaptiveNativeAstraTriShift
import AdaptiveNativeAstraTriPerm

/-! Working `Fast` right scalar post, following `StrokeFeed`.

For a varying family of right-post records (all of
`p,k,f,m,G,S,N,R`, the index `j : Fin m`, the axis and the coefficient
vary; nothing is hardcoded), the gate is the canonical
`StrokePostRight.gateRight`: it changes only axis `a` of the right
reserve by `c * (pair j).2`.

No offsets are supplied.  The offset table is compiled by
`StrokeGrid.grid` from the four scalar fields
`tally copies`, `tally skip`, `tally (2^f)` and `tally c.val`
(`headRight * 2^f * strideRight = before` supplies the split), paired
with the bare bank, and then run by the Tri `paidShift` on that
compiled table.  `postRightPieces` identifies the shifted bank with
the whole-tape pullback by `gateRight` at the actual `loc` ordinals.
The scalar form takes only `(tally skip, tally c.val)` plus the bare
bank as input and derives `copies` by `Makes.div`. -/
namespace AdaptiveTape.NativeSite.AstraMint.StrokePostRun
open NativeSite.AstraMint
open AdaptiveTape.NativeSite.AstraTri
open AdaptiveTape.NativeSite.AstraMint.StrokePostRight
open AstraPivot AstraPivot.Digits NativeFourier.Axis NativeAstraChart
open AdaptiveTape.NativeFourier.Triangle
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
noncomputable section
set_option maxHeartbeats 800000
variable {A I X : Type} [Codec A] [Codec X]

/-- Right-post record: the Dose analogue for `gateRight`. -/
structure PostRight (A : Type) [Codec A] where
  p : ℕ
  k : ℕ
  f : ℕ
  m : ℕ
  G : ℕ
  S : ℕ
  N : ℕ
  R : ℕ
  h : Capacity p k f m G S = N
  live : 0 < N
  src : Fin m
  axis : AstraPivot.Axis p k
  coeff : ZMod (2 ^ f)
  x : Fin N → A
  size_le : ∀ j, size (x j) ≤ R

namespace PostRight
variable (i : PostRight A)

abbrev before := pre true i.axis i.f i.m i.G
abbrev afterCount := post true i.axis i.f i.m i.G i.S

theorem dim : i.before * 2 ^ i.f * i.afterCount = i.N := (shape ..).trans i.h

def controls := amountRight (f := i.f) (m := i.m) (G := i.G) i.src i.axis i.coeff

def gate : Gate i.p i.k (2 ^ i.f) i.m := gateRight i.src i.axis i.coeff

theorem gate_free : i.gate.calls = [] := gateRight_free _ _ _

theorem before_pos : 0 < i.before := by
  have h := i.live
  rw [← i.dim] at h
  exact Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_right h)

theorem after_pos : 0 < i.afterCount := by
  have h := i.live
  rw [← i.dim] at h
  exact Nat.pos_of_mul_pos_left h

end PostRight

/-- The tapped-digit stride inside the prefix ordinal. -/
def skip (i : PostRight A) := strideRight (f := i.f) i.src i.axis
/-- Head quotient `before / (2^f * skip) = headRight`. -/
def copies (i : PostRight A) := i.before / (2 ^ i.f * skip i)

private theorem split (i : PostRight A) (hG : 0 < i.G) :
    0 < copies i ∧ 0 < skip i ∧ copies i * 2 ^ i.f * skip i = i.before := by
  obtain ⟨hs, hh, he⟩ := strideRight_head (p := i.p) (k := i.k) (f := i.f)
    (m := i.m) (G := i.G) hG i.src i.axis
  have h : copies i = headRight (p := i.p) (k := i.k) (f := i.f) (m := i.m)
      (G := i.G) i.src := by
    show i.before / (2 ^ i.f * strideRight (f := i.f) i.src i.axis) = _
    rw [show i.before = pre true i.axis i.f i.m i.G from rfl, ← he, Nat.mul_assoc]
    exact Nat.mul_div_cancel _ (Nat.mul_pos (pow_pos (by norm_num) i.f) hs)
  rw [h]
  exact ⟨hh, hs, he⟩

/-- Cap facts for the grid: `(2^f)^4 ≤ N` (from `2 ≤ m`, `0 < G`) and
`before * 2^f ≤ N`, all from `dim`. -/
private theorem capFacts (i : PostRight A) (hm : 2 ≤ i.m) (hG : 0 < i.G) :
    (2 ^ i.f) ^ 4 ≤ i.N ∧ i.before * 2 ^ i.f ≤ i.N := by
  have hdim := i.dim
  have hn : 0 < 2 ^ i.f := pow_pos (by norm_num) _
  have hbefore_eq : i.before =
      radix i.p i.k i.f * middle i.f i.m i.G * front i.axis i.f := rfl
  have hrad : 0 < radix i.p i.k i.f := pow_pos (pow_pos (by norm_num) _) _
  have hfront : 0 < front i.axis i.f := pow_pos (pow_pos (by norm_num) _) _
  have hmid_ge : ((2 ^ i.f) ^ i.m) * ((2 ^ i.f) ^ i.m) ≤ middle i.f i.m i.G := by
    show ((2 ^ i.f) ^ i.m) * ((2 ^ i.f) ^ i.m) ≤
      ((2 ^ i.f) ^ i.m * i.G) * ((2 ^ i.f) ^ i.m)
    exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ hG) (le_refl _)
  have hfour_le_mid : (2 ^ i.f) ^ 4 ≤ middle i.f i.m i.G := by
    refine le_trans ?_ hmid_ge
    rw [← pow_add]
    exact Nat.pow_le_pow_right hn (by omega)
  have hbefore_ge : (2 ^ i.f) ^ 4 ≤ i.before := by
    rw [hbefore_eq]
    refine le_trans hfour_le_mid ?_
    exact le_trans (Nat.le_mul_of_pos_right _ hfront)
      (by rw [show radix i.p i.k i.f * middle i.f i.m i.G * front i.axis i.f
        = radix i.p i.k i.f * (middle i.f i.m i.G * front i.axis i.f) by ring]
          exact Nat.le_mul_of_pos_left _ hrad)
  have hbn : i.before * 2 ^ i.f ≤ i.N := by
    rw [← hdim]
    exact Nat.le_mul_of_pos_right _ i.after_pos
  exact ⟨le_trans hbefore_ge (le_trans (Nat.le_mul_of_pos_right _ hn) hbn), hbn⟩

private theorem table (i : PostRight A) : offsets i.controls =
    List.ofFn (fun u : Fin i.before =>
      tally ((i.coeff.val * ((u.val / skip i) % 2 ^ i.f)) % 2 ^ i.f)) := by
  unfold offsets
  apply congrArg List.ofFn
  funext u
  show tally (i.controls u).val = _
  rw [show i.controls u
      = i.coeff * (((u.val / skip i) % 2 ^ i.f : ℕ) : ZMod (2 ^ i.f)) from rfl,
    ZMod.val_mul, ZMod.val_natCast, Nat.mod_mod]

/-- The shifted bank on the compiled right-post offsets is exactly the
whole-tape pullback by `gateRight` (Tri `paidShift` + `postRightPieces`
+ `exact_list`). -/
theorem postWhole (d : I → PostRight A) :
    Fast (PostRight.R ∘ d) (PostRight.N ∘ d)
      (fun i => (bare (d i).before (2 ^ (d i).f) (d i).afterCount (d i).x,
        offsets (d i).controls))
      (fun i => List.ofFn ((d i).x ∘ pullback (d i).h (d i).gate)) := by
  haveI : ∀ i, NeZero (2 ^ (d i).f) := fun i => ⟨pow_ne_zero _ (by norm_num)⟩
  have hrun := paidShift (fun i => (d i).dim)
    (fun i => (d i).before_pos) (fun i => (d i).after_pos)
    (fun i => (d i).x) (fun i => (d i).size_le) (fun i => (d i).controls)
  refine hrun.eq (fun i => ?_)
  have hlen : (applyShift (d i).dim (d i).x (d i).controls).length = (d i).N :=
    (bank_length _).trans (d i).dim
  refine exact_list (d i).h (d i).gate (d i).x _ hlen (fun g s z => ?_)
  obtain ⟨u, zz, v, ha, hb⟩ :=
    postRightPieces (d i).h (d i).src (d i).axis (d i).coeff g s z
  exact applyShift_read (d i).dim _ _ _ _ u zz v ha hb

variable {x : I → X}

/-- `Fast` right scalar post from scalar tallies and the bare bank:
offsets are compiled by `StrokeGrid.grid`, never supplied. -/
theorem run (d : I → PostRight A) (hm : ∀ i, 2 ≤ (d i).m) (hg : ∀ i, 0 < (d i).G)
    (a : Fast (PostRight.R ∘ d) (PostRight.N ∘ d) x (fun i => tally (copies (d i))))
    (b : Fast (PostRight.R ∘ d) (PostRight.N ∘ d) x (fun i => tally (skip (d i))))
    (key : Fast (PostRight.R ∘ d) (PostRight.N ∘ d) x
      (fun i => (tally (2 ^ (d i).f), tally (d i).coeff.val)))
    (data : Fast (PostRight.R ∘ d) (PostRight.N ∘ d) x (fun i =>
      bare (d i).before (2 ^ (d i).f) (d i).afterCount (d i).x)) :
    Fast (PostRight.R ∘ d) (PostRight.N ∘ d) x
      (fun i => List.ofFn ((d i).x ∘ pullback (d i).h (d i).gate)) := by
  have hsmall : Cost (PostRight.R ∘ d) (PostRight.N ∘ d)
      (fun i => (2 ^ (d i).f) ^ 4) :=
    (Cost.vol _ _).mono (fun i => (capFacts (d i) (hm i) (hg i)).1)
  have h := StrokeGrid.grid (I := I) (R := PostRight.R ∘ d) (N := PostRight.N ∘ d)
    (A := fun i => copies (d i)) (B := fun i => skip (d i)) (n := fun i => 2 ^ (d i).f)
    (c := fun i => (d i).coeff.val) (L := fun i => (d i).before)
    (fun i => (split (d i) (hg i)).1) (fun i => (split (d i) (hg i)).2.1)
    (fun i => pow_pos (by norm_num) _) (fun i => (d i).coeff.val_lt)
    (fun i => (split (d i) (hg i)).2.2)
    (fun i => (capFacts (d i) (hm i) (hg i)).2) hsmall a b key
  exact (data.pair (h.eq (fun i => (table (d i)).symm))).thenDo (postWhole d)

/-- The only tape fields beyond the bare bank are the source stride
tally and the scalar coefficient tally. -/
def scalar (i : PostRight A) :=
  ((tally (skip i), tally i.coeff.val),
    bare i.before (2 ^ i.f) i.afterCount i.x)

private theorem bounds (i : PostRight A) :
    0 < i.G ∧ skip i ≤ i.N ∧ i.coeff.val ≤ i.N := by
  have h := i.live
  rw [← i.dim] at h
  have h1 := Nat.pos_of_mul_pos_right h
  have hp := Nat.pos_of_mul_pos_right h1
  have hs := Nat.pos_of_mul_pos_left h
  have hg : 0 < i.G := by
    by_contra! hn
    have hz : i.G = 0 := by omega
    simp [PostRight.before, pre, middle, hz] at hp
  have cap : i.before * 2 ^ i.f ≤ i.N := by
    rw [← i.dim]; exact Nat.le_mul_of_pos_right _ hs
  obtain ⟨hc, hsk, he⟩ := split i hg
  have hn : 0 < 2 ^ i.f := by positivity
  exact ⟨hg, (Nat.le_mul_of_pos_left _ (Nat.mul_pos hc hn)).trans
    (he.le.trans ((Nat.le_mul_of_pos_right _ hn).trans cap)),
    i.coeff.val_lt.le.trans ((Nat.le_mul_of_pos_left _ hp).trans cap)⟩

/-- Scalar-input form: `Fast` right post from
`((tally skip, tally coeff.val), bare …)` alone. -/
theorem scalarRun (d : I → PostRight A) (hm : ∀ i, 2 ≤ (d i).m) :
    Fast (PostRight.R ∘ d) (PostRight.N ∘ d) (scalar ∘ d)
      (fun i => List.ofFn ((d i).x ∘ pullback (d i).h (d i).gate)) := by
  have vol := Cost.vol (PostRight.R ∘ d) (PostRight.N ∘ d)
  have u := (vol.mono (fun i => (bounds (d i)).2.1)).unary
  have v := (vol.mono (fun i => (bounds (d i)).2.2)).unary
  have h : Fits (PostRight.R ∘ d) (PostRight.N ∘ d) (scalar ∘ d) :=
    (u.pair v).pair ((postWhole d).start.easy Easy.fst)
  have p : Makes (PostRight.R ∘ d) (PostRight.N ∘ d) (scalar ∘ d)
      (fun i => (d i).before) :=
    Fast.easy h Easy.snd.fstCompose
  have n : Makes (PostRight.R ∘ d) (PostRight.N ∘ d) (scalar ∘ d)
      (fun i => 2 ^ (d i).f) :=
    Fast.easy h Easy.snd.sndCompose.fstCompose
  have b : Makes (PostRight.R ∘ d) (PostRight.N ∘ d) (scalar ∘ d)
      (fun i => skip (d i)) :=
    Fast.easy h Easy.fst.fstCompose
  have q := Makes.div (Makes.div p n) b
  exact run d hm (fun i => (bounds (d i)).1)
    (q.eq fun i => congrArg tally (Nat.div_div_eq_div_mul _ _ _)) b
    (n.pair (Fast.easy h Easy.fst.sndCompose)) (Fast.easy h Easy.snd)

#print axioms PostRight.dim
#print axioms PostRight.gate_free
#print axioms postWhole
#print axioms run
#print axioms scalarRun
end
end AdaptiveTape.NativeSite.AstraMint.StrokePostRun
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
