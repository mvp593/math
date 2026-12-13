/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeSlimABI

/-! Header-only thin mint (analogous to `AdaptiveNativeAstraChartMint`,
without marks): from the original packet header, a tally of the
fragment `frag`, and the binary control tally for
`D = cols * (thin * C)` (with `B.thin = B.R / B.m ^ 3`, `B.C = capacity B.m`),
produce `tally (small D)`, `tally (moved)` with
`small D = (born D).length - 1`, `moved = frag - small D`, and the
adjusted header of the thinned packet (`G` extended by `moved` binary
dimensions, `n` reduced by `moved`).  All maps are `Easy` (bounded). -/
namespace AdaptiveTape.NativeFourier.Batch
open OAI.Computability.IntegerMultiplication Code Bits Carry Strip Strip.Dims Adic
open OAI.Computability.NearSquareRoot Space InterchangeROMBinary AdaptivePacketSlice
open AdaptiveTape.NativeLiveFrame AdaptiveTape.NativeLiveFragment
noncomputable section
set_option maxHeartbeats 800000

variable (B : Batch) {n p : ℕ} [Fact p.Prime] (hn : B.N = n)
variable (g : Generated p B.m) (hp : 2 < p)

/-- The binary control depth for the thin slab. -/
abbrev controlD (cols : ℕ) : ℕ := cols * (B.thin * B.C)

/-- `small D`: exponent read off the binary control `born D`. -/
abbrev small (D : ℕ) := (born D).length - 1

/-- Unary truncated subtraction on tallies, as in ChartMint's `tallySub`. -/
def tSub (z : Tally × Tally) : Tally := z.1.drop z.2.length

theorem tSub_tally (a b : ℕ) : tSub (tally a, tally b) = tally (a - b) := by
  apply List.ext_getElem
  · simp [tSub, tally]
  · intro k hk1 hk2
    simp [tSub, tally]

theorem tSub_easy : Easy tSub := by
  have h : Easy (fun z : Tally × Tally => (z.1 : Tally).drop (z.2).length) :=
    (easy_cut (show Easy (fun z : Tally × Tally => (z.2, z.1)) by fun_prop)).sndCompose
  exact h

/-- Read the exponent off a tally: `tally k ↦ tally ((born k).length - 1)`. -/
def exponent (z : Tally) := tSub (ruler (born z.length), tally 1)

theorem exponent_easy : Easy exponent :=
  ((Easy.ruler easy_chart).pair (Easy.const (tally 1))).compose tSub_easy

theorem exponent_tally (k : ℕ) : exponent (tally k) = tally ((born k).length - 1) := by
  have hr (l : Word) : ruler l = tally l.length := (recover_tally _).symm.trans (by simp)
  rw [exponent, tally_length, hr, tSub_tally]

/-- The adjusted (thinned) header value: shrink the first tally by the
moved count and extend the gap shape by that many binary entries. -/
def resizeHeader (z : (Tally × List Tally × List Tally × List Tally) × Tally) :
    Tally × List Tally × List Tally × List Tally :=
  (tSub (z.1.1, z.2), z.1.2.1, z.1.2.2.1 ++ z.2.map (fun _ => tally 2), z.1.2.2.2)

theorem resizeHeader_easy : Easy resizeHeader := by
  have hs : Easy (fun z : (Tally × List Tally × List Tally × List Tally) × Tally =>
      tSub (z.1.1, z.2)) :=
    Easy.compose (by fun_prop) tSub_easy
  have hm : Easy (fun z : (Tally × List Tally × List Tally × List Tally) × Tally =>
      z.2.map (fun _ => tally 2)) :=
    Easy.snd.compose (Easy.const _).mapping
  unfold resizeHeader; fun_prop

/-- The thinned packet for an arbitrary source packet and moved count,
mirroring `ThinSlabGen.thin`. -/
def thinPacket (q : Packet) (mv : ℕ) : Packet where
  P := q.P
  G := q.G ++ field 2 mv
  B := q.B
  n := q.n - mv
  w := q.w
  admissible := by
    intro d hd
    simp only [List.mem_append] at hd
    rcases hd with (hd | hd | hd) | hd
    · exact q.admissible d (by simp [hd])
    · exact q.admissible d (by simp [hd])
    · have he : ∀ k : ℕ, d ∈ field 2 k → d = 2 := by
        intro k; induction k with
        | zero => simp [field]
        | succ k ih => simp [field]; exact fun z => z.elim id ih
      rw [he _ hd]; exact ⟨le_rfl, Net.Shuttle.base_large.le⟩
    · exact q.admissible d (by simp [hd])
  bits := fun _ => List.replicate q.w false
  exactWidth := fun _ => List.length_replicate

theorem resizeHeader_eq (q : Packet) (mv : ℕ) :
    resizeHeader (headerVal q, tally mv) = headerVal (thinPacket q mv) := by
  simp only [resizeHeader, headerVal, tSub_tally, thinPacket]
  have hg : shape (q.G ++ field 2 mv) =
      shape q.G ++ (tally mv).map (fun _ => tally 2) := by
    change List.map tally (_ ++ _) = _
    rw [List.map_append]
    exact congrArg (shape q.G ++ ·) (InterchangeROMAddress.shape_field 2 mv).symm
  exact congrArg (fun z => (tally (q.n - mv), shape q.P, z, shape q.B)) hg.symm

/-- Header mint: input `(original header, tally frag, tally D)`,
output `(adjusted header, tally (small D), tally (frag - small D))`. -/
def mint (z : (Tally × List Tally × List Tally × List Tally) × Tally × Tally) :
    (Tally × List Tally × List Tally × List Tally) × Tally × Tally :=
  let sm := exponent z.2.2
  let mv := tSub (z.2.1, sm)
  (resizeHeader (z.1, mv), sm, mv)

theorem mint_easy : Easy mint := by
  have hsm : Easy (fun z : (Tally × List Tally × List Tally × List Tally) × Tally × Tally =>
      exponent z.2.2) :=
    (by fun_prop : Easy (fun z : (Tally × List Tally × List Tally × List Tally) × Tally × Tally => z.2.2)).compose exponent_easy
  have hmv : Easy (fun z : (Tally × List Tally × List Tally × List Tally) × Tally × Tally =>
      tSub (z.2.1, exponent z.2.2)) :=
    Easy.compose ((by fun_prop : Easy (fun z : (Tally × List Tally × List Tally × List Tally) ×
      Tally × Tally => z.2.1)).pair hsm) tSub_easy
  have hadj : Easy (fun z : (Tally × List Tally × List Tally × List Tally) × Tally × Tally =>
      resizeHeader (z.1, tSub (z.2.1, exponent z.2.2))) :=
    Easy.compose ((by fun_prop : Easy (fun z : (Tally × List Tally × List Tally × List Tally) ×
      Tally × Tally => z.1)).pair hmv) resizeHeader_easy
  exact hadj.pair (hsm.pair hmv)

/-- The mint on concrete controls: for `D = cols * (B.thin * B.C)` it
returns the thinned packet's header together with `tally (small D)`
and `tally (moved)`, `moved = frag - small D`. -/
theorem mint_eq (q : Packet) (cols frag : ℕ) :
    mint (headerVal q, tally frag, tally (controlD B cols)) =
      (headerVal (thinPacket q (frag - small (controlD B cols))),
        tally (small (controlD B cols)), tally (frag - small (controlD B cols))) := by
  show mint (headerVal q, tally frag, tally (controlD B cols)) = _
  unfold mint
  dsimp only
  rw [exponent_tally, tSub_tally, resizeHeader_eq]

#print axioms mint_eq
#print axioms mint_easy
end
end AdaptiveTape.NativeFourier.Batch
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
