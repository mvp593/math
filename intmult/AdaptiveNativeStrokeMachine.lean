/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeStrokeMicro
import AdaptiveNativeStrokeLastKey
import AdaptiveNativeStrokePullKey
import AdaptiveNativeStrokePostFirst
import AdaptiveNativeStrokeFour

namespace AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff
open NativeLiveFrame NativeLiveFrame.Radices NativeStrideGather NativeFourier
open InterchangeFrameExec NativeAstraChart NativeAstraChart.Layout AstraPivot.Physical AstraTri
open NativeAstraChart.Slab NativeAstraChart.Slab.Wing NativeAstraChart.Slab.Wing.Group
open NativeAstraChart.Slab.Wing.Group.Slice ReadyMint StrokeMicro
noncomputable section
set_option maxHeartbeats 720000
set_option synthInstance.maxSize 512
variable {cutoff parameter : ℕ} (H : Ready cutoff parameter) (i : WidePacket cutoff)

abbrev Key := (Sign ⊕ Scalar) ⊕ (Scalar ⊕ Scalar)

abbrev Field := Scan (Mod (parameter := parameter) i) (k parameter i) (f (Jb H i)) (m (Jb H i))

def stepRow (x : Cell H i) (s : Field H i) := Slice.free H i (atom s) x

def key : Field H i → Key
  | .sign b a => .inl (.inl (sign H i b a))
  | .feed s a c => .inl (.inr (feed H i s a c))
  | .pull b j a c => .inr (.inl (pullKey H i b j a c))
  | .post false j a c => .inl (.inr (feed H i (.inr j) a c))
  | .post true j a c => .inr (.inr (lastKey H i j a c))

abbrev WithRow (A : WidePacket cutoff → Type) := Σ i, Cell H i × A i
abbrev Signs := WithRow H (fun i => Bool × Ax parameter i)
abbrev Feeds := WithRow H (fun i => Src H i × Ax parameter i × Value H i)
abbrev Pulls := WithRow H (fun i => Bool × Digit H i × Ax parameter i × Value H i)
abbrev Posts := WithRow H (fun i => Digit H i × Ax parameter i × Value H i)

/-- One fixed exponent for every opcode, chosen before the Ready clock.
A left post reads the first pair digit and hence shares the feed arm. -/
theorem machine : ∃ e, ∀ {cutoff parameter : ℕ} (H : Ready cutoff parameter),
    NativeAstraChart.Pass (fun u : WithRow H (Field H) => budget parameter e u.1)
      (fun u => (key H u.1 u.2.2,u.2.1.code)) (fun u => (stepRow H u.1 u.2.1 u.2.2).code) := by
  obtain ⟨d₁,h₁⟩ := signPass
  obtain ⟨d₂,h₂⟩ := feedPass
  obtain ⟨d₃,h₃⟩ := pullPass
  obtain ⟨d₄,h₄⟩ := lastPass
  let e := d₁+d₂+d₃+d₄
  refine ⟨e,?_⟩
  intro cutoff parameter H
  have a := (h₁ H (fun u : Signs H => u.1) (fun u => u.2.1) (fun u => u.2.2.1)
    (fun u => u.2.2.2)).promote (show d₁ ≤ e by unfold e; omega)
  have b := (h₂ H (fun u : Feeds H => u.1) (fun u => u.2.1) (fun u => u.2.2.1)
    (fun u => u.2.2.2.1) (fun u => u.2.2.2.2)).promote (show d₂ ≤ e by unfold e; omega)
  have c := (h₃ H (fun u : Pulls H => u.1) (fun u => u.2.1) (fun u => u.2.2.1)
    (fun u => u.2.2.2.1) (fun u => u.2.2.2.2.1) (fun u => u.2.2.2.2.2)).promote
    (show d₃ ≤ e by unfold e; omega)
  have d := (h₄ H (fun u : Posts H => u.1) (fun u => u.2.1) (fun u => u.2.2.1)
    (fun u => u.2.2.2.1) (fun u => u.2.2.2.2)).promote (show d₄ ≤ e by unfold e; omega)
  obtain ⟨cmd,C,hC⟩ := StrokeFour.dispatch_four a b c d
  refine ⟨cmd,C,?_⟩
  rintro ⟨i,x,s⟩
  cases s with
  | sign side ax => exact hC (.inl (.inl ⟨i,x,side,ax⟩))
  | feed src ax value => exact hC (.inl (.inr ⟨i,x,src,ax,value⟩))
  | pull side j ax value => exact hC (.inr (.inl ⟨i,x,side,j,ax,value⟩))
  | post side j ax value =>
    cases side with
    | true => exact hC (.inr (.inr ⟨i,x,j,ax,value⟩))
    | false =>
      have eq : stepRow H i x (.post false j ax value) =
          Slice.free H i (inject (.inr j) ax value) x :=
        StrokePostFirst.advance_gatePostLeft_eq_inject H i x j ax value
      dsimp only
      rw [eq]
      exact hC (.inl (.inr ⟨i,x,.inr j,ax,value⟩))

#print axioms machine
end
end AdaptiveTape.NativeSite.AstraMint.StrokeLocalKeys
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
