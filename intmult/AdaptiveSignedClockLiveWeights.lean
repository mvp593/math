/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockStreamBudget

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

set_option maxHeartbeats 800000

abbrev MulInput := Tally × Signed × Signed

def mulWeight (p : MulInput) : Signed :=
  (xor p.2.1.1 p.2.2.1, longShortWordMul (p.1, p.2.1.2, p.2.2.2))

def mulTime (p : MulInput) : ℕ :=
  size p + size (xor p.2.1.1 p.2.2.1) + 8 * (size (p.1, p.2.1.2, p.2.2.2) + 1) * (p.2.2.2.length + 1)

def mulPeak (p : MulInput) : ℕ :=
  max (2 * size p) (8 * (size (p.1, p.2.1.2, p.2.2.2) + 1) + size (xor p.2.1.1 p.2.2.1))

theorem mulWeight_bounded : BoundedTask mulTime mulPeak send (fun p => send (mulWeight p)) := by
  let args (p : MulInput) : LongShortInput := (p.1, p.2.1.2, p.2.2.2)
  let sign (p : MulInput) := xor p.2.1.1 p.2.2.1
  have se : Easy sign := by
    exact ((show Easy (fun p : MulInput => (p.2.1.1, p.2.2.1)) by fun_prop)).compose
      (Easy.finite (fun p : Bool × Bool => xor p.1 p.2))
  have ae : Easy args := by unfold args; fun_prop
  have prod := (longShortWordMul_bounded.on args).right (fun p => send (sign p))
  exact ((BoundedTask.of_time (se.pair ae)).compose prod).conform
    (fun p => by simp only [mulTime, args, sign, show ∀ b : Bool, (send b).count = size b from fun _ => rfl]; omega) (fun p => by simp only [mulPeak, two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)

theorem mulWeight_value (p : MulInput)
    (h : value p.2.1.2 * value p.2.2.2 < 2 ^ p.1.length) :
    signedMagnitudeValue (mulWeight p) = signedMagnitudeValue p.2.1 * signedMagnitudeValue p.2.2 := by
  obtain ⟨w, ⟨s, u⟩, t, v⟩ := p
  have low := (longShortWordMul_low (w, u, v)).2
  change value u * value v < 2 ^ w.length at h
  simp only [Nat.mod_eq_of_lt h] at low
  cases s <;> cases t <;> simp [mulWeight, signedMagnitudeValue, low, Nat.cast_mul]

/-- The exponent is encoded in unary. The repeated phase multiplier is
parked once in the state, not included in each exponent descriptor. -/
abbrev PowerInput := Tally × Tally × Signed × Signed
abbrev PowerState := Tally × Signed × Signed

def powerArgs (p : Unit × PowerState) : MulInput := (p.2.1, p.2.2.2, p.2.2.1)

def powerStep (_ : Unit) (s : PowerState) : PowerState := (s.1, s.2.1, mulWeight (powerArgs ((), s)))

def power (p : PowerInput) : Signed := (runStages powerStep p.1 p.2).2.2

def stepTime (s : PowerState) := size ((), s) + mulTime (powerArgs ((), s)) +
  size (mulWeight (powerArgs ((), s)), (s.1, s.2.1))

def stepPeak (s : PowerState) := max (2 * size ((), s))
  (max (mulPeak (powerArgs ((), s)) + size (s.1, s.2.1))
    (2 * size (mulWeight (powerArgs ((), s)), (s.1, s.2.1))))

theorem powerStep_bounded : BoundedTask (fun p : Unit × PowerState => stepTime p.2)
    (fun p => stepPeak p.2) send (fun p => send (powerStep p.1 p.2)) := by
  have prep : Easy (fun p : Unit × PowerState => (powerArgs p, (p.2.1, p.2.2.1))) := by
    unfold powerArgs; fun_prop
  have finish : Easy (fun p : Signed × (Tally × Signed) => (p.2.1, p.2.2, p.1)) := by fun_prop
  have go := (mulWeight_bounded.on powerArgs).left (fun p : Unit × PowerState => send (p.2.1, p.2.2.1))
  exact (((BoundedTask.of_time prep).compose go).compose ((BoundedTask.of_time finish).on
    (fun p => (mulWeight (powerArgs p), (p.2.1, p.2.2.1))))).conform
      (fun _ => rfl) (fun p => by simp only [stepPeak, two_mul, ← max_assoc]; rfl)
      (fun _ => rfl) (fun _ => rfl)

def PowFits (s : PowerState) := value s.2.2.2 * value s.2.1.2 < 2 ^ s.1.length

theorem power_value (p : PowerInput) (h : ValidStages (fun _ => PowFits) powerStep p.1 p.2) :
    signedMagnitudeValue (power p) = signedMagnitudeValue p.2.2.2 * signedMagnitudeValue p.2.2.1 ^ p.1.length := by
  obtain ⟨ds, s⟩ := p
  induction ds generalizing s with
  | nil => simp [power, runStages]
  | cons d ds ih =>
    obtain ⟨h₁, h₂⟩ := h
    change signedMagnitudeValue (power (ds, powerStep d s)) = _
    have hr := ih (powerStep d s) h₂
    rw [hr]
    have hm := mulWeight_value (powerArgs ((), s)) h₁
    simp only [powerStep, powerArgs] at hm ⊢
    rw [hm, List.length_cons, pow_succ]
    ring

/-- Peak of the local calls and carried states, including the final state. -/
def stagePeak {D A : Type*} [Codec A] (step : D → A → A) (localPeak : D → A → ℕ) :
    List D → A → ℕ
  | [], s => size s
  | d :: ds, s => max (size s) (max (localPeak d s) (stagePeak step localPeak ds (step d s)))

theorem stageBudget_stagePeak {D A : Type*} [Codec D] [Codec A]
    (step : D → A → A) (cost : D → A → ℕ) (ds : List D) (s : A) (cap : ℕ)
    (h : stagePeak step cost ds s ≤ cap) : StageBudget cost cap step ds s := by
  induction ds generalizing s with
  | nil => exact h
  | cons d ds ih =>
    simp only [stagePeak, max_le_iff] at h
    exact ⟨h.1, by omega, ih _ h.2.2⟩

def powTimeCap (p : PowerInput) := stagePeak powerStep (fun _ => stepTime) p.1 p.2
def powSpaceCap (p : PowerInput) := stagePeak powerStep (fun _ => stepPeak) p.1 p.2

def powTime (p : PowerInput) := (powTimeCap p + 1) * p.1.length + size p.1 + size (runStages powerStep p.1 p.2)
def powSpace (p : PowerInput) := max (powSpaceCap p + size p.1) (2 * size (runStages powerStep p.1 p.2))

theorem power_bounded : BoundedTask powTime powSpace send (fun p => send (power p)) := by
  have one := powerStep_bounded.on (fun p : {p : Unit × Unit × PowerState // True} => p.val.2)
  have loop := runStages_bounded_separate (fun (_ _ : Unit) (_ : PowerState) => True)
    powerStep (fun _ _ => stepTime) (fun _ _ => stepPeak) one
  have valid (ds : List Unit) (s : PowerState) : ValidStages (fun _ _ => True) powerStep ds s := by
    induction ds generalizing s with
    | nil => trivial
    | cons d ds ih => exact ⟨trivial, ih _⟩
  have go := loop.on (fun p : PowerInput => ⟨((), powTimeCap p, powSpaceCap p, p.1, p.2),
    valid p.1 p.2, stageBudget_stagePeak _ _ _ _ _ le_rfl, stageBudget_stagePeak _ _ _ _ _ le_rfl⟩)
  have finish : Easy (fun p : PowerState => p.2.2) := by fun_prop
  exact (go.compose ((BoundedTask.of_time finish).on (fun p : PowerInput => runStages powerStep p.1 p.2))).conform
    (fun _ => rfl) (fun p => by simp only [powSpace, two_mul]; rfl) (fun _ => rfl) (fun _ => rfl)

/-- A destination's raw controls before any effective coefficient exists.
The last four signed fields are the two scalar/edge pairs; the phase base
and exponent are separate, and are consumed only by the right coefficient. -/
abbrev RawHeader := Tally × Tally × Tally × Signed × Signed × Signed × Signed × Signed

def leftArgs (p : RawHeader) : MulInput := (p.2.1, p.2.2.2.1, p.2.2.2.2.1)
def rightArgs (p : RawHeader) : MulInput := (p.2.1, p.2.2.2.2.2.1, p.2.2.2.2.2.2.1)
def phaseArgs (p : RawHeader) (z : Signed) : PowerInput := (p.2.2.1, p.2.1, p.2.2.2.2.2.2.2, z)

def genPrepare (p : RawHeader) := (leftArgs p, p)
def genMiddle (p : Signed × RawHeader) := (rightArgs p.2, p)
def genFinish (p : Signed × Signed × RawHeader) := (phaseArgs p.2.2 p.1, (p.2.2.1, p.2.1))

def generate (p : RawHeader) : Header := (p.1, mulWeight (leftArgs p), power (phaseArgs p (mulWeight (rightArgs p))))

def genTime (p : RawHeader) :=
  let l := mulWeight (leftArgs p)
  let r := mulWeight (rightArgs p)
  size p + mulTime (leftArgs p) + size (l, p) + mulTime (rightArgs p) +
    size (r, l, p) + powTime (phaseArgs p r) + size (power (phaseArgs p r), (p.1, l))

def genPeak (p : RawHeader) :=
  let l := mulWeight (leftArgs p)
  let r := mulWeight (rightArgs p)
  max (2 * size p) (max (mulPeak (leftArgs p) + size p)
    (max (2 * size (l, p)) (max (mulPeak (rightArgs p) + size (l, p))
      (max (2 * size (r, l, p)) (max (powSpace (phaseArgs p r) + size (p.1, l))
        (2 * size (power (phaseArgs p r), (p.1, l))))))))

theorem generate_bounded : BoundedTask genTime genPeak send (fun p => send (generate p)) := by
  have a : Easy genPrepare := by unfold genPrepare leftArgs; fun_prop
  have b : Easy genMiddle := by unfold genMiddle rightArgs; fun_prop
  have c : Easy genFinish := by unfold genFinish phaseArgs; fun_prop
  have d : Easy (fun p : Signed × (Tally × Signed) => (p.2.1, p.2.2, p.1)) := by fun_prop
  let l (p : RawHeader) := mulWeight (leftArgs p)
  let r (p : RawHeader) := mulWeight (rightArgs p)
  have first := (BoundedTask.of_time a).compose ((mulWeight_bounded.on leftArgs).left send)
  have second := ((BoundedTask.of_time b).on (fun p => (l p, p))).compose
    ((mulWeight_bounded.on rightArgs).left (fun p => send (l p, p)))
  have third := ((BoundedTask.of_time c).on (fun p => (r p, l p, p))).compose
    ((power_bounded.on (fun p => phaseArgs p (r p))).left (fun p => send (p.1, l p)))
  have last := (BoundedTask.of_time d).on (fun p => (power (phaseArgs p (r p)), (p.1, l p)))
  exact (((first.compose second).compose third).compose last).conform
    (fun p => by simp only [genTime, l, r, Nat.add_assoc])
    (fun p => by simp only [genPeak, l, r, two_mul, max_assoc]; rfl)
    (fun _ => rfl) (fun _ => rfl)

def MulFits (p : MulInput) := value p.2.1.2 * value p.2.2.2 < 2 ^ p.1.length

def GenFits (p : RawHeader) := MulFits (leftArgs p) ∧ MulFits (rightArgs p) ∧
  ValidStages (fun _ => PowFits) powerStep (phaseArgs p (mulWeight (rightArgs p))).1
    (phaseArgs p (mulWeight (rightArgs p))).2

theorem generate_value (p : RawHeader) (h : GenFits p) :
    signedMagnitudeValue (generate p).2.1 =
      signedMagnitudeValue (leftArgs p).2.1 * signedMagnitudeValue (leftArgs p).2.2 ∧
    signedMagnitudeValue (generate p).2.2 =
      signedMagnitudeValue (rightArgs p).2.1 * signedMagnitudeValue (rightArgs p).2.2 *
      signedMagnitudeValue p.2.2.2.2.2.2.2 ^ p.2.2.1.length := by
  refine ⟨mulWeight_value _ h.1, ?_⟩
  have ph := power_value _ h.2.2
  change signedMagnitudeValue (generate p).2.2 = _
  rw [show (generate p).2.2 = power (phaseArgs p (mulWeight (rightArgs p))) from rfl, ph]
  change signedMagnitudeValue (mulWeight (rightArgs p)) * _ = _
  rw [mulWeight_value _ h.2.1]
  rfl

#print axioms mulWeight_bounded
#print axioms mulWeight_value
#print axioms powerStep_bounded
#print axioms power_value
#print axioms stageBudget_stagePeak
#print axioms power_bounded
#print axioms generate_bounded
#print axioms generate_value

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
