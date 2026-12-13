/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePathABI

namespace AdaptiveTape.NativePairLoop.Path
open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot Space
open NativeTileSizes
noncomputable section

/-- Every record of a full buffer costs at most `3 * B^d` where
`B = l.b + l.k + l.w + 2`, for `d ≥ 2`. -/
theorem record_size_le_pow {d : ℕ} (hd : 2 ≤ d) (l : Limits) {r : List Word}
    (hr : RecordBound l.k l.w r) :
    size r ≤ 3 * (l.b + l.k + l.w + 2) ^ d := by
  refine (record_size_le hr).trans (Nat.mul_le_mul_left 3 ?_)
  calc (l.k + l.w + 2) ^ 2 ≤ (l.k + l.w + 2) ^ d :=
        Nat.pow_le_pow_right (by omega) hd
    _ ≤ (l.b + l.k + l.w + 2) ^ d :=
        Nat.pow_le_pow_left (by omega) d

/-- A full buffer has `l.n` records each costing at most `3 * B^d`, hence
`size x ≤ 4 * (l.n + 1) * B^d ≤ 200 * price d l` for `d ≥ 2`. -/
theorem buffer_size_le {d : ℕ} (hd : 2 ≤ d) (l : Limits) {x : Buffer}
    (hx : Full l x) :
    size x ≤ 200 * price d l := by
  have h1 := size_list_le_length_add x
    (fun r hr => record_size_le_pow hd l (hx.bound r hr))
  have hlen : x.length = l.n := hx.len
  have hB : 1 ≤ (l.b + l.k + l.w + 2) ^ d :=
    Nat.one_le_pow d _ (by omega)
  have hprice : price d l = (l.steps + 1) ^ 2 * ((l.n + 1) * (l.b + l.k + l.w + 2) ^ d) := rfl
  calc size x ≤ x.length + 1 + x.length * (3 * (l.b + l.k + l.w + 2) ^ d) := h1
    _ ≤ (l.n + 1) * (l.b + l.k + l.w + 2) ^ d
        + (l.n + 1) * (3 * (l.b + l.k + l.w + 2) ^ d) := by
        rw [hlen]
        have e1 : l.n + 1 ≤ (l.n + 1) * (l.b + l.k + l.w + 2) ^ d := by
          calc l.n + 1 = (l.n + 1) * 1 := (mul_one _).symm
            _ ≤ (l.n + 1) * (l.b + l.k + l.w + 2) ^ d :=
                Nat.mul_le_mul_left _ hB
        have e2 : l.n * (3 * (l.b + l.k + l.w + 2) ^ d)
            ≤ (l.n + 1) * (3 * (l.b + l.k + l.w + 2) ^ d) := by
          exact Nat.mul_le_mul_right _ (by omega)
        omega
    _ = 4 * ((l.n + 1) * (l.b + l.k + l.w + 2) ^ d) := by ring
    _ ≤ 4 * price d l := by rw [hprice]; exact Nat.mul_le_mul_left 4 (Nat.le_mul_of_pos_left _ (by positivity))
    _ ≤ 200 * price d l := Nat.mul_le_mul_right _ (by norm_num)

/-- The fake full buffer of `l.n` empty records of length `l.k`. -/
def fakeBuffer (l : Limits) : Buffer :=
  List.replicate l.n (List.replicate l.k [])

theorem fakeBuffer_full (l : Limits) : Full l (fakeBuffer l) := by
  refine ⟨by simp [fakeBuffer], ?_, ?_⟩
  · intro r hr
    simp only [fakeBuffer, List.mem_replicate] at hr
    obtain ⟨-, rfl⟩ := hr
    exact ⟨by simp, by simp⟩
  · intro r hr
    simp only [fakeBuffer, List.mem_replicate] at hr
    obtain ⟨-, rfl⟩ := hr
    simp

/-- The flat action attached to a request has meter at most
`(l.n + 1) * B^d`: its dimension product equals `l.n` by `Legal.count`,
and its `b`-dimension is at most `l.b` by `Legal.small`. -/
theorem action_meter_le {d : ℕ} (q : Request) :
    meter d (action q).i ≤ (q.val.1.n + 1) * (q.val.1.b + q.val.1.k + q.val.1.w + 2) ^ d := by
  have hmeq : meter d (action q).i
      = (q.val.2.1.2.2.1.length * q.val.2.1.2.2.2.1.length * q.val.2.1.2.2.2.2.length + 1)
        * (q.val.2.1.2.2.2.1.length + q.val.1.k + q.val.1.w + 2) ^ d := rfl
  rw [hmeq, q.property.1.count]
  exact Nat.mul_le_mul (by omega)
    (Nat.pow_le_pow_left (by have h1 := q.property.1.small; omega) d)

/-- The flat action's price is at most the path price: the factor count is
at most `l.steps` by `Legal.short`, and the meter bound is above. -/
theorem action_price_le {d : ℕ} (q : Request) :
    (action q).price d ≤ price d q.val.1 := by
  have hpeq : (action q).price d
      = (q.val.2.1.1.length + 1) ^ 2 * meter d (action q).i := rfl
  rw [hpeq]
  show (q.val.2.1.1.length + 1) ^ 2 * meter d (action q).i
    ≤ (q.val.1.steps + 1) ^ 2 * ((q.val.1.n + 1) * (q.val.1.b + q.val.1.k + q.val.1.w + 2) ^ d)
  exact Nat.mul_le_mul
    (Nat.pow_le_pow_left (by have h1 := q.property.1.short; omega) 2) (action_meter_le q)

/-- A legal control costs at most `200 * price d l` for `d ≥ 2`: attach the
fake full buffer, apply `Action.wire_size_le` to the resulting path action,
and bound its meter and price by the path price. -/
theorem control_size_le {d : ℕ} (hd : 2 ≤ d) (q : Request) :
    size q.val.2.1 ≤ 200 * price d q.val.1 := by
  have hfake : Full q.val.1 (fakeBuffer q.val.1) := fakeBuffer_full q.val.1
  let q' : Request := ⟨(q.val.1, q.val.2.1, fakeBuffer q.val.1), q.property.1, hfake⟩
  have hwire := (action q').wire_size_le hd
  have hAP : (action q').price d ≤ price d q.val.1 := action_price_le q'
  have hcc : size (compactControls (action q')) ≤ size (action q').wire := by
    simp only [Action.wire, Action.stock, compactControls, size_prod]
    omega
  rw [control_eq] at hcc
  calc size q.val.2.1 ≤ size (action q').wire := hcc
    _ ≤ 150 * (action q').price d := hwire
    _ ≤ 150 * price d q.val.1 := Nat.mul_le_mul_left 150 hAP
    _ ≤ 200 * price d q.val.1 := Nat.mul_le_mul_right _ (by norm_num)

/-- Reassociating the request's `(controls, buffer)` pair gives exactly the
flat action's wire. -/
theorem reassoc_eq_wire (q : Request) :
    reassocPair q.val.2 = (action q).wire := by
  have hpair : q.val.2 = (compactControls (action q), (action q).src) :=
    Prod.ext (control_eq q).symm rfl
  rw [hpair]
  simp only [reassocPair, compactControls, Action.wire, Action.stock]

/-- One path tick, from `send q.val.2` to `send (tick q.val.2)`, is a
uniform `BoundedTask` on both clocks under the path price `price d`
for some `d ≥ 2`. Construction: the `Easy` reassociation
`(controls, buffer) ↦ wire` followed by `Action.actionTask`, reclocked
from the sum of the reassociation size and the action price to the
path price, which dominates both by the lemmas above. -/
theorem tick_bounded :
    ∃ d : ℕ, 2 ≤ d ∧ BoundedTask (fun q : Request => price d q.val.1)
      (fun q : Request => price d q.val.1)
      (fun q : Request => send q.val.2) (fun q : Request => send (tick q.val.2)) := by
  obtain ⟨d, hd, hact⟩ := Action.actionTask
  -- Step 1: `Easy` reassociation of `(controls, buffer)` to the wire.
  have step1 : BoundedTask (fun q : Request => size q.val.2)
      (fun q : Request => size q.val.2 + size q.val.2)
      (fun q : Request => send q.val.2)
      (fun q : Request => send (reassocPair q.val.2)) :=
    (BoundedTask.of_time
      (AdaptiveTape.NativePairLoop.reassocPair_easy.on (fun q : Request => q.val.2))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- Step 2: the flat action task, conformed to tick output.
  have step2 : BoundedTask (fun q : Request => (action q).price d)
      (fun q : Request => (action q).price d)
      (fun q : Request => send (reassocPair q.val.2))
      (fun q : Request => send (tick q.val.2)) :=
    (hact.on action).conform (fun _ => rfl) (fun _ => rfl)
      (fun q => by rw [reassoc_eq_wire q])
      (fun q => by rw [tick_eq q])
  refine ⟨d, hd, ((step1.compose step2).bound 1000 1000) (fun q => ?_) (fun q => ?_)⟩
  · have hAP := action_price_le (d := d) q
    have hctrl := control_size_le hd q
    have hbuf := buffer_size_le hd q.val.1 q.property.2
    have hsize2 : size q.val.2 = size q.val.2.1 + size q.val.2.2 + 1 := size_prod _
    have hpos : 0 < price d q.val.1 := by unfold price; positivity
    omega
  · have hAP := action_price_le (d := d) q
    have hctrl := control_size_le hd q
    have hbuf := buffer_size_le hd q.val.1 q.property.2
    have hsize2 : size q.val.2 = size q.val.2.1 + size q.val.2.2 + 1 := size_prod _
    have hpos : 0 < price d q.val.1 := by unfold price; positivity
    omega

#print axioms tick_bounded
end
end AdaptiveTape.NativePairLoop.Path
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
