/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
/-
Copyright (c) 2026 Max Petersen (@mvp593). Released under Apache 2.0 license. -/
import AdaptiveNativeFieldScan
import ChartBatch

set_option autoImplicit false
set_option maxHeartbeats 1600000

/-!
# Tile broadcast: one prefix broadcast, map an `Easy` tile kernel, flatten twice

Reusable linear-cost `BoundedTask` for broadcasting a fixed prefix
`(tally h1, tally h2)` to every tile of a finite tile stream and applying
an `Easy` tile function `f` tilewise, then flattening twice:

  `send ((tally h1, tally h2), tiles)`
  → `send ((tiles.map (fun tile => f ((tally h1, tally h2), tile))).flatten.flatten)`

Actual tape stages (as in `uniformBank_computes`):

1. `Cartesian.broadcastLeft`: prefix copied once per tile, charged
   `(len + 1) * size prefix + size tiles`;
2. `Computes.mapping` of `f`: charged broadcast size + summed per-row
   `size` clocks;
3. two `Easy.flatten` passes: charged by serialized size of mapped bank.

Repricing: `Cartesian.size_pair_row` (exact broadcast size),
`Easy.length f` (per-tile output, constant fixed before `h1,h2,tiles`),
flattening never increases `costSum size`.  Final budget
`C * (size tiles + (len+1) * size (tally h1, tally h2) + 1)`, both time/space.
-/

namespace AdaptiveTape.NativeTileBroadcast

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

noncomputable section

abbrev Tile := List (List (List Word))
abbrev TilePrefix := Tally × Tally
abbrev TileBank := TilePrefix × List Tile

theorem size_tilePrefix (h1 h2 : ℕ) :
    size ((tally h1, tally h2) : TilePrefix) = 2 * (h1 + h2) + 3 := by
  rw [size_prod, size_tally, size_tally, tally_length, tally_length]
  omega

theorem costSum_size_flatten_le {X : Type*} [Codec X] (rows : List (List X)) :
    costSum size rows.flatten ≤ size rows := by
  induction rows with
  | nil => simp
  | cons r rows ih =>
    rw [List.flatten_cons]
    have hadd := size_append_right r rows.flatten
    have hcs : costSum size (r ++ rows.flatten)
        = costSum size r + costSum size rows.flatten := by
      simp only [costSum, List.map_append, List.sum_append]
    have hr := costSum_le_length_size r
    have hf := costSum_le_length_size rows.flatten
    have hrows := costSum_le_length_size rows
    simp only [size_cons] at hrows hf ⊢
    omega

theorem tileOut_easy : Easy (fun rows : List Tile => rows.flatten.flatten) := by
  have h1 : Easy (fun rows : List Tile => rows.flatten) := by fun_prop
  exact h1.compose Easy.flatten

/-- Summed `f`-output sizes over tiles at one prefix. -/
theorem costSum_f_le {f : TilePrefix × Tile → Tile} {C0 : ℕ}
    (hC0 : ∀ x, size (f x) ≤ C0 * size x) (pre : TilePrefix) (tiles : List Tile) :
    costSum size (tiles.map (fun tile => f (pre, tile)))
      ≤ C0 * (size tiles + (tiles.length + 1) * size pre + tiles.length) := by
  have h1 : ∀ tile ∈ tiles, size (f (pre, tile)) ≤ C0 * (size pre + size tile + 1) := by
    intro tile _
    have hh := hC0 (pre, tile)
    rw [size_prod] at hh
    exact hh
  have hcs : costSum size (tiles.map (fun tile => f (pre, tile)))
      = costSum (fun tile => size (f (pre, tile))) tiles := by
    simp [costSum, List.map_map, Function.comp_def]
  rw [hcs]
  refine (costSum_le h1).trans ?_
  have heqgen : ∀ (l : List Tile), costSum (fun tile => C0 * (size pre + size tile + 1)) l
      = C0 * (l.length * size pre + costSum size l + l.length) := by
    intro l
    induction l with
    | nil => simp [costSum]
    | cons tile rest ih =>
      simp only [costSum_cons, List.length_cons] at ih ⊢
      rw [ih]; ring
  have heq := heqgen tiles
  rw [heq]
  have h4 := costSum_le_length_size tiles
  have h5 : tiles.length * size pre + costSum size tiles + tiles.length
      ≤ size tiles + (tiles.length + 1) * size pre + tiles.length := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  exact Nat.mul_le_mul_left C0 h5

/-- **Tile broadcast `BoundedTask`.**  For every `Easy`
`f : (Tally × Tally) × Tile → Tile` there is one constant `C` (from
`Easy.length f`, fixed before any `h1, h2, tiles`) such that the tape
command `send ((tally h1, tally h2), tiles)` →
`send ((tiles.map (fun tile => f ((tally h1, tally h2), tile))).flatten.flatten)`
is a `BoundedTask` with time and space both
`≤ C' * (size tiles + (tiles.length + 1) * size (tally h1, tally h2) + 1)`
for the explicit `C'` below (`C' = 16 * (C0 + 3)` repriced once more by
`BoundedTask.bound`/`mono`; the statement uses the clean budget
function).  Stages: `Cartesian.broadcastLeft` (prefix once per tile),
`Computes.mapping f`, two `Easy.flatten`. -/
theorem tileBroadcast_bounded {f : TilePrefix × Tile → Tile} (hf : Easy f) :
    ∃ C : ℕ, ∀ (h1 h2 : ℕ) (tiles : List Tile),
      OAI.Computability.NearSquareRoot.Space.BoundedTask
        (fun q : TileBank => C * (size q.2 + (q.2.length + 1) * size q.1 + 1))
        (fun q : TileBank => C * (size q.2 + (q.2.length + 1) * size q.1 + 1))
        (fun q : TileBank => send q)
        (fun q : TileBank => send ((q.2.map (fun tile => f (q.1, tile))).flatten.flatten)) := by
  obtain ⟨C0, hC0⟩ := hf.length
  have hbcast : Computes (fun s : TileBank => (s.2.length + 1) * size s.1 + size s.2)
      (fun s : TileBank => s.2.map (fun tile => (s.1, tile))) :=
    OAI.Computability.NearSquareRoot.Cartesian.broadcastLeft
  have hmap : Computes (fun l : List (TilePrefix × Tile) => size l + costSum size l)
      (List.map f) := Computes.mapping hf
  have hmid := hmap.comp hbcast
  -- flatten stage as Easy on the mapped bank: compose as Computes via `.comp` with Easy unfolded
  have hflatEasy : Easy (fun rows : List Tile => rows.flatten.flatten) := tileOut_easy
  have hcomp : Computes (fun s : TileBank =>
        ((s.2.length + 1) * size s.1 + size s.2)
        + (size (s.2.map (fun tile => (s.1, tile))) + costSum size (s.2.map (fun tile => (s.1, tile))))
        + size (s.2.map (fun tile => f (s.1, tile))))
      (fun s : TileBank => (s.2.map (fun tile => f (s.1, tile))).flatten.flatten) := by
    have hflatC : Computes size (fun rows : List Tile => rows.flatten.flatten) := hflatEasy
    have hc := Computes.comp (b := fun s : TileBank =>
        ((s.2.length + 1) * size s.1 + size s.2)
        + (size (s.2.map (fun tile => (s.1, tile))) + costSum size (s.2.map (fun tile => (s.1, tile)))))
      (t := size) hflatC hmid
    refine hc.conform (fun s => ?_) (fun s => rfl) (fun s => ?_)
    · simp only [Function.comp_apply, List.map_flatten, List.map_map, Function.comp_def]
    · show send ((fun rows => rows.flatten.flatten) ((List.map f ∘ fun s => s.2.map (fun tile => (s.1, tile))) s))
        = send ((s.2.map (fun tile => f (s.1, tile))).flatten.flatten)
      congr 1
      simp only [Function.comp_apply, List.map_map, Function.comp_def]
  -- uniform repricing: composed clock ≤ K * budget, budget = size tiles + (len+1)*size pre + 1
  have hrepr : ∀ s : TileBank,
      ((s.2.length + 1) * size s.1 + size s.2)
        + (size (s.2.map (fun tile => (s.1, tile))) + costSum size (s.2.map (fun tile => (s.1, tile))))
        + size (s.2.map (fun tile => f (s.1, tile)))
        ≤ (16 * (C0 + 3)) * (size s.2 + (s.2.length + 1) * size s.1 + 1) := by
    intro s
    have hbSize : size (s.2.map (fun tile => (s.1, tile)))
        = size s.2 + s.2.length * (size s.1 + 1) :=
      OAI.Computability.NearSquareRoot.Cartesian.size_pair_row s.1 s.2
    have hcsB : costSum size (s.2.map (fun tile => (s.1, tile)))
        ≤ size s.2 + s.2.length * (size s.1 + 1) := by
      have h := costSum_le_length_size (s.2.map (fun tile => (s.1, tile)))
      rw [hbSize] at h
      have hlen : (s.2.map (fun tile => (s.1, tile))).length = s.2.length := by simp
      omega
    have hsumF := costSum_f_le hC0 s.1 s.2
    have hcsmap := costSum_le_length_size (s.2.map (fun tile => f (s.1, tile)))
    have hlenm : (s.2.map (fun tile => f (s.1, tile))).length = s.2.length := by simp
    have hpre : 0 < size s.1 := size_pos s.1
    have hlen2 : s.2.length ≤ size s.2 := by
      have hh := costSum_le_length_size s.2
      omega
    have hB : size s.2 + s.2.length * (size s.1 + 1)
        ≤ size s.2 + (s.2.length + 1) * size s.1 + 1 + s.2.length := by
      have e1 : s.2.length * (size s.1 + 1) = s.2.length * size s.1 + s.2.length := by ring
      rw [e1]
      have hge : s.2.length * size s.1 ≤ (s.2.length + 1) * size s.1 :=
        Nat.mul_le_mul_right _ (Nat.le_succ _)
      omega
    have hB3 : C0 * (size s.2 + (s.2.length + 1) * size s.1 + s.2.length)
        ≤ (C0 + 3) * (size s.2 + (s.2.length + 1) * size s.1 + 1) + (C0 + 3) * s.2.length := by
      have e : size s.2 + (s.2.length + 1) * size s.1 + s.2.length
          ≤ (size s.2 + (s.2.length + 1) * size s.1 + 1) + s.2.length := by omega
      refine (Nat.mul_le_mul_left C0 e).trans ?_
      rw [Nat.mul_add]
      exact Nat.add_le_add (Nat.mul_le_mul (by omega) le_rfl)
        (Nat.mul_le_mul (by omega) le_rfl)
    nlinarith [hB, hB3, hcsB, hbSize, hcsmap, hsumF, hlenm, hlen2]
  refine ⟨32 * (C0 + 3), fun h1 h2 tiles => ?_⟩
  have htask := OAI.Computability.NearSquareRoot.Space.BoundedTask.of_time hcomp
  refine htask.mono (fun s => (hrepr s).trans ?_) (fun s => ?_)
  · exact Nat.mul_le_mul_right _ (by omega)
  -- space: (send s).count + clock ≤ 2 * budget ≤ (16*(C0+3)) * budget since C0+3 ≥ 3, 2 ≤ 16*(C0+3) and budget ≥ 1... use hrepr + input ≤ budget
  have hsp : size s = size s.1 + size s.2 + 1 := size_prod s
  have hpre : 0 < size s.1 := size_pos s.1
  have hlen2 : s.2.length ≤ size s.2 := by
    have hh := costSum_le_length_size s.2
    omega
  have hbudget : size s ≤ size s.2 + (s.2.length + 1) * size s.1 + 1 := by
    have e : (s.2.length + 1) * size s.1 = s.2.length * size s.1 + size s.1 := by ring
    have hge : size s.2 + (s.2.length + 1) * size s.1 + 1 ≥ size s.1 + size s.2 + 1 := by omega
    omega
  have ht := hrepr s
  have hK : (2:ℕ) ≤ 16 * (C0 + 3) := by omega
  have hpos : 0 < size s.2 + (s.2.length + 1) * size s.1 + 1 := by omega
  calc (send s).count + (((s.2.length + 1) * size s.1 + size s.2)
        + (size (s.2.map (fun tile => (s.1, tile))) + costSum size (s.2.map (fun tile => (s.1, tile))))
        + size (s.2.map (fun tile => f (s.1, tile))))
      = size s + (((s.2.length + 1) * size s.1 + size s.2)
        + (size (s.2.map (fun tile => (s.1, tile))) + costSum size (s.2.map (fun tile => (s.1, tile))))
        + size (s.2.map (fun tile => f (s.1, tile)))) := rfl
    _ ≤ (size s.2 + (s.2.length + 1) * size s.1 + 1)
        + (16 * (C0 + 3)) * (size s.2 + (s.2.length + 1) * size s.1 + 1) := by
        exact Nat.add_le_add hbudget ht
    _ ≤ (16 * (C0 + 3)) * (size s.2 + (s.2.length + 1) * size s.1 + 1)
        + (16 * (C0 + 3)) * (size s.2 + (s.2.length + 1) * size s.1 + 1) := by
        have h1 : size s.2 + (s.2.length + 1) * size s.1 + 1
            ≤ (16 * (C0 + 3)) * (size s.2 + (s.2.length + 1) * size s.1 + 1) :=
          Nat.le_mul_of_pos_left _ (by positivity)
        omega
    _ = (32 * (C0 + 3)) * (size s.2 + (s.2.length + 1) * size s.1 + 1) := by ring

#print axioms costSum_size_flatten_le
#print axioms costSum_f_le
#print axioms tileBroadcast_bounded

end
end AdaptiveTape.NativeTileBroadcast
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
