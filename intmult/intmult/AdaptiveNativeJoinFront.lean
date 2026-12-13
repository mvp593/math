/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativePhysicalPoly
import AdaptiveNativePhysicalNode
import AdaptiveNativePhysicalMod
import AdaptiveNativePhysicalScale
import OAI.Computability.NearSquareRoot.BoundedProductRight

/-! Uniform native front end: from the paired modulus/nodes inputs
`((tally d, tally (d/2)), (tally d, tally m))` produce `(q m, nodes)`,
with `d = Nat.clog 2 m`, by joining `q_tape_bounded` (on the left,
Bool flag dropped) and `nativeNodes_tally_bounded` (on the right). -/

namespace AdaptiveTape.NativeGood

open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.Computability.NearSquareRoot

private theorem size_word_list_le (l : List Word) (B : ℕ)
    (h : ∀ w ∈ l, size w ≤ B) : size l ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp
  | cons a s ih =>
    have ha : size a ≤ B := h a (by simp)
    have hs : size s ≤ s.length * (B + 1) + 1 :=
      ih (fun w hw => h w (List.mem_cons_of_mem a hw))
    simp only [size_cons, List.length_cons]
    have hmul : (s.length + 1) * (B + 1) = s.length * (B + 1) + (B + 1) := by ring
    rw [hmul]
    omega

private theorem size_phrases (d m : ℕ) :
    size (List.ofFn (fun i : Fin m => phrase d i.val)) ≤ m * (2 * d + 2) + 1 := by
  have h := size_word_list_le (List.ofFn (fun i : Fin m => phrase d i.val)) (2 * d + 1) (by
    intro w hw
    rw [List.mem_ofFn] at hw
    obtain ⟨i, rfl⟩ := hw
    rw [size_word, phrase_length])
  rw [List.length_ofFn] at h
  have : m * (2 * d + 1 + 1) = m * (2 * d + 2) := by ring_nf
  rwa [this] at h

/-- The single uniform front-end command. -/
theorem nativeJoinFront_bounded :
    ∃ C e : ℕ,
      let budget (m : {n : ℕ // 2 ≤ n}) :=
        let d := Nat.clog 2 m.val
        let v := 6 * d
        let R := 2 ^ (d * v)
        C * (R + 1) ^ e
      BoundedTask budget budget
        (fun m => send ((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
          (tally (Nat.clog 2 m.val), tally m.val)))
        (fun m => send (q m.val,
          List.ofFn (fun i : Fin m.val => phrase (Nat.clog 2 m.val) i.val))) := by
  obtain ⟨Cq, eqo, hq0⟩ := q_tape_bounded
  have hq : BoundedTask
      (fun m : {n : ℕ // 2 ≤ n} => Cq * (binarySearchScale (Nat.clog 2 m.val) + 1) ^ eqo)
      (fun m : {n : ℕ // 2 ≤ n} =>
        size (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)) +
          Cq * (binarySearchScale (Nat.clog 2 m.val) + 1) ^ eqo)
      (fun m => send (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)))
      (fun m => send (true, q m.val)) := hq0
  -- Nodes task, reindexed along `m ↦ (d, m)`.
  have hnode : BoundedTask
      (fun m : {n : ℕ // 2 ≤ n} =>
        200 * (((Nat.clog 2 m.val + 1) * 2 ^ (Nat.clog 2 m.val) + 1) ^ 2))
      (fun m : {n : ℕ // 2 ≤ n} =>
        200 * (((Nat.clog 2 m.val + 1) * 2 ^ (Nat.clog 2 m.val) + 1) ^ 2))
      (fun m => send (tally (Nat.clog 2 m.val), tally m.val))
      (fun m => send (List.ofFn (fun i : Fin m.val => phrase (Nat.clog 2 m.val) i.val))) := by
    have h := nativeNodes_tally_bounded.on
      (fun m : {n : ℕ // 2 ≤ n} =>
        (⟨(Nat.clog 2 m.val, m.val),
          ⟨clog_two_pos m.property, Nat.le_pow_clog (by norm_num) m.val⟩⟩ :
          {p : ℕ × ℕ // 1 ≤ p.1 ∧ p.2 ≤ 2 ^ p.1}))
    exact h
  -- Stage 1: nodes on the right, modulus input parked on the left.
  have step1 := hnode.right
    (fun m : {n : ℕ // 2 ≤ n} =>
      send (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)))
  -- Stage 2: modulus on the left, nodes parked on the right.
  have step2 := hq.left
    (fun m : {n : ℕ // 2 ≤ n} =>
      send (List.ofFn (fun i : Fin m.val => phrase (Nat.clog 2 m.val) i.val)))
  -- Stage 3: drop the Bool flag inside the left component.
  have dropB : BoundedTask
      (fun _ : {n : ℕ // 2 ≤ n} => 1)
      (fun m : {n : ℕ // 2 ≤ n} => size (true, q m.val) + 1)
      (fun m => send (true, q m.val))
      (fun m => send (q m.val)) :=
    BoundedTask.of_time (Task.dropLeft ((fun _ : {n : ℕ // 2 ≤ n} => send true)) (fun m => send (q m.val)))
  have step3 := dropB.left
    (fun m : {n : ℕ // 2 ≤ n} =>
      send (List.ofFn (fun i : Fin m.val => phrase (Nat.clog 2 m.val) i.val)))
  have joined := (step1.compose step2).compose step3
  refine ⟨Cq + 300, 3 * max eqo 2, ?_⟩
  -- Re-express the joined task at the target input/output trees.
  have hjoined : BoundedTask
      (fun m : {n : ℕ // 2 ≤ n} =>
        ((send (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2))).count +
          200 * (((Nat.clog 2 m.val + 1) * 2 ^ (Nat.clog 2 m.val) + 1) ^ 2)) +
        Cq * (binarySearchScale (Nat.clog 2 m.val) + 1) ^ eqo + 1)
      (fun m : {n : ℕ // 2 ≤ n} =>
        max (200 * (((Nat.clog 2 m.val + 1) * 2 ^ (Nat.clog 2 m.val) + 1) ^ 2) +
            (send (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2))).count)
          (max (size (tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)) +
              Cq * (binarySearchScale (Nat.clog 2 m.val) + 1) ^ eqo +
              (send (List.ofFn (fun i : Fin m.val =>
                phrase (Nat.clog 2 m.val) i.val))).count)
            ((size (true, q m.val) + 1) +
              (send (List.ofFn (fun i : Fin m.val =>
                phrase (Nat.clog 2 m.val) i.val))).count)))
      (fun m => send ((tally (Nat.clog 2 m.val), tally (Nat.clog 2 m.val / 2)),
        (tally (Nat.clog 2 m.val), tally m.val)))
      (fun m => send (q m.val,
        List.ofFn (fun i : Fin m.val => phrase (Nat.clog 2 m.val) i.val))) := by
    refine joined.conform (fun _ => rfl) (fun m => ?_) (fun _ => rfl) (fun _ => rfl)
    omega
  -- Uniform bound in `K = R + 1`.
  refine hjoined.mono (fun m => ?_) (fun m => ?_) <;>
    · -- abbreviations for this `m`
      set d := Nat.clog 2 m.val with hd
      set R := 2 ^ (d * (6 * d)) with hR
      set K := R + 1 with hK
      set E := 3 * max eqo 2 with hE
      obtain ⟨hmR, hdvR, hSle, -⟩ := physicalScale_bounds m.property
      have hdR : d ≤ R := by
        have hv : 1 ≤ 6 * d := by
          have hpos : 0 < d := clog_two_pos m.property
          omega
        have h1 : d ≤ d * (6 * d) := by
          calc d = d * 1 := (Nat.mul_one d).symm
            _ ≤ d * (6 * d) := Nat.mul_le_mul_left d hv
        exact h1.trans hdvR
      have hKpos : 1 ≤ K := by omega
      have hK2 : 2 ≤ K := by
        have : 1 ≤ R := by rw [hR]; exact Nat.one_le_two_pow
        omega
      have hS_pow : (binarySearchScale d + 1) ^ eqo ≤ K ^ E := by
        calc (binarySearchScale d + 1) ^ eqo ≤ (K ^ 3) ^ eqo :=
              Nat.pow_le_pow_left hSle eqo
          _ ≤ (K ^ 3) ^ (max eqo 2) :=
              Nat.pow_le_pow_right (Nat.pow_pos hKpos (n := 3)) (Nat.le_max_left _ _)
          _ = K ^ E := by rw [← pow_mul]
      have hS_node : ((d + 1) * 2 ^ d + 1) ^ 2 ≤ K ^ E := by
        have hSeq : (d + 1) * 2 ^ d + 1 = binarySearchScale d + 1 := rfl
        rw [hSeq]
        calc (binarySearchScale d + 1) ^ 2 ≤ (K ^ 3) ^ 2 :=
              Nat.pow_le_pow_left hSle 2
          _ ≤ (K ^ 3) ^ (max eqo 2) :=
              Nat.pow_le_pow_right (Nat.pow_pos hKpos (n := 3)) (Nat.le_max_right _ _)
          _ = K ^ E := by rw [← pow_mul]
      have hKE : K ^ 3 ≤ K ^ E :=
        Nat.pow_le_pow_right hKpos (by
          have : 2 ≤ max eqo 2 := Nat.le_max_right _ _
          omega)
      have hsizeA : size (tally d, tally (d / 2)) ≤ K ^ E := by
        have h1 : size (tally d, tally (d / 2)) = (2 * d + 1) + (2 * (d / 2) + 1) + 1 := by
          rw [size_prod, size_tally, size_tally, tally_length, tally_length]
        have h2 : (2 * d + 1) + (2 * (d / 2) + 1) + 1 ≤ 4 * K := by
          have hdK : d + 1 ≤ K := by omega
          have hd2 : d / 2 ≤ d := Nat.div_le_self _ _
          omega
        have h3 : 4 * K ≤ K ^ 3 := by
          have h4le : 4 ≤ K ^ 2 := by
            calc (4 : ℕ) = 2 ^ 2 := by norm_num
              _ ≤ K ^ 2 := Nat.pow_le_pow_left hK2 2
          calc 4 * K ≤ K ^ 2 * K := Nat.mul_le_mul_right K h4le
            _ = K ^ 3 := by ring
        exact (h1 ▸ h2).trans (h3.trans hKE)
      have hsizeNodes : size (List.ofFn (fun i : Fin m.val => phrase d i.val)) ≤
          3 * K ^ E := by
        have h1 := size_phrases d m.val
        have hKEm : K ^ 2 ≤ K ^ E :=
          Nat.pow_le_pow_right hKpos (by
            have : 2 ≤ max eqo 2 := Nat.le_max_right _ _
            omega)
        have hmK : m.val ≤ K := hmR.trans (by rw [hK, hR, hd]; exact Nat.le_succ _)
        have hdK : d ≤ K := hdR.trans (by rw [hK]; exact Nat.le_succ _)
        have hprod2 : m.val * (2 * d + 2) ≤ 2 * K ^ 2 := by
          have hmul : m.val * (2 * d + 2) ≤ K * (2 * K) := by
            apply Nat.mul_le_mul hmK
            omega
          have hKK : K * (2 * K) = 2 * K ^ 2 := by ring
          exact hKK ▸ hmul
        have hone : 1 ≤ K ^ E := Nat.one_le_pow E K hKpos
        calc size (List.ofFn (fun i : Fin m.val => phrase d i.val))
            ≤ m.val * (2 * d + 2) + 1 := h1
          _ ≤ 2 * K ^ 2 + K ^ E := Nat.add_le_add_right hprod2 1 |>.trans (by
                have hh : (1 : ℕ) ≤ K ^ E := hone
                omega)
          _ ≤ 3 * K ^ E := by
                have hh : 2 * K ^ 2 ≤ 2 * K ^ E := Nat.mul_le_mul_left 2 hKEm
                omega
      have hsizeQ : size (true, q m.val) ≤ 18 * K ^ E := by
        have hlen : (q m.val).length = d + 1 := (q_spec m.property).2.2.2
        have hqsize : size (q m.val) = 2 * d + 3 := by
          rw [size_word, hlen]; ring
        have h1 : size (true, q m.val) = 2 * d + 5 := by
          have ht : size (true : Bool) = 1 := rfl
          rw [size_prod, ht, hqsize]
          ring
        have hdK : d ≤ K := hdR.trans (by rw [hK]; exact Nat.le_succ _)
        have hKE1 : K ≤ K ^ E := by
          calc K = K ^ 1 := (pow_one K).symm
            _ ≤ K ^ E := Nat.pow_le_pow_right hKpos (by omega)
        have hone : 1 ≤ K ^ E := Nat.one_le_pow E K hKpos
        have hdKE : d ≤ K ^ E := hdK.trans hKE1
        calc size (true, q m.val) = 2 * d + 5 := h1
          _ ≤ 2 * K ^ E + 5 * K ^ E :=
              Nat.add_le_add (Nat.mul_le_mul_left 2 hdKE) (Nat.mul_le_mul_left 5 hone)
          _ ≤ 3 * K ^ E + 3 * (5 * K ^ E) := by
                have hh1 : 2 * K ^ E ≤ 3 * K ^ E := by
                  have := Nat.zero_le (K ^ E)
                  omega
                have hh2 : 5 * K ^ E ≤ 3 * (5 * K ^ E) := by omega
                exact Nat.add_le_add hh1 hh2
          _ = 18 * K ^ E := by ring
      have hnodeB : 200 * (((d + 1) * 2 ^ d + 1) ^ 2) ≤ 200 * K ^ E :=
        Nat.mul_le_mul_left 200 hS_node
      have hqB : Cq * (binarySearchScale d + 1) ^ eqo ≤ Cq * K ^ E :=
        Nat.mul_le_mul_left Cq hS_pow
      have hone : 1 ≤ K ^ E := Nat.one_le_pow E K hKpos
      -- Both goals are linear in the atoms above; send-count is size.
      change _ ≤ (Cq + 300) * K ^ E
      have hcntA : (send (tally d, tally (d / 2))).count = size (tally d, tally (d / 2)) := rfl
      have hcntN : (send (List.ofFn (fun i : Fin m.val => phrase d i.val))).count =
          size (List.ofFn (fun i : Fin m.val => phrase d i.val)) := rfl
      have hcntQ : (send (true, q m.val)).count = size (true, q m.val) := rfl
      have hRHS : (Cq + 300) * K ^ E = Cq * K ^ E + 300 * K ^ E := by ring
      rw [hRHS]
      simp only [hd, size] at hsizeA hsizeNodes hsizeQ hqB hnodeB ⊢
      omega
end AdaptiveTape.NativeGood

#print axioms AdaptiveTape.NativeGood.nativeJoinFront_bounded
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
