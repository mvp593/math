/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.SsspStatement
import Submission.DijkstraMain
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Submission.DijkstraRow — the `n·log²n ; n·log³n` row (raised threshold)

The dispatch wrapper `prog = seq calcPa (seq sqPa (ite (pa < m/n) BF.prog dijkstraBody))` with
`pa = ⌊log₂ n⌋²` (calcPa then one squaring multiply):

* on a graph with `m ≤ n·⌊log₂ n⌋²` the test is false (`m/n ≤ pa`), so the run takes the
  binary-heap Dijkstra branch, which is exact and costs
  `4·⌊log₂ n⌋ + 6 + 1 + (4n + 3m + 9) + (6m + 2) + 4 + 13 + Kc·(2m+3) + 1`;
* on any graph the run is exact, and either branch costs `≤ 2000·(n+1)(m+1)`
  (Bellman–Ford when the test fires, Dijkstra otherwise).

The row is `Bound 1 2 1 3 0`: density `D(n) = n·⌊log₂ n⌋²`, time `T(n) = n·(log n)³`.
-/

namespace Submission.DijkstraRow

open Frontier Frontier.RAM WExpr Stmt NNReal ENNReal
open BigOSpeedrun.DirectedSSSP
open Submission.DijkstraProg Submission.DijkstraModel Submission.DijkstraDecode
open Submission.DijkstraSim Submission.DijkstraHeap Submission.DijkstraMain

variable {G : Graph} {s : Fin G.n}

/-- The Dijkstra branch, started from the dispatch's charged state, is exact and costs at most
`1 + BODY` on top of the entry cost. -/
theorem dijkstra_branch_from (st : State ℝ≥0) (hF : F0 G s st) :
    Runs realOps dijkstraBody (st.charge 1) (fun r => r.Solves G s ∧
      r.cost ≤ st.cost + 1 + (4 * G.n + 3 * G.m + 9) + (6 * G.m + 2) + 4
        + (12 * rk 0 + 13) + (Kc G * (2 * G.m + 3) + 1)) := by
  refine (dijkstraBody_solves (G := G) (s := s) (st := st.charge 1) (hF.charge 1)).mono ?_
  rintro r ⟨hsv, hc⟩
  exact ⟨hsv, hc⟩

/-- Bellman–Ford, started from the dispatch's charged state. -/
theorem bf_branch_from (st : State ℝ≥0) (hF : F0 G s st) :
    Runs realOps Frontier.RAM.BF.prog (st.charge 1) (fun r => r.Solves G s ∧
      r.cost ≤ st.cost + 1 + 2 * G.n + 4 + (9 * G.m + 4) * G.n + 1) := by
  have h0 : Frontier.RAM.BF.InputFrame G s (st.charge 1) :=
    ⟨hF.hn, hF.hm, hF.hs, hF.hcap, hF.hsrc, hF.hdst, hF.hw, hF.hsrcL, hF.hdstL, hF.hwL⟩
  refine (Frontier.RAM.BF.prog_runs_gen (G := G) s (st.charge 1) h0).mono ?_
  rintro r ⟨hFr, hlab, hc⟩
  refine ⟨⟨hFr.hreachL, hFr.hdistL, fun v => ?_⟩, hc⟩
  calc r.label v = Frontier.RAM.BF.lab G r v := rfl
    _ = Frontier.RAM.BF.rounds G s G.n v := congrFun hlab v
    _ = G.dist s v := Frontier.RAM.BF.rounds_n_eq_dist s v

/-- The dispatch test evaluated at the post-`calcPa` state. -/
theorem test_eval {st1 : State ℝ≥0} (hF1 : F0 G s st1)
    (hpa1 : st1.w "pa" = (Nat.log 2 G.n) * (Nat.log 2 G.n)) :
    evalW st1 (lt (var "pa") (div (var "m") (var "n")))
      = some (if (Nat.log 2 G.n) * (Nat.log 2 G.n) < G.m / G.n then 1 else 0) := by
  have hcap1 : 1 < st1.cap := by have := hF1.hcap; omega
  have hpaE : evalW st1 (var "pa") = some ((Nat.log 2 G.n) * (Nat.log 2 G.n)) := by rw [evalW_var, hpa1]
  have hmE : evalW st1 (var "m") = some G.m := by rw [evalW_var, hF1.hm]
  have hnE : evalW st1 (var "n") = some G.n := by rw [evalW_var, hF1.hn]
  have hnne : G.n ≠ 0 := by have := s.isLt; omega
  have hdivE : evalW st1 (div (var "m") (var "n")) = some (G.m / G.n) :=
    evalW_div_of hmE hnE hnne
  exact evalW_lt_of hpaE hdivE hcap1

/-- `calcPa` then the dispatch test, in one step: the branch bodies both start at the state
`st1.charge 1`. -/
theorem prog_runs_dij (hdiv : G.m / G.n ≤ (Nat.log 2 G.n) * (Nat.log 2 G.n)) :
    Runs realOps prog (initState p1 G s) (fun r => r.Solves G s ∧
      r.cost ≤ 4 * Nat.log 2 G.n + 7 + 1 + (4 * G.n + 3 * G.m + 9) + (6 * G.m + 2) + 4
        + (12 * rk 0 + 13) + (Kc G * (2 * G.m + 3) + 1)) := by
  refine runs_seq ((calcPa_runs (G := G) (s := s) (initState p1 G s)
    (F0.init_state (G := G) p1 s)).mono ?_)
  rintro st1 ⟨hF1, hpa1, hc1⟩
  refine runs_seq ((sqPa_runs (G := G) (s := s) st1 hF1 hpa1).mono ?_)
  rintro st1' ⟨hF1', hpa1', hc1'⟩
  have htest : evalW st1' (lt (var "pa") (div (var "m") (var "n"))) = some 0 := by
    rw [test_eval hF1' hpa1', if_neg (by omega)]
  refine runs_ite_false (a := Frontier.RAM.BF.prog) htest ?_
  refine (dijkstra_branch_from (G := G) (s := s) (st := st1') hF1').mono ?_
  rintro r ⟨hsv, hc⟩
  have hinit : (initState p1 G s).cost = 0 := rfl
  have hrk0 : rk 0 = 0 := rfl
  refine ⟨hsv, ?_⟩
  omega

/-- The same run on the Bellman–Ford side of the dispatch. -/
theorem prog_runs_bf (hdiv : (Nat.log 2 G.n) * (Nat.log 2 G.n) < G.m / G.n) :
    Runs realOps prog (initState p1 G s) (fun r => r.Solves G s ∧
      r.cost ≤ 4 * Nat.log 2 G.n + 7 + 1 + 2 * G.n + 4 + (9 * G.m + 4) * G.n + 1) := by
  refine runs_seq ((calcPa_runs (G := G) (s := s) (initState p1 G s)
    (F0.init_state (G := G) p1 s)).mono ?_)
  rintro st1 ⟨hF1, hpa1, hc1⟩
  refine runs_seq ((sqPa_runs (G := G) (s := s) st1 hF1 hpa1).mono ?_)
  rintro st1' ⟨hF1', hpa1', hc1'⟩
  have htest : evalW st1' (lt (var "pa") (div (var "m") (var "n"))) = some 1 := by
    rw [test_eval hF1' hpa1', if_pos hdiv]
  refine runs_ite_true (b := dijkstraBody) htest (by decide) ?_
  refine (bf_branch_from (G := G) (s := s) (st := st1') hF1').mono ?_
  rintro r ⟨hsv, hc⟩
  have hinit : (initState p1 G s).cost = 0 := rfl
  refine ⟨hsv, ?_⟩
  omega

/-! ## The two logarithm caps -/

variable {L : ℕ}

/-- `L + 1 ≤ 2^(L+1)`. -/
theorem le_two_pow (L : ℕ) : L + 1 ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => norm_num
  | succ k ih =>
    have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
      rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
      ring
    omega

/-- `3 * n * (L+1) < 2^(2L+4)` for `n < 2^(L+1)`. -/
theorem three_mul_lt_pow (hn : G.n < 2 ^ (L + 1)) : 3 * G.n * (L + 1) < 2 ^ (2 * L + 4) := by
  have hx : G.n * (L + 1) ≤ 2 ^ (L + 1) * 2 ^ (L + 1) :=
    Nat.mul_le_mul (Nat.le_of_lt hn) (le_two_pow L)
  have h3 : 3 * (G.n * (L + 1)) ≤ 3 * (2 ^ (L + 1) * 2 ^ (L + 1)) :=
    Nat.mul_le_mul_left 3 hx
  have hpos : 0 < 2 ^ (L + 1) * 2 ^ (L + 1) := by positivity
  have h4 : 3 * (2 ^ (L + 1) * 2 ^ (L + 1)) < 4 * (2 ^ (L + 1) * 2 ^ (L + 1)) := by
    nlinarith
  have h5 : 4 * (2 ^ (L + 1) * 2 ^ (L + 1)) = 2 ^ (2 * L + 4) := by
    have hp : 2 ^ (L + 1) * 2 ^ (L + 1) = 2 ^ (2 * L + 2) := by
      rw [← pow_add]
      congr 1
      omega
    rw [hp, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    congr 1
    omega
  calc 3 * G.n * (L + 1) = 3 * (G.n * (L + 1)) := by ring
    _ ≤ 3 * (2 ^ (L + 1) * 2 ^ (L + 1)) := h3
    _ < 4 * (2 ^ (L + 1) * 2 ^ (L + 1)) := h4
    _ = 2 ^ (2 * L + 4) := h5

theorem mul_sq_lt_pow (hn : G.n < 2 ^ (L + 1)) : G.n * (L + 1) * (L + 1) < 2 ^ (3 * L + 4) := by
  have hA : G.n ≤ 2 ^ (L + 1) := Nat.le_of_lt hn
  have hB : L + 1 ≤ 2 ^ (L + 1) := le_two_pow L
  have hC : (L + 1) * (L + 1) ≤ 2 ^ (L + 1) + 1 := sq_le_pow_add_one (L + 1)
  have step1 : G.n * (L + 1) * (L + 1) ≤ 2 ^ (L + 1) * (2 ^ (L + 1) + 1) := by
    calc G.n * (L + 1) * (L + 1) = G.n * ((L + 1) * (L + 1)) := by ring
      _ ≤ 2 ^ (L + 1) * (2 ^ (L + 1) + 1) := Nat.mul_le_mul hA hC
  have step2 : 2 ^ (L + 1) * (2 ^ (L + 1) + 1) < 2 ^ (3 * L + 4) := by
    have e1 : 2 ^ (L + 1) * 2 ^ (L + 1) = 2 ^ (2 * L + 2) := by rw [← pow_add]; congr 1; omega
    have e2 : 2 ^ (3 * L + 4) = 2 ^ (2 * L + 2) * 2 ^ (L + 2) := by
      rw [← pow_add]; congr 1; omega
    rw [e2]
    have hpos : 0 < 2 ^ (2 * L + 2) := by positivity
    have hlt : 2 ^ (L + 1) + 1 < 2 ^ (L + 2) := by
      have hp : (2:ℕ) ≤ 2 ^ (L + 1) := by
        calc (2:ℕ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ (L + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have he : 2 ^ (L + 2) = 2 ^ (L + 1) * 2 := by rw [pow_succ]
      omega
    calc 2 ^ (L + 1) * (2 ^ (L + 1) + 1) = 2 ^ (2 * L + 2) + 2 ^ (L + 1) := by
          rw [mul_add, e1, mul_one]
      _ < 2 ^ (2 * L + 2) * 2 ^ (L + 2) := by
          have hle : 2 ^ (L + 1) ≤ 2 ^ (2 * L + 2) := by
            apply Nat.pow_le_pow_right (by norm_num); omega
          have hfactor : 2 ^ (L + 2) ≥ 2 := by
            calc (2 : ℕ) ≤ 2 ^ 1 := by norm_num
              _ ≤ 2 ^ (L + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
          nlinarith [hpos, hle, hfactor]
  exact lt_of_le_of_lt step1 step2

/-- The Nat log cap: `log₂(m+2) ≤ 3·log₂n + 4` when `m + 2 ≤ 3n(⌊log₂n⌋+1)²`. -/
theorem log_m_add_two (h : G.m + 2 ≤ 3 * G.n * ((Nat.log 2 G.n + 1) * (Nat.log 2 G.n + 1))) :
    Nat.log 2 (G.m + 2) ≤ 3 * Nat.log 2 G.n + 5 := by
  have hnlt : G.n < 2 ^ (Nat.log 2 G.n + 1) := by
    have := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) G.n
    simpa [Nat.succ_eq_add_one] using this
  have hlt1 : G.m + 2 < 2 ^ (3 * Nat.log 2 G.n + 6) := by
    have hle := mul_sq_lt_pow (G := G) (L := Nat.log 2 G.n) hnlt
    have h3eq : 3 * G.n * ((Nat.log 2 G.n + 1) * (Nat.log 2 G.n + 1)) =
        3 * (G.n * (Nat.log 2 G.n + 1) * (Nat.log 2 G.n + 1)) := by ring
    have h4 : 3 * (G.n * (Nat.log 2 G.n + 1) * (Nat.log 2 G.n + 1)) <
        3 * 2 ^ (3 * Nat.log 2 G.n + 4) := by
      exact Nat.mul_lt_mul_of_pos_left hle (by norm_num)
    have h5 : 3 * 2 ^ (3 * Nat.log 2 G.n + 4) ≤ 2 ^ (3 * Nat.log 2 G.n + 6) := by
      have e : 2 ^ (3 * Nat.log 2 G.n + 6) = 4 * 2 ^ (3 * Nat.log 2 G.n + 4) := by
        rw [show 3 * Nat.log 2 G.n + 6 = (3 * Nat.log 2 G.n + 4) + 2 by omega, pow_add]
        norm_num; ring
      rw [e]
      have hpos : 0 < 2 ^ (3 * Nat.log 2 G.n + 4) := by positivity
      omega
    rw [h3eq] at h
    omega
  have hpos : G.m + 2 ≠ 0 := by omega
  have := Nat.log_lt_of_lt_pow (b := 2) (x := 3 * Nat.log 2 G.n + 6) hpos hlt1
  omega

/-- `Kc G ≤ 90·⌊log₂ n⌋ + 183` on the dispatch's Dijkstra side (denser cap; log₂(m+2) ≤ 3L+5). -/
theorem Kc_le (h : G.m + 2 ≤ 3 * G.n * ((Nat.log 2 G.n + 1) * (Nat.log 2 G.n + 1))) :
    Kc G ≤ 90 * Nat.log 2 G.n + 183 := by
  have h3 : Nat.log 2 (G.m + 2) ≤ 3 * Nat.log 2 G.n + 5 := log_m_add_two (G := G) h
  have h2 : Nat.log 2 (G.m + 1) ≤ 3 * Nat.log 2 G.n + 5 :=
    le_trans (Nat.log_mono_right (by omega)) h3
  have h4 : rkD (G.m + 1) 0 = Nat.log 2 (G.m + 1) := rkD_zero _
  have h5 : rk (G.m + 1) = Nat.log 2 (G.m + 2) := rfl
  simp only [Kc, h4, h5]
  omega

/-- The real log cap: `⌊log₂ n⌋ ≤ log n / log 2`. -/
theorem L_le_log_div (hn : 0 < G.n) :
    ((Nat.log 2 G.n : ℕ) : ℝ) ≤ Real.log (G.n : ℝ) / Real.log 2 := by
  have h1 : (2 : ℝ) ^ (Nat.log 2 G.n : ℕ) ≤ (G.n : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have h2 : Real.log ((2 : ℝ) ^ (Nat.log 2 G.n)) ≤ Real.log (G.n : ℝ) :=
    Real.log_le_log (by positivity) h1
  rw [Real.log_pow] at h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hlog2]
  linarith

/-- `⌊log₂ n⌋ ≤ 1.5·log n`. -/
theorem L_le_one_five (hn : 16 ≤ G.n) :
    ((Nat.log 2 G.n : ℕ) : ℝ) ≤ 1.5 * Real.log (G.n : ℝ) := by
  have h := L_le_log_div (G := G) (by omega)
  have hlog2 : (0.693 : ℝ) < Real.log 2 :=
    lt_trans (by norm_num) Real.log_two_gt_d9
  have hlog : (0 : ℝ) < Real.log (G.n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < G.n by omega))
  rw [le_div_iff₀ (by linarith : (0:ℝ) < Real.log 2)] at h
  nlinarith [h, hlog2, hlog]

/-! ## The real-arithmetic cores (pure `ℝ`) -/

/-- The sparse-clause cost bound: with `⌊log₂n⌋ ≤ 1.5·ℓ`, `m ≤ n·⌊log₂n⌋²` and `ℓ ≥ 2.7`, the
Dijkstra branch's total `4L + 9m + 4n + 37 + (90L+183)·(2m+3)` is at most `2000·n·ℓ³`. -/
theorem arith_clause1 {n m L ℓ : ℝ} (hn : 16 ≤ n) (hl : 2.7 ≤ ℓ) (hL0 : 0 ≤ L)
    (hLb : L ≤ 1.5 * ℓ) (hm0 : 0 ≤ m) (hm : m ≤ n * (L * L)) :
    4 * L + 9 * m + 4 * n + 37 + (90 * L + 183) * (2 * m + 3) ≤ 2000 * (n * ℓ ^ 3) := by
  have hn0 : 0 ≤ n := by linarith
  have hl0 : 0 ≤ ℓ := by linarith
  have hl1 : 1 ≤ ℓ := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hℓ2 : (1 : ℝ) ≤ ℓ * ℓ := by nlinarith
  have hℓ3 : (1 : ℝ) ≤ ℓ * ℓ * ℓ := by nlinarith
  have h1 : (1 : ℝ) ≤ n * (ℓ * ℓ * ℓ) := by
    have h := mul_le_mul hn1 hℓ3 (by norm_num : (0:ℝ) ≤ 1) hn0
    simpa [mul_assoc] using h
  have hnn : n ≤ n * (ℓ * ℓ * ℓ) := by
    have h := mul_le_mul_of_nonneg_left hℓ3 hn0
    simpa using h
  have hLs : L * L ≤ 2.25 * (ℓ * ℓ) := by
    have h := mul_self_le_mul_self hL0 hLb
    nlinarith [h]
  have hm_le : m ≤ (2.25 : ℝ) * (n * (ℓ * ℓ)) := by
    have h := mul_le_mul_of_nonneg_left hLs hn0
    calc m ≤ n * (L * L) := hm
      _ ≤ n * (2.25 * (ℓ * ℓ)) := h
      _ = 2.25 * (n * (ℓ * ℓ)) := by ring
  have hLm : L * m ≤ 4 * (n * (ℓ * ℓ * ℓ)) := by
    have h1 : L * m ≤ 1.5 * ℓ * (n * (L * L)) := mul_le_mul hLb hm (by positivity) (by linarith : (0:ℝ) ≤ 1.5 * ℓ)
    have h2 : (1.5 : ℝ) * ℓ * (n * (L * L)) ≤ 4 * (n * (ℓ * ℓ * ℓ)) := by
      have hnn : (0:ℝ) ≤ n * ℓ := by positivity
      have hstep : (1.5 : ℝ) * ℓ * (n * (L * L)) ≤ 1.5 * ℓ * (n * (2.25 * (ℓ * ℓ))) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith : (0:ℝ) ≤ 1.5 * ℓ)
        exact mul_le_mul_of_nonneg_left hLs hn0
      nlinarith [hstep, hn0, hl0, hℓ2]
    linarith
  have hm3 : m ≤ 4 * (n * (ℓ * ℓ * ℓ)) := by
    have hle : n * (ℓ * ℓ) ≤ n * (ℓ * ℓ * ℓ) := by
      have hh : ℓ * ℓ ≤ ℓ * ℓ * ℓ := by nlinarith [hℓ2, hl1]
      exact mul_le_mul_of_nonneg_left hh hn0
    nlinarith [hm_le, hle, hn0]
  have hLm3 : L * m ≤ 4 * (n * (ℓ * ℓ * ℓ)) := hLm
  have hL3 : L ≤ 2.25 * (n * (ℓ * ℓ * ℓ)) := by
    have hge : n * (ℓ * ℓ * ℓ) ≥ 1 := h1
    have hle : L ≤ 1.5 * ℓ := hLb
    have hle2 : (1.5 : ℝ) * ℓ ≤ 2.25 * (n * (ℓ * ℓ * ℓ)) := by
      have hh : (1 : ℝ) ≤ n * ℓ := by
        have := mul_le_mul hn1 hl1 (by norm_num : (0:ℝ) ≤ 1) hn0
        simpa using this
      nlinarith [hh, hl0, hn0, hℓ2]
    linarith
  nlinarith [hLs, hLm, hm3, h1, hnn, hn0, hl1, hL3]

/-- The polynomial fallback on the Dijkstra side: `Kc ≤ 60n+123` gives `≤ 968·(n+1)(m+1)`. -/
theorem arith_clause2_dij {n m L : ℝ} (hn : 0 ≤ n) (hm0 : 0 ≤ m) (hL0 : 0 ≤ L) (hL : L ≤ n) :
    4 * L + 9 * m + 4 * n + 37 + (90 * n + 183) * (2 * m + 3)
      ≤ 2000 * (n + 1) * (m + 1) := by
  have h1 : (1 : ℝ) ≤ (n + 1) * (m + 1) := by nlinarith
  have hn1 : n ≤ (n + 1) * (m + 1) := by nlinarith
  have hm1 : m ≤ (n + 1) * (m + 1) := by nlinarith
  have hnm : n * m ≤ (n + 1) * (m + 1) := by nlinarith
  nlinarith [h1, hn1, hm1, hnm]

/-- The polynomial fallback on the Bellman–Ford side. -/
theorem arith_clause2_bf {n m L : ℝ} (hn : 0 ≤ n) (hm0 : 0 ≤ m) (hL0 : 0 ≤ L) (hL : L ≤ n) :
    4 * L + 9 * m * n + 6 * n + 13 ≤ 2000 * (n + 1) * (m + 1) := by
  have h1 : (1 : ℝ) ≤ (n + 1) * (m + 1) := by nlinarith
  have hn1 : n ≤ (n + 1) * (m + 1) := by nlinarith
  have hnm : n * m ≤ (n + 1) * (m + 1) := by nlinarith
  nlinarith [h1, hn1, hnm]

/-! ## The row's cap and time at the row exponents -/

theorem cap_one_one (n : ℕ) :
    Cap ((1 : ℚ) / 1) ((2 : ℚ) / 1) n = (n : ℝ) * ((Nat.log 2 n : ℝ) * (Nat.log 2 n : ℝ)) := by
  have hfloor : ⌊((Nat.log 2 n : ℕ) : ℝ) ^ (((2 : ℚ) / 1 : ℚ) : ℝ)⌋₊ = (Nat.log 2 n) * (Nat.log 2 n) := by
    have h2 : (((2 : ℚ) / 1 : ℚ) : ℝ) = (2 : ℝ) := by norm_num
    rw [h2, Real.rpow_two, pow_two]
    have hcast : ((Nat.log 2 n : ℕ) : ℝ) * ((Nat.log 2 n : ℕ) : ℝ) =
        (((Nat.log 2 n) * (Nat.log 2 n) : ℕ) : ℝ) := by push_cast; ring
    rw [hcast]
    exact Nat.floor_natCast _
  unfold Cap
  rw [hfloor]
  have h1 : (((1 : ℚ) / 1 : ℚ) : ℝ) = (1 : ℝ) := by norm_num
  rw [h1, Real.rpow_one]
  push_cast
  ring

theorem time_one_two_zero (n : ℕ) :
    Time ((1 : ℚ) / 1) ((3 : ℚ) / 1) ((0 : ℚ) / 1) n
      = (n : ℝ) * (Real.log (n : ℝ)) ^ 3 := by
  have h1 : (((1 : ℚ) / 1 : ℚ) : ℝ) = (1 : ℝ) := by norm_num
  have h3 : (((3 : ℚ) / 1 : ℚ) : ℝ) = (3 : ℝ) := by norm_num
  have h0 : (((0 : ℚ) / 1 : ℚ) : ℝ) = (0 : ℝ) := by norm_num
  unfold Time
  rw [h1, h3, h0, Real.rpow_one, Real.rpow_zero, mul_one]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem sparse_one_one {n m : ℕ} :
    Sparse ((1 : ℚ) / 1) ((2 : ℚ) / 1) n m ↔ (m : ℝ) ≤ (n : ℝ) * ((Nat.log 2 n : ℝ) * (Nat.log 2 n : ℝ)) := by
  rw [Sparse, cap_one_one]

/-! ## The two `Bound` clauses -/

/-- `log 16 = 4·log 2 > 2.7`, so `log n ≥ 2.7` for `n ≥ 16`. -/
theorem log_ge (hn : 16 ≤ G.n) : (2.7 : ℝ) ≤ Real.log (G.n : ℝ) := by
  have hnR : (16 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hn
  have h16 : Real.log (16 : ℝ) ≤ Real.log (G.n : ℝ) := Real.log_le_log (by norm_num) hnR
  have hlog2 : (0.693 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have heq : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  linarith

/-- Clause 1: the row bound `2000·n·(log n)³` at `m ≤ n·⌊log₂ n⌋²`, `n ≥ 16`. -/
theorem clause1 : ∀ (G : Graph) (s : Fin G.n), 16 ≤ G.n →
    Sparse ((1 : ℚ) / 1) ((2 : ℚ) / 1) G.n G.m →
    CorrectWithin p1 G s (2000 * Time ((1 : ℚ) / 1) ((3 : ℚ) / 1) ((0 : ℚ) / 1) G.n) := by
  intro G s hn hsp
  have htime : Time ((1 : ℚ) / 1) ((3 : ℚ) / 1) ((0 : ℚ) / 1) G.n
      = (G.n : ℝ) * (Real.log (G.n : ℝ)) ^ 3 := time_one_two_zero G.n
  have hsp' : (G.m : ℝ) ≤ (G.n : ℝ) * ((Nat.log 2 G.n : ℝ) * (Nat.log 2 G.n : ℝ)) := sparse_one_one.mp hsp
  have hmN : G.m ≤ G.n * ((Nat.log 2 G.n) * (Nat.log 2 G.n)) := by
    have h2 : ((G.m : ℝ) ≤ (G.n : ℝ) * ((Nat.log 2 G.n : ℝ) * (Nat.log 2 G.n : ℝ))) := hsp'
    have hcast : ((G.n * ((Nat.log 2 G.n) * (Nat.log 2 G.n)) : ℕ) : ℝ) =
        (G.n : ℝ) * ((Nat.log 2 G.n : ℝ) * (Nat.log 2 G.n : ℝ)) := by push_cast; ring
    rw [← hcast] at h2
    exact_mod_cast h2
  have hnR : (16 : ℝ) ≤ (G.n : ℝ) := by exact_mod_cast hn
  have hm3 : G.m + 2 ≤ 3 * G.n * ((Nat.log 2 G.n + 1) * (Nat.log 2 G.n + 1)) := by
    have hn1 : 1 ≤ G.n := by omega
    have hL1 : 1 ≤ Nat.log 2 G.n + 1 := by omega
    nlinarith [hmN]
  have hKc : Kc G ≤ 90 * Nat.log 2 G.n + 183 := Kc_le (G := G) hm3
  have hdiv : G.m / G.n ≤ (Nat.log 2 G.n) * (Nat.log 2 G.n) := Nat.div_le_of_le_mul hmN
  obtain ⟨fuel, r, hr, hsv, hc⟩ := prog_runs_dij (G := G) (s := s) hdiv
  refine ⟨fuel, r, hr, hsv, ?_⟩
  rw [htime]
  have hrk0 : rk 0 = 0 := rfl
  have hmul := Nat.mul_le_mul_right (2 * G.m + 3) hKc
  have hcostN : r.cost ≤ 4 * Nat.log 2 G.n + 9 * G.m + 4 * G.n + 37
      + (90 * Nat.log 2 G.n + 183) * (2 * G.m + 3) := by omega
  have hcostR : (r.cost : ℝ) ≤ ((4 * Nat.log 2 G.n + 9 * G.m + 4 * G.n + 37
      + (90 * Nat.log 2 G.n + 183) * (2 * G.m + 3) : ℕ) : ℝ) := by exact_mod_cast hcostN
  push_cast at hcostR
  have hspR : (G.m : ℝ) ≤ (G.n : ℝ) * (((Nat.log 2 G.n : ℝ)) * ((Nat.log 2 G.n : ℝ))) := hsp'
  exact le_trans hcostR (arith_clause1 hnR (log_ge (G := G) hn) (by positivity)
    (L_le_one_five hn) (by positivity) hspR)

/-- Clause 2: the polynomial fallback `2000·(n+1)(m+1)` on every graph. -/
theorem clause2 : ∀ (G : Graph) (s : Fin G.n),
    CorrectWithin p1 G s (2000 * ((G.n : ℝ) + 1) * ((G.m : ℝ) + 1)) := by
  intro G s
  have hnR : (0 : ℝ) ≤ (G.n : ℝ) := Nat.cast_nonneg _
  have hmR : (0 : ℝ) ≤ (G.m : ℝ) := Nat.cast_nonneg _
  have hL0 : (0 : ℝ) ≤ (Nat.log 2 G.n : ℝ) := by positivity
  have hLle : (Nat.log 2 G.n : ℝ) ≤ (G.n : ℝ) := Nat.cast_le.mpr (Nat.log_le_self 2 G.n)
  have hnpos : 0 < G.n := by have := s.isLt; omega
  by_cases hdiv : (Nat.log 2 G.n) * (Nat.log 2 G.n) < G.m / G.n
  · -- Bellman–Ford
    obtain ⟨fuel, r, hr, hsv, hc⟩ := prog_runs_bf (G := G) (s := s) hdiv
    refine ⟨fuel, r, hr, hsv, ?_⟩
    have hrk0 : rk 0 = 0 := rfl
    have hexp : (9 * G.m + 4) * G.n = 9 * G.m * G.n + 4 * G.n := by ring
    have hcostN : r.cost ≤ 4 * Nat.log 2 G.n + 9 * G.m * G.n + 6 * G.n + 13 := by omega
    have hcostR : (r.cost : ℝ) ≤ ((4 * Nat.log 2 G.n + 9 * G.m * G.n + 6 * G.n + 13 : ℕ) : ℝ) := by
      exact_mod_cast hcostN
    push_cast at hcostR
    exact le_trans hcostR (arith_clause2_bf hnR hmR hL0 hLle)
  · -- Dijkstra
    push_neg at hdiv
    have hmN : G.m < ((Nat.log 2 G.n) * (Nat.log 2 G.n) + 1) * G.n := by
      have h := Nat.div_lt_iff_lt_mul hnpos |>.mp (Nat.lt_succ_of_le hdiv)
      simpa [Nat.add_comm] using h
    have hm3 : G.m + 2 ≤ 3 * G.n * ((Nat.log 2 G.n + 1) * (Nat.log 2 G.n + 1)) := by
      nlinarith [hmN, hnpos, Nat.zero_le (Nat.log 2 G.n)]
    have hKc : Kc G ≤ 90 * Nat.log 2 G.n + 183 := Kc_le (G := G) hm3
    have hKcn : Kc G ≤ 90 * G.n + 183 := by
      have hLn : Nat.log 2 G.n ≤ G.n := Nat.log_le_self 2 G.n
      have := Nat.mul_le_mul_left 90 hLn
      omega
    obtain ⟨fuel, r, hr, hsv, hc⟩ := prog_runs_dij (G := G) (s := s) hdiv
    refine ⟨fuel, r, hr, hsv, ?_⟩
    have hrk0 : rk 0 = 0 := rfl
    have hmul := Nat.mul_le_mul_right (2 * G.m + 3) hKcn
    have hcostN : r.cost ≤ 4 * Nat.log 2 G.n + 9 * G.m + 4 * G.n + 37
        + (90 * G.n + 183) * (2 * G.m + 3) := by omega
    have hcostR : (r.cost : ℝ) ≤ ((4 * Nat.log 2 G.n + 9 * G.m + 4 * G.n + 37
        + (90 * G.n + 183) * (2 * G.m + 3) : ℕ) : ℝ) := by exact_mod_cast hcostN
    push_cast at hcostR
    exact le_trans hcostR (arith_clause2_dij hnR hmR hL0 hLle)

/-- **The row**: `Bound 1 2 1 3 0`. -/
theorem dijkstra_bound :
    Bound ((1 : ℚ) / 1) ((2 : ℚ) / 1) ((1 : ℚ) / 1) ((3 : ℚ) / 1) ((0 : ℚ) / 1) := by
  refine ⟨p1, ?_, 2000, by norm_num, 16, by norm_num, clause1, clause2⟩
  intro G s
  obtain ⟨f, r, hr, hs, _⟩ := clause2 G s
  exact ⟨f, r, hr, hs⟩

end Submission.DijkstraRow
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
