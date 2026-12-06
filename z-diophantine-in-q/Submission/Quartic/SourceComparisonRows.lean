/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceRatioRows

/-! Exact biquadratic rows for the four scaled translated numerator charts,
including the stored square of each alternate reciprocal abscissa. -/
namespace Quartic.SourceComparison
noncomputable section

private def hj (k : Fin 4) (j : Fin 4) : Fin 258 := ⟨4 * k.val + j.val + 1, by omega⟩
private def xx (k : Fin 4) (j : Fin 2) : Fin 258 := ⟨2 * k.val + j.val + 46, by omega⟩
/-- Coordinates of the two coefficients of the alternate reciprocal square. -/
def yy (k : Fin 4) (j : Fin 2) : Fin 258 := ⟨86 + 2 * k.val + j.val, by omega⟩
private def scale (k : Fin 4) : ℤ := if k = 2 then 2 else 1

def fSquare (x : Fin 258 → ℚ) (k : Fin 4) := sourcePair (x (yy k 0)) (2 * x (yy k 1))

def chartRow (k : Fin 4) (j : Fin 8) : Fin 230 := ⟨120 + 8 * k.val + j.val, by omega⟩
def fSquareRow (k : Fin 4) (j : Fin 2) : Fin 230 := ⟨22 + 4 * k.val + j.val, by omega⟩

private def chartRaw0 (k : Fin 4) : Raw 258 :=
  [(([hj k 0, vi k 2], 0), 1), (([hj k 1, vi k 3], 0), 2),
   (([hj k 2, vi k 0], 0), -1), (([hj k 3, vi k 1], 0), -2),
   (([vi k 0, qwk k 2], 0), -11), (([vi k 0, qwk k 3], 0), 12),
   (([vi k 1, qwk k 2], 0), 12), (([vi k 1, qwk k 3], 0), -22),
   (([xx k 0, qwk k 0], 0), -scale k), (([xx k 1, qwk k 1], 0), -4)]

private def chartRaw1 (k : Fin 4) : Raw 258 :=
  [(([hj k 0, vi k 3], 0), 1), (([hj k 1, vi k 2], 0), 1),
   (([hj k 2, vi k 1], 0), -1), (([hj k 3, vi k 0], 0), -1),
   (([vi k 0, qwk k 2], 0), 6), (([vi k 0, qwk k 3], 0), -11),
   (([vi k 1, qwk k 2], 0), -11), (([vi k 1, qwk k 3], 0), 12),
   (([xx k 0, qwk k 1], 0), -scale k), (([xx k 1, qwk k 0], 0), -2)]

private def chartRaw2 (k : Fin 4) : Raw 258 :=
  [(([hj k 0, qwk k 4], 0), 1), (([hj k 1, qwk k 5], 0), 2),
   (([hj k 2, qwk k 0], 0), 1), (([hj k 3, qwk k 1], 0), 2),
   (([vi k 0, xx k 0], 0), scale k), (([vi k 1, xx k 1], 0), 4),
   (([qwk k 0, qwk k 2], 0), 11), (([qwk k 0, qwk k 3], 0), -12),
   (([qwk k 1, qwk k 2], 0), -12), (([qwk k 1, qwk k 3], 0), 22)]

private def chartRaw3 (k : Fin 4) : Raw 258 :=
  [(([hj k 0, qwk k 5], 0), 1), (([hj k 1, qwk k 4], 0), 1),
   (([hj k 2, qwk k 1], 0), 1), (([hj k 3, qwk k 0], 0), 1),
   (([vi k 0, xx k 1], 0), 2), (([vi k 1, xx k 0], 0), scale k),
   (([qwk k 0, qwk k 2], 0), -6), (([qwk k 0, qwk k 3], 0), 11),
   (([qwk k 1, qwk k 2], 0), 11), (([qwk k 1, qwk k 3], 0), -12)]

private def chartRaw4 (k : Fin 4) : Raw 258 :=
  [(([vi k 0, qwk k 0], 0), 1), (([vi k 1, qwk k 1], 0), 2),
   (([xx k 0, qwk k 2], 0), -scale k), (([xx k 1, qwk k 3], 0), -4)]

private def chartRaw5 (k : Fin 4) : Raw 258 :=
  [(([vi k 0, qwk k 1], 0), 1), (([vi k 1, qwk k 0], 0), 1),
   (([xx k 0, qwk k 3], 0), -scale k), (([xx k 1, qwk k 2], 0), -2)]

private def chartRaw6 (k : Fin 4) : Raw 258 :=
  [(([], 0), 1), (([hj k 2, qwk k 2], 0), -2), (([hj k 3, qwk k 3], 0), -4),
   (([vi k 0, vi k 0], 0), -1), (([vi k 1, vi k 1], 0), -2),
   (([qwk k 0, qwk k 0], 0), -1), (([qwk k 1, qwk k 1], 0), -2),
   (([qwk k 2, qwk k 2], 0), -11), (([qwk k 2, qwk k 3], 0), 24),
   (([qwk k 3, qwk k 3], 0), -22)]

private def chartRaw7 (k : Fin 4) : Raw 258 :=
  [(([hj k 2, qwk k 3], 0), 1), (([hj k 3, qwk k 2], 0), 1),
   (([vi k 0, vi k 1], 0), 1), (([qwk k 0, qwk k 1], 0), 1),
   (([qwk k 2, qwk k 2], 0), -3), (([qwk k 2, qwk k 3], 0), 11),
   (([qwk k 3, qwk k 3], 0), -6)]

private def fSquareRaw0 (k : Fin 4) : Raw 258 :=
  [(([xx k 0], 0), scale k), (([xx k 0, yy k 0], 0), -11 * scale k),
   (([xx k 0, yy k 1], 0), 24 * scale k), (([xx k 1, yy k 0], 0), 24),
   (([xx k 1, yy k 1], 0), -88), (([qwk k 4, qwk k 4], 0), -1),
   (([qwk k 5, qwk k 5], 0), -2)]

private def fSquareRaw1 (k : Fin 4) : Raw 258 :=
  [(([xx k 0, yy k 0], 0), 3 * scale k), (([xx k 0, yy k 1], 0), -11 * scale k),
   (([xx k 1], 0), 1), (([xx k 1, yy k 0], 0), -11),
   (([xx k 1, yy k 1], 0), 24), (([qwk k 4, qwk k 5], 0), -1)]

private def chartRaw (k : Fin 4) (j : Fin 8) : Raw 258 :=
  ![chartRaw0 k, chartRaw1 k, chartRaw2 k, chartRaw3 k,
    chartRaw4 k, chartRaw5 k, chartRaw6 k, chartRaw7 k] j

private theorem chart_at (k : Fin 4) (j : Fin 8) : sourceRowAt (chartRow k j) = chartRaw k j := by
  fin_cases k <;> fin_cases j <;> rfl
private theorem square_at₀ (k : Fin 4) : sourceRowAt (fSquareRow k 0) = fSquareRaw0 k := by
  fin_cases k <;> rfl
private theorem square_at₁ (k : Fin 4) : sourceRowAt (fSquareRow k 1) = fSquareRaw1 k := by
  fin_cases k <;> rfl

private theorem chart_h (x : Fin 258 → ℚ) (k : Fin 4) :
    (sourceBasicChart x k).H = sourcePair (x (hj k 0)) (x (hj k 1)) := rfl
private theorem chart_j (x : Fin 258 → ℚ) (k : Fin 4) :
    (sourceBasicChart x k).J = sourcePair (x (hj k 2)) (x (hj k 3)) := rfl
private theorem chart_x (x : Fin 258 → ℚ) (k : Fin 4) :
    (sourceBasicChart x k).X = sourcePair (scale k * x (xx k 0)) (2 * x (xx k 1)) := rfl
private theorem d_pair : sourceD = sourcePair 11 (-6) := by
  unfold sourceD sourcePair
  push_cast
  norm_num
  ring
private theorem one_pair : (1 : SourceField) = sourcePair 1 0 := by simp [sourcePair]
private theorem two_pair : (2 : SourceField) = sourcePair 2 0 := by simp [sourcePair]

/-- The field equations of the scaled biquadratic chart. The names `a,b,c`
refer to the base point `(c,a*b)`, with `a²=c` and `b²=c²-D`. -/
structure Equations (a b c v q w i k : SourceField) : Prop where
  left : a * i = b * v + sourceD * v * w + c * q
  right : a * k + b * q + v * c + sourceD * q * w = 0
  cross : v * q = c * w
  conic : 1 = 2 * b * w + v ^ 2 + q ^ 2 + sourceD * w ^ 2

abbrev chartEquations (x : Fin 258 → ℚ) (k : Fin 4) :=
  Equations (sourceBasicChart x k).H (sourceBasicChart x k).J (sourceBasicChart x k).X
    (V x k) (Q x k) (W x k) (I x k) (K x k)

private abbrev rowValue (c : ℚ) (x : Fin 258 → ℚ) (k : Fin 4) (j : Fin 8) :=
  tableEval c x (sourceRowAt (chartRow k j))

/-- Both directions for all 32 biquadratic rows, independently of other rows. -/
theorem chart_rows_iff (c : ℚ) (x : Fin 258 → ℚ) (k : Fin 4) :
    (∀ j : Fin 8, rowValue c x k j = 0) ↔ chartEquations x k := by
  let p := sourceBasicChart x k
  have eI : p.H * I x k - (p.J * V x k + sourceD * V x k * W x k + p.X * Q x k) =
      sourcePair (rowValue c x k 0) (rowValue c x k 1) := by
    simp only [p, rowValue, chart_at, chart_h, chart_j, chart_x, I, V, W, Q, d_pair,
      SourcePair.add, SourcePair.mul, SourcePair.sub]
    congr 1 <;> simp [chartRaw, chartRaw0, chartRaw1, tableEval, keyEval] <;> ring
  have eK : p.H * K x k + p.J * Q x k + V x k * p.X + sourceD * Q x k * W x k =
      sourcePair (rowValue c x k 2) (rowValue c x k 3) := by
    simp only [p, rowValue, chart_at, chart_h, chart_j, chart_x, K, V, W, Q, d_pair,
      SourcePair.add, SourcePair.mul]
    congr 1 <;> simp [chartRaw, chartRaw2, chartRaw3, tableEval, keyEval] <;> ring
  have eW : V x k * Q x k - p.X * W x k =
      sourcePair (rowValue c x k 4) (rowValue c x k 5) := by
    simp only [p, rowValue, chart_at, chart_x, V, W, Q, SourcePair.mul, SourcePair.sub]
    congr 1 <;> simp [chartRaw, chartRaw4, chartRaw5, tableEval, keyEval] <;> ring
  have eC : 1 - (2 * p.J * W x k + V x k ^ 2 + Q x k ^ 2 + sourceD * W x k ^ 2) =
      sourcePair (rowValue c x k 6) (-2 * rowValue c x k 7) := by
    simp only [p, rowValue, chart_at, chart_j, V, W, Q, d_pair, one_pair, two_pair,
      sourcePair_sq, SourcePair.add, SourcePair.mul, SourcePair.sub]
    congr 1 <;> simp [chartRaw, chartRaw6, chartRaw7, tableEval, keyEval] <;> ring
  have hI : _ := (sub_eq_zero.symm.trans ((congrArg (· = 0) eI).to_iff)).trans (SourcePair.eq_zero _ _)
  have hK : _ := ((congrArg (· = 0) eK).to_iff).trans (SourcePair.eq_zero _ _)
  have hW : _ := (sub_eq_zero.symm.trans ((congrArg (· = 0) eW).to_iff)).trans (SourcePair.eq_zero _ _)
  have hC : _ := (sub_eq_zero.symm.trans ((congrArg (· = 0) eC).to_iff)).trans (SourcePair.eq_zero _ _)
  simp only [mul_eq_zero, neg_eq_zero, OfNat.ofNat_ne_zero, false_or] at hC
  refine ⟨fun h => ⟨hI.mpr ⟨h 0, h 1⟩, hK.mpr ⟨h 2, h 3⟩,
    hW.mpr ⟨h 4, h 5⟩, hC.mpr ⟨h 6, h 7⟩⟩, fun h j => ?_⟩
  have hi := hI.mp h.left
  have hk := hK.mp h.right
  have hw := hW.mp h.cross
  have hc := hC.mp h.conic
  fin_cases j
  exacts [hi.1, hi.2, hk.1, hk.2, hw.1, hw.2, hc.1, hc.2]

/-- The eight alternate reciprocal-square rows, including the special T scaling. -/
theorem fSquare_rows_iff (c : ℚ) (x : Fin 258 → ℚ) (k : Fin 4) :
    (∀ j : Fin 2, tableEval c x (sourceRowAt (fSquareRow k j)) = 0) ↔
    (sourceBasicChart x k).X = sourceD * (sourceBasicChart x k).X * fSquare x k + K x k ^ 2 := by
  have he : (sourceBasicChart x k).X -
      (sourceD * (sourceBasicChart x k).X * fSquare x k + K x k ^ 2) =
      sourcePair (tableEval c x (sourceRowAt (fSquareRow k 0)))
        (2 * tableEval c x (sourceRowAt (fSquareRow k 1))) := by
    simp only [square_at₀, square_at₁, chart_x, fSquare, K, d_pair, sourcePair_sq,
      SourcePair.add, SourcePair.mul, SourcePair.sub]
    congr 1 <;> simp [fSquareRaw0, fSquareRaw1, tableEval, keyEval] <;> ring
  rw [← sub_eq_zero, he, SourcePair.eq_zero, mul_eq_zero, or_iff_right (by norm_num)]
  exact ⟨fun h => ⟨h 0, h 1⟩, fun h j => by fin_cases j; exact h.1; exact h.2⟩

end
end Quartic.SourceComparison
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
