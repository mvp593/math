/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedContourDefs
namespace Astra.Rad
open CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
inductive Band where | near | bridge | middle deriving DecidableEq
open Band
def k : Band → ℕ | near | bridge => 26 | middle => 20
def C : Band → ℤ | near => 8409 | bridge => 7739 | middle => 6179
def M : Band → ℤ | near => 25694 | bridge => 33165 | middle => 69577
def rate : Band → ℚ | near => 10155/1000 | bridge => 10410/1000 | middle => 11151/1000

def Z : ℤ := 2^80
def distN (a : ℤ) (i : ℕ) : ℤ := 49*2^74+a^2-7*2^27*a*(2*(i:ℤ)-2048)
def boxN (i : ℕ) (a : ℤ) := max (distN a i) (distN a (i+1))
def pairN (i n : ℕ) := boxN i (unitAN.getD n 0) + boxN i (unitBN.getD n 0)
def L (d : ℤ) := let u := 49*2^76-d; min (295*u) (min (243*u+17*Z) (197*u+39*Z))
def den : ℤ := 29*256*10^7*Z
def mixN (b : Band) (d : ℤ) :=
  let x := 10^7*Z-C b*L d
  max (29*256*x) (20*256*x+9*225*Z*10^7)
def check (i : ℕ) : Bool :=
  let d := boxN i (2^40)
  let P := d^12 * ((List.range 106).map (pairN i)).prod * 8^192
  let R := Z^12*(2*Z)^106*7^192
  let chk (b : Band) := decide (P*(mixN b d)^116 ≤ (M b)^4*R*den^116)
  decide (P*(16*d)^116 ≤ (12635:ℤ)^4*R*(49*Z)^116 ∧
    chk near = true ∧ chk bridge = true ∧ chk middle = true)
set_option maxRecDepth 12000
set_option maxHeartbeats 0
theorem c0 : (List.range' 0 128).all check = true := by decide +kernel
theorem c1 : (List.range' 128 128).all check = true := by decide +kernel
theorem c2 : (List.range' 256 128).all check = true := by decide +kernel
theorem c3 : (List.range' 384 128).all check = true := by decide +kernel
theorem c4 : (List.range' 512 128).all check = true := by decide +kernel
theorem c5 : (List.range' 640 128).all check = true := by decide +kernel
theorem c6 : (List.range' 768 128).all check = true := by decide +kernel
theorem c7 : (List.range' 896 128).all check = true := by decide +kernel
theorem c8 : (List.range' 1024 128).all check = true := by decide +kernel
theorem c9 : (List.range' 1152 128).all check = true := by decide +kernel
theorem c10 : (List.range' 1280 128).all check = true := by decide +kernel
theorem c11 : (List.range' 1408 128).all check = true := by decide +kernel
theorem c12 : (List.range' 1536 128).all check = true := by decide +kernel
theorem c13 : (List.range' 1664 128).all check = true := by decide +kernel
theorem c14 : (List.range' 1792 128).all check = true := by decide +kernel
theorem c15 : (List.range' 1920 128).all check = true := by decide +kernel
theorem checked {i : ℕ} (hi : i < 2048) : check i = true := by
  have key : ∀ (a n : ℕ), (List.range' a n).all check = true →
      i ∈ List.range' a n → check i = true :=
    fun a n h mem => List.all_eq_true.mp h i mem
  by_cases h0: i < 128
  · exact key 0 128 c0 (List.mem_range'.mpr ⟨i - 0, by omega, by omega⟩)
  by_cases h1: i < 256
  · exact key 128 128 c1 (List.mem_range'.mpr ⟨i - 128, by omega, by omega⟩)
  by_cases h2: i < 384
  · exact key 256 128 c2 (List.mem_range'.mpr ⟨i - 256, by omega, by omega⟩)
  by_cases h3: i < 512
  · exact key 384 128 c3 (List.mem_range'.mpr ⟨i - 384, by omega, by omega⟩)
  by_cases h4: i < 640
  · exact key 512 128 c4 (List.mem_range'.mpr ⟨i - 512, by omega, by omega⟩)
  by_cases h5: i < 768
  · exact key 640 128 c5 (List.mem_range'.mpr ⟨i - 640, by omega, by omega⟩)
  by_cases h6: i < 896
  · exact key 768 128 c6 (List.mem_range'.mpr ⟨i - 768, by omega, by omega⟩)
  by_cases h7: i < 1024
  · exact key 896 128 c7 (List.mem_range'.mpr ⟨i - 896, by omega, by omega⟩)
  by_cases h8: i < 1152
  · exact key 1024 128 c8 (List.mem_range'.mpr ⟨i - 1024, by omega, by omega⟩)
  by_cases h9: i < 1280
  · exact key 1152 128 c9 (List.mem_range'.mpr ⟨i - 1152, by omega, by omega⟩)
  by_cases h10: i < 1408
  · exact key 1280 128 c10 (List.mem_range'.mpr ⟨i - 1280, by omega, by omega⟩)
  by_cases h11: i < 1536
  · exact key 1408 128 c11 (List.mem_range'.mpr ⟨i - 1408, by omega, by omega⟩)
  by_cases h12: i < 1664
  · exact key 1536 128 c12 (List.mem_range'.mpr ⟨i - 1536, by omega, by omega⟩)
  by_cases h13: i < 1792
  · exact key 1664 128 c13 (List.mem_range'.mpr ⟨i - 1664, by omega, by omega⟩)
  by_cases h14: i < 1920
  · exact key 1792 128 c14 (List.mem_range'.mpr ⟨i - 1792, by omega, by omega⟩)
  exact key 1920 128 c15 (List.mem_range'.mpr ⟨i - 1920, by omega, by omega⟩)
#print axioms Astra.Rad.checked
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
