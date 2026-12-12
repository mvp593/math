/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.CatalanMeasure.GenD.Signed.RouteI.ShiftedContourDefs
namespace Astra.Rad
open CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
inductive Band where | near | bridge | middle deriving DecidableEq
open Band
def k : Band → ℕ | near | bridge => 26 | middle => 20
def C : Band → ℤ | near => 8409 | bridge => 7739 | middle => 6179
def M : Band → ℤ | near => 25211 | bridge => 32564 | middle => 68494
def rate : Band → ℚ | near => 10136/1000 | bridge => 10391/1000 | middle => 11135/1000

def Z : ℤ := 2^80
def distN (a : ℤ) (i : ℕ) : ℤ := 49*2^74+a^2-7*2^24*a*(2*(i:ℤ)-16384)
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
  decide (P*(16*d)^116 ≤ (12338:ℤ)^4*R*(49*Z)^116 ∧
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
theorem c16 : (List.range' 2048 128).all check = true := by decide +kernel
theorem c17 : (List.range' 2176 128).all check = true := by decide +kernel
theorem c18 : (List.range' 2304 128).all check = true := by decide +kernel
theorem c19 : (List.range' 2432 128).all check = true := by decide +kernel
theorem c20 : (List.range' 2560 128).all check = true := by decide +kernel
theorem c21 : (List.range' 2688 128).all check = true := by decide +kernel
theorem c22 : (List.range' 2816 128).all check = true := by decide +kernel
theorem c23 : (List.range' 2944 128).all check = true := by decide +kernel
theorem c24 : (List.range' 3072 128).all check = true := by decide +kernel
theorem c25 : (List.range' 3200 128).all check = true := by decide +kernel
theorem c26 : (List.range' 3328 128).all check = true := by decide +kernel
theorem c27 : (List.range' 3456 128).all check = true := by decide +kernel
theorem c28 : (List.range' 3584 128).all check = true := by decide +kernel
theorem c29 : (List.range' 3712 128).all check = true := by decide +kernel
theorem c30 : (List.range' 3840 128).all check = true := by decide +kernel
theorem c31 : (List.range' 3968 128).all check = true := by decide +kernel
theorem c32 : (List.range' 4096 128).all check = true := by decide +kernel
theorem c33 : (List.range' 4224 128).all check = true := by decide +kernel
theorem c34 : (List.range' 4352 128).all check = true := by decide +kernel
theorem c35 : (List.range' 4480 128).all check = true := by decide +kernel
theorem c36 : (List.range' 4608 128).all check = true := by decide +kernel
theorem c37 : (List.range' 4736 128).all check = true := by decide +kernel
theorem c38 : (List.range' 4864 128).all check = true := by decide +kernel
theorem c39 : (List.range' 4992 128).all check = true := by decide +kernel
theorem c40 : (List.range' 5120 128).all check = true := by decide +kernel
theorem c41 : (List.range' 5248 128).all check = true := by decide +kernel
theorem c42 : (List.range' 5376 128).all check = true := by decide +kernel
theorem c43 : (List.range' 5504 128).all check = true := by decide +kernel
theorem c44 : (List.range' 5632 128).all check = true := by decide +kernel
theorem c45 : (List.range' 5760 128).all check = true := by decide +kernel
theorem c46 : (List.range' 5888 128).all check = true := by decide +kernel
theorem c47 : (List.range' 6016 128).all check = true := by decide +kernel
theorem c48 : (List.range' 6144 128).all check = true := by decide +kernel
theorem c49 : (List.range' 6272 128).all check = true := by decide +kernel
theorem c50 : (List.range' 6400 128).all check = true := by decide +kernel
theorem c51 : (List.range' 6528 128).all check = true := by decide +kernel
theorem c52 : (List.range' 6656 128).all check = true := by decide +kernel
theorem c53 : (List.range' 6784 128).all check = true := by decide +kernel
theorem c54 : (List.range' 6912 128).all check = true := by decide +kernel
theorem c55 : (List.range' 7040 128).all check = true := by decide +kernel
theorem c56 : (List.range' 7168 128).all check = true := by decide +kernel
theorem c57 : (List.range' 7296 128).all check = true := by decide +kernel
theorem c58 : (List.range' 7424 128).all check = true := by decide +kernel
theorem c59 : (List.range' 7552 128).all check = true := by decide +kernel
theorem c60 : (List.range' 7680 128).all check = true := by decide +kernel
theorem c61 : (List.range' 7808 128).all check = true := by decide +kernel
theorem c62 : (List.range' 7936 128).all check = true := by decide +kernel
theorem c63 : (List.range' 8064 128).all check = true := by decide +kernel
theorem c64 : (List.range' 8192 128).all check = true := by decide +kernel
theorem c65 : (List.range' 8320 128).all check = true := by decide +kernel
theorem c66 : (List.range' 8448 128).all check = true := by decide +kernel
theorem c67 : (List.range' 8576 128).all check = true := by decide +kernel
theorem c68 : (List.range' 8704 128).all check = true := by decide +kernel
theorem c69 : (List.range' 8832 128).all check = true := by decide +kernel
theorem c70 : (List.range' 8960 128).all check = true := by decide +kernel
theorem c71 : (List.range' 9088 128).all check = true := by decide +kernel
theorem c72 : (List.range' 9216 128).all check = true := by decide +kernel
theorem c73 : (List.range' 9344 128).all check = true := by decide +kernel
theorem c74 : (List.range' 9472 128).all check = true := by decide +kernel
theorem c75 : (List.range' 9600 128).all check = true := by decide +kernel
theorem c76 : (List.range' 9728 128).all check = true := by decide +kernel
theorem c77 : (List.range' 9856 128).all check = true := by decide +kernel
theorem c78 : (List.range' 9984 128).all check = true := by decide +kernel
theorem c79 : (List.range' 10112 128).all check = true := by decide +kernel
theorem c80 : (List.range' 10240 128).all check = true := by decide +kernel
theorem c81 : (List.range' 10368 128).all check = true := by decide +kernel
theorem c82 : (List.range' 10496 128).all check = true := by decide +kernel
theorem c83 : (List.range' 10624 128).all check = true := by decide +kernel
theorem c84 : (List.range' 10752 128).all check = true := by decide +kernel
theorem c85 : (List.range' 10880 128).all check = true := by decide +kernel
theorem c86 : (List.range' 11008 128).all check = true := by decide +kernel
theorem c87 : (List.range' 11136 128).all check = true := by decide +kernel
theorem c88 : (List.range' 11264 128).all check = true := by decide +kernel
theorem c89 : (List.range' 11392 128).all check = true := by decide +kernel
theorem c90 : (List.range' 11520 128).all check = true := by decide +kernel
theorem c91 : (List.range' 11648 128).all check = true := by decide +kernel
theorem c92 : (List.range' 11776 128).all check = true := by decide +kernel
theorem c93 : (List.range' 11904 128).all check = true := by decide +kernel
theorem c94 : (List.range' 12032 128).all check = true := by decide +kernel
theorem c95 : (List.range' 12160 128).all check = true := by decide +kernel
theorem c96 : (List.range' 12288 128).all check = true := by decide +kernel
theorem c97 : (List.range' 12416 128).all check = true := by decide +kernel
theorem c98 : (List.range' 12544 128).all check = true := by decide +kernel
theorem c99 : (List.range' 12672 128).all check = true := by decide +kernel
theorem c100 : (List.range' 12800 128).all check = true := by decide +kernel
theorem c101 : (List.range' 12928 128).all check = true := by decide +kernel
theorem c102 : (List.range' 13056 128).all check = true := by decide +kernel
theorem c103 : (List.range' 13184 128).all check = true := by decide +kernel
theorem c104 : (List.range' 13312 128).all check = true := by decide +kernel
theorem c105 : (List.range' 13440 128).all check = true := by decide +kernel
theorem c106 : (List.range' 13568 128).all check = true := by decide +kernel
theorem c107 : (List.range' 13696 128).all check = true := by decide +kernel
theorem c108 : (List.range' 13824 128).all check = true := by decide +kernel
theorem c109 : (List.range' 13952 128).all check = true := by decide +kernel
theorem c110 : (List.range' 14080 128).all check = true := by decide +kernel
theorem c111 : (List.range' 14208 128).all check = true := by decide +kernel
theorem c112 : (List.range' 14336 128).all check = true := by decide +kernel
theorem c113 : (List.range' 14464 128).all check = true := by decide +kernel
theorem c114 : (List.range' 14592 128).all check = true := by decide +kernel
theorem c115 : (List.range' 14720 128).all check = true := by decide +kernel
theorem c116 : (List.range' 14848 128).all check = true := by decide +kernel
theorem c117 : (List.range' 14976 128).all check = true := by decide +kernel
theorem c118 : (List.range' 15104 128).all check = true := by decide +kernel
theorem c119 : (List.range' 15232 128).all check = true := by decide +kernel
theorem c120 : (List.range' 15360 128).all check = true := by decide +kernel
theorem c121 : (List.range' 15488 128).all check = true := by decide +kernel
theorem c122 : (List.range' 15616 128).all check = true := by decide +kernel
theorem c123 : (List.range' 15744 128).all check = true := by decide +kernel
theorem c124 : (List.range' 15872 128).all check = true := by decide +kernel
theorem c125 : (List.range' 16000 128).all check = true := by decide +kernel
theorem c126 : (List.range' 16128 128).all check = true := by decide +kernel
theorem c127 : (List.range' 16256 128).all check = true := by decide +kernel
theorem checked {i : ℕ} (hi : i < 16384) : check i = true := by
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
  by_cases h15: i < 2048
  · exact key 1920 128 c15 (List.mem_range'.mpr ⟨i - 1920, by omega, by omega⟩)
  by_cases h16: i < 2176
  · exact key 2048 128 c16 (List.mem_range'.mpr ⟨i - 2048, by omega, by omega⟩)
  by_cases h17: i < 2304
  · exact key 2176 128 c17 (List.mem_range'.mpr ⟨i - 2176, by omega, by omega⟩)
  by_cases h18: i < 2432
  · exact key 2304 128 c18 (List.mem_range'.mpr ⟨i - 2304, by omega, by omega⟩)
  by_cases h19: i < 2560
  · exact key 2432 128 c19 (List.mem_range'.mpr ⟨i - 2432, by omega, by omega⟩)
  by_cases h20: i < 2688
  · exact key 2560 128 c20 (List.mem_range'.mpr ⟨i - 2560, by omega, by omega⟩)
  by_cases h21: i < 2816
  · exact key 2688 128 c21 (List.mem_range'.mpr ⟨i - 2688, by omega, by omega⟩)
  by_cases h22: i < 2944
  · exact key 2816 128 c22 (List.mem_range'.mpr ⟨i - 2816, by omega, by omega⟩)
  by_cases h23: i < 3072
  · exact key 2944 128 c23 (List.mem_range'.mpr ⟨i - 2944, by omega, by omega⟩)
  by_cases h24: i < 3200
  · exact key 3072 128 c24 (List.mem_range'.mpr ⟨i - 3072, by omega, by omega⟩)
  by_cases h25: i < 3328
  · exact key 3200 128 c25 (List.mem_range'.mpr ⟨i - 3200, by omega, by omega⟩)
  by_cases h26: i < 3456
  · exact key 3328 128 c26 (List.mem_range'.mpr ⟨i - 3328, by omega, by omega⟩)
  by_cases h27: i < 3584
  · exact key 3456 128 c27 (List.mem_range'.mpr ⟨i - 3456, by omega, by omega⟩)
  by_cases h28: i < 3712
  · exact key 3584 128 c28 (List.mem_range'.mpr ⟨i - 3584, by omega, by omega⟩)
  by_cases h29: i < 3840
  · exact key 3712 128 c29 (List.mem_range'.mpr ⟨i - 3712, by omega, by omega⟩)
  by_cases h30: i < 3968
  · exact key 3840 128 c30 (List.mem_range'.mpr ⟨i - 3840, by omega, by omega⟩)
  by_cases h31: i < 4096
  · exact key 3968 128 c31 (List.mem_range'.mpr ⟨i - 3968, by omega, by omega⟩)
  by_cases h32: i < 4224
  · exact key 4096 128 c32 (List.mem_range'.mpr ⟨i - 4096, by omega, by omega⟩)
  by_cases h33: i < 4352
  · exact key 4224 128 c33 (List.mem_range'.mpr ⟨i - 4224, by omega, by omega⟩)
  by_cases h34: i < 4480
  · exact key 4352 128 c34 (List.mem_range'.mpr ⟨i - 4352, by omega, by omega⟩)
  by_cases h35: i < 4608
  · exact key 4480 128 c35 (List.mem_range'.mpr ⟨i - 4480, by omega, by omega⟩)
  by_cases h36: i < 4736
  · exact key 4608 128 c36 (List.mem_range'.mpr ⟨i - 4608, by omega, by omega⟩)
  by_cases h37: i < 4864
  · exact key 4736 128 c37 (List.mem_range'.mpr ⟨i - 4736, by omega, by omega⟩)
  by_cases h38: i < 4992
  · exact key 4864 128 c38 (List.mem_range'.mpr ⟨i - 4864, by omega, by omega⟩)
  by_cases h39: i < 5120
  · exact key 4992 128 c39 (List.mem_range'.mpr ⟨i - 4992, by omega, by omega⟩)
  by_cases h40: i < 5248
  · exact key 5120 128 c40 (List.mem_range'.mpr ⟨i - 5120, by omega, by omega⟩)
  by_cases h41: i < 5376
  · exact key 5248 128 c41 (List.mem_range'.mpr ⟨i - 5248, by omega, by omega⟩)
  by_cases h42: i < 5504
  · exact key 5376 128 c42 (List.mem_range'.mpr ⟨i - 5376, by omega, by omega⟩)
  by_cases h43: i < 5632
  · exact key 5504 128 c43 (List.mem_range'.mpr ⟨i - 5504, by omega, by omega⟩)
  by_cases h44: i < 5760
  · exact key 5632 128 c44 (List.mem_range'.mpr ⟨i - 5632, by omega, by omega⟩)
  by_cases h45: i < 5888
  · exact key 5760 128 c45 (List.mem_range'.mpr ⟨i - 5760, by omega, by omega⟩)
  by_cases h46: i < 6016
  · exact key 5888 128 c46 (List.mem_range'.mpr ⟨i - 5888, by omega, by omega⟩)
  by_cases h47: i < 6144
  · exact key 6016 128 c47 (List.mem_range'.mpr ⟨i - 6016, by omega, by omega⟩)
  by_cases h48: i < 6272
  · exact key 6144 128 c48 (List.mem_range'.mpr ⟨i - 6144, by omega, by omega⟩)
  by_cases h49: i < 6400
  · exact key 6272 128 c49 (List.mem_range'.mpr ⟨i - 6272, by omega, by omega⟩)
  by_cases h50: i < 6528
  · exact key 6400 128 c50 (List.mem_range'.mpr ⟨i - 6400, by omega, by omega⟩)
  by_cases h51: i < 6656
  · exact key 6528 128 c51 (List.mem_range'.mpr ⟨i - 6528, by omega, by omega⟩)
  by_cases h52: i < 6784
  · exact key 6656 128 c52 (List.mem_range'.mpr ⟨i - 6656, by omega, by omega⟩)
  by_cases h53: i < 6912
  · exact key 6784 128 c53 (List.mem_range'.mpr ⟨i - 6784, by omega, by omega⟩)
  by_cases h54: i < 7040
  · exact key 6912 128 c54 (List.mem_range'.mpr ⟨i - 6912, by omega, by omega⟩)
  by_cases h55: i < 7168
  · exact key 7040 128 c55 (List.mem_range'.mpr ⟨i - 7040, by omega, by omega⟩)
  by_cases h56: i < 7296
  · exact key 7168 128 c56 (List.mem_range'.mpr ⟨i - 7168, by omega, by omega⟩)
  by_cases h57: i < 7424
  · exact key 7296 128 c57 (List.mem_range'.mpr ⟨i - 7296, by omega, by omega⟩)
  by_cases h58: i < 7552
  · exact key 7424 128 c58 (List.mem_range'.mpr ⟨i - 7424, by omega, by omega⟩)
  by_cases h59: i < 7680
  · exact key 7552 128 c59 (List.mem_range'.mpr ⟨i - 7552, by omega, by omega⟩)
  by_cases h60: i < 7808
  · exact key 7680 128 c60 (List.mem_range'.mpr ⟨i - 7680, by omega, by omega⟩)
  by_cases h61: i < 7936
  · exact key 7808 128 c61 (List.mem_range'.mpr ⟨i - 7808, by omega, by omega⟩)
  by_cases h62: i < 8064
  · exact key 7936 128 c62 (List.mem_range'.mpr ⟨i - 7936, by omega, by omega⟩)
  by_cases h63: i < 8192
  · exact key 8064 128 c63 (List.mem_range'.mpr ⟨i - 8064, by omega, by omega⟩)
  by_cases h64: i < 8320
  · exact key 8192 128 c64 (List.mem_range'.mpr ⟨i - 8192, by omega, by omega⟩)
  by_cases h65: i < 8448
  · exact key 8320 128 c65 (List.mem_range'.mpr ⟨i - 8320, by omega, by omega⟩)
  by_cases h66: i < 8576
  · exact key 8448 128 c66 (List.mem_range'.mpr ⟨i - 8448, by omega, by omega⟩)
  by_cases h67: i < 8704
  · exact key 8576 128 c67 (List.mem_range'.mpr ⟨i - 8576, by omega, by omega⟩)
  by_cases h68: i < 8832
  · exact key 8704 128 c68 (List.mem_range'.mpr ⟨i - 8704, by omega, by omega⟩)
  by_cases h69: i < 8960
  · exact key 8832 128 c69 (List.mem_range'.mpr ⟨i - 8832, by omega, by omega⟩)
  by_cases h70: i < 9088
  · exact key 8960 128 c70 (List.mem_range'.mpr ⟨i - 8960, by omega, by omega⟩)
  by_cases h71: i < 9216
  · exact key 9088 128 c71 (List.mem_range'.mpr ⟨i - 9088, by omega, by omega⟩)
  by_cases h72: i < 9344
  · exact key 9216 128 c72 (List.mem_range'.mpr ⟨i - 9216, by omega, by omega⟩)
  by_cases h73: i < 9472
  · exact key 9344 128 c73 (List.mem_range'.mpr ⟨i - 9344, by omega, by omega⟩)
  by_cases h74: i < 9600
  · exact key 9472 128 c74 (List.mem_range'.mpr ⟨i - 9472, by omega, by omega⟩)
  by_cases h75: i < 9728
  · exact key 9600 128 c75 (List.mem_range'.mpr ⟨i - 9600, by omega, by omega⟩)
  by_cases h76: i < 9856
  · exact key 9728 128 c76 (List.mem_range'.mpr ⟨i - 9728, by omega, by omega⟩)
  by_cases h77: i < 9984
  · exact key 9856 128 c77 (List.mem_range'.mpr ⟨i - 9856, by omega, by omega⟩)
  by_cases h78: i < 10112
  · exact key 9984 128 c78 (List.mem_range'.mpr ⟨i - 9984, by omega, by omega⟩)
  by_cases h79: i < 10240
  · exact key 10112 128 c79 (List.mem_range'.mpr ⟨i - 10112, by omega, by omega⟩)
  by_cases h80: i < 10368
  · exact key 10240 128 c80 (List.mem_range'.mpr ⟨i - 10240, by omega, by omega⟩)
  by_cases h81: i < 10496
  · exact key 10368 128 c81 (List.mem_range'.mpr ⟨i - 10368, by omega, by omega⟩)
  by_cases h82: i < 10624
  · exact key 10496 128 c82 (List.mem_range'.mpr ⟨i - 10496, by omega, by omega⟩)
  by_cases h83: i < 10752
  · exact key 10624 128 c83 (List.mem_range'.mpr ⟨i - 10624, by omega, by omega⟩)
  by_cases h84: i < 10880
  · exact key 10752 128 c84 (List.mem_range'.mpr ⟨i - 10752, by omega, by omega⟩)
  by_cases h85: i < 11008
  · exact key 10880 128 c85 (List.mem_range'.mpr ⟨i - 10880, by omega, by omega⟩)
  by_cases h86: i < 11136
  · exact key 11008 128 c86 (List.mem_range'.mpr ⟨i - 11008, by omega, by omega⟩)
  by_cases h87: i < 11264
  · exact key 11136 128 c87 (List.mem_range'.mpr ⟨i - 11136, by omega, by omega⟩)
  by_cases h88: i < 11392
  · exact key 11264 128 c88 (List.mem_range'.mpr ⟨i - 11264, by omega, by omega⟩)
  by_cases h89: i < 11520
  · exact key 11392 128 c89 (List.mem_range'.mpr ⟨i - 11392, by omega, by omega⟩)
  by_cases h90: i < 11648
  · exact key 11520 128 c90 (List.mem_range'.mpr ⟨i - 11520, by omega, by omega⟩)
  by_cases h91: i < 11776
  · exact key 11648 128 c91 (List.mem_range'.mpr ⟨i - 11648, by omega, by omega⟩)
  by_cases h92: i < 11904
  · exact key 11776 128 c92 (List.mem_range'.mpr ⟨i - 11776, by omega, by omega⟩)
  by_cases h93: i < 12032
  · exact key 11904 128 c93 (List.mem_range'.mpr ⟨i - 11904, by omega, by omega⟩)
  by_cases h94: i < 12160
  · exact key 12032 128 c94 (List.mem_range'.mpr ⟨i - 12032, by omega, by omega⟩)
  by_cases h95: i < 12288
  · exact key 12160 128 c95 (List.mem_range'.mpr ⟨i - 12160, by omega, by omega⟩)
  by_cases h96: i < 12416
  · exact key 12288 128 c96 (List.mem_range'.mpr ⟨i - 12288, by omega, by omega⟩)
  by_cases h97: i < 12544
  · exact key 12416 128 c97 (List.mem_range'.mpr ⟨i - 12416, by omega, by omega⟩)
  by_cases h98: i < 12672
  · exact key 12544 128 c98 (List.mem_range'.mpr ⟨i - 12544, by omega, by omega⟩)
  by_cases h99: i < 12800
  · exact key 12672 128 c99 (List.mem_range'.mpr ⟨i - 12672, by omega, by omega⟩)
  by_cases h100: i < 12928
  · exact key 12800 128 c100 (List.mem_range'.mpr ⟨i - 12800, by omega, by omega⟩)
  by_cases h101: i < 13056
  · exact key 12928 128 c101 (List.mem_range'.mpr ⟨i - 12928, by omega, by omega⟩)
  by_cases h102: i < 13184
  · exact key 13056 128 c102 (List.mem_range'.mpr ⟨i - 13056, by omega, by omega⟩)
  by_cases h103: i < 13312
  · exact key 13184 128 c103 (List.mem_range'.mpr ⟨i - 13184, by omega, by omega⟩)
  by_cases h104: i < 13440
  · exact key 13312 128 c104 (List.mem_range'.mpr ⟨i - 13312, by omega, by omega⟩)
  by_cases h105: i < 13568
  · exact key 13440 128 c105 (List.mem_range'.mpr ⟨i - 13440, by omega, by omega⟩)
  by_cases h106: i < 13696
  · exact key 13568 128 c106 (List.mem_range'.mpr ⟨i - 13568, by omega, by omega⟩)
  by_cases h107: i < 13824
  · exact key 13696 128 c107 (List.mem_range'.mpr ⟨i - 13696, by omega, by omega⟩)
  by_cases h108: i < 13952
  · exact key 13824 128 c108 (List.mem_range'.mpr ⟨i - 13824, by omega, by omega⟩)
  by_cases h109: i < 14080
  · exact key 13952 128 c109 (List.mem_range'.mpr ⟨i - 13952, by omega, by omega⟩)
  by_cases h110: i < 14208
  · exact key 14080 128 c110 (List.mem_range'.mpr ⟨i - 14080, by omega, by omega⟩)
  by_cases h111: i < 14336
  · exact key 14208 128 c111 (List.mem_range'.mpr ⟨i - 14208, by omega, by omega⟩)
  by_cases h112: i < 14464
  · exact key 14336 128 c112 (List.mem_range'.mpr ⟨i - 14336, by omega, by omega⟩)
  by_cases h113: i < 14592
  · exact key 14464 128 c113 (List.mem_range'.mpr ⟨i - 14464, by omega, by omega⟩)
  by_cases h114: i < 14720
  · exact key 14592 128 c114 (List.mem_range'.mpr ⟨i - 14592, by omega, by omega⟩)
  by_cases h115: i < 14848
  · exact key 14720 128 c115 (List.mem_range'.mpr ⟨i - 14720, by omega, by omega⟩)
  by_cases h116: i < 14976
  · exact key 14848 128 c116 (List.mem_range'.mpr ⟨i - 14848, by omega, by omega⟩)
  by_cases h117: i < 15104
  · exact key 14976 128 c117 (List.mem_range'.mpr ⟨i - 14976, by omega, by omega⟩)
  by_cases h118: i < 15232
  · exact key 15104 128 c118 (List.mem_range'.mpr ⟨i - 15104, by omega, by omega⟩)
  by_cases h119: i < 15360
  · exact key 15232 128 c119 (List.mem_range'.mpr ⟨i - 15232, by omega, by omega⟩)
  by_cases h120: i < 15488
  · exact key 15360 128 c120 (List.mem_range'.mpr ⟨i - 15360, by omega, by omega⟩)
  by_cases h121: i < 15616
  · exact key 15488 128 c121 (List.mem_range'.mpr ⟨i - 15488, by omega, by omega⟩)
  by_cases h122: i < 15744
  · exact key 15616 128 c122 (List.mem_range'.mpr ⟨i - 15616, by omega, by omega⟩)
  by_cases h123: i < 15872
  · exact key 15744 128 c123 (List.mem_range'.mpr ⟨i - 15744, by omega, by omega⟩)
  by_cases h124: i < 16000
  · exact key 15872 128 c124 (List.mem_range'.mpr ⟨i - 15872, by omega, by omega⟩)
  by_cases h125: i < 16128
  · exact key 16000 128 c125 (List.mem_range'.mpr ⟨i - 16000, by omega, by omega⟩)
  by_cases h126: i < 16256
  · exact key 16128 128 c126 (List.mem_range'.mpr ⟨i - 16128, by omega, by omega⟩)
  exact key 16256 128 c127 (List.mem_range'.mpr ⟨i - 16256, by omega, by omega⟩)
#print axioms Astra.Rad.checked
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
