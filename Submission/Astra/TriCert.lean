/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriMode
namespace Astra.Tri
open CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
def Z : ℤ := 2^80
def distN (a : ℤ) (i : ℕ) : ℤ := 51^2*2^68+a^2-51*2^20*a*(2*(i:ℤ)-32768)
def boxN (i : ℕ) (a : ℤ) := max (distN a i) (distN a (i+1))
def pairN (i n : ℕ) := boxN i (unitAN.getD n 0) + boxN i (unitBN.getD n 0)
def L (d : ℤ) := let u := 49*2^76-d; max 0 (min (5250*u-150*Z) (min (4950*u+23*Z) (4870*u+90*Z)))
def den : ℤ := 10^8*Z
def mixN (b : Mode) (d : ℤ) := max (89300000*Z) (den-A b*L d)
def check (i : ℕ) : Bool :=
  let d := boxN i (2^40)
  let P := d^12 * ((List.range 106).map (pairN i)).prod * 64^192
  let R := Z^12*(2*Z)^106*51^192
  decide (P*(16*d)^116 ≤ (14363:ℤ)^4*R*(49*Z)^116 ∧
    P*(mixN .low d)^232 ≤ (M .low)^4*R*den^232 ∧ P*(mixN .med d)^232 ≤ (M .med)^4*R*den^232)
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
theorem c128 : (List.range' 16384 128).all check = true := by decide +kernel
theorem c129 : (List.range' 16512 128).all check = true := by decide +kernel
theorem c130 : (List.range' 16640 128).all check = true := by decide +kernel
theorem c131 : (List.range' 16768 128).all check = true := by decide +kernel
theorem c132 : (List.range' 16896 128).all check = true := by decide +kernel
theorem c133 : (List.range' 17024 128).all check = true := by decide +kernel
theorem c134 : (List.range' 17152 128).all check = true := by decide +kernel
theorem c135 : (List.range' 17280 128).all check = true := by decide +kernel
theorem c136 : (List.range' 17408 128).all check = true := by decide +kernel
theorem c137 : (List.range' 17536 128).all check = true := by decide +kernel
theorem c138 : (List.range' 17664 128).all check = true := by decide +kernel
theorem c139 : (List.range' 17792 128).all check = true := by decide +kernel
theorem c140 : (List.range' 17920 128).all check = true := by decide +kernel
theorem c141 : (List.range' 18048 128).all check = true := by decide +kernel
theorem c142 : (List.range' 18176 128).all check = true := by decide +kernel
theorem c143 : (List.range' 18304 128).all check = true := by decide +kernel
theorem c144 : (List.range' 18432 128).all check = true := by decide +kernel
theorem c145 : (List.range' 18560 128).all check = true := by decide +kernel
theorem c146 : (List.range' 18688 128).all check = true := by decide +kernel
theorem c147 : (List.range' 18816 128).all check = true := by decide +kernel
theorem c148 : (List.range' 18944 128).all check = true := by decide +kernel
theorem c149 : (List.range' 19072 128).all check = true := by decide +kernel
theorem c150 : (List.range' 19200 128).all check = true := by decide +kernel
theorem c151 : (List.range' 19328 128).all check = true := by decide +kernel
theorem c152 : (List.range' 19456 128).all check = true := by decide +kernel
theorem c153 : (List.range' 19584 128).all check = true := by decide +kernel
theorem c154 : (List.range' 19712 128).all check = true := by decide +kernel
theorem c155 : (List.range' 19840 128).all check = true := by decide +kernel
theorem c156 : (List.range' 19968 128).all check = true := by decide +kernel
theorem c157 : (List.range' 20096 128).all check = true := by decide +kernel
theorem c158 : (List.range' 20224 128).all check = true := by decide +kernel
theorem c159 : (List.range' 20352 128).all check = true := by decide +kernel
theorem c160 : (List.range' 20480 128).all check = true := by decide +kernel
theorem c161 : (List.range' 20608 128).all check = true := by decide +kernel
theorem c162 : (List.range' 20736 128).all check = true := by decide +kernel
theorem c163 : (List.range' 20864 128).all check = true := by decide +kernel
theorem c164 : (List.range' 20992 128).all check = true := by decide +kernel
theorem c165 : (List.range' 21120 128).all check = true := by decide +kernel
theorem c166 : (List.range' 21248 128).all check = true := by decide +kernel
theorem c167 : (List.range' 21376 128).all check = true := by decide +kernel
theorem c168 : (List.range' 21504 128).all check = true := by decide +kernel
theorem c169 : (List.range' 21632 128).all check = true := by decide +kernel
theorem c170 : (List.range' 21760 128).all check = true := by decide +kernel
theorem c171 : (List.range' 21888 128).all check = true := by decide +kernel
theorem c172 : (List.range' 22016 128).all check = true := by decide +kernel
theorem c173 : (List.range' 22144 128).all check = true := by decide +kernel
theorem c174 : (List.range' 22272 128).all check = true := by decide +kernel
theorem c175 : (List.range' 22400 128).all check = true := by decide +kernel
theorem c176 : (List.range' 22528 128).all check = true := by decide +kernel
theorem c177 : (List.range' 22656 128).all check = true := by decide +kernel
theorem c178 : (List.range' 22784 128).all check = true := by decide +kernel
theorem c179 : (List.range' 22912 128).all check = true := by decide +kernel
theorem c180 : (List.range' 23040 128).all check = true := by decide +kernel
theorem c181 : (List.range' 23168 128).all check = true := by decide +kernel
theorem c182 : (List.range' 23296 128).all check = true := by decide +kernel
theorem c183 : (List.range' 23424 128).all check = true := by decide +kernel
theorem c184 : (List.range' 23552 128).all check = true := by decide +kernel
theorem c185 : (List.range' 23680 128).all check = true := by decide +kernel
theorem c186 : (List.range' 23808 128).all check = true := by decide +kernel
theorem c187 : (List.range' 23936 128).all check = true := by decide +kernel
theorem c188 : (List.range' 24064 128).all check = true := by decide +kernel
theorem c189 : (List.range' 24192 128).all check = true := by decide +kernel
theorem c190 : (List.range' 24320 128).all check = true := by decide +kernel
theorem c191 : (List.range' 24448 128).all check = true := by decide +kernel
theorem c192 : (List.range' 24576 128).all check = true := by decide +kernel
theorem c193 : (List.range' 24704 128).all check = true := by decide +kernel
theorem c194 : (List.range' 24832 128).all check = true := by decide +kernel
theorem c195 : (List.range' 24960 128).all check = true := by decide +kernel
theorem c196 : (List.range' 25088 128).all check = true := by decide +kernel
theorem c197 : (List.range' 25216 128).all check = true := by decide +kernel
theorem c198 : (List.range' 25344 128).all check = true := by decide +kernel
theorem c199 : (List.range' 25472 128).all check = true := by decide +kernel
theorem c200 : (List.range' 25600 128).all check = true := by decide +kernel
theorem c201 : (List.range' 25728 128).all check = true := by decide +kernel
theorem c202 : (List.range' 25856 128).all check = true := by decide +kernel
theorem c203 : (List.range' 25984 128).all check = true := by decide +kernel
theorem c204 : (List.range' 26112 128).all check = true := by decide +kernel
theorem c205 : (List.range' 26240 128).all check = true := by decide +kernel
theorem c206 : (List.range' 26368 128).all check = true := by decide +kernel
theorem c207 : (List.range' 26496 128).all check = true := by decide +kernel
theorem c208 : (List.range' 26624 128).all check = true := by decide +kernel
theorem c209 : (List.range' 26752 128).all check = true := by decide +kernel
theorem c210 : (List.range' 26880 128).all check = true := by decide +kernel
theorem c211 : (List.range' 27008 128).all check = true := by decide +kernel
theorem c212 : (List.range' 27136 128).all check = true := by decide +kernel
theorem c213 : (List.range' 27264 128).all check = true := by decide +kernel
theorem c214 : (List.range' 27392 128).all check = true := by decide +kernel
theorem c215 : (List.range' 27520 128).all check = true := by decide +kernel
theorem c216 : (List.range' 27648 128).all check = true := by decide +kernel
theorem c217 : (List.range' 27776 128).all check = true := by decide +kernel
theorem c218 : (List.range' 27904 128).all check = true := by decide +kernel
theorem c219 : (List.range' 28032 128).all check = true := by decide +kernel
theorem c220 : (List.range' 28160 128).all check = true := by decide +kernel
theorem c221 : (List.range' 28288 128).all check = true := by decide +kernel
theorem c222 : (List.range' 28416 128).all check = true := by decide +kernel
theorem c223 : (List.range' 28544 128).all check = true := by decide +kernel
theorem c224 : (List.range' 28672 128).all check = true := by decide +kernel
theorem c225 : (List.range' 28800 128).all check = true := by decide +kernel
theorem c226 : (List.range' 28928 128).all check = true := by decide +kernel
theorem c227 : (List.range' 29056 128).all check = true := by decide +kernel
theorem c228 : (List.range' 29184 128).all check = true := by decide +kernel
theorem c229 : (List.range' 29312 128).all check = true := by decide +kernel
theorem c230 : (List.range' 29440 128).all check = true := by decide +kernel
theorem c231 : (List.range' 29568 128).all check = true := by decide +kernel
theorem c232 : (List.range' 29696 128).all check = true := by decide +kernel
theorem c233 : (List.range' 29824 128).all check = true := by decide +kernel
theorem c234 : (List.range' 29952 128).all check = true := by decide +kernel
theorem c235 : (List.range' 30080 128).all check = true := by decide +kernel
theorem c236 : (List.range' 30208 128).all check = true := by decide +kernel
theorem c237 : (List.range' 30336 128).all check = true := by decide +kernel
theorem c238 : (List.range' 30464 128).all check = true := by decide +kernel
theorem c239 : (List.range' 30592 128).all check = true := by decide +kernel
theorem c240 : (List.range' 30720 128).all check = true := by decide +kernel
theorem c241 : (List.range' 30848 128).all check = true := by decide +kernel
theorem c242 : (List.range' 30976 128).all check = true := by decide +kernel
theorem c243 : (List.range' 31104 128).all check = true := by decide +kernel
theorem c244 : (List.range' 31232 128).all check = true := by decide +kernel
theorem c245 : (List.range' 31360 128).all check = true := by decide +kernel
theorem c246 : (List.range' 31488 128).all check = true := by decide +kernel
theorem c247 : (List.range' 31616 128).all check = true := by decide +kernel
theorem c248 : (List.range' 31744 128).all check = true := by decide +kernel
theorem c249 : (List.range' 31872 128).all check = true := by decide +kernel
theorem c250 : (List.range' 32000 128).all check = true := by decide +kernel
theorem c251 : (List.range' 32128 128).all check = true := by decide +kernel
theorem c252 : (List.range' 32256 128).all check = true := by decide +kernel
theorem c253 : (List.range' 32384 128).all check = true := by decide +kernel
theorem c254 : (List.range' 32512 128).all check = true := by decide +kernel
theorem c255 : (List.range' 32640 128).all check = true := by decide +kernel
theorem checked {i : ℕ} (hi : i < 32768) : check i = true := by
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
  by_cases h127: i < 16384
  · exact key 16256 128 c127 (List.mem_range'.mpr ⟨i - 16256, by omega, by omega⟩)
  by_cases h128: i < 16512
  · exact key 16384 128 c128 (List.mem_range'.mpr ⟨i - 16384, by omega, by omega⟩)
  by_cases h129: i < 16640
  · exact key 16512 128 c129 (List.mem_range'.mpr ⟨i - 16512, by omega, by omega⟩)
  by_cases h130: i < 16768
  · exact key 16640 128 c130 (List.mem_range'.mpr ⟨i - 16640, by omega, by omega⟩)
  by_cases h131: i < 16896
  · exact key 16768 128 c131 (List.mem_range'.mpr ⟨i - 16768, by omega, by omega⟩)
  by_cases h132: i < 17024
  · exact key 16896 128 c132 (List.mem_range'.mpr ⟨i - 16896, by omega, by omega⟩)
  by_cases h133: i < 17152
  · exact key 17024 128 c133 (List.mem_range'.mpr ⟨i - 17024, by omega, by omega⟩)
  by_cases h134: i < 17280
  · exact key 17152 128 c134 (List.mem_range'.mpr ⟨i - 17152, by omega, by omega⟩)
  by_cases h135: i < 17408
  · exact key 17280 128 c135 (List.mem_range'.mpr ⟨i - 17280, by omega, by omega⟩)
  by_cases h136: i < 17536
  · exact key 17408 128 c136 (List.mem_range'.mpr ⟨i - 17408, by omega, by omega⟩)
  by_cases h137: i < 17664
  · exact key 17536 128 c137 (List.mem_range'.mpr ⟨i - 17536, by omega, by omega⟩)
  by_cases h138: i < 17792
  · exact key 17664 128 c138 (List.mem_range'.mpr ⟨i - 17664, by omega, by omega⟩)
  by_cases h139: i < 17920
  · exact key 17792 128 c139 (List.mem_range'.mpr ⟨i - 17792, by omega, by omega⟩)
  by_cases h140: i < 18048
  · exact key 17920 128 c140 (List.mem_range'.mpr ⟨i - 17920, by omega, by omega⟩)
  by_cases h141: i < 18176
  · exact key 18048 128 c141 (List.mem_range'.mpr ⟨i - 18048, by omega, by omega⟩)
  by_cases h142: i < 18304
  · exact key 18176 128 c142 (List.mem_range'.mpr ⟨i - 18176, by omega, by omega⟩)
  by_cases h143: i < 18432
  · exact key 18304 128 c143 (List.mem_range'.mpr ⟨i - 18304, by omega, by omega⟩)
  by_cases h144: i < 18560
  · exact key 18432 128 c144 (List.mem_range'.mpr ⟨i - 18432, by omega, by omega⟩)
  by_cases h145: i < 18688
  · exact key 18560 128 c145 (List.mem_range'.mpr ⟨i - 18560, by omega, by omega⟩)
  by_cases h146: i < 18816
  · exact key 18688 128 c146 (List.mem_range'.mpr ⟨i - 18688, by omega, by omega⟩)
  by_cases h147: i < 18944
  · exact key 18816 128 c147 (List.mem_range'.mpr ⟨i - 18816, by omega, by omega⟩)
  by_cases h148: i < 19072
  · exact key 18944 128 c148 (List.mem_range'.mpr ⟨i - 18944, by omega, by omega⟩)
  by_cases h149: i < 19200
  · exact key 19072 128 c149 (List.mem_range'.mpr ⟨i - 19072, by omega, by omega⟩)
  by_cases h150: i < 19328
  · exact key 19200 128 c150 (List.mem_range'.mpr ⟨i - 19200, by omega, by omega⟩)
  by_cases h151: i < 19456
  · exact key 19328 128 c151 (List.mem_range'.mpr ⟨i - 19328, by omega, by omega⟩)
  by_cases h152: i < 19584
  · exact key 19456 128 c152 (List.mem_range'.mpr ⟨i - 19456, by omega, by omega⟩)
  by_cases h153: i < 19712
  · exact key 19584 128 c153 (List.mem_range'.mpr ⟨i - 19584, by omega, by omega⟩)
  by_cases h154: i < 19840
  · exact key 19712 128 c154 (List.mem_range'.mpr ⟨i - 19712, by omega, by omega⟩)
  by_cases h155: i < 19968
  · exact key 19840 128 c155 (List.mem_range'.mpr ⟨i - 19840, by omega, by omega⟩)
  by_cases h156: i < 20096
  · exact key 19968 128 c156 (List.mem_range'.mpr ⟨i - 19968, by omega, by omega⟩)
  by_cases h157: i < 20224
  · exact key 20096 128 c157 (List.mem_range'.mpr ⟨i - 20096, by omega, by omega⟩)
  by_cases h158: i < 20352
  · exact key 20224 128 c158 (List.mem_range'.mpr ⟨i - 20224, by omega, by omega⟩)
  by_cases h159: i < 20480
  · exact key 20352 128 c159 (List.mem_range'.mpr ⟨i - 20352, by omega, by omega⟩)
  by_cases h160: i < 20608
  · exact key 20480 128 c160 (List.mem_range'.mpr ⟨i - 20480, by omega, by omega⟩)
  by_cases h161: i < 20736
  · exact key 20608 128 c161 (List.mem_range'.mpr ⟨i - 20608, by omega, by omega⟩)
  by_cases h162: i < 20864
  · exact key 20736 128 c162 (List.mem_range'.mpr ⟨i - 20736, by omega, by omega⟩)
  by_cases h163: i < 20992
  · exact key 20864 128 c163 (List.mem_range'.mpr ⟨i - 20864, by omega, by omega⟩)
  by_cases h164: i < 21120
  · exact key 20992 128 c164 (List.mem_range'.mpr ⟨i - 20992, by omega, by omega⟩)
  by_cases h165: i < 21248
  · exact key 21120 128 c165 (List.mem_range'.mpr ⟨i - 21120, by omega, by omega⟩)
  by_cases h166: i < 21376
  · exact key 21248 128 c166 (List.mem_range'.mpr ⟨i - 21248, by omega, by omega⟩)
  by_cases h167: i < 21504
  · exact key 21376 128 c167 (List.mem_range'.mpr ⟨i - 21376, by omega, by omega⟩)
  by_cases h168: i < 21632
  · exact key 21504 128 c168 (List.mem_range'.mpr ⟨i - 21504, by omega, by omega⟩)
  by_cases h169: i < 21760
  · exact key 21632 128 c169 (List.mem_range'.mpr ⟨i - 21632, by omega, by omega⟩)
  by_cases h170: i < 21888
  · exact key 21760 128 c170 (List.mem_range'.mpr ⟨i - 21760, by omega, by omega⟩)
  by_cases h171: i < 22016
  · exact key 21888 128 c171 (List.mem_range'.mpr ⟨i - 21888, by omega, by omega⟩)
  by_cases h172: i < 22144
  · exact key 22016 128 c172 (List.mem_range'.mpr ⟨i - 22016, by omega, by omega⟩)
  by_cases h173: i < 22272
  · exact key 22144 128 c173 (List.mem_range'.mpr ⟨i - 22144, by omega, by omega⟩)
  by_cases h174: i < 22400
  · exact key 22272 128 c174 (List.mem_range'.mpr ⟨i - 22272, by omega, by omega⟩)
  by_cases h175: i < 22528
  · exact key 22400 128 c175 (List.mem_range'.mpr ⟨i - 22400, by omega, by omega⟩)
  by_cases h176: i < 22656
  · exact key 22528 128 c176 (List.mem_range'.mpr ⟨i - 22528, by omega, by omega⟩)
  by_cases h177: i < 22784
  · exact key 22656 128 c177 (List.mem_range'.mpr ⟨i - 22656, by omega, by omega⟩)
  by_cases h178: i < 22912
  · exact key 22784 128 c178 (List.mem_range'.mpr ⟨i - 22784, by omega, by omega⟩)
  by_cases h179: i < 23040
  · exact key 22912 128 c179 (List.mem_range'.mpr ⟨i - 22912, by omega, by omega⟩)
  by_cases h180: i < 23168
  · exact key 23040 128 c180 (List.mem_range'.mpr ⟨i - 23040, by omega, by omega⟩)
  by_cases h181: i < 23296
  · exact key 23168 128 c181 (List.mem_range'.mpr ⟨i - 23168, by omega, by omega⟩)
  by_cases h182: i < 23424
  · exact key 23296 128 c182 (List.mem_range'.mpr ⟨i - 23296, by omega, by omega⟩)
  by_cases h183: i < 23552
  · exact key 23424 128 c183 (List.mem_range'.mpr ⟨i - 23424, by omega, by omega⟩)
  by_cases h184: i < 23680
  · exact key 23552 128 c184 (List.mem_range'.mpr ⟨i - 23552, by omega, by omega⟩)
  by_cases h185: i < 23808
  · exact key 23680 128 c185 (List.mem_range'.mpr ⟨i - 23680, by omega, by omega⟩)
  by_cases h186: i < 23936
  · exact key 23808 128 c186 (List.mem_range'.mpr ⟨i - 23808, by omega, by omega⟩)
  by_cases h187: i < 24064
  · exact key 23936 128 c187 (List.mem_range'.mpr ⟨i - 23936, by omega, by omega⟩)
  by_cases h188: i < 24192
  · exact key 24064 128 c188 (List.mem_range'.mpr ⟨i - 24064, by omega, by omega⟩)
  by_cases h189: i < 24320
  · exact key 24192 128 c189 (List.mem_range'.mpr ⟨i - 24192, by omega, by omega⟩)
  by_cases h190: i < 24448
  · exact key 24320 128 c190 (List.mem_range'.mpr ⟨i - 24320, by omega, by omega⟩)
  by_cases h191: i < 24576
  · exact key 24448 128 c191 (List.mem_range'.mpr ⟨i - 24448, by omega, by omega⟩)
  by_cases h192: i < 24704
  · exact key 24576 128 c192 (List.mem_range'.mpr ⟨i - 24576, by omega, by omega⟩)
  by_cases h193: i < 24832
  · exact key 24704 128 c193 (List.mem_range'.mpr ⟨i - 24704, by omega, by omega⟩)
  by_cases h194: i < 24960
  · exact key 24832 128 c194 (List.mem_range'.mpr ⟨i - 24832, by omega, by omega⟩)
  by_cases h195: i < 25088
  · exact key 24960 128 c195 (List.mem_range'.mpr ⟨i - 24960, by omega, by omega⟩)
  by_cases h196: i < 25216
  · exact key 25088 128 c196 (List.mem_range'.mpr ⟨i - 25088, by omega, by omega⟩)
  by_cases h197: i < 25344
  · exact key 25216 128 c197 (List.mem_range'.mpr ⟨i - 25216, by omega, by omega⟩)
  by_cases h198: i < 25472
  · exact key 25344 128 c198 (List.mem_range'.mpr ⟨i - 25344, by omega, by omega⟩)
  by_cases h199: i < 25600
  · exact key 25472 128 c199 (List.mem_range'.mpr ⟨i - 25472, by omega, by omega⟩)
  by_cases h200: i < 25728
  · exact key 25600 128 c200 (List.mem_range'.mpr ⟨i - 25600, by omega, by omega⟩)
  by_cases h201: i < 25856
  · exact key 25728 128 c201 (List.mem_range'.mpr ⟨i - 25728, by omega, by omega⟩)
  by_cases h202: i < 25984
  · exact key 25856 128 c202 (List.mem_range'.mpr ⟨i - 25856, by omega, by omega⟩)
  by_cases h203: i < 26112
  · exact key 25984 128 c203 (List.mem_range'.mpr ⟨i - 25984, by omega, by omega⟩)
  by_cases h204: i < 26240
  · exact key 26112 128 c204 (List.mem_range'.mpr ⟨i - 26112, by omega, by omega⟩)
  by_cases h205: i < 26368
  · exact key 26240 128 c205 (List.mem_range'.mpr ⟨i - 26240, by omega, by omega⟩)
  by_cases h206: i < 26496
  · exact key 26368 128 c206 (List.mem_range'.mpr ⟨i - 26368, by omega, by omega⟩)
  by_cases h207: i < 26624
  · exact key 26496 128 c207 (List.mem_range'.mpr ⟨i - 26496, by omega, by omega⟩)
  by_cases h208: i < 26752
  · exact key 26624 128 c208 (List.mem_range'.mpr ⟨i - 26624, by omega, by omega⟩)
  by_cases h209: i < 26880
  · exact key 26752 128 c209 (List.mem_range'.mpr ⟨i - 26752, by omega, by omega⟩)
  by_cases h210: i < 27008
  · exact key 26880 128 c210 (List.mem_range'.mpr ⟨i - 26880, by omega, by omega⟩)
  by_cases h211: i < 27136
  · exact key 27008 128 c211 (List.mem_range'.mpr ⟨i - 27008, by omega, by omega⟩)
  by_cases h212: i < 27264
  · exact key 27136 128 c212 (List.mem_range'.mpr ⟨i - 27136, by omega, by omega⟩)
  by_cases h213: i < 27392
  · exact key 27264 128 c213 (List.mem_range'.mpr ⟨i - 27264, by omega, by omega⟩)
  by_cases h214: i < 27520
  · exact key 27392 128 c214 (List.mem_range'.mpr ⟨i - 27392, by omega, by omega⟩)
  by_cases h215: i < 27648
  · exact key 27520 128 c215 (List.mem_range'.mpr ⟨i - 27520, by omega, by omega⟩)
  by_cases h216: i < 27776
  · exact key 27648 128 c216 (List.mem_range'.mpr ⟨i - 27648, by omega, by omega⟩)
  by_cases h217: i < 27904
  · exact key 27776 128 c217 (List.mem_range'.mpr ⟨i - 27776, by omega, by omega⟩)
  by_cases h218: i < 28032
  · exact key 27904 128 c218 (List.mem_range'.mpr ⟨i - 27904, by omega, by omega⟩)
  by_cases h219: i < 28160
  · exact key 28032 128 c219 (List.mem_range'.mpr ⟨i - 28032, by omega, by omega⟩)
  by_cases h220: i < 28288
  · exact key 28160 128 c220 (List.mem_range'.mpr ⟨i - 28160, by omega, by omega⟩)
  by_cases h221: i < 28416
  · exact key 28288 128 c221 (List.mem_range'.mpr ⟨i - 28288, by omega, by omega⟩)
  by_cases h222: i < 28544
  · exact key 28416 128 c222 (List.mem_range'.mpr ⟨i - 28416, by omega, by omega⟩)
  by_cases h223: i < 28672
  · exact key 28544 128 c223 (List.mem_range'.mpr ⟨i - 28544, by omega, by omega⟩)
  by_cases h224: i < 28800
  · exact key 28672 128 c224 (List.mem_range'.mpr ⟨i - 28672, by omega, by omega⟩)
  by_cases h225: i < 28928
  · exact key 28800 128 c225 (List.mem_range'.mpr ⟨i - 28800, by omega, by omega⟩)
  by_cases h226: i < 29056
  · exact key 28928 128 c226 (List.mem_range'.mpr ⟨i - 28928, by omega, by omega⟩)
  by_cases h227: i < 29184
  · exact key 29056 128 c227 (List.mem_range'.mpr ⟨i - 29056, by omega, by omega⟩)
  by_cases h228: i < 29312
  · exact key 29184 128 c228 (List.mem_range'.mpr ⟨i - 29184, by omega, by omega⟩)
  by_cases h229: i < 29440
  · exact key 29312 128 c229 (List.mem_range'.mpr ⟨i - 29312, by omega, by omega⟩)
  by_cases h230: i < 29568
  · exact key 29440 128 c230 (List.mem_range'.mpr ⟨i - 29440, by omega, by omega⟩)
  by_cases h231: i < 29696
  · exact key 29568 128 c231 (List.mem_range'.mpr ⟨i - 29568, by omega, by omega⟩)
  by_cases h232: i < 29824
  · exact key 29696 128 c232 (List.mem_range'.mpr ⟨i - 29696, by omega, by omega⟩)
  by_cases h233: i < 29952
  · exact key 29824 128 c233 (List.mem_range'.mpr ⟨i - 29824, by omega, by omega⟩)
  by_cases h234: i < 30080
  · exact key 29952 128 c234 (List.mem_range'.mpr ⟨i - 29952, by omega, by omega⟩)
  by_cases h235: i < 30208
  · exact key 30080 128 c235 (List.mem_range'.mpr ⟨i - 30080, by omega, by omega⟩)
  by_cases h236: i < 30336
  · exact key 30208 128 c236 (List.mem_range'.mpr ⟨i - 30208, by omega, by omega⟩)
  by_cases h237: i < 30464
  · exact key 30336 128 c237 (List.mem_range'.mpr ⟨i - 30336, by omega, by omega⟩)
  by_cases h238: i < 30592
  · exact key 30464 128 c238 (List.mem_range'.mpr ⟨i - 30464, by omega, by omega⟩)
  by_cases h239: i < 30720
  · exact key 30592 128 c239 (List.mem_range'.mpr ⟨i - 30592, by omega, by omega⟩)
  by_cases h240: i < 30848
  · exact key 30720 128 c240 (List.mem_range'.mpr ⟨i - 30720, by omega, by omega⟩)
  by_cases h241: i < 30976
  · exact key 30848 128 c241 (List.mem_range'.mpr ⟨i - 30848, by omega, by omega⟩)
  by_cases h242: i < 31104
  · exact key 30976 128 c242 (List.mem_range'.mpr ⟨i - 30976, by omega, by omega⟩)
  by_cases h243: i < 31232
  · exact key 31104 128 c243 (List.mem_range'.mpr ⟨i - 31104, by omega, by omega⟩)
  by_cases h244: i < 31360
  · exact key 31232 128 c244 (List.mem_range'.mpr ⟨i - 31232, by omega, by omega⟩)
  by_cases h245: i < 31488
  · exact key 31360 128 c245 (List.mem_range'.mpr ⟨i - 31360, by omega, by omega⟩)
  by_cases h246: i < 31616
  · exact key 31488 128 c246 (List.mem_range'.mpr ⟨i - 31488, by omega, by omega⟩)
  by_cases h247: i < 31744
  · exact key 31616 128 c247 (List.mem_range'.mpr ⟨i - 31616, by omega, by omega⟩)
  by_cases h248: i < 31872
  · exact key 31744 128 c248 (List.mem_range'.mpr ⟨i - 31744, by omega, by omega⟩)
  by_cases h249: i < 32000
  · exact key 31872 128 c249 (List.mem_range'.mpr ⟨i - 31872, by omega, by omega⟩)
  by_cases h250: i < 32128
  · exact key 32000 128 c250 (List.mem_range'.mpr ⟨i - 32000, by omega, by omega⟩)
  by_cases h251: i < 32256
  · exact key 32128 128 c251 (List.mem_range'.mpr ⟨i - 32128, by omega, by omega⟩)
  by_cases h252: i < 32384
  · exact key 32256 128 c252 (List.mem_range'.mpr ⟨i - 32256, by omega, by omega⟩)
  by_cases h253: i < 32512
  · exact key 32384 128 c253 (List.mem_range'.mpr ⟨i - 32384, by omega, by omega⟩)
  by_cases h254: i < 32640
  · exact key 32512 128 c254 (List.mem_range'.mpr ⟨i - 32512, by omega, by omega⟩)
  exact key 32640 128 c255 (List.mem_range'.mpr ⟨i - 32640, by omega, by omega⟩)
#print axioms Astra.Tri.checked
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
