/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.TriMode
namespace Astra.Tri
open CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
def Z : ℤ := 2^80
def distN (a : ℤ) (i : ℕ) : ℤ := 51^2*2^68+a^2-51*2^19*a*(2*(i:ℤ)-65536)
def boxN (i : ℕ) (a : ℤ) := max (distN a i) (distN a (i+1))
def pairN (i n : ℕ) := boxN i (unitAN.getD n 0) + boxN i (unitBN.getD n 0)
def L (d : ℤ) := let u := 49*2^76-d; max 0 (min (5250*u-150*Z) (min (4950*u+23*Z) (4870*u+90*Z)))
def den : ℤ := 10^8*Z
def mixN (b : Mode) (d : ℤ) := max (89300000*Z) (den-A b*L d)
def check (i : ℕ) : Bool :=
  let d := boxN i (2^40)
  let P := d^12 * ((List.range 106).map (pairN i)).prod * 64^192
  let R := Z^12*(2*Z)^106*51^192
  decide (P*(16*d)^116 ≤ (14353:ℤ)^4*R*(49*Z)^116 ∧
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
theorem c256 : (List.range' 32768 128).all check = true := by decide +kernel
theorem c257 : (List.range' 32896 128).all check = true := by decide +kernel
theorem c258 : (List.range' 33024 128).all check = true := by decide +kernel
theorem c259 : (List.range' 33152 128).all check = true := by decide +kernel
theorem c260 : (List.range' 33280 128).all check = true := by decide +kernel
theorem c261 : (List.range' 33408 128).all check = true := by decide +kernel
theorem c262 : (List.range' 33536 128).all check = true := by decide +kernel
theorem c263 : (List.range' 33664 128).all check = true := by decide +kernel
theorem c264 : (List.range' 33792 128).all check = true := by decide +kernel
theorem c265 : (List.range' 33920 128).all check = true := by decide +kernel
theorem c266 : (List.range' 34048 128).all check = true := by decide +kernel
theorem c267 : (List.range' 34176 128).all check = true := by decide +kernel
theorem c268 : (List.range' 34304 128).all check = true := by decide +kernel
theorem c269 : (List.range' 34432 128).all check = true := by decide +kernel
theorem c270 : (List.range' 34560 128).all check = true := by decide +kernel
theorem c271 : (List.range' 34688 128).all check = true := by decide +kernel
theorem c272 : (List.range' 34816 128).all check = true := by decide +kernel
theorem c273 : (List.range' 34944 128).all check = true := by decide +kernel
theorem c274 : (List.range' 35072 128).all check = true := by decide +kernel
theorem c275 : (List.range' 35200 128).all check = true := by decide +kernel
theorem c276 : (List.range' 35328 128).all check = true := by decide +kernel
theorem c277 : (List.range' 35456 128).all check = true := by decide +kernel
theorem c278 : (List.range' 35584 128).all check = true := by decide +kernel
theorem c279 : (List.range' 35712 128).all check = true := by decide +kernel
theorem c280 : (List.range' 35840 128).all check = true := by decide +kernel
theorem c281 : (List.range' 35968 128).all check = true := by decide +kernel
theorem c282 : (List.range' 36096 128).all check = true := by decide +kernel
theorem c283 : (List.range' 36224 128).all check = true := by decide +kernel
theorem c284 : (List.range' 36352 128).all check = true := by decide +kernel
theorem c285 : (List.range' 36480 128).all check = true := by decide +kernel
theorem c286 : (List.range' 36608 128).all check = true := by decide +kernel
theorem c287 : (List.range' 36736 128).all check = true := by decide +kernel
theorem c288 : (List.range' 36864 128).all check = true := by decide +kernel
theorem c289 : (List.range' 36992 128).all check = true := by decide +kernel
theorem c290 : (List.range' 37120 128).all check = true := by decide +kernel
theorem c291 : (List.range' 37248 128).all check = true := by decide +kernel
theorem c292 : (List.range' 37376 128).all check = true := by decide +kernel
theorem c293 : (List.range' 37504 128).all check = true := by decide +kernel
theorem c294 : (List.range' 37632 128).all check = true := by decide +kernel
theorem c295 : (List.range' 37760 128).all check = true := by decide +kernel
theorem c296 : (List.range' 37888 128).all check = true := by decide +kernel
theorem c297 : (List.range' 38016 128).all check = true := by decide +kernel
theorem c298 : (List.range' 38144 128).all check = true := by decide +kernel
theorem c299 : (List.range' 38272 128).all check = true := by decide +kernel
theorem c300 : (List.range' 38400 128).all check = true := by decide +kernel
theorem c301 : (List.range' 38528 128).all check = true := by decide +kernel
theorem c302 : (List.range' 38656 128).all check = true := by decide +kernel
theorem c303 : (List.range' 38784 128).all check = true := by decide +kernel
theorem c304 : (List.range' 38912 128).all check = true := by decide +kernel
theorem c305 : (List.range' 39040 128).all check = true := by decide +kernel
theorem c306 : (List.range' 39168 128).all check = true := by decide +kernel
theorem c307 : (List.range' 39296 128).all check = true := by decide +kernel
theorem c308 : (List.range' 39424 128).all check = true := by decide +kernel
theorem c309 : (List.range' 39552 128).all check = true := by decide +kernel
theorem c310 : (List.range' 39680 128).all check = true := by decide +kernel
theorem c311 : (List.range' 39808 128).all check = true := by decide +kernel
theorem c312 : (List.range' 39936 128).all check = true := by decide +kernel
theorem c313 : (List.range' 40064 128).all check = true := by decide +kernel
theorem c314 : (List.range' 40192 128).all check = true := by decide +kernel
theorem c315 : (List.range' 40320 128).all check = true := by decide +kernel
theorem c316 : (List.range' 40448 128).all check = true := by decide +kernel
theorem c317 : (List.range' 40576 128).all check = true := by decide +kernel
theorem c318 : (List.range' 40704 128).all check = true := by decide +kernel
theorem c319 : (List.range' 40832 128).all check = true := by decide +kernel
theorem c320 : (List.range' 40960 128).all check = true := by decide +kernel
theorem c321 : (List.range' 41088 128).all check = true := by decide +kernel
theorem c322 : (List.range' 41216 128).all check = true := by decide +kernel
theorem c323 : (List.range' 41344 128).all check = true := by decide +kernel
theorem c324 : (List.range' 41472 128).all check = true := by decide +kernel
theorem c325 : (List.range' 41600 128).all check = true := by decide +kernel
theorem c326 : (List.range' 41728 128).all check = true := by decide +kernel
theorem c327 : (List.range' 41856 128).all check = true := by decide +kernel
theorem c328 : (List.range' 41984 128).all check = true := by decide +kernel
theorem c329 : (List.range' 42112 128).all check = true := by decide +kernel
theorem c330 : (List.range' 42240 128).all check = true := by decide +kernel
theorem c331 : (List.range' 42368 128).all check = true := by decide +kernel
theorem c332 : (List.range' 42496 128).all check = true := by decide +kernel
theorem c333 : (List.range' 42624 128).all check = true := by decide +kernel
theorem c334 : (List.range' 42752 128).all check = true := by decide +kernel
theorem c335 : (List.range' 42880 128).all check = true := by decide +kernel
theorem c336 : (List.range' 43008 128).all check = true := by decide +kernel
theorem c337 : (List.range' 43136 128).all check = true := by decide +kernel
theorem c338 : (List.range' 43264 128).all check = true := by decide +kernel
theorem c339 : (List.range' 43392 128).all check = true := by decide +kernel
theorem c340 : (List.range' 43520 128).all check = true := by decide +kernel
theorem c341 : (List.range' 43648 128).all check = true := by decide +kernel
theorem c342 : (List.range' 43776 128).all check = true := by decide +kernel
theorem c343 : (List.range' 43904 128).all check = true := by decide +kernel
theorem c344 : (List.range' 44032 128).all check = true := by decide +kernel
theorem c345 : (List.range' 44160 128).all check = true := by decide +kernel
theorem c346 : (List.range' 44288 128).all check = true := by decide +kernel
theorem c347 : (List.range' 44416 128).all check = true := by decide +kernel
theorem c348 : (List.range' 44544 128).all check = true := by decide +kernel
theorem c349 : (List.range' 44672 128).all check = true := by decide +kernel
theorem c350 : (List.range' 44800 128).all check = true := by decide +kernel
theorem c351 : (List.range' 44928 128).all check = true := by decide +kernel
theorem c352 : (List.range' 45056 128).all check = true := by decide +kernel
theorem c353 : (List.range' 45184 128).all check = true := by decide +kernel
theorem c354 : (List.range' 45312 128).all check = true := by decide +kernel
theorem c355 : (List.range' 45440 128).all check = true := by decide +kernel
theorem c356 : (List.range' 45568 128).all check = true := by decide +kernel
theorem c357 : (List.range' 45696 128).all check = true := by decide +kernel
theorem c358 : (List.range' 45824 128).all check = true := by decide +kernel
theorem c359 : (List.range' 45952 128).all check = true := by decide +kernel
theorem c360 : (List.range' 46080 128).all check = true := by decide +kernel
theorem c361 : (List.range' 46208 128).all check = true := by decide +kernel
theorem c362 : (List.range' 46336 128).all check = true := by decide +kernel
theorem c363 : (List.range' 46464 128).all check = true := by decide +kernel
theorem c364 : (List.range' 46592 128).all check = true := by decide +kernel
theorem c365 : (List.range' 46720 128).all check = true := by decide +kernel
theorem c366 : (List.range' 46848 128).all check = true := by decide +kernel
theorem c367 : (List.range' 46976 128).all check = true := by decide +kernel
theorem c368 : (List.range' 47104 128).all check = true := by decide +kernel
theorem c369 : (List.range' 47232 128).all check = true := by decide +kernel
theorem c370 : (List.range' 47360 128).all check = true := by decide +kernel
theorem c371 : (List.range' 47488 128).all check = true := by decide +kernel
theorem c372 : (List.range' 47616 128).all check = true := by decide +kernel
theorem c373 : (List.range' 47744 128).all check = true := by decide +kernel
theorem c374 : (List.range' 47872 128).all check = true := by decide +kernel
theorem c375 : (List.range' 48000 128).all check = true := by decide +kernel
theorem c376 : (List.range' 48128 128).all check = true := by decide +kernel
theorem c377 : (List.range' 48256 128).all check = true := by decide +kernel
theorem c378 : (List.range' 48384 128).all check = true := by decide +kernel
theorem c379 : (List.range' 48512 128).all check = true := by decide +kernel
theorem c380 : (List.range' 48640 128).all check = true := by decide +kernel
theorem c381 : (List.range' 48768 128).all check = true := by decide +kernel
theorem c382 : (List.range' 48896 128).all check = true := by decide +kernel
theorem c383 : (List.range' 49024 128).all check = true := by decide +kernel
theorem c384 : (List.range' 49152 128).all check = true := by decide +kernel
theorem c385 : (List.range' 49280 128).all check = true := by decide +kernel
theorem c386 : (List.range' 49408 128).all check = true := by decide +kernel
theorem c387 : (List.range' 49536 128).all check = true := by decide +kernel
theorem c388 : (List.range' 49664 128).all check = true := by decide +kernel
theorem c389 : (List.range' 49792 128).all check = true := by decide +kernel
theorem c390 : (List.range' 49920 128).all check = true := by decide +kernel
theorem c391 : (List.range' 50048 128).all check = true := by decide +kernel
theorem c392 : (List.range' 50176 128).all check = true := by decide +kernel
theorem c393 : (List.range' 50304 128).all check = true := by decide +kernel
theorem c394 : (List.range' 50432 128).all check = true := by decide +kernel
theorem c395 : (List.range' 50560 128).all check = true := by decide +kernel
theorem c396 : (List.range' 50688 128).all check = true := by decide +kernel
theorem c397 : (List.range' 50816 128).all check = true := by decide +kernel
theorem c398 : (List.range' 50944 128).all check = true := by decide +kernel
theorem c399 : (List.range' 51072 128).all check = true := by decide +kernel
theorem c400 : (List.range' 51200 128).all check = true := by decide +kernel
theorem c401 : (List.range' 51328 128).all check = true := by decide +kernel
theorem c402 : (List.range' 51456 128).all check = true := by decide +kernel
theorem c403 : (List.range' 51584 128).all check = true := by decide +kernel
theorem c404 : (List.range' 51712 128).all check = true := by decide +kernel
theorem c405 : (List.range' 51840 128).all check = true := by decide +kernel
theorem c406 : (List.range' 51968 128).all check = true := by decide +kernel
theorem c407 : (List.range' 52096 128).all check = true := by decide +kernel
theorem c408 : (List.range' 52224 128).all check = true := by decide +kernel
theorem c409 : (List.range' 52352 128).all check = true := by decide +kernel
theorem c410 : (List.range' 52480 128).all check = true := by decide +kernel
theorem c411 : (List.range' 52608 128).all check = true := by decide +kernel
theorem c412 : (List.range' 52736 128).all check = true := by decide +kernel
theorem c413 : (List.range' 52864 128).all check = true := by decide +kernel
theorem c414 : (List.range' 52992 128).all check = true := by decide +kernel
theorem c415 : (List.range' 53120 128).all check = true := by decide +kernel
theorem c416 : (List.range' 53248 128).all check = true := by decide +kernel
theorem c417 : (List.range' 53376 128).all check = true := by decide +kernel
theorem c418 : (List.range' 53504 128).all check = true := by decide +kernel
theorem c419 : (List.range' 53632 128).all check = true := by decide +kernel
theorem c420 : (List.range' 53760 128).all check = true := by decide +kernel
theorem c421 : (List.range' 53888 128).all check = true := by decide +kernel
theorem c422 : (List.range' 54016 128).all check = true := by decide +kernel
theorem c423 : (List.range' 54144 128).all check = true := by decide +kernel
theorem c424 : (List.range' 54272 128).all check = true := by decide +kernel
theorem c425 : (List.range' 54400 128).all check = true := by decide +kernel
theorem c426 : (List.range' 54528 128).all check = true := by decide +kernel
theorem c427 : (List.range' 54656 128).all check = true := by decide +kernel
theorem c428 : (List.range' 54784 128).all check = true := by decide +kernel
theorem c429 : (List.range' 54912 128).all check = true := by decide +kernel
theorem c430 : (List.range' 55040 128).all check = true := by decide +kernel
theorem c431 : (List.range' 55168 128).all check = true := by decide +kernel
theorem c432 : (List.range' 55296 128).all check = true := by decide +kernel
theorem c433 : (List.range' 55424 128).all check = true := by decide +kernel
theorem c434 : (List.range' 55552 128).all check = true := by decide +kernel
theorem c435 : (List.range' 55680 128).all check = true := by decide +kernel
theorem c436 : (List.range' 55808 128).all check = true := by decide +kernel
theorem c437 : (List.range' 55936 128).all check = true := by decide +kernel
theorem c438 : (List.range' 56064 128).all check = true := by decide +kernel
theorem c439 : (List.range' 56192 128).all check = true := by decide +kernel
theorem c440 : (List.range' 56320 128).all check = true := by decide +kernel
theorem c441 : (List.range' 56448 128).all check = true := by decide +kernel
theorem c442 : (List.range' 56576 128).all check = true := by decide +kernel
theorem c443 : (List.range' 56704 128).all check = true := by decide +kernel
theorem c444 : (List.range' 56832 128).all check = true := by decide +kernel
theorem c445 : (List.range' 56960 128).all check = true := by decide +kernel
theorem c446 : (List.range' 57088 128).all check = true := by decide +kernel
theorem c447 : (List.range' 57216 128).all check = true := by decide +kernel
theorem c448 : (List.range' 57344 128).all check = true := by decide +kernel
theorem c449 : (List.range' 57472 128).all check = true := by decide +kernel
theorem c450 : (List.range' 57600 128).all check = true := by decide +kernel
theorem c451 : (List.range' 57728 128).all check = true := by decide +kernel
theorem c452 : (List.range' 57856 128).all check = true := by decide +kernel
theorem c453 : (List.range' 57984 128).all check = true := by decide +kernel
theorem c454 : (List.range' 58112 128).all check = true := by decide +kernel
theorem c455 : (List.range' 58240 128).all check = true := by decide +kernel
theorem c456 : (List.range' 58368 128).all check = true := by decide +kernel
theorem c457 : (List.range' 58496 128).all check = true := by decide +kernel
theorem c458 : (List.range' 58624 128).all check = true := by decide +kernel
theorem c459 : (List.range' 58752 128).all check = true := by decide +kernel
theorem c460 : (List.range' 58880 128).all check = true := by decide +kernel
theorem c461 : (List.range' 59008 128).all check = true := by decide +kernel
theorem c462 : (List.range' 59136 128).all check = true := by decide +kernel
theorem c463 : (List.range' 59264 128).all check = true := by decide +kernel
theorem c464 : (List.range' 59392 128).all check = true := by decide +kernel
theorem c465 : (List.range' 59520 128).all check = true := by decide +kernel
theorem c466 : (List.range' 59648 128).all check = true := by decide +kernel
theorem c467 : (List.range' 59776 128).all check = true := by decide +kernel
theorem c468 : (List.range' 59904 128).all check = true := by decide +kernel
theorem c469 : (List.range' 60032 128).all check = true := by decide +kernel
theorem c470 : (List.range' 60160 128).all check = true := by decide +kernel
theorem c471 : (List.range' 60288 128).all check = true := by decide +kernel
theorem c472 : (List.range' 60416 128).all check = true := by decide +kernel
theorem c473 : (List.range' 60544 128).all check = true := by decide +kernel
theorem c474 : (List.range' 60672 128).all check = true := by decide +kernel
theorem c475 : (List.range' 60800 128).all check = true := by decide +kernel
theorem c476 : (List.range' 60928 128).all check = true := by decide +kernel
theorem c477 : (List.range' 61056 128).all check = true := by decide +kernel
theorem c478 : (List.range' 61184 128).all check = true := by decide +kernel
theorem c479 : (List.range' 61312 128).all check = true := by decide +kernel
theorem c480 : (List.range' 61440 128).all check = true := by decide +kernel
theorem c481 : (List.range' 61568 128).all check = true := by decide +kernel
theorem c482 : (List.range' 61696 128).all check = true := by decide +kernel
theorem c483 : (List.range' 61824 128).all check = true := by decide +kernel
theorem c484 : (List.range' 61952 128).all check = true := by decide +kernel
theorem c485 : (List.range' 62080 128).all check = true := by decide +kernel
theorem c486 : (List.range' 62208 128).all check = true := by decide +kernel
theorem c487 : (List.range' 62336 128).all check = true := by decide +kernel
theorem c488 : (List.range' 62464 128).all check = true := by decide +kernel
theorem c489 : (List.range' 62592 128).all check = true := by decide +kernel
theorem c490 : (List.range' 62720 128).all check = true := by decide +kernel
theorem c491 : (List.range' 62848 128).all check = true := by decide +kernel
theorem c492 : (List.range' 62976 128).all check = true := by decide +kernel
theorem c493 : (List.range' 63104 128).all check = true := by decide +kernel
theorem c494 : (List.range' 63232 128).all check = true := by decide +kernel
theorem c495 : (List.range' 63360 128).all check = true := by decide +kernel
theorem c496 : (List.range' 63488 128).all check = true := by decide +kernel
theorem c497 : (List.range' 63616 128).all check = true := by decide +kernel
theorem c498 : (List.range' 63744 128).all check = true := by decide +kernel
theorem c499 : (List.range' 63872 128).all check = true := by decide +kernel
theorem c500 : (List.range' 64000 128).all check = true := by decide +kernel
theorem c501 : (List.range' 64128 128).all check = true := by decide +kernel
theorem c502 : (List.range' 64256 128).all check = true := by decide +kernel
theorem c503 : (List.range' 64384 128).all check = true := by decide +kernel
theorem c504 : (List.range' 64512 128).all check = true := by decide +kernel
theorem c505 : (List.range' 64640 128).all check = true := by decide +kernel
theorem c506 : (List.range' 64768 128).all check = true := by decide +kernel
theorem c507 : (List.range' 64896 128).all check = true := by decide +kernel
theorem c508 : (List.range' 65024 128).all check = true := by decide +kernel
theorem c509 : (List.range' 65152 128).all check = true := by decide +kernel
theorem c510 : (List.range' 65280 128).all check = true := by decide +kernel
theorem c511 : (List.range' 65408 128).all check = true := by decide +kernel
theorem checked {i : ℕ} (hi : i < 65536) : check i = true := by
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
  by_cases h255: i < 32768
  · exact key 32640 128 c255 (List.mem_range'.mpr ⟨i - 32640, by omega, by omega⟩)
  by_cases h256: i < 32896
  · exact key 32768 128 c256 (List.mem_range'.mpr ⟨i - 32768, by omega, by omega⟩)
  by_cases h257: i < 33024
  · exact key 32896 128 c257 (List.mem_range'.mpr ⟨i - 32896, by omega, by omega⟩)
  by_cases h258: i < 33152
  · exact key 33024 128 c258 (List.mem_range'.mpr ⟨i - 33024, by omega, by omega⟩)
  by_cases h259: i < 33280
  · exact key 33152 128 c259 (List.mem_range'.mpr ⟨i - 33152, by omega, by omega⟩)
  by_cases h260: i < 33408
  · exact key 33280 128 c260 (List.mem_range'.mpr ⟨i - 33280, by omega, by omega⟩)
  by_cases h261: i < 33536
  · exact key 33408 128 c261 (List.mem_range'.mpr ⟨i - 33408, by omega, by omega⟩)
  by_cases h262: i < 33664
  · exact key 33536 128 c262 (List.mem_range'.mpr ⟨i - 33536, by omega, by omega⟩)
  by_cases h263: i < 33792
  · exact key 33664 128 c263 (List.mem_range'.mpr ⟨i - 33664, by omega, by omega⟩)
  by_cases h264: i < 33920
  · exact key 33792 128 c264 (List.mem_range'.mpr ⟨i - 33792, by omega, by omega⟩)
  by_cases h265: i < 34048
  · exact key 33920 128 c265 (List.mem_range'.mpr ⟨i - 33920, by omega, by omega⟩)
  by_cases h266: i < 34176
  · exact key 34048 128 c266 (List.mem_range'.mpr ⟨i - 34048, by omega, by omega⟩)
  by_cases h267: i < 34304
  · exact key 34176 128 c267 (List.mem_range'.mpr ⟨i - 34176, by omega, by omega⟩)
  by_cases h268: i < 34432
  · exact key 34304 128 c268 (List.mem_range'.mpr ⟨i - 34304, by omega, by omega⟩)
  by_cases h269: i < 34560
  · exact key 34432 128 c269 (List.mem_range'.mpr ⟨i - 34432, by omega, by omega⟩)
  by_cases h270: i < 34688
  · exact key 34560 128 c270 (List.mem_range'.mpr ⟨i - 34560, by omega, by omega⟩)
  by_cases h271: i < 34816
  · exact key 34688 128 c271 (List.mem_range'.mpr ⟨i - 34688, by omega, by omega⟩)
  by_cases h272: i < 34944
  · exact key 34816 128 c272 (List.mem_range'.mpr ⟨i - 34816, by omega, by omega⟩)
  by_cases h273: i < 35072
  · exact key 34944 128 c273 (List.mem_range'.mpr ⟨i - 34944, by omega, by omega⟩)
  by_cases h274: i < 35200
  · exact key 35072 128 c274 (List.mem_range'.mpr ⟨i - 35072, by omega, by omega⟩)
  by_cases h275: i < 35328
  · exact key 35200 128 c275 (List.mem_range'.mpr ⟨i - 35200, by omega, by omega⟩)
  by_cases h276: i < 35456
  · exact key 35328 128 c276 (List.mem_range'.mpr ⟨i - 35328, by omega, by omega⟩)
  by_cases h277: i < 35584
  · exact key 35456 128 c277 (List.mem_range'.mpr ⟨i - 35456, by omega, by omega⟩)
  by_cases h278: i < 35712
  · exact key 35584 128 c278 (List.mem_range'.mpr ⟨i - 35584, by omega, by omega⟩)
  by_cases h279: i < 35840
  · exact key 35712 128 c279 (List.mem_range'.mpr ⟨i - 35712, by omega, by omega⟩)
  by_cases h280: i < 35968
  · exact key 35840 128 c280 (List.mem_range'.mpr ⟨i - 35840, by omega, by omega⟩)
  by_cases h281: i < 36096
  · exact key 35968 128 c281 (List.mem_range'.mpr ⟨i - 35968, by omega, by omega⟩)
  by_cases h282: i < 36224
  · exact key 36096 128 c282 (List.mem_range'.mpr ⟨i - 36096, by omega, by omega⟩)
  by_cases h283: i < 36352
  · exact key 36224 128 c283 (List.mem_range'.mpr ⟨i - 36224, by omega, by omega⟩)
  by_cases h284: i < 36480
  · exact key 36352 128 c284 (List.mem_range'.mpr ⟨i - 36352, by omega, by omega⟩)
  by_cases h285: i < 36608
  · exact key 36480 128 c285 (List.mem_range'.mpr ⟨i - 36480, by omega, by omega⟩)
  by_cases h286: i < 36736
  · exact key 36608 128 c286 (List.mem_range'.mpr ⟨i - 36608, by omega, by omega⟩)
  by_cases h287: i < 36864
  · exact key 36736 128 c287 (List.mem_range'.mpr ⟨i - 36736, by omega, by omega⟩)
  by_cases h288: i < 36992
  · exact key 36864 128 c288 (List.mem_range'.mpr ⟨i - 36864, by omega, by omega⟩)
  by_cases h289: i < 37120
  · exact key 36992 128 c289 (List.mem_range'.mpr ⟨i - 36992, by omega, by omega⟩)
  by_cases h290: i < 37248
  · exact key 37120 128 c290 (List.mem_range'.mpr ⟨i - 37120, by omega, by omega⟩)
  by_cases h291: i < 37376
  · exact key 37248 128 c291 (List.mem_range'.mpr ⟨i - 37248, by omega, by omega⟩)
  by_cases h292: i < 37504
  · exact key 37376 128 c292 (List.mem_range'.mpr ⟨i - 37376, by omega, by omega⟩)
  by_cases h293: i < 37632
  · exact key 37504 128 c293 (List.mem_range'.mpr ⟨i - 37504, by omega, by omega⟩)
  by_cases h294: i < 37760
  · exact key 37632 128 c294 (List.mem_range'.mpr ⟨i - 37632, by omega, by omega⟩)
  by_cases h295: i < 37888
  · exact key 37760 128 c295 (List.mem_range'.mpr ⟨i - 37760, by omega, by omega⟩)
  by_cases h296: i < 38016
  · exact key 37888 128 c296 (List.mem_range'.mpr ⟨i - 37888, by omega, by omega⟩)
  by_cases h297: i < 38144
  · exact key 38016 128 c297 (List.mem_range'.mpr ⟨i - 38016, by omega, by omega⟩)
  by_cases h298: i < 38272
  · exact key 38144 128 c298 (List.mem_range'.mpr ⟨i - 38144, by omega, by omega⟩)
  by_cases h299: i < 38400
  · exact key 38272 128 c299 (List.mem_range'.mpr ⟨i - 38272, by omega, by omega⟩)
  by_cases h300: i < 38528
  · exact key 38400 128 c300 (List.mem_range'.mpr ⟨i - 38400, by omega, by omega⟩)
  by_cases h301: i < 38656
  · exact key 38528 128 c301 (List.mem_range'.mpr ⟨i - 38528, by omega, by omega⟩)
  by_cases h302: i < 38784
  · exact key 38656 128 c302 (List.mem_range'.mpr ⟨i - 38656, by omega, by omega⟩)
  by_cases h303: i < 38912
  · exact key 38784 128 c303 (List.mem_range'.mpr ⟨i - 38784, by omega, by omega⟩)
  by_cases h304: i < 39040
  · exact key 38912 128 c304 (List.mem_range'.mpr ⟨i - 38912, by omega, by omega⟩)
  by_cases h305: i < 39168
  · exact key 39040 128 c305 (List.mem_range'.mpr ⟨i - 39040, by omega, by omega⟩)
  by_cases h306: i < 39296
  · exact key 39168 128 c306 (List.mem_range'.mpr ⟨i - 39168, by omega, by omega⟩)
  by_cases h307: i < 39424
  · exact key 39296 128 c307 (List.mem_range'.mpr ⟨i - 39296, by omega, by omega⟩)
  by_cases h308: i < 39552
  · exact key 39424 128 c308 (List.mem_range'.mpr ⟨i - 39424, by omega, by omega⟩)
  by_cases h309: i < 39680
  · exact key 39552 128 c309 (List.mem_range'.mpr ⟨i - 39552, by omega, by omega⟩)
  by_cases h310: i < 39808
  · exact key 39680 128 c310 (List.mem_range'.mpr ⟨i - 39680, by omega, by omega⟩)
  by_cases h311: i < 39936
  · exact key 39808 128 c311 (List.mem_range'.mpr ⟨i - 39808, by omega, by omega⟩)
  by_cases h312: i < 40064
  · exact key 39936 128 c312 (List.mem_range'.mpr ⟨i - 39936, by omega, by omega⟩)
  by_cases h313: i < 40192
  · exact key 40064 128 c313 (List.mem_range'.mpr ⟨i - 40064, by omega, by omega⟩)
  by_cases h314: i < 40320
  · exact key 40192 128 c314 (List.mem_range'.mpr ⟨i - 40192, by omega, by omega⟩)
  by_cases h315: i < 40448
  · exact key 40320 128 c315 (List.mem_range'.mpr ⟨i - 40320, by omega, by omega⟩)
  by_cases h316: i < 40576
  · exact key 40448 128 c316 (List.mem_range'.mpr ⟨i - 40448, by omega, by omega⟩)
  by_cases h317: i < 40704
  · exact key 40576 128 c317 (List.mem_range'.mpr ⟨i - 40576, by omega, by omega⟩)
  by_cases h318: i < 40832
  · exact key 40704 128 c318 (List.mem_range'.mpr ⟨i - 40704, by omega, by omega⟩)
  by_cases h319: i < 40960
  · exact key 40832 128 c319 (List.mem_range'.mpr ⟨i - 40832, by omega, by omega⟩)
  by_cases h320: i < 41088
  · exact key 40960 128 c320 (List.mem_range'.mpr ⟨i - 40960, by omega, by omega⟩)
  by_cases h321: i < 41216
  · exact key 41088 128 c321 (List.mem_range'.mpr ⟨i - 41088, by omega, by omega⟩)
  by_cases h322: i < 41344
  · exact key 41216 128 c322 (List.mem_range'.mpr ⟨i - 41216, by omega, by omega⟩)
  by_cases h323: i < 41472
  · exact key 41344 128 c323 (List.mem_range'.mpr ⟨i - 41344, by omega, by omega⟩)
  by_cases h324: i < 41600
  · exact key 41472 128 c324 (List.mem_range'.mpr ⟨i - 41472, by omega, by omega⟩)
  by_cases h325: i < 41728
  · exact key 41600 128 c325 (List.mem_range'.mpr ⟨i - 41600, by omega, by omega⟩)
  by_cases h326: i < 41856
  · exact key 41728 128 c326 (List.mem_range'.mpr ⟨i - 41728, by omega, by omega⟩)
  by_cases h327: i < 41984
  · exact key 41856 128 c327 (List.mem_range'.mpr ⟨i - 41856, by omega, by omega⟩)
  by_cases h328: i < 42112
  · exact key 41984 128 c328 (List.mem_range'.mpr ⟨i - 41984, by omega, by omega⟩)
  by_cases h329: i < 42240
  · exact key 42112 128 c329 (List.mem_range'.mpr ⟨i - 42112, by omega, by omega⟩)
  by_cases h330: i < 42368
  · exact key 42240 128 c330 (List.mem_range'.mpr ⟨i - 42240, by omega, by omega⟩)
  by_cases h331: i < 42496
  · exact key 42368 128 c331 (List.mem_range'.mpr ⟨i - 42368, by omega, by omega⟩)
  by_cases h332: i < 42624
  · exact key 42496 128 c332 (List.mem_range'.mpr ⟨i - 42496, by omega, by omega⟩)
  by_cases h333: i < 42752
  · exact key 42624 128 c333 (List.mem_range'.mpr ⟨i - 42624, by omega, by omega⟩)
  by_cases h334: i < 42880
  · exact key 42752 128 c334 (List.mem_range'.mpr ⟨i - 42752, by omega, by omega⟩)
  by_cases h335: i < 43008
  · exact key 42880 128 c335 (List.mem_range'.mpr ⟨i - 42880, by omega, by omega⟩)
  by_cases h336: i < 43136
  · exact key 43008 128 c336 (List.mem_range'.mpr ⟨i - 43008, by omega, by omega⟩)
  by_cases h337: i < 43264
  · exact key 43136 128 c337 (List.mem_range'.mpr ⟨i - 43136, by omega, by omega⟩)
  by_cases h338: i < 43392
  · exact key 43264 128 c338 (List.mem_range'.mpr ⟨i - 43264, by omega, by omega⟩)
  by_cases h339: i < 43520
  · exact key 43392 128 c339 (List.mem_range'.mpr ⟨i - 43392, by omega, by omega⟩)
  by_cases h340: i < 43648
  · exact key 43520 128 c340 (List.mem_range'.mpr ⟨i - 43520, by omega, by omega⟩)
  by_cases h341: i < 43776
  · exact key 43648 128 c341 (List.mem_range'.mpr ⟨i - 43648, by omega, by omega⟩)
  by_cases h342: i < 43904
  · exact key 43776 128 c342 (List.mem_range'.mpr ⟨i - 43776, by omega, by omega⟩)
  by_cases h343: i < 44032
  · exact key 43904 128 c343 (List.mem_range'.mpr ⟨i - 43904, by omega, by omega⟩)
  by_cases h344: i < 44160
  · exact key 44032 128 c344 (List.mem_range'.mpr ⟨i - 44032, by omega, by omega⟩)
  by_cases h345: i < 44288
  · exact key 44160 128 c345 (List.mem_range'.mpr ⟨i - 44160, by omega, by omega⟩)
  by_cases h346: i < 44416
  · exact key 44288 128 c346 (List.mem_range'.mpr ⟨i - 44288, by omega, by omega⟩)
  by_cases h347: i < 44544
  · exact key 44416 128 c347 (List.mem_range'.mpr ⟨i - 44416, by omega, by omega⟩)
  by_cases h348: i < 44672
  · exact key 44544 128 c348 (List.mem_range'.mpr ⟨i - 44544, by omega, by omega⟩)
  by_cases h349: i < 44800
  · exact key 44672 128 c349 (List.mem_range'.mpr ⟨i - 44672, by omega, by omega⟩)
  by_cases h350: i < 44928
  · exact key 44800 128 c350 (List.mem_range'.mpr ⟨i - 44800, by omega, by omega⟩)
  by_cases h351: i < 45056
  · exact key 44928 128 c351 (List.mem_range'.mpr ⟨i - 44928, by omega, by omega⟩)
  by_cases h352: i < 45184
  · exact key 45056 128 c352 (List.mem_range'.mpr ⟨i - 45056, by omega, by omega⟩)
  by_cases h353: i < 45312
  · exact key 45184 128 c353 (List.mem_range'.mpr ⟨i - 45184, by omega, by omega⟩)
  by_cases h354: i < 45440
  · exact key 45312 128 c354 (List.mem_range'.mpr ⟨i - 45312, by omega, by omega⟩)
  by_cases h355: i < 45568
  · exact key 45440 128 c355 (List.mem_range'.mpr ⟨i - 45440, by omega, by omega⟩)
  by_cases h356: i < 45696
  · exact key 45568 128 c356 (List.mem_range'.mpr ⟨i - 45568, by omega, by omega⟩)
  by_cases h357: i < 45824
  · exact key 45696 128 c357 (List.mem_range'.mpr ⟨i - 45696, by omega, by omega⟩)
  by_cases h358: i < 45952
  · exact key 45824 128 c358 (List.mem_range'.mpr ⟨i - 45824, by omega, by omega⟩)
  by_cases h359: i < 46080
  · exact key 45952 128 c359 (List.mem_range'.mpr ⟨i - 45952, by omega, by omega⟩)
  by_cases h360: i < 46208
  · exact key 46080 128 c360 (List.mem_range'.mpr ⟨i - 46080, by omega, by omega⟩)
  by_cases h361: i < 46336
  · exact key 46208 128 c361 (List.mem_range'.mpr ⟨i - 46208, by omega, by omega⟩)
  by_cases h362: i < 46464
  · exact key 46336 128 c362 (List.mem_range'.mpr ⟨i - 46336, by omega, by omega⟩)
  by_cases h363: i < 46592
  · exact key 46464 128 c363 (List.mem_range'.mpr ⟨i - 46464, by omega, by omega⟩)
  by_cases h364: i < 46720
  · exact key 46592 128 c364 (List.mem_range'.mpr ⟨i - 46592, by omega, by omega⟩)
  by_cases h365: i < 46848
  · exact key 46720 128 c365 (List.mem_range'.mpr ⟨i - 46720, by omega, by omega⟩)
  by_cases h366: i < 46976
  · exact key 46848 128 c366 (List.mem_range'.mpr ⟨i - 46848, by omega, by omega⟩)
  by_cases h367: i < 47104
  · exact key 46976 128 c367 (List.mem_range'.mpr ⟨i - 46976, by omega, by omega⟩)
  by_cases h368: i < 47232
  · exact key 47104 128 c368 (List.mem_range'.mpr ⟨i - 47104, by omega, by omega⟩)
  by_cases h369: i < 47360
  · exact key 47232 128 c369 (List.mem_range'.mpr ⟨i - 47232, by omega, by omega⟩)
  by_cases h370: i < 47488
  · exact key 47360 128 c370 (List.mem_range'.mpr ⟨i - 47360, by omega, by omega⟩)
  by_cases h371: i < 47616
  · exact key 47488 128 c371 (List.mem_range'.mpr ⟨i - 47488, by omega, by omega⟩)
  by_cases h372: i < 47744
  · exact key 47616 128 c372 (List.mem_range'.mpr ⟨i - 47616, by omega, by omega⟩)
  by_cases h373: i < 47872
  · exact key 47744 128 c373 (List.mem_range'.mpr ⟨i - 47744, by omega, by omega⟩)
  by_cases h374: i < 48000
  · exact key 47872 128 c374 (List.mem_range'.mpr ⟨i - 47872, by omega, by omega⟩)
  by_cases h375: i < 48128
  · exact key 48000 128 c375 (List.mem_range'.mpr ⟨i - 48000, by omega, by omega⟩)
  by_cases h376: i < 48256
  · exact key 48128 128 c376 (List.mem_range'.mpr ⟨i - 48128, by omega, by omega⟩)
  by_cases h377: i < 48384
  · exact key 48256 128 c377 (List.mem_range'.mpr ⟨i - 48256, by omega, by omega⟩)
  by_cases h378: i < 48512
  · exact key 48384 128 c378 (List.mem_range'.mpr ⟨i - 48384, by omega, by omega⟩)
  by_cases h379: i < 48640
  · exact key 48512 128 c379 (List.mem_range'.mpr ⟨i - 48512, by omega, by omega⟩)
  by_cases h380: i < 48768
  · exact key 48640 128 c380 (List.mem_range'.mpr ⟨i - 48640, by omega, by omega⟩)
  by_cases h381: i < 48896
  · exact key 48768 128 c381 (List.mem_range'.mpr ⟨i - 48768, by omega, by omega⟩)
  by_cases h382: i < 49024
  · exact key 48896 128 c382 (List.mem_range'.mpr ⟨i - 48896, by omega, by omega⟩)
  by_cases h383: i < 49152
  · exact key 49024 128 c383 (List.mem_range'.mpr ⟨i - 49024, by omega, by omega⟩)
  by_cases h384: i < 49280
  · exact key 49152 128 c384 (List.mem_range'.mpr ⟨i - 49152, by omega, by omega⟩)
  by_cases h385: i < 49408
  · exact key 49280 128 c385 (List.mem_range'.mpr ⟨i - 49280, by omega, by omega⟩)
  by_cases h386: i < 49536
  · exact key 49408 128 c386 (List.mem_range'.mpr ⟨i - 49408, by omega, by omega⟩)
  by_cases h387: i < 49664
  · exact key 49536 128 c387 (List.mem_range'.mpr ⟨i - 49536, by omega, by omega⟩)
  by_cases h388: i < 49792
  · exact key 49664 128 c388 (List.mem_range'.mpr ⟨i - 49664, by omega, by omega⟩)
  by_cases h389: i < 49920
  · exact key 49792 128 c389 (List.mem_range'.mpr ⟨i - 49792, by omega, by omega⟩)
  by_cases h390: i < 50048
  · exact key 49920 128 c390 (List.mem_range'.mpr ⟨i - 49920, by omega, by omega⟩)
  by_cases h391: i < 50176
  · exact key 50048 128 c391 (List.mem_range'.mpr ⟨i - 50048, by omega, by omega⟩)
  by_cases h392: i < 50304
  · exact key 50176 128 c392 (List.mem_range'.mpr ⟨i - 50176, by omega, by omega⟩)
  by_cases h393: i < 50432
  · exact key 50304 128 c393 (List.mem_range'.mpr ⟨i - 50304, by omega, by omega⟩)
  by_cases h394: i < 50560
  · exact key 50432 128 c394 (List.mem_range'.mpr ⟨i - 50432, by omega, by omega⟩)
  by_cases h395: i < 50688
  · exact key 50560 128 c395 (List.mem_range'.mpr ⟨i - 50560, by omega, by omega⟩)
  by_cases h396: i < 50816
  · exact key 50688 128 c396 (List.mem_range'.mpr ⟨i - 50688, by omega, by omega⟩)
  by_cases h397: i < 50944
  · exact key 50816 128 c397 (List.mem_range'.mpr ⟨i - 50816, by omega, by omega⟩)
  by_cases h398: i < 51072
  · exact key 50944 128 c398 (List.mem_range'.mpr ⟨i - 50944, by omega, by omega⟩)
  by_cases h399: i < 51200
  · exact key 51072 128 c399 (List.mem_range'.mpr ⟨i - 51072, by omega, by omega⟩)
  by_cases h400: i < 51328
  · exact key 51200 128 c400 (List.mem_range'.mpr ⟨i - 51200, by omega, by omega⟩)
  by_cases h401: i < 51456
  · exact key 51328 128 c401 (List.mem_range'.mpr ⟨i - 51328, by omega, by omega⟩)
  by_cases h402: i < 51584
  · exact key 51456 128 c402 (List.mem_range'.mpr ⟨i - 51456, by omega, by omega⟩)
  by_cases h403: i < 51712
  · exact key 51584 128 c403 (List.mem_range'.mpr ⟨i - 51584, by omega, by omega⟩)
  by_cases h404: i < 51840
  · exact key 51712 128 c404 (List.mem_range'.mpr ⟨i - 51712, by omega, by omega⟩)
  by_cases h405: i < 51968
  · exact key 51840 128 c405 (List.mem_range'.mpr ⟨i - 51840, by omega, by omega⟩)
  by_cases h406: i < 52096
  · exact key 51968 128 c406 (List.mem_range'.mpr ⟨i - 51968, by omega, by omega⟩)
  by_cases h407: i < 52224
  · exact key 52096 128 c407 (List.mem_range'.mpr ⟨i - 52096, by omega, by omega⟩)
  by_cases h408: i < 52352
  · exact key 52224 128 c408 (List.mem_range'.mpr ⟨i - 52224, by omega, by omega⟩)
  by_cases h409: i < 52480
  · exact key 52352 128 c409 (List.mem_range'.mpr ⟨i - 52352, by omega, by omega⟩)
  by_cases h410: i < 52608
  · exact key 52480 128 c410 (List.mem_range'.mpr ⟨i - 52480, by omega, by omega⟩)
  by_cases h411: i < 52736
  · exact key 52608 128 c411 (List.mem_range'.mpr ⟨i - 52608, by omega, by omega⟩)
  by_cases h412: i < 52864
  · exact key 52736 128 c412 (List.mem_range'.mpr ⟨i - 52736, by omega, by omega⟩)
  by_cases h413: i < 52992
  · exact key 52864 128 c413 (List.mem_range'.mpr ⟨i - 52864, by omega, by omega⟩)
  by_cases h414: i < 53120
  · exact key 52992 128 c414 (List.mem_range'.mpr ⟨i - 52992, by omega, by omega⟩)
  by_cases h415: i < 53248
  · exact key 53120 128 c415 (List.mem_range'.mpr ⟨i - 53120, by omega, by omega⟩)
  by_cases h416: i < 53376
  · exact key 53248 128 c416 (List.mem_range'.mpr ⟨i - 53248, by omega, by omega⟩)
  by_cases h417: i < 53504
  · exact key 53376 128 c417 (List.mem_range'.mpr ⟨i - 53376, by omega, by omega⟩)
  by_cases h418: i < 53632
  · exact key 53504 128 c418 (List.mem_range'.mpr ⟨i - 53504, by omega, by omega⟩)
  by_cases h419: i < 53760
  · exact key 53632 128 c419 (List.mem_range'.mpr ⟨i - 53632, by omega, by omega⟩)
  by_cases h420: i < 53888
  · exact key 53760 128 c420 (List.mem_range'.mpr ⟨i - 53760, by omega, by omega⟩)
  by_cases h421: i < 54016
  · exact key 53888 128 c421 (List.mem_range'.mpr ⟨i - 53888, by omega, by omega⟩)
  by_cases h422: i < 54144
  · exact key 54016 128 c422 (List.mem_range'.mpr ⟨i - 54016, by omega, by omega⟩)
  by_cases h423: i < 54272
  · exact key 54144 128 c423 (List.mem_range'.mpr ⟨i - 54144, by omega, by omega⟩)
  by_cases h424: i < 54400
  · exact key 54272 128 c424 (List.mem_range'.mpr ⟨i - 54272, by omega, by omega⟩)
  by_cases h425: i < 54528
  · exact key 54400 128 c425 (List.mem_range'.mpr ⟨i - 54400, by omega, by omega⟩)
  by_cases h426: i < 54656
  · exact key 54528 128 c426 (List.mem_range'.mpr ⟨i - 54528, by omega, by omega⟩)
  by_cases h427: i < 54784
  · exact key 54656 128 c427 (List.mem_range'.mpr ⟨i - 54656, by omega, by omega⟩)
  by_cases h428: i < 54912
  · exact key 54784 128 c428 (List.mem_range'.mpr ⟨i - 54784, by omega, by omega⟩)
  by_cases h429: i < 55040
  · exact key 54912 128 c429 (List.mem_range'.mpr ⟨i - 54912, by omega, by omega⟩)
  by_cases h430: i < 55168
  · exact key 55040 128 c430 (List.mem_range'.mpr ⟨i - 55040, by omega, by omega⟩)
  by_cases h431: i < 55296
  · exact key 55168 128 c431 (List.mem_range'.mpr ⟨i - 55168, by omega, by omega⟩)
  by_cases h432: i < 55424
  · exact key 55296 128 c432 (List.mem_range'.mpr ⟨i - 55296, by omega, by omega⟩)
  by_cases h433: i < 55552
  · exact key 55424 128 c433 (List.mem_range'.mpr ⟨i - 55424, by omega, by omega⟩)
  by_cases h434: i < 55680
  · exact key 55552 128 c434 (List.mem_range'.mpr ⟨i - 55552, by omega, by omega⟩)
  by_cases h435: i < 55808
  · exact key 55680 128 c435 (List.mem_range'.mpr ⟨i - 55680, by omega, by omega⟩)
  by_cases h436: i < 55936
  · exact key 55808 128 c436 (List.mem_range'.mpr ⟨i - 55808, by omega, by omega⟩)
  by_cases h437: i < 56064
  · exact key 55936 128 c437 (List.mem_range'.mpr ⟨i - 55936, by omega, by omega⟩)
  by_cases h438: i < 56192
  · exact key 56064 128 c438 (List.mem_range'.mpr ⟨i - 56064, by omega, by omega⟩)
  by_cases h439: i < 56320
  · exact key 56192 128 c439 (List.mem_range'.mpr ⟨i - 56192, by omega, by omega⟩)
  by_cases h440: i < 56448
  · exact key 56320 128 c440 (List.mem_range'.mpr ⟨i - 56320, by omega, by omega⟩)
  by_cases h441: i < 56576
  · exact key 56448 128 c441 (List.mem_range'.mpr ⟨i - 56448, by omega, by omega⟩)
  by_cases h442: i < 56704
  · exact key 56576 128 c442 (List.mem_range'.mpr ⟨i - 56576, by omega, by omega⟩)
  by_cases h443: i < 56832
  · exact key 56704 128 c443 (List.mem_range'.mpr ⟨i - 56704, by omega, by omega⟩)
  by_cases h444: i < 56960
  · exact key 56832 128 c444 (List.mem_range'.mpr ⟨i - 56832, by omega, by omega⟩)
  by_cases h445: i < 57088
  · exact key 56960 128 c445 (List.mem_range'.mpr ⟨i - 56960, by omega, by omega⟩)
  by_cases h446: i < 57216
  · exact key 57088 128 c446 (List.mem_range'.mpr ⟨i - 57088, by omega, by omega⟩)
  by_cases h447: i < 57344
  · exact key 57216 128 c447 (List.mem_range'.mpr ⟨i - 57216, by omega, by omega⟩)
  by_cases h448: i < 57472
  · exact key 57344 128 c448 (List.mem_range'.mpr ⟨i - 57344, by omega, by omega⟩)
  by_cases h449: i < 57600
  · exact key 57472 128 c449 (List.mem_range'.mpr ⟨i - 57472, by omega, by omega⟩)
  by_cases h450: i < 57728
  · exact key 57600 128 c450 (List.mem_range'.mpr ⟨i - 57600, by omega, by omega⟩)
  by_cases h451: i < 57856
  · exact key 57728 128 c451 (List.mem_range'.mpr ⟨i - 57728, by omega, by omega⟩)
  by_cases h452: i < 57984
  · exact key 57856 128 c452 (List.mem_range'.mpr ⟨i - 57856, by omega, by omega⟩)
  by_cases h453: i < 58112
  · exact key 57984 128 c453 (List.mem_range'.mpr ⟨i - 57984, by omega, by omega⟩)
  by_cases h454: i < 58240
  · exact key 58112 128 c454 (List.mem_range'.mpr ⟨i - 58112, by omega, by omega⟩)
  by_cases h455: i < 58368
  · exact key 58240 128 c455 (List.mem_range'.mpr ⟨i - 58240, by omega, by omega⟩)
  by_cases h456: i < 58496
  · exact key 58368 128 c456 (List.mem_range'.mpr ⟨i - 58368, by omega, by omega⟩)
  by_cases h457: i < 58624
  · exact key 58496 128 c457 (List.mem_range'.mpr ⟨i - 58496, by omega, by omega⟩)
  by_cases h458: i < 58752
  · exact key 58624 128 c458 (List.mem_range'.mpr ⟨i - 58624, by omega, by omega⟩)
  by_cases h459: i < 58880
  · exact key 58752 128 c459 (List.mem_range'.mpr ⟨i - 58752, by omega, by omega⟩)
  by_cases h460: i < 59008
  · exact key 58880 128 c460 (List.mem_range'.mpr ⟨i - 58880, by omega, by omega⟩)
  by_cases h461: i < 59136
  · exact key 59008 128 c461 (List.mem_range'.mpr ⟨i - 59008, by omega, by omega⟩)
  by_cases h462: i < 59264
  · exact key 59136 128 c462 (List.mem_range'.mpr ⟨i - 59136, by omega, by omega⟩)
  by_cases h463: i < 59392
  · exact key 59264 128 c463 (List.mem_range'.mpr ⟨i - 59264, by omega, by omega⟩)
  by_cases h464: i < 59520
  · exact key 59392 128 c464 (List.mem_range'.mpr ⟨i - 59392, by omega, by omega⟩)
  by_cases h465: i < 59648
  · exact key 59520 128 c465 (List.mem_range'.mpr ⟨i - 59520, by omega, by omega⟩)
  by_cases h466: i < 59776
  · exact key 59648 128 c466 (List.mem_range'.mpr ⟨i - 59648, by omega, by omega⟩)
  by_cases h467: i < 59904
  · exact key 59776 128 c467 (List.mem_range'.mpr ⟨i - 59776, by omega, by omega⟩)
  by_cases h468: i < 60032
  · exact key 59904 128 c468 (List.mem_range'.mpr ⟨i - 59904, by omega, by omega⟩)
  by_cases h469: i < 60160
  · exact key 60032 128 c469 (List.mem_range'.mpr ⟨i - 60032, by omega, by omega⟩)
  by_cases h470: i < 60288
  · exact key 60160 128 c470 (List.mem_range'.mpr ⟨i - 60160, by omega, by omega⟩)
  by_cases h471: i < 60416
  · exact key 60288 128 c471 (List.mem_range'.mpr ⟨i - 60288, by omega, by omega⟩)
  by_cases h472: i < 60544
  · exact key 60416 128 c472 (List.mem_range'.mpr ⟨i - 60416, by omega, by omega⟩)
  by_cases h473: i < 60672
  · exact key 60544 128 c473 (List.mem_range'.mpr ⟨i - 60544, by omega, by omega⟩)
  by_cases h474: i < 60800
  · exact key 60672 128 c474 (List.mem_range'.mpr ⟨i - 60672, by omega, by omega⟩)
  by_cases h475: i < 60928
  · exact key 60800 128 c475 (List.mem_range'.mpr ⟨i - 60800, by omega, by omega⟩)
  by_cases h476: i < 61056
  · exact key 60928 128 c476 (List.mem_range'.mpr ⟨i - 60928, by omega, by omega⟩)
  by_cases h477: i < 61184
  · exact key 61056 128 c477 (List.mem_range'.mpr ⟨i - 61056, by omega, by omega⟩)
  by_cases h478: i < 61312
  · exact key 61184 128 c478 (List.mem_range'.mpr ⟨i - 61184, by omega, by omega⟩)
  by_cases h479: i < 61440
  · exact key 61312 128 c479 (List.mem_range'.mpr ⟨i - 61312, by omega, by omega⟩)
  by_cases h480: i < 61568
  · exact key 61440 128 c480 (List.mem_range'.mpr ⟨i - 61440, by omega, by omega⟩)
  by_cases h481: i < 61696
  · exact key 61568 128 c481 (List.mem_range'.mpr ⟨i - 61568, by omega, by omega⟩)
  by_cases h482: i < 61824
  · exact key 61696 128 c482 (List.mem_range'.mpr ⟨i - 61696, by omega, by omega⟩)
  by_cases h483: i < 61952
  · exact key 61824 128 c483 (List.mem_range'.mpr ⟨i - 61824, by omega, by omega⟩)
  by_cases h484: i < 62080
  · exact key 61952 128 c484 (List.mem_range'.mpr ⟨i - 61952, by omega, by omega⟩)
  by_cases h485: i < 62208
  · exact key 62080 128 c485 (List.mem_range'.mpr ⟨i - 62080, by omega, by omega⟩)
  by_cases h486: i < 62336
  · exact key 62208 128 c486 (List.mem_range'.mpr ⟨i - 62208, by omega, by omega⟩)
  by_cases h487: i < 62464
  · exact key 62336 128 c487 (List.mem_range'.mpr ⟨i - 62336, by omega, by omega⟩)
  by_cases h488: i < 62592
  · exact key 62464 128 c488 (List.mem_range'.mpr ⟨i - 62464, by omega, by omega⟩)
  by_cases h489: i < 62720
  · exact key 62592 128 c489 (List.mem_range'.mpr ⟨i - 62592, by omega, by omega⟩)
  by_cases h490: i < 62848
  · exact key 62720 128 c490 (List.mem_range'.mpr ⟨i - 62720, by omega, by omega⟩)
  by_cases h491: i < 62976
  · exact key 62848 128 c491 (List.mem_range'.mpr ⟨i - 62848, by omega, by omega⟩)
  by_cases h492: i < 63104
  · exact key 62976 128 c492 (List.mem_range'.mpr ⟨i - 62976, by omega, by omega⟩)
  by_cases h493: i < 63232
  · exact key 63104 128 c493 (List.mem_range'.mpr ⟨i - 63104, by omega, by omega⟩)
  by_cases h494: i < 63360
  · exact key 63232 128 c494 (List.mem_range'.mpr ⟨i - 63232, by omega, by omega⟩)
  by_cases h495: i < 63488
  · exact key 63360 128 c495 (List.mem_range'.mpr ⟨i - 63360, by omega, by omega⟩)
  by_cases h496: i < 63616
  · exact key 63488 128 c496 (List.mem_range'.mpr ⟨i - 63488, by omega, by omega⟩)
  by_cases h497: i < 63744
  · exact key 63616 128 c497 (List.mem_range'.mpr ⟨i - 63616, by omega, by omega⟩)
  by_cases h498: i < 63872
  · exact key 63744 128 c498 (List.mem_range'.mpr ⟨i - 63744, by omega, by omega⟩)
  by_cases h499: i < 64000
  · exact key 63872 128 c499 (List.mem_range'.mpr ⟨i - 63872, by omega, by omega⟩)
  by_cases h500: i < 64128
  · exact key 64000 128 c500 (List.mem_range'.mpr ⟨i - 64000, by omega, by omega⟩)
  by_cases h501: i < 64256
  · exact key 64128 128 c501 (List.mem_range'.mpr ⟨i - 64128, by omega, by omega⟩)
  by_cases h502: i < 64384
  · exact key 64256 128 c502 (List.mem_range'.mpr ⟨i - 64256, by omega, by omega⟩)
  by_cases h503: i < 64512
  · exact key 64384 128 c503 (List.mem_range'.mpr ⟨i - 64384, by omega, by omega⟩)
  by_cases h504: i < 64640
  · exact key 64512 128 c504 (List.mem_range'.mpr ⟨i - 64512, by omega, by omega⟩)
  by_cases h505: i < 64768
  · exact key 64640 128 c505 (List.mem_range'.mpr ⟨i - 64640, by omega, by omega⟩)
  by_cases h506: i < 64896
  · exact key 64768 128 c506 (List.mem_range'.mpr ⟨i - 64768, by omega, by omega⟩)
  by_cases h507: i < 65024
  · exact key 64896 128 c507 (List.mem_range'.mpr ⟨i - 64896, by omega, by omega⟩)
  by_cases h508: i < 65152
  · exact key 65024 128 c508 (List.mem_range'.mpr ⟨i - 65024, by omega, by omega⟩)
  by_cases h509: i < 65280
  · exact key 65152 128 c509 (List.mem_range'.mpr ⟨i - 65152, by omega, by omega⟩)
  by_cases h510: i < 65408
  · exact key 65280 128 c510 (List.mem_range'.mpr ⟨i - 65280, by omega, by omega⟩)
  exact key 65408 128 c511 (List.mem_range'.mpr ⟨i - 65408, by omega, by omega⟩)
#print axioms Astra.Tri.checked
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
