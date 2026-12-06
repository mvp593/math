/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Quartic.SourceDetectorContactProduct

/-! The cutoff product is certified in 19 blocks. Binary shifts keep the
scaled bounds in a form the kernel can evaluate without expanding powers. -/
namespace Quartic

set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem sourceChunkProd_block_0 :
    sourceChunkProd 0 4096 ≤ (14747675 <<< 11600) := by
  decide +kernel

theorem sourceChunkProd_block_1 :
    sourceChunkProd 4096 4096 ≤ (13254346 <<< 11624) := by
  decide +kernel

theorem sourceChunkProd_block_2 :
    sourceChunkProd 8192 4096 ≤ (12328841 <<< 11714) := by
  decide +kernel

theorem sourceChunkProd_block_3 :
    sourceChunkProd 12288 4096 ≤ (13026043 <<< 11873) := by
  decide +kernel

theorem sourceChunkProd_block_4 :
    sourceChunkProd 16384 4096 ≤ (10147209 <<< 11651) := by
  decide +kernel

theorem sourceChunkProd_block_5 :
    sourceChunkProd 20480 4096 ≤ (8425278 <<< 11919) := by
  decide +kernel

theorem sourceChunkProd_block_6 :
    sourceChunkProd 24576 4096 ≤ (14174351 <<< 11708) := by
  decide +kernel

theorem sourceChunkProd_block_7 :
    sourceChunkProd 28672 4096 ≤ (14218211 <<< 11544) := by
  decide +kernel

theorem sourceChunkProd_block_8 :
    sourceChunkProd 32768 4096 ≤ (13299609 <<< 11924) := by
  decide +kernel

theorem sourceChunkProd_block_9 :
    sourceChunkProd 36864 4096 ≤ (11252247 <<< 11564) := by
  decide +kernel

theorem sourceChunkProd_block_10 :
    sourceChunkProd 40960 4096 ≤ (11498092 <<< 11981) := by
  decide +kernel

theorem sourceChunkProd_block_11 :
    sourceChunkProd 45056 4096 ≤ (15290820 <<< 11557) := by
  decide +kernel

theorem sourceChunkProd_block_12 :
    sourceChunkProd 49152 4096 ≤ (9122087 <<< 11897) := by
  decide +kernel

theorem sourceChunkProd_block_13 :
    sourceChunkProd 53248 4096 ≤ (11551734 <<< 12014) := by
  decide +kernel

theorem sourceChunkProd_block_14 :
    sourceChunkProd 57344 4096 ≤ (10119870 <<< 11552) := by
  decide +kernel

theorem sourceChunkProd_block_15 :
    sourceChunkProd 61440 4096 ≤ (8561430 <<< 11559) := by
  decide +kernel

theorem sourceChunkProd_block_16 :
    sourceChunkProd 65536 4096 ≤ (9531802 <<< 11656) := by
  decide +kernel

theorem sourceChunkProd_block_17 :
    sourceChunkProd 69632 4096 ≤ (13989510 <<< 12073) := by
  decide +kernel

theorem sourceChunkProd_block_18 :
    sourceChunkProd 73728 2449 ≤ (12313150 <<< 7037) := by
  decide +kernel

/-- Combining scaled upper bounds adds their binary exponents. -/
private theorem sourceMul_le_shift {a b m n e f : ℕ}
    (ha : a ≤ m <<< e) (hb : b ≤ n <<< f) :
    a * b ≤ (m * n) <<< (e + f) := by
  simp only [Nat.shiftLeft_eq] at ha hb ⊢
  calc a * b ≤ (m * 2 ^ e) * (n * 2 ^ f) := Nat.mul_le_mul ha hb
    _ = m * n * 2 ^ (e + f) := by rw [pow_add]; ac_rfl

/-- The full candidate product is bounded by the accumulated mantissa. -/
theorem sourceChunkProd_full_bound :
    sourceChunkProd 0 76177 ≤ (213323946009225325520876693535626601083030311058399833695658648067182795084357827295456791293928858668103540844658012372117726400000000 <<< 218447) := by
  have P1 : sourceChunkProd 0 8192 ≤ (195470787145550 <<< 23224) := by
    rw [sourceChunkProd_split 0 4096 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 4096) (sourceChunkProd 4096 4096)
      14747675 13254346 11600 11624 sourceChunkProd_block_0 sourceChunkProd_block_1
    rw [show (14747675 : ℕ) * 13254346 = 195470787145550 by decide +kernel,
      show (11600 : ℕ) + 11624 = 23224 by decide +kernel] at h
    exact h
  have P2 : sourceChunkProd 0 12288 ≤ (2409928254862329807550 <<< 34938) := by
    rw [sourceChunkProd_split 0 8192 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 8192) (sourceChunkProd 8192 4096)
      195470787145550 12328841 23224 11714 P1 sourceChunkProd_block_2
    rw [show (195470787145550 : ℕ) * 12328841 = 2409928254862329807550 by decide +kernel,
      show (23224 : ℕ) + 11714 = 34938 by decide +kernel] at h
    exact h
  have P3 : sourceChunkProd 0 16384 ≤ (31391829074751667153328024650 <<< 46811) := by
    rw [sourceChunkProd_split 0 12288 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 12288) (sourceChunkProd 12288 4096)
      2409928254862329807550 13026043 34938 11873 P2 sourceChunkProd_block_3
    rw [show (2409928254862329807550 : ℕ) * 13026043 = 31391829074751667153328024650 by decide +kernel,
      show (34938 : ℕ) + 11873 = 46811 by decide +kernel] at h
    exact h
  have P4 : sourceChunkProd 0 20480 ≤ (318539450513781789703254511680701850 <<< 58462) := by
    rw [sourceChunkProd_split 0 16384 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 16384) (sourceChunkProd 16384 4096)
      31391829074751667153328024650 10147209 46811 11651 P3 sourceChunkProd_block_4
    rw [show (31391829074751667153328024650 : ℕ) * 10147209 = 318539450513781789703254511680701850 by decide +kernel,
      show (46811 : ℕ) + 11651 = 58462 by decide +kernel] at h
    exact h
  have P5 : sourceChunkProd 0 24576 ≤ (2683783424545854409587456765664160321364300 <<< 70381) := by
    rw [sourceChunkProd_split 0 20480 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 20480) (sourceChunkProd 20480 4096)
      318539450513781789703254511680701850 8425278 58462 11919 P4 sourceChunkProd_block_5
    rw [show (318539450513781789703254511680701850 : ℕ) * 8425278 = 2683783424545854409587456765664160321364300 by decide +kernel,
      show (58462 : ℕ) + 11919 = 70381 by decide +kernel] at h
    exact h
  have P6 : sourceChunkProd 0 28672 ≤ (38040888267494955996390377393848556515290387069300 <<< 82089) := by
    rw [sourceChunkProd_split 0 24576 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 24576) (sourceChunkProd 24576 4096)
      2683783424545854409587456765664160321364300 14174351 70381 11708 P5 sourceChunkProd_block_6
    rw [show (2683783424545854409587456765664160321364300 : ℕ) * 14174351 = 38040888267494955996390377393848556515290387069300 by decide +kernel,
      show (70381 : ℕ) + 11708 = 82089 by decide +kernel] at h
    exact h
  have P7 : sourceChunkProd 0 32768 ≤ (540873376014667725792393624155368878579823449622979022300 <<< 93633) := by
    rw [sourceChunkProd_split 0 28672 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 28672) (sourceChunkProd 28672 4096)
      38040888267494955996390377393848556515290387069300 14218211 82089 11544 P6 sourceChunkProd_block_7
    rw [show (38040888267494955996390377393848556515290387069300 : ℕ) * 14218211 = 540873376014667725792393624155368878579823449622979022300 by decide +kernel,
      show (82089 : ℕ) + 11544 = 93633 by decide +kernel] at h
    exact h
  have P8 : sourceChunkProd 0 36864 ≤ (7193404419505059017958050375359361335880127169016818411792280700 <<< 105557) := by
    rw [sourceChunkProd_split 0 32768 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 32768) (sourceChunkProd 32768 4096)
      540873376014667725792393624155368878579823449622979022300 13299609 93633 11924 P7 sourceChunkProd_block_8
    rw [show (540873376014667725792393624155368878579823449622979022300 : ℕ) * 13299609 = 7193404419505059017958050375359361335880127169016818411792280700 by decide +kernel,
      show (93633 : ℕ) + 11924 = 105557 by decide +kernel] at h
    exact h
  have P9 : sourceChunkProd 0 40960 ≤ (80941963299162541819641418461986247513573153297187987923634455129732900 <<< 117121) := by
    rw [sourceChunkProd_split 0 36864 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 36864) (sourceChunkProd 36864 4096)
      7193404419505059017958050375359361335880127169016818411792280700 11252247 105557 11564 P8 sourceChunkProd_block_9
    rw [show (7193404419505059017958050375359361335880127169016818411792280700 : ℕ) * 11252247 = 80941963299162541819641418461986247513573153297187987923634455129732900 by decide +kernel,
      show (105557 : ℕ) + 11564 = 117121 by decide +kernel] at h
    exact h
  have P10 : sourceChunkProd 0 45056 ≤ (930678140674394428796084436486416376645835365341170826440837939451540819626800 <<< 129102) := by
    rw [sourceChunkProd_split 0 40960 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 40960) (sourceChunkProd 40960 4096)
      80941963299162541819641418461986247513573153297187987923634455129732900 11498092 117121 11981 P9 sourceChunkProd_block_10
    rw [show (80941963299162541819641418461986247513573153297187987923634455129732900 : ℕ) * 11498092 = 930678140674394428796084436486416376645835365341170826440837939451540819626800 by decide +kernel,
      show (117121 : ℕ) + 11981 = 129102 by decide +kernel] at h
    exact h
  have P11 : sourceChunkProd 0 49152 ≤ (14230831926986843819723743823115225260343672321066081696358093581324409395565865976000 <<< 140659) := by
    rw [sourceChunkProd_split 0 45056 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 45056) (sourceChunkProd 45056 4096)
      930678140674394428796084436486416376645835365341170826440837939451540819626800 15290820 129102 11557 P10 sourceChunkProd_block_11
    rw [show (930678140674394428796084436486416376645835365341170826440837939451540819626800 : ℕ) * 15290820 = 14230831926986843819723743823115225260343672321066081696358093581324409395565865976000 by decide +kernel,
      show (129102 : ℕ) + 11557 = 140659 by decide +kernel] at h
    exact h
  have P12 : sourceChunkProd 0 53248 ≤ (129814886920351637178932307120169695849452628812256729983286112802982837729969243663411912000 <<< 152556) := by
    rw [sourceChunkProd_split 0 49152 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 49152) (sourceChunkProd 49152 4096)
      14230831926986843819723743823115225260343672321066081696358093581324409395565865976000 9122087 140659 11897 P11 sourceChunkProd_block_12
    rw [show (14230831926986843819723743823115225260343672321066081696358093581324409395565865976000 : ℕ) * 9122087 = 129814886920351637178932307120169695849452628812256729983286112802982837729969243663411912000 by decide +kernel,
      show (140659 : ℕ) + 11897 = 152556 by decide +kernel] at h
    exact h
  have P13 : sourceChunkProd 0 57344 ≤ (1499587042943981299155536415858506361313780813639925684476745620994052148021768530980919939855408000 <<< 164570) := by
    rw [sourceChunkProd_split 0 53248 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 53248) (sourceChunkProd 53248 4096)
      129814886920351637178932307120169695849452628812256729983286112802982837729969243663411912000 11551734 152556 12014 P12 sourceChunkProd_block_13
    rw [show (129814886920351637178932307120169695849452628812256729983286112802982837729969243663411912000 : ℕ) * 11551734 = 1499587042943981299155536415858506361313780813639925684476745620994052148021768530980919939855408000 by decide +kernel,
      show (152556 : ℕ) + 12014 = 164570 by decide +kernel] at h
    exact h
  have P14 : sourceChunkProd 0 61440 ≤ (15175625928277508029885138308754022770668491042530274736565683707529078511201054703617882271744547756960000 <<< 176122) := by
    rw [sourceChunkProd_split 0 57344 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 57344) (sourceChunkProd 57344 4096)
      1499587042943981299155536415858506361313780813639925684476745620994052148021768530980919939855408000 10119870 164570 11552 P13 sourceChunkProd_block_14
    rw [show (1499587042943981299155536415858506361313780813639925684476745620994052148021768530980919939855408000 : ℕ) * 10119870 = 15175625928277508029885138308754022770668491042530274736565683707529078511201054703617882271744547756960000 by decide +kernel,
      show (164570 : ℕ) + 11552 = 176122 by decide +kernel] at h
    exact h
  have P15 : sourceChunkProd 0 65536 ≤ (129925059091132905572299519670715953169484339266249970037875541464150678638152045771195245817781923502870052800000 <<< 187681) := by
    rw [sourceChunkProd_split 0 61440 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 61440) (sourceChunkProd 61440 4096)
      15175625928277508029885138308754022770668491042530274736565683707529078511201054703617882271744547756960000 8561430 176122 11559 P14 sourceChunkProd_block_15
    rw [show (15175625928277508029885138308754022770668491042530274736565683707529078511201054703617882271744547756960000 : ℕ) * 8561430 = 129925059091132905572299519670715953169484339266249970037875541464150678638152045771195245817781923502870052800000 by decide +kernel,
      show (176122 : ℕ) + 11559 = 187681 by decide +kernel] at h
    exact h
  have P16 : sourceChunkProd 0 69632 ≤ (1238419938094978811599855706196369663852797163986719996906962161879074366944494946185970386476425374008503775019145600000 <<< 199337) := by
    rw [sourceChunkProd_split 0 65536 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 65536) (sourceChunkProd 65536 4096)
      129925059091132905572299519670715953169484339266249970037875541464150678638152045771195245817781923502870052800000 9531802 187681 11656 P15 sourceChunkProd_block_16
    rw [show (129925059091132905572299519670715953169484339266249970037875541464150678638152045771195245817781923502870052800000 : ℕ) * 9531802 = 1238419938094978811599855706196369663852797163986719996906962161879074366944494946185970386476425374008503775019145600000 by decide +kernel,
      show (187681 : ℕ) + 11656 = 199337 by decide +kernel] at h
    exact h
  have P17 : sourceChunkProd 0 73728 ≤ (17324888108179087034664297400391175376165344453563859263929916233228929647113681494618094581315817533945703645668087562656000000 <<< 211410) := by
    rw [sourceChunkProd_split 0 69632 4096, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 69632) (sourceChunkProd 69632 4096)
      1238419938094978811599855706196369663852797163986719996906962161879074366944494946185970386476425374008503775019145600000 13989510 199337 12073 P16 sourceChunkProd_block_17
    rw [show (1238419938094978811599855706196369663852797163986719996906962161879074366944494946185970386476425374008503775019145600000 : ℕ) * 13989510 = 17324888108179087034664297400391175376165344453563859263929916233228929647113681494618094581315817533945703645668087562656000000 by decide +kernel,
      show (199337 : ℕ) + 12073 = 211410 by decide +kernel] at h
    exact h
  have P18 : sourceChunkProd 0 76177 ≤ (213323946009225325520876693535626601083030311058399833695658648067182795084357827295456791293928858668103540844658012372117726400000000 <<< 218447) := by
    rw [sourceChunkProd_split 0 73728 2449, Nat.zero_add]
    have h := @sourceMul_le_shift (sourceChunkProd 0 73728) (sourceChunkProd 73728 2449)
      17324888108179087034664297400391175376165344453563859263929916233228929647113681494618094581315817533945703645668087562656000000 12313150 211410 7037 P17 sourceChunkProd_block_18
    rw [show (17324888108179087034664297400391175376165344453563859263929916233228929647113681494618094581315817533945703645668087562656000000 : ℕ) * 12313150 = 213323946009225325520876693535626601083030311058399833695658648067182795084357827295456791293928858668103540844658012372117726400000000 by decide +kernel,
      show (211410 : ℕ) + 7037 = 218447 by decide +kernel] at h
    exact h
  exact P18

/-! ## The certificate -/

/-- The block product of the whole candidate range is the `Finset` product. -/
theorem sourceChunkProd_zero_eq_finset (k : ℕ) :
    sourceChunkProd 0 k =
      ∏ n ∈ Finset.range k, (if sourceTrialPrime n then n * (n + 1) else 1) := by
  rw [sourceChunkProd_eq_prod, ← List.range_eq_range']
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.prod_append, Finset.prod_range_succ, ih]
    simp

/-- The final arithmetic comparison, checked by the kernel. -/
theorem sourceContactProduct_mantissa_bound :
    67 * 210 ^ 300 * 76176 * ((213323946009225325520876693535626601083030311058399833695658648067182795084357827295456791293928858668103540844658012372117726400000000 <<< 218447)) < (1 <<< 221230) := by
  decide +kernel

/-- The integer product certificate. -/
theorem sourceContactProduct_certificate :
    67 * 210 ^ 300 * 76176 * (∏ p ∈ sourceCutoffPrimes, p * (p + 1)) < 2 ^ 221230 := by
  rw [sourceCutoffPairProduct_eq_finset, ← sourceChunkProd_zero_eq_finset]
  rw [← Nat.one_shiftLeft]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ sourceChunkProd_full_bound)
    sourceContactProduct_mantissa_bound

/-- The source's asserted numerical bound on the contact-height constant. -/
theorem sourceContactQuadraticConstant_lt_sourceContactDyadic :
    sourceContactQuadraticConstant ((210 : ℝ) ^ 300) < sourceContactDyadic 221231 :=
  sourceContactConstant_lt_of_product_certificate sourceContactProduct_certificate

end Quartic
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
