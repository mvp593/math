/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
module

public import Submission.CatalanMeasure.GenD.Signed.RouteI.CellIntCert3
@[expose] public section

namespace CatalanMeasure.GenD.Signed.RouteI.ShiftedContour

open Set Finset Real
open IntervalNodesData HCirc

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock96 : (List.range' 24576 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock97 : (List.range' 24832 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock98 : (List.range' 25088 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock99 : (List.range' 25344 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock100 : (List.range' 25600 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock101 : (List.range' 25856 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock102 : (List.range' 26112 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock103 : (List.range' 26368 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock104 : (List.range' 26624 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock105 : (List.range' 26880 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock106 : (List.range' 27136 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock107 : (List.range' 27392 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock108 : (List.range' 27648 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock109 : (List.range' 27904 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock110 : (List.range' 28160 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock111 : (List.range' 28416 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock112 : (List.range' 28672 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock113 : (List.range' 28928 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock114 : (List.range' 29184 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock115 : (List.range' 29440 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock116 : (List.range' 29696 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock117 : (List.range' 29952 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock118 : (List.range' 30208 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock119 : (List.range' 30464 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock120 : (List.range' 30720 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock121 : (List.range' 30976 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock122 : (List.range' 31232 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock123 : (List.range' 31488 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock124 : (List.range' 31744 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock125 : (List.range' 32000 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock126 : (List.range' 32256 256).all checkCellInt = true := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
theorem cellIntBlock127 : (List.range' 32512 256).all checkCellInt = true := by
  decide +kernel


set_option maxRecDepth 12000 in
private theorem append_block (a n : ℕ)
    (h1 : (List.range' a n).all checkCellInt = true)
    (h2 : (List.range' (a + n) 256).all checkCellInt = true) :
    (List.range' a (n + 256)).all checkCellInt = true := by
  have e : List.range' a (n + 256) = List.range' a n ++ List.range' (a + n) 256 := by
    rw [← List.range'_append]
    simp
  rw [e, List.all_append, Bool.and_eq_true]
  exact ⟨h1, h2⟩

set_option maxRecDepth 12000 in
private theorem all_blocks128 :
    (List.range' 0 32768).all checkCellInt = true := by
  have key : ∀ (a n : ℕ), (List.range' a n).all checkCellInt = true →
      (List.range' (a + n) 256).all checkCellInt = true →
      (List.range' a (n + 256)).all checkCellInt = true := fun a n h1 h2 => append_block a n h1 h2
  have s0 : (List.range' 0 256).all checkCellInt = true := cellIntBlock0
  have s1 : (List.range' 0 512).all checkCellInt = true := key 0 256 s0 cellIntBlock1
  have s2 : (List.range' 0 768).all checkCellInt = true := key 0 512 s1 cellIntBlock2
  have s3 : (List.range' 0 1024).all checkCellInt = true := key 0 768 s2 cellIntBlock3
  have s4 : (List.range' 0 1280).all checkCellInt = true := key 0 1024 s3 cellIntBlock4
  have s5 : (List.range' 0 1536).all checkCellInt = true := key 0 1280 s4 cellIntBlock5
  have s6 : (List.range' 0 1792).all checkCellInt = true := key 0 1536 s5 cellIntBlock6
  have s7 : (List.range' 0 2048).all checkCellInt = true := key 0 1792 s6 cellIntBlock7
  have s8 : (List.range' 0 2304).all checkCellInt = true := key 0 2048 s7 cellIntBlock8
  have s9 : (List.range' 0 2560).all checkCellInt = true := key 0 2304 s8 cellIntBlock9
  have s10 : (List.range' 0 2816).all checkCellInt = true := key 0 2560 s9 cellIntBlock10
  have s11 : (List.range' 0 3072).all checkCellInt = true := key 0 2816 s10 cellIntBlock11
  have s12 : (List.range' 0 3328).all checkCellInt = true := key 0 3072 s11 cellIntBlock12
  have s13 : (List.range' 0 3584).all checkCellInt = true := key 0 3328 s12 cellIntBlock13
  have s14 : (List.range' 0 3840).all checkCellInt = true := key 0 3584 s13 cellIntBlock14
  have s15 : (List.range' 0 4096).all checkCellInt = true := key 0 3840 s14 cellIntBlock15
  have s16 : (List.range' 0 4352).all checkCellInt = true := key 0 4096 s15 cellIntBlock16
  have s17 : (List.range' 0 4608).all checkCellInt = true := key 0 4352 s16 cellIntBlock17
  have s18 : (List.range' 0 4864).all checkCellInt = true := key 0 4608 s17 cellIntBlock18
  have s19 : (List.range' 0 5120).all checkCellInt = true := key 0 4864 s18 cellIntBlock19
  have s20 : (List.range' 0 5376).all checkCellInt = true := key 0 5120 s19 cellIntBlock20
  have s21 : (List.range' 0 5632).all checkCellInt = true := key 0 5376 s20 cellIntBlock21
  have s22 : (List.range' 0 5888).all checkCellInt = true := key 0 5632 s21 cellIntBlock22
  have s23 : (List.range' 0 6144).all checkCellInt = true := key 0 5888 s22 cellIntBlock23
  have s24 : (List.range' 0 6400).all checkCellInt = true := key 0 6144 s23 cellIntBlock24
  have s25 : (List.range' 0 6656).all checkCellInt = true := key 0 6400 s24 cellIntBlock25
  have s26 : (List.range' 0 6912).all checkCellInt = true := key 0 6656 s25 cellIntBlock26
  have s27 : (List.range' 0 7168).all checkCellInt = true := key 0 6912 s26 cellIntBlock27
  have s28 : (List.range' 0 7424).all checkCellInt = true := key 0 7168 s27 cellIntBlock28
  have s29 : (List.range' 0 7680).all checkCellInt = true := key 0 7424 s28 cellIntBlock29
  have s30 : (List.range' 0 7936).all checkCellInt = true := key 0 7680 s29 cellIntBlock30
  have s31 : (List.range' 0 8192).all checkCellInt = true := key 0 7936 s30 cellIntBlock31
  have s32 : (List.range' 0 8448).all checkCellInt = true := key 0 8192 s31 cellIntBlock32
  have s33 : (List.range' 0 8704).all checkCellInt = true := key 0 8448 s32 cellIntBlock33
  have s34 : (List.range' 0 8960).all checkCellInt = true := key 0 8704 s33 cellIntBlock34
  have s35 : (List.range' 0 9216).all checkCellInt = true := key 0 8960 s34 cellIntBlock35
  have s36 : (List.range' 0 9472).all checkCellInt = true := key 0 9216 s35 cellIntBlock36
  have s37 : (List.range' 0 9728).all checkCellInt = true := key 0 9472 s36 cellIntBlock37
  have s38 : (List.range' 0 9984).all checkCellInt = true := key 0 9728 s37 cellIntBlock38
  have s39 : (List.range' 0 10240).all checkCellInt = true := key 0 9984 s38 cellIntBlock39
  have s40 : (List.range' 0 10496).all checkCellInt = true := key 0 10240 s39 cellIntBlock40
  have s41 : (List.range' 0 10752).all checkCellInt = true := key 0 10496 s40 cellIntBlock41
  have s42 : (List.range' 0 11008).all checkCellInt = true := key 0 10752 s41 cellIntBlock42
  have s43 : (List.range' 0 11264).all checkCellInt = true := key 0 11008 s42 cellIntBlock43
  have s44 : (List.range' 0 11520).all checkCellInt = true := key 0 11264 s43 cellIntBlock44
  have s45 : (List.range' 0 11776).all checkCellInt = true := key 0 11520 s44 cellIntBlock45
  have s46 : (List.range' 0 12032).all checkCellInt = true := key 0 11776 s45 cellIntBlock46
  have s47 : (List.range' 0 12288).all checkCellInt = true := key 0 12032 s46 cellIntBlock47
  have s48 : (List.range' 0 12544).all checkCellInt = true := key 0 12288 s47 cellIntBlock48
  have s49 : (List.range' 0 12800).all checkCellInt = true := key 0 12544 s48 cellIntBlock49
  have s50 : (List.range' 0 13056).all checkCellInt = true := key 0 12800 s49 cellIntBlock50
  have s51 : (List.range' 0 13312).all checkCellInt = true := key 0 13056 s50 cellIntBlock51
  have s52 : (List.range' 0 13568).all checkCellInt = true := key 0 13312 s51 cellIntBlock52
  have s53 : (List.range' 0 13824).all checkCellInt = true := key 0 13568 s52 cellIntBlock53
  have s54 : (List.range' 0 14080).all checkCellInt = true := key 0 13824 s53 cellIntBlock54
  have s55 : (List.range' 0 14336).all checkCellInt = true := key 0 14080 s54 cellIntBlock55
  have s56 : (List.range' 0 14592).all checkCellInt = true := key 0 14336 s55 cellIntBlock56
  have s57 : (List.range' 0 14848).all checkCellInt = true := key 0 14592 s56 cellIntBlock57
  have s58 : (List.range' 0 15104).all checkCellInt = true := key 0 14848 s57 cellIntBlock58
  have s59 : (List.range' 0 15360).all checkCellInt = true := key 0 15104 s58 cellIntBlock59
  have s60 : (List.range' 0 15616).all checkCellInt = true := key 0 15360 s59 cellIntBlock60
  have s61 : (List.range' 0 15872).all checkCellInt = true := key 0 15616 s60 cellIntBlock61
  have s62 : (List.range' 0 16128).all checkCellInt = true := key 0 15872 s61 cellIntBlock62
  have s63 : (List.range' 0 16384).all checkCellInt = true := key 0 16128 s62 cellIntBlock63
  have s64 : (List.range' 0 16640).all checkCellInt = true := key 0 16384 s63 cellIntBlock64
  have s65 : (List.range' 0 16896).all checkCellInt = true := key 0 16640 s64 cellIntBlock65
  have s66 : (List.range' 0 17152).all checkCellInt = true := key 0 16896 s65 cellIntBlock66
  have s67 : (List.range' 0 17408).all checkCellInt = true := key 0 17152 s66 cellIntBlock67
  have s68 : (List.range' 0 17664).all checkCellInt = true := key 0 17408 s67 cellIntBlock68
  have s69 : (List.range' 0 17920).all checkCellInt = true := key 0 17664 s68 cellIntBlock69
  have s70 : (List.range' 0 18176).all checkCellInt = true := key 0 17920 s69 cellIntBlock70
  have s71 : (List.range' 0 18432).all checkCellInt = true := key 0 18176 s70 cellIntBlock71
  have s72 : (List.range' 0 18688).all checkCellInt = true := key 0 18432 s71 cellIntBlock72
  have s73 : (List.range' 0 18944).all checkCellInt = true := key 0 18688 s72 cellIntBlock73
  have s74 : (List.range' 0 19200).all checkCellInt = true := key 0 18944 s73 cellIntBlock74
  have s75 : (List.range' 0 19456).all checkCellInt = true := key 0 19200 s74 cellIntBlock75
  have s76 : (List.range' 0 19712).all checkCellInt = true := key 0 19456 s75 cellIntBlock76
  have s77 : (List.range' 0 19968).all checkCellInt = true := key 0 19712 s76 cellIntBlock77
  have s78 : (List.range' 0 20224).all checkCellInt = true := key 0 19968 s77 cellIntBlock78
  have s79 : (List.range' 0 20480).all checkCellInt = true := key 0 20224 s78 cellIntBlock79
  have s80 : (List.range' 0 20736).all checkCellInt = true := key 0 20480 s79 cellIntBlock80
  have s81 : (List.range' 0 20992).all checkCellInt = true := key 0 20736 s80 cellIntBlock81
  have s82 : (List.range' 0 21248).all checkCellInt = true := key 0 20992 s81 cellIntBlock82
  have s83 : (List.range' 0 21504).all checkCellInt = true := key 0 21248 s82 cellIntBlock83
  have s84 : (List.range' 0 21760).all checkCellInt = true := key 0 21504 s83 cellIntBlock84
  have s85 : (List.range' 0 22016).all checkCellInt = true := key 0 21760 s84 cellIntBlock85
  have s86 : (List.range' 0 22272).all checkCellInt = true := key 0 22016 s85 cellIntBlock86
  have s87 : (List.range' 0 22528).all checkCellInt = true := key 0 22272 s86 cellIntBlock87
  have s88 : (List.range' 0 22784).all checkCellInt = true := key 0 22528 s87 cellIntBlock88
  have s89 : (List.range' 0 23040).all checkCellInt = true := key 0 22784 s88 cellIntBlock89
  have s90 : (List.range' 0 23296).all checkCellInt = true := key 0 23040 s89 cellIntBlock90
  have s91 : (List.range' 0 23552).all checkCellInt = true := key 0 23296 s90 cellIntBlock91
  have s92 : (List.range' 0 23808).all checkCellInt = true := key 0 23552 s91 cellIntBlock92
  have s93 : (List.range' 0 24064).all checkCellInt = true := key 0 23808 s92 cellIntBlock93
  have s94 : (List.range' 0 24320).all checkCellInt = true := key 0 24064 s93 cellIntBlock94
  have s95 : (List.range' 0 24576).all checkCellInt = true := key 0 24320 s94 cellIntBlock95
  have s96 : (List.range' 0 24832).all checkCellInt = true := key 0 24576 s95 cellIntBlock96
  have s97 : (List.range' 0 25088).all checkCellInt = true := key 0 24832 s96 cellIntBlock97
  have s98 : (List.range' 0 25344).all checkCellInt = true := key 0 25088 s97 cellIntBlock98
  have s99 : (List.range' 0 25600).all checkCellInt = true := key 0 25344 s98 cellIntBlock99
  have s100 : (List.range' 0 25856).all checkCellInt = true := key 0 25600 s99 cellIntBlock100
  have s101 : (List.range' 0 26112).all checkCellInt = true := key 0 25856 s100 cellIntBlock101
  have s102 : (List.range' 0 26368).all checkCellInt = true := key 0 26112 s101 cellIntBlock102
  have s103 : (List.range' 0 26624).all checkCellInt = true := key 0 26368 s102 cellIntBlock103
  have s104 : (List.range' 0 26880).all checkCellInt = true := key 0 26624 s103 cellIntBlock104
  have s105 : (List.range' 0 27136).all checkCellInt = true := key 0 26880 s104 cellIntBlock105
  have s106 : (List.range' 0 27392).all checkCellInt = true := key 0 27136 s105 cellIntBlock106
  have s107 : (List.range' 0 27648).all checkCellInt = true := key 0 27392 s106 cellIntBlock107
  have s108 : (List.range' 0 27904).all checkCellInt = true := key 0 27648 s107 cellIntBlock108
  have s109 : (List.range' 0 28160).all checkCellInt = true := key 0 27904 s108 cellIntBlock109
  have s110 : (List.range' 0 28416).all checkCellInt = true := key 0 28160 s109 cellIntBlock110
  have s111 : (List.range' 0 28672).all checkCellInt = true := key 0 28416 s110 cellIntBlock111
  have s112 : (List.range' 0 28928).all checkCellInt = true := key 0 28672 s111 cellIntBlock112
  have s113 : (List.range' 0 29184).all checkCellInt = true := key 0 28928 s112 cellIntBlock113
  have s114 : (List.range' 0 29440).all checkCellInt = true := key 0 29184 s113 cellIntBlock114
  have s115 : (List.range' 0 29696).all checkCellInt = true := key 0 29440 s114 cellIntBlock115
  have s116 : (List.range' 0 29952).all checkCellInt = true := key 0 29696 s115 cellIntBlock116
  have s117 : (List.range' 0 30208).all checkCellInt = true := key 0 29952 s116 cellIntBlock117
  have s118 : (List.range' 0 30464).all checkCellInt = true := key 0 30208 s117 cellIntBlock118
  have s119 : (List.range' 0 30720).all checkCellInt = true := key 0 30464 s118 cellIntBlock119
  have s120 : (List.range' 0 30976).all checkCellInt = true := key 0 30720 s119 cellIntBlock120
  have s121 : (List.range' 0 31232).all checkCellInt = true := key 0 30976 s120 cellIntBlock121
  have s122 : (List.range' 0 31488).all checkCellInt = true := key 0 31232 s121 cellIntBlock122
  have s123 : (List.range' 0 31744).all checkCellInt = true := key 0 31488 s122 cellIntBlock123
  have s124 : (List.range' 0 32000).all checkCellInt = true := key 0 31744 s123 cellIntBlock124
  have s125 : (List.range' 0 32256).all checkCellInt = true := key 0 32000 s124 cellIntBlock125
  have s126 : (List.range' 0 32512).all checkCellInt = true := key 0 32256 s125 cellIntBlock126
  exact key 0 32512 s126 cellIntBlock127

theorem cellInt_all32768 {i : ℕ} (hi : i < 32768) : checkCellInt i = true :=
  List.all_eq_true.mp all_blocks128 i (List.mem_range'.mpr ⟨by omega, by omega⟩)

end CatalanMeasure.GenD.Signed.RouteI.ShiftedContour
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
