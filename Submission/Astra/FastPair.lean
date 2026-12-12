/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.FastStream
import Submission.CatalanMeasure.GenD.Signed.RouteI.RowCert.All
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 40000
namespace CatalanMeasure.GenD.Signed.RouteI.RowCert
open FreeRowCap0 MarkedPilot MarkedSourceTail CapFields CapFields.CapSource CapSourceData CatalanMeasure.Signed.ChebSquare CatalanMeasure.GenD.Signed.Davis.CircleCheb Set
theorem fastDirP {E : List Ent} (hpre : OwnPre pOwP qLP DzoP e1P e2P dlP ggP AoP E accP30)
    (hsum : (E.map fun e => |e.1|).sum ≤ 13738551238933200232784319445618147403)
    (hV : ∀ t ∈ Ioc (0 : ℝ) 1, dirV 16382 (GoP.map segR) (AoP.map atomR) t ≤ (809204496627583 / 9007199254740992)) :
    Close dPc (fun t => pint (GoP.map segR) fun y => Real.log |t - YCell.physX y|) cDP (12441036745 / 1125899906842624 - 7/4000000) := by
  have hD : (pOwP.D : ℝ) = 2 ^ 128 + 51 := by
    have : pOwP.D = 2 ^ 128 + 51 := by decide +kernel -- kcost: one power
    rw [this]
    push_cast
    norm_num
  have hb' : (pOwP.bs : ℝ) = 64 := by norm_num [pOwP, pO]
  have hI' : (pOwP.I : ℝ) = 256 := by norm_num [pOwP, pO]
  have c1 : ((e1P : ℚ) : ℝ) = 1 / 2 ^ 127 := by norm_num [e1P]
  have c2 : ((e2P : ℚ) : ℝ) = 1 / 2 ^ 122 := by norm_num [e2P]
  have c3 : ((dlP : ℚ) : ℝ) = 1 / 2 ^ 116 := by norm_num [dlP]
  have c4 : ((ggP : ℚ) : ℝ) = 1 / 2 ^ 120 := by norm_num [ggP]
  have hDz : ((DzoP : ℤ) : ℝ) = 2 ^ 116 := by norm_num [DzoP]
  have hSc : ((DzoP * pOwP.D ^ 2 : ℤ) : ℝ) = 2 ^ 116 * (2 ^ 128 + 51) ^ 2 := by
    push_cast
    rw [hD, hDz]
  have hη : etaOf pOwP (((e1P : ℚ) : ℝ) + ((e2P : ℚ) : ℝ)) ≤ (11685806903615408243027479081118068035441299 / 452312848583266388373324160190187140119626505385189162797225347605208236032) := by
    unfold etaOf
    rw [hD, hb', hI', c1, c2]
    norm_num
  have hη0 : 0 ≤ etaOf pOwP (((e1P : ℚ) : ℝ) + ((e2P : ℚ) : ℝ)) := by
    unfold etaOf
    rw [hD, hb', hI', c1, c2]
    norm_num
  have hA : Atoms (GoP.map segR) (AoP.map atomR) := atoms_nz (atoms_of_chain OPE sumOP)
  have hk := keyB_real keyOP
  have hl : ((AoP.length : ℕ) : ℝ) = 428 := by
    have : AoP.length = 428 := by decide +kernel -- kcost: one filter
    rw [this]
    norm_num
  have hE0 : (0 : ℝ) ≤ (((E.map fun e => |e.1|).sum : ℤ) : ℝ) := by
    exact_mod_cast List.sum_nonneg (by
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _)
  have hE1 : (((E.map fun e => |e.1|).sum : ℤ) : ℝ) ≤ 13738551238933200232784319445618147403 := by exact_mod_cast hsum
  have hg : ((E.map fun e => |e.1|).sum) * (2 * pOwP.D ^ 2) < pOwP.B / 2 := by
    have e0 : (13738551238933200232784319445618147403 : ℤ) * (2 * pOwP.D ^ 2) < pOwP.B / 2 := by
      decide +kernel -- kcost: two powers
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum (by positivity)) e0
  have hEm : ((AoP.length : ℕ) : ℝ) * ((dlP : ℚ) : ℝ) + (((E.map fun e => |e.1|).sum : ℤ) : ℝ) / ((DzoP : ℤ) : ℝ) *
      etaOf pOwP (((e1P : ℚ) : ℝ) + ((e2P : ℚ) : ℝ)) ≤ (1600456444598426181577 / 374144419156711147060143317175368453031918731001856) := by
    have hz0 : (0 : ℝ) ≤ ((DzoP : ℤ) : ℝ) := by rw [hDz]; positivity
    have a1 := mul_le_mul (div_le_div_of_nonneg_right hE1 hz0) hη hη0 (div_nonneg (by norm_num) hz0)
    rw [hl, c3]
    rw [hDz] at a1 ⊢
    norm_num at a1 ⊢
    linarith
  have hlg' : (((AoP.map fun e => |e.2|).sum : ℚ) : ℝ) ≤ 166 := by exact_mod_cast wqP
  have hL : ln2Err qLP + lgErr qLP ≤ (29188247992703987341147048427219347046007405284198541722583560716084996473175409812861170113 / 6440100409006995271622654023110359220936307745343982745797263360000000000000000000000000000000000000000000000000000000000000000) := by
    unfold ln2Err lgErr
    norm_num [qLP]
  have hL0 : 0 ≤ ln2Err qLP + lgErr qLP := by
    unfold ln2Err lgErr
    norm_num [qLP]
  have h1 : (((AoP.map fun e => |e.2|).sum : ℚ) : ℝ) * (ln2Err qLP + lgErr qLP) +
      1 / ((DzoP * pOwP.D ^ 2 : ℤ) : ℝ) ≤ (1600456444598426181577 / 374144419156711147060143317175368453031918731001856) := by
    have a1 := mul_le_mul hlg' hL hL0 (by norm_num)
    rw [hSc]
    norm_num at a1 ⊢
    linarith
  have h2 : (((AoP.map fun e => |e.2|).sum : ℚ) : ℝ) * ((ggP : ℚ) : ℝ) +
      1 / ((DzoP * pOwP.D ^ 2 : ℤ) : ℝ) ≤ (1600456444598426181577 / 374144419156711147060143317175368453031918731001856) := by
    have a1 := mul_le_mul_of_nonneg_right hlg' (show (0 : ℝ) ≤ ((ggP : ℚ) : ℝ) by rw [c4]; positivity)
    rw [hSc]
    rw [c4] at a1 ⊢
    norm_num at a1 ⊢
    linarith
  have key := Astra.Res.fast_own_stream pOwP_ok (N := 16382) (by norm_num) (by norm_num) (by decide +kernel) hA hk
    (q := qLP) (Dz := DzoP) (by decide +kernel) (ε1 := e1P) (ε2 := e2P) (δ := dlP) (g := ggP)
    hpre.own ⟨hpre.lg, hpre.nu⟩ (by rw [hb', hD, c1, c2]; norm_num) (by rw [hb', hI', hD, c1, c2]; norm_num)
    (hη.trans (by norm_num)) hη0 hg (dP := dPc) (by norm_num [dPc]) (Em := (1600456444598426181577 / 374144419156711147060143317175368453031918731001856))
    (h0 := (1600456444598426181577 / 374144419156711147060143317175368453031918731001856)) hEm (by norm_num) (by rw [c4]; positivity) hL0 (by norm_num) h1 h2
    (c0 := (-1064035950249235153612985)) (δ0 := ((1 / 10 ^ 9 : ℚ) : ℝ)) (Mx := (809204496627583 / 9007199254740992)) c0P hV
  have hm : moments pOwP E = mLP := moments_lit pOwP_ok hpre.rn (by decide +kernel) digP
  rw [hm, dirListP] at key
  refine Close.mono key ?_
  rw [hSc]
  simp only [Bud.eJ, Bud.j1, Bud.g1, Bud.i1, dPc]
  norm_num

#print axioms fastDirP
theorem fastDirN {E : List Ent} (hpre : OwnPre pOwN qLN DzoN e1N e2N dlN ggN AoN E accN9)
    (hsum : (E.map fun e => |e.1|).sum ≤ 3900838476838327919823493073245331380935)
    (hV : ∀ t ∈ Ioc (0 : ℝ) 1, dirV 8190 (GoN.map segR) (AoN.map atomR) t ≤ (845367988590871 / 18014398509481984)) :
    Close dPc (fun t => pint (GoN.map segR) fun y => Real.log |t - YCell.physX y|) cDN (12903603511 / 1125899906842624 - 7/4000000) := by
  have hD : (pOwN.D : ℝ) = 2 ^ 160 + 7 := by
    have : pOwN.D = 2 ^ 160 + 7 := by decide +kernel -- kcost: one power
    rw [this]
    push_cast
    norm_num
  have hb' : (pOwN.bs : ℝ) = 64 := by norm_num [pOwN, pO]
  have hI' : (pOwN.I : ℝ) = 128 := by norm_num [pOwN, pO]
  have c1 : ((e1N : ℚ) : ℝ) = 1 / 2 ^ 158 := by norm_num [e1N]
  have c2 : ((e2N : ℚ) : ℝ) = 1 / 2 ^ 146 := by norm_num [e2N]
  have c3 : ((dlN : ℚ) : ℝ) = 1 / 2 ^ 112 := by norm_num [dlN]
  have c4 : ((ggN : ℚ) : ℝ) = 1 / 2 ^ 144 := by norm_num [ggN]
  have hDz : ((DzoN : ℤ) : ℝ) = 2 ^ 112 := by norm_num [DzoN]
  have hSc : ((DzoN * pOwN.D ^ 2 : ℤ) : ℝ) = 2 ^ 112 * (2 ^ 160 + 7) ^ 2 := by
    push_cast
    rw [hD, hDz]
  have hη : etaOf pOwN (((e1N : ℚ) : ℝ) + ((e2N : ℚ) : ℝ)) ≤ (3071916041864860867468872663959236295255362966753672711 / 4171849679533027504677776769862406473833407270247818909000699078612588905487606506172956278784) := by
    unfold etaOf
    rw [hD, hb', hI', c1, c2]
    norm_num
  have hη0 : 0 ≤ etaOf pOwN (((e1N : ℚ) : ℝ) + ((e2N : ℚ) : ℝ)) := by
    unfold etaOf
    rw [hD, hb', hI', c1, c2]
    norm_num
  have hA : Atoms (GoN.map segR) (AoN.map atomR) := atoms_nz (atoms_of_chain ONE sumON)
  have hk := keyB_real keyON
  have hl : ((AoN.length : ℕ) : ℝ) = 277 := by
    have : AoN.length = 277 := by decide +kernel -- kcost: one filter
    rw [this]
    norm_num
  have hE0 : (0 : ℝ) ≤ (((E.map fun e => |e.1|).sum : ℤ) : ℝ) := by
    exact_mod_cast List.sum_nonneg (by
      intro x hx
      obtain ⟨e, _, rfl⟩ := List.mem_map.1 hx
      exact abs_nonneg _)
  have hE1 : (((E.map fun e => |e.1|).sum : ℤ) : ℝ) ≤ 3900838476838327919823493073245331380935 := by exact_mod_cast hsum
  have hg : ((E.map fun e => |e.1|).sum) * (2 * pOwN.D ^ 2) < pOwN.B / 2 := by
    have e0 : (3900838476838327919823493073245331380935 : ℤ) * (2 * pOwN.D ^ 2) < pOwN.B / 2 := by
      decide +kernel -- kcost: two powers
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hsum (by positivity)) e0
  have hEm : ((AoN.length : ℕ) : ℝ) * ((dlN : ℚ) : ℝ) + (((E.map fun e => |e.1|).sum : ℤ) : ℝ) / ((DzoN : ℤ) : ℝ) *
      etaOf pOwN (((e1N : ℚ) : ℝ) + ((e2N : ℚ) : ℝ)) ≤ (20166928798242901723 / 374144419156711147060143317175368453031918731001856) := by
    have hz0 : (0 : ℝ) ≤ ((DzoN : ℤ) : ℝ) := by rw [hDz]; positivity
    have a1 := mul_le_mul (div_le_div_of_nonneg_right hE1 hz0) hη hη0 (div_nonneg (by norm_num) hz0)
    rw [hl, c3]
    rw [hDz] at a1 ⊢
    norm_num at a1 ⊢
    linarith
  have hlg' : (((AoN.map fun e => |e.2|).sum : ℚ) : ℝ) ≤ 751275 := by exact_mod_cast wqN
  have hL : ln2Err qLN + lgErr qLN ≤ (906660664638204542305952673787214421545690862197673766839771939727985735567511250952977808424039000251944951111684675370678843 / 20694750701874565029557417170330608260874759592858410470945936970673318526976000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000) := by
    unfold ln2Err lgErr
    norm_num [qLN]
  have hL0 : 0 ≤ ln2Err qLN + lgErr qLN := by
    unfold ln2Err lgErr
    norm_num [qLN]
  have h1 : (((AoN.map fun e => |e.2|).sum : ℚ) : ℝ) * (ln2Err qLN + lgErr qLN) +
      1 / ((DzoN * pOwN.D ^ 2 : ℤ) : ℝ) ≤ (20166928798242901723 / 374144419156711147060143317175368453031918731001856) := by
    have a1 := mul_le_mul hlg' hL hL0 (by norm_num)
    rw [hSc]
    norm_num at a1 ⊢
    linarith
  have h2 : (((AoN.map fun e => |e.2|).sum : ℚ) : ℝ) * ((ggN : ℚ) : ℝ) +
      1 / ((DzoN * pOwN.D ^ 2 : ℤ) : ℝ) ≤ (20166928798242901723 / 374144419156711147060143317175368453031918731001856) := by
    have a1 := mul_le_mul_of_nonneg_right hlg' (show (0 : ℝ) ≤ ((ggN : ℚ) : ℝ) by rw [c4]; positivity)
    rw [hSc]
    rw [c4] at a1 ⊢
    norm_num at a1 ⊢
    linarith
  have key := Astra.Res.fast_own_stream pOwN_ok (N := 8190) (by norm_num) (by norm_num) (by decide +kernel) hA hk
    (q := qLN) (Dz := DzoN) (by decide +kernel) (ε1 := e1N) (ε2 := e2N) (δ := dlN) (g := ggN)
    hpre.own ⟨hpre.lg, hpre.nu⟩ (by rw [hb', hD, c1, c2]; norm_num) (by rw [hb', hI', hD, c1, c2]; norm_num)
    (hη.trans (by norm_num)) hη0 hg (dP := dPc) (by norm_num [dPc]) (Em := (20166928798242901723 / 374144419156711147060143317175368453031918731001856))
    (h0 := (20166928798242901723 / 374144419156711147060143317175368453031918731001856)) hEm (by norm_num) (by rw [c4]; positivity) hL0 (by norm_num) h1 h2
    (c0 := (-611887750640481389910766)) (δ0 := ((1 / 10 ^ 9 : ℚ) : ℝ)) (Mx := (845367988590871 / 18014398509481984)) c0N hV
  have hm : moments pOwN E = mLN := moments_lit pOwN_ok hpre.rn (by decide +kernel) digN
  rw [hm, dirListN] at key
  refine Close.mono key ?_
  rw [hSc]
  simp only [Bud.eJ, Bud.j1, Bud.g1, Bud.i1, dPc]
  norm_num

#print axioms fastDirN
end CatalanMeasure.GenD.Signed.RouteI.RowCert
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
