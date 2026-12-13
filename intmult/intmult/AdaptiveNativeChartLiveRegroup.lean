/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeChartTranspose

namespace AdaptiveTape.InterchangeNativeChartRegroup

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Strip
open OAI.Computability.IntegerMultiplication.Strip.Dims
open OAI.Computability.NearSquareRoot.Space
open AdaptiveTape.InterchangeFrameExec
open AdaptiveTape.InterchangeNativeFrame
open AdaptiveTape.InterchangeNativeChartLayout
open AdaptiveTape.InterchangePivotHeader

abbrev PrefixInput (A : Type) := {p : ℕ × ℕ × ℕ × List A //
  0 < p.2.2.1 ∧ p.2.2.2.length = p.1 * (2 ^ p.2.1 * p.2.2.1)}

abbrev PrefixSchedule := (Tally × (Tally × Tally)) × List Tally

def prefixSchedule (P w R : ℕ) : PrefixSchedule :=
  ((tally w, (tally R, tally (2 ^ w))), List.replicate P (tally (2 ^ w * R)))

def prefixInput {A : Type} (P w R : ℕ) (rows : List A) : PrefixTransposeInput A :=
  ((prefixSchedule P w R).1, ((prefixSchedule P w R).2, rows))

theorem transposePrefixInput_task {A : Type} [Codec A] :
    ∃ (t s : PrefixInput A → ℕ),
      BoundedTask t s (fun p => send (prefixInput p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2))
        (fun p => send (transposeAtPrefix p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2)) := by
  have h := transposeAtPrefix_bounded (A := A)
  obtain ⟨_, _, prep⟩ := prepPrefixTranspose_poly (A := A)
  let input (p : PrefixInput A) := prefixInput p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2
  exact ⟨_, _, ((BoundedTask.of_time prep).on input).compose h⟩

/-- The two schedules depend only on the axis lengths; they contain neither
residues nor coefficient data. -/
def spectatorSchedules (B G S w : ℕ) : PrefixSchedule × PrefixSchedule :=
  (prefixSchedule B w (G * (2 ^ w * S)), prefixSchedule (B * G) w (S * 2 ^ w))

abbrev SpectatorInput (A : Type) := {p : ℕ × ℕ × ℕ × ℕ × List A //
  0 < p.2.1 ∧ 0 < p.2.2.1 ∧
  p.2.2.2.2.length = p.1 * (2 ^ p.2.2.2.1 * (p.2.1 * (2 ^ p.2.2.2.1 * p.2.2.1)))}

def swapScheduledPrefix {A : Type} (p : PrefixSchedule × (PrefixSchedule × List A)) :
    PrefixTransposeInput A × PrefixSchedule :=
  ((p.1.1, (p.1.2, p.2.2)), p.2.1)

private theorem swapScheduledPrefix_easy {A : Type} [Codec A] :
    Easy (swapScheduledPrefix (A := A)) := by unfold swapScheduledPrefix; fun_prop

/-- Execute both physical transposes with the second schedule parked while the
first pass runs. The same stage works at every shape. -/
noncomputable def spectatorStage {A : Type} [Codec A] :
    FrameStage (SpectatorInput A)
      (fun p => send ((spectatorSchedules p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1).1,
        ((spectatorSchedules p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1).2, p.val.2.2.2.2)))
      (fun p => send (transposeSpectator p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1 p.val.2.2.2.2)) := by
  let I := SpectatorInput A
  let first (p : I) : PrefixInput A := ⟨(p.val.1, p.val.2.2.2.1,
    p.val.2.1 * (2 ^ p.val.2.2.2.1 * p.val.2.2.1), p.val.2.2.2.2),
    Nat.mul_pos p.property.1 (Nat.mul_pos (Nat.two_pow_pos _) p.property.2.1), p.property.2.2⟩
  let mid (p : I) := transposeAtPrefix (first p).val.1 (first p).val.2.1 (first p).val.2.2.1
    (first p).val.2.2.2
  let second (p : I) : PrefixInput A := ⟨(p.val.1 * p.val.2.1, p.val.2.2.2.1,
    p.val.2.2.1 * 2 ^ p.val.2.2.2.1, mid p), Nat.mul_pos p.property.2.1 (Nat.two_pow_pos _),
    (transposeAtPrefix_length (first p).property.2).trans (by dsimp [first]; ring)⟩
  classical
  let h := transposePrefixInput_task (A := A)
  let task := Classical.choose_spec (Classical.choose_spec h)
  let setup (p : I) : PrefixSchedule × (PrefixSchedule × List A) :=
    ((spectatorSchedules p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1).1,
      ((spectatorSchedules p.val.1 p.val.2.1 p.val.2.2.1 p.val.2.2.2.1).2, p.val.2.2.2.2))
  let prep₁ := FrameStage.ofBoundedTask (BoundedTask.of_time (swapScheduledPrefix_easy.on setup))
  let step₁ : FrameStage I (fun p => send (swapScheduledPrefix (setup p)))
      (fun p => send (mid p, (setup p).2.1)) := FrameStage.onLeftTask (task.on first)
  have prep₂_easy : Easy (fun p : List A × PrefixSchedule => (p.2.1, (p.2.2, p.1))) := by fun_prop
  let prep₂ : FrameStage I (fun p => send (mid p, (setup p).2.1))
      (fun p => send (prefixInput (second p).val.1 (second p).val.2.1 (second p).val.2.2.1 (mid p))) :=
    FrameStage.ofBoundedTask (BoundedTask.of_time (prep₂_easy.on (fun p => (mid p, (setup p).2.1))))
  exact prep₁.seq (step₁.seq (prep₂.seq (FrameStage.ofBoundedTask (task.on second))))

open OAI.Computability.IntegerMultiplication.Adic
open OAI.Computability.NearSquareRoot.InterchangeROMBinary
open OAI.Computability.NearSquareRoot.AdaptivePacketSlice
open OAI.Computability.IntegerMultiplication.Loom
open AdaptiveTape.MultiplierWorkDraft

/-- The actual native records, in their pre-transpose packet order. -/
noncomputable def nativeFlat (s : Slice) : List (List Tally) :=
  s.child.rows.tab (nativeResidues s)

theorem nativeFlat_present {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) : G.rows i = send (nativeFlat (G.slot i)) := by
  rw [NativeGeometry.rows, payload_eq_stripe, stripe_eq']
  rfl

private theorem room_pos_native {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) : 0 < room (G.slot i).gap ∧ 0 < room (G.slot i).suffix := by
  let p := (G.slot i).child
  have hs : solid (p.P ++ p.G ++ p.B) := fun d hd => (p.admissible d hd).1
  rw [solid_cat, solid_cat] at hs
  exact ⟨wide _ hs.1.2, wide _ hs.2⟩

/-- The physical transpose input instantiated with the actual slot bank. -/
noncomputable def nativeSpectatorInput {cutoff parameter : ℕ} (G : NativeGeometry cutoff parameter)
    (i : WidePacket cutoff) : SpectatorInput (List Tally) :=
  let s := G.slot i
  ⟨(room s.before, room s.gap, room s.suffix, s.width, nativeFlat s),
    (room_pos_native G i).1, (room_pos_native G i).2,
    by rw [nativeFlat, Series.card, rows_count_nested]⟩

open private rectangularFlatten_getElem?_bind from ChartBatch

private theorem tab_cart_get {X Y Z : Type} (x : Series X) (y : Series Y) (f : X × Y → Z)
    (i : Fin x.count) (j : Fin y.count) :
    ((x.cart y).tab f)[i.val * y.count + j.val]? = some (f (x.follow i, y.follow j)) := by
  rw [Series.grouped, rectangularFlatten_getElem?_bind _ _ (by
    intro row hr
    obtain ⟨a, rfl⟩ := (x.elements _ _).mp hr
    exact Series.card _ _) i.val j]
  have get {D E : Type} (s : Series D) (fn : D → E) (i : Fin s.count) :
      (s.tab fn)[i.val]? = some (fn (s.follow i)) := by
    have hi : i.val < (s.tab fn).length := by simpa using i.isLt
    rw [List.getElem?_eq_getElem hi, Series.get s fn i hi, Series.index_symm]
  rw [get]
  exact get y _ j

private def packIndex {m n : ℕ} (i : Fin m) (j : Fin n) : Fin (m * n) :=
  ⟨i.val * n + j.val, by
    have h := Nat.mul_le_mul_right n (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at h
    omega⟩

private theorem follow_cart {X Y : Type} (x : Series X) (y : Series Y)
    (i : Fin x.count) (j : Fin y.count) :
    (x.cart y).follow (Fin.cast (Series.count_cart x y).symm (packIndex i j)) =
      (x.follow i, y.follow j) := by
  have h := tab_cart_get x y id i j
  rw [Series.tab_id] at h
  have h' : (packIndex i j).val < (x.cart y).explore.length := by
    change _ < (x.cart y).count
    rw [Series.count_cart]
    exact (packIndex i j).isLt
  change (x.cart y).explore[(packIndex i j).val]? = _ at h
  rw [List.getElem?_eq_getElem h', Option.some.injEq] at h
  exact h

/-- Each physically transposed record agrees with the spectator-keyed chart
at its exact address. -/
theorem nativeSpectator_get (s : Slice)
    (b : Fin (room s.before)) (g : Fin (room s.gap)) (z : Fin (room s.suffix))
    (l r : Fin (2 ^ s.width)) :
    (transposeSpectator (room s.before) (room s.gap) (room s.suffix) s.width (nativeFlat s))[((b.val * room s.gap + g.val) * room s.suffix + z.val) * (2 ^ s.width * 2 ^ s.width) +
          (l.val * 2 ^ s.width + r.val)]? =
      some (nativeResidues s (chartAddress s
        ((((layout s.before).follow (Fin.cast (Dims.space _).symm b),
           (layout s.gap).follow (Fin.cast (Dims.space _).symm g)),
           (layout s.suffix).follow (Fin.cast (Dims.space _).symm z)),
         ((line 2 s.width).follow (Fin.cast (line_count _).symm l),
          (line 2 s.width).follow (Fin.cast (line_count _).symm r))))) := by
  have h : (nativeFlat s).length = room s.before *
      (2 ^ s.width * (room s.gap * (2 ^ s.width * room s.suffix))) := by
    rw [nativeFlat, Series.card, rows_count_nested]
  rw [transposeSpectator_get h b g z l r]
  let B := layout s.before
  let G := layout s.gap
  let Z := layout s.suffix
  let W := line 2 s.width
  let bi : Fin B.count := Fin.cast (Dims.space _).symm b
  let gi : Fin G.count := Fin.cast (Dims.space _).symm g
  let zi : Fin Z.count := Fin.cast (Dims.space _).symm z
  let li : Fin W.count := Fin.cast (line_count _).symm l
  let ri : Fin W.count := Fin.cast (line_count _).symm r
  let rz := Fin.cast (Series.count_cart W Z).symm (packIndex ri zi)
  let grz := Fin.cast (Series.count_cart G (W.cart Z)).symm (packIndex gi rz)
  let lgrz := Fin.cast (Series.count_cart W (G.cart (W.cart Z))).symm (packIndex li grz)
  have get := tab_cart_get B (W.cart (G.cart (W.cart Z))) (nativeResidues s) bi lgrz
  have e : (W.cart (G.cart (W.cart Z))).follow lgrz =
      (W.follow li, (G.follow gi, (W.follow ri, Z.follow zi))) := by
    dsimp only [lgrz, grz, rz]
    rw [follow_cart, follow_cart, follow_cart]
  rw [e] at get
  change (nativeFlat s)[_]? = _ at get
  have idx : bi.val * (W.cart (G.cart (W.cart Z))).count + lgrz.val =
      b.val * (2 ^ s.width * (room s.gap * (2 ^ s.width * room s.suffix))) +
        (l.val * (room s.gap * (2 ^ s.width * room s.suffix)) +
          (g.val * (2 ^ s.width * room s.suffix) + (r.val * room s.suffix + z.val))) := by
    dsimp only [bi, gi, zi, li, ri, lgrz, grz, rz, packIndex, Fin.val_cast]
    simp only [B, G, Z, W, Series.count_cart, Dims.space, room_field]
  rw [idx] at get
  exact get

private def cartIndex {X Y : Type} (x : Series X) (y : Series Y)
    (i : Fin x.count) (j : Fin y.count) : Fin (x.cart y).count :=
  Fin.cast (Series.count_cart x y).symm (packIndex i j)

private theorem cartIndex_surjective {X Y : Type} (x : Series X) (y : Series Y)
    (n : Fin (x.cart y).count) : ∃ i j, cartIndex x y i j = n := by
  refine ⟨x.index ((x.cart y).follow n).1, y.index ((x.cart y).follow n).2, ?_⟩
  apply (x.cart y).unique.1
  rw [cartIndex, follow_cart, Series.follow_index, Series.follow_index]

/-- The physical output is the complete chart bank, in precisely the order
consumed by the spectator-keyed chart interpreter. -/
theorem nativeSpectator_eq_chart (s : Slice) :
    transposeSpectator (room s.before) (room s.gap) (room s.suffix) s.width (nativeFlat s) =
      (chart s).tab (fun x => nativeResidues s (chartAddress s x)) := by
  let B := layout s.before
  let G := layout s.gap
  let Z := layout s.suffix
  let W := line 2 s.width
  let K := (B.cart G).cart Z
  let U := W.cart W
  let F := fun x => nativeResidues s (chartAddress s x)
  change _ = (K.cart U).tab F
  have hstart : (nativeFlat s).length = room s.before *
      (2 ^ s.width * (room s.gap * (2 ^ s.width * room s.suffix))) := by
    rw [nativeFlat, Series.card, rows_count_nested]
  apply List.ext_getElem
  · unfold transposeSpectator
    have hl := transposeAtPrefix_length hstart
    have hmid : (transposeAtPrefix (room s.before) s.width
        (room s.gap * (2 ^ s.width * room s.suffix)) (nativeFlat s)).length =
        room s.before * room s.gap * (2 ^ s.width * (room s.suffix * 2 ^ s.width)) :=
      hl.trans (by ring)
    rw [transposeAtPrefix_length hmid, Series.card]
    change _ = (chart s).count
    rw [show (chart s).count = (spectator s).count * (wings s).count from Series.count_cart ..,
      spectator_count, wings_count]
    ring
  · intro j h₁ h₂
    rw [← Option.some.injEq, ← List.getElem?_eq_getElem h₁, ← List.getElem?_eq_getElem h₂]
    let n : Fin (K.cart U).count := ⟨j, by simpa only [Series.card] using h₂⟩
    obtain ⟨k, u, hn⟩ := cartIndex_surjective K U n
    obtain ⟨bg, z, hk⟩ := cartIndex_surjective (B.cart G) Z k
    obtain ⟨b, g, hbg⟩ := cartIndex_surjective B G bg
    obtain ⟨l, r, hu⟩ := cartIndex_surjective W W u
    let b' : Fin (room s.before) := Fin.cast (Dims.space _) b
    let g' : Fin (room s.gap) := Fin.cast (Dims.space _) g
    let z' : Fin (room s.suffix) := Fin.cast (Dims.space _) z
    let l' : Fin (2 ^ s.width) := Fin.cast (line_count _) l
    let r' : Fin (2 ^ s.width) := Fin.cast (line_count _) r
    have hi := congrArg Fin.val hn
    have hidx : j = ((b'.val * room s.gap + g'.val) * room s.suffix + z'.val) *
        (2 ^ s.width * 2 ^ s.width) + (l'.val * 2 ^ s.width + r'.val) := by
      rw [← hk, ← hbg, ← hu] at hi
      simpa only [n, cartIndex, packIndex, Fin.val_cast, U, W, G, Z,
        Series.count_cart, Dims.space, room_field, b', g', z', l', r'] using hi.symm
    have hget := nativeSpectator_get s b' g' z' l' r'
    rw [hidx, hget]
    have ht := tab_cart_get K U F k u
    have hj : k.val * U.count + u.val = j := hi
    rw [hj, hidx] at ht
    rw [ht, ← hk, ← hbg, ← hu]
    simp only [cartIndex, K, U, follow_cart, F, b', g', z', l', r', Fin.cast_cast, Fin.cast_eq_self]
    rfl

end AdaptiveTape.InterchangeNativeChartRegroup

#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeSpectator_eq_chart
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeSpectator_get
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.nativeFlat_present
#print axioms AdaptiveTape.InterchangeNativeChartRegroup.spectatorStage
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
