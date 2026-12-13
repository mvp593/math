/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveSignedClockFlatEntry

namespace AdaptiveTape.PackedSignedClock.Stream

open OAI.Computability.IntegerMultiplication Code Bits
open OAI.Computability.NearSquareRoot Space

abbrev NativeRows := List (List Tally)

/-- The nested native ABI (one unary zero/one tally per binary digit). -/
def nativeRows (xs : List (List Bool)) : NativeRows := xs.map (List.map fun b => tally b.toNat)

def nativeBit (x : Tally) : Bool := List.casesOn x false (fun _ _ => true)

def liftBit (p : Tally × Tally) : Signed := (false, resize (p.1, [nativeBit p.2]))

def liftRows (p : Tally × NativeRows) : List Flat := polyPush (polyPush liftBit) p

def liftFlat (p : Tally × NativeRows) : Flat := (liftRows p).flatten

private theorem liftBit_easy : Easy liftBit := by
  have bit : Easy nativeBit := Easy.listCase false (f := fun _ => true) (Easy.const _)
  unfold liftBit
  have mag : Easy (fun p : Tally × Tally => resize (p.1, [nativeBit p.2])) := by
    apply easy_resize
    exact Easy.fst.pair (((Easy.snd.compose bit).pair (Easy.const [])).compose Easy.cons)
  exact (Easy.const false).pair mag

theorem liftRows_poly : Poly liftRows :=
  Poly.push ([] : Tally) ([] : List Tally) (Poly.push ([] : Tally) ([] : Tally) liftBit_easy.poly)

theorem liftFlat_poly : Poly liftFlat := liftRows_poly.compose Easy.flatten.poly

private theorem tally_length_eq (w : Tally) : tally w.length = w := by
  induction w with
  | nil => rfl
  | cons u w ih => cases u; simpa [tally, List.replicate_succ] using congrArg (List.cons ()) ih

private theorem liftBit_sized (w t : Tally) :
    (liftBit (w,t)).2 = sized w.length [nativeBit t] := by
  simp only [liftBit, sized, tally_length_eq]

@[simp] theorem liftBit_length (w t : Tally) : (liftBit (w,t)).2.length = w.length := by
  rw [liftBit_sized, sized_length]

@[simp] theorem liftBit_value (w t : Tally) (hw : 0 < w.length) :
    value (liftBit (w,t)).2 = (nativeBit t).toNat := by
  rw [liftBit_sized, sized_low]
  have cap : 1 < 2 ^ w.length := by exact Nat.one_lt_pow hw.ne' (by decide)
  cases nativeBit t <;> simp [Nat.mod_eq_of_lt cap]

def lowerBit (s : Signed) : Tally := tally (s.2.headD false).toNat

def lowerRows (p : (Tally × Tally) × Flat) : NativeRows :=
  (cutUniform (p.1.1,p.1.2,p.2)).map (List.map lowerBit)

private theorem lowerBit_easy : Easy lowerBit :=
  (Easy.snd.compose (Iter.leader false)).compose (Easy.finite (fun b : Bool => tally b.toNat))

theorem lowerRows_poly : Poly lowerRows := by
  have pack : Easy (fun p : (Tally × Tally) × Flat => (p.1.1,p.1.2,p.2)) := by fun_prop
  exact ((pack.poly.compose cutUniform_poly).compose lowerBit_easy.mapping.mapping.poly)

@[simp] theorem lower_lift (w : Tally) (hw : 0 < w.length) (b : Bool) :
    lowerBit (liftBit (w, tally b.toNat)) = tally b.toNat := by
  cases w with
  | nil => simp at hw
  | cons u w => cases b <;> rfl

theorem liftRows_eq (w : Tally) (xs : NativeRows) :
    liftRows (w,xs) = xs.map (List.map fun t => liftBit (w,t)) := by
  rfl

theorem lowerRows_lift (w : Tally) (hw : 0 < w.length) (xs : List (List Bool))
    (n d : ℕ) (hn : xs.length = n) (hd : ∀ x ∈ xs, (x : List Bool).length = d) :
    lowerRows ((tally n,tally d), liftFlat (w,nativeRows xs)) = nativeRows xs := by
  unfold lowerRows liftFlat
  dsimp only
  rw [cutUniform_exact _ _ _]
  · simp [liftRows_eq, nativeRows, List.map_map, Function.comp_def, lower_lift _ hw]
  · simp [liftRows_eq, nativeRows, hn]
  · simp only [liftRows_eq, nativeRows, List.map_map, List.mem_map]
    rintro _ ⟨x,hx,rfl⟩
    simpa using hd x hx

/-- Exact trimming for uniformly padded rows, including zero live width. -/
theorem trimFlat_exact (xs : List Flat) (n live padded : ℕ)
    (hn : xs.length = n) (hd : ∀ x ∈ xs, (x : Flat).length = padded) :
    trimFlat ((tally n,tally padded,tally live), xs.flatten) =
      (xs.map (List.take live)).flatten := by
  unfold trimFlat
  dsimp only
  rw [cutUniform_exact _ _ _ hn hd]
  simp [cutLists, tally_length]

/-- Use the lengths of live coefficient magnitudes as an exponent envelope;
    any envelope supplied here bounds every operand by `2 ^ k`. -/
def nativeWidth (p : Tally × Tally) : Tally × Tally :=
  let c := (fill p.2 (() :: () :: p.1)).flatten
  (() :: c, () :: (fill (() :: c) p.1).flatten)

theorem nativeWidth_poly : Poly nativeWidth := by
  have mul : Poly (fun p : Tally × Tally => (fill p.1 p.2).flatten) :=
    (Poly.push ([] : Tally) () Easy.fst.poly).compose Easy.flatten.poly
  have prep : Easy (fun p : Tally × Tally => (p.2, () :: () :: p.1)) := by fun_prop
  have inc : Easy (fun p : Tally => () :: p) := by fun_prop
  let c := (prep.poly.compose mul).compose inc.poly
  exact c.pair ((c.pair Easy.fst.poly).compose (mul.compose inc.poly))

theorem nativeWidth_lengths (side k : Tally) :
    (nativeWidth (side,k)).1.length = k.length * (side.length+2) + 1 ∧
    (nativeWidth (side,k)).2.length = (k.length * (side.length+2) + 1) * side.length + 1 := by
  have mul (a b : Tally) : ((fill a b).flatten).length = a.length * b.length := by
    induction b with
    | nil => simp [fill]
    | cons u b ih => simp [fill, List.length_flatten, Nat.mul_succ, Nat.add_comm, Nat.mul_comm]
  simp only [nativeWidth, List.length_cons, mul]
  exact ⟨trivial, trivial⟩

theorem nativeWidth_headroom (side k : Tally) :
    (2^k.length : ℕ) ^ (side.length+2) < 2 ^ (nativeWidth (side,k)).1.length ∧
    (2 * (2^k.length : ℕ) ^ (side.length+2)) ^ side.length < 2 ^ (nativeWidth (side,k)).2.length := by
  rw [(nativeWidth_lengths side k).1, (nativeWidth_lengths side k).2, ← pow_mul]
  constructor
  · exact Nat.pow_lt_pow_right (by decide) (by omega)
  · have e (m : ℕ) : 2 * (2 : ℕ)^m = 2^(m+1) := by rw [pow_succ, Nat.mul_comm]
    rw [e, ← pow_mul]
    exact Nat.pow_lt_pow_right (by decide) (by omega)

/-- A live upper envelope requiring no numeric decoding. Summing word
    lengths is conservative; empty controls naturally give the zero ruler. -/
def nativeEnvelope (controls : List Signed) : Tally :=
  (controls.map fun x => x.2.map fun _ => ()).flatten

theorem nativeEnvelope_easy : Easy nativeEnvelope := by
  have ruler : Easy (fun x : Signed => x.2.map fun _ => ()) :=
    Easy.snd.compose (Easy.const () : Easy (fun _ : Bool => ())).mapping
  exact ruler.mapping.compose Easy.flatten

theorem nativeEnvelope_covers (controls : List Signed) (x : Signed) (hx : x ∈ controls) :
    x.2.length ≤ (nativeEnvelope controls).length := by
  induction controls with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [nativeEnvelope, List.map_cons, List.flatten_cons, List.length_append, List.length_map]
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · have h := ih hx
      exact h.trans (Nat.le_add_left _ _)

theorem generateNativeWidth_poly : Poly
    (fun p : Tally × List Signed => nativeWidth (p.1, nativeEnvelope p.2)) :=
  (Easy.fst.pair (Easy.snd.compose nativeEnvelope_easy)).poly.compose nativeWidth_poly

#print axioms nativeEnvelope_covers
#print axioms generateNativeWidth_poly
open private size_flat from AdaptiveSignedClockFlatEntry

private theorem flatten_length_lift (w : Tally) (xs : NativeRows) :
    (liftFlat (w,xs)).length = xs.flatten.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [liftFlat, liftRows_eq, List.map_cons, List.flatten_cons, List.length_append, List.length_map] at *
    rw [ih]

/-- Exact signed-wire size, with a sign atom, pair node, and list nodes
    charged for every cell. This factor precedes any geometric padding. -/
theorem liftFlat_encoded_volume (w : Tally) (xs : NativeRows) :
    size (liftFlat (w,xs)) = (2*w.length+4)*xs.flatten.length+1 := by
  rw [size_flat _ w.length, flatten_length_lift]
  intro x hx
  obtain ⟨ys,hy,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp (by simpa only [liftRows_eq] using hy)
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
  exact liftBit_length w t

/-- The entry source uses exactly the native rows: no permutation, and no
    separate padding or array is needed to execute the converter. -/
def withNativeRows (p : FlatSource) (xs : NativeRows)
    (hn : xs.length = p.g.prefixes)
    (hd : ∀ x ∈ xs, (x : List Tally).length = liveStripWidth p.g) : FlatSource :=
  { p with
    strips := liftRows (p.width,xs)
    stripCount := by simpa [liftRows_eq] using hn
    stripWidth := by
      intro x hx
      obtain ⟨row,hr,rfl⟩ := List.mem_map.mp (by simpa only [liftRows_eq] using hx)
      simpa using hd row hr }

theorem withNativeRows_entry (p : FlatSource) (xs : NativeRows)
    (hn : xs.length = p.g.prefixes)
    (hd : ∀ x ∈ xs, (x : List Tally).length = liveStripWidth p.g) :
    flatEntry (entryHeader p.g p.width, liftFlat (p.width,xs)) =
      (compactCycleTape (sourceCycle (withNativeRows p xs hn hd))).2.2 :=
  sourceEntry_exact (withNativeRows p xs hn hd)

/-- If the live lanes of the returned signed tape are the stated binary
    rows, padding can be arbitrary: trim first, then recover the exact ABI. -/
theorem native_readback_after_trim (w : Tally) (hw : 0 < w.length)
    (bits : List (List Bool)) (padding : List Flat) (n live padded : ℕ)
    (hn : bits.length = n) (hp : padding.length = n)
    (hd : ∀ x ∈ bits, (x : List Bool).length = live)
    (hpad : ∀ x ∈ padding, live + (x : Flat).length = padded) :
    let rows := liftRows (w,nativeRows bits)
    let full := List.zipWith List.append rows padding
    lowerRows ((tally n,tally live), trimFlat ((tally n,tally padded,tally live), full.flatten)) =
      nativeRows bits := by
  dsimp only
  let rows := liftRows (w,nativeRows bits)
  have count : rows.length = n := by simp [rows, liftRows_eq, nativeRows, hn]
  have len : ∀ x ∈ rows, (x : Flat).length = live := by
    simp only [rows, liftRows_eq, nativeRows, List.map_map, List.mem_map]
    rintro _ ⟨x,hx,rfl⟩
    simpa using hd x hx
  have rowsZip (rs ps : List Flat) (h : rs.length = ps.length)
      (hl : ∀ x ∈ rs, (x : Flat).length = live)
      (hr : ∀ x ∈ ps, live + (x : Flat).length = padded) :
      (∀ x ∈ List.zipWith List.append rs ps, (x : Flat).length = padded) ∧
      (List.zipWith List.append rs ps).map (List.take live) = rs := by
    induction rs generalizing ps with
    | nil => cases ps <;> simp_all
    | cons r rs ih =>
      cases ps with
      | nil => simp at h
      | cons p ps =>
        obtain ⟨a,b⟩ := ih ps (by simpa using h) (fun x hx => hl x (by simp [hx]))
          (fun x hx => hr x (by simp [hx]))
        have e := hl r (by simp)
        have f := hr p (by simp)
        have take : (r ++ p).take live = r := by rw [← e, List.take_append_length]
        simpa [e, f, a, b, take]
  obtain ⟨width, trim⟩ := rowsZip rows padding (count.trans hp.symm) len hpad
  change lowerRows (_,trimFlat (_, (List.zipWith List.append rows padding).flatten)) = _
  rw [trimFlat_exact _ _ _ _ (by simp [count,hp]) width, trim]
  exact lowerRows_lift w hw bits n live hn hd

/-- The selected ruler sizes give exact-integer headroom for every native
    lane, provided `k` covers all five live magnitude widths. -/
theorem withNativeRows_fits (p : FlatSource) (xs : NativeRows)
    (hn : xs.length = p.g.prefixes)
    (hd : ∀ x ∈ xs, (x : List Tally).length = liveStripWidth p.g)
    (k : Tally)
    (hwidth : (p.coeffWidth,p.width) = nativeWidth (tally p.g.side,k))
    (hmag : p.a.2.length ≤ k.length ∧ p.c.2.length ≤ k.length ∧ p.q.2.length ≤ k.length ∧
      (∀ i, (p.L i).2.length ≤ k.length) ∧ (∀ j, (p.V j).2.length ≤ k.length)) :
    let s := withNativeRows p xs hn hd
    let obj := compactCycleObject (sourceCycle s)
    (∀ x, GenFits (obj.controls x)) ∧
    (∀ n < s.g.side, StepFits s.g obj.controls (liveCycle s.g obj.controls obj.initial n)) := by
  have mag (x : Word) (h : x.length ≤ k.length) : value x ≤ 2 ^ k.length :=
    ((value_lt x).trans_le (Nat.pow_le_pow_right (by decide) h)).le
  have cw := congrArg Prod.fst hwidth
  have pw := congrArg Prod.snd hwidth
  change p.width = (nativeWidth (tally p.g.side,k)).2 at pw
  have pos : 0 < p.width.length := by
    rw [pw, (nativeWidth_lengths _ _).2]
    omega
  apply sourceFits_of_headroom (withNativeRows p xs hn hd) 1 (2 ^ k.length)
  · exact Nat.one_le_pow _ _ (by decide)
  · exact ⟨mag _ hmag.1, mag _ hmag.2.1, mag _ hmag.2.2.1,
      fun i => mag _ (hmag.2.2.2.1 i), fun j => mag _ (hmag.2.2.2.2 j)⟩
  · intro x hx
    change x ∈ (liftRows (p.width,xs)).flatten at hx
    rw [liftRows_eq] at hx
    obtain ⟨row,hr,hx⟩ := List.mem_flatten.mp hx
    obtain ⟨ts,_,rfl⟩ := List.mem_map.mp hr
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hx
    rw [liftBit_value _ _ pos]
    cases nativeBit t <;> decide
  · change (2 ^ k.length : ℕ) ^ (p.g.side+2) < 2 ^ p.coeffWidth.length
    rw [show p.coeffWidth = (nativeWidth (tally p.g.side,k)).1 from cw]
    simpa only [tally_length] using (nativeWidth_headroom (tally p.g.side) k).1
  · change 1 * (2 * (2 ^ k.length : ℕ) ^ (p.g.side+2)) ^ p.g.side < 2 ^ p.width.length
    rw [pw]
    simpa only [Nat.one_mul, tally_length] using (nativeWidth_headroom (tally p.g.side) k).2

/-- The entry scan takes a serialized native ABI plus a separate control/geometry
    header. The return scan restores the ABI after the clock's strip trim. -/
theorem nativeCodec_clock_bounded : ∃ time room :
    ((p : FlatSource) × {xs : NativeRows // xs.length = p.g.prefixes ∧
      ∀ x ∈ xs, (x : List Tally).length = liveStripWidth p.g}) → ℕ,
    BoundedTask time room
      (fun z =>
        let s := withNativeRows z.1 z.2.val z.2.property.1 z.2.property.2
        send ((s.width,z.2.val), ((flatSourceTape s).1.1,(flatSourceTape s).2)))
      (fun z =>
        let s := withNativeRows z.1 z.2.val z.2.property.1 z.2.property.2
        send (lowerRows ((tally s.g.prefixes,tally (liveStripWidth s.g)),flatSourceReadback s))) := by
  let I := (p : FlatSource) × {xs : NativeRows // xs.length = p.g.prefixes ∧
      ∀ x ∈ xs, (x : List Tally).length = liveStripWidth p.g}
  let s (z : I) := withNativeRows z.1 z.2.val z.2.property.1 z.2.property.2
  let h (z : I) := ((flatSourceTape (s z)).1.1,(flatSourceTape (s z)).2)
  let keep (z : I) := (tally (s z).g.prefixes, tally (liveStripWidth (s z).g))
  obtain ⟨_,_,lift⟩ := liftFlat_poly
  obtain ⟨_,_,clock⟩ := flatSource_bounded
  obtain ⟨_,_,lower⟩ := lowerRows_poly
  let arrange (p : Flat × (FlatHeader × (CompactControls × Tally × (Tally × Tally × Tally)))) :=
    ((p.2.1,p.1),p.2.2)
  have ea : Easy arrange := by unfold arrange; fun_prop
  have entry := ((BoundedTask.of_time lift).on (fun z : I => ((s z).width,z.2.val))).left
    (fun z => send (h z))
  have prep : BoundedTask _ _ (fun z => send (liftFlat ((s z).width,z.2.val),h z))
      (fun z => send (flatSourceTape (s z))) :=
    ((BoundedTask.of_time ea).on (fun z : I => (liftFlat ((s z).width,z.2.val),h z))).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
  -- The retained trim rulers are already fields of the supplied header.
  let recover (p : ((Tally × NativeRows) × (FlatHeader × (CompactControls × Tally × (Tally × Tally × Tally))))) :=
    ((p.2.1.1,p.2.1.2.1),p)
  have er : Easy recover := by unfold recover; fun_prop
  let input (z : I) := (((s z).width,z.2.val),h z)
  have first := (BoundedTask.of_time er).on input
  have run := (entry.compose (prep.compose (clock.on s))).right (fun z => send (keep z))
  have last := (BoundedTask.of_time lower).on (fun z : I => (keep z,flatSourceReadback (s z)))
  exact ⟨_,_,first.compose (run.compose last)⟩

/-- The nested ABI costs at least two tree nodes per cell even when all are
    zero. This upper-bounds inflation by a factor linear in the chosen width. -/
theorem nativeRows_volume_lower (xs : NativeRows) : 2*xs.flatten.length+1 ≤ size xs := by
  have row (ts : List Tally) : 2*ts.length+1 ≤ size ts := by
    induction ts with
    | nil => rfl
    | cons t ts ih =>
      have ht : 1 ≤ size t := by cases t <;> simp [size_cons]
      simp only [size_cons, List.length_cons]
      omega
  induction xs with
  | nil => rfl
  | cons ts xs ih =>
    have h := row ts
    simp only [size_cons, List.flatten_cons, List.length_append]
    omega

theorem liftFlat_inflation (w : Tally) (xs : NativeRows) :
    size (liftFlat (w,xs)) ≤ (w.length+2)*size xs := by
  rw [liftFlat_encoded_volume]
  have h := Nat.mul_le_mul_left (w.length+2) (nativeRows_volume_lower xs)
  calc
    _ ≤ (w.length+2)*(2*xs.flatten.length+1) := by
      rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]
      have assoc : (w.length+2)*2 = 2*w.length+4 := by omega
      rw [assoc]
      omega
    _ ≤ _ := h

#print axioms nativeRows_volume_lower
#print axioms liftFlat_inflation
#print axioms nativeCodec_clock_bounded
#print axioms withNativeRows_fits
#print axioms nativeWidth_poly
#print axioms nativeWidth_headroom
#print axioms liftFlat_encoded_volume
#print axioms withNativeRows_entry
#print axioms native_readback_after_trim
#print axioms liftFlat_poly
#print axioms lowerRows_poly
#print axioms liftBit_value
#print axioms lowerRows_lift
#print axioms trimFlat_exact

end AdaptiveTape.PackedSignedClock.Stream
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
