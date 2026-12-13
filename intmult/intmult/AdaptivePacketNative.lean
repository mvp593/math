/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptivePacketDirect
import OAI.Computability.NearSquareRoot.InterchangeBeadConvert

/-! The uniform binary entry and return scans for native interchange.
Each binary digit becomes the native residue zero or one in its own lane,
and record boundaries and order are unchanged. -/

namespace OAI.Computability.NearSquareRoot.AdaptivePacketNative

open IntegerMultiplication Code Strip Loom Space InterchangeROMBinary InterchangeBeadConvert

private def encodeRows (rows : List (List Bool)) : List (List Tally) :=
  rows.map (List.map bitTally)

private def decodeRows (rows : List (List Tally)) : List (List Bool) :=
  rows.map (List.map readTally)

private theorem encodeRows_easy : Easy encodeRows := easy_bitTally.mapping.mapping

private theorem decodeRows_easy : Easy decodeRows := easy_readTally.mapping.mapping

private theorem decode_encode (rows : List (List Bool)) : decodeRows (encodeRows rows) = rows := by
  simp [decodeRows, encodeRows, List.map_map, Function.comp_def]

private def binaryRows (p : Packet) := p.rows.tab p.bits

private def swappedRows (p : Packet) := p.rows.tab (p.bits ∘ swapper _ _ _)

def payload (p : Packet) : Tree := send (encodeRows (binaryRows p))

/-- The original binary geometry header stays available to the selected
native stage. Its payload is a rectangular bank of native residues. -/
def input (p : Packet) : Tree := .fork p.description (payload p)

/-- Exact reply expected from the native stage. All rows have the same
width and retain their order within each record. -/
def output (p : Packet) : Tree := send (encodeRows (swappedRows p))

theorem payload_eq_of_rows {p q : Packet} (rows : p.rows.tab p.bits = q.rows.tab q.bits) :
    payload p = payload q :=
  congrArg (send ∘ encodeRows) rows

theorem payload_eq_output {source result : Packet}
    (rows : result.rows.tab result.bits = source.rows.tab (source.bits ∘ swapper source.P source.G source.B)) :
    payload result = output source :=
  congrArg (send ∘ encodeRows) rows

theorem payload_stripe (p : Packet) : payload p =
    stripe p.rows (fun a => send ((p.bits a).map bitTally)) := by
  rw [payload, stripe_eq']
  simp only [binaryRows, encodeRows, Series.tab, List.map_map, Function.comp_def]

theorem input_stripe (p : Packet) : input p = .fork p.description
    (stripe p.rows (fun a => send ((p.bits a).map bitTally))) :=
  congrArg (Tree.fork p.description) (payload_stripe p)

theorem output_stripe (p : Packet) : output p =
    stripe p.rows (fun a => send ((p.bits (swapper _ _ _ a)).map bitTally)) := by
  rw [output, stripe_eq']
  simp only [swappedRows, encodeRows, Series.tab, List.map_map, Function.comp_def]

theorem row_record {q : ℕ} (primeLarge : 2 ≤ q) (bits : List Bool) :
    InterchangeAddress.Request.record (fun x : ZMod q => InterchangeROMTable.numeral x.val)
      bits.length (send (bits.map bitTally)) := by
  have eq : send (bits.map bitTally) = send (padded 0 bits) := by
    simp only [padded, List.replicate_zero, List.nil_append, ← Task.forest_send]
    simp only [Task.forest_map, bitTally, InterchangeROMTable.numeral]
    rfl
  rw [eq]
  simpa only [Nat.zero_add] using record_padded primeLarge 0 bits

private theorem encodedRow_le (bits : List Bool) : size (bits.map bitTally) ≤ 4*bits.length+1 := by
  induction bits with
  | nil => rfl
  | cons b rest ih =>
    have digit : size (bitTally b) ≤ 3 := by cases b <;> decide
    simp only [List.map_cons, List.length_cons, size_cons]
    omega

private theorem encodedStripe_count (p : Packet) (rows : _ → List Bool)
    (width : ∀ a, (rows a).length = p.w) :
    (stripe p.rows (fun a => send ((rows a).map bitTally))).count ≤ 4*(AdaptivePacketDirect.volume p+1) := by
  have bound := stripe_size p.rows (fun a => send ((rows a).map bitTally))
    (4*p.w+1) (fun a => by
      change size ((rows a).map bitTally) ≤ _
      simpa only [width] using encodedRow_le (rows a))
  refine bound.trans ?_
  calc
    p.rows.count * (4*p.w+1+1) + 1 ≤ p.rows.count * (4*(p.w+1)) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ (by omega)) _
    _ = 4*(p.rows.count*(p.w+1))+1 := by ring
    _ ≤ 4*(AdaptivePacketDirect.volume p+1) := by
      unfold AdaptivePacketDirect.volume
      omega

theorem output_count (p : Packet) : (output p).count ≤ 4*(AdaptivePacketDirect.volume p+1) := by
  rw [output_stripe]
  exact encodedStripe_count p _ (fun a => p.exactWidth (swapper _ _ _ a))

private theorem payload_count (p : Packet) : (payload p).count ≤ 4*(AdaptivePacketDirect.volume p+1) := by
  rw [payload_stripe]
  exact encodedStripe_count p p.bits p.exactWidth

/-- Once the main stage has returned a bank of zero and one residues, the
reserve phase can read its bits while keeping the selected geometry header. -/
theorem decodePayload {I : Type*} (p : I → Packet) (header : I → Tree) :
    let work i := (header i).count + AdaptivePacketDirect.volume (p i)
    BoundedTask work work (fun i => .fork (header i) (payload (p i)))
      (fun i => .fork (header i) (stripe (p i).rows (send ∘ (p i).bits))) := by
  intro work
  let encoded i := (header i,encodeRows (binaryRows (p i)))
  let decode (z : Tree × List (List Tally)) := (z.1,decodeRows z.2)
  have fast : Easy decode := Easy.fst.pair (Easy.snd.compose decodeRows_easy)
  have result : Task (fun i => (.fork (header i) (payload (p i)) : Tree).count)
      (fun i => .fork (header i) (payload (p i)))
      (fun i => .fork (header i) (stripe (p i).rows (send ∘ (p i).bits))) :=
    (fast.on encoded).conform (fun _ => rfl) (fun _ => rfl) (fun i => by
      change Tree.fork (header i) (send (decodeRows (encodeRows (binaryRows (p i))))) =
        Tree.fork (header i) (stripe (p i).rows (fun a => send ((p i).bits a)))
      rw [decode_encode, stripe_eq']
      rfl)
  have mass (i : I) : (.fork (header i) (payload (p i)) : Tree).count + 1 ≤ 6*(work i+1) := by
    have bound := payload_count (p i)
    change (header i).count + (payload (p i)).count + 1 + 1 ≤
      6*((header i).count + AdaptivePacketDirect.volume (p i)+1)
    omega
  exact (BoundedTask.of_time result).bound 6 13 mass (fun i => by have := mass i; omega)

/-- Return the reordered zero and one residue bank in the native ABI. -/
theorem encodePayload : BoundedTask AdaptivePacketDirect.volume AdaptivePacketDirect.volume
    (fun p : Packet => stripe p.rows (send ∘ p.bits)) payload := by
  have task : Task (fun p : Packet => (stripe p.rows (send ∘ p.bits)).count)
      (fun p : Packet => stripe p.rows (send ∘ p.bits)) payload := by
    have source (p : Packet) : send (binaryRows p) = stripe p.rows (send ∘ p.bits) := by
      change send (binaryRows p) = stripe p.rows (fun a => send (p.bits a))
      rw [stripe_eq']
      rfl
    exact (encodeRows_easy.on binaryRows).conform (fun p => congrArg Tree.count (source p)) source (fun _ => rfl)
  have mass (p : Packet) : (stripe p.rows (send ∘ p.bits)).count + 1 ≤ 2*(AdaptivePacketDirect.volume p+1) := by
    have bound := AdaptivePacketDirect.input_count p
    change p.description.count + (stripe p.rows (send ∘ p.bits)).count + 1 ≤ _ at bound
    omega
  exact (BoundedTask.of_time task).bound 2 5 mass (fun p => by have := mass p; omega)

theorem enter : BoundedTask AdaptivePacketDirect.volume AdaptivePacketDirect.volume Packet.input input := by
  let encoded (p : Packet) := (p.description,binaryRows p)
  let build : Tree × List (List Bool) → Tree × List (List Tally) :=
    fun z => (z.1, encodeRows z.2)
  have fast : Easy build := Easy.fst.pair (Easy.snd.compose encodeRows_easy)
  have decodeInput (p : Packet) : send (encoded p) = p.input := by
    change Tree.fork p.description (send (p.rows.tab p.bits)) =
      Tree.fork p.description (stripe p.rows (fun a => send (p.bits a)))
    rw [stripe_eq']
  have task : Task (fun p => (p.input).count) Packet.input input :=
    (fast.on encoded).conform (fun p => congrArg Tree.count (decodeInput p)) decodeInput (fun _ => rfl)
  refine (BoundedTask.of_time task).bound 3 5 ?_ ?_
  · intro p
    have bound := AdaptivePacketDirect.input_count p
    omega
  · intro p
    have bound := AdaptivePacketDirect.input_count p
    omega

theorem leave : BoundedTask AdaptivePacketDirect.volume AdaptivePacketDirect.volume output Packet.output := by
  have task : Task (fun p => (output p).count) output Packet.output :=
    (decodeRows_easy.on (fun p => encodeRows (swappedRows p))).conform (fun _ => rfl) (fun _ => rfl)
      (fun p => by rw [decode_encode, Packet.output, stripe_eq']; rfl)
  refine (BoundedTask.of_time task).bound 5 9 ?_ ?_
  · intro p
    have bound := output_count p
    omega
  · intro p
    have bound := output_count p
    omega

#print axioms row_record
#print axioms decodePayload
#print axioms encodePayload
#print axioms enter
#print axioms leave

end OAI.Computability.NearSquareRoot.AdaptivePacketNative
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
