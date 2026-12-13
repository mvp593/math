/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import ScalingParameters
import ScalingRunWords
import ScalingInverse

/-! Forward modular routing from binary parameters and source records. -/

namespace AdaptiveTape

open OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits
open OAI.Computability.NearSquareRoot.Space

variable {A : Type*}

private def ScalingSource.parameterSource (p : ScalingSource A) : InversePaddingSource A where
  modulus := p.modulus
  multiplier := p.multiplier
  height := p.height
  positive := p.positive
  fits := p.fits
  dest := p.records
  dummy := p.dummy

/-- Binary modulus and multiplier, unary height, a dummy and the source records. -/
def ScalingSource.binaryEncoded (p : ScalingSource A) := p.parameterSource.binaryEncoded

private def ScalingSource.forwardHeader (p : ScalingSource A) : ForwardRunHeader A :=
  let decoded := forwardParameters p.binaryEncoded.1
  (decoded.1, decoded.2, p.dummy)

private theorem ScalingSource.forwardHeader_spec (p : ScalingSource A) :
    generatedForwardRoute p.forwardHeader = scalingRoute p.modulus p.multiplier p.height p.dummy := by
  let s := p.parameterSource
  let header := inverseRunHeader s.binaryEncoded.1
  obtain ⟨height, multiplier, remainder⟩ := inverseRunHeader_spec s
  have quotient := forwardParameters_spec s
  have eq : p.forwardHeader = ((tally p.height, header.2), tally (p.modulus / p.multiplier), p.dummy) := by
    change ((header, (forwardParameters s.binaryEncoded.1).2, p.dummy) : ForwardRunHeader A) = _
    rw [quotient, show header = (tally p.height, header.2) from Prod.ext height rfl]
    rfl
  rw [eq]
  exact generatedForwardRoute_spec p.positive p.fits _ _ multiplier remainder p.dummy

private def ScalingSource.forwardPark (p : ScalingSource A) :=
  (tally p.height, p.binaryEncoded.2.2)

private theorem forwardSetup_task [Codec A] :
    Task (fun p : ScalingSource A => p.parameterSource.routeVolume)
      (fun p => send p.binaryEncoded) (fun p => send (p.forwardHeader, p.forwardPark)) := by
  let unpack (p : ScalingSource A) := (forwardParameters p.binaryEncoded.1, p.binaryEncoded.2)
  have decode := ((forwardParameters_task (A := A)).on (ScalingSource.parameterSource (A := A))).left
    (fun p : ScalingSource A => send p.binaryEncoded.2)
  have arrange : Easy (fun x : (RunTagHeader × Tally) × A × List A =>
      ((x.1.1, x.1.2, x.2.1), x.1.1.1, x.2.2)) := by fun_prop
  obtain ⟨C, outputSize⟩ := decode.sizeBound
  refine (decode.compose (arrange.on unpack)).conform (fun _ => rfl) (fun _ => rfl)
    (fun p => ?_) |>.bound (C + 15) (fun p => ?_)
  · have h := (inverseRunHeader_spec p.parameterSource).1
    change send (p.forwardHeader, (inverseRunHeader p.binaryEncoded.1).1, p.binaryEncoded.2.2) =
      send (p.forwardHeader, p.forwardPark)
    rw [show (inverseRunHeader p.binaryEncoded.1).1 = tally p.height from h]
    rfl
  · have output : size (unpack p) ≤ size p.binaryEncoded + C * (p.parameterSource.routeVolume + 1) :=
      outputSize p
    have input : size p.binaryEncoded ≤ 13 * (p.parameterSource.routeVolume + 1) :=
      p.parameterSource.binaryEncoded_size
    change p.parameterSource.routeVolume + size (unpack p) + 1 ≤ _
    rw [Nat.add_mul]
    omega

private def ScalingSource.generationCost [Codec A] (p : ScalingSource A) (degree : ℕ) : ℕ :=
  let header := p.forwardHeader
  2 ^ header.1.1.length *
    (size header + (size header.1 + 1) ^ degree + (header.2.1.length + 2) * size header.2.2)

/-- Combined volume for decoding, route generation and forward permutation. -/
def ScalingSource.forwardVolume [Codec A] (p : ScalingSource A) (degree : ℕ) : ℕ :=
  p.parameterSource.routeVolume + p.generationCost degree + size p.encoded

/-- A single bounded command generates the route and applies the exact
forward permutation to records initially stored in source order. -/
theorem canonicalScaling_compact_bounded [Codec A] (seed : A) :
    ∃ degree : ℕ, BoundedTask
      (fun p : ScalingSource A => (p.height + 1) * (p.forwardVolume degree + 1))
      (fun p => p.forwardVolume degree)
      (fun p => send p.binaryEncoded)
      (fun p => send ((List.finRange p.modulus).map
        (p.records ∘ (scaledAddressEquiv p.coprime).symm))) := by
  obtain ⟨degree, generate⟩ := generatedForwardRoute_bounded seed
  let I := ScalingSource A
  let volume (p : I) := p.forwardVolume degree
  let time (p : I) := (p.height + 1) * (volume p + 1)
  let route (p : I) := generatedForwardRoute p.forwardHeader
  let bank (p : I) := (route p, p.forwardPark)
  have space (p : I) : p.parameterSource.routeVolume ≤ volume p := by
    unfold volume ScalingSource.forwardVolume
    omega
  have encoding (p : I) : size p.encoded ≤ volume p := Nat.le_add_left _ _
  have enough (p : I) : volume p + 1 ≤ time p := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have setup : BoundedTask time volume (fun p => send p.binaryEncoded)
      (fun p => send (p.forwardHeader, p.forwardPark)) := by
    refine (BoundedTask.of_time forwardSetup_task).bound 1 14 ?_ ?_
    · intro p
      simpa only [Nat.one_mul] using (Nat.add_le_add_right (space p) 1).trans
        ((enough p).trans (Nat.le_succ _))
    · intro p
      have input : size p.binaryEncoded ≤ 13 * (p.parameterSource.routeVolume + 1) :=
        p.parameterSource.binaryEncoded_size
      have room := space p
      change size p.binaryEncoded + p.parameterSource.routeVolume + 1 ≤ 14 * (volume p + 1)
      omega
  have parkSize (p : I) : size p.forwardPark ≤ size p.encoded := by
    change size (tally p.height, p.binaryEncoded.2.2) ≤
      size (tally p.height, scalingRoute p.modulus p.multiplier p.height p.dummy, p.binaryEncoded.2.2)
    simp only [size_prod]
    omega
  have build : BoundedTask time volume (fun p => send (p.forwardHeader, p.forwardPark))
      (fun p => send (bank p)) := by
    refine (boundedTask_left (generate.on ScalingSource.forwardHeader)
      (fun p => send p.forwardPark)).bound 1 1 ?_ ?_
    · intro p
      change p.generationCost degree + 1 ≤ 1 * (time p + 1)
      have h := enough p
      have bounded : p.generationCost degree ≤ volume p := by
        dsimp only [volume, ScalingSource.forwardVolume]
        omega
      omega
    · intro p
      change p.generationCost degree + size p.forwardPark + 1 ≤ 1 * (volume p + 1)
      have h := parkSize p
      dsimp only [volume, ScalingSource.forwardVolume]
      omega
  have arrange : Easy (fun x : List (ScalingRun A) × Tally × List A =>
      (x.2.1, x.1, x.2.2)) := by fun_prop
  have bankSize (p : I) : size (bank p) = size p.encoded := by
    have h := p.forwardHeader_spec
    change size (generatedForwardRoute p.forwardHeader, (tally p.height, p.binaryEncoded.2.2)) =
      size (tally p.height, scalingRoute p.modulus p.multiplier p.height p.dummy, p.binaryEncoded.2.2)
    rw [h]
    simp only [size_prod]
    omega
  have pack : BoundedTask time volume (fun p => send (bank p)) (fun p => send p.encoded) := by
    refine ((BoundedTask.of_time (arrange.on bank)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun p => ?_)).bound 1 2 ?_ ?_
    · change send (tally p.height, route p, p.binaryEncoded.2.2) = send p.encoded
      simp only [route, p.forwardHeader_spec]
      rfl
    · intro p
      rw [bankSize]
      have := encoding p
      have := enough p
      omega
    · intro p
      change size (bank p) + size (bank p) + 1 ≤ 2 * (volume p + 1)
      rw [bankSize]
      have := encoding p
      omega
  have run := (canonicalScaling_bounded (A := A)).mono
    (fun p => Nat.mul_le_mul_left _ (Nat.add_le_add_right (encoding p) 1)) encoding
  refine ⟨degree, (((setup.compose build).compose pack).compose run).bound 4 1 ?_ ?_⟩
  · intro p
    change time p + time p + time p + time p + 1 ≤ 4 * (time p + 1)
    omega
  · intro p
    simp [volume]

/-- Volume of the padded bank used to decode the forward scaling parameters. -/
def ScalingSource.paddedVolume [Codec A] (p : ScalingSource A) : ℕ :=
  p.parameterSource.routeVolume

/-- With a tight row count, the padded bank has linear volume in
the occupied address count and record width. -/
theorem InversePaddingSource.routeVolume_le_payload [Codec A] (p : InversePaddingSource A)
    (tight : 2 ^ p.height ≤ 2 * p.multiplier)
    (wide : 2 ^ p.height ≤ p.modulus / p.multiplier + 1) :
    p.routeVolume ≤ size ((List.finRange p.modulus).map p.dest) +
      25 * ((p.modulus + 1) * (size p.dummy + 8)) := by
  let R := 2 ^ p.height
  let Q := p.modulus / p.multiplier + 1
  let D := size p.dummy + 8
  let N := p.modulus + 1
  have qN : Q ≤ N := Nat.add_le_add_right (Nat.div_le_self _ _) 1
  have rN : R ≤ N := wide.trans qN
  have aN : p.multiplier ≤ N := p.fits.trans rN
  have hN : p.height + 1 ≤ N := (show p.height + 1 ≤ R from Nat.lt_two_pow_self).trans rN
  have remN : p.modulus % p.multiplier ≤ N := (Nat.mod_lt _ p.positive).le.trans aN
  have quotient : R * (p.modulus / p.multiplier) ≤ 2 * p.modulus := by
    calc
      _ ≤ (2 * p.multiplier) * (p.modulus / p.multiplier) := Nat.mul_le_mul_right _ tight
      _ = 2 * (p.multiplier * (p.modulus / p.multiplier)) := Nat.mul_assoc ..
      _ ≤ _ := Nat.mul_le_mul_left _ (by
        have h := Nat.div_add_mod p.modulus p.multiplier
        omega)
  have slots : Q * (R + 1) ≤ 4 * N := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm Q R]
    change R * (p.modulus / p.multiplier + 1) + Q ≤ _
    rw [Nat.mul_add, Nat.mul_one]
    dsimp only [N] at *
    omega
  have pad : Q * ((R + 1) * D) ≤ 4 * (N * D) := by
    rw [← Nat.mul_assoc, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ slots
  have width : N ≤ N * D := Nat.le_mul_of_pos_right _ (by dsimp [D]; omega)
  have dummy : size p.dummy ≤ N * D := by
    have d : D ≤ N * D := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    change size p.dummy + 8 ≤ N * D at d
    omega
  change size p.unaryEncoded + Q * ((R + 1) * D) ≤ _
  simp only [InversePaddingSource.unaryEncoded, size_prod, size_tally, tally_length]
  change _ ≤ size ((List.finRange p.modulus).map p.dest) + 25 * (N * D)
  dsimp only [N] at *
  omega

theorem ScalingSource.forwardVolume_le [Codec A] (degree : ℕ) :
    ∃ C : ℕ, ∀ p : ScalingSource A, 2 ^ p.height ≤ p.modulus / p.multiplier + 1 →
      p.forwardVolume degree ≤ C * p.paddedVolume := by
  let K := 10 ^ degree * (degree.factorial * 2 ^ degree)
  refine ⟨K + 38, fun p wide => ?_⟩
  let s := p.parameterSource
  let R := 2 ^ p.height
  let Q := p.modulus / p.multiplier + 1
  let D := size p.dummy + 8
  let V := p.paddedVolume
  let H := inverseRunHeader s.binaryEncoded.1
  have bank : R * (Q * D) ≤ V := by
    change _ ≤ size s.unaryEncoded + Q * ((R + 1) * D)
    calc
      _ = Q * (R * D) := by ac_rfl
      _ ≤ Q * ((R + 1) * D) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.le_succ _))
      _ ≤ _ := Nat.le_add_left _ _
  have height : R * (p.height + 1) ≤ V := by
    have hr : p.height + 1 ≤ R := Nat.lt_two_pow_self
    exact (Nat.mul_le_mul_left _ (hr.trans (wide.trans
      (Nat.le_mul_of_pos_right _ (by dsimp [D]; omega))))).trans bank
  have header : R * (size H + 1) ≤ 20 * V := by
    have h := inverseRunHeader_cost 1 s wide
    change R * (size H + 1) ^ 1 ≤ 20 * V at h
    simpa only [pow_one] using h
  have power : R * (size H + 1) ^ degree ≤ K * V :=
    inverseRunHeader_cost degree s wide
  have shape : p.forwardHeader = (H, tally (p.modulus / p.multiplier), p.dummy) := by
    change (H, (forwardParameters s.binaryEncoded.1).2, p.dummy) = _
    rw [forwardParameters_spec]
    rfl
  have q : Q ≤ Q * D := Nat.le_mul_of_pos_right _ (by dsimp [D]; omega)
  have d : D ≤ Q * D := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have row : size p.forwardHeader ≤ (size H + 1) + 4 * (Q * D) := by
    rw [shape]
    simp only [size_prod, size_tally, tally_length]
    dsimp [Q, D] at q d ⊢
    omega
  have seed : (p.modulus / p.multiplier + 2) * size p.dummy ≤ 2 * (Q * D) := by
    calc
      _ ≤ (2 * Q) * D := by
        apply Nat.mul_le_mul
        · change Q + 1 ≤ 2 * Q
          have : 1 ≤ Q := Nat.succ_pos _
          omega
        · dsimp [D]; omega
      _ = _ := by ring
  have generation : p.generationCost degree ≤ K * V + 26 * V := by
    unfold ScalingSource.generationCost
    rw [shape]
    change 2 ^ H.1.length * _ ≤ _
    have ticks : H.1 = tally p.height := (inverseRunHeader_spec s).1
    simp only [ticks, tally_length]
    have row' := Nat.mul_le_mul_left R row
    rw [shape] at row'
    rw [Nat.mul_add, show R * (4 * (Q * D)) = 4 * (R * (Q * D)) by ring] at row'
    have seed' := Nat.mul_le_mul_left R seed
    rw [show R * (2 * (Q * D)) = 2 * (R * (Q * D)) by ring] at seed'
    change R * (size (H, tally (p.modulus / p.multiplier), p.dummy) +
      (size H + 1) ^ degree + (p.modulus / p.multiplier + 2) * size p.dummy) ≤ _
    rw [Nat.mul_add, Nat.mul_add]
    omega
  have route : size (scalingRoute p.modulus p.multiplier p.height p.dummy) ≤ 7 * V + 1 := by
    have bound : 2 * p.height + 6 + Q * (size p.dummy + 3) ≤
        6 * (p.height + 1) + Q * D := by
      have := Nat.mul_le_mul_left Q (show size p.dummy + 3 ≤ D by dsimp [D]; omega)
      omega
    have scaled := Nat.mul_le_mul_left R bound
    rw [show R * (6 * (p.height + 1) + Q * D) =
      6 * (R * (p.height + 1)) + R * (Q * D) by ring] at scaled
    have routeSize := scalingRoute_size p.modulus p.multiplier p.height p.dummy
    change size _ ≤ R * (2 * p.height + 6 + Q * (size p.dummy + 3)) + 1 at routeSize
    omega
  have park : size p.forwardPark ≤ V := by
    change size s.unaryEncoded.2 ≤ _
    have input : size s.unaryEncoded ≤ V := Nat.le_add_right _ _
    rw [size_prod] at input
    omega
  have positive : 1 ≤ V := by
    have r : 1 ≤ R := Nat.two_pow_pos _
    have h : R ≤ R * (p.height + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    omega
  have encoded : size p.encoded ≤ 11 * V := by
    change size (tally p.height, scalingRoute p.modulus p.multiplier p.height p.dummy,
      p.binaryEncoded.2.2) ≤ _
    change size (tally p.height, p.binaryEncoded.2.2) ≤ _ at park
    simp only [size_prod] at park ⊢
    omega
  change V + p.generationCost degree + size p.encoded ≤ (K + 38) * V
  rw [Nat.add_mul]
  omega

/-- The compact forward permutation fits the padded bank budget when
the quotient width is at least the number of rows. -/
theorem canonicalScaling_wide_bounded [Codec A] (seed : A) :
    BoundedTask
      (fun p : {p : ScalingSource A // 2 ^ p.height ≤ p.modulus / p.multiplier + 1} =>
        (p.val.height + 1) * (p.val.paddedVolume + 1))
      (fun p => p.val.paddedVolume)
      (fun p => send p.val.binaryEncoded)
      (fun p => send ((List.finRange p.val.modulus).map
        (p.val.records ∘ (scaledAddressEquiv p.val.coprime).symm))) := by
  obtain ⟨degree, run⟩ := canonicalScaling_compact_bounded seed
  obtain ⟨C, cost⟩ := ScalingSource.forwardVolume_le (A := A) degree
  refine (run.on Subtype.val).bound (C + 1) (C + 1) ?_ ?_
  · intro p
    have h := cost p.val p.property
    have inner : p.val.forwardVolume degree + 1 ≤ (C + 1) * (p.val.paddedVolume + 1) := by
      rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
      omega
    have scaled := Nat.mul_le_mul_left (p.val.height + 1) inner
    rw [show (p.val.height + 1) * ((C + 1) * (p.val.paddedVolume + 1)) =
      (C + 1) * ((p.val.height + 1) * (p.val.paddedVolume + 1)) by ac_rfl] at scaled
    exact Nat.add_le_add scaled (Nat.succ_pos C)
  · intro p
    have h := cost p.val p.property
    rw [Nat.add_mul, Nat.mul_add, Nat.one_mul]
    omega

/-- Compact forward routing specialized to the power-of-two slot modulus. -/
theorem canonicalScaling_slot_bounded [Codec A] (seed : A) :
    BoundedTask
      (fun p : { p : ScalingSource A × ℕ //
          p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2 } =>
        (p.val.1.height + 1) * (p.val.1.paddedVolume + 1))
      (fun p => p.val.1.paddedVolume)
      (fun p => send p.val.1.binaryEncoded)
      (fun p => send ((List.finRange p.val.1.modulus).map
        (p.val.1.records ∘ (scaledAddressEquiv p.val.1.coprime).symm))) := by
  let slot := { p : ScalingSource A × ℕ //
      p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2 }
  have wide (p : slot) : 2 ^ p.val.1.height ≤ p.val.1.modulus / p.val.1.multiplier + 1 := by
    rw [p.property.1]
    exact powerOfTwoScaling_wide p.val.1.positive p.val.1.fits p.property.2
  exact (canonicalScaling_wide_bounded seed).on
    (fun p : slot => ⟨p.val.1, wide p⟩)

/-- The forward command on power-of-two slots charged to the input records
and the padded record width, with no route data on the input tape. -/
theorem canonicalScaling_slot_payload_bounded [Codec A] (seed : A) :
    let slot := { p : ScalingSource A × ℕ //
      (p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2) ∧
        2 ^ p.1.height ≤ 2 * p.1.multiplier }
    let budget (p : slot) := size ((List.finRange p.val.1.modulus).map p.val.1.records) +
      25 * ((p.val.1.modulus + 1) * (size p.val.1.dummy + 8))
    BoundedTask (fun p : slot => (p.val.1.height + 1) * (budget p + 1)) budget
      (fun p => send p.val.1.binaryEncoded)
      (fun p => send ((List.finRange p.val.1.modulus).map
        (p.val.1.records ∘ (scaledAddressEquiv p.val.1.coprime).symm))) := by
  dsimp only
  refine ((canonicalScaling_slot_bounded seed).on (fun (p : { p : ScalingSource A × ℕ //
    (p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2) ∧
      2 ^ p.1.height ≤ 2 * p.1.multiplier }) => ⟨p.val, p.property.1⟩)).mono ?_ ?_
  all_goals
    intro p
    have wide : 2 ^ p.val.1.height ≤ p.val.1.modulus / p.val.1.multiplier + 1 := by
      rw [p.property.1.1]
      exact powerOfTwoScaling_wide p.val.1.positive p.val.1.fits p.property.1.2
    have volume := p.val.1.parameterSource.routeVolume_le_payload p.property.2 wide
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right volume 1)
  · exact volume

theorem InverseScalingSource.unaryVolume_le_payload [Codec A] (p : InverseScalingSource A)
    (tight : 2 ^ p.height ≤ 2 * p.multiplier)
    (wide : 2 ^ p.height ≤ p.modulus / p.multiplier + 1) :
    p.unaryVolume ≤ 8 * (size ((List.finRange p.modulus).map p.dest) +
      25 * ((p.modulus + 1) * (size p.dummy + 8))) := by
  let R := 2 ^ p.height
  let Q := p.modulus / p.multiplier + 1
  let V := p.toInversePaddingSource.routeVolume
  have positive : 1 ≤ R := Nat.two_pow_pos _
  have row : p.height + 1 ≤ R := Nat.lt_two_pow_self
  have pad : R * R ≤ V := by
    calc
      _ ≤ R * Q := Nat.mul_le_mul_left _ wide
      _ = Q * R := Nat.mul_comm ..
      _ ≤ Q * ((R + 1) * (size p.dummy + 8)) := by
        exact Nat.mul_le_mul_left _ ((Nat.le_succ _).trans
          (Nat.le_mul_of_pos_right _ (by omega)))
      _ ≤ _ := Nat.le_add_left _ _
  have ticks : R * (p.height + 1) ≤ V := (Nat.mul_le_mul_left _ row).trans pad
  have small : p.height + 1 ≤ V := (Nat.le_mul_of_pos_left _ positive).trans ticks
  have labels := p.metadata_size
  change size p.encoded.2 = 2 * p.height + 3 + R * (2 * p.height + 2) at labels
  rw [show R * (2 * p.height + 2) = 2 * (R * (p.height + 1)) by ring] at labels
  have room := p.toInversePaddingSource.routeVolume_le_payload tight wide
  change V + size p.encoded.2 ≤ _
  change V ≤ _ at room
  omega

/-- The inverse command charged directly to the records and padded
record width, including generation and removal of its run labels. -/
theorem canonicalInverseScaling_slot_payload_bounded [Codec A] :
    let slot := { p : InverseScalingSource A × ℕ //
      (p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2) ∧
        2 ^ p.1.height ≤ 2 * p.1.multiplier }
    let budget (p : slot) := 8 * (size ((List.finRange p.val.1.modulus).map p.val.1.dest) +
      25 * ((p.val.1.modulus + 1) * (size p.val.1.dummy + 8)))
    BoundedTask (fun p : slot => (p.val.1.height + 1) * (budget p + 1)) budget
      (fun p => send p.val.1.toInversePaddingSource.binaryEncoded)
      (fun p => send ((List.finRange p.val.1.modulus).map
        (p.val.1.dest ∘ scaledAddressEquiv p.val.1.coprime))) := by
  dsimp only
  refine ((canonicalInverseScaling_slot_bounded (A := A)).on
    (fun (p : { p : InverseScalingSource A × ℕ //
      (p.1.modulus = 2 ^ p.2 ∧ 2 * p.1.height ≤ p.2) ∧
        2 ^ p.1.height ≤ 2 * p.1.multiplier }) => ⟨p.val, p.property.1⟩)).mono ?_ ?_
  all_goals
    intro p
    have wide : 2 ^ p.val.1.height ≤ p.val.1.modulus / p.val.1.multiplier + 1 := by
      rw [p.property.1.1]
      exact powerOfTwoScaling_wide p.val.1.positive p.val.1.fits p.property.1.2
    have volume := p.val.1.unaryVolume_le_payload p.property.2 wide
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right volume 1)
  · exact volume

#print axioms canonicalInverseScaling_slot_payload_bounded
#print axioms canonicalScaling_slot_payload_bounded
#print axioms canonicalScaling_slot_bounded
#print axioms canonicalScaling_compact_bounded
#print axioms canonicalScaling_wide_bounded

end AdaptiveTape
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
