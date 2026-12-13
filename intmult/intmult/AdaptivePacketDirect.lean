/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeROMLeafCommand
import OAI.Computability.NearSquareRoot.InterchangeROMBinaryInterface

/-! The direct rectangle leaf on a binary packet. Its masks enumerate the
two active axes and can carry spectator digits from the full packet alphabet. -/

namespace OAI.Computability.NearSquareRoot.AdaptivePacketDirect

open IntegerMultiplication Code Strip Strip.Dims Loom Adic
open InterchangeAddress InterchangeROMAddress InterchangeROMLeafMasksShape
open InterchangeROMLeafMasks

noncomputable section

abbrev Instance := {z : Sigma Request // 2 ≤ z.1 ∧ solid (z.2.before ++ z.2.between ++ z.2.after_)}

namespace Instance

abbrev radix (s : Instance) := s.val.1
abbrev req (s : Instance) := s.val.2
abbrev D (s : Instance) := (line s.radix s.req.width).count
abbrev N (s : Instance) := s.req.rows.count

private theorem posParts (s : Instance) :
    0 < (layout s.req.before).count ∧ 0 < s.D ∧ 0 < (layout s.req.between).count ∧
      0 < (layout s.req.after_).count := by
  have ok := s.property.2
  refine ⟨?_,?_,?_,?_⟩
  · rw [Dims.space]; exact wide _ (fun j hj => ok j (by simp [hj]))
  · rw [D,lineSize]; exact Nat.pow_pos ((by decide : 0 < 2).trans_le s.property.1)
  · rw [Dims.space]; exact wide _ (fun j hj => ok j (by simp [hj]))
  · rw [Dims.space]; exact wide _ (fun j hj => ok j (by simp [hj]))

theorem size_rulers (i : Instance) : size (rulers i.req) + 1 ≤ 20 * i.N := by
  obtain ⟨pp,pd,pg,pb⟩ := posParts i
  let P := (layout i.req.before).count
  let d := i.D
  let g := (layout i.req.between).count
  let b := (layout i.req.after_).count
  let tail := g*(d*b)
  have hdb : 0 < d*b := Nat.mul_pos pd pb
  have ht : 0 < tail := Nat.mul_pos pg hdb
  have le₁ : d*tail ≤ P*(d*tail) := Nat.le_mul_of_pos_left _ pp
  have le₂ : tail ≤ P*(d*tail) := (Nat.le_mul_of_pos_left _ pd).trans le₁
  have le₃ : d*b ≤ tail := Nat.le_mul_of_pos_left _ pg
  have le₄ : b ≤ P*(d*tail) := ((Nat.le_mul_of_pos_left _ pd).trans le₃).trans le₂
  have le₅ : d ≤ P*(d*tail) := ((Nat.le_mul_of_pos_right _ pb).trans le₃).trans le₂
  have le₆ : g ≤ P*(d*tail) := (Nat.le_mul_of_pos_right _ hdb).trans le₂
  have le₇ : P ≤ P*(d*tail) := Nat.le_mul_of_pos_right _ (Nat.mul_pos pd ht)
  change size (tally P,tally d,tally g,tally b,tally tail)+1 ≤ 20*i.N
  rw [show i.N = P*(d*tail) by change ((layout i.req.before).cart ((line i.radix i.req.width).cart ((layout i.req.between).cart ((line i.radix i.req.width).cart (layout i.req.after_))))).count = _; simp only [Series.count_cart]; rfl]
  simp only [size_prod,size_tally,tally_length]
  omega

abbrev Rank (s : Instance) := Fin s.D × Fin s.D

def desc (s : Instance) (p : Rank s) : Query := (rulers s.req,tally p.1.val,tally p.2.val)

noncomputable def coords (s : Instance) (p : Rank s) : List Bool :=
  s.req.rows.tab (fun z => decide ((line s.radix s.req.width).index z.2.1 = p.1 ∧
    (line s.radix s.req.width).index z.2.2.2.1 = p.2))

private theorem runOne :
    Task (fun j : Sigma Rank => j.1.N) (fun j => send (desc j.1 j.2))
      (fun j => send (coords j.1 j.2)) :=
  single (fun j : Sigma Rank => layout j.1.req.before) (fun j => line j.1.radix j.1.req.width)
    (fun j => layout j.1.req.between) (fun j => layout j.1.req.after_)
    (fun j => (posParts j.1).1) (fun j => (posParts j.1).2.1)
    (fun j => (posParts j.1).2.2.1) (fun j => (posParts j.1).2.2.2)
    (fun j => j.2.1) (fun j => j.2.2)

noncomputable def descs (i : Instance) := (InterchangeROMLeaf.ranks i.D).tab
  fun z => (i.desc z,i.desc z.swap)

private theorem sum_le {A : Type} (ls : List A) (f : A → ℕ) (k : ℕ) (h : ∀ x ∈ ls, f x ≤ k) :
    costSum f ls ≤ ls.length * k := by
  apply (costSum_le (u:=fun _ => k) h).trans
  simp [costSum]

private theorem descSize (i : Instance) (u : Rank i) : size (i.desc u) ≤ 65*i.N := by
  have h := i.size_rulers
  have du : 2*i.D ≤ size (rulers i.req) := by
    simp only [InterchangeROMLeafMasksShape.rulers,size_prod,size_tally,tally_length,D,radix]
    omega
  have hu := u.1.isLt
  have hv := u.2.isLt
  change size (rulers i.req) + (size (tally u.1.val) + size (tally u.2.val) + 1) + 1 ≤ _
  rw [size_tally,size_tally,tally_length,tally_length]
  omega

private theorem forest_tab {A B : Type} [Codec B] (s : Series A) (f : A → B) :
    Task.forest (fun x => send (f x)) s.explore = send (s.tab f) := by
  rw [← Task.forest_map,Task.forest_send]
  rfl

theorem materialize :
    Space.BoundedTask (fun i : Instance => (i.D+1)^2 * i.N) (fun i => (i.D+1)^2 * i.N)
      (fun i => send i.descs) (fun i => send ((InterchangeROMLeaf.batch i.req).colors.map
        (InterchangeROMLeaf.batch i.req).masks)) := by
  let J := Sigma Rank
  let tag (j : J) := send (desc j.1 j.2)
  let mask (j : J) := send (coords j.1 j.2)
  let t (j : J) := j.1.N
  let faces (i : Instance) (u : Rank i) : J × J := (⟨i,u⟩,⟨i,u.swap⟩)
  let list (i : Instance) := (InterchangeROMLeaf.ranks i.D).tab (faces i)
  have len i : (list i).length = i.D^2 := by simp [list,InterchangeROMLeaf.ranks,pow_two]
  have score i : costSum (pairPrice tag t) (list i) ≤ (list i).length*(67*i.N) := by
    apply sum_le
    intro x hx
    obtain ⟨u,rfl⟩ := (Series.elements ..).mp hx
    change size (i.desc u)+i.N+i.N ≤ _
    have := descSize i u
    omega
  have mem i : costSum (fun x => (pairDesc tag x).count) (list i) ≤ (list i).length*(130*i.N+1) := by
    apply sum_le
    intro x hx
    obtain ⟨u,rfl⟩ := (Series.elements ..).mp hx
    change size (i.desc u) + size (i.desc u.swap) + 1 ≤ _
    have := descSize i u
    have := descSize i u.swap
    omega
  have src i : Task.forest (pairDesc tag) (list i) = send i.descs := by
    simp only [list,Series.tab,Task.forest_map]
    exact forest_tab (InterchangeROMLeaf.ranks i.D) (fun p => (i.desc p,i.desc p.swap))
  have dst i : Task.forest (pairMasks mask) (list i) =
      send ((InterchangeROMLeaf.batch i.req).colors.map (InterchangeROMLeaf.batch i.req).masks) := by
    rw [InterchangeROMLeaf.bank_eq]
    simp only [list,Series.tab,Task.forest_map]
    exact forest_tab (InterchangeROMLeaf.ranks i.D) (InterchangeROMLeaf.masks i.req)
  have pay (i : Instance) : (197*i.N+2)*i.D^2+1 ≤ 199*((i.D+1)^2*i.N+1) := by
    have pN : 0 < i.N := by
      have := size_pos (rulers i.req)
      have := size_rulers i
      omega
    nlinarith [Nat.mul_le_mul_right (i.D^2) pN,
      Nat.mul_le_mul_right i.N (Nat.pow_le_pow_left (Nat.le_succ i.D) 2)]
  have ready := (bank_task tag mask t runOne).on list
  have run := Space.BoundedTask.of_time ready
  apply (run.conform (fun _ => rfl) (fun _ => rfl) src dst).bound 200 400
  · intro i
    have a := score i
    have d := mem i
    rw [len] at a d
    change bankPrice tag t (list i) + 1 ≤ _
    rw [bankPrice,Task.forest_count,len]
    rw [Nat.mul_comm (i.D^2)] at a d
    nlinarith [pay i]
  · intro i
    have a := score i
    have d := mem i
    rw [len] at a d
    change (Task.forest (pairDesc tag) (list i)).count + bankPrice tag t (list i) + 1 ≤ _
    rw [bankPrice,Task.forest_count,len]
    nlinarith [pay i,Nat.mul_le_mul_right (i.D^2) (show 1 ≤ i.N from by have := size_rulers i; omega)]

/-- Only the active field range enters the polynomial multiplying the number
of rows. Parsing the descriptor is charged once. -/
def work (k : ℕ) (i : Instance) :=
  (i.D+1)^k*i.N + (size (descriptor i.req)+1)^2

/-- The same command parses every radix and every leaf header, enumerates
all ordered pairs of ranks, and writes the complete bank of native masks. -/
theorem bank : ∃ k : ℕ, Space.BoundedTask (work k) (work k)
    (fun i => Tree.fork (send (tally i.radix)) i.req.header)
    (fun i => send ((InterchangeROMLeaf.batch i.req).colors.map (InterchangeROMLeaf.batch i.req).masks)) := by
  have sh := InterchangeROMLeafMasksShape.prepare_solid Instance.radix Instance.req
    (fun i => i.property.1) (fun i => by
      have solid := i.property.2
      simp only [solid_cat] at solid
      exact ⟨solid.1.1, solid.1.2, solid.2⟩)
  obtain ⟨k,build⟩ := InterchangeROMLeafMasksBank.prepare
  let c (i : Instance) := InterchangeROMLeafMasksBank.cost k (rulers i.req)
  have mid : Space.BoundedTask c c (fun i => send (rulers i.req)) (fun i => send i.descs) := by
    apply (build.on (fun i : Instance => rulers i.req)).conform
      (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)
    intro i
    let out (d : ℕ) := send ((InterchangeROMLeaf.ranks d).tab (fun z =>
      ((rulers i.req,tally z.1.val,tally z.2.val),(rulers i.req,tally z.2.val,tally z.1.val))))
    change out (tally i.D).length = out i.D
    exact congrArg out (tally_length _)
  let T (i : Instance) := (i.D+1)^(k+2)*i.N
  have b₁ (i : Instance) : i.N ≤ T i :=
    Nat.le_mul_of_pos_left _ (pow_pos (Nat.succ_pos _) _)
  have b₂ (i : Instance) : (i.D+1)^2*i.N ≤ T i :=
    Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
  have b₃ (i : Instance) : c i ≤ 20*T i := by
    have b := Nat.mul_le_mul (Nat.pow_le_pow_right (by omega : 0 < i.D+1)
      (by omega : k ≤ k+2)) (size_rulers i)
    simpa only [c,InterchangeROMLeafMasksBank.cost,InterchangeROMLeafMasksShape.rulers,tally_length,
      T,Nat.mul_left_comm,Nat.mul_assoc,D] using b
  refine ⟨k+2,((sh.compose mid).compose materialize).bound 23 23 ?_ ?_⟩
  · intro i
    change i.N + (size (descriptor i.req)+1)^2 + c i + (i.D+1)^2*i.N+1 ≤
      23*(T i + (size (descriptor i.req)+1)^2+1)
    have := b₁ i
    have := b₂ i
    have := b₃ i
    omega
  · intro i
    change max (max (i.N + (size (descriptor i.req)+1)^2) (c i)) ((i.D+1)^2*i.N)+1 ≤
      23*(T i + (size (descriptor i.req)+1)^2+1)
    have := b₁ i
    have := b₂ i
    have := b₃ i
    omega


end Instance

open InterchangeROMLeaf (payload leafQuery reply_size rows_le_size batch ranks original permuted)

/-- The same program accepts every legal shape and radix. Its only
superlinear dependence is on the small field's cardinality, with an
additive descriptor cost independent of the sizes of individual records. -/
theorem universal_leaf : ∃ k : ℕ, Task
    (fun i : Instance => (i.D+1)^k * ((payload i.req).count+1) + (size (descriptor i.req)+1)^2)
    (fun i => leafQuery i.req) (fun i => (Request.job i.radix).reply i.req) := by
  obtain ⟨k,mask⟩ := Instance.bank
  have scan := mask.forget.left (fun i : Instance => payload i.req)
  have route := InterchangeROMColors.batch_program.forget.on (fun i : Instance => batch i.req)
  have actual : Task (fun i : Instance => (batch i.req).work)
      (fun i => Tree.fork (send ((batch i.req).colors.map (batch i.req).masks)) (payload i.req))
      (fun i => (Request.job i.radix).reply i.req) := by
    apply route.conform (fun _ => rfl) (fun i => ?_) (fun i => permuted _)
    exact congrArg (Tree.fork _) (original _)
  refine ⟨k+2,(scan.compose actual).bound 6 (fun i => ?_)⟩
  have total : (batch i.req).colors.length = i.D*i.D := by
    simp [batch,ranks,Instance.D]
  have volume : (batch i.req).volume = (payload i.req).count + (payload i.req).count + 1 := by
    change (send (batch i.req).values).count + (send (batch i.req).answer).count + 1 = _
    rw [original,permuted,reply_size]
    rfl
  have one : 0 < i.D + 1 := by omega
  have small := Nat.pow_le_pow_right one (by omega : k ≤ k+2)
  have pair := Nat.pow_le_pow_right one (by omega : 2 ≤ k+2)
  have N := rows_le_size i.req
  have l := Nat.mul_le_mul small (by dsimp only [Instance.N]; omega : i.N ≤ (payload i.req).count+1)
  have factor : i.D * i.D + 1 ≤ (i.D+1)^(k+2) := (by nlinarith : i.D*i.D+1 ≤ (i.D+1)^2).trans pair
  have banks := Nat.mul_le_mul_right (2*((payload i.req).count+1)) factor
  simp only [Instance.work,InterchangeROMColors.Batch.work,total,volume]
  nlinarith

open InterchangeROMBinary (Packet)

/-- The physical request keeps the original binary axes and the three
spectator tapes. Each whole record goes through the leaf as one tree. -/
def packetRequest (p : Packet) : Request 2 :=
  ⟨p.P, p.G, p.B, p.n, p.w, send ∘ p.bits⟩

def packetLeaf (p : Packet) : Instance :=
  ⟨⟨2, packetRequest p⟩, le_rfl, fun d hd => (p.admissible d hd).1⟩

def volume (p : Packet) : ℕ := p.rows.count * (p.w+1) + p.description.count

private def spectatorLength (p : Packet) : ℕ := p.P.length + p.G.length + p.B.length

private theorem square_length_le (n : ℕ) : (n+1)^2 ≤ 4*2^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases h : 2 ≤ n
    · have step : (n+1+1)^2 ≤ 2*(n+1)^2 := by
        nlinarith [Nat.mul_le_mul (show 1 ≤ n by omega) h]
      calc
        _ ≤ 2*(n+1)^2 := step
        _ ≤ 2*(4*2^n) := Nat.mul_le_mul_left _ ih
        _ = _ := by rw [pow_succ]; ring
    · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      all_goals decide

private theorem room_le_rows (p : Packet) :
    2 ^ spectatorLength p ≤ p.rows.count := by
  have dyadic (s : Tape) (ok : solid s) : 2 ^ s.length ≤ room s := by
    induction s with
    | nil => decide
    | cons d tail ih =>
      rw [solid_cons] at ok
      rw [List.length_cons, pow_succ, room_cons, Nat.mul_comm]
      exact Nat.mul_le_mul ok.1 (ih ok.2)
  have good : solid (p.P ++ p.G ++ p.B) := fun d hd => (p.admissible d hd).1
  simp only [solid_cat] at good
  have field : 0 < room (Adic.field 2 p.n) :=
    wide _ (fun d hd => (Loom.ivory (by decide : 2 ≤ 2) d hd).1)
  simp only [spectatorLength, pow_add, Packet.rows, stock, Loom.Path, Series.count_cart, Dims.space]
  calc
    _ ≤ (room p.P * room p.G) * room p.B :=
      Nat.mul_le_mul (Nat.mul_le_mul (dyadic _ good.1.1) (dyadic _ good.1.2)) (dyadic _ good.2)
    _ = room p.P * (room p.G * room p.B) := Nat.mul_assoc ..
    _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ field)).trans (Nat.le_mul_of_pos_left _ field))

private theorem shape_bound (s : Tape) (h : ∀ d ∈ s, d ≤ Net.Shuttle.base) :
    size (shape s) ≤ (2*Net.Shuttle.base+2)*s.length+1 := by
  induction s with
  | nil => decide
  | cons d rest ih =>
    rw [shape_cons, size_cons, size_tally, tally_length, List.length_cons, Nat.mul_succ]
    have hd := h d (by simp)
    have ht := ih (fun i hi => h i (List.mem_cons_of_mem _ hi))
    omega

private theorem packetDesc_square {K : ℕ} (p : Packet) (hp : p.n ≤ K) :
    (size (descriptor (packetRequest p))+1)^2 ≤
      4 * (2*Net.Shuttle.base+2*K+20)^2 * p.rows.count := by
  let a := 2*Net.Shuttle.base+2
  let C := 2*Net.Shuttle.base+2*K+20
  have total (d : ℕ) (hd : d ∈ p.P ++ p.G ++ p.B) := (p.admissible d hd).2
  have hp' := shape_bound p.P (fun d h => total d (by simp [h]))
  have hg := shape_bound p.G (fun d h => total d (by simp [h]))
  have hb := shape_bound p.B (fun d h => total d (by simp [h]))
  have head : size (descriptor (packetRequest p))+1 ≤ a * spectatorLength p + (2*K+14) := by
    unfold descriptor packetRequest spectatorLength
    simp only [size_prod, size_tally, tally_length, Nat.mul_add, a]
    omega
  have head' : size (descriptor (packetRequest p))+1 ≤ C*(spectatorLength p+1) := by
    have ca : a ≤ C := by dsimp [C,a]; omega
    have ck : 2*K+14 ≤ C := by dsimp [C]; omega
    exact head.trans (by rw [Nat.mul_add,Nat.mul_one]; exact Nat.add_le_add (Nat.mul_le_mul_right _ ca) ck)
  calc
    _ ≤ (C*(spectatorLength p+1))^2 := Nat.pow_le_pow_left head' 2
    _ ≤ C^2 * (4 * p.rows.count) := by
      rw [Nat.mul_pow]
      exact Nat.mul_le_mul_left _ ((square_length_le _).trans (Nat.mul_le_mul_left _ (room_le_rows p)))
    _ = _ := by ring

private theorem payload_size (p : Packet) :
    (payload (packetRequest p)).count ≤ 2 * p.rows.count * (p.w+1) + 1 := by
  have bits (xs : List Bool) : size xs = 2*xs.length+1 := by
    induction xs with
    | nil => decide
    | cons x xs ih => cases x <;> simp [size_cons, ih, Nat.mul_succ] <;> omega
  have bound := stripe_size p.rows (send ∘ p.bits) (2*p.w+1) (fun a => by
    change size (p.bits a) ≤ _
    rw [bits,p.exactWidth])
  convert bound using 1
  · rfl
  · ring

/-- A fixed command executes the direct branch at every width up to the
literal cutoff with the original padded record order and a linear packet
budget. The descriptor is charged once. -/
theorem directPacketRuns (K : ℕ) :
    ∃ c : Cmd, PhysicalWalsh.ClosedRuns c
      (fun p : {p : Packet // p.n ≤ K} => volume p.val)
      (fun p => volume p.val) (fun p => p.val.input) (fun p => p.val.output) := by
  let I := {p : Packet // p.n ≤ K}
  let p := (Subtype.val : I → Packet)
  let leaf := packetLeaf ∘ p
  let src (i : I) := (p i).input
  let dst (i : I) := (p i).output
  let V (i : I) := volume (p i)
  obtain ⟨d, execute⟩ := universal_leaf
  have front : Task (fun _ : I => 0) src (fun i => leafQuery (packetRequest (p i))) :=
    (Task.supply (send (tally 2)) (fun i => (p i).description)).left
      (fun i => payload (packetRequest (p i)))
  have live := front.compose (execute.on leaf)
  let C := (2^K+1)^d
  let D := 4 * (2*Net.Shuttle.base+2*K+20)^2
  have htime (i : I) :
      (leaf i).D.succ^d * ((payload (leaf i).req).count+1) +
          (size (descriptor (leaf i).req)+1)^2 ≤ (2*C+D)*(V i+1) := by
    have width : (leaf i).D+1 ≤ 2^K+1 := by
      change (line 2 (p i).n).count+1 ≤ _
      rw [lineSize]
      exact Nat.succ_le_succ (Nat.pow_le_pow_right (by decide) i.property)
    have data : (payload (leaf i).req).count+1 ≤ 2*(V i+1) := by
      have cap := payload_size (p i)
      change (payload (packetRequest (p i))).count + 1 ≤ _
      unfold V volume
      nlinarith
    have desc := packetDesc_square (p i) i.property
    have rows : (p i).rows.count ≤ V i+1 := by
      unfold V volume
      exact (Nat.le_mul_of_pos_right (p i).rows.count
        (show 0 < (p i).w + 1 from Nat.succ_pos (p i).w)).trans (by omega)
    calc
      _ ≤ C * (2 * (V i+1)) + D * (V i+1) :=
        Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_left width d) data)
          (desc.trans (Nat.mul_le_mul_left D rows))
      _ = _ := by ring
  have before (i : I) : (src i).count ≤ 2*(V i+1) := by
    have h := payload_size (p i)
    change (p i).description.count + (payload (packetRequest (p i))).count + 1 ≤ _
    unfold V volume
    nlinarith
  have steps : Task (fun i => (2*C+D+1) * (V i+1)) src dst := by
    refine live.bound 1 (fun i => ?_)
    have paid := htime i
    simp only [Nat.succ_eq_add_one] at paid
    change 0 + (((leaf i).D+1)^d * ((payload (leaf i).req).count+1) +
      (size (descriptor (leaf i).req)+1)^2) + 1 ≤ 1*((2*C+D+1)*(V i+1)+1)
    rw [Nat.add_mul]
    omega
  obtain ⟨c, exactRun⟩ := (Space.BoundedTask.of_time steps).bound (2*C+D+2) (2*C+D+4)
    (time' := V) (space' := V)
    (fun i => by simp only [Nat.add_mul, Nat.one_mul]; omega)
    (fun i => by
      have h := before i
      rw [Nat.add_mul]
      nlinarith)
  exact ⟨c, exactRun⟩

#print axioms directPacketRuns

private abbrev GuardInput := Tally × (InterchangeROMBinary.Header × Tree)

private def guardTag (x : GuardInput) : Bool × (InterchangeROMBinary.Header × Tree) :=
  (Iter.small (x.1, x.2.1.1), x.2)

private theorem guardTag_easy : Easy guardTag := by
  have header : Easy (fun x : GuardInput => x.2.1) := Easy.snd.compose Easy.fst
  have width : Easy (fun x : GuardInput => x.2.1.1) := header.compose Easy.fst
  exact ((Easy.fst.pair width).compose Iter.small_easy).pair Easy.snd

def tagged (K : ℕ) (p : Packet) : Tree := .fork (.atom (decide (K < p.n))) p.input

theorem input_count (p : Packet) : p.input.count ≤ 2*(volume p+1) := by
  have cap := payload_size p
  change p.description.count + (payload (packetRequest p)).count + 1 ≤ _
  unfold volume
  nlinarith

theorem tagged_count (K : ℕ) (p : Packet) : (tagged K p).count ≤ 4*(volume p+1) := by
  have cap := input_count p
  change 1 + p.input.count + 1 ≤ _
  omega

/-- Compare the literal cutoff with the unary width and keep the entire
packet intact for the branch command. -/
theorem cutoffTagRuns (K : ℕ) :
    ∃ c : Cmd, PhysicalWalsh.ClosedRuns c volume volume Packet.input (tagged K) := by
  let raw (p : Packet) : GuardInput :=
    (tally K, (tally p.n, shape p.P, shape p.G, shape p.B), payload (packetRequest p))
  have prepare : Task (fun _ : Packet => 0) Packet.input (send ∘ raw) :=
    Task.supply (send (tally K)) Packet.input
  have run := prepare.compose (guardTag_easy.on raw)
  have tag_eq (p : Packet) : send (guardTag (raw p)) = tagged K p := by
    have test : Iter.small ((raw p).1, (raw p).2.1.1) = decide (K < p.n) := by
      simp [raw, Iter.small, tally_length]
    change Tree.fork (.atom (Iter.small ((raw p).1, (raw p).2.1.1))) p.input = _
    rw [test]
    rfl
  have steps : Task (fun p => (2*K+5)*(volume p+1)) Packet.input (tagged K) := by
    rw [show tagged K = (fun p => send (guardTag (raw p))) from funext (fun p => (tag_eq p).symm)]
    refine run.bound 1 fun p => ?_
    have cap := input_count p
    change 0 + size (raw p) + 1 ≤ 1*((2*K+5)*(volume p+1)+1)
    rw [size_prod, size_tally, tally_length]
    change 0 + ((2*K+1)+p.input.count+1) + 1 ≤ _
    nlinarith
  exact (Space.BoundedTask.of_time steps).bound (2*K+6) (2*K+8)
    (time' := volume) (space' := volume)
    (fun p => by simp only [Nat.add_mul]; omega)
    (fun p => by have cap := input_count p; simp only [Nat.add_mul]; omega)

#print axioms cutoffTagRuns

/-- The cutoff prep time, direct leaf, tag residency and dispatcher. -/
def cutoffBudget (A B : ℕ) (p : Packet) : ℕ :=
  A*(volume p+1) + B*(volume p+1) + 4*(volume p+1) + 10

def dispatch (tag leaf grow : Cmd) : Cmd := tag.join (Space.decodeBit leaf grow)

/-- A large-width branch can use the existing recursion environment.
The direct branch executes on the original packet and issues no calls to
the large-width branch. -/
theorem cutoffBranches (K : ℕ) :
    ∃ (tag leaf : Cmd) (A B : ℕ), ∀ grow env p deck base t s h,
      Space.DeckCap base deck →
      (K < p.n → Space.BoundedFits env grow (pile 0 p.input deck) (pile 0 p.output deck)
        t (base+s) h) →
      Space.BoundedFits env (dispatch tag leaf grow) (pile 0 p.input deck) (pile 0 p.output deck)
        (cutoffBudget A B p + (if K < p.n then t else 0))
        (base + (cutoffBudget A B p + (if K < p.n then s else 0)))
        (cutoffBudget A B p + (if K < p.n then h else 0)) := by
  obtain ⟨tag,A,prepare⟩ := cutoffTagRuns K
  obtain ⟨leaf,B,direct⟩ := directPacketRuns K
  refine ⟨tag,leaf,A,B,?_⟩
  intro grow env p deck base t s h park recurse
  let V := volume p+1
  let a := A*V
  let b := B*V
  let localCost := cutoffBudget A B p
  let extraTime := if K < p.n then t else 0
  let extraSpace := if K < p.n then s else 0
  let extraDepth := if K < p.n then h else 0
  have fixed : localCost = a+b+4*V+10 := rfl
  have start := (prepare p env deck base park).mono le_rfl
    (show base+a ≤ base+(localCost+extraSpace) by omega) le_rfl
  have branch : Space.BoundedFits env (bif decide (K < p.n) then grow else leaf)
      (pile 0 p.input deck) (pile 0 p.output deck) (b+extraTime)
      (base+(localCost+extraSpace)) (localCost+extraDepth) := by
    by_cases wide : K < p.n
    · rw [decide_eq_true wide, Bool.cond_true]
      have ht : extraTime = t := by simp [extraTime, wide]
      have hs : extraSpace = s := by simp [extraSpace, wide]
      have hd : extraDepth = h := by simp [extraDepth, wide]
      exact (recurse wide).mono (by omega) (by omega) (by omega)
    · rw [decide_eq_false wide, Bool.cond_false]
      have run := direct ⟨p,Nat.le_of_not_gt wide⟩ env deck base park
      change Space.BoundedFits env leaf (pile 0 p.input deck) (pile 0 p.output deck) b (base+b) b at run
      exact run.mono (by omega) (by omega) (by omega)
  have fenced : Space.DeckCap (base+(localCost+extraSpace)) (pile 0 (tagged K p) deck) :=
    (park.pile 0 (tagged K p)).mono (by have fit : (tagged K p).count ≤ 4*V := tagged_count K p; omega)
  have taken := Space.BoundedFits.decodeBit branch fenced (show 1 ≤ localCost+extraDepth by omega)
  refine (start.join taken (show a+1 ≤ localCost+extraDepth by omega)).mono ?_ le_rfl le_rfl
  change a + (b+extraTime+8)+2 ≤ localCost+extraTime
  omega

#print axioms cutoffBranches

end

end OAI.Computability.NearSquareRoot.AdaptivePacketDirect
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
