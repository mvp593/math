/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Marked.Digits
set_option maxHeartbeats 4000000
section Src_Distinct67_MarkedPF_SoundEv
namespace Distinct67.MarkedPF
attribute [local irreducible] PM OV OZ
theorem mergeEv_cons_cons (x : Ev) (xs : List Ev) (y : Ev) (ys : List Ev) :
    mergeEv (x :: xs) (y :: ys) = cond (Nat.ble x.code y.code)
      (cond (Nat.beq x.code y.code) (Ev.comb x y :: mergeEv xs ys) (x :: mergeEv xs (y :: ys)))
      (y :: mergeEv (x :: xs) ys) := rfl
def EvFrom (xs ys : List Ev) (e : Ev) : Prop := e ∈ xs ∨ e ∈ ys ∨ ∃ x ∈ xs, ∃ y ∈ ys, e = Ev.comb x y
theorem EvFrom.lift {xs ys xs' ys' : List Ev} (hx : ∀ x ∈ xs, x ∈ xs') (hy : ∀ y ∈ ys, y ∈ ys') {e : Ev}
    (h : EvFrom xs ys e) : EvFrom xs' ys' e := by
  rcases h with h | h | ⟨x, hx', y, hy', rfl⟩
  · exact Or.inl (hx e h)
  · exact Or.inr (Or.inl (hy e h))
  · exact Or.inr (Or.inr ⟨x, hx x hx', y, hy y hy', rfl⟩)
theorem mergeEv_mem : ∀ (xs ys : List Ev), ∀ e ∈ mergeEv xs ys, EvFrom xs ys e
  | [], ys, e, h => Or.inr (Or.inl h)
  | x :: xs, ys, e, h => by
    induction ys generalizing e with
    | nil => exact Or.inl h
    | cons y ys ihy =>
      have sx : ∀ z ∈ xs, z ∈ x :: xs := fun z hz => List.mem_cons_of_mem _ hz
      have sy : ∀ z ∈ ys, z ∈ y :: ys := fun z hz => List.mem_cons_of_mem _ hz
      have rx : ∀ z ∈ x :: xs, z ∈ x :: xs := fun z hz => hz
      have ry : ∀ z ∈ y :: ys, z ∈ y :: ys := fun z hz => hz
      rw [mergeEv_cons_cons] at h
      cases hb : Nat.ble x.code y.code
      · rw [hb, cond_false] at h
        rcases List.mem_cons.mp h with rfl | h
        · exact Or.inr (Or.inl List.mem_cons_self)
        · exact (ihy e h).lift rx sy
      · rw [hb, cond_true] at h
        cases he : Nat.beq x.code y.code
        · rw [he, cond_false] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inl List.mem_cons_self
          · exact (mergeEv_mem xs (y :: ys) e h).lift sx ry
        · rw [he, cond_true] at h
          rcases List.mem_cons.mp h with rfl | h
          · exact Or.inr (Or.inr ⟨x, List.mem_cons_self, y, List.mem_cons_self, rfl⟩)
          · exact (mergeEv_mem xs ys e h).lift sx sy
theorem comb_code (e f : Ev) : (Ev.comb e f).code = e.code := rfl
theorem mergeEv_code_left : ∀ (xs ys : List Ev), ∀ x ∈ xs, ∃ e ∈ mergeEv xs ys, e.code = x.code
  | [], ys, x, h => by simp at h
  | x :: xs, ys, z, hz => by
    induction ys with
    | nil => exact ⟨z, hz, rfl⟩
    | cons y ys ihy =>
      rw [mergeEv_cons_cons]
      cases hb : Nat.ble x.code y.code
      · obtain ⟨e, he, hc⟩ := ihy
        exact ⟨e, List.mem_cons_of_mem _ he, hc⟩
      · cases he : Nat.beq x.code y.code
        · simp only [cond_false, cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨z, List.mem_cons_self, rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_code_left xs (y :: ys) z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
        · simp only [cond_true]
          rcases List.mem_cons.mp hz with rfl | hz
          · exact ⟨Ev.comb z y, List.mem_cons_self, rfl⟩
          · obtain ⟨e, he', hc⟩ := mergeEv_code_left xs ys z hz
            exact ⟨e, List.mem_cons_of_mem _ he', hc⟩
theorem alignOK_mem : ∀ (U : List Ev) (l : List Item), alignOK U l = true → ∀ x ∈ l, ∃ u ∈ U, u.code = x.1
  | [], l, h, x, hx => by
    have : l.isEmpty = true := h
    rw [List.isEmpty_iff] at this; subst this; simp at hx
  | u :: U, [], _, x, hx => by simp at hx
  | u :: U, y :: l, h, x, hx => by
    have e : alignOK (u :: U) (y :: l) = cond (Nat.beq y.1 u.code) (alignOK U l)
        (Nat.blt u.code y.1 && alignOK U (y :: l)) := rfl
    rw [e] at h
    cases hb : Nat.beq y.1 u.code
    · rw [hb, cond_false, Bool.and_eq_true] at h
      obtain ⟨v, hv, hc⟩ := alignOK_mem U (y :: l) h.2 x hx
      exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩
    · rw [hb, cond_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact ⟨u, List.mem_cons_self, (Nat.beq_eq.mp hb).symm⟩
      · obtain ⟨v, hv, hc⟩ := alignOK_mem U l h x hx
        exact ⟨v, List.mem_cons_of_mem _ hv, hc⟩
def BT.All {α : Type} (P : α → Prop) : BT α → Prop
  | .leaf a => P a
  | .node l r => BT.All P l ∧ BT.All P r
theorem pairUp_all {α : Type} (P : α → Prop) :
    ∀ (ls : List (BT α)) (o : Option (BT α)), (∀ t ∈ ls, BT.All P t) → (∀ t ∈ o, BT.All P t) →
      ∀ t ∈ (List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) ls) o, BT.All P t
  | [], none, _, _, t, ht => by simp at ht
  | [], some a, _, ho, t, ht => by
    have : t = a := by simpa using ht
    exact this ▸ ho a rfl
  | s :: ls, none, hl, _, t, ht =>
    pairUp_all P ls (some s) (fun t' h' => hl t' (List.mem_cons_of_mem _ h'))
      (fun t' h' => by cases h'; exact hl s List.mem_cons_self) t ht
  | s :: ls, some a, hl, ho, t, ht => by
    have ht' : t ∈ BT.node a s :: (List.rec (motive := fun _ => Option (BT α) → List (BT α))
        (fun o => Option.rec [] (fun a => [a]) o)
        (fun t _ ih o => Option.rec (ih (some t)) (fun a => BT.node a t :: ih none) o) ls) none := ht
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact ⟨ho a rfl, hl s List.mem_cons_self⟩
    · exact pairUp_all P ls none (fun t' h' => hl t' (List.mem_cons_of_mem _ h')) (by simp) t ht'
theorem mkBT_all {α : Type} (P : α → Prop) (d : ℕ) (dflt : α) (l : List α) (hl : ∀ a ∈ l, P a) (hd : P dflt) :
    BT.All P (mkBT d dflt l) := by
  unfold mkBT
  have h : ∀ k, ∀ t ∈ (Nat.rec (motive := fun _ => List (BT α))
      ((l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf) (fun _ ls => pairUp ls) k),
      BT.All P t := by
    intro k
    induction k with
    | zero =>
      intro t ht
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp ht
      rcases List.mem_append.mp ha with ha | ha
      · exact hl a ha
      · rw [List.eq_of_mem_replicate ha]; exact hd
    | succ k ih => exact pairUp_all P _ none ih (by simp)
  cases hh : (Nat.rec (motive := fun _ => List (BT α))
      ((l ++ List.replicate (Nat.sub (Nat.shiftLeft 1 d) l.length) dflt).map BT.leaf) (fun _ ls => pairUp ls) d) with
  | nil => exact hd
  | cons t ts => exact h d t (by rw [hh]; exact List.mem_cons_self)
theorem btGet_all {α : Type} (P : α → Prop) (dflt : α) (hd : P dflt) (i : ℕ) :
    ∀ (d : ℕ) (t : BT α), BT.All P t → P (btGet dflt t d i)
  | 0, .leaf a, h => h
  | 0, .node l r, _ => hd
  | k + 1, .leaf a, h => h
  | k + 1, .node l r, h => by
    show P (cond (Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0) (btGet dflt l k i) (btGet dflt r k i))
    cases Nat.beq (Nat.mod (Nat.shiftRight i k) 2) 0
    · exact btGet_all P dflt hd i k r h.2
    · exact btGet_all P dflt hd i k l h.1
theorem btGet_mkBT_mem {α : Type} (dflt : α) (l : List α) (d i : ℕ) :
    btGet dflt (mkBT d dflt l) d i ∈ l ∨ btGet dflt (mkBT d dflt l) d i = dflt :=
  btGet_all (fun a => a ∈ l ∨ a = dflt) dflt (Or.inr rfl) i d _
    (mkBT_all _ d dflt l (fun a h => Or.inl h) (Or.inr rfl))
def CPOf (cs : List Coord) (c : CPE) : Prop :=
  ∃ x ∈ cs, ∃ y ∈ cs, c.code = pc x.code y.code ∧ c.ma = x.m ∧ c.ea = x.e ∧ c.mb = y.m ∧ c.eb = y.e
theorem cpRow_mem (cs : List Coord) (x : Coord) (hx : x ∈ cs) : ∀ (ys : List Coord), (∀ y ∈ ys, y ∈ cs) →
    ∀ (ks : List (ℤ × ℤ × ℤ)) (os : List (ℤ × ℕ)) (tail : List CPE), (∀ c ∈ tail, CPOf cs c) →
      ∀ c ∈ cpRow x ks ys os tail, CPOf cs c
  | [], _, ks, os, tail, ht, c, hc => ht c hc
  | y :: ys, hy, ks, [], tail, ht, c, hc => ht c hc
  | y :: ys, hy, [], o :: os, tail, ht, c, hc => by
    have e : cpRow x [] (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, 0, 0, 0⟩ :: cpRow x [] ys os tail := rfl
    rw [e] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨x, hx, y, hy y List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
    · exact cpRow_mem cs x hx ys (fun y' h' => hy y' (List.mem_cons_of_mem _ h')) [] os tail ht c hc
  | y :: ys, hy, k :: ks, o :: os, tail, ht, c, hc => by
    have e : cpRow x (k :: ks) (y :: ys) (o :: os) tail =
      ⟨pc x.code y.code, x.m, x.e, y.m, y.e, o.1, o.2, k.1, k.2.1, k.2.2⟩ :: cpRow x ks ys os tail := rfl
    rw [e] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨x, hx, y, hy y List.mem_cons_self, rfl, rfl, rfl, rfl, rfl⟩
    · exact cpRow_mem cs x hx ys (fun y' h' => hy y' (List.mem_cons_of_mem _ h')) ks os tail ht c hc
theorem cpList_mem (cs : List Coord) : ∀ (ds : List Coord), (∀ d ∈ ds, d ∈ cs) → ∀ (ks : List (ℤ × ℤ × ℤ)),
    ∀ c ∈ cpList ds ks, CPOf cs c
  | [], _, ks, c, hc => by simp [cpList] at hc
  | x :: ys, h, ks, c, hc => by
    have e : cpList (x :: ys) ks = cpRow x ks (x :: ys) x.orow (cpList ys []) := rfl
    rw [e] at hc
    exact cpRow_mem cs x (h x List.mem_cons_self) (x :: ys) h ks x.orow _
      (cpList_mem cs ys (fun d hd => h d (List.mem_cons_of_mem _ hd)) []) c hc
def CoordFact (QO : ℕ) (c : Coord) : Prop :=
  0 ≤ (c.orow.headD (0, 0)).1 ∧
    (Int.toNat (c.orow.headD (0, 0)).1) * 2 ^ ((c.orow.headD (0, 0)).2 + 2 * c.e) ≤ c.m * c.m * QO ∧
    c.e ≤ 52 ∧ len16 c.code ≤ 20
theorem coordsOK_facts (QO : ℕ) : ∀ (cs : List Coord) (lo : ℕ),
    (List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
      (fun c _ ih lo => decide ((0 : Int) ≤ (c.orow.headD (0, 0)).1) &&
        Nat.ble (Nat.shiftLeft (Int.toNat (c.orow.headD (0, 0)).1) (Nat.add (c.orow.headD (0, 0)).2 (Nat.mul 2 c.e)))
          (Nat.mul (Nat.mul c.m c.m) QO) &&
        Nat.ble c.e 52 && Nat.ble (len16 c.code) 20 && Nat.ble lo c.code && ih (Nat.add c.code 1)) cs) lo = true →
      ∀ x ∈ cs, CoordFact QO x
  | [], _, _ => by simp
  | c :: cs, lo, h => by
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, -⟩, h5⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨h0, ?_, Nat.ble_eq.mp h2, Nat.ble_eq.mp h3⟩
      have := Nat.ble_eq.mp h1
      simp only [shl_eq, Nat.add_eq, Nat.mul_eq] at this; exact this
    · exact coordsOK_facts QO cs _ h5 x hx
theorem coordsOK_facts' {QO : ℕ} {cs : List Coord} (h : coordsOK QO cs = true) : ∀ x ∈ cs, CoordFact QO x :=
  coordsOK_facts QO cs 0 h
def NormFact (QO : ℕ) (ct : BT Coord) (n : NormE) : Prop :=
  n.e ≤ 52 ∧ len16 n.code ≤ 20 ∧
    (n.kind = 2 → 0 ≤ n.pn ∧ Int.toNat n.pn * 2 ^ (2 * n.e) ≤ n.m * n.m * n.qn) ∧
    (n.kind ≠ 2 → n.kind = 4 ∧ 2 * n.code = (btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).code + (btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).code ∧
      len16 (btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).code ≤ 20 ∧ len16 (btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).code ≤ 20 ∧
      (Int.toNat ((btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).orow.headD (0, 0)).1 *
        Int.toNat ((btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).orow.headD (0, 0)).1) *
        2 ^ (((btGet ⟨0, 1, 0, []⟩ ct 10 n.ia).orow.headD (0, 0)).2 +
          ((btGet ⟨0, 1, 0, []⟩ ct 10 n.ib).orow.headD (0, 0)).2 + 4 * n.e) ≤ n.m * n.m * (n.m * n.m) * (QO * QO))
theorem normsOK_facts (QO : ℕ) (ct : BT Coord) : ∀ ns : List NormE, normsOK QO ct ns = true →
    ∀ n ∈ ns, NormFact QO ct n
  | [], _ => by simp
  | n :: ns, h => by
    have e : normsOK QO ct (n :: ns) = (Nat.ble n.e 52 && Nat.ble (len16 n.code) 20 &&
      cond (Nat.beq n.kind 2)
        (decide ((0 : Int) ≤ n.pn) && Nat.ble (Nat.mul (Int.toNat n.pn) (Nat.shiftLeft 1 (Nat.mul 2 n.e)))
          (Nat.mul (Nat.mul n.m n.m) n.qn))
        (let a := btGet ⟨0, 1, 0, []⟩ ct 10 n.ia
         let b := btGet ⟨0, 1, 0, []⟩ ct 10 n.ib
         Nat.beq n.kind 4 && Nat.beq (Nat.mul 2 n.code) (Nat.add a.code b.code) &&
         Nat.ble (len16 a.code) 20 && Nat.ble (len16 b.code) 20 &&
         Nat.ble (Nat.shiftLeft (Nat.mul (Int.toNat (a.orow.headD (0, 0)).1) (Int.toNat (b.orow.headD (0, 0)).1))
             (Nat.add (Nat.add (a.orow.headD (0, 0)).2 (b.orow.headD (0, 0)).2) (Nat.mul 4 n.e)))
           (Nat.mul (Nat.mul (Nat.mul n.m n.m) (Nat.mul n.m n.m)) (Nat.mul QO QO))) && normsOK QO ct ns) := rfl
    rw [e, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · refine ⟨Nat.ble_eq.mp h1, Nat.ble_eq.mp h2, fun hk => ?_, fun hk => ?_⟩
      · rw [show Nat.beq x.kind 2 = true from Nat.beq_eq.mpr hk, cond_true, Bool.and_eq_true,
          decide_eq_true_eq] at h3
        refine ⟨h3.1, ?_⟩
        have := Nat.ble_eq.mp h3.2
        simp only [shiftLeft_one, Nat.mul_eq] at this; exact this
      · rw [show Nat.beq x.kind 2 = false from by
          rcases h' : Nat.beq x.kind 2 with _ | _
          · rfl
          · exact absurd (Nat.beq_eq.mp h') hk, cond_false] at h3
        simp only [Bool.and_eq_true] at h3
        obtain ⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩ := h3
        refine ⟨Nat.beq_eq.mp g1, ?_, Nat.ble_eq.mp g3, Nat.ble_eq.mp g4, ?_⟩
        · have := Nat.beq_eq.mp g2; rwa [Nat.mul_eq, Nat.add_eq] at this
        · have := Nat.ble_eq.mp g5
          simp only [shl_eq, Nat.add_eq, Nat.mul_eq] at this; exact this
    · exact normsOK_facts QO ct ns h4 x hx
def TS (u : List UTerm) : Prop := ∀ t ∈ u, Small 15 t.A ∧ Small 15 t.C
theorem PSmall.mono {d d' n : ℕ} (h : PSmall d n) (hd : d ≤ d') : PSmall d' n := by
  obtain ⟨a, c, ha, hc, rfl⟩ := h
  exact ⟨a, c, ha.mono hd, hc.mono hd, rfl⟩
theorem tcode_small {a b : UTerm} (ha : Small 15 a.A ∧ Small 15 a.C) (hb : Small 15 b.A ∧ Small 15 b.C) :
    PSmall 45 (tcode a b) :=
  ⟨_, _, ((kd_add ha.1 hb.2 (by norm_num)).2).mono (by norm_num),
    ((kd_add ha.2 hb.1 (by norm_num)).2).mono (by norm_num), rfl⟩
theorem momItems_codes {mk t : ℕ} {uX uY : List UTerm} (hX : TS uX) (hY : TS uY) {tail : List Item}
    (ht : ∀ x ∈ tail, PSmall 45 x.1) : ∀ x ∈ momItems mk t uX uY tail, PSmall 45 x.1 := by
  have hi : ∀ a ∈ uX, ∀ b ∈ uY, PSmall 45 (itm mk t a b).1 := fun a ha b hb => tcode_small (hX a ha) (hY b hb)
  rcases uX with _ | ⟨a, _ | ⟨a2, ux⟩⟩
  · exact ht
  · rcases uY with _ | ⟨b, _ | ⟨b2, uy⟩⟩
    · exact ht
    · intro x hx
      have hx' : x ∈ itm mk t a b :: tail := hx
      rcases List.mem_cons.mp hx' with rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact ht x hx'
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a b2 :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a List.mem_cons_self b2 (by simp)
      · exact ht x hx'
  · rcases uY with _ | ⟨b, _ | ⟨b2, uy⟩⟩
    · exact ht
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a2 b :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a2 (by simp) b List.mem_cons_self
      · exact ht x hx'
    · intro x hx
      have hx' : x ∈ itm mk t a b :: itm mk t a b2 :: itm mk t a2 b :: itm mk t a2 b2 :: tail := hx
      simp only [List.mem_cons] at hx'
      rcases hx' with rfl | rfl | rfl | rfl | hx'
      · exact hi a List.mem_cons_self b List.mem_cons_self
      · exact hi a List.mem_cons_self b2 (by simp)
      · exact hi a2 (by simp) b List.mem_cons_self
      · exact hi a2 (by simp) b2 (by simp)
      · exact ht x hx'
theorem momRest_codes (bc : BConst) (mk2 : ℕ) (u : List UTerm) (hu : TS u) (r : PRow) :
    ∀ (Ys : List PGroup), (∀ Y ∈ Ys, TS Y.u) → ∀ (tail : List Item), (∀ x ∈ tail, PSmall 45 x.1) →
      ∀ x ∈ momRest bc mk2 u r Ys tail, PSmall 45 x.1
  | [], _, tail, ht => ht
  | Y :: Ys, hY, tail, ht => by
    have ih := momRest_codes bc mk2 u hu r Ys (fun Y' h' => hY Y' (List.mem_cons_of_mem _ h')) tail ht
    have hY0 := hY Y List.mem_cons_self
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momRest bc mk2 u r Ys tail)
      (fun s _ ih2 => momItems mk2 (zoff bc r.A r.dsO s.B s.dsO) u Y.u ih2) Y.rows), PSmall 45 x.1
    induction Y.rows with
    | nil => exact ih
    | cons s rows ih2 => exact momItems_codes hu hY0 ih2
theorem momGroups_codes (bc : BConst) (k : ℕ) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ momGroups bc k Xs, PSmall 45 x.1
  | [], _ => by simp [momGroups]
  | X :: Ys, hX => by
    have ih := momGroups_codes bc k Ys (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    have hYs : ∀ Y ∈ Ys, TS Y.u := fun Y h => hX Y (List.mem_cons_of_mem _ h)
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momGroups bc k Ys)
      (fun r _ ih2 => momItems k (zoff bc r.A r.dsO r.B r.dsO) X.u X.u (momRest bc (Nat.mul 2 k) X.u r Ys ih2))
      X.rows), PSmall 45 x.1
    induction X.rows with
    | nil => exact ih
    | cons r rows ih2 => exact momItems_codes hX0 hX0 (momRest_codes bc _ X.u hX0 r Ys hYs _ ih2)
theorem momCross_codes (bc : BConst) (k : ℕ) (Ys : List PGroup) (hYs : ∀ Y ∈ Ys, TS Y.u) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ momCross bc k Xs Ys, PSmall 45 x.1
  | [], _ => by simp [momCross]
  | X :: Xs, hX => by
    have ih := momCross_codes bc k Ys hYs Xs (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    show ∀ x ∈ (List.rec (motive := fun _ => List Item) (momCross bc k Xs Ys)
      (fun r _ ih2 => momRest bc (Nat.mul 2 k) X.u r Ys ih2) X.rows), PSmall 45 x.1
    induction X.rows with
    | nil => exact ih
    | cons r rows ih2 => exact momRest_codes bc _ X.u hX0 r Ys hYs _ ih2
theorem prepGroups_u (bc : BConst) (PW : List (List ℕ)) : ∀ (gs : List Group), (∀ g ∈ gs, TS g.u) →
    ∀ X ∈ prepGroups bc PW gs, TS X.u
  | [], _, X, h => by simp [prepGroups] at h
  | g :: gs, hg, X, h => by
    have h' : X ∈ (⟨g.lo, g.u, prepRows bc g.rows (PW.drop g.lo)⟩ : PGroup) :: prepGroups bc PW gs := h
    rcases List.mem_cons.mp h' with rfl | h'
    · exact hg g List.mem_cons_self
    · exact prepGroups_u bc PW gs (fun g' hg' => hg g' (List.mem_cons_of_mem _ hg')) X h'
theorem momOut_codes (blk : Block) (hg : ∀ g ∈ blk.groups ++ blk.rest, TS g.u) : ∀ x ∈ momOut blk, PSmall 45 x.1 := by
  have hC := prepGroups_u (bconst blk.n) [[0]] blk.groups (fun g h => hg g (List.mem_append_left _ h))
  have hR := prepGroups_u (bconst blk.n) [[0]] blk.rest (fun g h => hg g (List.mem_append_right _ h))
  intro x hx
  unfold momOut at hx
  refine merge_codes _ _ _ (momGroups_codes _ _ _ hC)
    (msort_codes _ _ fun y hy => ?_) x (dropZero_sub _ x hx)
  rcases List.mem_append.mp hy with hy | hy
  · exact momCross_codes _ _ _ hR _ hC y hy
  · exact momGroups_codes _ _ _ hR y hy
theorem small_pow (G : ℕ) (hG : G < 28) : Small 1 (257 ^ G) := by
  have e : enc (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) = 257 ^ G := by
    unfold enc
    rw [Finset.sum_eq_single (⟨G, hG⟩ : Fin 28)]
    · simp
    · intro i _ hi; rw [Finsupp.single_apply, if_neg (fun h => hi h.symm)]; simp
    · simp
  have hK : ∀ i, (Finsupp.single (⟨G, hG⟩ : Fin 28) 1) i < 257 := fun i => by
    rw [Finsupp.single_apply]; split_ifs <;> norm_num
  rw [← e]
  refine ⟨enc_lt _ hK, fun i => ?_⟩
  rw [kd_enc _ hK, Finsupp.single_apply]; split_ifs <;> norm_num
theorem uA_small {u : List UTerm} (hu : TS u) : Small 15 (uA u) := by
  rcases u with _ | ⟨t, u⟩
  · exact small_zero _
  · exact (hu t List.mem_cons_self).1
theorem uC_small {u : List UTerm} (hu : TS u) : Small 15 (uC u) := by
  rcases u with _ | ⟨t, u⟩
  · exact small_zero _
  · exact (hu t List.mem_cons_self).2
theorem locSlots_small (Gs : List ℕ) (hG : ∀ G ∈ Gs, G < 28) : ∀ g ∈ locSlots Gs, Small 1 g.1 ∧ Small 1 g.2 := by
  intro g hg
  unfold locSlots at hg
  rcases List.mem_cons.mp hg with rfl | hg
  · exact ⟨small_zero _, small_zero _⟩
  rcases List.mem_append.mp hg with hg | hg
  · obtain ⟨G, hG', rfl⟩ := List.mem_map.mp hg
    exact ⟨small_pow G (hG G hG'), small_zero _⟩
  · obtain ⟨G, hG', rfl⟩ := List.mem_map.mp hg
    exact ⟨small_zero _, small_pow G (hG G hG')⟩
theorem mem_cond {b : Bool} {l1 l2 : List Item} {x : Item} (h : x ∈ cond b l1 l2) : x ∈ l1 ∨ x ∈ l2 := by
  cases b
  · exact Or.inr h
  · exact Or.inl h
theorem locItems_codes (mk HA HC : ℕ) (acc : Acc) (tail : List Item) :
    ∀ (slots : List (ℕ × ℕ)) (a p : ℕ), ∀ x ∈ (List.rec (motive := fun _ => Nat → Nat → List Item) (fun _ _ => tail)
      (fun g _ ih a p =>
        let v := Nat.sub (Nat.add (Nat.mod a (Nat.shiftLeft 1 w2loc))
            (Nat.add (Nat.mul (Nat.mul OZ (Nat.shiftLeft 1 wB)) acc.c) OV))
          (Nat.add (Nat.mul (Nat.shiftLeft 1 wB) acc.s) (Nat.mul OZ (Nat.mod p (Nat.shiftLeft 1 w2loc))))
        cond (Nat.beq v OV) (ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))
          ((pc (Nat.add g.1 HA) (Nat.add g.2 HC), Nat.sub (Nat.mul mk v) (Nat.mul (Nat.sub mk 1) OV)) ::
            ih (Nat.shiftRight a w2loc) (Nat.shiftRight p w2loc))) slots) a p,
      x ∈ tail ∨ ∃ g ∈ slots, x.1 = pc (g.1 + HA) (g.2 + HC)
  | [], a, p, x, hx => Or.inl hx
  | g :: slots, a, p, x, hx => by
    have ih := locItems_codes mk HA HC acc tail slots
    rcases mem_cond hx with hx | hx
    · rcases ih _ _ x hx with h | ⟨g', hg', h⟩
      · exact Or.inl h
      · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h⟩
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr ⟨g, List.mem_cons_self, rfl⟩
      · rcases ih _ _ x hx with h | ⟨g', hg', h⟩
        · exact Or.inl h
        · exact Or.inr ⟨g', List.mem_cons_of_mem _ hg', h⟩
theorem locItems_small {mk HA HC : ℕ} {acc : Acc} {slots : List (ℕ × ℕ)} {tail : List Item}
    (hs : ∀ g ∈ slots, Small 1 g.1 ∧ Small 1 g.2) (hA : Small 30 HA) (hC : Small 30 HC)
    (ht : ∀ x ∈ tail, PSmall 45 x.1) : ∀ x ∈ locItems mk HA HC acc slots tail, PSmall 45 x.1 := by
  intro x hx
  rcases locItems_codes mk HA HC acc tail slots acc.a acc.p x hx with h | ⟨g, hg, h⟩
  · exact ht x h
  · rw [h]
    exact ⟨_, _, ((kd_add (hs g hg).1 hA (by norm_num)).2).mono (by norm_num),
      ((kd_add (hs g hg).2 hC (by norm_num)).2).mono (by norm_num), rfl⟩
theorem locGroups_codes (bc : BConst) (k : ℕ) (slots : List (ℕ × ℕ)) (hs : ∀ g ∈ slots, Small 1 g.1 ∧ Small 1 g.2) :
    ∀ (Xs : List PGroup), (∀ X ∈ Xs, TS X.u) → ∀ x ∈ locGroups bc k slots Xs, PSmall 45 x.1
  | [], _ => by simp [locGroups]
  | X :: Ys, hX => by
    have ih := locGroups_codes bc k slots hs Ys (fun Y h => hX Y (List.mem_cons_of_mem _ h))
    have hX0 := hX X List.mem_cons_self
    have hYs : ∀ Y ∈ Ys, TS Y.u := fun Y h => hX Y (List.mem_cons_of_mem _ h)
    have hin : ∀ (Zs : List PGroup), (∀ Y ∈ Zs, TS Y.u) → ∀ x ∈ (List.rec (motive := fun _ => List Item)
        (locGroups bc k slots Ys) (fun Y _ ih2 => locItems (Nat.mul 2 k) (Nat.add (uA X.u) (uC Y.u))
          (Nat.add (uC X.u) (uA Y.u)) (accXY bc X Y) slots ih2) Zs), PSmall 45 x.1 := by
      intro Zs
      induction Zs with
      | nil => intro _; exact ih
      | cons Y Zs ih2 =>
        intro hZ
        have hY := hZ Y List.mem_cons_self
        exact locItems_small hs ((kd_add (uA_small hX0) (uC_small hY) (by norm_num)).2)
          ((kd_add (uC_small hX0) (uA_small hY) (by norm_num)).2)
          (ih2 fun Y' h' => hZ Y' (List.mem_cons_of_mem _ h'))
    exact locItems_small hs ((kd_add (uA_small hX0) (uC_small hX0) (by norm_num)).2)
      ((kd_add (uC_small hX0) (uA_small hX0) (by norm_num)).2) (hin Ys hYs)
theorem locOut_codes (DL : ℕ) (wid : List ℕ) (Lint : List (List (List ℤ))) (Gs : List ℕ) (blk : Block)
    (hG : ∀ G ∈ Gs, G < 28) (hg : ∀ g ∈ blk.groups, TS g.u) : ∀ x ∈ locOut DL wid Lint Gs blk, PSmall 45 x.1 :=
  msort_codes _ _ (locGroups_codes _ _ _ (locSlots_small Gs hG) _
    (prepGroups_u _ _ blk.groups hg))
theorem blockOut_codes (ce : Cert) (blk : Block) (hG : ∀ G ∈ ce.Gs, G < 28)
    (hg : ∀ g ∈ blk.groups ++ blk.rest, TS g.u) : ∀ x ∈ blockOut ce blk, PSmall 45 x.1 := by
  unfold blockOut
  cases blk.kind
  · exact momOut_codes blk hg
  · exact locOut_codes _ _ _ _ blk hG fun g h => hg g (List.mem_append_left _ h)
end Distinct67.MarkedPF
end Src_Distinct67_MarkedPF_SoundEv
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
