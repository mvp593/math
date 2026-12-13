/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshVisitSplice

namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space PhysicalWalshNode
open WalshGeneratedPhysical LevelRecursion

/-- One dispatch position. Width, axis, role and spectator geometry all vary. -/
structure Site where
  k : ℕ
  s : Shape
  hl : 0 < s.level
  hd : W k ^ s.level ∣ s.pref
  visit : CoreVisit k

namespace Site
variable (p : Site) {X : Type}
noncomputable section
abbrev G := groups (W p.k) p.s
abbrev R := inner (A p.k) p.s
abbrev D := W p.k * p.R
abbrev offset := p.visit.2.2.val * p.R
abbrev M := count (A p.k) p.s
abbrev N := count (A p.k) (visitShape p.s p.visit)
abbrev emb := childLaneEmb p.s p.hl p.hd p.visit.2.1 p.visit.2.2

theorem parent_size : p.M = p.G * p.D := by
  unfold M count D G R; rw [← Nat.mul_assoc, groups_mul p.hl p.hd]
theorem child_size : p.N = p.G * p.R := child_count p.s p.visit.2.1 p.hl
theorem offset_le : p.offset + p.R ≤ p.D := by
  unfold offset D; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ p.visit.2.2.isLt

private def idx {a b n : ℕ} (h : n = a*b) (i : Fin a) (j : Fin b) : Fin n :=
  ⟨i.val*b+j.val, by
    rw [h]
    exact (Nat.add_lt_add_left j.isLt _).trans_le
      (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt)⟩

private theorem regroup {a b n : ℕ} (h : n = a*b) (x : Fin n → X) :
    ((List.finRange a).map (fun i => List.ofFn fun j => x (idx h i j))).flatten = List.ofFn x := by
  rw [← List.ofFn_eq_map, List.ofFn_congr h x, List.ofFn_mul]; rfl

def row (x : Fin p.M → X) (g : Fin p.G) := List.ofFn fun j => x (idx p.parent_size g j)
def pre (x : Fin p.M → X) (g : Fin p.G) := (p.row x g).take p.offset
def post (x : Fin p.M → X) (g : Fin p.G) := (p.row x g).drop (p.offset+p.R)
def block (x : Fin p.M → X) (g : Fin p.G) :=
  List.ofFn fun j => x (p.emb (idx p.child_size g j))

theorem block_val (g : Fin p.G) (j : Fin p.R) :
    (p.emb (idx p.child_size g j)).val = g.val*p.D + (p.offset+j.val) := by
  rw [emb,IdealDecomp.childLaneEmb_val]
  have hr : 0 < p.R := Nat.mul_pos (Nat.two_pow_pos _) p.s.suff_pos
  change ((g.val*p.R+j.val)/p.R*W p.k + p.visit.2.2.val)*p.R + (g.val*p.R+j.val)%p.R = _
  rw [Nat.mul_comm g.val p.R, Nat.add_comm (p.R*g.val), Nat.add_mul_div_left _ _ hr,
    Nat.div_eq_of_lt j.isLt,Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]
  unfold D offset; ring

theorem split_row (x : Fin p.M → X) (g : Fin p.G) :
    p.pre x g ++ (p.block x g ++ p.post x g) = p.row x g := by
  have he : p.block x g = ((p.row x g).drop p.offset).take p.R := by
    apply List.ext_getElem
    · simp only [block,row,List.length_ofFn,List.length_take,List.length_drop]
      have := p.offset_le; omega
    · intro i hi hj
      simp only [block,row,List.getElem_ofFn,List.getElem_take,List.getElem_drop]
      apply congrArg x; apply Fin.ext; rw [block_val]; rfl
  unfold pre post; rw [he,← List.drop_drop,List.take_append_drop,List.take_append_drop]

theorem flat_eq (x : Fin p.M → X) :
    flat (List.finRange p.G) (p.pre x) (p.block x) (p.post x) = List.ofFn x := by
  simp only [flat,p.split_row]; exact regroup p.parent_size x

theorem live_eq (x : Fin p.M → X) :
    ((List.finRange p.G).map (p.block x)).flatten = List.ofFn (x ∘ p.emb) :=
  regroup p.child_size (x ∘ p.emb)

def saved (x : Fin p.M → X) := park (List.finRange p.G) (p.pre x) (p.post x) p.R

def controls := (tally p.G, cut p.offset p.R (p.D-(p.offset+p.R)))

def volume [Codec X] (x : Fin p.M → X) := size (List.ofFn x) + (p.G+1)*(size p.controls.2+1)

/-- One uniform extraction command sending the actual child embedding's row. -/
theorem extract_bank [Codec X] {I : Type} (q : I → Site) (x : (i : I) → Fin (q i).M → X) :
    BoundedTask (fun i => (q i).volume (x i)) (fun i => (q i).volume (x i))
      (fun i => send ((q i).controls, List.ofFn (x i)))
      (fun i => send ((q i).saved (x i), List.ofFn (x i ∘ (q i).emb))) := by
  have h := extract (fun i => List.finRange (q i).G) (fun i => (q i).pre (x i))
    (fun i => (q i).block (x i)) (fun i => (q i).post (x i))
    (fun i => (q i).offset) (fun i => (q i).R) (fun i => (q i).D-((q i).offset+(q i).R))
    (fun i g => by simp only [pre,row,List.length_take,List.length_ofFn]; have := (q i).offset_le; omega)
    (fun _ _ => List.length_ofFn) (fun _ _ => by simp only [post,row,List.length_drop,List.length_ofFn])
  simpa only [List.length_finRange,flat_eq,live_eq,volume,controls,saved] using h

/-- Install the returned row; only the unselected portion of the bank is needed. -/
theorem install_bank [Codec X] {I : Type} (q : I → Site) (x : (i : I) → Fin (q i).M → X) :
    let input i := ((q i).saved (x i), List.ofFn (x i ∘ (q i).emb))
    BoundedTask (fun i => size (input i)) (fun i => 2 * size (input i))
      (fun i => send (input i)) (fun i => send (List.ofFn (x i))) := by
  intro input
  have h := install (fun i => List.finRange (q i).G) (fun i => (q i).pre (x i))
    (fun i => (q i).block (x i)) (fun i => (q i).post (x i)) (fun i => (q i).R)
    (fun _ _ => List.length_ofFn)
  simpa only [flat_eq,live_eq,input,saved] using h

private theorem outside (g : Fin p.G) (j : Fin p.D)
    (h : j.val < p.offset ∨ p.offset+p.R ≤ j.val) :
    ¬ ∃ a, p.emb a = idx p.parent_size g j := by
  rintro ⟨a,ha⟩
  let t := a.cast p.child_size
  have hidx : idx p.child_size t.divNat t.modNat = a := by
    apply Fin.ext
    change t.val / p.R * p.R + t.val % p.R = t.val
    rw [Nat.mul_comm,Nat.div_add_mod]
  rw [← hidx] at ha
  have eq := (p.block_val t.divNat t.modNat).symm.trans (congrArg Fin.val ha)
  change _ = g.val*p.D + j.val at eq
  have lt : p.offset+t.modNat.val < p.D := by have := p.offset_le; have := t.modNat.isLt; omega
  have hD : 0 < p.D := Nat.zero_lt_of_lt j.isLt
  have rem := congrArg (fun n => n % p.D) eq
  simp only [Nat.mul_comm _ p.D, Nat.add_comm (p.D * _), Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt lt, Nat.mod_eq_of_lt j.isLt] at rem
  have := t.modNat.isLt; omega

theorem saved_eq (x y : Fin p.M → X) (hoff : ∀ n, (¬ ∃ a, p.emb a = n) → y n = x n) :
    p.saved y = p.saved x := by
  unfold saved park
  apply List.map_congr_left
  intro g _
  have hpre : p.pre y g = p.pre x g := by
    apply List.ext_getElem
    · simp [pre,row]
    · intro i hi hj
      simp only [pre,row,List.getElem_take,List.getElem_ofFn]
      exact hoff _ (p.outside g _ (Or.inl (by simp only [pre,row,List.length_take,List.length_ofFn] at hi; exact (lt_min_iff.mp hi).1)))
  have hpost : p.post y g = p.post x g := by
    apply List.ext_getElem
    · simp [post,row]
    · intro i hi hj
      simp only [post,row,List.getElem_drop,List.getElem_ofFn]
      exact hoff _ (p.outside g _ (Or.inr (Nat.le_add_right _ _)))
  rw [hpre,hpost]

open FixedPoint

/-- Consume the child's actual rounded reply together with the *original*
parked blocks. No access to the parent output or the old live row is required. -/
theorem return_records {I : Type} (q : I → Site)
    (x : (i : I) → Fin (q i).M → Record (q i).k)
    (plan : (i : I) → ℕ → Fin (q i).N → WalshArrayEntry (Fin (q i).N)) (len : I → ℕ) :
    let arg i := ((q i).saved (Dusk.mark ∘ x i),
      List.ofFn (Dusk.mark ∘ walshArrayRecords (plan i) (x i ∘ (q i).emb) (len i)))
    BoundedTask (fun i => size (arg i)) (fun i => 2 * size (arg i)) (fun i => send (arg i))
      (fun i => send (List.ofFn (Dusk.mark ∘
        walshArrayRecords (walshLanePlan (q i).emb (plan i)) (x i) (len i)))) := by
  intro arg
  let y i := walshArrayRecords (walshLanePlan (q i).emb (plan i)) (x i) (len i)
  have he (i) : ((q i).saved (Dusk.mark ∘ y i), List.ofFn ((Dusk.mark ∘ y i) ∘ (q i).emb)) = arg i := by
    obtain ⟨hin,hout⟩ := laneRecords_reproved (q i).emb (plan i) (len i) (x i)
    apply Prod.ext
    · exact (q i).saved_eq _ _ (fun n hn => congrArg Dusk.mark (hout n hn))
    · exact congrArg List.ofFn (congrArg (fun f => Dusk.mark ∘ f) hin)
  exact (install_bank q (fun i => Dusk.mark ∘ y i)).conform (fun i => congrArg size (he i))
    (fun i => congrArg (fun a => 2 * size a) (he i)) (fun i => congrArg send (he i)) (fun _ => rfl)

#print axioms return_records
#print axioms saved_eq
#print axioms extract_bank
#print axioms install_bank
end
end Site
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
