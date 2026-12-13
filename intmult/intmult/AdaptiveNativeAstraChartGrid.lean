/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraChartPanel
import OAI.Computability.IntegerMultiplication.Code.Chunk
import OAI.Computability.IntegerMultiplication.Code.Automata
import OAI.Computability.IntegerMultiplication.Match

/-! Bit-exact crossing of the native buffer/packet boundary.  A word is
escaped as `1b` per bit, zero-filled on the right, and unpacked by a
finite-state scan. This preserves the *literal* `born` words (even `[]`),
not only their values after reduction. -/
namespace AdaptiveTape.NativeAstraChart
open OAI.Computability.IntegerMultiplication Code Bits
noncomputable section
set_option maxHeartbeats 1200000

abbrev TapeBuffer := List (List Word)

def escaped (x : Word) : Word := (x.map fun b => [true,b]).flatten

def padOne (p : Tally × Word) : Word := resize (p.1,escaped p.2)

def receive (b seen : Bool) : Bool × Word := if seen then (false,[b]) else (b,[])
def readOne (x : Word) : Word := (machine receive (x,false)).1

theorem padOne_easy : Easy padOne := by
  have e : Easy escaped := ((Easy.finite (fun b : Bool => [true,b])).mapping).compose Easy.flatten
  exact easy_resize (Easy.fst.pair (Easy.snd.compose e))

theorem readOne_easy : Easy readOne := (Easy.machine (step := receive)
  (Easy.identity.pair (Easy.const false))).fstCompose

theorem escaped_length (x : Word) : (escaped x).length = 2*x.length := by
  induction x with
  | nil => rfl
  | cons b x ih =>
    change (true :: b :: escaped x).length = _
    simp only [List.length_cons,ih]; omega

private theorem escaped_round (x : Word) (k : ℕ) :
    machine receive (escaped x ++ List.replicate k false,false) = (x,false) := by
  induction x with
  | nil =>
    change machine receive (List.replicate k false,false) = _
    induction k with
    | zero => rfl
    | succ k ih => rw [List.replicate_succ,machine_cons]; simp [receive,ih]
  | cons b x ih =>
    change machine receive (true :: b :: (escaped x ++ _),false) = _
    simp [machine_cons,receive,ih]

theorem padOne_read {x : Word} {d : ℕ} (hx : x.length ≤ d) :
    readOne (padOne (tally (2*d),x)) = x := by
  have h : (escaped x).length ≤ 2*d := by rw [escaped_length]; omega
  change (machine receive (sized (2*d) (escaped x),false)).1 = _
  rw [sized_eq,List.take_append,List.take_of_length_le h,List.take_replicate,escaped_round]

/-- `(counts, caps, buffer)` where counts are the old record markers and
caps one fixed escaped-width tally per element. No local scan reads a
prefix whose length depends on its ordinal. -/
def rowPack (z : List Tally × List Tally × TapeBuffer) : Rows :=
  let xs := lock padOne [] [] (z.2.1,z.2.2.flatten)
  ((Piecework.segment z.1 xs).1.map List.flatten)

def rowUnpack (z : List Tally × Rows) : TapeBuffer :=
  ((Piecework.segment z.1 z.2.flatten).1.map fun w => [readOne w])

theorem rowPack_easy : Easy rowPack := by
  have p : Easy (fun z : List Tally × List Tally × TapeBuffer =>
      lock padOne [] [] (z.2.1,z.2.2.flatten)) := ((Easy.snd.compose Easy.fst).pair
    ((Easy.snd.compose Easy.snd).compose Easy.flatten)).compose
      (easy_lock _ padOne_easy [] [])
  exact (Piecework.easySegment Easy.fst p).fstCompose.compose Easy.flatten.mapping

theorem rowUnpack_easy : Easy rowUnpack := by
  have h : Easy (fun x => [readOne x]) :=
    (readOne_easy.pair (Easy.const [])).compose Easy.cons
  exact (Piecework.easySegment Easy.fst (Easy.snd.compose Easy.flatten)).fstCompose.compose h.mapping

variable {m b d : ℕ}

def atRow (x : Fin (m*b) → Word) (i : Fin m) : List Word :=
  List.ofFn fun k : Fin b => x (finProdFinEquiv (i,k))

def serialize {n : ℕ} (x : Fin n → Word) : TapeBuffer := List.ofFn fun k => [x k]

theorem flatten_atRow (x : Fin (m*b) → Word) :
    (List.ofFn (atRow x)).flatten = List.ofFn x := by
  rw [List.ofFn_mul x]
  congr 1; apply congrArg List.ofFn; funext i
  apply congrArg List.ofFn; funext k; apply congrArg x; apply Fin.ext
  simp [finProdFinEquiv]; ring

theorem flatten_serialize {n : ℕ} (x : Fin n → Word) : (serialize x).flatten = List.ofFn x := by
  have h (l : List Word) : (l.map fun w => [w]).flatten = l := by
    induction l with
    | nil => rfl
    | cons a t ih => simp [ih]
  simpa only [List.map_ofFn,serialize,Function.comp_def] using h (List.ofFn x)

def caps (n d : ℕ) := List.replicate n (tally (2*d))
def toWord (d : ℕ) (x : Word) : Word := padOne (tally (2*d),x)

theorem toWord_length (x : Word) : (toWord d x).length = 2*d := sized_length _ _

private theorem capPair (xs : List Word) :
    lock padOne [] [] (caps xs.length d, xs) = xs.map (toWord d) := by
  have hh := fair (fun _ : Word => tally (2*d)) id xs ([] : Tally) ([] : Word)
  simp only [List.map_const',List.map_id,id_eq] at hh
  rw [lock,caps,hh,List.map_map]; rfl

/-- A complete row is one operand word of the child packet. -/
def packRow (d : ℕ) (x : Fin (m*b) → Word) (i : Fin m) : Word :=
  (atRow (toWord d ∘ x) i).flatten

theorem packRow_length (x : Fin (m*b) → Word) (i : Fin m) :
    (packRow d x i).length = b*(2*d) := by
  have h (xs : List Word) (hl : ∀ w ∈ xs, w.length = 2*d) : xs.flatten.length = xs.length*(2*d) := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      rw [List.flatten_cons,List.length_append,hl a List.mem_cons_self,
        ih (fun w hw => hl _ (List.mem_cons_of_mem _ hw)),List.length_cons]; ring
  rw [packRow,h]; simp [atRow]
  intro w hw; simp only [atRow,List.mem_ofFn] at hw
  obtain ⟨k,rfl⟩ := hw; exact toWord_length _

theorem rowPack_encode (x : Fin (m*b) → Word) :
    rowPack (List.replicate m (tally b),caps (m*b) d,serialize x) = List.ofFn (packRow d x) := by
  have hh := capPair (d := d) (List.ofFn x)
  rw [List.length_ofFn,List.map_ofFn] at hh
  have hs := Piecework.prescribed (List.ofFn (atRow (toWord d ∘ x)))
  rw [flatten_atRow] at hs
  have hlen : (List.ofFn (atRow (toWord d ∘ x))).map (tally ∘ List.length) =
      List.replicate m (tally b) := by
    simp [List.map_ofFn,Function.comp_def,atRow,List.ofFn_const]
  rw [hlen] at hs
  unfold rowPack
  simp only [flatten_serialize,hh,hs,List.map_ofFn]
  rfl

theorem rowUnpack_decode (x : Fin (m*b) → Word) (hx : ∀ k, (x k).length ≤ d) :
    rowUnpack (caps (m*b) d,List.ofFn (packRow d x)) = serialize x := by
  have hflat : (List.ofFn (packRow d x)).flatten = (List.ofFn (toWord d ∘ x)).flatten := by
    let xs := List.ofFn (atRow (toWord d ∘ x))
    have hf : ∀ ys : List (List Word), (ys.map List.flatten).flatten = ys.flatten.flatten := by
      intro ys; induction ys with
      | nil => rfl
      | cons a ys ih => simp [ih]
    have h := hf xs
    unfold xs at h; rw [List.map_ofFn,flatten_atRow] at h
    exact h
  have hs := Piecework.prescribed (List.ofFn (toWord d ∘ x))
  have hl : (List.ofFn (toWord d ∘ x)).map (tally ∘ List.length) = caps (m*b) d := by
    simp [List.map_ofFn,Function.comp_def,toWord_length,List.ofFn_const,caps]
  rw [hl] at hs
  simp only [rowUnpack,hflat,hs,List.map_ofFn,serialize]
  apply congrArg List.ofFn; funext i
  exact congrArg (fun w => [w]) (padOne_read (hx i))

/-- Lift the row permutation, leaving the `bit` suffix alone. -/
def extendPerm (e : Equiv.Perm (Fin m)) (b : ℕ) : Equiv.Perm (Fin (m*b)) :=
  (finProdFinEquiv.symm.trans (Equiv.prodCongr e (Equiv.refl _))).trans finProdFinEquiv

theorem extendPerm_at (e : Equiv.Perm (Fin m)) (i : Fin m) (k : Fin b) :
    extendPerm e b (finProdFinEquiv (i,k)) = finProdFinEquiv (e i,k) := by
  simp [extendPerm]

theorem packRow_perm (e : Equiv.Perm (Fin m)) (x : Fin (m*b) → Word) :
    packRow d (x ∘ extendPerm e b) = packRow d x ∘ e := by
  funext i; simp [packRow,atRow,Function.comp_def,extendPerm_at]

namespace Panel
variable (a : Panel)

def packed (d : ℕ) (x : Fin (a.live*b) → Word) : a.Payload :=
  ⟨b*(2*d),packRow d x,packRow_length x⟩

theorem callback_decode (x : Fin (a.live*b) → Word) (hx : ∀ k, (x k).length ≤ d) :
    rowUnpack (caps (a.live*b) d, (a.packed d x).reply.take a.live) =
      serialize (x ∘ extendPerm a.perm b) := by
  rw [Payload.reply,(a.packed d x).answer_eq]
  change rowUnpack (_,List.ofFn (packRow d x ∘ a.perm)) = _
  rw [← packRow_perm]
  exact rowUnpack_decode _ (fun k => hx _)
end Panel

#print axioms rowPack_easy
#print axioms rowUnpack_easy
#print axioms rowPack_encode
#print axioms Panel.callback_decode
end
end AdaptiveTape.NativeAstraChart
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
