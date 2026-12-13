/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveWalshPhysicalCore
import OAI.Computability.IntegerMultiplication.Match
import OAI.Computability.IntegerMultiplication.Code.Dup

/-! Variable-role extraction and installation. One parent pass cuts each
group into prefix, live block and suffix. Only the live row descends. -/
namespace AdaptiveTape.SharedExecution.VisitSplice
open OAI.Computability.IntegerMultiplication Code
open OAI.Computability.NearSquareRoot Space

variable {X G : Type}
abbrev Cut := Tally × Tally × Tally
abbrev Park (X : Type) := List X × Tally × List X

def peel (p : Cut × List X) : Park X × List X :=
  let a := cutLists (p.1.2.1,p.2)
  let b := cutLists (p.1.2.2,a.2)
  ((a.1,p.1.2.2,b.2),b.1)

def detach (p : List Cut × List X) : List (Park X) × List X :=
  let groups := (Piecework.segment (p.1.map Prod.fst) p.2).1
  let pieces := (zipFair ([],[],[]) [] (p.1,groups)).map peel
  (pieces.map Prod.fst,(pieces.map Prod.snd).flatten)

def attach (p : List (Park X) × List X) : List X :=
  let blocks := (Piecework.segment (p.1.map (fun q => q.2.1)) p.2).1
  ((zipFair ([],[],[]) [] (p.1,blocks)).map (fun q => q.1.1 ++ (q.2 ++ q.1.2.2))).flatten

theorem detach_easy [Codec X] : Easy (detach (X := X)) := by
  have a : Easy (fun p : Cut × List X => cutLists (p.1.2.1,p.2)) := easy_cut (by fun_prop)
  have b : Easy (fun p : Cut × List X => cutLists (p.1.2.2,(cutLists (p.1.2.1,p.2)).2)) :=
    easy_cut ((by fun_prop : Easy (fun p : Cut × List X => p.1.2.2)).pair a.sndCompose)
  have ep : Easy (peel (X := X)) :=
    (a.fstCompose.pair ((by fun_prop : Easy (fun p : Cut × List X => p.1.2.2)).pair b.sndCompose)).pair b.fstCompose
  have g : Easy (fun p : List Cut × List X => (Piecework.segment (p.1.map Prod.fst) p.2).1) :=
    (Piecework.easySegment (Easy.fst.compose Easy.fst.mapping) Easy.snd).fstCompose
  have e := ((Easy.fst.pair g).compose (easy_zip ([],[],[]) [])).compose ep.mapping
  exact (e.compose Easy.fst.mapping).pair ((e.compose Easy.snd.mapping).compose Easy.flatten)

theorem attach_easy [Codec X] : Easy (attach (X := X)) := by
  have g : Easy (fun p : List (Park X) × List X =>
      (Piecework.segment (p.1.map (fun q => q.2.1)) p.2).1) :=
    (Piecework.easySegment (Easy.fst.compose (Easy.snd.compose Easy.fst).mapping) Easy.snd).fstCompose
  have h : Easy (fun q : Park X × List X => q.1.1 ++ (q.2 ++ q.1.2.2)) := by fun_prop
  exact (((Easy.fst.pair g).compose (easy_zip ([],[],[]) [])).compose h.mapping).compose Easy.flatten

def cut (a b c : ℕ) : Cut := (tally (a+b+c),tally a,tally b)

def flat (l : List G) (u v w : G → List X) :=
  (l.map (fun i => u i ++ (v i ++ w i))).flatten

def park (l : List G) (u w : G → List X) (b : ℕ) : List (Park X) :=
  l.map fun i => (u i, tally b, w i)

theorem detach_flat (l : List G) (u v w : G → List X) (a b c : ℕ)
    (hu : ∀ i, (u i).length = a) (hv : ∀ i, (v i).length = b) (hw : ∀ i, (w i).length = c) :
    detach (List.replicate l.length (cut a b c), flat l u v w) =
      (park l u w b, (l.map v).flatten) := by
  let row i := u i ++ (v i ++ w i)
  have h := Piecework.prescribed (l.map row)
  have he : (l.map row).map (tally ∘ List.length) = (l.map (fun _ => cut a b c)).map Prod.fst := by
    simp only [List.map_map,Function.comp_def,row,List.length_append,hu,hv,hw,cut,Nat.add_assoc]
  rw [he] at h
  have hp (i : G) : peel (cut a b c,row i) = ((u i,tally b,w i),v i) := by
    simp only [peel,cut,row,Piecework.cut_of_length (tally a) (u i) _ ((tally_length _).trans (hu i).symm),
      Piecework.cut_of_length (tally b) (v i) _ ((tally_length _).trans (hv i).symm)]
  rw [← List.map_const' (l := l)]
  unfold detach
  simp only [flat,show (fun i => u i ++ (v i ++ w i)) = row from rfl,h,fair]
  simp only [List.map_map,Function.comp_def,hp,park]

theorem attach_flat (l : List G) (u v w : G → List X) (b : ℕ) (hv : ∀ i, (v i).length = b) :
    attach (park l u w b, (l.map v).flatten) = flat l u v w := by
  have h := Piecework.prescribed (l.map v)
  simp only [List.map_map,Function.comp_def,hv] at h
  simp only [attach,park,List.map_map,Function.comp_def,h,fair,flat]

private theorem copies_size [Codec X] (n : ℕ) (x : X) :
    size (List.replicate n x) = n * (size x + 1) + 1 := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,size_cons,ih,Nat.succ_mul]; omega

/-- Runtime number of groups, offset and block width. No role-specific command. -/
theorem extract [Codec X] {I : Type} {Γ : I → Type} (l : (i : I) → List (Γ i))
    (u v w : (i : I) → Γ i → List X) (a b c : I → ℕ)
    (hu : ∀ i j, (u i j).length = a i) (hv : ∀ i j, (v i j).length = b i)
    (hw : ∀ i j, (w i j).length = c i) :
    let ctrl i := (tally (l i).length, cut (a i) (b i) (c i))
    let row i := flat (l i) (u i) (v i) (w i)
    let cost i := size (row i) + ((l i).length+1) * (size (ctrl i).2 + 1)
    BoundedTask cost cost (fun i => send (ctrl i,row i))
      (fun i => send (park (l i) (u i) (w i) (b i), ((l i).map (v i)).flatten)) := by
  intro ctrl row cost
  have gen := (generate (X := Cut)).on ctrl
  have e (i) : (ctrl i).1.length = (l i).length := tally_length _
  simp only [e] at gen
  have run := (gen.left (fun i => send (row i))).compose
    (detach_easy.on (fun i => (List.replicate (l i).length (ctrl i).2,row i)))
  have r : Task cost (fun i => send (ctrl i,row i))
      (fun i => send (park (l i) (u i) (w i) (b i), ((l i).map (v i)).flatten)) := by
    refine (run.conform (fun _ => rfl) (fun _ => rfl) (fun i => ?_)).bound 5 ?_
    · rw [detach_flat (l i) (u i) (v i) (w i) _ _ _ (hu i) (hv i) (hw i)]
    · intro i; simp only [cost,size_prod,copies_size,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega
  refine (BoundedTask.of_time r).bound 1 6 (fun _ => by omega) ?_
  intro i
  change size (ctrl i,row i) + cost i + 1 ≤ _
  simp only [cost,ctrl,size_prod,size_tally,tally_length,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]; omega

theorem install [Codec X] {I : Type} {Γ : I → Type} (l : (i : I) → List (Γ i))
    (u v w : (i : I) → Γ i → List X) (b : I → ℕ) (hv : ∀ i j, (v i j).length = b i) :
    let arg i := (park (l i) (u i) (w i) (b i), ((l i).map (v i)).flatten)
    BoundedTask (fun i => size (arg i)) (fun i => 2 * size (arg i)) (fun i => send (arg i))
      (fun i => send (flat (l i) (u i) (v i) (w i))) := by
  intro arg
  exact (BoundedTask.of_time (attach_easy.on arg)).conform (fun _ => rfl)
    (fun i => show size (arg i) + size (arg i) = _ by rw [two_mul]) (fun _ => rfl)
    (fun i => congrArg send (attach_flat _ _ _ _ _ (hv i)))

#print axioms install
#print axioms extract
#print axioms attach_flat
#print axioms attach_easy
end AdaptiveTape.SharedExecution.VisitSplice
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
