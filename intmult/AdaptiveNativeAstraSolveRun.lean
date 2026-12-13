/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraSolvePacket
import AdaptiveNativeChartControlEncode

/-! # Three actual ABI commands and per-frequency end-to-end readback

`forward` precedes the forward spectral conversions. `recover` consumes
the two converted streams for one frequency and the local sign word.
`finish` follows the inverse spectral conversions. Their composition at a
fixed frequency is `spectral`, whose outputs are *exactly* `residueBuffer`
singleton records for the projected `z` and `fz` of `Setup.slice`.
No sign table or field datum other than p is needed by `prepare`. -/

namespace AdaptiveTape.AstraSolve
open OAI.Computability.IntegerMultiplication OAI.Computability.IntegerMultiplication.Code
open OAI.Computability.IntegerMultiplication.Bits OAI.Computability.NearSquareRoot.Space
open OAI.LinearAlgebra.FiniteFourier NativeLabelWire.Repair.Data NativeGood NativeLiveFrame.Radices
open NativeLiveFieldStep Matrix
open private cut_eq_born from AdaptiveNativeChartControlEncode
set_option maxHeartbeats 1800000

abbrev Context := (Header × Row) × List Word

def prepare (q : Tally × List Word) : Context := (mint (q.1,ruler q.2),q.2)

def shape (q : Context × Tally) : CheckArgs :=
  (q.1.1.1,q.1.1.2,checkCount (ruler q.1.2,q.2))

def oneCoord (q : Header × E) : E := [Carry.cut (constantWord q)]

def reduceRow (q : Header × Row) : Row := polyPush oneCoord q

def reducePair (q : Header × Checks) : Checks :=
  (reduceRow (q.1,q.2.1),reduceRow (q.1,q.2.2))

def forward (q : (Context × Tally) × Checks) : Checks := checks (shape q.1,q.2)

def recover (q : (Context × Word) × Checks) : Checks :=
  solve (stamp (q.1.1.1,q.1.2,q.1.1.2),q.2)

def finish (q : (Context × Tally) × Checks) : Checks :=
  reducePair (q.1.1.1.1,liftPair (shape q.1,q.2))

abbrev SpectralInput := List Word × Tally × Word × Checks

def spectral (q : SpectralInput) : Checks :=
  let c := prepare (q.2.1,q.1)
  let t := ruler q.2.2.1
  finish ((c,t),recover ((c,q.2.2.1),forward ((c,t),q.2.2.2)))

@[fun_prop] theorem prepare_poly : Poly prepare := by unfold prepare; fun_prop
@[fun_prop] theorem shape_poly : Poly shape := by unfold shape; fun_prop
@[fun_prop] theorem oneCoord_poly : Poly oneCoord := by unfold oneCoord; fun_prop
@[fun_prop] theorem reduceRow_poly : Poly reduceRow := Poly.push default [] oneCoord_poly
@[fun_prop] theorem reducePair_poly : Poly reducePair := by unfold reducePair; fun_prop
@[fun_prop] theorem forward_poly : Poly forward := by unfold forward; fun_prop
@[fun_prop] theorem recover_poly : Poly recover := by unfold recover; fun_prop
@[fun_prop] theorem finish_poly : Poly finish := by unfold finish; fun_prop
@[fun_prop] theorem spectral_poly : Poly spectral := by unfold spectral; dsimp only; fun_prop

theorem spectral_bounded : ∃ C e : ℕ,
    let budget (x : SpectralInput) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (spectral x)) :=
  poly_bounded_local spectral_poly

theorem recover_bounded : ∃ C e : ℕ,
    let budget (x : (Context × Word) × Checks) := C * (size x+1)^e
    BoundedTask budget (fun x => size x + budget x) send (fun x => send (recover x)) :=
  poly_bounded_local recover_poly

noncomputable section
variable {p r m : ℕ} [Fact p.Prime] {K : Type} [Field K] [Algebra (ZMod p) K]

namespace Presentation
variable (P : Presentation p K)

def coord : K →ₗ[ZMod p] ZMod p := P.basis.coord P.zeroIndex

theorem embed_coord (x : K) : algebraMap (ZMod p) K (P.coord x) = P.π x := rfl

theorem oneCoord_eq (x : E) : oneCoord (P.d,x) = [Carry.born (P.coord (read P.d P.α x)).val] := by
  have hc : (value (constantWord (P.d,x)) : ZMod p) = P.coord (read P.d P.α x) :=
    (algebraMap (ZMod p) K).injective (P.constantWord_read x)
  have hp : 0 < value P.d.1 := P.valid.modulus.symm ▸ P.valid.prime
  have hv : value (constantWord (P.d,x)) < p := by
    rw [constantWord,fpMod_value _ _ hp]; exact lt_of_lt_of_eq (Nat.mod_lt _ hp) P.valid.modulus
  rw [oneCoord,cut_eq_born,← hc,ZMod.val_natCast,Nat.mod_eq_of_lt hv]

theorem reduceRow_eq (a : Row) (ha : a.length = r) :
    reduceRow (P.d,a) = residueBuffer (P.coord ∘ vec P.d P.α r a) := by
  apply List.ext_getElem
  · simp [reduceRow,polyPush,residueBuffer,ha]
  · intro i hi ht
    have hb : i < a.length := by simpa [reduceRow,polyPush] using hi
    simp only [reduceRow,polyPush,List.getElem_map,P.oneCoord_eq,residueBuffer,List.getElem_ofFn,
      Function.comp_def,vec,entry,Iter.search a _ i hb]

theorem reducePair_eq (a : Checks) (hlen : a.1.length = r ∧ a.2.length = r)
    (x y : Fin r → K) (ha : pairVec P.d P.α r a = (x,y)) :
    reducePair (P.d,a) = (residueBuffer (P.coord ∘ x),residueBuffer (P.coord ∘ y)) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj ha
  rw [reducePair,P.reduceRow_eq _ hlen.1,P.reduceRow_eq _ hlen.2,h₁,h₂]

theorem read_residues (x : Fin r → ZMod p) :
    vec P.d P.α r (residueBuffer x) = algebraMap (ZMod p) K ∘ x := by
  rw [residueBuffer,vec_ofFn]; funext i
  simp only [Function.comp_def,P.valid.read_const,Carry.birthValue]
  exact (map_natCast (algebraMap (ZMod p) K) (x i).val).symm.trans
    (congrArg _ (ZMod.natCast_zmod_val _))
end Presentation

/-- Seal both check lifts at exactly the current row count. -/
theorem lift_lengths (d : Header) (node : Fin r → E) (t : Tally) (a : Checks) :
    let b := liftPair ((d,List.ofFn node,t),a)
    b.1.length = r ∧ b.2.length = r := by
  simp [liftPair,applyPair,applyGrid,ruler_ofFn]

namespace Setup
variable (u : Setup p m)

/-- Context supplied once per arity, before any per-frequency data. -/
def context (p m : ℕ) := prepare (tally p,table m)

include u in
theorem context_eq (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2) :
    context p m = ((u.P.d,List.ofFn u.encodedNode),table m) := by
  have hl : (table m).length = rows m :=
    (packetRows hm hζ (fun _ => 0) (fun _ => 0)).length
  rw [context,prepare,← recover_tally (ruler (table m)),ruler_length,hl,u.generated]; rfl

theorem shape_eq (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2) :
    shape (context p m,tally m) = (u.P.d,List.ofFn u.encodedNode,tally (rows m/m^3)) := by
  have hl : (table m).length = rows m :=
    (packetRows hm hζ (fun _ => 0) (fun _ => 0)).length
  rw [u.context_eq hm hζ,shape,← recover_tally (ruler (table m)),ruler_length,hl,checkCount_eq]

theorem forward_correct (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (a : Checks) :
    let s := rows m / m^3
    let H := repairCheck (u.P.point (r := rows m)) s
    let b := pairVec u.P.d u.P.α (rows m) a
    pairVec u.P.d u.P.α s (forward ((context p m,tally m),a)) = (H *ᵥ b.1,H *ᵥ b.2) := by
  rw [forward,u.shape_eq hm hζ]
  exact u.P.valid.read_checks u.encodedNode _ a

theorem recover_correct (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (σ : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) (a : Checks) :
    let v := u.slice hm hζ σ x
    pairVec u.P.d u.P.α v.s (recover ((context p m,signs σ),a)) =
      solvePass v.nodes v.pred v.sign v.bad v.room (pairVec u.P.d u.P.α v.s a) := by
  intro v
  let w := u.rowsCert hm hζ σ x
  rw [recover,u.context_eq hm hζ,w.stamp_eq]
  rw [u.P.valid.read_solve hζ.neZero'.out u.encodedNode _ _ u.distinct v.bad v.room,
    w.read_pred u.P.valid.toPresent,w.read_sign u.P.valid.toPresent]
  rfl

theorem finish_correct (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (a : Checks) :
    let s := rows m / m^3
    let H := repairCheck (u.P.point (r := rows m)) s
    let b := pairVec u.P.d u.P.α s a
    finish ((context p m,tally m),a) =
      (residueBuffer (u.P.coord ∘ (Hᵀ *ᵥ b.1)),residueBuffer (u.P.coord ∘ (Hᵀ *ᵥ b.2))) := by
  intro s H b
  rw [finish,u.shape_eq hm hζ,u.context_eq hm hζ]
  exact u.P.reducePair_eq _ (lift_lengths _ u.encodedNode _ _) _ _
    (u.P.valid.read_lift u.encodedNode s a)

/-- Full per-frequency solve task. The two input banks are arbitrary
encoded values read as PX and X; no conditions on their check sums or
whether the exceptional set is empty are used. -/
theorem spectral_correct (hm : 2 ≤ m) (hζ : IsPrimitiveRoot (-1 : Extension p m) 2)
    (σ : Fin m → ZMod 2) (x : Fin (rows m) → Extension p m) (a : Checks)
    (ha : pairVec u.P.d u.P.α (rows m) a = ((u.slice hm hζ σ x).pred * x,x)) :
    let v := u.slice hm hζ σ x
    spectral (table m,tally p,signs σ,a) =
      (residueBuffer (u.P.coord ∘ v.z),residueBuffer (u.P.coord ∘ v.fz)) := by
  intro v
  have he : ruler (signs σ) = tally m := ruler_ofFn _
  simp only [spectral,he,show prepare (tally p,table m) = context p m from rfl]
  rw [u.finish_correct hm hζ]
  have hc := u.forward_correct hm hζ a
  dsimp only at hc
  rw [ha] at hc
  have hs := u.recover_correct hm hζ σ x (forward ((context p m,tally m),a))
  change pairVec _ _ (rows m/m^3) _ = solvePass v.nodes v.pred v.sign v.bad v.room
    (pairVec _ _ (rows m/m^3) _) at hs
  rw [hc] at hs
  rw [hs]; rfl
end Setup
end

#print axioms recover_bounded
#print axioms spectral_bounded
#print axioms Setup.forward_correct
#print axioms Setup.recover_correct
#print axioms Setup.finish_correct
#print axioms Setup.spectral_correct
end AdaptiveTape.AstraSolve
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
