/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import AdaptiveNativeAstraMintCanonical
import AdaptiveNativeStagePrime

/-! Use the existing `Slice.read` certificate to expose the very same
coefficient endomorphism used by `NativeFourier.Pencil.stage`. This is an
ABI conversion; no new operator or phase law is assumed. -/
namespace AdaptiveTape.NativeSite.AstraMint
open OAI.Computability.IntegerMultiplication Code Bits Strip Staff Carry
open OAI.Computability.NearSquareRoot Space
open NativePairLoop.Path NativeLarge NativeTileSizes NativeFourier
noncomputable section
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 640

variable {p : ℕ} [Fact p.Prime] (B : NativeFourier.Batch)

theorem bank_full (j : Fin B.R) (x : B.Row (ZMod p)) :
    Full (B.pencil p j).limits (bornBank x) := by
  refine ⟨List.length_ofFn,?_,?_⟩
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    refine ⟨le_rfl,fun w hw => ?_⟩
    rw [List.mem_singleton.mp hw]
    exact (AdaptiveNativeStagePrime.born_length_le_clog_add_one _).trans
      (Nat.succ_le_succ (Nat.clog_mono_right 2 (ZMod.val_lt _).le))
  · intro r hr; obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr; rfl

theorem bank_read (j : Fin B.R) (s q : ℕ) (x : B.Row (ZMod p)) :
    let F := (B.pencil p j).family s q (bornBank x) (bank_full B j x)
    readFlat p F.toProgram.out F.toProgram.out_full.len 0 = Pencil.coeff (B.pencil p j) 0 s q x := by
  have h := (B.pencil p j).read s q _ (bank_full B j x) (w := 0) (by exact Nat.zero_lt_one)
  have hx : readFlat (B.pencil p j).p (bornBank x) (bank_full B j x).len 0 = x := readBank x _
  rw [hx] at h; exact h

/-- An on-tape call of a particular coefficient A_q, not the external
query swap or the later sum. -/
structure BankCall where
  B : NativeFourier.Batch
  n : ℕ
  length : B.N = n
  p : ℕ
  prime : p.Prime
  small : p ≤ 2 + B.m
  s : Fin (height B.m)
  q : Fin (B.m+1)
  x : Fin n → ZMod p

namespace BankCall
variable (a : BankCall)
instance : Fact a.p.Prime := ⟨a.prime⟩

def wave : Wave where
  B := a.B
  p := a.p
  prime := a.prime
  small := a.small
  s := a.s
  q := a.q
  x j := bornBank (a.B.pull a.length a.x j)
  full j := bank_full a.B j _

def result : Fin a.n → ZMod a.p := a.B.push a.length (fun j =>
  Pencil.coeff (a.B.pencil a.p j) 0 a.s.val a.q.val (a.B.pull a.length a.x j))

theorem source_eq : a.wave.source = bornBank a.x := by
  cases a with
  | mk B n hn p hp le s q x =>
    subst n
    let : Fact p.Prime := ⟨hp⟩
    let u : BankCall := ⟨B,B.N,rfl,p,hp,le,s,q,x⟩
    change List.ofFn (u.wave.record u.wave.x u.wave.full) = List.ofFn (fun i => [born (x i).val])
    apply congrArg List.ofFn; funext z
    obtain ⟨⟨j,t⟩,rfl⟩ := (B.addr rfl).surjective z
    change u.wave.record u.wave.x u.wave.full (u.wave.B.addr rfl (j,t)) = _
    refine (Wave.record_at u.wave u.wave.x u.wave.full j t).trans ?_
    change List.get (List.ofFn (fun k => [born ((B.pull rfl x j) k).val])) _ = _
    exact List.get_ofFn (fun k => [born ((B.pull rfl x j) k).val]) (t.cast List.length_ofFn.symm)

theorem result_eq : bornBank a.wave.read = bornBank a.result := by
  cases a with
  | mk B n hn p hp le s q x =>
    subst n
    let : Fact p.Prime := ⟨hp⟩
    let u : BankCall := ⟨B,B.N,rfl,p,hp,le,s,q,x⟩
    change bornBank u.wave.read = bornBank u.result
    apply congrArg bornBank
    apply congrArg (u.B.push (K := ZMod u.p) rfl)
    funext j
    exact bank_read u.B j u.s.val u.q.val (u.B.pull rfl x j)

theorem action : Fast (fun a : BankCall => a.B.R) (fun a => a.n)
    (fun a => (a.wave.header,bornBank a.x)) (fun a => bornBank a.result) := by
  have h := Wave.canonical.on wave
  change Fast (fun a : BankCall => a.B.R) (fun a => a.B.N)
    (fun a => (a.wave.header,a.wave.source)) (fun a => bornBank a.wave.read) at h
  simp_rw [source_eq,result_eq] at h
  exact (show (fun a : BankCall => a.B.N) = (fun a => a.n) from funext length) ▸ h

#print axioms bank_read
#print axioms source_eq
#print axioms result_eq
#print axioms BankCall.action
end BankCall
end
end AdaptiveTape.NativeSite.AstraMint
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
