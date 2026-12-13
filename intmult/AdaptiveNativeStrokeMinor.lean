/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import OAI.Computability.NearSquareRoot.InterchangeMinorVerifier

namespace AdaptiveTape.StrokeMinor
open Matrix OAI.Computability.NearSquareRoot.Interchange
noncomputable section
variable {L K : Type} [Field K] {n : ℕ} (A : Matrix L L K) (c : MinorROM.Code L K n)

/-- The row/column factorization need not yet be complete, but the
current minor always has its actual inverse. -/
def Sound : Prop := A.submatrix c.row c.col * c.middle = 1

def residual : Matrix L L K := A - A.submatrix id c.col * c.middle * A.submatrix c.row id

def empty (L K : Type) [Field K] : MinorROM.Code L K 0 := ⟨Fin.elim0, Fin.elim0, 0⟩

def left (x : L) (j : Fin n) := (A.submatrix id c.col * c.middle) x j

def right (y : L) (i : Fin n) := (c.middle * A.submatrix c.row id) i y

/-- Explicit bordering update. The head of both lists is the newly
selected pivot; there is no inverse-matrix search. -/
def grow (x y : L) : MinorROM.Code L K (n+1) :=
  let d := (residual A c x y)⁻¹
  ⟨Fin.cons x c.row, Fin.cons y c.col, Matrix.of <|
    Fin.cons (Fin.cons d (fun j => -(d * left A c x j)))
      (fun i => Fin.cons (-(right A c y i * d))
        (fun j => c.middle i j + right A c y i * d * left A c x j))⟩

variable [DecidableEq K]

def locate (order : List L) := (order.product order).find? fun ij =>
  decide (residual A c ij.1 ij.2 ≠ 0)

def step (order : List L) (s : Σ h, MinorROM.Code L K h) : Σ h, MinorROM.Code L K h :=
  match locate A s.2 order with
  | none => s
  | some (x,y) => ⟨s.1+1,grow A s.2 x y⟩

def loop (order : List L) (t : ℕ) := (step A order)^[t] ⟨0,empty L K⟩

theorem empty_sound : Sound A (empty L K) := by
  ext i; exact Fin.elim0 i

#print axioms grow
#print axioms loop
#print axioms empty_sound
end
end AdaptiveTape.StrokeMinor
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
