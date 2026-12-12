/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
import Submission.Astra.ColData

set_option autoImplicit false
set_option Elab.async false
namespace Astra.Column
open CatalanMeasure.GenD.Signed.RouteI FreeColCert FreeColCap0 ColCert ColCert.Moved

/-! Integer checker for a common subdivision of the logarithmic remainders
and the moved polynomial. Units use the same coordinates as `FreeColCert`. -/

def grid (i : ℤ) : ℤ := ((gridCode >>> (21*(i+256).toNat)) % 2^21 : ℕ) - (1000000:ℤ)

def peak (a b : ℤ) : ℤ :=
  let w := max (grid a) (grid b)
  if a ≤ -95 ∧ -94 ≤ b then max w 368000 else w

def side (n : ℤ) : ℤ := if 0 ≤ n then 1 else -1

def endY (n T : ℤ) (δ : ℕ) (L i : ℤ) := side n * (T*L-i*δ) * 256

def gain (n T : ℤ) (δ : ℕ) (L i : ℤ) : ℤ :=
  let x := endY n T δ L i
  let y := endY n T δ L (i+2)
  let D := L * innB T δ
  peak (min x y / D) (-(-max x y / D))

def inner (n d T : ℤ) (δ : ℕ) (L i : ℤ) : ℤ :=
  (|n| * innB T δ * (gain n T δ L i * 2^64 + 1000000 * lgErr)) / (d * lamZ * 1000000) + 3

def tailE (n d Tz : ℤ) (δ : ℕ) : ℤ :=
  (|n| * |Tz| * 3 * lgErr) / (2 * d * lamZ) + 1 +
    (|n| * 2 ^ 64 * (δ : ℤ) ^ (Jn + 1)) / (16 * d * lamZ * |Tz| ^ Jn) + 1 + 1 + 1 + 5

abbrev Nodes := List ((ℤ × ℤ) × ℤ)

def outside (M : ℤ) (δ : ℕ) : Nodes → ℤ
  | [] => 0
  | e :: es => (if 2*(δ:ℤ) ≤ |e.2-M| then tailE (2*e.1.1) e.1.2 (e.2-M) δ else 0) + outside M δ es

def close (M : ℤ) (δ : ℕ) (es : Nodes) := es.filter (fun e => decide (|e.2-M| < 2*(δ:ℤ)))

def inside (M : ℤ) (δ : ℕ) (L i : ℤ) : Nodes → ℤ
  | [] => 0
  | e :: es => inner (2*e.1.1) e.1.2 (e.2-M) δ L i + inside M δ L i es

def fixed (u : UnitD) := u.E - nsE 2 u.M u.δ u.near + outside u.M u.δ u.near

def least (i a b : ℤ) := min (min (i*a) (i*b)) (min ((i+2)*a) ((i+2)*b))
def most (i a b : ℤ) := max (max (i*a) (i*b)) (max ((i+2)*a) ((i+2)*b))

def horner (L i : ℤ) : List ℤ → ℤ × ℤ
  | [] => (0,0)
  | a :: p =>
    let t := horner L i p
    (a + least i t.1 t.2 / L, a - (-most i t.1 t.2 / L))

def score (p : List ℤ) (e L i : ℤ) := (horner L i (p.take 12)).2 + nrm (p.drop 12) + e

def slice (u : UnitD) (L i : ℤ) : Bool :=
  let E := fixed u + inside u.M u.δ L i (close u.M u.δ u.near)
  let p := move0.R u
  let q := move1.R u
  decide ((score (addL u.Q p) (E + LqI + p.length) L i)*1000000000 ≤ cut0 * P2 64) &&
  decide ((score (addL (addL u.Q q) (gQ 1 25 u)) (E + LqI + q.length + gE 1 25 u) L i)*1000000000 ≤ cut1 * P2 64) &&
  decide ((score (addL (addL u.Q q) (gQ 51 500 u)) (E + LqI + q.length + gE 51 500 u) L i)*1000000000 ≤ cut2 * P2 64)

def pass (u : UnitD) (L : ℕ) : Bool :=
  move0.ok u && move1.ok u && logOK 1 25 (gTz u) (gD u) && logOK 51 500 (gTz u) (gD u) &&
    decide (0 < L) && (List.range L).all (fun k => slice u L (2*(k:ℤ)-L))

end Astra.Column
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/
