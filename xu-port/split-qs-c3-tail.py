#!/usr/bin/env python3
"""Check the three pairwise tail estimates separately from the C3d assembly."""
import argparse
import hashlib
from pathlib import Path
import textwrap

# For each estimate: the original tactic range, its extracted signature and
# introductions, and the call in the original C3d proof.
TAILS = {'Orig': (302,
          371,
          'set_option maxHeartbeats 50000000 in\n'
          'theorem qs_c3_tail_pair_orig [IsTotallyComplex K] :\n'
          '    ∀ (F : QSFamily m qS),\n'
          '    ∀ (W : ℝ → ℝ),\n'
          '    ∀ (η : ℝ),\n'
          '    ∀ (A : ℕ),\n'
          '    let H : ℝ → ℂ := fun y => (W (y ^ 2) : ℂ);\n'
          '    ∀ (CtailO : ℝ),\n'
          '    ∀ (hCtailO : 0 < CtailO),\n'
          '    ∀ (hinnerO : ∀ (Λ : ℝ),\n'
          '    1 ≤ Λ →\n'
          '      ∀ (Z : ℝ) (n : Ideal (𝓞 K)) (Ylo Zhi : ℝ),\n'
          '        n ≠ ⊥ →\n'
          '          0 < Z →\n'
          '            Ylo ≤ Z / Λ → Λ * Z ≤ Zhi → ‖qsInnerTail K H Z n Ylo Zhi‖ ≤ CtailO * '
          '((qsDivisors n).card : ℝ) * Λ ^ (-((A : ℝ) - 1))),\n'
          '    ∀ (CI : ℝ),\n'
          '    ∀ (hCI : 0 < CI),\n'
          '    ∀ (Cdiv : ℝ),\n'
          '    ∀ (hCdiv : 0 < Cdiv),\n'
          '    let CO : ℝ := 4 * CI * Cdiv * CtailO;\n'
          '    ∀ (M : ℝ),\n'
          '    ∀ (n : ℝ),\n'
          '    ∀ (κ : ℝ),\n'
          '    ∀ (𝔮 : Ideal (𝓞 K)),\n'
          '    ∀ (cols : Finset (Ideal (𝓞 K))),\n'
          '    ∀ (hn : 1 ≤ n),\n'
          '    let X : ℝ := M * n;\n'
          '    let Λ : ℝ := X ^ η;\n'
          '    ∀ (hMpos : 0 < M),\n'
          '    ∀ (hκpos : 0 < κ),\n'
          '    ∀ (hXpos : 0 < X),\n'
          '    ∀ (hX : 1 ≤ X),\n'
          '    ∀ (hΛ : 1 ≤ Λ),\n'
          '    ∀ (hΛpos : 0 < Λ),\n'
          '    ∀ (hq0 : 𝔮 ≠ ⊥),\n'
          '    ∀ (hqNpos : 0 < qsN 𝔮),\n'
          '    ∀ (hsfCount : ↑(qsSqfUpTo κ 𝔮).card ≤ CI * κ ^ (2 : ℝ)),\n'
          '    ∀ (hpowProd : κ ^ (2 : ℝ) * n ^ (2 : ℝ) ≤ X ^ (4 : ℝ)),\n'
          '    ∀ (hX4m8 : X ^ (4 : ℝ) * X ^ (-8 : ℝ) = X ^ (-4 : ℝ)),\n'
          '    ∀ (hΛdec : Λ ^ (-((A : ℝ) - 1)) ≤ X ^ (-8 : ℝ)),\n'
          '    ∀ (hNqcdBound : ∀ (c d : Ideal (𝓞 K)),\n'
          '    c ∈ cols → d ∈ cols → c ≠ ⊥ → d ≠ ⊥ → ↑(qsDivisors (𝔮 * (c * d))).card ≤ Cdiv * qsN '
          '𝔮 * 4 * n ^ (2 : ℝ)),\n'
          '    ∀ (hcolNormPos : ∀ c ∈ cols, c ≠ ⊥),\n'
          '    ∀ (hcharNorm : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → ∀ (I : Ideal (𝓞 K)), '
          '‖(qsPairChar F c d).idealValue I‖ ≤ 1),\n'
          '    ∀ (c : Ideal (𝓞 K)),\n'
          '    ∀ (d : Ideal (𝓞 K)),\n'
          '    ∀ (hc : c ∈ cols),\n'
          '    ∀ (hd : d ∈ cols),\n'
          '    ‖qsOrigKernel (qsInnerTail K) F W M κ Λ 𝔮 c d‖ ≤ CO * qsN 𝔮 * X ^ (-(3 : ℝ)) := by\n'
          '  classical\n'
          '  intro F W η A H CtailO hCtailO hinnerO CI\n'
          '  intro hCI Cdiv hCdiv CO M n κ 𝔮 cols\n'
          '  intro hn X Λ hMpos hκpos hXpos hX hΛ hΛpos\n'
          '  intro hq0 hqNpos hsfCount hpowProd hX4m8 hΛdec hNqcdBound hcolNormPos hcharNorm\n'
          '  intro c d hc hd\n',
          '    exact qs_c3_tail_pair_orig F W η A CtailO hCtailO hinnerO CI hCI Cdiv hCdiv M n κ 𝔮 '
          'cols hn hMpos hκpos hXpos hX hΛ hΛpos hq0 hqNpos hsfCount hpowProd hX4m8 hΛdec '
          'hNqcdBound hcolNormPos hcharNorm c d hc hd\n'),
 'Dual': (374,
          625,
          'set_option maxHeartbeats 50000000 in\n'
          'theorem qs_c3_tail_pair_dual [IsTotallyComplex K] :\n'
          '    ∀ (F : QSFamily m qS),\n'
          '    ∀ (W : ℝ → ℝ),\n'
          '    ∀ (η : ℝ),\n'
          '    ∀ (A : ℕ),\n'
          '    let G : ℝ → ℂ := fun y => qsTransform K (fun x => (W x : ℂ)) (y ^ 2);\n'
          '    ∀ (CtailD : ℝ),\n'
          '    ∀ (hCtailD : 0 < CtailD),\n'
          '    ∀ (hinnerD : ∀ (Λ : ℝ),\n'
          '    1 ≤ Λ →\n'
          '      ∀ (Z : ℝ) (n : Ideal (𝓞 K)) (Ylo Zhi : ℝ),\n'
          '        n ≠ ⊥ →\n'
          '          0 < Z →\n'
          '            Ylo ≤ Z / Λ → Λ * Z ≤ Zhi → ‖qsInnerTail K G Z n Ylo Zhi‖ ≤ CtailD * '
          '((qsDivisors n).card : ℝ) * Λ ^ (-((A : ℝ) - 1))),\n'
          '    ∀ (CI : ℝ),\n'
          '    ∀ (hCI : 0 < CI),\n'
          '    ∀ (Cdiv : ℝ),\n'
          '    ∀ (hCdiv : 0 < Cdiv),\n'
          '    let CD : ℝ := 4 * CI * Cdiv ^ 2 * CtailD;\n'
          '    ∀ (M : ℝ),\n'
          '    ∀ (n : ℝ),\n'
          '    ∀ (κ : ℝ),\n'
          '    ∀ (𝔮 : Ideal (𝓞 K)),\n'
          '    ∀ (cols : Finset (Ideal (𝓞 K))),\n'
          '    ∀ (hn : 1 ≤ n),\n'
          '    let X : ℝ := M * n;\n'
          '    let Λ : ℝ := X ^ η;\n'
          '    ∀ (hMpos : 0 < M),\n'
          '    ∀ (hκpos : 0 < κ),\n'
          '    ∀ (hXpos : 0 < X),\n'
          '    ∀ (hMleX : M ≤ X),\n'
          '    ∀ (hΛ : 1 ≤ Λ),\n'
          '    ∀ (hΛpos : 0 < Λ),\n'
          '    ∀ (hq0 : 𝔮 ≠ ⊥),\n'
          '    ∀ (hqNpos : 0 < qsN 𝔮),\n'
          '    ∀ (hsfCountTop : ↑(qsSqfUpTo κ (⊤ : Ideal (𝓞 K))).card ≤ CI * κ ^ (2 : ℝ)),\n'
          '    ∀ (hcdNormNat : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → n ^ 2 ≤ qsN (c * d) ∧ '
          'qsN (c * d) ≤ 4 * n ^ 2),\n'
          '    ∀ (hpowProd : κ ^ (2 : ℝ) * n ^ (2 : ℝ) ≤ X ^ (4 : ℝ)),\n'
          '    ∀ (hX5m8 : X ^ (5 : ℝ) * X ^ (-8 : ℝ) = X ^ (-3 : ℝ)),\n'
          '    ∀ (hΛdec : Λ ^ (-((A : ℝ) - 1)) ≤ X ^ (-8 : ℝ)),\n'
          '    ∀ (hDivCD : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → c ≠ ⊥ → d ≠ ⊥ → '
          '↑(qsDivisors (c * d)).card ≤ Cdiv * 4 * n ^ (2 : ℝ)),\n'
          '    ∀ (hDivQ : ↑(qsDivisors 𝔮).card ≤ Cdiv * qsN 𝔮),\n'
          '    ∀ (hcolNormPos : ∀ c ∈ cols, c ≠ ⊥),\n'
          '    ∀ (hcharNorm : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → ∀ (I : Ideal (𝓞 K)), '
          '‖(qsPairChar F c d).idealValue I‖ ≤ 1),\n'
          '    ∀ (hneDiv : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ {e : Ideal (𝓞 K)}, e ∈ qsDivisors I → e '
          '≠ ⊥),\n'
          '    ∀ (c : Ideal (𝓞 K)),\n'
          '    ∀ (d : Ideal (𝓞 K)),\n'
          '    ∀ (hc : c ∈ cols),\n'
          '    ∀ (hd : d ∈ cols),\n'
          '    ‖qsDualKernel (qsInnerTail K) F W M κ Λ n 𝔮 c d‖ ≤ CD * qsN 𝔮 * X ^ (-(3 : ℝ)) := '
          'by\n'
          '  classical\n'
          '  intro F W η A G CtailD hCtailD hinnerD CI\n'
          '  intro hCI Cdiv hCdiv CD M n κ 𝔮 cols\n'
          '  intro hn X Λ hMpos hκpos hXpos hMleX hΛ hΛpos\n'
          '  intro hq0 hqNpos hsfCountTop hcdNormNat hpowProd hX5m8 hΛdec hDivCD hDivQ '
          'hcolNormPos\n'
          '  intro hcharNorm hneDiv c d hc hd\n',
          '    exact qs_c3_tail_pair_dual F W η A CtailD hCtailD hinnerD CI hCI Cdiv hCdiv M n κ 𝔮 '
          'cols hn hMpos hκpos hXpos hMleX hΛ hΛpos hq0 hqNpos hsfCountTop hcdNormNat hpowProd '
          'hX5m8 hΛdec hDivCD hDivQ hcolNormPos hcharNorm hneDiv c d hc hd\n'),
 'High': (636,
          800,
          'set_option maxHeartbeats 50000000 in\n'
          'theorem qs_c3_tail_pair_high [IsTotallyComplex K] :\n'
          '    ∀ (F : QSFamily m qS),\n'
          '    ∀ (W : ℝ → ℝ),\n'
          '    ∀ (θ : ℝ),\n'
          '    ∀ (A : ℕ),\n'
          '    ∀ (hθA : 8 ≤ θ * (A : ℝ)),\n'
          '    ∀ (hA2 : 2 ≤ A),\n'
          '    ∀ (Ctrans : ℝ),\n'
          '    ∀ (hCtrans : 0 < Ctrans),\n'
          '    ∀ (htransDec : ∀ (y : ℝ), 1 / 4 ≤ y → ‖qsTransform K (fun x => (W x : ℂ)) y‖ ≤ '
          'Ctrans * y ^ (-(A : ℝ))),\n'
          '    ∀ (Cdiv : ℝ),\n'
          '    ∀ (hCdiv : 0 < Cdiv),\n'
          '    ∀ (hChigh : 0 < qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1),\n'
          '    let CH : ℝ := Cdiv * qsC3CancelAux_qsHigh_tail_constant_C3d (K := K) 1 * Ctrans * 4 '
          '^ A;\n'
          '    ∀ (M : ℝ),\n'
          '    ∀ (n : ℝ),\n'
          '    ∀ (κ : ℝ),\n'
          '    ∀ (𝔮 : Ideal (𝓞 K)),\n'
          '    ∀ (cols : Finset (Ideal (𝓞 K))),\n'
          '    ∀ (hn : 1 ≤ n),\n'
          '    ∀ (hκ : 1 ≤ κ),\n'
          '    let X : ℝ := M * n;\n'
          '    ∀ (hMpos : 0 < M),\n'
          '    ∀ (hκpos : 0 < κ),\n'
          '    ∀ (hXpos : 0 < X),\n'
          '    ∀ (hX : 1 ≤ X),\n'
          '    ∀ (hMleX : M ≤ X),\n'
          '    ∀ (hκX : κ ≤ X),\n'
          '    ∀ (hq0 : 𝔮 ≠ ⊥),\n'
          '    ∀ (hqNpos : 0 < qsN 𝔮),\n'
          '    ∀ (hcdNormNat : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → n ^ 2 ≤ qsN (c * d) ∧ '
          'qsN (c * d) ≤ 4 * n ^ 2),\n'
          '    ∀ (hDivQ : ↑(qsDivisors 𝔮).card ≤ Cdiv * qsN 𝔮),\n'
          '    ∀ (hcolNormPos : ∀ c ∈ cols, c ≠ ⊥),\n'
          '    ∀ (hcharNorm : ∀ (c d : Ideal (𝓞 K)), c ∈ cols → d ∈ cols → ∀ (I : Ideal (𝓞 K)), '
          '‖(qsPairChar F c d).idealValue I‖ ≤ 1),\n'
          '    ∀ (hneDiv : ∀ (I : Ideal (𝓞 K)), I ≠ ⊥ → ∀ {e : Ideal (𝓞 K)}, e ∈ qsDivisors I → e '
          '≠ ⊥),\n'
          '    ∀ (heNormLe : ∀ e ∈ qsDivisors 𝔮, qsN e ≤ qsN 𝔮),\n'
          '    ∀ (hAgt2 : 2 < (A : ℝ)),\n'
          '    ∀ (hXθpos : 0 < X ^ θ),\n'
          '    ∀ (hXθ : 1 ≤ X ^ θ),\n'
          '    ∀ (hmarginX : qsN 𝔮 * n ^ 2 * X ^ θ ≤ κ * M),\n'
          '    ∀ (c : Ideal (𝓞 K)),\n'
          '    ∀ (d : Ideal (𝓞 K)),\n'
          '    ∀ (hc : c ∈ cols),\n'
          '    ∀ (hd : d ∈ cols),\n'
          '    ‖qsDualHighKernel F W M κ 𝔮 c d‖ ≤ CH * qsN 𝔮 * X ^ (-(3 : ℝ)) := by\n'
          '  classical\n'
          '  intro F W θ A hθA hA2 Ctrans hCtrans htransDec\n'
          '  intro Cdiv hCdiv hChigh CH M n κ 𝔮 cols\n'
          '  intro hn hκ X hMpos hκpos hXpos hX hMleX hκX\n'
          '  intro hq0 hqNpos hcdNormNat hDivQ hcolNormPos hcharNorm hneDiv heNormLe hAgt2\n'
          '  intro hXθpos hXθ hmarginX c d hc hd\n',
          '    exact qs_c3_tail_pair_high F W θ A hθA hA2 Ctrans hCtrans htransDec Cdiv hCdiv '
          'hChigh M n κ 𝔮 cols hn hκ hMpos hκpos hXpos hX hMleX hκX hq0 hqNpos hcdNormNat hDivQ '
          'hcolNormPos hcharNorm hneDiv heNormLe hAgt2 hXθpos hXθ hmarginX c d hc hd\n')}

p = argparse.ArgumentParser(description=__doc__)
p.add_argument('overlay', type=Path)
p.add_argument('--compiled', type=Path)
a = p.parse_args()
root = Path('ArtinPrimitiveRoots/A2/Proofs/A2-QS-CANCEL')
mod = 'ArtinPrimitiveRoots.A2.Proofs.«A2-QS-CANCEL».'
path = root / 'C3Part008.lean'


def cached(path):
    return a.compiled is not None and (a.compiled / path.with_suffix('.olean')).is_file()


if cached(path):
    raise SystemExit(0)
source = (a.overlay / path).read_text()
if source.startswith(f'import {mod}C3TailOrig\n'):
    raise SystemExit(0)
if hashlib.sha256(source.encode()).hexdigest() != 'e12e6ebcd4b4df7c74d18f89d02f9676fad29bbab176d6d676c9bb2b99210a4d':
    p.error(f'unexpected original {path}')
raw = source.splitlines(keepends=True)
imports = []
for suffix, (lo, hi, signature, call) in TAILS.items():
    part = 'C3Tail' + suffix
    helper = root / (part + '.lean')
    if not cached(helper):
        body = textwrap.indent(textwrap.dedent(''.join(raw[lo:hi])), '  ')
        if suffix == 'High':
            body = body.replace('n ^ 2', 'n ^ (2 : ℕ)')
        (a.overlay / helper).write_text(''.join(raw[:37]) + signature + body + '\n' + raw[-1])
    raw[lo:hi] = [call] + [''] * (hi - lo - 1)
    imports.append(f'import {mod}{part}\n')
(a.overlay / path).write_text(''.join(imports + raw))
