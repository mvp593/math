# Lean 4 Mathematical Bounds

Machine-checked bounds and record proofs by [Max Petersen](https://github.com/mvp593) for [Big O Speedrun](https://bigospeedrun.com/).

## Results

| Problem | Current bound | Progress | History |
|---|---|---|---|
| [Van der Waerden numbers](van-der-waerden/README.md) | Every fixed $c < 1/8$, uniform in $r$ | 1/9 → c < 1/8 | [65 entries](#van-der-waerden) |
| [One-sample matroid prophet](matroid-prophet/README.md) | **1/50000** of offline optimum | 5.11e-10 → 1/50000 (39,101×) | [36 entries](#matroid-prophet) |
| [Catalan’s constant](catalan/README.md) | $\mu(G) \le$ **258.84577081** | 270 → 258.84577081 | [43 entries](#catalan) |
| [Deterministic 3SUM](3sum/README.md) | Exponent 1.920279408184742288378697551909589123 | −3.81e-15 | [18 entries](#3sum) |
| [Simple critical-line zeros](critical-line-zeros/README.md) | **71.5015%** simple zeros | 70.37% → 71.5015% | [7 entries](#critical-line-zeros) |
| [Heilbronn triangle](heilbronn-triangle/README.md) | Every rational $\eta < 1/37778$ | 1/177,022 → η < 1/37,778 (4.7×) | [9 entries](#heilbronn-triangle) |
| [Average sensitivity](average-sensitivity/README.md) | ≈ 2.393653682408596 $d\sqrt{n}$ | 3.1915 → 2.3937 (−25%) | [4 entries](#average-sensitivity) |
| [Block sensitivity](block-sensitivity/README.md) | Exponent **3201/1493** | 2.004 → 2.144 | [6 entries](#block-sensitivity) |
| [Planar unit-distance grid](unit-distance-grid/README.md) | **30 edges** ($6 \times 5$ grid) | 32 → 30 edges | [2 entries](#unit-distance-grid) |
| [Contingency tables](contingency-tables/README.md) | Inverse gap $\le 152\, d^5$ | 30,000 d^17 → 152 d^5 | [4 entries](#contingency-tables) |
| [Sidorenko counterexample](sidorenko/README.md) | Offset 17 for $D \ge 29$ | C = 33 → offset 17 (D ≥ 29) | [7 entries](#sidorenko) |
| [Directed shortest paths](directed-sssp/README.md) | $n\lfloor\log_2 n\rfloor^6$ edges, $O(n\log^7 n)$ time | log^2 → log^6 | [5 entries](#directed-sssp) |

### Other packages

| Problem | Result | Notes |
|---|---|---|
| [Primitive-root primes](primitive-roots/README.md) | Optimal exponent 1 | $\ge c_b x/\log x$ primes in $(x,2x)$ for $b \neq -1, k^2$; [matching obstruction](primitive-roots/SubmissionControls.lean). Credits Rogerhu12. |
| [Snaky](snaky/README.md) | 18 Maker moves | [1,973-card certificate](snaky/Submission.lean) lifting Nándor Sieben’s strategy to $\mathbb{Z}^2$ ([verifier](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813)). |
| [Deterministic integer factoring](integer-factoring/README.md) | $2^{b^{2/3+\varepsilon}}$ steps | Single finite-alphabet TM2 computing the least prime factor of a $b$-bit integer ([Submission.lean](integer-factoring/Submission.lean)). |
| [Busy Beaver and ZFC](busy-beaver-zfc/zf191/README.md) | 191 states | ZF191 (one state fewer than James Chang’s ZF192), assuming arithmetic soundness. |
| [Integers in $\mathbb{Q}$](z-diophantine-in-q/README.md) | Conditional | Checks José Brox’s v45 quartic (257 variables, 3,679 monomials) modulo three explicit premises. |

## Progression

<a name="van-der-waerden"></a>

### Van der Waerden numbers

For every real $c < 1/8$, [FixedCoefficient.lean](van-der-waerden/Submission/Record/FixedCoefficient.lean) proves $W_r(k) > k^{c k \lfloor\log_2 r\rfloor}$ for all $r \ge 2$ and $k \ge K(c)$. Separating repeated labels from injective words lets one local-lemma step handle the outer coloring (the concrete verifier fraction uses $d = 10^{1300}-7$; $c = 1/8$ remains open).

[van-der-waerden/README.md](van-der-waerden/README.md) · [Submission.lean](van-der-waerden/Submission.lean)

![Coefficient c](docs/progress/van-der-waerden.svg)

<details>
<summary>History (65 entries)</summary>

| # | Date | c | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-05 | 1/9 | — | Initial uniform-in-r lower bound (c = 1/9) |
| 2 | 2026-12-05 | 47/400 | +0.0063888889 | Tighten progression-coloring mesh and anchored patterns |
| 3 | 2026-12-09 | 1881/16000 | +6.25e-5 | Retune digit-rank and no-repeat asymptotic parameters |
| 4 | 2026-12-09 | 147/1250 | +3.75e-5 | Further tune digit-rank and no-repeat parameters |
| 5 | 2026-12-09 | 94089/800000 | +1.125e-5 | Further tune digit-rank and no-repeat parameters |
| 6 | 2026-12-09 | 47431/400000 | +0.00096625 | Decouple tail and rich-word bounds |
| 7 | 2026-12-09 | 94961/800000 | +0.00012375 | Tighten global low-light and no-repeat estimates |
| 8 | 2026-12-09 | 192859/1600000 | +0.001835625 | Raise rich fraction to 197/400 |
| 9 | 2026-12-09 | 96919/800000 | +0.000611875 | Raise rich fraction to 99/200 |
| 10 | 2026-12-09 | 242787/2000000 | +0.00024475 | Raise rich fraction to 62/125 |
| 11 | 2026-12-09 | 245267/2000000 | +0.00124 | Raise dimension exponent to 99/200 |
| 12 | 2026-12-09 | 246507/2000000 | +0.00062 | Dimension exponent 199/400, tail exponent 497/1000 |
| 13 | 2026-12-09 | 247251/2000000 | +0.000372 | Dimension exponent 399/800, tail exponent 997/2000 |
| 14 | 2026-12-09 | 495499/4000000 | +0.00024925 | Halve ε (rich fraction 497/1000, deviation 1/3200) |
| 15 | 2026-12-09 | 992489/8000000 | +0.000186375 | Dimension exponent 799/1600, tail exponent 1997/4000 |
| 16 | 2026-12-09 | 3971953/32000000 | +6.240625e-5 | Halve ε (rich fraction 1989/4000, deviation 1/6400) |
| 17 | 2026-12-09 | 7949873/64000000 | +9.3234375e-5 | Dimension exponent 1599/3200, tail exponent 3997/8000 |
| 18 | 2026-12-09 | 15903743/128000000 | +3.1226562e-5 | Halve ε (rich fraction 3979/8000, deviation 1/12800) |
| 19 | 2026-12-09 | 31819423/256000000 | +4.6628906e-5 | Dimension exponent 3199/6400, tail exponent 7997/16000 |
| 20 | 2026-12-10 | 63646843/512000000 | +1.5619141e-5 | Halve ε (rich fraction 7959/16000, deviation 1/25600) |
| 21 | 2026-12-10 | 127317563/1024000000 | +2.3317383e-5 | Dimension exponent 6399/12800, tail exponent 15997/32000 |
| 22 | 2026-12-10 | 254651123/2048000000 | +7.8110352e-6 | Halve ε (rich fraction 15919/32000, deviation 1/51200) |
| 23 | 2026-12-10 | 509350003/4096000000 | +1.1659424e-5 | Dimension exponent 12799/25600, tail exponent 31997/64000 |
| 24 | 2026-12-10 | 1018732003/8192000000 | +3.9058838e-6 | Halve ε (rich fraction 31839/64000, deviation 1/102400) |
| 25 | 2026-12-10 | 2037559523/16384000000 | +5.829895e-6 | Dimension exponent 25599/51200, tail exponent 63997/128000 |
| 26 | 2026-12-10 | 4075183043/32768000000 | +1.9530334e-6 | Halve ε (rich fraction 63679/128000, deviation 1/204800) |
| 27 | 2026-12-10 | 8150557123/65536000000 | +2.9149933e-6 | Dimension exponent 51199/102400, tail exponent 127997/256000 |
| 28 | 2026-12-10 | 16301242243/131072000000 | +9.7653961e-7 | Halve ε (rich fraction 127359/256000, deviation 1/409600) |
| 29 | 2026-12-10 | 32602866563/262144000000 | +1.4575081e-6 | Dimension exponent 102399/204800, tail exponent 255997/512000 |
| 30 | 2026-12-10 | 65205989123/524288000000 | +4.8827553e-7 | Halve ε (rich fraction 254719/512000, deviation 1/819200) |
| 31 | 2026-12-10 | 130412742403/1048576000000 | +7.287569e-7 | Dimension exponent 204799/409600, tail exponent 511997/1024000 |
| 32 | 2026-12-10 | 260825996803/2097152000000 | +2.4413919e-7 | Halve ε (rich fraction 509439/1024000, deviation 1/1638400) |
| 33 | 2026-12-10 | 521653521923/4194304000000 | +3.6437917e-7 | Dimension exponent 409599/819200, tail exponent 1023997/2048000 |
| 34 | 2026-12-10 | 1043308067843/8388608000000 | +1.2206995e-7 | Halve ε (rich fraction 1018879/2048000, deviation 1/3276800) |
| 35 | 2026-12-10 | 2086619192323/16777216000000 | +1.8218976e-7 | Dimension exponent 819199/1638400, tail exponent 2047997/4096000 |
| 36 | 2026-12-11 | 4173240432643/33554432000000 | +6.1035067e-8 | Halve ε to 1/6553600, γ = 2037759/4096000 |
| 37 | 2026-12-11 | 4192110677001/33554432000000 | +0.00056237711 | Tighten η to 1/(10⁴D), γ = 2046973/4096000 |
| 38 | 2026-12-11 | 4193994834241/33554432000000 | +5.6152261e-5 | Tighten η to 1/(10⁵D), γ = 2047893/4096000 |
| 39 | 2026-12-11 | 4194187345959/33554432000000 | +5.7372963e-6 | Tighten η to 1/(10⁶D), γ = 2047987/4096000 |
| 40 | 2026-12-11 | 20971339382979/167772160000000 | +2.4e-6 | Tighten μ to 10⁻⁷ |
| 41 | 2026-12-11 | 20971441782829/167772160000000 | +6.1035067e-7 | Tighten η to 1/(10⁷D), γ = 2047997/4096000 |
| 42 | 2026-12-11 | 4194290400467055001/33554432000000000000 | +6.0913004e-8 | Halve ε to 1/13107200, γ = b = 2047997499/4096000000 |
| 43 | 2026-12-11 | 4194292423888584013/33554432000000000000 | +6.0302661e-8 | Decouple γ (2047998487/4096000000) from b |
| 44 | 2026-12-11 | 4194294983886692763/33554432000000000000 | +7.6293889e-8 | Raise dimension exponent to 1638399/3276800 |
| 45 | 2026-12-11 | 4194296261837748651/33554432000000000000 | +3.8085909e-8 | Raise dimension exponent to 3276799/6553600 |
| 46 | 2026-12-11 | 4194296761549595663/33554432000000000000 | +1.4892574e-8 | Halve ε to 1/26214400 |
| 47 | 2026-12-11 | 4194298774815515663/33554432000000000000 | +6e-8 | Tighten μ to 1/2.5×10⁷, δ = 10⁻⁹ |
| 48 | 2026-12-11 | 4194299417887117197/33554432000000000000 | +1.9165027e-8 | Raise dimension exponent to 6553599/13107200 |
| 49 | 2026-12-11 | 4194301306142828611/33554432000000000000 | +5.6274405e-8 | Raise C_reg to 10⁸, block fraction 19999999/20000000 |
| 50 | 2026-12-11 | 4194301551902791051/33554432000000000000 | +7.3242176e-9 | Halve ε to 1/52428800 |
| 51 | 2026-12-11 | 4194301871390755639/33554432000000000000 | +9.5214833e-9 | Raise dimension exponent to 13107199/26214400 |
| 52 | 2026-12-11 | 4194301994270746219/33554432000000000000 | +3.6621091e-9 | Halve ε to 1/104857600 |
| 53 | 2026-12-11 | 4194302154014733193/33554432000000000000 | +4.7607418e-9 | Raise dimension exponent to 26214399/52428800 |
| 54 | 2026-12-11 | 12582907133132839579/100663296000000000000 | +6.6666667e-9 | Tighten μ to 1/3×10⁷ |
| 55 | 2026-12-11 | 12582907673804818723/100663296000000000000 | +5.3710935e-9 | Raise C_reg to 10⁹ |
| 56 | 2026-12-11 | 12582907907276809717/100663296000000000000 | +2.3193358e-9 | Halve ε to 1/209715200 with decoupled γ |
| 57 | 2026-12-11 | 12582908140748805043/100663296000000000000 | +2.3193359e-9 | Raise dimension exponent to 52428799/104857600 |
| 58 | 2026-12-11 | 4194303496519681681/33554432000000000000 | +2.3333333e-8 | Tighten μ to 10⁻⁸, δ = 10⁻¹⁰ |
| 59 | 2026-12-11 | 4194303798509569681/33554432000000000000 | +9e-9 | Tighten μ to 10⁻⁹, δ = 10⁻¹¹ |
| 60 | 2026-12-11 | 4194303814893569353/33554432000000000000 | +4.8828124e-10 | Halve ε to 1/419430400 |
| 61 | 2026-12-11 | 4194303855853568693/33554432000000000000 | +1.2207031e-9 | Raise dimension exponent to 104857599/209715200 |
| 62 | 2026-12-11 | 4194303886052557493/33554432000000000000 | +9e-10 | Tighten μ to 10⁻¹⁰, δ = 10⁻¹² |
| 63 | 2026-12-11 | 4194303906532557163/33554432000000000000 | +6.1035155e-10 | Raise dimension exponent to 209715199/419430400 |
| 64 | 2026-12-11 | 4194303967198445607/33554432000000000000 | +1.8079844e-9 | Joint parameter push (ε = 1/3355443200, μ = 10⁻¹²) |
| 65 | 2026-12-12 | **(d − 1)/(8d)** | +9.775625e-10 | General theorem for all c < 1/8 via anchored repeat counts and one outer LLL |

</details>

<a name="matroid-prophet"></a>

### One-sample matroid prophet

Against an omniscient adversary choosing the arrival order after seeing samples, values, and random bits, the policy guarantees **1/50000** of the expected offline optimum (up **39,101×** from the initial benchmark) by comparing reward against a non-independent trimmed candidate set using $53n + 27$ fair bits ([ChenFixedVector.lean](matroid-prophet/Submission/TightCorner/ChenFixedVector.lean)).

[matroid-prophet/README.md](matroid-prophet/README.md) · [Submission.lean](matroid-prophet/Submission.lean)

![Fraction of expected optimum](docs/progress/matroid-prophet.svg)

<details>
<summary>History (36 entries)</summary>

| # | Date | ratio | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-04 | ≈ 5.114935688795e-10 | — | Initial formalized benchmark |
| 2 | 2026-12-04 | ≈ 5.1152283934441e-10 | +2.9270465e-14 | Retune maximum branch |
| 3 | 2026-12-04 | ≈ 5.1153454753038e-10 | +1.1708186e-14 | Fine-grid maximum branch |
| 4 | 2026-12-09 | ≈ 5.1155021497506e-10 | +1.5667445e-14 | Raise κ from 164 to 165 |
| 5 | 2026-12-09 | ≈ 5.1396333039051e-10 | +2.4131154e-12 | Expand to 512 phases (θ = 517/512) |
| 6 | 2026-12-09 | ≈ 5.15160165981e-10 | +1.1968356e-12 | Expand to 1,024 phases |
| 7 | 2026-12-09 | ≈ 5.15751473971e-10 | +5.9130799e-13 | Expand to 2,048 phases |
| 8 | 2026-12-09 | ≈ 5.1603469117e-10 | +2.832172e-13 | Expand to 4,096 phases |
| 9 | 2026-12-09 | ≈ 5.16164102755e-10 | +1.2941158e-13 | Expand to 16,384 phases |
| 10 | 2026-12-09 | ≈ 5.16274659052e-10 | +1.105563e-13 | Weighted branch probability at 16,384 phases |
| 11 | 2026-12-09 | ≈ 5.16311962198e-10 | +3.7303146e-14 | Expand to 32,768 phases (Fin15×Fin11 layout) |
| 12 | 2026-12-09 | ≈ 5.16330611351e-10 | +1.8649153e-14 | Expand to 65,536 phases |
| 13 | 2026-12-09 | ≈ 5.16339935323e-10 | +9.323972e-15 | Expand to 131,072 phases |
| 14 | 2026-12-09 | ≈ 5.16344597157e-10 | +4.661834e-15 | Expand to 262,144 phases |
| 15 | 2026-12-09 | ≈ 5.16346928037e-10 | +2.33088e-15 | Expand to 524,288 phases |
| 16 | 2026-12-09 | ≈ 5.16348093467e-10 | +1.16543e-15 | Expand to 1,048,576 phases |
| 17 | 2026-12-10 | ≈ 5.1634867618e-10 | +5.82713e-16 | Expand to 2,097,152 phases |
| 18 | 2026-12-10 | ≈ 5.16348967536e-10 | +2.91356e-16 | Expand to 4,194,304 phases |
| 19 | 2026-12-10 | ≈ 5.16349113214e-10 | +1.45678e-16 | Expand to 8,388,608 phases |
| 20 | 2026-12-10 | ≈ 5.16349186052e-10 | +7.2838e-17 | Expand to 16,777,216 phases |
| 21 | 2026-12-10 | ≈ 5.16535396818e-10 | +1.8621077e-13 | Continuous re-optimization (κ = 165, D = 79/16) |
| 22 | 2026-12-11 | ≈ 5.1664903071e-10 | +1.1363389e-13 | Sharpen cubic-log prefactor |
| 23 | 2026-12-11 | ≈ 5.1666958159e-10 | +2.055088e-14 | Retune δ_p and rational parameters |
| 24 | 2026-12-11 | ≈ 5.1667118007e-10 | +1.59848e-15 | Tighten activation bound |
| 25 | 2026-12-11 | ≈ 7.7279617775e-10 | +2.56125e-10 | Own-guard parity halving (+49.6%) |
| 26 | 2026-12-11 | ≈ 1.03297188798e-9 | +2.6017571e-10 | Both-halved guard loss and doubled t |
| 27 | 2026-12-11 | ≈ 1.03297354048e-9 | +1.6525e-15 | Raise anchor to 139.4211 |
| 28 | 2026-12-11 | ≈ 1.032973690688e-9 | +1.50208e-16 | Expand to 2²⁵ phases, anchor 139.42120 |
| 29 | 2026-12-11 | ≈ 1.033035050304e-9 | +6.1359616e-14 | 8-bit H block (h = 193/256) |
| 30 | 2026-12-11 | ≈ 1.735764e-9 | +7.0272895e-10 | Certificate counting (165^j) and multiplicity excess |
| 31 | 2026-12-12 | 1/5000000 | +1.9826424e-7 | Robust rank and retrospective deletion (115× jump) |
| 32 | 2026-12-12 | 1/1000000 | +8e-7 | Count exits robust to focal guards (5× jump) |
| 33 | 2026-12-12 | 3/2000000 | +5e-7 | Refunded residual witnesses |
| 34 | 2026-12-12 | 1/500000 | +5e-7 | Sparse rank proxies |
| 35 | 2026-12-12 | 3/800000 | +1.75e-6 | Exponential moments under a changed measure |
| 36 | 2026-12-12 | **1/50000** | +1.625e-5 | Non-independent trimmed benchmark (53× jump) |

</details>

<a name="catalan"></a>

### Catalan’s constant

Proves $|G - a/b| > b^{-258.84577081}$ for all sufficiently large $b$ and every integer $a$ (down from 270), building on S. Litsey’s CatalanMeasure development. The largest drops came from atom-set expansion, coupled column estimates, and finer angular grids.

[catalan/README.md](catalan/README.md) · [Submission.lean](catalan/Submission.lean)

![Irrationality measure upper bound](docs/progress/catalan.svg)

<details>
<summary>History (43 entries)</summary>

| # | Date | μ(G) | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-01 | 270 | — | Initial Lean formalization (μ ≤ 270) |
| 2 | 2026-12-01 | 269.781962 | −0.218038 | Sharper Route I measure estimate |
| 3 | 2026-12-01 | 269.78163755 | −0.00032445 | Sharper content bound |
| 4 | 2026-12-01 | 269.78126371055721 | −0.00037383944 | Refined HCirc circle estimate |
| 5 | 2026-12-01 | 267.82628085 | −1.9549829 | Port to Lean 4.34.1 with tighter certificate |
| 6 | 2026-12-09 | 267.68 | −0.14628085 | Refined ShiftedContour certificate |
| 7 | 2026-12-09 | 267.64 | −0.04 | Kernel-checked ShiftedContour certificates |
| 8 | 2026-12-09 | 267.59 | −0.05 | Dyadic contour radius 225/256 |
| 9 | 2026-12-09 | 267.58 | −0.01 | 4,096-cell ShiftedContour grid |
| 10 | 2026-12-09 | 267.56 | −0.02 | Literal contour radius 22/25 |
| 11 | 2026-12-10 | 267.47 | −0.09 | Raise KK to 285, tighter intercept cap, lower σ |
| 12 | 2026-12-10 | 267.46 | −0.01 | Tighten algebraic upper products and lower σ |
| 13 | 2026-12-11 | 267.45 | −0.01 | Lower σ to 33680 |
| 14 | 2026-12-11 | 267.44 | −0.01 | Tighter cap (89) and σ = 33658 |
| 15 | 2026-12-11 | 267.43 | −0.01 | Raise KK to 294, fractional cap, σ = 336450 |
| 16 | 2026-12-11 | 267.42 | −0.01 | Raise KK to 297, 8,192-cell ψ grid, σ = 336400 |
| 17 | 2026-12-11 | 267.41 | −0.01 | Raise KK to 303, 32,768-cell grid |
| 18 | 2026-12-12 | 263.5 | −3.91 | Atom-set expansion and cubic node comparison (−3.91) |
| 19 | 2026-12-12 | 262.99 | −0.51 | Retain contour powers with rational transport |
| 20 | 2026-12-12 | 262.68 | −0.31 | Split on empirical quadratic moment |
| 21 | 2026-12-12 | 262.43 | −0.25 | Paired residual determinant basis and cubic moment split |
| 22 | 2026-12-12 | 261.48 | −0.95 | Common Chebyshev row correction and four integer square certificates |
| 23 | 2026-12-12 | 259.97 | −1.51 | Coupled column estimates and compensated anchor (−1.51) |
| 24 | 2026-12-12 | 259.856343 | −0.113657 | Dual test point and optimized signed slope |
| 25 | 2026-12-12 | 259.24 | −0.616343 | Convex radial interpolation and degree-16 compensated trial |
| 26 | 2026-12-12 | 258.98 | −0.26 | Adaptive midpoint bounds and degree-24 radial trial |
| 27 | 2026-12-12 | 258.923 | −0.057 | 21/25 direct tail estimate |
| 28 | 2026-12-12 | 258.92 | −0.003 | Lower determinant branch prices to certified minima |
| 29 | 2026-12-12 | 258.9 | −0.02 | Double angular cells in Tri/Rad/Pair certificates |
| 30 | 2026-12-12 | 258.89 | −0.01 | Second grid doubling (8,192/4,096 cells) and square slack spend |
| 31 | 2026-12-12 | 258.88 | −0.01 | Spend square slack at both levels, raise U to 22801×10⁻⁸ |
| 32 | 2026-12-12 | 258.87 | −0.01 | Third grid doubling (16,384/8,192 cells) and tighter row squares |
| 33 | 2026-12-12 | 258.86 | −0.01 | Fourth grid doubling (32,768/16,384 cells), caps 65.90 ppm |
| 34 | 2026-12-12 | 258.85 | −0.01 | Regenerate ColUnit L plan (−0.5 ppm column cuts), U = 22946×10⁻⁸ |
| 35 | 2026-12-12 | 258.848 | −0.002 | Further column cuts (−0.12 ppm), U = 22958×10⁻⁸ |
| 36 | 2026-12-12 | 258.847 | −0.001 | Fifth Tri grid doubling (65,536 cells), med rate 9.572 |
| 37 | 2026-12-12 | 258.846587 | −0.000413 | Tighten fraction to exact payment floor of existing certificates |
| 38 | 2026-12-12 | 258.84658607 | −9.3e-7 | Tighten to 10⁻⁸-grid ceiling of payment floor |
| 39 | 2026-12-12 | 258.8465838 | −2.27e-6 | Sharper log 2 certificate (N = 50 series) raising decay ceiling |
| 40 | 2026-12-12 | 258.84611279 | −0.00047101 | Raise caps 6595→6597, U = 22961×10⁻⁸, regenerate Far wPq |
| 41 | 2026-12-12 | 258.84595579 | −0.000157 | Raise U to 22962×10⁻⁸, shift Far zs by D/10⁸ |
| 42 | 2026-12-12 | 258.84579878 | −0.00015701 | Raise U to 22963×10⁻⁸ at caps 6597 |
| 43 | 2026-12-12 | **258.84577081** | −2.797e-5 | Tangent step on σ₀, U = 22964×10⁻⁸, recenter plain center |

</details>

<a name="3sum"></a>

### Deterministic 3SUM

Deterministic word-RAM 3SUM via retuned ternary profiles, query/storage rebalancing, and tighter certified logarithm intervals.

[3sum/README.md](3sum/README.md) · [Submission.lean](3sum/Submission.lean)

![Word-RAM exponent](docs/progress/3sum.svg)

<details>
<summary>History (18 entries)</summary>

| # | Date | exponent | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-11-28 | 1.9202794081847461 | — | Initial formalized deterministic word-RAM exponent |
| 2 | 2026-12-09 | 1.9202794081847452 | −9e-16 | Tighten bank/query log intervals to 10⁻²¹ grid |
| 3 | 2026-12-09 | 1.9202794081847448 | −4e-16 | Retune ternary profile, cut, and Gibbs parameters |
| 4 | 2026-12-09 | 1.9202794081847438 | −1e-15 | Lower certificate to provable floor at retuned parameters |
| 5 | 2026-12-09 | 1.9202794081847436 | −2e-16 | Finer N = 3×10¹⁷ count grid at continuous optimum |
| 6 | 2026-12-09 | 1.920279408184743502419904 | −9.7580096e-17 | Refine certificate grid to 10⁻²⁴ |
| 7 | 2026-12-10 | 1.920279408184743502419752736278 | −1.5126372e-22 | Refine certificate grid to 10⁻³⁰ |
| 8 | 2026-12-10 | 1.920279408184742863492797424878 | −6.3892696e-16 | Retune counts and cut at N = 3×10¹⁷ to continuous optimum |
| 9 | 2026-12-10 | 1.92027940818474285826707550442 | −5.2257219e-18 | Joint (y, z, cut) retune |
| 10 | 2026-12-10 | 1.920279408184742855312518188851 | −2.9545573e-18 | Re-retune counts via pattern search and integer scan |
| 11 | 2026-12-10 | 1.920279408184742855312518187615727357 | −1.2352726e-27 | Refine certificate grid to 10⁻³⁶ |
| 12 | 2026-12-10 | 1.920279408184742852448318176341826334 | −2.8642e-18 | Joint (y, z, cut) rebalance on 10⁻³⁶ grid |
| 13 | 2026-12-11 | 1.920279408184742849641292904807179067 | −2.8070253e-18 | Re-retune counts at updated (y, z) |
| 14 | 2026-12-11 | 1.92027940818474284691570261657151109 | −2.7255903e-18 | Rebalance (y, z, cut) |
| 15 | 2026-12-11 | 1.920279408184742846885400872459526381 | −3.0301744e-20 | Re-retune counts at updated (y, z) |
| 16 | 2026-12-12 | 1.920279408184742288403791585557320201 | −5.5848161e-16 | ○ Import Noah Stokes’s joint parameters and tighten certificate chain |
| 17 | 2026-12-12 | 1.920279408184742288379071690332879331 | −2.4719895e-20 | Balance τ to τ* (+4,601 cut units) at joint optimum |
| 18 | 2026-12-12 | **1.920279408184742288378697551909589123** | −3.7413842e-22 | Narrow interval certificate boxes to 10⁻²⁷ |

</details>

<a name="critical-line-zeros"></a>

### Simple critical-line zeros

Unconditionally proves at least $(5586051644223/7812500000000) - \varepsilon$ of counted $\zeta(s)$ zeros are simple and on the critical line for large $T$, extending Kristian Muri Knausgård’s and Rafał Wiktorowicz’s (NovaraX) Titan20 certificate to a degree-24 detector space.

[critical-line-zeros/README.md](critical-line-zeros/README.md) · [Submission.lean](critical-line-zeros/Submission.lean)

![Lower bound on the limiting proportion](docs/progress/critical-line-zeros.svg)

| # | Date | proportion | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-06 | 19/27 | — | Initial unconditional Lean proof (19/27 ≈ 70.37%) |
| 2 | 2026-12-10 | 276640/392159 | +0.172445 pp | ○ Import Kristian Muri Knausgård’s 71.338% certificate (split into 33 parts) |
| 3 | 2026-12-11 | 35669/50000 | +0.795184 pp | ○ Expose full Knausgård 35669/50000 bound in Race.bound |
| 4 | 2026-12-12 | 143002679/200000000 | +0.16334 pp | ○ Import Knausgård’s Titan20 certificate + degree-16 detector extension |
| 5 | 2026-12-12 | 357507304417251/500000000000000 | +0.000121383 pp | ○ Import Rafał Wiktorowicz’s (NovaraX) re-rounded Titan20 factors + degree-16 extension |
| 6 | 2026-12-12 | 89376826109917/125000000000000 | +4.4834e-9 pp | Tighten degree-16 orthogonal projection gain |
| 7 | 2026-12-12 | **5586051644223/7812500000000** | +1.58121e-7 pp | Degree-24 detector extension of NovaraX Titan20 |

### Heilbronn triangle

For every rational $0 \le \eta < 2/75556 = 1/37778$, [GiraudinFamily.lean](heilbronn-triangle/Submission/GiraudinFamily.lean) constructs $n$ points in the unit square with every triangle of area $\ge c n^{-2+\eta}$. Counting ray partners by residue classes mod $hq$ and retaining the slab-cap factor lifted the limit more than 4× over $4/619517$.

[heilbronn-triangle/README.md](heilbronn-triangle/README.md) · [Submission.lean](heilbronn-triangle/Submission.lean)

![Power saving η](docs/progress/heilbronn-triangle.svg)

<details>
<summary>History (9 entries)</summary>

| # | Date | η | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-05 | 1/177022 | — | Formalize Giraudin's 1/177,022 saving |
| 2 | 2026-12-05 | 2097152/371240992769 | +1.5955717e-11 | Tune Giraudin's exponent (limit 2/354,043) |
| 3 | 2026-12-09 | 2097152/324810202369 | +8.0751463e-7 | Top digit design κ: 7→6 (limit 2/309,763) |
| 4 | 2026-12-09 | 1099511627776/170294010177543425 | +3.0787052e-12 | Raise M from 2²¹ to 2⁴⁰ |
| 5 | 2026-12-09 | 1125899906842624/174381066421646023937 | +5.8664436e-18 | Raise M from 2⁴⁰ to 2⁵⁰ |
| 6 | 2026-12-09 | 1152921504606846976/178566212015765370068225 | +5.7289489e-21 | Raise M from 2⁵⁰ to 2⁶⁰ |
| 7 | 2026-12-10 | 4611686018427387904/714254471769520018650107 | +9.379717e-11 | Divide lift box by r³ (limit 4/619,517) |
| 8 | 2026-12-12 | 1/37779 | +2.0013089e-5 | ○ Import pompompur-in’s (#350) slab-cap + ray-partner counting (1/37,779) |
| 9 | 2026-12-12 | **2305843009213693952/87110137202074930194211** | +7.0066525e-10 | Push concrete saving just below 2/75,556 (= 1/37,778) limit |

</details>

### Average sensitivity

Upper bound $C d\sqrt{n}$ on the average sensitivity of degree-$d$ polynomial threshold functions on $\{-1,1\}^n$ ($1 \le d \le n$). A sharper edge estimate cut $C$ from $8/\sqrt{2\pi}$ to $6/\sqrt{2\pi}$.

[average-sensitivity/README.md](average-sensitivity/README.md) · [Submission.lean](average-sensitivity/Submission.lean)

![Coefficient of d√n](docs/progress/average-sensitivity.svg)

| # | Date | C | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-09 | ≈ 3.191538243211461 | — | 45-digit π bound (8/√(2π)) |
| 2 | 2026-12-09 | ≈ 3.191538243211461 | −9.3130951e-38 | 60-digit π bound (50-digit rational ceiling) |
| 3 | 2026-12-09 | ≈ 2.393653682408596 | −0.79788456 | ○ Apply Giraudin’s 3/2 edge factor (−25%, down to 6/√(2π)) |
| 4 | 2026-12-09 | **≈ 2.393653682408596** | −4.821301e-41 | Optimal 40-digit rational ceiling of 6/√(2π) |

### Block sensitivity

Separates block sensitivity from sensitivity with exponent $\alpha = 3201/1493 \approx 2.1440$ via a 10-stage periodic Boolean-function family (following three initial finite seed checks).

[block-sensitivity/README.md](block-sensitivity/README.md) · [Submission.lean](block-sensitivity/Submission.lean)

![Separation exponent](docs/progress/block-sensitivity.svg)

| # | Date | α | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-10 | 501/250 | — | Four-profile finite seed (α > 2.004) |
| 2 | 2026-12-10 | 228/113 | +0.013699115 | Seed II: strictness (tc = 15) and power-bound labeling (r = 79) |
| 3 | 2026-12-10 | 216/107 | +0.00099247374 | Seed III: initial side-zero d + 1, optimized (M, r, d) |
| 4 | 2026-12-10 | 2.1303 | +0.11160841 | 4-stage coupled LLL construction (family theorem, α > 2.1303) |
| 5 | 2026-12-10 | 2.144 | +0.0137 | 10-stage rank-profile periodic construction (α > 2.144) |
| 6 | 2026-12-10 | **3201/1493** | +5.3583389e-6 | Stronger power inequality at all-false input (3201/1493) |

<a name="unit-distance-grid"></a>

### Planar unit-distance grid

Reduces the final grid obstruction in the planar unit-distance argument from 32 edges ($8 \times 4$) to 30 edges ($6 \times 5$) via a spanning-tree complement and square independence of distance radicands, building on Rohan Arun’s construction.

[unit-distance-grid/README.md](unit-distance-grid/README.md) · [Submission.lean](unit-distance-grid/Submission.lean)

![Edges in the final obstruction](docs/progress/unit-distance-grid.svg)

| # | Date | edges | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-03 | 32 | — | Initial 8 × 4 grid obstruction (32 edges) |
| 2 | 2026-12-05 | **30** | −2 | ○ 6 × 5 grid via Rohan Arun’s PR #3 spanning-tree kernel and square independence (30 edges) |

### Contingency tables

Upper bound on the inverse spectral gap of the ideal auxiliary chain. A constant cutoff dropped the exponent from $d^{17}$ to $d^5$, and setting $\beta' = 1/(2D)$ cut the prefactor from $1792$ to $152$.

[contingency-tables/README.md](contingency-tables/README.md) · [Submission.lean](contingency-tables/Submission.lean)

![Inverse gap bound at d = 100](docs/progress/contingency-tables.svg)

| # | Date | inverse gap | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-09 | 30,000 d^17 | — | Initial ideal auxiliary-chain bound (30,000 d¹⁷) |
| 2 | 2026-12-10 | 20,400 d^17 | Factor −9,600 | Sharper refined-constant envelope (51/200) |
| 3 | 2026-12-10 | 1,792 d^5 | Power −12, factor 20400 → 1792 | Constant cutoff U = 2 (cuts exponent from 17 to 5) |
| 4 | 2026-12-10 | **152 d^5** | Factor −1,640 | Set β' = 1/(2D) and acceptance 99/101 (cuts prefactor 1,792 → 152) |

<a name="sidorenko"></a>

### Sidorenko counterexample

Sharpens the residual estimate $-Dd + R \le -D + C$ for the 35-vertex construction from $C = 33$ down to $C = 28$ ($R \le 28d$) and offset 17 at $D \ge 29$.

[sidorenko/README.md](sidorenko/README.md) · [Audit.lean](sidorenko/Audit.lean)

![Offset valid for D ≥ 33](docs/progress/sidorenko.svg)

| # | Date | residual estimate | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-03 | C = 33 | — | Initial 35-vertex residual estimate (C = 33) |
| 2 | 2026-12-04 | C = 29 • offset 22 at D ≥ 29 | C drops by 4 | Lower threshold C to 29 (offset 22 at D ≥ 29) |
| 3 | 2026-12-04 | C = 28 • offsets 27 at D ≥ 28 and 20 at D ≥ 29 | C drops by 1 | Lower threshold C to 28 (offsets 27 at D ≥ 28, 20 at D ≥ 29) |
| 4 | 2026-12-09 | Offset 17 at D ≥ 30 | 20 → 17 at D ≥ 30 | Offset 17 at D ≥ 30 via R ≤ 30d − 13 |
| 5 | 2026-12-10 | Offset 26 at D ≥ 28 | 27 → 26 at D ≥ 28 | Combined-model offset 26 at D ≥ 28 via R ≤ 28d − 2 |
| 6 | 2026-12-11 | Offset 24 at D ≥ 28 | 26 → 24 at D ≥ 28 | Swap last pairs (6,7) before (5,7) for offset 24 at D ≥ 28 |
| 7 | 2026-12-11 | **Offset 17 at D ≥ 29** | 20 → 17 at D ≥ 29 | 116-branch combined budget gives offset 17 at D ≥ 29 |

<a name="directed-sssp"></a>

### Directed shortest paths

Raises the binary-heap Dijkstra dispatch threshold (before Bellman–Ford fallback) from $n\log^2 n$ to $n\log^6 n$ edges.

[directed-sssp/README.md](directed-sssp/README.md) · [Submission.lean](directed-sssp/Submission.lean)

![Log power in the edge threshold](docs/progress/directed-sssp.svg)

| # | Date | threshold / time | Δ | What changed |
|---:|---|---:|---:|---|
| 1 | 2026-12-09 | log^2 / log^3 | — | Squared log threshold for binary-heap Dijkstra dispatch |
| 2 | 2026-12-09 | log^3 / log^4 | Both powers +1 | Raise dispatch threshold to n log³ n |
| 3 | 2026-12-09 | log^4 / log^5 | Both powers +1 | Raise dispatch threshold to n log⁴ n |
| 4 | 2026-12-09 | log^5 / log^6 | Both powers +1 | Raise dispatch threshold to n log⁵ n |
| 5 | 2026-12-09 | **log^6 / log^7** | Both powers +1 | Raise dispatch threshold to n log⁶ n |

## Build & Cite

Each directory is a self-contained Lean 4 package (see its README for the pinned toolchain, Mathlib revision, and upstream credits). Most expose the scored theorem in `Submission.lean`:

```sh
cd <problem>
lake exe cache get && lake build
```

Browse `main` for the full collection; per-problem branches exist only for verifiers that require package files at the repository root.

Original work is licensed under [Apache 2.0](LICENSE) (see [NOTICE](NOTICE) and [CITATION.cff](CITATION.cff)); upstream files retain their own licenses. Please credit Max Petersen ([@mvp593](https://github.com/mvp593)) and the upstream authors named in each package.
