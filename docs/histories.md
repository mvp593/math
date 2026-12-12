## van-der-waerden
Every fixed $c < 1/8$, uniform in $r$

For every real $c < 1/8$, [FixedCoefficient.lean](van-der-waerden/Submission/Record/FixedCoefficient.lean) proves $W_r(k) > k^{c k \lfloor\log_2 r\rfloor}$ for all $r \ge 2$ and $k \ge K(c)$. Separating repeated labels from injective words lets one local-lemma step handle the outer coloring (the concrete verifier fraction uses $d = 10^{1300}-7$; $c = 1/8$ remains open).

## matroid-prophet
**{{value}}** of offline optimum

Against an omniscient adversary choosing the arrival order after seeing samples, values, and random bits, the policy guarantees **{{value}}** of the expected offline optimum (up **{{multiple}}×** from the initial benchmark) by comparing reward against a non-independent trimmed candidate set using $53n + 27$ fair bits ([ChenFixedVector.lean](matroid-prophet/Submission/TightCorner/ChenFixedVector.lean)).

## catalan
$\mu(G) \le$ **{{value}}**

Proves $|G - a/b| > b^{-{{value}}}$ for all sufficiently large $b$ and every integer $a$ (down from 270), building on S. Litsey’s CatalanMeasure development. The largest drops came from atom-set expansion, coupled column estimates, and finer angular grids.

## 3sum
Exponent {{value}}

Deterministic word-RAM 3SUM via retuned ternary profiles, query/storage rebalancing, and tighter certified logarithm intervals.

## critical-line-zeros
**{{percent}}%** simple zeros

Unconditionally proves at least $({{value}}) - \varepsilon$ of counted $\zeta(s)$ zeros are simple and on the critical line for large $T$, extending Kristian Muri Knausgård’s and Rafał Wiktorowicz’s (NovaraX) Titan20 certificate to a degree-24 detector space.

## heilbronn-triangle
Every rational $\eta < 1/37778$

For every rational $0 \le \eta < 2/75556 = 1/37778$, [GiraudinFamily.lean](heilbronn-triangle/Submission/GiraudinFamily.lean) constructs $n$ points in the unit square with every triangle of area $\ge c n^{-2+\eta}$. Counting ray partners by residue classes mod $hq$ and retaining the slab-cap factor lifted the limit more than 4× over $4/619517$.

## average-sensitivity
{{value}} $d\sqrt{n}$

Upper bound $C d\sqrt{n}$ on the average sensitivity of degree-$d$ polynomial threshold functions on $\{-1,1\}^n$ ($1 \le d \le n$). A sharper edge estimate cut $C$ from $8/\sqrt{2\pi}$ to $6/\sqrt{2\pi}$.

## block-sensitivity
Exponent **{{value}}**

Separates block sensitivity from sensitivity with exponent $\alpha = 3201/1493 \approx 2.1440$ via a 10-stage periodic Boolean-function family (following three initial finite seed checks).

## unit-distance-grid
**{{value}} edges** ($6 \times 5$ grid)

Reduces the final grid obstruction in the planar unit-distance argument from 32 edges ($8 \times 4$) to 30 edges ($6 \times 5$) via a spanning-tree complement and square independence of distance radicands, building on Rohan Arun’s construction.

## contingency-tables
Inverse gap $\le 152\, d^5$

Upper bound on the inverse spectral gap of the ideal auxiliary chain. A constant cutoff dropped the exponent from $d^{17}$ to $d^5$, and setting $\beta' = 1/(2D)$ cut the prefactor from $1792$ to $152$.

## sidorenko
Offset 17 for $D \ge 29$

Sharpens the residual estimate $-Dd + R \le -D + C$ for the 35-vertex construction from $C = 33$ down to $C = 28$ ($R \le 28d$) and offset 17 at $D \ge 29$.

## directed-sssp
$n\lfloor\log_2 n\rfloor^6$ edges, $O(n\log^7 n)$ time

Raises the binary-heap Dijkstra dispatch threshold (before Bellman–Ford fallback) from $n\log^2 n$ to $n\log^6 n$ edges.
