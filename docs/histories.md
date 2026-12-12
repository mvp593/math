## van-der-waerden
Every fixed real $c < 1/8$, uniformly in the number of colours

For each real $c < 1/8$ the [uniform theorem](van-der-waerden/Submission/Record/FixedCoefficient.lean) gives a threshold $K(c)$ such that for every $k \ge K(c)$ and every $r \ge 2$,

$$W_r(k) > k^{c k \lfloor\log_2 r\rfloor}.$$

Counting repeated labels separately from injective words lets one application of the local lemma handle the outer colouring. The final row uses $d=10^{1300}-7$ for the concrete verifier fraction. The proof leaves the endpoint $1/8$ open.

## matroid-prophet
**{{value}}** of expected offline optimum

The key change was to compare the policy’s reward with almost the entire candidate weight. That comparison set can be dependent even though the selected set must be independent. The [fair-bit theorem](matroid-prophet/Submission/TightCorner/ChenFixedVector.lean) uses 53n + 27 independent bits.

## catalan
Irrationality measure at most **{{value}}**

For all sufficiently large positive integers $b$ and every integer $a$, the proof gives $\lvert G-a/b\rvert>b^{-{{value}}}$. The largest single drop came from expanding by sets of atom labels. Later estimates tightened the determinant using finer angular subdivisions. The proof builds on S. Litsey’s CatalanMeasure development.

## 3sum
Time exponent {{value}}

The deterministic word-RAM algorithm runs in $O(n^p)$ time. The table keeps every decimal place of $p$. The improvements come from retuning the ternary profile, balancing query and storage costs, and tightening the certified logarithm intervals.

## critical-line-zeros
Lower limiting proportion **{{percent}}%**

For each $\varepsilon>0$ and sufficiently large $T$, the fraction of counted zeros that are simple and on the critical line is at least $({{value}})-\varepsilon$. The package integrates [Kristian Muri Knausgård’s certificate](critical-line-zeros/README.md). Changes are in percentage points (pp).

## heilbronn-triangle
Every rational saving $0 \le \eta < 4/619517$

For every rational $0 \le \eta < 4/619517$, the [family theorem](heilbronn-triangle/Submission/GiraudinFamily.lean) gives $n$ points in the unit square with every triangle of area at least $c n^{-2+\eta}$ for all sufficiently large $n$. The table follows the concrete savings in the submissions. Several refinements approach the same limit in Giraudin’s construction.

## average-sensitivity
Coefficient {{value}} multiplying $d\sqrt n$

The average sensitivity of a degree-$d$ polynomial threshold function on the sign cube is at most $C d\sqrt n$ for $1\le d\le n$. A sharper edge estimate cut the coefficient by about a quarter. The other two changes tighten the rational rounding. [Proof lineage and credits](average-sensitivity/NOTICE)

## exact-dft
Exponential coefficient {{value}}

A single planner and solver handle all positive lengths in the exact scalar and index RAM model. The bound includes root selection and preparation.

$$O\!\left(n\sqrt{\log n}\exp\!\left(C\sqrt{\log\log n}\right)\right)$$

The two coefficients agree at the displayed precision. The [exact comparison](exact-dft/Submission/Cube/Refinement.lean) sharpens Joseph Bebel’s cube construction.

## block-sensitivity
Separation exponent **{{value}}**

The first three rows are finite seed inequalities of the form $A^p < B^q$, scored here by $p/q$. The later rows give exponents for families of Boolean functions. The last proof uses the same ten stages as the previous one and strengthens the power comparison at the all-false input.

## unit-distance-grid
**{{value}} edges** in a 6 × 5 grid

A spanning-tree complement preserves the kernel of the bar equations. Square independence of the distance radicands then gives a smaller final obstruction in the planar unit-distance argument, building on Rohan Arun’s construction.

## contingency-tables
Ideal-chain inverse gap ≤ {{value}}

The inverse spectral gap of the **ideal auxiliary chain** is bounded above by $A d^p$. Moving to a constant cutoff reduced the power from 17 to 5. The chart evaluates each formula at the same illustrative dimension.

## sidorenko
Residual $R \le 28d$, offset 17 for $D \ge 29$

For the 35-vertex construction, $C$ is the common threshold and offset in $-Dd+R\le -D+C$ for $D\ge C$ and positive defect $d$. Separate offsets can be smaller. The chart compares offsets at D ≥ 33, while the table also shows improvements at 28, 29 and 30.

## directed-sssp
$n\lfloor\log_2 n\rfloor^6$ edge threshold, $O(n\log^7 n)$ time

Each row gives the log powers after removing the common factor $n$ from the edge threshold and time bound. A larger threshold lets more graphs use binary-heap Dijkstra before the Bellman–Ford fallback. The time allowance grows with it.
