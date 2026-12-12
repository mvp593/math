# Mathematical bounds and Lean 4 proofs

**[Max Petersen](https://github.com/mvp593)** · [Big O Speedrun](https://bigospeedrun.com/) · [Proof index](#proof-index) · [Result histories](#result-histories) · [Reproduce and cite](#reproduce-and-cite)

**18 problems** · **176 improvements and extensions** across **13 tracked histories** · Updated 2026-12-12

## Highlights

- **[One sample per element](#matroid-prophet).** The matroid policy guarantees about **39,101×** the expected reward fraction of the first certificate here. Even an adversary who sees the samples, live values and random seed can choose the arrival order.
- **[Every fixed coefficient below 1/8](#van-der-waerden).** A sequence of 64 refinements starting at 1/9 led to a single theorem for all real $c < 1/8$. For each such $c$, one threshold works across every number of colours.
- **[Catalan’s constant](#catalan).** The upper bound on the irrationality measure fell from **270 to 258.87**. The proof also excludes rational approximations at the endpoint itself for all sufficiently large denominators.

![Cumulative milestones in the tracked histories, from 2026-11-28 to 2026-12-12](docs/progress/overview.svg)

> **Browse `main` for the full collection.** Each problem branch is intended to mirror its folder on `main`. The branches exist only because some verifiers require the package files at the repository root.

## Proof index

Each problem name opens its proof package. The history links lead to dated bounds, changes and the exact commits behind them.

| Problem | Result in this repository | History |
|---|---|---:|
| [Van der Waerden numbers](van-der-waerden/README.md) | Every fixed real $c < 1/8$, uniformly in the number of colours | [65 entries](#van-der-waerden) |
| [One-sample matroid prophet](matroid-prophet/README.md) | **1/50000** of expected offline optimum | [36 entries](#matroid-prophet) |
| [Catalan’s constant](catalan/README.md) | Irrationality measure at most **258.87** | [32 entries](#catalan) |
| [Deterministic 3SUM](3sum/README.md) | Time exponent 1.920279408184742288403791585557320201 | [16 entries](#3sum) |
| [Simple critical-line zeros](critical-line-zeros/README.md) | Lower limiting proportion **71.338%** | [3 entries](#critical-line-zeros) |
| [Heilbronn triangle](heilbronn-triangle/README.md) | Every rational saving $0 \le \eta < 4/619517$ | [7 entries](#heilbronn-triangle) |
| [Average sensitivity](average-sensitivity/README.md) | Coefficient ≈ 2.393653682408596 multiplying $d\sqrt n$ | [4 entries](#average-sensitivity) |
| [Exact DFT](exact-dft/README.md) | Exponential coefficient ≈ 2.207592185297429 | [2 entries](#exact-dft) |
| [Block sensitivity](block-sensitivity/README.md) | Separation exponent **3201/1493** | [6 entries](#block-sensitivity) |
| [Planar unit-distance grid](unit-distance-grid/README.md) | **30 edges** in a 6 × 5 grid | [2 entries](#unit-distance-grid) |
| [Contingency tables](contingency-tables/README.md) | Ideal-chain inverse gap ≤ 152 d^5 | [4 entries](#contingency-tables) |
| [Sidorenko counterexample](sidorenko/README.md) | Residual $R \le 28d$, offset 17 for $D \ge 29$ | [7 entries](#sidorenko) |
| [Directed shortest paths](directed-sssp/README.md) | $n\lfloor\log_2 n\rfloor^6$ edge threshold, $O(n\log^7 n)$ time | [5 entries](#directed-sssp) |

### Other proof packages

- **[Primitive-root primes](primitive-roots/README.md) · optimal exponent.** For each integer base other than −1 or a perfect square, sufficiently large intervals $(x,2x)$ contain at least $c_b x/\log x$ such primes. The [matching obstruction](primitive-roots/SubmissionControls.lean) excludes every exponent below 1. The package credits Rogerhu12 for the leaderboard result.
- **[Snaky](snaky/README.md) · 18 Maker moves.** A [1,973-card certificate](snaky/Submission.lean) carries Nándor Sieben’s strategy to the infinite square lattice. The proof handles Breaker replies outside the region used to generate the cards. [Verifier report](https://github.com/bigospeedrun/verifier/issues/240#issuecomment-7368991813)
- **[Deterministic integer factoring](integer-factoring/README.md) · one Turing machine.** A finite-alphabet TM2 machine computes the least prime factor of a binary input in at most $2^{b^{2/3+\varepsilon}}$ steps for every $\varepsilon>0$ and sufficiently large bit length $b$. [Theorem](integer-factoring/Submission.lean)
- **[Busy Beaver and ZFC](busy-beaver-zfc/zf191/README.md) · 191 states.** ZF191 removes one state from James Chang’s ZF192. The independence argument assumes arithmetic soundness. The package includes [Lean certificates](busy-beaver-zfc/zf191/kernel/BlankFrame.lean), a [machine table](busy-beaver-zfc/zf191/zf191.tm) and an independent auditor. Smaller machines are known.
- **[Integers in the rationals](z-diophantine-in-q/README.md) · conditional.** The formalization checks José Brox’s v45 quartic with **257 variables and 3,679 monomials**. The defining equivalence still depends on three explicit mathematical premises.

## Result histories

The first row of each table is the repository baseline. Each subsequent row records a new bound, a stronger certificate or a wider range. Dates come from Git commits. Repackaging, repeated scores and branch mirrors count once. The totals describe this repository’s progress, independent of leaderboard rank or verifier acceptance.

Changes compare consecutive entries in the units shown. The calculations use [exact rational values](docs/results.csv) before rounding. For example, `3e-20` means $3\times10^{-20}$. The horizontal axis in each problem chart matches the numbered rows below it. Expand the longer tables to see every date, value and commit.

<a name="van-der-waerden"></a>

### Van der Waerden numbers

For each real $c < 1/8$ the [uniform theorem](van-der-waerden/Submission/Record/FixedCoefficient.lean) gives a threshold $K(c)$ such that for every $k \ge K(c)$ and every $r \ge 2$,

$$W_r(k) > k^{c k \lfloor\log_2 r\rfloor}.$$

Counting repeated labels separately from injective words lets one application of the local lemma handle the outer colouring. The final row uses $d=10^{1300}-7$ for the concrete verifier fraction. The proof leaves the endpoint $1/8$ open.

[Proof and credits](van-der-waerden/README.md) · [Lean entry point](van-der-waerden/Submission.lean) · [Index](#proof-index)

![Coefficient c across 65 results](docs/progress/van-der-waerden.svg)

<details>
<summary>Show all 65 results and changes</summary>

| # | Commit date | c | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-05 | 1/9 · Uniform in the number of colours | Baseline | [7f809e9d](https://github.com/mvp593/math/tree/7f809e9ddfd4d68eef7b0b5b60ea69c6e3a7ce99) |
| 2 | 2026-12-05 | 47/400 | +0.0063888889 | [2a1b861c](https://github.com/mvp593/math/tree/2a1b861c4993eb817e3a1598f76f013ce84f97d6) |
| 3 | 2026-12-09 | 1881/16000 | +6.25e-5 | [705df118](https://github.com/mvp593/math/tree/705df118308e01f324d91870eac096f0284aca48) |
| 4 | 2026-12-09 | 147/1250 | +3.75e-5 | [ff6cb772](https://github.com/mvp593/math/tree/ff6cb772887f544d58a83c488c04139f709d2445) |
| 5 | 2026-12-09 | 94089/800000 | +1.125e-5 | [0e54b167](https://github.com/mvp593/math/tree/0e54b1671c38a4e5cc5c94ef205c47b1b3f6b696) |
| 6 | 2026-12-09 | 47431/400000 | +0.00096625 | [44da8c9e](https://github.com/mvp593/math/tree/44da8c9e6dba0cbeb7d1034b7a80a1b953ddd565) |
| 7 | 2026-12-09 | 94961/800000 | +0.00012375 | [de4aeba7](https://github.com/mvp593/math/tree/de4aeba7a27bfab83607da7fa298ae63bc011ead) |
| 8 | 2026-12-09 | 192859/1600000 | +0.001835625 | [c1b78a24](https://github.com/mvp593/math/tree/c1b78a24f32df258cda481c8471f8a9d40502532) |
| 9 | 2026-12-09 | 96919/800000 | +0.000611875 | [58907cb5](https://github.com/mvp593/math/tree/58907cb571b050c9f622621b7bb93421530976a8) |
| 10 | 2026-12-09 | 242787/2000000 | +0.00024475 | [2d004b7a](https://github.com/mvp593/math/tree/2d004b7ac035ae11e715f0c6c5ac1885bca84ab9) |
| 11 | 2026-12-09 | 245267/2000000 | +0.00124 | [df97828e](https://github.com/mvp593/math/tree/df97828ef420f8bdcd1ea4d04af5e95328c49bfc) |
| 12 | 2026-12-09 | 246507/2000000 | +0.00062 | [f30cc83e](https://github.com/mvp593/math/tree/f30cc83eff35160962c35aad6de877ea9f1bf047) |
| 13 | 2026-12-09 | 247251/2000000 | +0.000372 | [abaddefb](https://github.com/mvp593/math/tree/abaddefbaff9877e61a7dcbd8621b35e0aa3ddb9) |
| 14 | 2026-12-09 | 495499/4000000 | +0.00024925 | [9367f533](https://github.com/mvp593/math/tree/9367f5331cc551f8227833bcf9467b75902a6833) |
| 15 | 2026-12-09 | 992489/8000000 | +0.000186375 | [f7d99302](https://github.com/mvp593/math/tree/f7d9930288ea3437928a748a1eb5de831dec4a84) |
| 16 | 2026-12-09 | 3971953/32000000 | +6.240625e-5 | [568941df](https://github.com/mvp593/math/tree/568941df2c66b3188904c64adb1cc87791136ea1) |
| 17 | 2026-12-09 | 7949873/64000000 | +9.3234375e-5 | [7dc8a1fb](https://github.com/mvp593/math/tree/7dc8a1fba5898fb1a93cbc83d0defe793fcd0edb) |
| 18 | 2026-12-09 | 15903743/128000000 | +3.1226562e-5 | [fffd9ae0](https://github.com/mvp593/math/tree/fffd9ae0068628a4ece61ef9556b384d4805273f) |
| 19 | 2026-12-09 | 31819423/256000000 | +4.6628906e-5 | [3402c03f](https://github.com/mvp593/math/tree/3402c03f8e93d1f767cbe7ca8dbdf118a07b9b43) |
| 20 | 2026-12-10 | 63646843/512000000 | +1.5619141e-5 | [8284a362](https://github.com/mvp593/math/tree/8284a36204fbce5848bfe166f3fecec4f4bb78dd) |
| 21 | 2026-12-10 | 127317563/1024000000 | +2.3317383e-5 | [001d88ca](https://github.com/mvp593/math/tree/001d88cab8f74f72ccd7981efb2bf1c562bf2b87) |
| 22 | 2026-12-10 | 254651123/2048000000 | +7.8110352e-6 | [81dae780](https://github.com/mvp593/math/tree/81dae78038e4b87f2627a27fad5b939363c56296) |
| 23 | 2026-12-10 | 509350003/4096000000 | +1.1659424e-5 | [44165e7d](https://github.com/mvp593/math/tree/44165e7dc6f74771422a481ae340797a6b6258b0) |
| 24 | 2026-12-10 | 1018732003/8192000000 | +3.9058838e-6 | [d71c7ef0](https://github.com/mvp593/math/tree/d71c7ef0e0d5306a0c97602c03a77f60c9770691) |
| 25 | 2026-12-10 | 2037559523/16384000000 | +5.829895e-6 | [3433f20c](https://github.com/mvp593/math/tree/3433f20c4d7e24793a3a59ccd1bcba52b5f089c5) |
| 26 | 2026-12-10 | 4075183043/32768000000 | +1.9530334e-6 | [e63c4188](https://github.com/mvp593/math/tree/e63c4188d3b434690e6f25f2cbec60c13b9fe8ef) |
| 27 | 2026-12-10 | 8150557123/65536000000 | +2.9149933e-6 | [bd270f8b](https://github.com/mvp593/math/tree/bd270f8bb84f2d968f7b4b7337c3ea6a348c7054) |
| 28 | 2026-12-10 | 16301242243/131072000000 | +9.7653961e-7 | [1e083e61](https://github.com/mvp593/math/tree/1e083e612398c61641b9b658025ca2cd4846d611) |
| 29 | 2026-12-10 | 32602866563/262144000000 | +1.4575081e-6 | [60fe7fea](https://github.com/mvp593/math/tree/60fe7feaeae56646fc1415b272639f7303c1bbaa) |
| 30 | 2026-12-10 | 65205989123/524288000000 | +4.8827553e-7 | [277e41b5](https://github.com/mvp593/math/tree/277e41b5aeaae32794fd3365e85dd0ad17650609) |
| 31 | 2026-12-10 | 130412742403/1048576000000 | +7.287569e-7 | [0cf7144e](https://github.com/mvp593/math/tree/0cf7144ec27bf1d48a88ed7b3f9c8a83cc6bb618) |
| 32 | 2026-12-10 | 260825996803/2097152000000 | +2.4413919e-7 | [6ad246ab](https://github.com/mvp593/math/tree/6ad246abe3e281241af7618a405e4095bf2e4673) |
| 33 | 2026-12-10 | 521653521923/4194304000000 | +3.6437917e-7 | [bd3b35f2](https://github.com/mvp593/math/tree/bd3b35f2f1bd2ad7d006628f01909f53ce4f7cc4) |
| 34 | 2026-12-10 | 1043308067843/8388608000000 | +1.2206995e-7 | [53ee12e5](https://github.com/mvp593/math/tree/53ee12e596016a4655dcc0b38bc2c5aac19f0bda) |
| 35 | 2026-12-10 | 2086619192323/16777216000000 | +1.8218976e-7 | [e05a46fb](https://github.com/mvp593/math/tree/e05a46fb53eb21bd55a0a0a4daa4ec37e97c0d17) |
| 36 | 2026-12-11 | 4173240432643/33554432000000 | +6.1035067e-8 | [7c35e8c5](https://github.com/mvp593/math/tree/7c35e8c57fa5ecc718eaeb73c5132a6bb57a446d) |
| 37 | 2026-12-11 | 4192110677001/33554432000000 | +0.00056237711 | [1eeb7d62](https://github.com/mvp593/math/tree/1eeb7d6289bd1d9fe3a43a2faf81f62e18ff2a99) |
| 38 | 2026-12-11 | 4193994834241/33554432000000 | +5.6152261e-5 | [26e0c96e](https://github.com/mvp593/math/tree/26e0c96e3fa6d017ef8ec8e4784db24a57ee02d0) |
| 39 | 2026-12-11 | 4194187345959/33554432000000 | +5.7372963e-6 | [fa5247ba](https://github.com/mvp593/math/tree/fa5247ba9230898b4c150058955cad2d86915ca1) |
| 40 | 2026-12-11 | 20971339382979/167772160000000 | +2.4e-6 | [0bea5fa9](https://github.com/mvp593/math/tree/0bea5fa9670704abda231205a768ddd74577716e) |
| 41 | 2026-12-11 | 20971441782829/167772160000000 | +6.1035067e-7 | [8403b036](https://github.com/mvp593/math/tree/8403b0364c48ec78c76360b9020869ef2fa0acd4) |
| 42 | 2026-12-11 | 4194290400467055001/33554432000000000000 | +6.0913004e-8 | [4f13f89a](https://github.com/mvp593/math/tree/4f13f89ac5a6a18fc6a50340b5224b8fe894d468) |
| 43 | 2026-12-11 | 4194292423888584013/33554432000000000000 | +6.0302661e-8 | [240d3793](https://github.com/mvp593/math/tree/240d37939b1b0cfe824f5a656ed52df93261575b) |
| 44 | 2026-12-11 | 4194294983886692763/33554432000000000000 | +7.6293889e-8 | [bdc726a9](https://github.com/mvp593/math/tree/bdc726a9d668f494d2b8b8b8df6263a7c01d14a1) |
| 45 | 2026-12-11 | 4194296261837748651/33554432000000000000 | +3.8085909e-8 | [dd831ae3](https://github.com/mvp593/math/tree/dd831ae3a3aad6d4dc2d729c2c8a5faaadf2d818) |
| 46 | 2026-12-11 | 4194296761549595663/33554432000000000000 | +1.4892574e-8 | [2ccb8d0e](https://github.com/mvp593/math/tree/2ccb8d0ef5256bf4599066f9d1803bbbe61325d0) |
| 47 | 2026-12-11 | 4194298774815515663/33554432000000000000 | +6e-8 | [93328141](https://github.com/mvp593/math/tree/9332814127ff00884ec970c532e2eb2a0c576cd3) |
| 48 | 2026-12-11 | 4194299417887117197/33554432000000000000 | +1.9165027e-8 | [33299e65](https://github.com/mvp593/math/tree/33299e6569f00f5053f213aed032662da2ba559c) |
| 49 | 2026-12-11 | 4194301306142828611/33554432000000000000 | +5.6274405e-8 | [adb13601](https://github.com/mvp593/math/tree/adb136012c4a3966ff82f760a7d1009512b12bd1) |
| 50 | 2026-12-11 | 4194301551902791051/33554432000000000000 | +7.3242176e-9 | [024f495f](https://github.com/mvp593/math/tree/024f495fc0dcb6d7e4ec148a97814b0b8c8cdb93) |
| 51 | 2026-12-11 | 4194301871390755639/33554432000000000000 | +9.5214833e-9 | [615e6339](https://github.com/mvp593/math/tree/615e63393c46860bc72b84dbf68e287832789240) |
| 52 | 2026-12-11 | 4194301994270746219/33554432000000000000 | +3.6621091e-9 | [df75a97e](https://github.com/mvp593/math/tree/df75a97e312bd00bb5ef1e30b35d75b6acb202f1) |
| 53 | 2026-12-11 | 4194302154014733193/33554432000000000000 | +4.7607418e-9 | [efda0794](https://github.com/mvp593/math/tree/efda07947995ba16fca6cc29ef0a15fe750ce04c) |
| 54 | 2026-12-11 | 12582907133132839579/100663296000000000000 | +6.6666667e-9 | [d32c12b0](https://github.com/mvp593/math/tree/d32c12b005dc5720eb03254570256faa93470d57) |
| 55 | 2026-12-11 | 12582907673804818723/100663296000000000000 | +5.3710935e-9 | [0b241233](https://github.com/mvp593/math/tree/0b2412337c6238296e2312d0105643bd9595f5c1) |
| 56 | 2026-12-11 | 12582907907276809717/100663296000000000000 | +2.3193358e-9 | [e56b1d94](https://github.com/mvp593/math/tree/e56b1d943336d2c5f8dc8a4205628848604f2dbe) |
| 57 | 2026-12-11 | 12582908140748805043/100663296000000000000 | +2.3193359e-9 | [142fba6e](https://github.com/mvp593/math/tree/142fba6e297fd01df7baa52d367da011f69d25e8) |
| 58 | 2026-12-11 | 4194303496519681681/33554432000000000000 | +2.3333333e-8 | [95e365f4](https://github.com/mvp593/math/tree/95e365f45d26889230a8d88f28061484f538c1da) |
| 59 | 2026-12-11 | 4194303798509569681/33554432000000000000 | +9e-9 | [b51dc96b](https://github.com/mvp593/math/tree/b51dc96b61519112325b630ec5645701c2099172) |
| 60 | 2026-12-11 | 4194303814893569353/33554432000000000000 | +4.8828124e-10 | [781ab49b](https://github.com/mvp593/math/tree/781ab49b1865b978ea0e73c84e1b9453458711e8) |
| 61 | 2026-12-11 | 4194303855853568693/33554432000000000000 | +1.2207031e-9 | [14fdedfe](https://github.com/mvp593/math/tree/14fdedfee843b49032c207d81973ed5728a398a5) |
| 62 | 2026-12-11 | 4194303886052557493/33554432000000000000 | +9e-10 | [b323fd03](https://github.com/mvp593/math/tree/b323fd03a2f84892f9ddf22c0c637c81ef885a9d) |
| 63 | 2026-12-11 | 4194303906532557163/33554432000000000000 | +6.1035155e-10 | [4a9dffb4](https://github.com/mvp593/math/tree/4a9dffb452f19f3d54d7d993b058682a2867d452) |
| 64 | 2026-12-11 | 4194303967198445607/33554432000000000000 | +1.8079844e-9 | [d70a0472](https://github.com/mvp593/math/tree/d70a0472fa49e9989859d1e763f3f5be718e5ad0) |
| 65 | 2026-12-12 | **(d − 1)/(8d)** · Every fixed real c < 1/8 | +9.775625e-10 | [8f84e7ca](https://github.com/mvp593/math/tree/8f84e7caada8cbc37c8bba82365ab954b1fc9cc7) |

</details>

<a name="matroid-prophet"></a>

### One-sample matroid prophet

The key change was to compare the policy’s reward with almost the entire candidate weight. That comparison set can be dependent even though the selected set must be independent. The [fair-bit theorem](matroid-prophet/Submission/TightCorner/ChenFixedVector.lean) uses 53n + 27 independent bits.

[Proof and credits](matroid-prophet/README.md) · [Lean entry point](matroid-prophet/Submission.lean) · [Index](#proof-index)

![Fraction of expected optimum across 36 results](docs/progress/matroid-prophet.svg)

<details>
<summary>Show all 36 results and changes</summary>

| # | Commit date | ratio | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-04 | ≈ 5.114935688795e-10 · Previous benchmark | Baseline | [0087f665](https://github.com/mvp593/math/tree/0087f665899885359a1f0079afbfe828e0213405) |
| 2 | 2026-12-04 | ≈ 5.1152283934441e-10 | +2.9270465e-14 | [34a9d9e6](https://github.com/mvp593/math/tree/34a9d9e64734928e92fc012f8ebf0ba5bc65c941) |
| 3 | 2026-12-04 | ≈ 5.1153454753038e-10 | +1.1708186e-14 | [80288124](https://github.com/mvp593/math/tree/8028812417845e335ae3ee122f3b4df0fd4cad3e) |
| 4 | 2026-12-09 | ≈ 5.1155021497506e-10 | +1.5667445e-14 | [395ea737](https://github.com/mvp593/math/tree/395ea737f6ecaa3419cddd9087cfb16adaca45f1) |
| 5 | 2026-12-09 | ≈ 5.1396333039051e-10 | +2.4131154e-12 | [9f56fc23](https://github.com/mvp593/math/tree/9f56fc238deadaa7c53a40b1cedb155068f2a2ad) |
| 6 | 2026-12-09 | ≈ 5.15160165981e-10 | +1.1968356e-12 | [d32bbeba](https://github.com/mvp593/math/tree/d32bbebac6abb37302bbed267127903273688dca) |
| 7 | 2026-12-09 | ≈ 5.15751473971e-10 | +5.9130799e-13 | [0fe47bb4](https://github.com/mvp593/math/tree/0fe47bb4756a5ae3a28e594cac06fcb6099d913a) |
| 8 | 2026-12-09 | ≈ 5.1603469117e-10 | +2.832172e-13 | [7aa671d7](https://github.com/mvp593/math/tree/7aa671d7e4f2d5ddde4998a157691b41b0377da3) |
| 9 | 2026-12-09 | ≈ 5.16164102755e-10 | +1.2941158e-13 | [2ea13c36](https://github.com/mvp593/math/tree/2ea13c36bd9bb925c0f59bbe0b78e0139ac41516) |
| 10 | 2026-12-09 | ≈ 5.16274659052e-10 | +1.105563e-13 | [19ad1e95](https://github.com/mvp593/math/tree/19ad1e95932be57b6787ec276c4e2b7b29d7e1b9) |
| 11 | 2026-12-09 | ≈ 5.16311962198e-10 | +3.7303146e-14 | [d1c40e58](https://github.com/mvp593/math/tree/d1c40e58fb72db224cdddb3ad71cd9bdfc48ce43) |
| 12 | 2026-12-09 | ≈ 5.16330611351e-10 | +1.8649153e-14 | [2f4f81da](https://github.com/mvp593/math/tree/2f4f81da9c5f9c42ba3db7995a398f8951a0bf5f) |
| 13 | 2026-12-09 | ≈ 5.16339935323e-10 | +9.323972e-15 | [336b9192](https://github.com/mvp593/math/tree/336b9192f6ca5fef009975a84e85593458f28c2b) |
| 14 | 2026-12-09 | ≈ 5.16344597157e-10 | +4.661834e-15 | [ceaa1b4f](https://github.com/mvp593/math/tree/ceaa1b4f0017f9c2f8c9db7fdf83b30a2fe64bf1) |
| 15 | 2026-12-09 | ≈ 5.16346928037e-10 | +2.33088e-15 | [d0e0df99](https://github.com/mvp593/math/tree/d0e0df99e75b591e3ae9418faf3b0767d14774bd) |
| 16 | 2026-12-09 | ≈ 5.16348093467e-10 | +1.16543e-15 | [3fbf16be](https://github.com/mvp593/math/tree/3fbf16be0df5ce9e200dd9a162d3a13eb6cc312e) |
| 17 | 2026-12-10 | ≈ 5.1634867618e-10 | +5.82713e-16 | [33374960](https://github.com/mvp593/math/tree/3337496067af34c11ca80d08282043ff6ae91bb8) |
| 18 | 2026-12-10 | ≈ 5.16348967536e-10 | +2.91356e-16 | [1b6e994e](https://github.com/mvp593/math/tree/1b6e994e1cbbfb2e890e4b710c05a6831ec23a5d) |
| 19 | 2026-12-10 | ≈ 5.16349113214e-10 | +1.45678e-16 | [d29a9fb6](https://github.com/mvp593/math/tree/d29a9fb62bfa42502cfcd772d374683d7045a0d9) |
| 20 | 2026-12-10 | ≈ 5.16349186052e-10 | +7.2838e-17 | [f4e48884](https://github.com/mvp593/math/tree/f4e48884dee52037a448e0c54f3e6d8043b4ec4a) |
| 21 | 2026-12-10 | ≈ 5.16535396818e-10 | +1.8621077e-13 | [ba22c68d](https://github.com/mvp593/math/tree/ba22c68d52dd11f1d516c7a308b207c2914bb038) |
| 22 | 2026-12-11 | ≈ 5.1664903071e-10 | +1.1363389e-13 | [f7e9afa2](https://github.com/mvp593/math/tree/f7e9afa261e2ea6d9feb25fc3171881b4da70e02) |
| 23 | 2026-12-11 | ≈ 5.1666958159e-10 | +2.055088e-14 | [7b36d36b](https://github.com/mvp593/math/tree/7b36d36ba7fb95f958e074e186e6a297a41229cb) |
| 24 | 2026-12-11 | ≈ 5.1667118007e-10 | +1.59848e-15 | [5abfb111](https://github.com/mvp593/math/tree/5abfb111c9898c79578b292ab50ef5c7189d5fda) |
| 25 | 2026-12-11 | ≈ 7.7279617775e-10 | +2.56125e-10 | [dce63f4f](https://github.com/mvp593/math/tree/dce63f4fd8358e9cb9d327ea7cf9a167151ab689) |
| 26 | 2026-12-11 | ≈ 1.03297188798e-9 | +2.6017571e-10 | [6c283343](https://github.com/mvp593/math/tree/6c283343541fd33ef50034d48e4775199512f151) |
| 27 | 2026-12-11 | ≈ 1.03297354048e-9 | +1.6525e-15 | [fedb7b1a](https://github.com/mvp593/math/tree/fedb7b1aa100109cf590b8212a0b4accc2ecd5e8) |
| 28 | 2026-12-11 | ≈ 1.032973690688e-9 | +1.50208e-16 | [a0cd49e9](https://github.com/mvp593/math/tree/a0cd49e9bf64a0d43108e80711cdb85cbea3b793) |
| 29 | 2026-12-11 | ≈ 1.033035050304e-9 | +6.1359616e-14 | [1fe36b5d](https://github.com/mvp593/math/tree/1fe36b5d1b942fcbdf7c0171addfed483b4e37c4) |
| 30 | 2026-12-11 | ≈ 1.735764e-9 · Certificate counting | +7.0272895e-10 | [028db62a](https://github.com/mvp593/math/tree/028db62abc64d65fd96583c62d88e71340152b86) |
| 31 | 2026-12-12 | 1/5000000 · Retrospective deletion | +1.9826424e-7 | [2e2d1814](https://github.com/mvp593/math/tree/2e2d181466942863b089ddd2ff19b34d32500752) |
| 32 | 2026-12-12 | 1/1000000 | +8e-7 | [f4a79d2a](https://github.com/mvp593/math/tree/f4a79d2adbdf6bf693813abc25c870db299a8021) |
| 33 | 2026-12-12 | 3/2000000 | +5e-7 | [938009f9](https://github.com/mvp593/math/tree/938009f9b2eb3cf219e1ffd690b987c139e3a736) |
| 34 | 2026-12-12 | 1/500000 | +5e-7 | [33b25ebc](https://github.com/mvp593/math/tree/33b25ebc5a3fc4646676e79490a783ad16dde45e) |
| 35 | 2026-12-12 | 3/800000 | +1.75e-6 | [d328a54b](https://github.com/mvp593/math/tree/d328a54b482776d0fec3f9cc58959327e46b7580) |
| 36 | 2026-12-12 | **1/50000** · Trimmed benchmark | +1.625e-5 | [aaa925b7](https://github.com/mvp593/math/tree/aaa925b730d4f715e1b420c3e732ea4e89be2bf1) |

</details>

<a name="catalan"></a>

### Catalan’s constant

For all sufficiently large positive integers $b$ and every integer $a$, the proof gives $\lvert G-a/b\rvert>b^{-258.87}$. The largest single drop came from expanding by sets of atom labels. Later estimates tightened the determinant using finer angular subdivisions. The proof builds on S. Litsey’s CatalanMeasure development.

[Proof and credits](catalan/README.md) · [Lean entry point](catalan/Submission.lean) · [Index](#proof-index)

![Irrationality measure upper bound across 32 results](docs/progress/catalan.svg)

<details>
<summary>Show all 32 results and changes</summary>

| # | Commit date | μ(G) | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-01 | 270 | Baseline | [9cc8192b](https://github.com/mvp593/math/tree/9cc8192bf09c5c757d968161dc6113150843a565) |
| 2 | 2026-12-01 | 269.781962 | −0.218038 | [85fd5dda](https://github.com/mvp593/math/tree/85fd5dda840deb3331d4d3fdbfe44087e0838ca6) |
| 3 | 2026-12-01 | 269.78163755 | −0.00032445 | [fee49d10](https://github.com/mvp593/math/tree/fee49d10c2b591e42c5f45c70421be5f14f6c252) |
| 4 | 2026-12-01 | 269.78126371055721 | −0.00037383944 | [ef338869](https://github.com/mvp593/math/tree/ef3388692a119bfd6b0ea7f1ce1e4be8cd8e447f) |
| 5 | 2026-12-01 | 267.82628085 · Lean 4.34.1 certificate | −1.9549829 | [dea5004b](https://github.com/mvp593/math/tree/dea5004b022654727c1e5e3a151dcaeab722c80d) |
| 6 | 2026-12-09 | 267.68 | −0.14628085 | [0790ac4f](https://github.com/mvp593/math/tree/0790ac4f47e0b5879849b4021708be8d8f289b52) |
| 7 | 2026-12-09 | 267.64 | −0.04 | [84d0f48d](https://github.com/mvp593/math/tree/84d0f48dbd1db5af668939fb5f9597b626816518) |
| 8 | 2026-12-09 | 267.59 | −0.05 | [ba5e4490](https://github.com/mvp593/math/tree/ba5e44905e70e42f17245d70a6c15fd27a7a7633) |
| 9 | 2026-12-09 | 267.58 | −0.01 | [f9af9b57](https://github.com/mvp593/math/tree/f9af9b5760fe833563e361f1798e675769fd9896) |
| 10 | 2026-12-09 | 267.56 | −0.02 | [749432eb](https://github.com/mvp593/math/tree/749432ebb682d1af1affb4799f8a41d80610019e) |
| 11 | 2026-12-10 | 267.47 | −0.09 | [54512d58](https://github.com/mvp593/math/tree/54512d58c91dbf199ad293847f2a7564dd283d07) |
| 12 | 2026-12-10 | 267.46 | −0.01 | [5cff64ba](https://github.com/mvp593/math/tree/5cff64ba92c6175610ccfee40ecd3b21045c80d2) |
| 13 | 2026-12-11 | 267.45 | −0.01 | [b00f8152](https://github.com/mvp593/math/tree/b00f8152761bedecbe1fedc7ad3030a3f65d3a4e) |
| 14 | 2026-12-11 | 267.44 | −0.01 | [e089884c](https://github.com/mvp593/math/tree/e089884cdaaa78ed93b08ce21843c2d45d0a0154) |
| 15 | 2026-12-11 | 267.43 | −0.01 | [b74a8fba](https://github.com/mvp593/math/tree/b74a8fba8250655c636e46520a874165325e0866) |
| 16 | 2026-12-11 | 267.42 | −0.01 | [5caa88ea](https://github.com/mvp593/math/tree/5caa88eacc6c9d5943e6c076ec22f2cf9e3af4d3) |
| 17 | 2026-12-11 | 267.41 | −0.01 | [c3958d24](https://github.com/mvp593/math/tree/c3958d24ab6dad7ef6d78b760fe3d5a6dd1d627f) |
| 18 | 2026-12-12 | 263.5 · Atom sets and cubic comparison | −3.91 | [2f0ec447](https://github.com/mvp593/math/tree/2f0ec447b06a63f711f2475fdacb0ec5c6a8a238) |
| 19 | 2026-12-12 | 262.99 | −0.51 | [1967ccc8](https://github.com/mvp593/math/tree/1967ccc8557f0be5e692d668f81bd56a6578762d) |
| 20 | 2026-12-12 | 262.68 | −0.31 | [76f06cce](https://github.com/mvp593/math/tree/76f06cceca1f5b02cc8b91bcfb150b29b900906c) |
| 21 | 2026-12-12 | 262.43 | −0.25 | [2d307dca](https://github.com/mvp593/math/tree/2d307dcace0040bd83f6368b8d3e631d7b65e8ff) |
| 22 | 2026-12-12 | 261.48 | −0.95 | [70a144d2](https://github.com/mvp593/math/tree/70a144d28318c6ab5ad8ce825606f97bbdc4e7cc) |
| 23 | 2026-12-12 | 259.97 · Coupled column estimates | −1.51 | [a31ac87b](https://github.com/mvp593/math/tree/a31ac87b7e82ca5759c0f21dc1d5e1a6a643c252) |
| 24 | 2026-12-12 | 259.856343 | −0.113657 | [7aca328d](https://github.com/mvp593/math/tree/7aca328ddc0962a47d050fc8a9c5a31abe5e984d) |
| 25 | 2026-12-12 | 259.24 | −0.616343 | [c0b3e2a2](https://github.com/mvp593/math/tree/c0b3e2a2d4151580181f8bd32788602a43522d08) |
| 26 | 2026-12-12 | 258.98 · Adaptive midpoint bounds | −0.26 | [0e8cdb28](https://github.com/mvp593/math/tree/0e8cdb2855f182ddc9976d799393c2aed59d1a69) |
| 27 | 2026-12-12 | 258.923 | −0.057 | [6106de59](https://github.com/mvp593/math/tree/6106de59596712dbf981aff34682b282cf4bf86b) |
| 28 | 2026-12-12 | 258.92 | −0.003 | [72b703da](https://github.com/mvp593/math/tree/72b703dafd4c52677f09a453813b2e0458a4ba02) |
| 29 | 2026-12-12 | 258.9 | −0.02 | [216c4267](https://github.com/mvp593/math/tree/216c42679184ac0871cf7c5db1c8dfee867ae604) |
| 30 | 2026-12-12 | 258.89 | −0.01 | [226df89a](https://github.com/mvp593/math/tree/226df89a98cdc026ef7eb697d58cd29c62cc9cb7) |
| 31 | 2026-12-12 | 258.88 | −0.01 | [132f1bd6](https://github.com/mvp593/math/tree/132f1bd6ab0531ece26a7212a96e46067b5a5790) |
| 32 | 2026-12-12 | **258.87** | −0.01 | [85fd1c94](https://github.com/mvp593/math/tree/85fd1c94144438b4e914f622760599b0c685bbda) |

</details>

<a name="3sum"></a>

### Deterministic 3SUM

The deterministic word-RAM algorithm runs in $O(n^p)$ time. The table keeps every decimal place of $p$. The improvements come from retuning the ternary profile, balancing query and storage costs, and tightening the certified logarithm intervals.

[Proof and credits](3sum/README.md) · [Lean entry point](3sum/Submission.lean) · [Index](#proof-index)

![Word-RAM exponent across 16 results](docs/progress/3sum.svg)

<details>
<summary>Show all 16 results and changes</summary>

| # | Commit date | exponent | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-11-28 | 1.9202794081847461 | Baseline | [be728453](https://github.com/mvp593/math/tree/be72845381eef5ede396a09c3dbc460c13402d06) |
| 2 | 2026-12-09 | 1.9202794081847452 | −9e-16 | [712c3708](https://github.com/mvp593/math/tree/712c3708abd133c2089b3f672f92aeca56eff018) |
| 3 | 2026-12-09 | 1.9202794081847448 | −4e-16 | [6f16b578](https://github.com/mvp593/math/tree/6f16b578850e2547619f9ce0c5da2154615aeece) |
| 4 | 2026-12-09 | 1.9202794081847438 | −1e-15 | [c6d723f3](https://github.com/mvp593/math/tree/c6d723f35da3c16ecced96f94f7285f52a4f7aa0) |
| 5 | 2026-12-09 | 1.9202794081847436 | −2e-16 | [5cd63f55](https://github.com/mvp593/math/tree/5cd63f55ada68ec8372a5d761a61833b110654f5) |
| 6 | 2026-12-09 | 1.920279408184743502419904 | −9.7580096e-17 | [772e77e5](https://github.com/mvp593/math/tree/772e77e59cb094b61705b5ed164c1ce2667e8433) |
| 7 | 2026-12-10 | 1.920279408184743502419752736278 | −1.5126372e-22 | [e020a10d](https://github.com/mvp593/math/tree/e020a10d4bdbd78ba31db015e3a976d7cbc970bc) |
| 8 | 2026-12-10 | 1.920279408184742863492797424878 · Retuned counts | −6.3892696e-16 | [c0aa9a52](https://github.com/mvp593/math/tree/c0aa9a52930a161b10af940cfc3a729d9f1190dc) |
| 9 | 2026-12-10 | 1.92027940818474285826707550442 | −5.2257219e-18 | [3876933c](https://github.com/mvp593/math/tree/3876933c6af9ebb531a65f5a44225f95663a0327) |
| 10 | 2026-12-10 | 1.920279408184742855312518188851 | −2.9545573e-18 | [c4c65b49](https://github.com/mvp593/math/tree/c4c65b49eee3ed3864981aa619c3d21eda1f4050) |
| 11 | 2026-12-10 | 1.920279408184742855312518187615727357 | −1.2352726e-27 | [0a939f51](https://github.com/mvp593/math/tree/0a939f519878c53039328e013059cf9934f9e419) |
| 12 | 2026-12-10 | 1.920279408184742852448318176341826334 | −2.8642e-18 | [8da88190](https://github.com/mvp593/math/tree/8da88190a3207cd138eb5497bfb599530f67fe96) |
| 13 | 2026-12-11 | 1.920279408184742849641292904807179067 | −2.8070253e-18 | [3b7844e1](https://github.com/mvp593/math/tree/3b7844e1b134ea5255ee03e3140ce7cccff05e83) |
| 14 | 2026-12-11 | 1.92027940818474284691570261657151109 | −2.7255903e-18 | [e304e47b](https://github.com/mvp593/math/tree/e304e47b80afe5264bb9add5cdd8866de519dfa6) |
| 15 | 2026-12-11 | 1.920279408184742846885400872459526381 | −3.0301744e-20 | [74e4c23d](https://github.com/mvp593/math/tree/74e4c23de7882a5286e6d63efdbeaa7822bcdfad) |
| 16 | 2026-12-12 | **1.920279408184742288403791585557320201** | −5.5848161e-16 | [ea0bcecc](https://github.com/mvp593/math/tree/ea0bceccf1dd3cc2f473a51f0a931b3b3d1066ba) |

</details>

<a name="critical-line-zeros"></a>

### Simple critical-line zeros

For each $\varepsilon>0$ and sufficiently large $T$, the fraction of counted zeros that are simple and on the critical line is at least $(35669/50000)-\varepsilon$. The package integrates [Kristian Muri Knausgård’s certificate](critical-line-zeros/README.md). Changes are in percentage points (pp).

[Proof and credits](critical-line-zeros/README.md) · [Lean entry point](critical-line-zeros/Submission.lean) · [Index](#proof-index)

![Lower bound on the limiting proportion across 3 results](docs/progress/critical-line-zeros.svg)

| # | Commit date | proportion | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-06 | 19/27 | Baseline | [867bd3dc](https://github.com/mvp593/math/tree/867bd3dc1ae3cf25abf7c6eaf95fc6951d679043) |
| 2 | 2026-12-10 | 276640/392159 · First stated fraction | +0.172445 pp | [ff48e2ec](https://github.com/mvp593/math/tree/ff48e2ec04c9500013c463571564081feccb3f7a) |
| 3 | 2026-12-11 | **35669/50000** · Full certificate | +0.795184 pp | [a1719c4c](https://github.com/mvp593/math/tree/a1719c4cf822170c6e67d5d8237be3c16cd6eb3a) |

### Heilbronn triangle

For every rational $0 \le \eta < 4/619517$, the [family theorem](heilbronn-triangle/Submission/GiraudinFamily.lean) gives $n$ points in the unit square with every triangle of area at least $c n^{-2+\eta}$ for all sufficiently large $n$. The table follows the concrete savings in the submissions. Several refinements approach the same limit in Giraudin’s construction.

[Proof and credits](heilbronn-triangle/README.md) · [Lean entry point](heilbronn-triangle/Submission.lean) · [Index](#proof-index)

![Power saving η across 7 results](docs/progress/heilbronn-triangle.svg)

| # | Commit date | η | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-05 | 1/177022 · Giraudin’s saving | Baseline | [34264f40](https://github.com/mvp593/math/tree/34264f401cf025bdc03ec33d44dd8eeea1e9a70a) |
| 2 | 2026-12-05 | 2097152/371240992769 · η < 2/354043 | +1.5955717e-11 | [f1767863](https://github.com/mvp593/math/tree/f1767863a6eb53d0c520e0d585910abf9c83ca37) |
| 3 | 2026-12-09 | 2097152/324810202369 · η < 2/309763 | +8.0751463e-7 | [ccb8c5a5](https://github.com/mvp593/math/tree/ccb8c5a57f21a3c64b20d84670656c183526dfaa) |
| 4 | 2026-12-09 | 1099511627776/170294010177543425 | +3.0787052e-12 | [4b4fa72d](https://github.com/mvp593/math/tree/4b4fa72dce92d33cc154d6ab378452077faad26c) |
| 5 | 2026-12-09 | 1125899906842624/174381066421646023937 | +5.8664436e-18 | [8c632a32](https://github.com/mvp593/math/tree/8c632a32fd652e2423197359ad76c299f9289e0b) |
| 6 | 2026-12-09 | 1152921504606846976/178566212015765370068225 | +5.7289489e-21 | [57926cef](https://github.com/mvp593/math/tree/57926cef8015208dc944b941331447be9007401f) |
| 7 | 2026-12-10 | **4611686018427387904/714254471769520018650107** · η < 4/619517 | +9.379717e-11 | [4cb7a075](https://github.com/mvp593/math/tree/4cb7a07584b869fc6a7e587359fd6f60925f04e5) |

### Average sensitivity

The average sensitivity of a degree-$d$ polynomial threshold function on the sign cube is at most $C d\sqrt n$ for $1\le d\le n$. A sharper edge estimate cut the coefficient by about a quarter. The other two changes tighten the rational rounding. [Proof lineage and credits](average-sensitivity/NOTICE)

[Proof and credits](average-sensitivity/README.md) · [Lean entry point](average-sensitivity/Submission.lean) · [Index](#proof-index)

![Coefficient of d√n across 4 results](docs/progress/average-sensitivity.svg)

| # | Commit date | C | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-09 | ≈ 3.191538243211461 | Baseline | [cb76dbef](https://github.com/mvp593/math/tree/cb76dbefb01133cf402aab7b1d30960e08d5353b) |
| 2 | 2026-12-09 | ≈ 3.191538243211461 | −9.3130951e-38 | [8610b630](https://github.com/mvp593/math/tree/8610b6303e69f31727c0317b647a8a86444f9adb) |
| 3 | 2026-12-09 | ≈ 2.393653682408596 · Sharper edge estimate | −0.79788456 | [8a757659](https://github.com/mvp593/math/tree/8a7576591373f15cb9897db236a4be344db2f1a5) |
| 4 | 2026-12-09 | **≈ 2.393653682408596** | −4.821301e-41 | [c30de5cb](https://github.com/mvp593/math/tree/c30de5cbb634092e7572646fccf7ef95424abeb9) |

### Exact DFT

A single planner and solver handle all positive lengths in the exact scalar and index RAM model. The bound includes root selection and preparation.

$$O\!\left(n\sqrt{\log n}\exp\!\left(C\sqrt{\log\log n}\right)\right)$$

The two coefficients agree at the displayed precision. The [exact comparison](exact-dft/Submission/Cube/Refinement.lean) sharpens Joseph Bebel’s cube construction.

[Proof and credits](exact-dft/README.md) · [Lean entry point](exact-dft/Submission.lean) · [Index](#proof-index)

![Exponential coefficient across 2 results](docs/progress/exact-dft.svg)

| # | Commit date | C | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-09 | ≈ 2.207592185297429 | Baseline | [837fd33d](https://github.com/mvp593/math/tree/837fd33d0f924aad619d064ac98811d1fe5b5a14) |
| 2 | 2026-12-09 | **≈ 2.207592185297429** | −1.3326703e-80 | [5e212a2c](https://github.com/mvp593/math/tree/5e212a2c493024d4d35230526cf26231456cda46) |

### Block sensitivity

The first three rows are finite seed inequalities of the form $A^p < B^q$, scored here by $p/q$. The later rows give exponents for families of Boolean functions. The last proof uses the same ten stages as the previous one and strengthens the power comparison at the all-false input.

[Proof and credits](block-sensitivity/README.md) · [Lean entry point](block-sensitivity/Submission.lean) · [Index](#proof-index)

![Separation exponent across 6 results](docs/progress/block-sensitivity.svg)

| # | Commit date | α | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-10 | 501/250 · Seed I | Baseline | [902094ca](https://github.com/mvp593/math/tree/902094ca84b80c58b8220f09875aca124e1c0e43) |
| 2 | 2026-12-10 | 228/113 · Seed II | +0.013699115 | [2dda128b](https://github.com/mvp593/math/tree/2dda128b09dd67afe316106c8bf9b3a1090736a5) |
| 3 | 2026-12-10 | 216/107 · Seed III | +0.00099247374 | [80913a56](https://github.com/mvp593/math/tree/80913a56e67d1622350b14ede9ae206bb9f4948d) |
| 4 | 2026-12-10 | 2.1303 · Four stages | +0.11160841 | [22c8db08](https://github.com/mvp593/math/tree/22c8db080a019d7e35b79fba8295eb3a9947ed5e) |
| 5 | 2026-12-10 | 2.144 · Ten stages | +0.0137 | [6b7846bd](https://github.com/mvp593/math/tree/6b7846bd951b260ad9ce53104e66804770222517) |
| 6 | 2026-12-10 | **3201/1493** · Stronger power inequality | +5.3583389e-6 | [bc1c3e16](https://github.com/mvp593/math/tree/bc1c3e16349e01e46605ff8b102b70f16022bfa4) |

<a name="unit-distance-grid"></a>

### Planar unit-distance grid

A spanning-tree complement preserves the kernel of the bar equations. Square independence of the distance radicands then gives a smaller final obstruction in the planar unit-distance argument, building on Rohan Arun’s construction.

[Proof and credits](unit-distance-grid/README.md) · [Lean entry point](unit-distance-grid/Submission.lean) · [Index](#proof-index)

![Edges in the final obstruction across 2 results](docs/progress/unit-distance-grid.svg)

| # | Commit date | edges | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-03 | 32 · 8 × 4 | Baseline | [7a011af0](https://github.com/mvp593/math/tree/7a011af03883417716d51a5882adefb121af8da6) |
| 2 | 2026-12-05 | **30** · 6 × 5 | −2 | [e55b9425](https://github.com/mvp593/math/tree/e55b94258e9d021313df532870590800d633bce3) |

### Contingency tables

The inverse spectral gap of the **ideal auxiliary chain** is bounded above by $A d^p$. Moving to a constant cutoff reduced the power from 17 to 5. The chart evaluates each formula at the same illustrative dimension.

[Proof and credits](contingency-tables/README.md) · [Lean entry point](contingency-tables/Submission.lean) · [Index](#proof-index)

![Inverse gap bound at d = 100 across 4 results](docs/progress/contingency-tables.svg)

| # | Commit date | inverse gap | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-09 | 30,000 d^17 | Baseline | [548da6fd](https://github.com/mvp593/math/tree/548da6fd04ca584eee2eacc907e2b6877e032c26) |
| 2 | 2026-12-10 | 20,400 d^17 | Factor −9,600 | [db99be75](https://github.com/mvp593/math/tree/db99be751332ec6990b5b06547cb932b5b3c894d) |
| 3 | 2026-12-10 | 1,792 d^5 | Power −12, factor 20400 → 1792 | [2e1c9867](https://github.com/mvp593/math/tree/2e1c986705f8d288a63ac1b21bb1382d14e27f7d) |
| 4 | 2026-12-10 | **152 d^5** | Factor −1,640 | [7a1e53a3](https://github.com/mvp593/math/tree/7a1e53a379e09dd56b62180306a30de4c04a20b8) |

<a name="sidorenko"></a>

### Sidorenko counterexample

For the 35-vertex construction, $C$ is the common threshold and offset in $-Dd+R\le -D+C$ for $D\ge C$ and positive defect $d$. Separate offsets can be smaller. The chart compares offsets at D ≥ 33, while the table also shows improvements at 28, 29 and 30.

[Proof and credits](sidorenko/README.md) · [Lean entry point](sidorenko/Audit.lean) · [Index](#proof-index)

![Offset valid for D ≥ 33 across 7 results](docs/progress/sidorenko.svg)

| # | Commit date | residual estimate | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-03 | C = 33 | Baseline | [c0564b14](https://github.com/mvp593/math/tree/c0564b147fd0c42246a8ee8db03d1f2924bb55be) |
| 2 | 2026-12-04 | C = 29 • offset 22 at D ≥ 29 | C drops by 4 | [6468792e](https://github.com/mvp593/math/tree/6468792e329fecf0d3cc1378166506bf7c1919de) |
| 3 | 2026-12-04 | C = 28 • offsets 27 at D ≥ 28 and 20 at D ≥ 29 | C drops by 1 | [f4337031](https://github.com/mvp593/math/tree/f43370312083dc1dcb5f763dc8324798ef8ace07) |
| 4 | 2026-12-09 | Offset 17 at D ≥ 30 | 20 → 17 at D ≥ 30 | [683bcb8a](https://github.com/mvp593/math/tree/683bcb8ac1b19394b599af497a737c45e9f62003) |
| 5 | 2026-12-10 | Offset 26 at D ≥ 28 | 27 → 26 at D ≥ 28 | [1aae1610](https://github.com/mvp593/math/tree/1aae161037ffe2dfd538e94538760f03a0596312) |
| 6 | 2026-12-11 | Offset 24 at D ≥ 28 | 26 → 24 at D ≥ 28 | [ed93c2c5](https://github.com/mvp593/math/tree/ed93c2c55efe2366ead3811fcbd8c5618416eb11) |
| 7 | 2026-12-11 | **Offset 17 at D ≥ 29** | 20 → 17 at D ≥ 29 | [71e19ed2](https://github.com/mvp593/math/tree/71e19ed2df5199c821d9c75c063fac272f7d7fbc) |

<a name="directed-sssp"></a>

### Directed shortest paths

Each row gives the log powers after removing the common factor $n$ from the edge threshold and time bound. A larger threshold lets more graphs use binary-heap Dijkstra before the Bellman–Ford fallback. The time allowance grows with it.

[Proof and credits](directed-sssp/README.md) · [Lean entry point](directed-sssp/Submission.lean) · [Index](#proof-index)

![Log power in the edge threshold across 5 results](docs/progress/directed-sssp.svg)

| # | Commit date | threshold / time | Change | Source |
|---:|---|---:|---:|---|
| 1 | 2026-12-09 | log^2 / log^3 | Baseline | [a114df91](https://github.com/mvp593/math/tree/a114df915e47e3ec680ee751c0ff96718c3dfe6c) |
| 2 | 2026-12-09 | log^3 / log^4 | Both powers +1 | [6823b741](https://github.com/mvp593/math/tree/6823b741ca8a98d50be691f353a123827ce12ad7) |
| 3 | 2026-12-09 | log^4 / log^5 | Both powers +1 | [cec0c2f8](https://github.com/mvp593/math/tree/cec0c2f85405b82e9415e3ae5d63a7dffec63e88) |
| 4 | 2026-12-09 | log^5 / log^6 | Both powers +1 | [c652cd3c](https://github.com/mvp593/math/tree/c652cd3ca8afd7f684fd4d85e94047c147834acb) |
| 5 | 2026-12-09 | **log^6 / log^7** | Both powers +1 | [7540297a](https://github.com/mvp593/math/tree/7540297a33656e5a61063bd3660ba1783a580dc5) |

## Reproduce and cite

Open the package README for its pinned Lean version, dependencies, build commands and source credits. Most packages expose the scored theorem in `Submission.lean`. For a historical result, follow its commit link and use the instructions at that revision.

**Selected verifier records** · [3SUM, earlier exponent](https://github.com/bigospeedrun/verifier/issues/229#issuecomment-7243935358) · [Catalan, 267.82628085](https://github.com/bigospeedrun/verifier/issues/236#issuecomment-7366684843) · [30-edge grid](https://github.com/bigospeedrun/verifier/issues/257) · [Van der Waerden](https://github.com/bigospeedrun/verifier/issues/342)

Please credit **Max Petersen ([@mvp593](https://github.com/mvp593))** and the upstream authors named in each package. See [CITATION.cff](CITATION.cff) and [NOTICE](NOTICE). Original contributions are licensed under [Apache 2.0](LICENSE) unless otherwise specified. Retain the NOTICE file and applicable attribution headers in redistributions. Upstream files retain their own licences and credits.

[How this page is generated](docs/README.md) · [Back to the proof index](#proof-index)
