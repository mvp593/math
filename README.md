# directed-sssp row: n log^3 ; n log^4 (binary-heap Dijkstra, raised threshold)

Lean submission for the Big O Speedrun directed shortest paths race
(https://bigospeedrun.com/directed-sssp).

Row: D(n) = n · ⌊log₂ n⌋³ (a=1, b=3), T(n) = n · (ln n)⁴ (a'=1, b'=4, c'=0).
Bound field: `n log^3 ; n log^4`.

Program: `ite (m/n ≤ ⌊log₂ n⌋³) Dijkstra Bellman-Ford` in the Frontier word RAM
(wordExp = 1). The threshold `⌊log₂ n⌋` is computed by a halving loop then cubed
by two word multiplies (`t2 := pa*pa; pa := t2*pa`, fits the `(n+m+2)²` cap since
`⌊log₂ n⌋³ ≤ (n+1)²`). The Dijkstra branch is the lazy binary-heap Dijkstra over
adjacency lists (head/nxt, e+1 encoding) with true min-extraction; the fallback
branch is the fork's verified Bellman–Ford (`Frontier.RAMWitness`). Cost at the
raised cap: `Kc ≤ 120·⌊log₂ n⌋ + 243` (since `log₂(m+2) ≤ 4⌊log₂ n⌋ + 7` when
`m ≤ n·⌊log₂ n⌋³`), giving total `O(n·(log n)⁴)`; the polynomial fallback
`O((n+1)(m+1))` holds on every graph. This is a raised-threshold variant of the
verified `n log ; n log^2` row (MultiAgency swarm, verifier #158); the heap
simulation is unchanged, only the dispatch threshold and the Row arithmetic change.

Pins: leanprover/lean4:v4.34.1, Mathlib d13f23b, Frontier = bigospeedrun/c-hd-proof
@ 98c53acc formal/lean (staged by the verifier; submission autoImplicit=false),
lake-manifest byte-exact from profiles/lake-manifest.json.
