# directed-sssp row: n log^5 ; n log^6 (binary-heap Dijkstra, raised threshold)

Lean submission for the Big O Speedrun directed shortest paths race
(https://bigospeedrun.com/directed-sssp).

Row: D(n) = n · ⌊log₂ n⌋⁵ (a=1, b=5), T(n) = n · (ln n)⁶ (a'=1, b'=6, c'=0).
Bound field: `n log^5 ; n log^6`.

Program: `ite (m/n ≤ ⌊log₂ n⌋⁵) Dijkstra Bellman-Ford` in the Frontier word RAM
(wordExp = 2). The threshold `⌊log₂ n⌋` is computed by a halving loop then raised
to the fifth power by three word multiplies (`t2 := pa*pa; t3 := t2*t2; pa := t3*pa`,
fits the `(n+m+2)³` cap since `⌊log₂ n⌋⁵ ≤ (n+1)³`). The Dijkstra branch is the lazy
binary-heap Dijkstra over adjacency lists (head/nxt, e+1 encoding) with true
min-extraction; the fallback branch is the fork's verified Bellman–Ford
(`Frontier.RAMWitness`). Cost at the raised cap: `Kc ≤ 180·⌊log₂ n⌋ + 363` (since
`log₂(m+2) ≤ 6⌊log₂ n⌋ + 11` when `m ≤ n·⌊log₂ n⌋⁵`), giving total
`O(n·(log n)⁶)`; the polynomial fallback `O((n+1)(m+1))` holds on every graph.
This is a raised-threshold variant of the verified `n log ; n log^2` row
(MultiAgency swarm, verifier #158); the heap simulation is unchanged, only the
dispatch threshold and the Row arithmetic change.

Pins: leanprover/lean4:v4.34.1, Mathlib d13f23b, Frontier = bigospeedrun/c-hd-proof
@ 98c53acc formal/lean (staged by the verifier; submission autoImplicit=false),
lake-manifest byte-exact from profiles/lake-manifest.json.
