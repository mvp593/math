# directed-sssp row: n log^2 ; n log^3 (binary-heap Dijkstra, raised threshold)

Lean submission for the Big O Speedrun directed shortest paths race
(https://bigospeedrun.com/directed-sssp).

Row: D(n) = n · ⌊log₂ n⌋² (a=1, b=2), T(n) = n · (ln n)³ (a'=1, b'=3, c'=0).
Bound field: `n log^2 ; n log^3`.

Program: `ite (m/n ≤ ⌊log₂ n⌋²) Dijkstra Bellman-Ford` in the Frontier word RAM
(wordExp = 0). The threshold `⌊log₂ n⌋` is computed by a halving loop then squared
by one word multiply (fits the cap since `⌊log₂ n⌋² ≤ 2^⌊log₂ n⌋ + 1 ≤ n + m + 2`).
The Dijkstra branch is the lazy binary-heap Dijkstra over adjacency lists
(head/nxt, e+1 encoding) with true min-extraction; the fallback branch is the
fork's verified Bellman–Ford (`Frontier.RAMWitness`). Cost at the raised cap:
`Kc ≤ 90·⌊log₂ n⌋ + 183` (since `log₂(m+2) ≤ 3⌊log₂ n⌋ + 5` when
`m ≤ n·⌊log₂ n⌋²`), giving total `O(n·(log n)³)`; the polynomial fallback
`O((n+1)(m+1))` holds on every graph. This is a raised-threshold variant of the
verified `n log ; n log^2` row (MultiAgency swarm, verifier #158); the heap
simulation is unchanged, only the dispatch threshold and the Row arithmetic change.

Pins: leanprover/lean4:v4.34.1, Mathlib d13f23b, Frontier = bigospeedrun/c-hd-proof
@ 98c53acc formal/lean (staged by the verifier; submission autoImplicit=false),
lake-manifest byte-exact from profiles/lake-manifest.json.
