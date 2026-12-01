# Lean proof of the Catalan bound 269.78126371055721

This package contains the complete Lean proof that the irrationality
exponent of Catalan's constant is at most 269.78126371055721. `Submission.lean` exports
`Race.bound` for the exact Big O Speedrun statement.

Max Petersen prepared this Lean proof of the bound 269.78126371055721 for the Big O
Speedrun verifier.

The proof builds on Lean `v4.37.0-rc1` with the pinned Mathlib revision.

```sh
lake exe cache get
lake build +Submission:olean
```

Lean reports that `Race.bound` depends on `propext`, `Classical.choice`, and
`Quot.sound`.
